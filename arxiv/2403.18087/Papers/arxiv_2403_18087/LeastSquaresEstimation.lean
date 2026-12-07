module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Yumeng Zhang, Bruno
   Clerckx, "Channel Estimation and Beamforming for Beyond Diagonal Reconfigurable Intelligent
   Surfaces", arXiv:2403.18087 (v2), https://arxiv.org/abs/2403.18087v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Papers.arxiv_2403_18087.ChannelModel

import PaperLib.Probability.Moments.ProperComplexGaussian
import PaperLib.Probability.Moments.ProperComplexUnshifted
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Least-Squares Channel Estimation and Minimum MSE Lower Bound

Formalizes the uplink training signal model, least-squares (LS) channel estimator, estimation
mean-square error (MSE) formula, positive-definite matrix inverse-trace inequality, and minimum
MSE lower bound with scaled-unitary optimality condition from Section III-A, Section III-B1,
Remark 4, and Appendix A of Li, Shen, Zhang, and Clerckx (`arXiv:2403.18087v2`).

## Main declarations
* `Papers.arxiv_2403_18087.tilePatternVec` and
  `Papers.arxiv_2403_18087.concatTileCascadedMatrix`: stacked tile-pattern vector
  $\bar{\bm{\phi}}_t$ and combined tile cascaded channel matrix $\mathbf{Q}$.
* `Papers.arxiv_2403_18087.slotSensingMatrix` and
  `Papers.arxiv_2403_18087.stackedSensingMatrix`: single-slot sensing matrix
  $\widehat{\mathbf{\Phi}}_t = \bar{\bm{\phi}}_t^T \otimes \bar{\mathbf{x}}_t^T \otimes
  \mathbf{I}_N$ and multi-slot stacked sensing matrix $\widehat{\mathbf{\Phi}}$.
* `Papers.arxiv_2403_18087.uplinkSlotSignal_eq` and
  `Papers.arxiv_2403_18087.uplinkReceivedSignal_eq`: linear regression form of the received
  training signal in terms of $\mathbf{q} = \mathrm{vec}(\mathbf{Q})$.
* `Papers.arxiv_2403_18087.lsChannelEstimator`,
  `Papers.arxiv_2403_18087.lsChannelEstimator_error_eq`,
  `Papers.arxiv_2403_18087.lsEstimator_mse_eq_of_secondMoment`,
  `Papers.arxiv_2403_18087.lsEstimator_mse_eq`, and
  `Papers.arxiv_2403_18087.lsEstimator_mse_norm_sq_eq`: LS estimator $\widehat{\mathbf{q}}$,
  noise error decomposition, and continuous $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$
  Bochner-integral MSE identities.
* `Papers.arxiv_2403_18087.posDef_inv_diag_ge` and
  `Papers.arxiv_2403_18087.posDef_trace_inv_ge_sq_div_trace`: Hermitian positive-definite
  diagonal inverse bound $(M^{-1})_{jj} \ge (M_{jj})^{-1}$ and harmonic-arithmetic trace
  inequality $\mathrm{tr}(M^{-1}) \ge D^2 / \mathrm{tr}(M)$.
* `Papers.arxiv_2403_18087.hasLaw_uncurry_of_iIndepFun_properComplexGaussianMeasure`,
  `Papers.arxiv_2403_18087.lemma1_mse_lower_bound`,
  `Papers.arxiv_2403_18087.lemma1_mse_eq_of_scaled_unitary`,
  `Papers.arxiv_2403_18087.lemma1_mse_eq_iff_scaled_unitary`,
  `Papers.arxiv_2403_18087.lsEstimator_mse_eq_min`,
  `Papers.arxiv_2403_18087.lsEstimator_mse_eq_min_of_iIndepFun`,
  `Papers.arxiv_2403_18087.lsEstimator_gaussianNoise_witness`, and
  `Papers.arxiv_2403_18087.lsEstimator_slotGaussianNoise_witness`: minimum trace-inverse bound
  $\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) \ge N\bar{M}$,
  scaled-unitary equality characterization with inversion-free matched filter, continuous
  $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ Bochner-integral minimum MSE identities
  (joint and independent-slot forms), and probability-space noise witnesses.

## Source correspondence
* `V10.tex` (`sec:CE`, Eqs. `(9)`–`(14)`, Lemma 1, Remark 4,
  Appendix A, Eq. `(35)`).

## Formalization Notes
None in this section.
-/

public section

namespace Papers.arxiv_2403_18087

open scoped Kronecker Matrix ComplexOrder

section UplinkSensingModel

variable {N K Mbar G₂ Gbar T₁ : Type*}

/-- Concatenated tile-pattern vector
$\bar{\bm{\phi}} = [\mathrm{vec}^T(\mathbf{\Phi}_1), \ldots,
\mathrm{vec}^T(\mathbf{\Phi}_{G_2})]^T \in \mathbb{C}^{G_2 \bar{M}^2}$. -/
def tilePatternVec (Φ : G₂ → Matrix Mbar Mbar ℂ) : G₂ × (Mbar × Mbar) → ℂ :=
  fun ia ↦ Matrix.vec (Φ ia.1) ia.2

theorem tilePatternVec_def (Φ : G₂ → Matrix Mbar Mbar ℂ) :
    tilePatternVec Φ = fun ia ↦ Matrix.vec (Φ ia.1) ia.2 := by
  rfl

@[simp]
theorem tilePatternVec_apply (Φ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂) (ab : Mbar × Mbar) :
    tilePatternVec Φ (i, ab) = Matrix.vec (Φ i) ab := by
  rfl

/-- Concatenated tile cascaded channel matrix
$\mathbf{Q} = [\mathbf{Q}_1, \ldots, \mathbf{Q}_{G_2}] \in
\mathbb{C}^{NK \times \bar{M}^2 G_2}$. -/
def concatTileCascadedMatrix (Q : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) :
    Matrix (K × N) (G₂ × (Mbar × Mbar)) ℂ :=
  Matrix.of fun kn ia ↦ Q ia.1 kn ia.2

theorem concatTileCascadedMatrix_def (Q : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) :
    concatTileCascadedMatrix Q = Matrix.of fun kn ia ↦ Q ia.1 kn ia.2 := by
  rfl

@[simp]
theorem concatTileCascadedMatrix_apply (Q : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ)
    (kn : K × N) (i : G₂) (ab : Mbar × Mbar) :
    concatTileCascadedMatrix Q kn (i, ab) = Q i kn ab := by
  rfl

/-- Equivalence $\mathbf{Q}\bar{\bm{\phi}} = \sum_{i \in \mathcal{G}_2}
\mathbf{Q}_i \mathrm{vec}(\mathbf{\Phi}_i)$. -/
theorem concatTileCascadedMatrix_mulVec_tilePatternVec [Fintype Mbar] [Fintype G₂]
    (Q : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Φ : G₂ → Matrix Mbar Mbar ℂ) :
    concatTileCascadedMatrix Q *ᵥ tilePatternVec Φ =
      ∑ i : G₂, Q i *ᵥ Matrix.vec (Φ i) := by
  ext kn
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Single-slot sensing matrix
$\widehat{\mathbf{\Phi}}_t = \bar{\bm{\phi}}_t^T \otimes \bar{\mathbf{x}}_t^T \otimes
\mathbf{I}_N \in \mathbb{C}^{N \times NK\bar{M}^2 G_2}$. -/
def slotSensingMatrix [DecidableEq N]
    (phibar : G₂ × (Mbar × Mbar) → ℂ) (xbar : K → ℂ) :
    Matrix N ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ :=
  Matrix.of fun (n : N) col ↦ phibar col.1 * xbar col.2.1 * if n = col.2.2 then 1 else 0

theorem slotSensingMatrix_def [DecidableEq N]
    (phibar : G₂ × (Mbar × Mbar) → ℂ) (xbar : K → ℂ) :
    slotSensingMatrix phibar xbar =
      Matrix.of fun (n : N) col ↦ phibar col.1 * xbar col.2.1 * if n = col.2.2 then 1 else 0 := by
  rfl

@[simp]
theorem slotSensingMatrix_apply [DecidableEq N]
    (phibar : G₂ × (Mbar × Mbar) → ℂ) (xbar : K → ℂ)
    (n : N) (ia : G₂ × (Mbar × Mbar)) (k : K) (n' : N) :
    slotSensingMatrix phibar xbar n (ia, (k, n')) =
      phibar ia * xbar k * if n = n' then 1 else 0 := by
  rfl

/-- Explicit Kronecker-product representation
$\widehat{\mathbf{\Phi}}_t = \bar{\bm{\phi}}_t^T \otimes \bar{\mathbf{x}}_t^T \otimes
\mathbf{I}_N$. -/
theorem slotSensingMatrix_eq_kronecker [DecidableEq N]
    (phibar : G₂ × (Mbar × Mbar) → ℂ) (xbar : K → ℂ) :
    slotSensingMatrix phibar xbar =
      (((Matrix.of fun (_ : Unit) ia ↦ phibar ia) ⊗ₖ
        (Matrix.of fun (_ : Unit) k ↦ xbar k)) ⊗ₖ
        (1 : Matrix N N ℂ)).submatrix
        (fun (n : N) ↦ (((), ()), n)) (fun col ↦ ((col.1, col.2.1), col.2.2)) := by
  ext n ⟨ia, ⟨k, n'⟩⟩
  simp [Matrix.one_apply]

/-- Vectorization identity
$(\bar{\bm{\phi}}^T \otimes \bar{\mathbf{x}}^T \otimes \mathbf{I}_N)\mathrm{vec}(\mathbf{Q}) =
\mathrm{unvec}(\mathbf{Q}\bar{\bm{\phi}})\bar{\mathbf{x}}$. -/
theorem slotSensingMatrix_mulVec_vec [Fintype Mbar] [Fintype G₂] [Fintype K] [Fintype N]
    [DecidableEq N] (phibar : G₂ × (Mbar × Mbar) → ℂ) (xbar : K → ℂ)
    (Qmat : Matrix (K × N) (G₂ × (Mbar × Mbar)) ℂ) :
    slotSensingMatrix phibar xbar *ᵥ Matrix.vec Qmat =
      Matrix.unvecCol (Qmat *ᵥ phibar) *ᵥ xbar := by
  ext n
  simp only [Matrix.mulVec, dotProduct, Matrix.unvecCol_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ia : G₂ × (Mbar × Mbar),
      ∑ kn : K × N, slotSensingMatrix phibar xbar n (ia, kn) * Matrix.vec Qmat (ia, kn) =
      ∑ k : K, phibar ia * xbar k * Qmat (k, n) ia := by
    intro ia
    rw [Fintype.sum_prod_type]
    simp only [slotSensingMatrix_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ia _ ↦ ?_
  ring

/-- Single-slot received uplink signal
$\mathbf{y}_t = \sqrt{P_\mathrm{u}}\mathbf{G}\bar{\bar{\mathbf{\Phi}}}_t\mathbf{H}\bar{\mathbf{x}}_t
+ \mathbf{n}_t = \sqrt{P_\mathrm{u}}\widehat{\mathbf{\Phi}}_t\mathrm{vec}(\mathbf{Q}) +
\mathbf{n}_t$. -/
theorem uplinkSlotSignal_eq [Fintype Mbar] [Fintype G₂] [Fintype Gbar] [Fintype K] [Fintype N]
    [DecidableEq N] (Pu : ℝ) (G : G₂ × Gbar → Matrix N Mbar ℂ) (H : G₂ × Gbar → Matrix Mbar K ℂ)
    (Φt : G₂ → Matrix Mbar Mbar ℂ) (xt : K → ℂ) (nt : N → ℂ) :
    (Real.sqrt Pu : ℂ) • (uplinkChannel G (fun ij ↦ Φt ij.1) H *ᵥ xt) + nt =
      (Real.sqrt Pu : ℂ) •
        (slotSensingMatrix (tilePatternVec Φt) xt *ᵥ
          Matrix.vec (concatTileCascadedMatrix (tileCascadedMatrix (uplinkCascadedMatrix G H)))) +
        nt := by
  rw [uplinkTileChannel_eq_unvec_sum, ← concatTileCascadedMatrix_mulVec_tilePatternVec,
    slotSensingMatrix_mulVec_vec]

/-- Stacked sensing matrix $\widehat{\mathbf{\Phi}} =
[\widehat{\mathbf{\Phi}}_1^T, \ldots, \widehat{\mathbf{\Phi}}_{T_1}^T]^T \in
\mathbb{C}^{N T_1 \times NK\bar{M}^2 G_2}$ across all training time slots. -/
def stackedSensingMatrix [DecidableEq N]
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) (xbar : T₁ → K → ℂ) :
    Matrix (T₁ × N) ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ :=
  Matrix.of fun (tn : T₁ × N) col ↦
    slotSensingMatrix (tilePatternVec (Φtile tn.1)) (xbar tn.1) tn.2 col

theorem stackedSensingMatrix_def [DecidableEq N]
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) (xbar : T₁ → K → ℂ) :
    stackedSensingMatrix Φtile xbar =
      Matrix.of fun (tn : T₁ × N) col ↦
        slotSensingMatrix (tilePatternVec (Φtile tn.1)) (xbar tn.1) tn.2 col := by
  rfl

@[simp]
theorem stackedSensingMatrix_apply [DecidableEq N]
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) (xbar : T₁ → K → ℂ)
    (t : T₁) (n : N) (col : (G₂ × (Mbar × Mbar)) × (K × N)) :
    stackedSensingMatrix Φtile xbar (t, n) col =
      slotSensingMatrix (tilePatternVec (Φtile t)) (xbar t) n col := by
  rfl

/-- Stacked received training signal
$\mathbf{y} = [\mathbf{y}_1^T, \ldots, \mathbf{y}_{T_1}^T]^T$ across all training slots. -/
noncomputable def uplinkReceivedSignal [Fintype Mbar] [Fintype G₂] [Fintype Gbar]
    [Fintype K] (Pu : ℝ) (G : G₂ × Gbar → Matrix N Mbar ℂ) (H : G₂ × Gbar → Matrix Mbar K ℂ)
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) (xbar : T₁ → K → ℂ)
    (noise : T₁ → N → ℂ) : T₁ × N → ℂ :=
  fun tn ↦ ((Real.sqrt Pu : ℂ) • (uplinkChannel G (fun ij ↦ Φtile tn.1 ij.1) H *ᵥ xbar tn.1) +
    noise tn.1) tn.2

theorem uplinkReceivedSignal_def [Fintype Mbar] [Fintype G₂] [Fintype Gbar] [Fintype K]
    (Pu : ℝ) (G : G₂ × Gbar → Matrix N Mbar ℂ) (H : G₂ × Gbar → Matrix Mbar K ℂ)
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) (xbar : T₁ → K → ℂ)
    (noise : T₁ → N → ℂ) :
    uplinkReceivedSignal Pu G H Φtile xbar noise =
      fun tn ↦ ((Real.sqrt Pu : ℂ) • (uplinkChannel G (fun ij ↦ Φtile tn.1 ij.1) H *ᵥ xbar tn.1) +
        noise tn.1) tn.2 := by
  rfl

/-- Stacked linear observation model
$\mathbf{y} = \sqrt{P_\mathrm{u}}\widehat{\mathbf{\Phi}}\mathbf{q} + \mathbf{n}$ with
$\mathbf{q} = \mathrm{vec}(\mathbf{Q})$. -/
theorem uplinkReceivedSignal_eq [Fintype Mbar] [Fintype G₂] [Fintype Gbar] [Fintype K] [Fintype N]
    [DecidableEq N] (Pu : ℝ) (G : G₂ × Gbar → Matrix N Mbar ℂ) (H : G₂ × Gbar → Matrix Mbar K ℂ)
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) (xbar : T₁ → K → ℂ) (noise : T₁ → N → ℂ) :
    uplinkReceivedSignal Pu G H Φtile xbar noise =
      (Real.sqrt Pu : ℂ) •
        (stackedSensingMatrix Φtile xbar *ᵥ
          Matrix.vec (concatTileCascadedMatrix (tileCascadedMatrix (uplinkCascadedMatrix G H)))) +
        Function.uncurry noise := by
  ext ⟨t, n⟩
  have hslot := congr_fun (uplinkSlotSignal_eq Pu G H (Φtile t) (xbar t) (noise t)) n
  simpa [uplinkReceivedSignal_def, stackedSensingMatrix_def, Matrix.mulVec, dotProduct] using hslot

end UplinkSensingModel

section LeastSquaresEstimator

variable {Row Col : Type*}

/-- Least-squares (LS) channel estimator
$\widehat{\mathbf{q}} = (\sqrt{P_\mathrm{u}})^{-1}
(\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1} \widehat{\mathbf{\Phi}}^H \mathbf{y}$.
-/
noncomputable def lsChannelEstimator [Fintype Row] [Fintype Col] [DecidableEq Col]
    (Pu : ℝ) (Φhat : Matrix Row Col ℂ) (y : Row → ℂ) : Col → ℂ :=
  ((Real.sqrt Pu : ℂ)⁻¹) • (((Φhatᴴ * Φhat)⁻¹ * Φhatᴴ) *ᵥ y)

theorem lsChannelEstimator_def [Fintype Row] [Fintype Col] [DecidableEq Col]
    (Pu : ℝ) (Φhat : Matrix Row Col ℂ) (y : Row → ℂ) :
    lsChannelEstimator Pu Φhat y =
      ((Real.sqrt Pu : ℂ)⁻¹) • (((Φhatᴴ * Φhat)⁻¹ * Φhatᴴ) *ᵥ y) := by
  rfl

/-- Estimation error decomposition
$\widehat{\mathbf{q}} - \mathbf{q} = (\sqrt{P_\mathrm{u}})^{-1}
(\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1} \widehat{\mathbf{\Phi}}^H \mathbf{n}$
when $P_\mathrm{u} > 0$ and $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}}$ is invertible. -/
theorem lsChannelEstimator_error_eq [Fintype Row] [Fintype Col] [DecidableEq Col]
    {Pu : ℝ} (hPu : 0 < Pu) {Φhat : Matrix Row Col ℂ} (hGram : IsUnit (Φhatᴴ * Φhat))
    (q : Col → ℂ) (n : Row → ℂ) :
    lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n) - q =
      ((Real.sqrt Pu : ℂ)⁻¹) • (((Φhatᴴ * Φhat)⁻¹ * Φhatᴴ) *ᵥ n) := by
  have hsqrt : (Real.sqrt Pu : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hPu).ne'
  let _ : Invertible (Φhatᴴ * Φhat) := hGram.invertible
  rw [lsChannelEstimator_def, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  have hterm : (((Φhatᴴ * Φhat)⁻¹ * Φhatᴴ) *ᵥ (Φhat *ᵥ q)) = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Φhatᴴ * Φhat)⁻¹ Φhatᴴ Φhat,
      Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  rw [hterm, smul_smul, inv_mul_cancel₀ hsqrt, one_smul, add_sub_cancel_left]

/-- Covariance trace identity
$\mathrm{tr}(\mathbf{A}(\sigma^2 \mathbf{I})\mathbf{A}^H) =
\sigma^2 \mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1})$ for
$\mathbf{A} = (\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1} \widehat{\mathbf{\Phi}}^H$
when $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} \succ 0$. -/
private lemma lsEstimator_filter_mul_conjTranspose [Fintype Row] [Fintype Col]
    [DecidableEq Col] {Φhat : Matrix Row Col ℂ}
    (hGram : (Φhatᴴ * Φhat).PosDef) :
    ((Φhatᴴ * Φhat)⁻¹ * Φhatᴴ) * ((Φhatᴴ * Φhat)⁻¹ * Φhatᴴ)ᴴ = (Φhatᴴ * Φhat)⁻¹ := by
  let _ : Invertible (Φhatᴴ * Φhat) := hGram.isUnit.invertible
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGram.inv.1,
    Matrix.mul_assoc (Φhatᴴ * Φhat)⁻¹ Φhatᴴ (Φhat * (Φhatᴴ * Φhat)⁻¹),
    ← Matrix.mul_assoc Φhatᴴ Φhat (Φhatᴴ * Φhat)⁻¹,
    ← Matrix.mul_assoc (Φhatᴴ * Φhat)⁻¹ (Φhatᴴ * Φhat) (Φhatᴴ * Φhat)⁻¹,
    Matrix.inv_mul_of_invertible, Matrix.one_mul]

/-- Covariance trace identity
$\mathrm{tr}(\mathbf{A}(\sigma^2 \mathbf{I})\mathbf{A}^H) =
\sigma^2 \mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1})$ for
$\mathbf{A} = (\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1} \widehat{\mathbf{\Phi}}^H$
when $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} \succ 0$. -/
theorem lsEstimator_cov_trace_eq [Fintype Row] [Fintype Col] [DecidableEq Row] [DecidableEq Col]
    {Φhat : Matrix Row Col ℂ} (hGram : (Φhatᴴ * Φhat).PosDef) (σ : ℝ) :
    let A : Matrix Col Row ℂ := (Φhatᴴ * Φhat)⁻¹ * Φhatᴴ
    Matrix.trace (A * ((σ ^ 2 : ℂ) • (1 : Matrix Row Row ℂ)) * Aᴴ) =
      (σ ^ 2 : ℂ) * Matrix.trace (Φhatᴴ * Φhat)⁻¹ := by
  intro A
  dsimp only [A]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    lsEstimator_filter_mul_conjTranspose hGram, Matrix.trace_smul, smul_eq_mul]

/-- Expected squared error of the LS estimator over a general second-moment noise model with
integrable coordinate products and covariance $\mathbb{E}[\mathbf{n}\mathbf{n}^H] = \sigma^2
\mathbf{I}$:
$\mathbb{E}\{\|\widehat{\mathbf{q}} - \mathbf{q}\|_2^2\} =
\frac{\sigma^2}{P_\mathrm{u}}
\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1})$. -/
theorem lsEstimator_mse_eq_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Row] [Fintype Col] [DecidableEq Row] [DecidableEq Col]
    {P : MeasureTheory.Measure Ω} {Pu σ : ℝ} (hPu : 0 < Pu)
    {Φhat : Matrix Row Col ℂ} (hGram : (Φhatᴴ * Φhat).PosDef)
    (q : Col → ℂ) (n : Ω → Row → ℂ)
    (hint : ∀ i j : Row, MeasureTheory.Integrable (fun ω ↦ n ω i * star (n ω j)) P)
    (hcov : ∀ i j : Row, ∫ ω, n ω i * star (n ω j) ∂P =
      ((σ ^ 2 : ℝ) : ℂ) * (1 : Matrix Row Row ℂ) i j) :
    ∫ ω, (star (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q) ⬝ᵥ
        (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q)).re ∂P =
      (σ ^ 2 / Pu) * (Matrix.trace (Φhatᴴ * Φhat)⁻¹).re := by
  let A : Matrix Col Row ℂ := (Φhatᴴ * Φhat)⁻¹ * Φhatᴴ
  have hsq_sqrt : ((Real.sqrt Pu : ℂ)⁻¹) * star ((Real.sqrt Pu : ℂ)⁻¹) = ((Pu : ℂ)⁻¹) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hPu.le
  let f : Ω → ℂ := fun ω ↦
    star (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q) ⬝ᵥ
      (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q)
  have hpt (ω : Ω) :
      f ω = ∑ i : Row, ∑ j : Row, (((Pu : ℂ)⁻¹) * (Aᴴ * A) i j) * (n ω j * star (n ω i)) := by
    have herr : lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q =
        ((Real.sqrt Pu : ℂ)⁻¹) • (A *ᵥ n ω) :=
      lsChannelEstimator_error_eq hPu hGram.isUnit q (n ω)
    have hdot : f ω = ((Pu : ℂ)⁻¹) * (star (A *ᵥ n ω) ⬝ᵥ (A *ᵥ n ω)) := by
      simp only [f, herr, Pi.star_apply, Pi.smul_apply, smul_eq_mul, dotProduct, star_mul',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hsq_sqrt]; ring
    have hquad : star (A *ᵥ n ω) ⬝ᵥ (A *ᵥ n ω) =
        ∑ i : Row, ∑ j : Row, (Aᴴ * A) i j * (n ω j * star (n ω i)) := by
      calc star (A *ᵥ n ω) ⬝ᵥ (A *ᵥ n ω)
          = ∑ k : Col, (∑ i : Row, star (A k i) * star (n ω i)) * (∑ j : Row, A k j * n ω j) := by
              simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul']
        _ = ∑ k : Col, ∑ i : Row, ∑ j : Row,
              (star (A k i) * A k j) * (n ω j * star (n ω i)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Row, ∑ j : Row, (Aᴴ * A) i j * (n ω j * star (n ω i)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    simp only [hdot, hquad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  have hterm_int (i j : Row) : MeasureTheory.Integrable
      (fun ω ↦ (((Pu : ℂ)⁻¹) * (Aᴴ * A) i j) * (n ω j * star (n ω i))) P :=
    (hint j i).const_mul _
  have hf_int : MeasureTheory.Integrable f P :=
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j).congr
      (Filter.Eventually.of_forall fun ω ↦ (hpt ω).symm)
  have hint_c : ∫ ω, f ω ∂P = ((σ ^ 2 / Pu : ℝ) : ℂ) * Matrix.trace (Φhatᴴ * Φhat)⁻¹ := by
    have hinner (i : Row) : (∑ j : Row, (((Pu : ℂ)⁻¹) * (Aᴴ * A) i j) *
        (((σ ^ 2 : ℝ) : ℂ) * (1 : Matrix Row Row ℂ) j i)) =
        ((σ ^ 2 / Pu : ℝ) : ℂ) * (Aᴴ * A) i i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.one_apply_ne hj])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simp only [Matrix.one_apply_eq, mul_one]; push_cast; ring
    calc
      ∫ ω, f ω ∂P
        = ∫ ω, ∑ i : Row, ∑ j : Row,
            (((Pu : ℂ)⁻¹) * (Aᴴ * A) i j) * (n ω j * star (n ω i)) ∂P :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∑ i : Row, ∑ j : Row,
            (((Pu : ℂ)⁻¹) * (Aᴴ * A) i j) * ∫ ω, n ω j * star (n ω i) ∂P := by
            rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
              MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int i j]
            exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
      _ = ∑ i : Row, ∑ j : Row,
            (((Pu : ℂ)⁻¹) * (Aᴴ * A) i j) * (((σ ^ 2 : ℝ) : ℂ) * (1 : Matrix Row Row ℂ) j i) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcov j i]
      _ = ((σ ^ 2 / Pu : ℝ) : ℂ) * Matrix.trace (Aᴴ * A) := by
            simp_rw [hinner, ← Finset.mul_sum]; rfl
      _ = ((σ ^ 2 / Pu : ℝ) : ℂ) * Matrix.trace (Φhatᴴ * Φhat)⁻¹ := by
            rw [Matrix.trace_mul_comm Aᴴ A]
            dsimp only [A]
            rw [lsEstimator_filter_mul_conjTranspose hGram]
  have hre : (∫ ω, f ω ∂P).re = ∫ ω, (f ω).re ∂P := by
    simpa only [RCLike.re_eq_complex_re] using (_root_.integral_re hf_int).symm
  change ∫ ω, (f ω).re ∂P = _
  rw [← hre, hint_c, Complex.re_ofReal_mul]

/-- Expected squared error of the LS estimator over circularly symmetric complex Gaussian noise
$\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$:
$\mathbb{E}\{\|\widehat{\mathbf{q}} - \mathbf{q}\|_2^2\} =
\frac{\sigma^2}{P_\mathrm{u}}
\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1})$. -/
theorem lsEstimator_mse_eq {Ω : Type*} [MeasurableSpace Ω] [Fintype Row] [Fintype Col]
    [DecidableEq Row] [DecidableEq Col]
    {P : MeasureTheory.Measure Ω} {Pu σ : ℝ} (hPu : 0 < Pu)
    {Φhat : Matrix Row Col ℂ} (hGram : (Φhatᴴ * Φhat).PosDef)
    (q : Col → ℂ) (n : Ω → Row → ℂ)
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix Row Row ℂ))) P) :
    ∫ ω, (star (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q) ⬝ᵥ
        (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q)).re ∂P =
      (σ ^ 2 / Pu) * (Matrix.trace (Φhatᴴ * Φhat)⁻¹).re := by
  have hC : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix Row Row ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg σ))
  refine lsEstimator_mse_eq_of_secondMoment hPu hGram q n
    (fun i j ↦ hn.integrable_mul_conj_properComplexGaussianMeasure_zero i j)
    (fun i j ↦ ?_)
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    hn.integral_mul_conj_properComplexGaussianMeasure_zero hC i j

/-- Norm-squared form of the expected LS estimation MSE over circularly symmetric complex
Gaussian noise $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$:
$\mathbb{E}\{\sum_j |\widehat{q}_j - q_j|^2\} =
\frac{\sigma^2}{P_\mathrm{u}}
\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1})$. -/
theorem lsEstimator_mse_norm_sq_eq {Ω : Type*} [MeasurableSpace Ω] [Fintype Row] [Fintype Col]
    [DecidableEq Row] [DecidableEq Col]
    {P : MeasureTheory.Measure Ω} {Pu σ : ℝ} (hPu : 0 < Pu)
    {Φhat : Matrix Row Col ℂ} (hGram : (Φhatᴴ * Φhat).PosDef)
    (q : Col → ℂ) (n : Ω → Row → ℂ)
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix Row Row ℂ))) P) :
    ∫ ω, ∑ j : Col,
        ‖lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) j - q j‖ ^ 2 ∂P =
      (σ ^ 2 / Pu) * (Matrix.trace (Φhatᴴ * Φhat)⁻¹).re := by
  have hpt (v : Col → ℂ) : (star v ⬝ᵥ v).re = ∑ j : Col, ‖v j‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [show (fun ω ↦ ∑ j : Col, ‖lsChannelEstimator Pu Φhat
        ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) j - q j‖ ^ 2) =
      fun ω ↦ (star (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q) ⬝ᵥ
        (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q)).re from
      funext fun ω ↦ (hpt _).symm]
  exact lsEstimator_mse_eq hPu hGram q n hn

end LeastSquaresEstimator

section TraceInverseInequality

variable {D : Type*}

/-- Diagonal entries of a Hermitian matrix have zero imaginary part. -/
theorem isHermitian_diag_im_zero {M : Matrix D D ℂ} (hM : M.IsHermitian) (j : D) :
    (M j j).im = 0 := by
  have hj : star (M j j) = M j j := congr_fun (congr_fun hM j) j
  have him : -(M j j).im = (M j j).im := congr_arg Complex.im hj
  linarith

/-- For a Hermitian positive-definite matrix $M \succ 0$, each diagonal entry of $M^{-1}$ is
bounded below by the reciprocal of the corresponding diagonal entry of $M$:
$(M^{-1})_{jj} \ge (M_{jj})^{-1}$. -/
theorem posDef_inv_diag_ge [Fintype D] [DecidableEq D]
    {M : Matrix D D ℂ} (hM : M.PosDef) (j : D) :
    ((M j j).re)⁻¹ ≤ (M⁻¹ j j).re := by
  let _ : Invertible M := hM.isUnit.invertible
  have hdiag_pos : 0 < (M j j).re := (Complex.pos_iff.mp hM.diag_pos).1
  have hdiag_im : (M j j).im = 0 := isHermitian_diag_im_zero hM.1 j
  have hinv_im : (M⁻¹ j j).im = 0 := isHermitian_diag_im_zero hM.inv.1 j
  let ej : D → ℂ := Pi.single j 1
  let y : D → ℂ := M⁻¹ *ᵥ ej
  have hcs := hM.star_dotProduct_mulVec_mul_le ej y
  have hMy : M *ᵥ y = ej := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hejMy : star ej ⬝ᵥ (M *ᵥ y) = 1 := by
    rw [hMy]
    simp [ej]
  have hejMej : star ej ⬝ᵥ (M *ᵥ ej) = M j j := by
    simp [ej]
  have hyMy : star y ⬝ᵥ (M *ᵥ y) = M⁻¹ j j := by
    rw [hMy]
    have hstar : star y = ej ᵥ* (M⁻¹)ᴴ := by
      dsimp [y]
      rw [Matrix.star_mulVec]
      simp [ej]
    rw [hstar, hM.inv.1]
    simp [ej, Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hejMy, hejMej, hyMy, star_one, one_mul] at hcs
  have hprod_eq : M j j * M⁻¹ j j = (((M j j).re * (M⁻¹ j j).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hdiag_im, hinv_im]
  rw [hprod_eq] at hcs
  have hreal_le : 1 ≤ (M⁻¹ j j).re * (M j j).re := by
    have h1 : 1 ≤ (M j j).re * (M⁻¹ j j).re := by exact_mod_cast hcs
    linarith [mul_comm (M j j).re (M⁻¹ j j).re]
  exact (inv_le_iff_one_le_mul₀ hdiag_pos).mpr hreal_le

/-- Equality holds in $(M^{-1})_{jj} \ge (M_{jj})^{-1}$ if and only if the $j$-th column
(equivalently row) of $M$ vanishes off the diagonal (`Appendix A` / Kay 1993). -/
theorem posDef_inv_diag_eq_iff [Fintype D] [DecidableEq D]
    {M : Matrix D D ℂ} (hM : M.PosDef) (j : D) :
    (M⁻¹ j j).re = ((M j j).re)⁻¹ ↔ ∀ i ≠ j, M i j = 0 := by
  let _ : Invertible M := hM.isUnit.invertible
  have hdiag_pos : 0 < (M j j).re := (Complex.pos_iff.mp hM.diag_pos).1
  have hdiag_im : (M j j).im = 0 := isHermitian_diag_im_zero hM.1 j
  have hinv_im : (M⁻¹ j j).im = 0 := isHermitian_diag_im_zero hM.inv.1 j
  have hMjj_eq : M j j = ((M j j).re : ℂ) := Complex.ext rfl hdiag_im
  have hMjj_ne : M j j ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hdiag_pos
    exact lt_irrefl 0 hdiag_pos
  have hinv_Mjj_eq : (M j j)⁻¹ = ((((M j j).re)⁻¹ : ℝ) : ℂ) := by
    conv_lhs => rw [hMjj_eq]
    exact (Complex.ofReal_inv (M j j).re).symm
  constructor
  · intro heq
    have hinv_eq : M⁻¹ j j = (M j j)⁻¹ := by
      apply Complex.ext
      · rw [heq, hinv_Mjj_eq, Complex.ofReal_re]
      · rw [hinv_im, hinv_Mjj_eq, Complex.ofReal_im]
    let ej : D → ℂ := Pi.single j 1
    let y : D → ℂ := M⁻¹ *ᵥ ej
    let z : D → ℂ := y - (M j j)⁻¹ • ej
    have hMy : M *ᵥ y = ej := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have hstar_y : star y = ej ᵥ* (M⁻¹)ᴴ := by
      dsimp [y]
      rw [Matrix.star_mulVec]
      simp [ej]
    have hyMy : star y ⬝ᵥ (M *ᵥ y) = M⁻¹ j j := by
      rw [hMy, hstar_y, hM.inv.1]
      simp [ej, Matrix.vecMul, dotProduct, Pi.single_apply]
    have hyMej : star y ⬝ᵥ (M *ᵥ ej) = 1 := by
      rw [hstar_y, hM.inv.1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
      simp [ej]
    have hejMy : star ej ⬝ᵥ (M *ᵥ y) = 1 := by
      rw [hMy]
      simp [ej]
    have hejMej : star ej ⬝ᵥ (M *ᵥ ej) = M j j := by
      simp [ej]
    have hstar_inv : star (M j j)⁻¹ = (M j j)⁻¹ := by
      rw [hinv_Mjj_eq, Complex.star_def, Complex.conj_ofReal]
    have hz : star z ⬝ᵥ (M *ᵥ z) = 0 := by
      dsimp [z]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul, hstar_inv]
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, hyMy, hyMej, hejMy, hejMej]
      rw [hinv_eq]
      field_simp [hMjj_ne]
      ring
    have hz0 : z = 0 := by
      by_contra hne
      have hpos := hM.dotProduct_mulVec_pos hne
      rw [hz] at hpos
      exact lt_irrefl 0 hpos
    have hy_eq : y = (M j j)⁻¹ • ej := sub_eq_zero.mp hz0
    have hMej_eq : ej = (M j j)⁻¹ • (M *ᵥ ej) := by
      calc
        ej = M *ᵥ y := hMy.symm
        _ = M *ᵥ ((M j j)⁻¹ • ej) := by rw [hy_eq]
        _ = (M j j)⁻¹ • (M *ᵥ ej) := Matrix.mulVec_smul _ _ _
    intro i hij
    have hi := congr_fun hMej_eq i
    have heji : ej i = 0 := Pi.single_eq_of_ne hij 1
    have hMeji : (M *ᵥ ej) i = M i j := by
      simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heji, Pi.smul_apply, smul_eq_mul, hMeji] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (inv_ne_zero hMjj_ne)
  · intro hcol
    let ej : D → ℂ := Pi.single j 1
    have hMej : M *ᵥ ej = M j j • ej := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      · simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply, hij, hcol i hij]
    have hej : ej = M j j • (M⁻¹ *ᵥ ej) := by
      calc
        ej = M⁻¹ *ᵥ (M *ᵥ ej) := by
            rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
        _ = M⁻¹ *ᵥ (M j j • ej) := by rw [hMej]
        _ = M j j • (M⁻¹ *ᵥ ej) := Matrix.mulVec_smul _ _ _
    have hj := congr_fun hej j
    have hejj : ej j = 1 := Pi.single_eq_same j 1
    have hinvj : (M⁻¹ *ᵥ ej) j = M⁻¹ j j := by
      simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hejj, Pi.smul_apply, smul_eq_mul, hinvj] at hj
    have hinv_eq : M⁻¹ j j = (M j j)⁻¹ := eq_inv_of_mul_eq_one_right hj.symm
    rw [hinv_eq, hinv_Mjj_eq, Complex.ofReal_re]

/-- Equality holds in $(M^{-1})_{jj} \ge (M_{jj})^{-1}$ whenever $M$ is diagonal. -/
theorem posDef_inv_diag_eq_of_isDiag [Fintype D] [DecidableEq D]
    {M : Matrix D D ℂ} (hM : M.PosDef) (hdiag : M.IsDiag) (j : D) :
    (M⁻¹ j j).re = ((M j j).re)⁻¹ :=
  (posDef_inv_diag_eq_iff hM j).mpr fun i' hij ↦ @hdiag i' j hij

/-- Harmonic-arithmetic mean trace-inverse inequality for a Hermitian positive-definite matrix
$M \in \mathbb{C}^{D \times D}$ with $D > 0$:
$\mathrm{Re}\,\mathrm{tr}(M^{-1}) \ge D^2 / \mathrm{Re}\,\mathrm{tr}(M)$. -/
theorem posDef_trace_inv_ge_sq_div_trace [Fintype D] [DecidableEq D] [Nonempty D]
    {M : Matrix D D ℂ} (hM : M.PosDef) :
    ((Fintype.card D : ℝ) ^ 2) / (Matrix.trace M).re ≤ (Matrix.trace M⁻¹).re := by
  have hpos : ∀ j : D, 0 < (M j j).re := fun j ↦ (Complex.pos_iff.mp hM.diag_pos).1
  have htr_pos : 0 < (Matrix.trace M).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset D)
    (fun j ↦ Real.sqrt (M j j).re) (fun j ↦ (Real.sqrt (M j j).re)⁻¹)
  have hlhs : ∑ j : D, Real.sqrt (M j j).re * (Real.sqrt (M j j).re)⁻¹ = (Fintype.card D : ℝ) := by
    have h1 : ∀ j : D, Real.sqrt (M j j).re * (Real.sqrt (M j j).re)⁻¹ = 1 := fun j ↦
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos j)).ne'
    simp [h1]
  have hrhs1 : ∑ j : D, (Real.sqrt (M j j).re) ^ 2 = (Matrix.trace M).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hpos j).le
  have hrhs2 : ∑ j : D, ((Real.sqrt (M j j).re)⁻¹) ^ 2 = ∑ j : D, ((M j j).re)⁻¹ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hpos j).le]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hinv_sum : ∑ j : D, ((M j j).re)⁻¹ ≤ (Matrix.trace M⁻¹).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_le_sum fun j _ ↦ posDef_inv_diag_ge hM j
  have hprod : (Fintype.card D : ℝ) ^ 2 ≤ (Matrix.trace M).re * (Matrix.trace M⁻¹).re :=
    hcs.trans (mul_le_mul_of_nonneg_left hinv_sum htr_pos.le)
  exact (div_le_iff₀ htr_pos).mpr (by linarith)

/-- Equality holds in $\mathrm{tr}(M^{-1}) \ge D^2 / \mathrm{tr}(M)$ when $M = c \mathbf{I}_D$
with $c > 0$. -/
theorem posDef_trace_inv_eq_of_smul_one [Fintype D] [DecidableEq D] [Nonempty D]
    {c : ℝ} (hc : 0 < c) :
    (((c : ℂ) • (1 : Matrix D D ℂ)).PosDef) ∧
      (Matrix.trace ((c : ℂ) • (1 : Matrix D D ℂ))⁻¹).re =
        ((Fintype.card D : ℝ) ^ 2) / (Matrix.trace ((c : ℂ) • (1 : Matrix D D ℂ))).re := by
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hM : ((c : ℂ) • (1 : Matrix D D ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hc, rfl⟩)
  refine ⟨hM, ?_⟩
  have hinv : ((c : ℂ) • (1 : Matrix D D ℂ))⁻¹ = ((c : ℂ)⁻¹) • (1 : Matrix D D ℂ) := by
    have hmul : ((c : ℂ) • (1 : Matrix D D ℂ)) * (((c : ℂ)⁻¹) • (1 : Matrix D D ℂ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hc_ne, one_smul]
    exact Matrix.inv_eq_right_inv hmul
  rw [hinv, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  have hcard : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, ← Complex.ofReal_inv]
  field_simp [hc.ne', hcard]

/-- Complete equality characterization in $\mathrm{tr}(M^{-1}) \ge D^2 / \mathrm{tr}(M)$ for
$M \succ 0$: equality holds if and only if $M = (\mathrm{tr}(M)/D) \mathbf{I}_D$. -/
theorem posDef_trace_inv_eq_iff_smul_one [Fintype D] [DecidableEq D] [Nonempty D]
    {M : Matrix D D ℂ} (hM : M.PosDef) :
    (Matrix.trace M⁻¹).re = ((Fintype.card D : ℝ) ^ 2) / (Matrix.trace M).re ↔
      M = (((Matrix.trace M).re / (Fintype.card D : ℝ) : ℝ) : ℂ) •
        (1 : Matrix D D ℂ) := by
  have hpos : ∀ j : D, 0 < (M j j).re := fun j ↦ (Complex.pos_iff.mp hM.diag_pos).1
  have htr_pos : 0 < (Matrix.trace M).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset D)
      (fun j ↦ Real.sqrt (M j j).re) (fun j ↦ (Real.sqrt (M j j).re)⁻¹)
    have hlhs : ∑ j : D, Real.sqrt (M j j).re * (Real.sqrt (M j j).re)⁻¹ =
        (Fintype.card D : ℝ) := by
      have h1 : ∀ j : D, Real.sqrt (M j j).re * (Real.sqrt (M j j).re)⁻¹ = 1 := fun j ↦
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos j)).ne'
      simp [h1]
    have hrhs1 : ∑ j : D, (Real.sqrt (M j j).re) ^ 2 = (Matrix.trace M).re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hpos j).le
    have hrhs2 : ∑ j : D, ((Real.sqrt (M j j).re)⁻¹) ^ 2 = ∑ j : D, ((M j j).re)⁻¹ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inv_pow, Real.sq_sqrt (hpos j).le]
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hinv_sum : ∑ j : D, ((M j j).re)⁻¹ ≤ (Matrix.trace M⁻¹).re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_le_sum fun j _ ↦ posDef_inv_diag_ge hM j
    have htr_prod : (Matrix.trace M).re * (Matrix.trace M⁻¹).re = (Fintype.card D : ℝ) ^ 2 := by
      rw [heq]
      field_simp [htr_pos.ne']
    have hsum_eq_tr : ∑ j : D, ((M j j).re)⁻¹ = (Matrix.trace M⁻¹).re := by
      apply le_antisymm hinv_sum
      by_contra! hlt
      have h2 := mul_lt_mul_of_pos_left hlt htr_pos
      linarith
    have hdiag_eq : ∀ j : D, (M⁻¹ j j).re = ((M j j).re)⁻¹ := by
      rw [Matrix.trace, Complex.re_sum] at hsum_eq_tr
      have hall := (Finset.sum_eq_sum_iff_of_le
        (fun j _ ↦ posDef_inv_diag_ge hM j)).mp hsum_eq_tr
      intro j
      exact (hall j (Finset.mem_univ j)).symm
    have hoff : ∀ j i : D, i ≠ j → M i j = 0 := fun j i hij ↦
      (posDef_inv_diag_eq_iff hM j).mp (hdiag_eq j) i hij
    let c : ℝ := (Matrix.trace M).re / (Fintype.card D : ℝ)
    have hsum_inv : ∑ j : D, ((M j j).re)⁻¹ = (Fintype.card D : ℝ) ^ 2 / (Matrix.trace M).re := by
      rw [hsum_eq_tr, heq]
    have hvar_sum : ∑ j : D, ((M j j).re - c) ^ 2 / (M j j).re = 0 := by
      have hterm : ∀ j : D, ((M j j).re - c) ^ 2 / (M j j).re =
          (M j j).re - 2 * c + c ^ 2 * ((M j j).re)⁻¹ := by
        intro j
        field_simp [(hpos j).ne']
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have htr_diag : ∑ j : D, (M j j).re = (Matrix.trace M).re := by
        rw [Matrix.trace, Complex.re_sum]
        rfl
      rw [htr_diag, hsum_inv]
      dsimp [c]
      field_simp [htr_pos.ne', hcard_pos.ne']
      ring
    have hvar_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ div_nonneg (sq_nonneg _) (hpos j).le)).mp hvar_sum
    have hdiag_const : ∀ j : D, (M j j).re = c := by
      intro j
      have hj := hvar_zero j (Finset.mem_univ j)
      have hsq0 : ((M j j).re - c) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hj).resolve_right (hpos j).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact Complex.ext (hdiag_const i) (isHermitian_diag_im_zero hM.1 i)
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      exact hoff j i hij
  · intro hMeq
    have hc_pos : 0 < (Matrix.trace M).re / (Fintype.card D : ℝ) := div_pos htr_pos hcard_pos
    have h1 := (posDef_trace_inv_eq_of_smul_one (D := D) hc_pos).2
    conv_lhs => rw [hMeq]
    conv_rhs => rw [hMeq]
    exact h1

end TraceInverseInequality

section LemmaOne

variable {N K Mbar G₂ T₁ : Type*}

/-- Unit-modulus pilot constraint $|[\bar{\mathbf{x}}_t]_k| = 1$ for all $t, k$. -/
def IsUnitModulusPilot (xbar : T₁ → K → ℂ) : Prop :=
  ∀ t k, ‖xbar t k‖ = 1

theorem isUnitModulusPilot_iff (xbar : T₁ → K → ℂ) :
    IsUnitModulusPilot xbar ↔ ∀ t k, ‖xbar t k‖ = 1 :=
  Iff.rfl

/-- Unitary tile pattern constraint $\mathbf{\Phi}_{t,i}^H \mathbf{\Phi}_{t,i} = \mathbf{I}$
for all time slots $t$ and tiles $i$. -/
def IsUnitaryTileSequence [Fintype Mbar] [DecidableEq Mbar]
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) : Prop :=
  ∀ t i, (Φtile t i)ᴴ * Φtile t i = 1

theorem isUnitaryTileSequence_iff [Fintype Mbar] [DecidableEq Mbar]
    (Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ) :
    IsUnitaryTileSequence Φtile ↔ ∀ t i, (Φtile t i)ᴴ * Φtile t i = 1 :=
  Iff.rfl

private theorem trace_conjTranspose_mul_self_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) :
    Matrix.trace (Mᴴ * M) = ∑ a : α, ∑ b : β, (‖M a b‖ : ℂ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul']
  rw [Finset.sum_comm]

/-- Trace of the Gram matrix $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}}$ under unit-modulus
pilots, unitary tile patterns, and $T_1 = K \bar{M}^2 G_2$:
$\mathrm{tr}(\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}}) = N K^2 G_2^2 \bar{M}^3$. -/
theorem stackedSensingMatrix_gram_trace [Fintype N] [Fintype K] [Fintype Mbar] [Fintype G₂]
    [Fintype T₁] [DecidableEq N] [DecidableEq Mbar]
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (hT₁ : Fintype.card T₁ = Fintype.card K * Fintype.card Mbar ^ 2 * Fintype.card G₂)
    (hx : IsUnitModulusPilot xbar) (hΦ : IsUnitaryTileSequence Φtile) :
    Matrix.trace
      ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ * stackedSensingMatrix (N := N) Φtile xbar) =
      ((Fintype.card N * Fintype.card K ^ 2 * Fintype.card G₂ ^ 2 * Fintype.card Mbar ^ 3 : ℕ) :
        ℂ) := by
  rw [trace_conjTranspose_mul_self_eq]
  have hsum_col : ∀ f : (G₂ × (Mbar × Mbar)) × (K × N) → ℂ,
      ∑ col : (G₂ × (Mbar × Mbar)) × (K × N), f col =
        ∑ ia : G₂ × (Mbar × Mbar), ∑ k : K, ∑ n' : N, f (ia, (k, n')) := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ia _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hrow : ∀ (t : T₁) (n : N),
      ∑ col : (G₂ × (Mbar × Mbar)) × (K × N),
        (‖stackedSensingMatrix (N := N) Φtile xbar (t, n) col‖ : ℂ) ^ 2 =
      ((Fintype.card K * Fintype.card G₂ * Fintype.card Mbar : ℕ) : ℂ) := by
    intro t n
    rw [hsum_col]
    have hinner : ∀ ia : G₂ × (Mbar × Mbar),
        ∑ k : K, ∑ n' : N,
          (‖stackedSensingMatrix (N := N) Φtile xbar (t, n) (ia, (k, n'))‖ : ℂ) ^ 2 =
        (Fintype.card K : ℂ) * (‖tilePatternVec (Φtile t) ia‖ : ℂ) ^ 2 := by
      intro ia
      have hn' : ∀ k : K,
          ∑ n' : N,
            (‖stackedSensingMatrix (N := N) Φtile xbar (t, n) (ia, (k, n'))‖ : ℂ) ^ 2 =
          (‖tilePatternVec (Φtile t) ia‖ : ℂ) ^ 2 := by
        intro k
        have hstep : ∀ n' : N,
            (‖stackedSensingMatrix (N := N) Φtile xbar (t, n) (ia, (k, n'))‖ : ℂ) ^ 2 =
              if n = n' then (‖tilePatternVec (Φtile t) ia‖ : ℂ) ^ 2 else 0 := by
          intro n'
          simp only [stackedSensingMatrix_apply, slotSensingMatrix_apply]
          by_cases hnn' : n = n'
          · subst hnn'
            simp [hx t k]
          · simp [hnn']
        simp_rw [hstep]
        simp
      simp_rw [hn']
      simp
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    have htile_sum :
        ∑ i : G₂, ∑ ab : Mbar × Mbar, (‖tilePatternVec (Φtile t) (i, ab)‖ : ℂ) ^ 2 =
          ((Fintype.card G₂ * Fintype.card Mbar : ℕ) : ℂ) := by
      have hi : ∀ i : G₂,
          ∑ ab : Mbar × Mbar, (‖Matrix.vec (Φtile t i) ab‖ : ℂ) ^ 2 = (Fintype.card Mbar : ℂ) := by
        intro i
        have htr := trace_conjTranspose_mul_self_eq (Φtile t i)
        rw [hΦ t i, Matrix.trace_one] at htr
        rw [Fintype.sum_prod_type]
        change ∑ b : Mbar, ∑ a : Mbar, (‖Φtile t i a b‖ : ℂ) ^ 2 = (Fintype.card Mbar : ℂ)
        rw [Finset.sum_comm, ← htr]
      simp_rw [tilePatternVec_apply, hi]
      simp
    rw [htile_sum]
    push_cast
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  simp [hT₁]
  ring

private theorem card_sensingIndex_cast_eq (N K Mbar G₂ : Type*)
    [Fintype N] [Fintype K] [Fintype Mbar] [Fintype G₂] :
    (Fintype.card ((G₂ × (Mbar × Mbar)) × (K × N)) : ℝ) =
      (Fintype.card N : ℝ) * (Fintype.card K : ℝ) * (Fintype.card Mbar : ℝ) ^ 2 *
        (Fintype.card G₂ : ℝ) := by
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

private theorem stackedSensingMatrix_gram_trace_re [Fintype N] [Fintype K] [Fintype Mbar]
    [Fintype G₂] [Fintype T₁] [DecidableEq N] [DecidableEq Mbar]
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (hT₁ : Fintype.card T₁ = Fintype.card K * Fintype.card Mbar ^ 2 * Fintype.card G₂)
    (hx : IsUnitModulusPilot xbar) (hΦ : IsUnitaryTileSequence Φtile) :
    (Matrix.trace
      ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
        stackedSensingMatrix (N := N) Φtile xbar)).re =
      ((Fintype.card N * Fintype.card K ^ 2 * Fintype.card G₂ ^ 2 * Fintype.card Mbar ^ 3 : ℕ) :
        ℝ) := by
  exact_mod_cast congr_arg Complex.re (stackedSensingMatrix_gram_trace (N := N) hT₁ hx hΦ)

/-- **Lemma 1 (Lower bound)**: Under unit-modulus pilots, unitary tile patterns, and
$T_1 = K \bar{M}^2 G_2$, any positive-definite sensing Gram matrix satisfies
$\mathrm{Re}\,\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) \ge N\bar{M}$.
-/
theorem lemma1_mse_lower_bound [Fintype N] [Fintype K] [Fintype Mbar] [Fintype G₂] [Fintype T₁]
    [DecidableEq N] [DecidableEq K] [DecidableEq Mbar] [DecidableEq G₂]
    [Nonempty N] [Nonempty K] [Nonempty Mbar] [Nonempty G₂]
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (hT₁ : Fintype.card T₁ = Fintype.card K * Fintype.card Mbar ^ 2 * Fintype.card G₂)
    (hx : IsUnitModulusPilot xbar) (hΦ : IsUnitaryTileSequence Φtile)
    (hGram :
      ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
        stackedSensingMatrix (N := N) Φtile xbar).PosDef) :
    ((Fintype.card N * Fintype.card Mbar : ℕ) : ℝ) ≤
      (Matrix.trace
        ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
          stackedSensingMatrix (N := N) Φtile xbar)⁻¹).re := by
  have htr_re := stackedSensingMatrix_gram_trace_re (N := N) hT₁ hx hΦ
  have hbound := posDef_trace_inv_ge_sq_div_trace hGram
  rw [htr_re, card_sensingIndex_cast_eq] at hbound
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM : (Fintype.card Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG : (Fintype.card G₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq :
      ((Fintype.card N : ℝ) * (Fintype.card K : ℝ) * (Fintype.card Mbar : ℝ) ^ 2 *
          (Fintype.card G₂ : ℝ)) ^ 2 /
        ((Fintype.card N * Fintype.card K ^ 2 * Fintype.card G₂ ^ 2 * Fintype.card Mbar ^ 3 : ℕ) :
          ℝ) =
      ((Fintype.card N * Fintype.card Mbar : ℕ) : ℝ) := by
    push_cast
    field_simp [hN, hK, hM, hG]
  rwa [heq] at hbound

/-- **Lemma 1 (Equality & Remark 4 matched-filter form)**: Whenever
$\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} = K \bar{M} G_2 \mathbf{I}_{NK\bar{M}^2 G_2}$,
the Gram matrix is positive definite, $\mathrm{tr}((\widehat{\mathbf{\Phi}}^H
\widehat{\mathbf{\Phi}})^{-1}) = N\bar{M}$ attains the lower bound, and for $P_\mathrm{u} > 0$
the LS estimator simplifies without matrix inversion to
$\widehat{\mathbf{q}} = (\sqrt{P_\mathrm{u}} K \bar{M} G_2)^{-1} \widehat{\mathbf{\Phi}}^H
\mathbf{y}$. -/
theorem lemma1_mse_eq_of_scaled_unitary [Fintype N] [Fintype K] [Fintype Mbar] [Fintype G₂]
    [Fintype T₁] [DecidableEq N] [DecidableEq K] [DecidableEq Mbar] [DecidableEq G₂]
    [Nonempty N] [Nonempty K] [Nonempty Mbar] [Nonempty G₂]
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (horth : (stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
      stackedSensingMatrix (N := N) Φtile xbar =
      (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N)) ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ)) :
    ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
        stackedSensingMatrix (N := N) Φtile xbar).PosDef ∧
      (Matrix.trace
        ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
          stackedSensingMatrix (N := N) Φtile xbar)⁻¹).re =
        ((Fintype.card N * Fintype.card Mbar : ℕ) : ℝ) ∧
      ∀ {Pu : ℝ}, 0 < Pu → ∀ (y : T₁ × N → ℂ),
        lsChannelEstimator Pu (stackedSensingMatrix (N := N) Φtile xbar) y =
          (((Real.sqrt Pu : ℂ) *
            ((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℂ))⁻¹) •
              ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *ᵥ y) := by
  let c : ℝ := (Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ)
  have hc_pos : 0 < c := by
    dsimp [c]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
      Fintype.card_pos)
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  obtain ⟨hpos, htr⟩ := posDef_trace_inv_eq_of_smul_one
    (D := (G₂ × (Mbar × Mbar)) × (K × N)) hc_pos
  have horth' : (stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
      stackedSensingMatrix (N := N) Φtile xbar =
      (c : ℂ) • (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N))
        ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ) := by
    simpa [c] using horth
  refine ⟨horth' ▸ hpos, ?_, ?_⟩
  · rw [horth', htr]
    have hcard := card_sensingIndex_cast_eq N K Mbar G₂
    rw [hcard, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, hcard]
    dsimp [c]
    have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hM : (Fintype.card Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hG : (Fintype.card G₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    field_simp [hN, hK, hM, hG]
  · intro Pu _hPu y
    have hinv : ((c : ℂ) • (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N))
        ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ))⁻¹ = ((c : ℂ)⁻¹) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hc_ne, one_smul]
    rw [lsChannelEstimator_def, horth', hinv, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, smul_smul, mul_inv]
    rfl

/-- **Lemma 1 (Square right-Gram equality)**: When $T_1 = K \bar{M}^2 G_2$ (making
$\widehat{\mathbf{\Phi}}$ square) and $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} =
K \bar{M} G_2 \mathbf{I}$, the right Gram matrix also satisfies
$\widehat{\mathbf{\Phi}} \widehat{\mathbf{\Phi}}^H = K \bar{M} G_2 \mathbf{I}$. -/
theorem lemma1_gram_right_eq_of_scaled_unitary [Fintype N] [Fintype K] [Fintype Mbar] [Fintype G₂]
    [Fintype T₁] [DecidableEq N] [DecidableEq K] [DecidableEq Mbar] [DecidableEq G₂]
    [DecidableEq T₁] [Nonempty K] [Nonempty Mbar] [Nonempty G₂]
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (hT₁ : Fintype.card T₁ = Fintype.card K * Fintype.card Mbar ^ 2 * Fintype.card G₂)
    (horth : (stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
      stackedSensingMatrix (N := N) Φtile xbar =
      (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N)) ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ)) :
    stackedSensingMatrix (N := N) Φtile xbar *
      (stackedSensingMatrix (N := N) Φtile xbar)ᴴ =
      (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
        (1 : Matrix (T₁ × N) (T₁ × N) ℂ) := by
  let Row := T₁ × N
  let Col := (G₂ × (Mbar × Mbar)) × (K × N)
  have hcard : Fintype.card Row = Fintype.card Col := by
    simp only [Row, Col, Fintype.card_prod, hT₁]
    ring
  let e : Row ≃ Col := Fintype.equivOfCardEq hcard
  let Φhat : Matrix Row Col ℂ := stackedSensingMatrix (N := N) Φtile xbar
  let A : Matrix Col Col ℂ := Φhat.submatrix e.symm id
  let c : ℂ := ((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ)
  have hc_pos : 0 < Fintype.card K * Fintype.card Mbar * Fintype.card G₂ :=
    Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hc_pos.ne')
  have hA_left : Aᴴ * A = c • (1 : Matrix Col Col ℂ) := by
    ext c₁ c₂
    have hsum : (Aᴴ * A) c₁ c₂ = (Φhatᴴ * Φhat) c₁ c₂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.submatrix_apply, id_eq]
      exact e.symm.sum_comp fun r ↦ star (Φhat r c₁) * Φhat r c₂
    rw [hsum]
    exact congr_fun (congr_fun horth c₁) c₂
  let U : Matrix Col Col ℂ := c⁻¹ • Aᴴ
  have hmulL : U * A = 1 := by
    dsimp [U]
    rw [Matrix.smul_mul, hA_left, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hmulR : A * U = 1 := mul_eq_one_comm.mp hmulL
  have hA_right : A * Aᴴ = c • (1 : Matrix Col Col ℂ) := by
    dsimp [U] at hmulR
    rw [Matrix.mul_smul] at hmulR
    calc
      A * Aᴴ = c • (c⁻¹ • (A * Aᴴ)) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      _ = c • (1 : Matrix Col Col ℂ) := by rw [hmulR]
  ext r₁ r₂
  have hmul : (Φhat * Φhatᴴ) r₁ r₂ = (A * Aᴴ) (e r₁) (e r₂) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.submatrix_apply]
  rw [hmul, hA_right, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h12 : r₁ = r₂
  · simp [h12, c]
  · simp [h12, e.injective.ne h12]

/-- **Lemma 1 (Necessary and sufficient scaled-unitary equality characterization)**:
Under unit-modulus pilots, unitary tile patterns, and $T_1 = K \bar{M}^2 G_2$ with
$\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} \succ 0$, equality
$\mathrm{Re}\,\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) =
N\bar{M}$ holds if and only if
$\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} =
\widehat{\mathbf{\Phi}} \widehat{\mathbf{\Phi}}^H = K\bar{M} G_2 \mathbf{I}$. -/
theorem lemma1_mse_eq_iff_scaled_unitary [Fintype N] [Fintype K] [Fintype Mbar] [Fintype G₂]
    [Fintype T₁] [DecidableEq N] [DecidableEq K] [DecidableEq Mbar] [DecidableEq G₂]
    [DecidableEq T₁] [Nonempty N] [Nonempty K] [Nonempty Mbar] [Nonempty G₂]
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (hT₁ : Fintype.card T₁ = Fintype.card K * Fintype.card Mbar ^ 2 * Fintype.card G₂)
    (hx : IsUnitModulusPilot xbar) (hΦ : IsUnitaryTileSequence Φtile)
    (hGram :
      ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
        stackedSensingMatrix (N := N) Φtile xbar).PosDef) :
    (Matrix.trace
      ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
        stackedSensingMatrix (N := N) Φtile xbar)⁻¹).re =
        ((Fintype.card N * Fintype.card Mbar : ℕ) : ℝ) ↔
      ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
          stackedSensingMatrix (N := N) Φtile xbar =
        (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
          (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N))
            ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ) ∧
       stackedSensingMatrix (N := N) Φtile xbar *
          (stackedSensingMatrix (N := N) Φtile xbar)ᴴ =
        (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
          (1 : Matrix (T₁ × N) (T₁ × N) ℂ)) := by
  constructor
  · intro heq
    have htr_re := stackedSensingMatrix_gram_trace_re (N := N) hT₁ hx hΦ
    have hcard := card_sensingIndex_cast_eq N K Mbar G₂
    have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hM : (Fintype.card Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hG : (Fintype.card G₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hdiv_eq :
        ((Fintype.card ((G₂ × (Mbar × Mbar)) × (K × N)) : ℝ) ^ 2) /
          (Matrix.trace
            ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
              stackedSensingMatrix (N := N) Φtile xbar)).re =
          ((Fintype.card N * Fintype.card Mbar : ℕ) : ℝ) := by
      rw [htr_re, hcard]
      push_cast
      field_simp [hN, hK, hM, hG]
    have hmean_eq :
        (Matrix.trace
            ((stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
              stackedSensingMatrix (N := N) Φtile xbar)).re /
          (Fintype.card ((G₂ × (Mbar × Mbar)) × (K × N)) : ℝ) =
          ((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) := by
      rw [htr_re, hcard]
      push_cast
      field_simp [hN, hK, hM, hG]
    have hsmul := (posDef_trace_inv_eq_iff_smul_one hGram).mp (heq.trans hdiv_eq.symm)
    rw [hmean_eq] at hsmul
    exact ⟨hsmul, lemma1_gram_right_eq_of_scaled_unitary (N := N) hT₁ hsmul⟩
  · intro h
    exact (lemma1_mse_eq_of_scaled_unitary (N := N) h.1).2.1

private def uncurryCLE (T₁ N : Type*) : (T₁ → N → ℂ) ≃L[ℝ] (T₁ × N → ℂ) where
  toFun := Function.uncurry
  invFun := Function.curry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun t ↦ continuous_pi fun j ↦ continuous_apply (t, j)

private def blockEmb (T₁ N : Type*) [DecidableEq T₁] (t : T₁) :
    (N → ℂ) →L[ℝ] (T₁ × N → ℂ) where
  toFun v p := if p.1 = t then v p.2 else 0
  map_add' _ _ := by ext p; by_cases hp : p.1 = t <;> simp [hp]
  map_smul' _ _ := by ext p; by_cases hp : p.1 = t <;> simp [hp]
  cont := continuous_pi fun p ↦ by
    by_cases hp : p.1 = t
    · simp only [hp, ↓reduceIte]; exact continuous_apply p.2
    · simp only [hp, ↓reduceIte]; exact continuous_const

private def restrictSlot (T₁ N : Type*) (t : T₁) : (T₁ × N → ℂ) →L[ℝ] (N → ℂ) where
  toFun z j := z (t, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (t, j)

private def coordProj {ι : Type*} (r : ι) : (ι → ℂ) →L[ℝ] ℂ where
  toFun z := z r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply r

section

open scoped ProbabilityTheory

private lemma properComplexGaussianMeasure_cov_re_im_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {p q : ι} (hCpq : C p q = 0) :
    cov[fun z : ι → ℂ ↦ (z p).re, fun z ↦ (z q).re;
      TauCeti.Probability.properComplexGaussianMeasure 0 C] = 0 ∧
    cov[fun z : ι → ℂ ↦ (z p).im, fun z ↦ (z q).im;
      TauCeti.Probability.properComplexGaussianMeasure 0 C] = 0 ∧
    cov[fun z : ι → ℂ ↦ (z p).re, fun z ↦ (z q).im;
      TauCeti.Probability.properComplexGaussianMeasure 0 C] = 0 ∧
    cov[fun z : ι → ℂ ↦ (z p).im, fun z ↦ (z q).re;
      TauCeti.Probability.properComplexGaussianMeasure 0 C] = 0 := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) C
  have hmem (L : ℂ →L[ℝ] ℝ) (r : ι) : MeasureTheory.MemLp (fun z : ι → ℂ ↦ L (z r)) 2 μ := by
    change MeasureTheory.MemLp (L.comp (coordProj r)) 2 μ
    exact ProbabilityTheory.IsGaussian.memLp_dual μ _ 2 (by simp)
  have hmean (L : ℂ →L[ℝ] ℝ) (r : ι) : ∫ z : ι → ℂ, L (z r) ∂μ = 0 := by
    have h := L.integral_comp_comm ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      0 C r 1 (by simp)).integrable le_rfl)
    rw [h, ProbabilityTheory.integral_single_properComplexGaussianMeasure_zero C r, map_zero]
  have hconj_int := ProbabilityTheory.integrable_mul_conj_properComplexGaussianMeasure 0 C p q
  have hmul_int := ProbabilityTheory.integrable_mul_properComplexGaussianMeasure 0 C p q
  have hconj_val : ∫ z : ι → ℂ, z p * star (z q) ∂μ = 0 := by
    simpa only [Pi.zero_apply, zero_mul, zero_add, hCpq] using
      ProbabilityTheory.integral_mul_conj_properComplexGaussianMeasure (0 : ι → ℂ) hC p q
  have hmul_val : ∫ z : ι → ℂ, z p * z q ∂μ = 0 := by
    simpa only [Pi.zero_apply, zero_mul] using
      ProbabilityTheory.integral_mul_properComplexGaussianMeasure (0 : ι → ℂ) hC p q
  have hre0 {f : (ι → ℂ) → ℂ} (hf : MeasureTheory.Integrable f μ) (h0 : ∫ z, f z ∂μ = 0) :
      ∫ z, (f z).re ∂μ = 0 := by
    simpa only [RCLike.re_eq_complex_re, h0, Complex.zero_re] using _root_.integral_re hf
  have him0 {f : (ι → ℂ) → ℂ} (hf : MeasureTheory.Integrable f μ) (h0 : ∫ z, f z ∂μ = 0) :
      ∫ z, (f z).im ∂μ = 0 := by
    simpa only [RCLike.im_eq_complex_im, h0, Complex.zero_im] using _root_.integral_im hf
  have hconj_re_int : MeasureTheory.Integrable (fun z : ι → ℂ ↦ (z p * star (z q)).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using hconj_int.re
  have hconj_im_int : MeasureTheory.Integrable (fun z : ι → ℂ ↦ (z p * star (z q)).im) μ := by
    simpa only [RCLike.im_eq_complex_im] using hconj_int.im
  have hmul_re_int : MeasureTheory.Integrable (fun z : ι → ℂ ↦ (z p * z q).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using hmul_int.re
  have hmul_im_int : MeasureTheory.Integrable (fun z : ι → ℂ ↦ (z p * z q).im) μ := by
    simpa only [RCLike.im_eq_complex_im] using hmul_int.im
  have hzero_lin (L₁ L₂ : ℂ →L[ℝ] ℝ) {a b : (ι → ℂ) → ℝ}
      (ha : MeasureTheory.Integrable a μ) (hb : MeasureTheory.Integrable b μ)
      (ha0 : ∫ z, a z ∂μ = 0) (hb0 : ∫ z, b z ∂μ = 0) (c : ℝ)
      (hpt : ∀ z, L₁ (z p) * L₂ (z q) = (2⁻¹ : ℝ) * (a z + c * b z)) :
      cov[fun z : ι → ℂ ↦ L₁ (z p), fun z ↦ L₂ (z q); μ] = 0 := by
    rw [ProbabilityTheory.covariance_eq_sub (hmem L₁ p) (hmem L₂ q),
      hmean L₁ p, hmean L₂ q, mul_zero, sub_zero]
    change ∫ z : ι → ℂ, L₁ (z p) * L₂ (z q) ∂μ = 0
    rw [show (fun z : ι → ℂ ↦ L₁ (z p) * L₂ (z q)) = fun z ↦ (2⁻¹ : ℝ) * (a z + c * b z) from
        funext hpt,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_add ha (hb.const_mul c),
      MeasureTheory.integral_const_mul, ha0, hb0, mul_zero, add_zero, mul_zero]
  refine ⟨hzero_lin Complex.reCLM Complex.reCLM hconj_re_int hmul_re_int
      (hre0 hconj_int hconj_val) (hre0 hmul_int hmul_val) 1 fun z ↦ by
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]; ring,
    hzero_lin Complex.imCLM Complex.imCLM hconj_re_int hmul_re_int
      (hre0 hconj_int hconj_val) (hre0 hmul_int hmul_val) (-1) fun z ↦ by
      simp only [Complex.imCLM_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]; ring,
    hzero_lin Complex.reCLM Complex.imCLM hmul_im_int hconj_im_int
      (him0 hmul_int hmul_val) (him0 hconj_int hconj_val) (-1) fun z ↦ by
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]; ring,
    hzero_lin Complex.imCLM Complex.reCLM hmul_im_int hconj_im_int
      (him0 hmul_int hmul_val) (him0 hconj_int hconj_val) 1 fun z ↦ by
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]; ring⟩

private lemma strongDual_fun_apply_eq_sum {N : Type*} [Fintype N] [DecidableEq N]
    (g : StrongDual ℝ (N → ℂ)) (v : N → ℂ) :
    g v = ∑ j : N, (g (Pi.single j (1 : ℂ) : N → ℂ) * (v j).re +
      g (Pi.single j Complex.I : N → ℂ) * (v j).im) := by
  have hv : v = ∑ j : N,
      ((v j).re • (Pi.single j (1 : ℂ) : N → ℂ) +
        (v j).im • (Pi.single j Complex.I : N → ℂ)) := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp only [Pi.single_eq_same, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [hv]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Independent identically distributed per-slot noise vectors
$\mathbf{n}_t \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$ stack to a joint
proper complex Gaussian noise vector $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2
\mathbf{I}_{T_1 N})$. -/
theorem hasLaw_uncurry_of_iIndepFun_properComplexGaussianMeasure {Ω T₁ N : Type*}
    [MeasurableSpace Ω] [Fintype T₁] [DecidableEq T₁] [Fintype N] [DecidableEq N]
    {P : MeasureTheory.Measure Ω} {σ : ℝ} {n : Ω → T₁ → N → ℂ}
    (hn_law : ∀ t : T₁, ProbabilityTheory.HasLaw (fun ω ↦ n ω t)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix N N ℂ))) P)
    (hn_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ n ω t) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ Function.uncurry (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (T₁ × N) (T₁ × N) ℂ))) P := by
  have _ : MeasureTheory.IsProbabilityMeasure P := hn_indep.isProbabilityMeasure
  have h_gauss_uncurry :
      ProbabilityTheory.HasGaussianLaw (fun ω ↦ Function.uncurry (n ω)) P :=
    (hn_indep.hasGaussianLaw fun t ↦ (hn_law t).hasGaussianLaw).map_equiv (uncurryCLE T₁ N)
  refine ⟨h_gauss_uncurry.aemeasurable, ?_⟩
  let μN : MeasureTheory.Measure (N → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix N N ℂ))
  let Cprod : Matrix (T₁ × N) (T₁ × N) ℂ :=
    ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (T₁ × N) (T₁ × N) ℂ)
  have hCprod : Cprod.PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg σ))
  let μ : MeasureTheory.Measure (T₁ × N → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0 Cprod
  let μ₁ : MeasureTheory.Measure (T₁ × N → ℂ) := P.map (fun ω ↦ Function.uncurry (n ω))
  have _ : ProbabilityTheory.IsGaussian μ₁ := h_gauss_uncurry.isGaussian_map
  have hmean₁ : ∫ z, z ∂μ₁ = 0 := by
    funext ⟨t, j⟩
    have hproj := (coordProj (t, j)).integral_comp_id_comm
      (ProbabilityTheory.IsGaussian.integrable_id (μ := μ₁))
    change (coordProj (t, j)) (∫ z, z ∂μ₁) = 0
    rw [← hproj]
    change ∫ z : T₁ × N → ℂ, z (t, j) ∂(P.map (fun ω ↦ Function.uncurry (n ω))) = 0
    rw [MeasureTheory.integral_map h_gauss_uncurry.aemeasurable
      (continuous_apply (t, j)).aestronglyMeasurable]
    exact ((hn_law t).integral_comp (continuous_apply j).aestronglyMeasurable).trans
      (ProbabilityTheory.integral_single_properComplexGaussianMeasure_zero _ j)
  refine ProbabilityTheory.IsGaussian.ext_covarianceBilinDual
    (hmean₁.trans (TauCeti.Probability.integral_id_properComplexGaussianMeasure 0 Cprod).symm) ?_
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_of_isSymm
    ProbabilityTheory.isPosSemidef_covarianceBilinDual.isSymm
    ProbabilityTheory.isPosSemidef_covarianceBilinDual.isSymm fun L ↦ ?_
  simp only [ContinuousLinearMap.toBilinForm_apply]
  rw [ProbabilityTheory.covarianceBilinDual_self_eq_variance
      (ProbabilityTheory.IsGaussian.memLp_two_id (μ := μ₁)) L,
    ProbabilityTheory.covarianceBilinDual_self_eq_variance
      (ProbabilityTheory.IsGaussian.memLp_two_id (μ := μ)) L]
  have hL_decomp (z : T₁ × N → ℂ) :
      L z = ∑ t : T₁, (L.comp (blockEmb T₁ N t)) (restrictSlot T₁ N t z) := by
    have hz : z = ∑ t : T₁, blockEmb T₁ N t (restrictSlot T₁ N t z) := by
      ext ⟨t₀, j₀⟩
      simp only [Finset.sum_apply, blockEmb, restrictSlot, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ by simp [ht.symm])
        (fun h ↦ (h (Finset.mem_univ t₀)).elim)]
      simp
    conv_lhs => rw [hz]
    rw [map_sum]; rfl
  let X (t : T₁) (ω : Ω) : ℝ := (L.comp (blockEmb T₁ N t)) (n ω t)
  have hX_mem : ∀ t ∈ (Finset.univ : Finset T₁), MeasureTheory.MemLp (X t) 2 P := fun t _ ↦
    (hn_law t).memLp_comp
      (ProbabilityTheory.IsGaussian.memLp_dual μN (L.comp (blockEmb T₁ N t)) 2 (by simp))
  have hX_indep : Set.Pairwise (↑(Finset.univ : Finset T₁)) fun t₁ t₂ ↦
      ProbabilityTheory.IndepFun (X t₁) (X t₂) P := fun t₁ _ t₂ _ ht₁₂ ↦
    (hn_indep.indepFun ht₁₂).comp
      (L.comp (blockEmb T₁ N t₁)).continuous.measurable
      (L.comp (blockEmb T₁ N t₂)).continuous.measurable
  have hL_eq_X : (L ∘ fun ω ↦ Function.uncurry (n ω)) = ∑ t : T₁, X t := by
    funext ω; rw [Function.comp_apply, Finset.sum_apply]; exact hL_decomp (Function.uncurry (n ω))
  have hvar₁ : Var[L; μ₁] = ∑ t : T₁, Var[L.comp (blockEmb T₁ N t); μN] := by
    dsimp only [μ₁, μN]
    rw [ProbabilityTheory.variance_map L.continuous.aemeasurable h_gauss_uncurry.aemeasurable,
      hL_eq_X, ProbabilityTheory.IndepFun.variance_sum hX_mem hX_indep]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← (hn_law t).map_eq, ProbabilityTheory.variance_map
      (L.comp (blockEmb T₁ N t)).continuous.aemeasurable (hn_law t).aemeasurable]
    rfl
  let Y (t : T₁) (z : T₁ × N → ℂ) : ℝ := (L.comp (blockEmb T₁ N t)) (restrictSlot T₁ N t z)
  have hY_mem (t : T₁) : MeasureTheory.MemLp (Y t) 2 μ := by
    change MeasureTheory.MemLp ((L.comp (blockEmb T₁ N t)).comp (restrictSlot T₁ N t)) 2 μ
    exact ProbabilityTheory.IsGaussian.memLp_dual μ _ 2 (by simp)
  have hcoord_mem (L' : ℂ →L[ℝ] ℝ) (p : T₁ × N) :
      MeasureTheory.MemLp (fun z : T₁ × N → ℂ ↦ L' (z p)) 2 μ := by
    change MeasureTheory.MemLp (L'.comp (coordProj p)) 2 μ
    exact ProbabilityTheory.IsGaussian.memLp_dual μ _ 2 (by simp)
  have hcov_off (t₁ t₂ : T₁) (ht : t₁ ≠ t₂) : cov[Y t₁, Y t₂; μ] = 0 := by
    let g₁ := L.comp (blockEmb T₁ N t₁); let g₂ := L.comp (blockEmb T₁ N t₂)
    let a₁ (j₁ : N) (z : T₁ × N → ℂ) := g₁ (Pi.single j₁ (1 : ℂ) : N → ℂ) * (z (t₁, j₁)).re
    let b₁ (j₁ : N) (z : T₁ × N → ℂ) :=
      g₁ (Pi.single j₁ Complex.I : N → ℂ) * (z (t₁, j₁)).im
    let a₂ (j₂ : N) (z : T₁ × N → ℂ) := g₂ (Pi.single j₂ (1 : ℂ) : N → ℂ) * (z (t₂, j₂)).re
    let b₂ (j₂ : N) (z : T₁ × N → ℂ) :=
      g₂ (Pi.single j₂ Complex.I : N → ℂ) * (z (t₂, j₂)).im
    have ha₁ j₁ : MeasureTheory.MemLp (a₁ j₁) 2 μ := (hcoord_mem Complex.reCLM _).const_mul _
    have hb₁ j₁ : MeasureTheory.MemLp (b₁ j₁) 2 μ := (hcoord_mem Complex.imCLM _).const_mul _
    have ha₂ j₂ : MeasureTheory.MemLp (a₂ j₂) 2 μ := (hcoord_mem Complex.reCLM _).const_mul _
    have hb₂ j₂ : MeasureTheory.MemLp (b₂ j₂) 2 μ := (hcoord_mem Complex.imCLM _).const_mul _
    rw [show Y t₁ = fun z ↦ ∑ j₁ : N, (a₁ j₁ + b₁ j₁) z from
        funext fun z ↦ strongDual_fun_apply_eq_sum g₁ (restrictSlot T₁ N t₁ z),
      show Y t₂ = fun z ↦ ∑ j₂ : N, (a₂ j₂ + b₂ j₂) z from
        funext fun z ↦ strongDual_fun_apply_eq_sum g₂ (restrictSlot T₁ N t₂ z),
      ProbabilityTheory.covariance_fun_sum_fun_sum
        (fun j₁ ↦ (ha₁ j₁).add (hb₁ j₁)) (fun j₂ ↦ (ha₂ j₂).add (hb₂ j₂))]
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    obtain ⟨hrr, hii, hri, hir⟩ := properComplexGaussianMeasure_cov_re_im_eq_zero hCprod
      (show Cprod (t₁, j₁) (t₂, j₂) = 0 by simp [Cprod, ht])
    rw [ProbabilityTheory.covariance_add_left (ha₁ j₁) (hb₁ j₁) ((ha₂ j₂).add (hb₂ j₂)),
      ProbabilityTheory.covariance_add_right (ha₁ j₁) (ha₂ j₂) (hb₂ j₂),
      ProbabilityTheory.covariance_add_right (hb₁ j₁) (ha₂ j₂) (hb₂ j₂)]
    dsimp only [a₁, b₁, a₂, b₂]
    simp_rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right]
    rw [hrr, hri, hir, hii]; ring
  have hcov_diag (t : T₁) : cov[Y t, Y t; μ] = Var[L.comp (blockEmb T₁ N t); μN] := by
    rw [ProbabilityTheory.covariance_self (hY_mem t).aemeasurable]
    let f_t : N → T₁ × N := fun j ↦ (t, j)
    have hsub : Cprod.submatrix f_t f_t = ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix N N ℂ) := by
      ext j₁ j₂
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Cprod, f_t]
      by_cases hj : j₁ = j₂ <;> simp [hj]
    have hmap : μ.map (fun z : T₁ × N → ℂ ↦ z ∘ f_t) = μN := by
      have h0 := TauCeti.Probability.map_comp_properComplexGaussianMeasure
        (0 : T₁ × N → ℂ) hCprod f_t
      have hz0 : (0 : T₁ × N → ℂ) ∘ f_t = 0 := rfl
      rw [hz0, hsub] at h0; exact h0
    rw [← hmap, ProbabilityTheory.variance_map (L.comp (blockEmb T₁ N t)).continuous.aemeasurable
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (t, j)).aemeasurable]
    rfl
  have hvar₂ : Var[L; μ] = ∑ t : T₁, Var[L.comp (blockEmb T₁ N t); μN] := by
    rw [show (⇑L : (T₁ × N → ℂ) → ℝ) = fun z ↦ ∑ t : T₁, Y t z from funext hL_decomp,
      ProbabilityTheory.variance_fun_sum hY_mem]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.sum_eq_single t₁ (fun t₂ _ ht ↦ hcov_off t₁ t₂ ht.symm)
      (fun h ↦ (h (Finset.mem_univ t₁)).elim)]
    exact hcov_diag t₁
  exact hvar₁.trans hvar₂.symm

end

/-- **Minimum LS MSE Value**: Under circularly symmetric complex Gaussian noise
$\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ and a scaled-unitary sensing
matrix $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} = K \bar{M} G_2 \mathbf{I}$, the LS
estimator attains the exact minimum MSE
$\mathrm{e}_{\widehat{\mathbf{q}}}^{\mathrm{min}} = \frac{\sigma^2}{P_\mathrm{u}} N \bar{M}$
(Remark 4 and Table I). -/
theorem lsEstimator_mse_eq_min {Ω : Type*} [MeasurableSpace Ω] [Fintype N] [Fintype K]
    [Fintype Mbar] [Fintype G₂] [Fintype T₁] [DecidableEq N] [DecidableEq K] [DecidableEq Mbar]
    [DecidableEq G₂] [DecidableEq T₁] [Nonempty N] [Nonempty K] [Nonempty Mbar] [Nonempty G₂]
    {P : MeasureTheory.Measure Ω} {Pu σ : ℝ} (hPu : 0 < Pu)
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (horth : (stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
      stackedSensingMatrix (N := N) Φtile xbar =
      (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N)) ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ))
    (q : (G₂ × (Mbar × Mbar)) × (K × N) → ℂ) (n : Ω → T₁ × N → ℂ)
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (T₁ × N) (T₁ × N) ℂ))) P) :
    ∫ ω, (star (lsChannelEstimator Pu (stackedSensingMatrix (N := N) Φtile xbar)
          ((Real.sqrt Pu : ℂ) • (stackedSensingMatrix (N := N) Φtile xbar *ᵥ q) + n ω) - q) ⬝ᵥ
        (lsChannelEstimator Pu (stackedSensingMatrix (N := N) Φtile xbar)
          ((Real.sqrt Pu : ℂ) •
            (stackedSensingMatrix (N := N) Φtile xbar *ᵥ q) + n ω) - q)).re ∂P =
      (σ ^ 2 / Pu) * ((Fintype.card N * Fintype.card Mbar : ℕ) : ℝ) := by
  obtain ⟨hpos, htr, _⟩ := lemma1_mse_eq_of_scaled_unitary (N := N) horth
  rw [lsEstimator_mse_eq hPu hpos q n hn, htr]

/-- **Minimum LS MSE Value (Independent Slots)**: Under mutually independent per-slot circularly
symmetric complex Gaussian noise $\mathbf{n}_t \sim \mathcal{CN}(\mathbf{0}, \sigma^2
\mathbf{I}_N)$ and a scaled-unitary sensing matrix $\widehat{\mathbf{\Phi}}^H
\widehat{\mathbf{\Phi}} = K \bar{M} G_2 \mathbf{I}$, the LS estimator attains the exact
minimum MSE $\mathrm{e}_{\widehat{\mathbf{q}}}^{\mathrm{min}} = \frac{\sigma^2}{P_\mathrm{u}}
N \bar{M}$ (Remark 4 and Table I). -/
theorem lsEstimator_mse_eq_min_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] [Fintype N]
    [Fintype K] [Fintype Mbar] [Fintype G₂] [Fintype T₁] [DecidableEq N] [DecidableEq K]
    [DecidableEq Mbar] [DecidableEq G₂]
    [Nonempty N] [Nonempty K] [Nonempty Mbar] [Nonempty G₂]
    {P : MeasureTheory.Measure Ω} {Pu σ : ℝ} (hPu : 0 < Pu)
    {Φtile : T₁ → G₂ → Matrix Mbar Mbar ℂ} {xbar : T₁ → K → ℂ}
    (horth : (stackedSensingMatrix (N := N) Φtile xbar)ᴴ *
      stackedSensingMatrix (N := N) Φtile xbar =
      (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N)) ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ))
    (q : (G₂ × (Mbar × Mbar)) × (K × N) → ℂ) (n : Ω → T₁ → N → ℂ)
    (hn_law : ∀ t : T₁, ProbabilityTheory.HasLaw (fun ω ↦ n ω t)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix N N ℂ))) P)
    (hn_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ n ω t) P) :
    ∫ ω, (star (lsChannelEstimator Pu (stackedSensingMatrix (N := N) Φtile xbar)
          ((Real.sqrt Pu : ℂ) • (stackedSensingMatrix (N := N) Φtile xbar *ᵥ q) +
            Function.uncurry (n ω)) - q) ⬝ᵥ
        (lsChannelEstimator Pu (stackedSensingMatrix (N := N) Φtile xbar)
          ((Real.sqrt Pu : ℂ) •
            (stackedSensingMatrix (N := N) Φtile xbar *ᵥ q) +
            Function.uncurry (n ω)) - q)).re ∂P =
      (σ ^ 2 / Pu) * ((Fintype.card N * Fintype.card Mbar : ℕ) : ℝ) := by
  classical
  exact lsEstimator_mse_eq_min hPu horth q (fun ω ↦ Function.uncurry (n ω))
    (hasLaw_uncurry_of_iIndepFun_properComplexGaussianMeasure hn_law hn_indep)

/-- Table I scaling property: for fixed $\sigma^2, P_\mathrm{u} > 0, N$, the minimum LS MSE
$\frac{\sigma^2}{P_\mathrm{u}} N \bar{M}$ is non-decreasing in the group size $\bar{M}$. -/
theorem minLsMse_mono_Mbar {σ Pu : ℝ} (hPu : 0 < Pu) (N Mbar₁ Mbar₂ : ℕ)
    (hM : Mbar₁ ≤ Mbar₂) :
    (σ ^ 2 / Pu) * ((N * Mbar₁ : ℕ) : ℝ) ≤ (σ ^ 2 / Pu) * ((N * Mbar₂ : ℕ) : ℝ) := by
  have hc : 0 ≤ σ ^ 2 / Pu := div_nonneg (sq_nonneg σ) hPu.le
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left N hM)) hc

/-- Non-vacuity witness for the continuous $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ noise
model in `lsEstimator_mse_eq` and `lsEstimator_mse_eq_min`: for every finite observation space
`Row` and variance $\sigma^2$, there exists a probability space $(\Omega, P)$ and random vector
$\mathbf{n}$ with law $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$, zero mean, and second
moment $\sigma^2 \mathbf{I}$. -/
theorem lsEstimator_gaussianNoise_witness.{u} (Row : Type u) [Fintype Row] [DecidableEq Row]
    (σ : ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (n : Ω → Row → ℂ),
      ProbabilityTheory.HasLaw n
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix Row Row ℂ))) P ∧
      ∫ ω, n ω ∂P = 0 ∧
      ∀ i j : Row, ∫ ω, n ω i * star (n ω j) ∂P =
        ((σ ^ 2 : ℝ) : ℂ) * (1 : Matrix Row Row ℂ) i j := by
  let P := TauCeti.Probability.properComplexGaussianMeasure (0 : Row → ℂ)
    (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix Row Row ℂ))
  refine ⟨Row → ℂ, inferInstance, P, inferInstance, id, ProbabilityTheory.HasLaw.id, ?_, ?_⟩
  · exact TauCeti.Probability.integral_id_properComplexGaussianMeasure 0 _
  · intro i j
    have hC : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix Row Row ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg σ))
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      ProbabilityTheory.HasLaw.integral_mul_conj_properComplexGaussianMeasure_zero
        (ProbabilityTheory.HasLaw.id (μ := P)) hC i j

/-- Non-vacuity witness for the independent per-slot $\mathcal{CN}(\mathbf{0}, \sigma^2
\mathbf{I}_N)$ noise model in `lsEstimator_mse_eq_min_of_iIndepFun`: for every finite slot index
`T₁`, finite spatial observation index `N`, and variance $\sigma^2$, there exists a product
probability space $(\Omega, P)$ carrying mutually independent $\mathcal{CN}(\mathbf{0},
\sigma^2 \mathbf{I}_N)$ slot noise vectors. -/
theorem lsEstimator_slotGaussianNoise_witness.{u} (T₁ N : Type u) [Finite T₁] [Fintype N]
    [DecidableEq N] (σ : ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (n : Ω → T₁ → N → ℂ),
      (∀ t : T₁, ProbabilityTheory.HasLaw (fun ω ↦ n ω t)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix N N ℂ))) P) ∧
      ProbabilityTheory.iIndepFun (fun t ω ↦ n ω t) P := by
  let _ : Fintype T₁ := Fintype.ofFinite T₁
  let μN := TauCeti.Probability.properComplexGaussianMeasure (0 : N → ℂ)
    (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix N N ℂ))
  let P : MeasureTheory.Measure (T₁ → N → ℂ) := MeasureTheory.Measure.pi (fun _ : T₁ ↦ μN)
  refine ⟨T₁ → N → ℂ, inferInstance, P, inferInstance, id, ?_, ?_⟩
  · intro t
    exact (MeasureTheory.measurePreserving_eval (fun _ : T₁ ↦ μN) t).hasLaw
  · exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : T₁ ↦ μN) (X := fun _ : T₁ ↦ id)
      (fun _ ↦ aemeasurable_id)

end LemmaOne

end Papers.arxiv_2403_18087
