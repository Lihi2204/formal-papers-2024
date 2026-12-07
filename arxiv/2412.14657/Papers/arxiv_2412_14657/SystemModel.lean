module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Liang Liu, Boya Di,
   "Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO",
   arXiv:2412.14657 (v2), https://arxiv.org/abs/2412.14657. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.Matrix.Spectrum

/-!
# System Model and Spatial-Domain Capacity for XL-MIMO

This module formalizes the free-space wavenumber geometry, spatial-domain linear MIMO signal model,
spatial degrees of freedom, and instantaneous and ergodic channel capacities for extremely
large-scale multiple-input multiple-output (XL-MIMO) systems from Section II-A of the source paper,
together with the determinant-spectrum identity linking the spectral capacity formula to
`InformationTheory.mimoInstCapacity`.

## Main declarations

* `Papers.arxiv_2412_14657.wavenumber`, `Papers.arxiv_2412_14657.wavenumberDisk`,
  `Papers.arxiv_2412_14657.longitudinalWavenumber`,
  `Papers.arxiv_2412_14657.dispersion_identity`:
  free-space wavenumber $k = 2\pi/\lambda$, continuous 2D wavenumber disk $k_x^2 + k_y^2 \le k^2$,
  longitudinal wavevector component $k_z = \sqrt{k^2 - k_x^2 - k_y^2}$, and the dispersion relation
  $k_x^2 + k_y^2 + k_z^2 = k^2$.
* `Papers.arxiv_2412_14657.mimoSignalModel`, `Papers.arxiv_2412_14657.spatialCorrelationMatrix`,
  `Papers.arxiv_2412_14657.spatialDoF`, `Papers.arxiv_2412_14657.instantaneousChannelCapacity`,
  `Papers.arxiv_2412_14657.ergodicChannelCapacity`: linear MIMO signal model
  $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$, spatial correlation matrix
  $\mathbf{H}\mathbf{Q}\mathbf{H}^H$, spatial degree of freedom
  $\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H)$, and spatial ergodic channel capacity.
* `Papers.arxiv_2412_14657.det_one_add_smul_eq_prod_eigenvalues`,
  `Papers.arxiv_2412_14657.spectralCapacitySum_eq_logb_re_det`,
  `Papers.arxiv_2412_14657.instantaneousChannelCapacity_eq_mimoInstCapacity`:
  determinant-spectrum identity $\det(I + \alpha A) = \prod_i (1 + \alpha \tau_i(A))$ and exact
  equality with `InformationTheory.mimoInstCapacity`.

## Source correspondence

* Section II-A of `main_final_v0.tex`
  (`arXiv:2412.14657v2`):
  - Free-space wavenumber dispersion $k = 2\pi/\lambda$ and $k_x^2 + k_y^2 + k_z^2 = k^2$.
  - Linear MIMO signal model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$ (Eq. 1), spatial
    correlation matrix $\mathbf{H}\mathbf{Q}\mathbf{H}^H$, spatial DoF $\eta$, and spatial ergodic
    channel capacity (`\label{equ::channel_capacity}`, Eq. 2).
  - Determinant-spectrum bridge to `InformationTheory.mimoInstCapacity`.

## Formalization Notes

None.
-/

public section

open PaperLib Matrix MeasureTheory
open scoped Real ComplexOrder

namespace Papers.arxiv_2412_14657

/-! ### Wavenumber geometry -/

/-- Free-space wavenumber $k = 2\pi / \lambda$ of a planar electromagnetic wave of wavelength
$\lambda$. -/
noncomputable def wavenumber (wavelength : ℝ) : ℝ :=
  2 * Real.pi / wavelength

theorem wavenumber_def (wavelength : ℝ) :
    wavenumber wavelength = 2 * Real.pi / wavelength := by
  rfl

@[simp]
theorem wavenumber_one : wavenumber 1 = 2 * Real.pi := by
  simp [wavenumber]

theorem wavenumber_pos {wavelength : ℝ} (hw : 0 < wavelength) :
    0 < wavenumber wavelength := by
  unfold wavenumber
  positivity

theorem wavenumber_ne_zero {wavelength : ℝ} (hw : 0 < wavelength) :
    wavenumber wavelength ≠ 0 :=
  (wavenumber_pos hw).ne'

/-- The continuous 2D wavenumber domain $\{(k_x, k_y) \in \mathbb{R}^2 : k_x^2 + k_y^2 \le k^2\}$
of propagating planar electromagnetic waves. -/
def wavenumberDisk (k : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ k ^ 2}

@[simp, grind =]
theorem mem_wavenumberDisk_iff {k : ℝ} {p : ℝ × ℝ} :
    p ∈ wavenumberDisk k ↔ p.1 ^ 2 + p.2 ^ 2 ≤ k ^ 2 := by
  rfl

theorem zero_mem_wavenumberDisk (k : ℝ) : (0, 0) ∈ wavenumberDisk k := by
  simp [wavenumberDisk, sq_nonneg]

theorem wavenumberDisk_mono {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (h : k₁ ≤ k₂) :
    wavenumberDisk k₁ ⊆ wavenumberDisk k₂ := by
  intro p hp
  simp only [mem_wavenumberDisk_iff] at hp ⊢
  have hsq : k₁ ^ 2 ≤ k₂ ^ 2 := by nlinarith
  exact hp.trans hsq

/-- Longitudinal wavenumber component $k_z = \sqrt{k^2 - k_x^2 - k_y^2}$ of a planar wave with
total wavenumber $k$ and transverse wavevector $(k_x, k_y)$. -/
noncomputable def longitudinalWavenumber (k kx ky : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 - kx ^ 2 - ky ^ 2)

theorem longitudinalWavenumber_def (k kx ky : ℝ) :
    longitudinalWavenumber k kx ky = Real.sqrt (k ^ 2 - kx ^ 2 - ky ^ 2) := by
  rfl

theorem longitudinalWavenumber_nonneg (k kx ky : ℝ) :
    0 ≤ longitudinalWavenumber k kx ky :=
  Real.sqrt_nonneg _

@[simp]
theorem longitudinalWavenumber_zero_transverse {k : ℝ} (hk : 0 ≤ k) :
    longitudinalWavenumber k 0 0 = k := by
  simp [longitudinalWavenumber, Real.sqrt_sq hk]

/-- Dispersion relation $k_x^2 + k_y^2 + k_z^2 = k^2$ for any transverse wavevector $(k_x, k_y)$
in the propagating wavenumber disk $k_x^2 + k_y^2 \le k^2$. -/
theorem dispersion_identity {k kx ky : ℝ} (hp : (kx, ky) ∈ wavenumberDisk k) :
    kx ^ 2 + ky ^ 2 + (longitudinalWavenumber k kx ky) ^ 2 = k ^ 2 := by
  rw [mem_wavenumberDisk_iff] at hp
  have hsub : 0 ≤ k ^ 2 - kx ^ 2 - ky ^ 2 := by linarith
  rw [longitudinalWavenumber, Real.sq_sqrt hsub]
  ring

/-! ### MIMO signal model and spatial ergodic channel capacity -/

/-- Narrowband linear MIMO received signal model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$,
where $\mathbf{H} \in \mathbb{C}^{N_R \times N_T}$ is the channel matrix,
$\mathbf{x} \in \mathbb{C}^{N_T}$ is the transmitted signal vector, and
$\mathbf{n} \in \mathbb{C}^{N_R}$ is the additive noise vector. -/
def mimoSignalModel {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (x : Fin NT → ℂ) (n : Fin NR → ℂ) : Fin NR → ℂ :=
  H *ᵥ x + n

theorem mimoSignalModel_def {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (x : Fin NT → ℂ) (n : Fin NR → ℂ) :
    mimoSignalModel H x n = H *ᵥ x + n := by
  rfl

@[simp, grind =]
theorem mimoSignalModel_apply {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (x : Fin NT → ℂ) (n : Fin NR → ℂ) (j : Fin NR) :
    mimoSignalModel H x n j = (H *ᵥ x) j + n j := by
  rfl

@[simp]
theorem mimoSignalModel_zero_noise {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (x : Fin NT → ℂ) :
    mimoSignalModel H x 0 = H *ᵥ x :=
  add_zero _

@[simp]
theorem mimoSignalModel_zero_signal {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (n : Fin NR → ℂ) :
    mimoSignalModel H 0 n = n := by
  simp [mimoSignalModel]

@[simp]
theorem mimoSignalModel_zero_channel {NT NR : ℕ} (x : Fin NT → ℂ) (n : Fin NR → ℂ) :
    mimoSignalModel (0 : Matrix (Fin NR) (Fin NT) ℂ) x n = n := by
  simp [mimoSignalModel]

theorem mimoSignalModel_add_signal {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (x₁ x₂ : Fin NT → ℂ) (n₁ n₂ : Fin NR → ℂ) :
    mimoSignalModel H (x₁ + x₂) (n₁ + n₂) =
      mimoSignalModel H x₁ n₁ + mimoSignalModel H x₂ n₂ := by
  simp only [mimoSignalModel, mulVec_add]
  abel

theorem mimoSignalModel_smul {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (c : ℂ) (x : Fin NT → ℂ) (n : Fin NR → ℂ) :
    mimoSignalModel H (c • x) (c • n) = c • mimoSignalModel H x n := by
  simp [mimoSignalModel, mulVec_smul, smul_add]

/-- Receive spatial correlation matrix $\mathbf{H}\mathbf{Q}\mathbf{H}^H \in
\mathbb{C}^{N_R \times N_R}$ associated with channel matrix $\mathbf{H}$ and transmit covariance
matrix $\mathbf{Q}$. -/
def spatialCorrelationMatrix {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (Q : Matrix (Fin NT) (Fin NT) ℂ) : Matrix (Fin NR) (Fin NR) ℂ :=
  H * Q * Hᴴ

theorem spatialCorrelationMatrix_def {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialCorrelationMatrix H Q = H * Q * Hᴴ := by
  rfl

@[simp]
theorem spatialCorrelationMatrix_zero_left {NT NR : ℕ} (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialCorrelationMatrix (0 : Matrix (Fin NR) (Fin NT) ℂ) Q = 0 := by
  simp [spatialCorrelationMatrix]

@[simp]
theorem spatialCorrelationMatrix_zero_right {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ) :
    spatialCorrelationMatrix H (0 : Matrix (Fin NT) (Fin NT) ℂ) = 0 := by
  simp [spatialCorrelationMatrix]

@[simp]
theorem spatialCorrelationMatrix_one {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ) :
    spatialCorrelationMatrix H (1 : Matrix (Fin NT) (Fin NT) ℂ) = H * Hᴴ := by
  simp [spatialCorrelationMatrix]

theorem spatialCorrelationMatrix_smul {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (c : ℂ) (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialCorrelationMatrix H (c • Q) = c • spatialCorrelationMatrix H Q := by
  simp [spatialCorrelationMatrix, Matrix.mul_smul, Matrix.smul_mul]

/-- If the transmit covariance matrix $\mathbf{Q}$ is Hermitian, then the spatial correlation
matrix $\mathbf{H}\mathbf{Q}\mathbf{H}^H$ is Hermitian. -/
theorem isHermitian_spatialCorrelationMatrix {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    {Q : Matrix (Fin NT) (Fin NT) ℂ} (hQ : Q.IsHermitian) :
    (spatialCorrelationMatrix H Q).IsHermitian :=
  isHermitian_mul_mul_conjTranspose H hQ

/-- If the transmit covariance matrix $\mathbf{Q}$ is positive semidefinite, then the spatial
correlation matrix $\mathbf{H}\mathbf{Q}\mathbf{H}^H$ is positive semidefinite. -/
theorem posSemidef_spatialCorrelationMatrix {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    {Q : Matrix (Fin NT) (Fin NT) ℂ} (hQ : Q.PosSemidef) :
    (spatialCorrelationMatrix H Q).PosSemidef :=
  hQ.mul_mul_conjTranspose_same H

/-- All eigenvalues of the spatial correlation matrix $\mathbf{H}\mathbf{Q}\mathbf{H}^H$ are
non-negative whenever $\mathbf{Q}$ is positive semidefinite. -/
theorem eigenvalues_spatialCorrelationMatrix_nonneg {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    {Q : Matrix (Fin NT) (Fin NT) ℂ} (hQ : Q.PosSemidef) (i : Fin NR) :
    0 ≤ (isHermitian_spatialCorrelationMatrix H hQ.isHermitian).eigenvalues i :=
  (posSemidef_spatialCorrelationMatrix H hQ).eigenvalues_nonneg i

/-- Spatial degree of freedom $\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H)$ of the MIMO
channel with transmit covariance $\mathbf{Q}$. -/
noncomputable def spatialDoF {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (Q : Matrix (Fin NT) (Fin NT) ℂ) : ℕ :=
  (spatialCorrelationMatrix H Q).rank

theorem spatialDoF_def {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialDoF H Q = (spatialCorrelationMatrix H Q).rank := by
  rfl

theorem spatialDoF_le_NR {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialDoF H Q ≤ NR :=
  (spatialCorrelationMatrix H Q).rank_le_width

theorem spatialDoF_le_NT {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialDoF H Q ≤ NT := by
  unfold spatialDoF spatialCorrelationMatrix
  calc (H * Q * Hᴴ).rank ≤ (H * Q).rank := rank_mul_le_left (H * Q) Hᴴ
    _ ≤ H.rank := rank_mul_le_left H Q
    _ ≤ NT := H.rank_le_width

@[simp]
theorem spatialDoF_zero_left {NT NR : ℕ} (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialDoF (0 : Matrix (Fin NR) (Fin NT) ℂ) Q = 0 := by
  simp [spatialDoF]

@[simp]
theorem spatialDoF_zero_right {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ) :
    spatialDoF H (0 : Matrix (Fin NT) (Fin NT) ℂ) = 0 := by
  simp [spatialDoF]

/-- For a Hermitian transmit covariance matrix $\mathbf{Q}$, the spatial degree of freedom
$\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H)$ equals the number of non-zero eigenvalues
of $\mathbf{H}\mathbf{Q}\mathbf{H}^H$. -/
theorem spatialDoF_eq_card_nonzero_eigenvalues {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    {Q : Matrix (Fin NT) (Fin NT) ℂ} (hQ : Q.IsHermitian) :
    spatialDoF H Q =
      Fintype.card {i : Fin NR // (isHermitian_spatialCorrelationMatrix H hQ).eigenvalues i ≠ 0} :=
  (isHermitian_spatialCorrelationMatrix H hQ).rank_eq_card_non_zero_eigs

/-- For a positive semidefinite matrix $A$, an eigenvalue is non-zero if and only if it is
strictly positive. -/
theorem posSemidef_eigenvalue_ne_zero_iff_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    hA.isHermitian.eigenvalues i ≠ 0 ↔ 0 < hA.isHermitian.eigenvalues i :=
  ⟨fun hne ↦ lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hne), ne_of_gt⟩

/-- For a positive semidefinite transmit covariance matrix $\mathbf{Q}$, the spatial degree of
freedom $\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H)$ equals the number of strictly
positive eigenvalues of $\mathbf{H}\mathbf{Q}\mathbf{H}^H$. -/
theorem spatialDoF_eq_card_pos_eigenvalues {NT NR : ℕ} (H : Matrix (Fin NR) (Fin NT) ℂ)
    {Q : Matrix (Fin NT) (Fin NT) ℂ} (hQ : Q.PosSemidef) :
    spatialDoF H Q =
      (Finset.univ.filter (fun i : Fin NR ↦
        0 < (isHermitian_spatialCorrelationMatrix H hQ.isHermitian).eigenvalues i)).card := by
  rw [spatialDoF_eq_card_nonzero_eigenvalues H hQ.isHermitian, Fintype.card_subtype]
  congr 1
  ext i
  simp [posSemidef_eigenvalue_ne_zero_iff_pos (posSemidef_spatialCorrelationMatrix H hQ)]

/-- Spectral log-capacity sum $\sum_{i} \log_2(1 + \tau_i / \mu^2)$ over a finite family of real
eigenvalues $\tau$ at noise variance $\mu^2$. -/
noncomputable def spectralCapacitySum {ι : Type*} [Fintype ι] (τ : ι → ℝ) (μSq : ℝ) : ℝ :=
  ∑ i : ι, Real.logb 2 (1 + τ i / μSq)

theorem spectralCapacitySum_def {ι : Type*} [Fintype ι] (τ : ι → ℝ) (μSq : ℝ) :
    spectralCapacitySum τ μSq = ∑ i : ι, Real.logb 2 (1 + τ i / μSq) := by
  rfl

@[simp]
theorem spectralCapacitySum_zero {ι : Type*} [Fintype ι] (μSq : ℝ) :
    spectralCapacitySum (fun _ : ι ↦ (0 : ℝ)) μSq = 0 := by
  simp [spectralCapacitySum]

/-- Zero eigenvalues contribute zero to the spectral capacity sum, so summing over all indices
coincides with summing over the non-zero eigenvalues $\{i \mid \tau_i \ne 0\}$. -/
theorem spectralCapacitySum_eq_sum_filter_ne_zero {ι : Type*} [Fintype ι]
    (τ : ι → ℝ) (μSq : ℝ) :
    spectralCapacitySum τ μSq =
      ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≠ 0), Real.logb 2 (1 + τ i / μSq) := by
  unfold spectralCapacitySum
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i _ hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  simp [hi]

/-- When all eigenvalues $\tau_i$ are non-negative, the spectral capacity sum over all indices
coincides with the sum restricted to the $\eta$ strictly positive eigenvalues
$\{i \mid 0 < \tau_i\}$. -/
theorem spectralCapacitySum_eq_sum_filter_pos {ι : Type*} [Fintype ι]
    {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) (μSq : ℝ) :
    spectralCapacitySum τ μSq =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < τ i), Real.logb 2 (1 + τ i / μSq) := by
  rw [spectralCapacitySum_eq_sum_filter_ne_zero]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hτ i) (Ne.symm hne), ne_of_gt⟩

theorem spectralCapacitySum_nonneg {ι : Type*} [Fintype ι]
    {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) {μSq : ℝ} (hμ : 0 < μSq) :
    0 ≤ spectralCapacitySum τ μSq := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  refine Real.logb_nonneg (by norm_num) ?_
  have hdiv : 0 ≤ τ i / μSq := div_nonneg (hτ i) hμ.le
  linarith

theorem spectralCapacitySum_antitone_noise {ι : Type*} [Fintype ι]
    {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) {μSq₁ μSq₂ : ℝ} (hμ₁ : 0 < μSq₁) (hμ : μSq₁ ≤ μSq₂) :
    spectralCapacitySum τ μSq₂ ≤ spectralCapacitySum τ μSq₁ := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hμ₂ : 0 < μSq₂ := lt_of_lt_of_le hμ₁ hμ
  have hdiv : τ i / μSq₂ ≤ τ i / μSq₁ :=
    div_le_div_of_nonneg_left (hτ i) hμ₁ hμ
  have hdiv₂ : 0 ≤ τ i / μSq₂ := div_nonneg (hτ i) hμ₂.le
  have hpos₂ : 1 + τ i / μSq₂ ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]
    linarith
  have hpos₁ : 1 + τ i / μSq₁ ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]
    linarith
  exact (Real.strictMonoOn_logb (by norm_num)).monotoneOn hpos₂ hpos₁ (by linarith)

/-- Instantaneous spatial-domain channel capacity
$\sum_{i=1}^{N_R} \log_2(1 + \tau_i(\mathbf{H}\mathbf{Q}\mathbf{H}^H)/\mu^2)$ for a channel
realization $\mathbf{H}$, Hermitian transmit covariance $\mathbf{Q}$, and noise variance $\mu^2$. -/
noncomputable def instantaneousChannelCapacity {NT NR : ℕ}
    (H : Matrix (Fin NR) (Fin NT) ℂ) (Q : Matrix (Fin NT) (Fin NT) ℂ)
    (hQ : Q.IsHermitian) (μSq : ℝ) : ℝ :=
  spectralCapacitySum (isHermitian_spatialCorrelationMatrix H hQ).eigenvalues μSq

theorem instantaneousChannelCapacity_def {NT NR : ℕ}
    (H : Matrix (Fin NR) (Fin NT) ℂ) (Q : Matrix (Fin NT) (Fin NT) ℂ)
    (hQ : Q.IsHermitian) (μSq : ℝ) :
    instantaneousChannelCapacity H Q hQ μSq =
      spectralCapacitySum (isHermitian_spatialCorrelationMatrix H hQ).eigenvalues μSq := by
  rfl

/-- For positive semidefinite $\mathbf{Q}$, `instantaneousChannelCapacity` equals the sum over the
$\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H)$ strictly positive eigenvalues of
$\mathbf{H}\mathbf{Q}\mathbf{H}^H$. -/
theorem instantaneousChannelCapacity_eq_sum_pos_eigenvalues {NT NR : ℕ}
    (H : Matrix (Fin NR) (Fin NT) ℂ) {Q : Matrix (Fin NT) (Fin NT) ℂ}
    (hQ : Q.PosSemidef) (μSq : ℝ) :
    instantaneousChannelCapacity H Q hQ.isHermitian μSq =
      ∑ i ∈ Finset.univ.filter (fun i : Fin NR ↦
        0 < (isHermitian_spatialCorrelationMatrix H hQ.isHermitian).eigenvalues i),
        Real.logb 2
          (1 + (isHermitian_spatialCorrelationMatrix H hQ.isHermitian).eigenvalues i / μSq) :=
  spectralCapacitySum_eq_sum_filter_pos (eigenvalues_spatialCorrelationMatrix_nonneg H hQ) μSq

theorem instantaneousChannelCapacity_nonneg {NT NR : ℕ}
    (H : Matrix (Fin NR) (Fin NT) ℂ) {Q : Matrix (Fin NT) (Fin NT) ℂ}
    (hQ : Q.PosSemidef) {μSq : ℝ} (hμ : 0 < μSq) :
    0 ≤ instantaneousChannelCapacity H Q hQ.isHermitian μSq :=
  spectralCapacitySum_nonneg (eigenvalues_spatialCorrelationMatrix_nonneg H hQ) hμ

theorem instantaneousChannelCapacity_antitone_noise {NT NR : ℕ}
    (H : Matrix (Fin NR) (Fin NT) ℂ) {Q : Matrix (Fin NT) (Fin NT) ℂ}
    (hQ : Q.PosSemidef) {μSq₁ μSq₂ : ℝ} (hμ₁ : 0 < μSq₁) (hμ : μSq₁ ≤ μSq₂) :
    instantaneousChannelCapacity H Q hQ.isHermitian μSq₂ ≤
      instantaneousChannelCapacity H Q hQ.isHermitian μSq₁ :=
  spectralCapacitySum_antitone_noise (eigenvalues_spatialCorrelationMatrix_nonneg H hQ) hμ₁ hμ

@[simp]
theorem instantaneousChannelCapacity_zero_channel {NT NR : ℕ}
    (Q : Matrix (Fin NT) (Fin NT) ℂ) (hQ : Q.IsHermitian) (μSq : ℝ) :
    instantaneousChannelCapacity (0 : Matrix (Fin NR) (Fin NT) ℂ) Q hQ μSq = 0 := by
  unfold instantaneousChannelCapacity
  have hzero :
      (isHermitian_spatialCorrelationMatrix (0 : Matrix (Fin NR) (Fin NT) ℂ) hQ).eigenvalues =
        0 := by
    rw [Matrix.IsHermitian.eigenvalues_eq_zero_iff]
    exact spatialCorrelationMatrix_zero_left Q
  rw [hzero]
  exact spectralCapacitySum_zero μSq

@[simp]
theorem instantaneousChannelCapacity_zero_covariance {NT NR : ℕ}
    (H : Matrix (Fin NR) (Fin NT) ℂ) (μSq : ℝ) :
    instantaneousChannelCapacity H (0 : Matrix (Fin NT) (Fin NT) ℂ) isHermitian_zero μSq = 0 := by
  unfold instantaneousChannelCapacity
  have h0 := isHermitian_zero (n := Fin NT) (α := ℂ)
  have hzero : (isHermitian_spatialCorrelationMatrix H h0).eigenvalues = 0 := by
    rw [Matrix.IsHermitian.eigenvalues_eq_zero_iff]
    exact spatialCorrelationMatrix_zero_right H
  rw [hzero]
  exact spectralCapacitySum_zero μSq

/-- Spatial-domain ergodic channel capacity
$C = \mathbb{E}\left\{\sum_{i=1}^{\eta}
\log_2(1 + \tau_i(\mathbf{H}\mathbf{Q}\mathbf{H}^H)/\mu^2)\right\}$
over a probability/measure space $\Omega$. -/
noncomputable def ergodicChannelCapacity {Ω : Type*} [MeasureSpace Ω] {NT NR : ℕ}
    (H : Ω → Matrix (Fin NR) (Fin NT) ℂ) (Q : Matrix (Fin NT) (Fin NT) ℂ)
    (hQ : Q.IsHermitian) (μSq : ℝ) : ℝ :=
  ∫ ω, instantaneousChannelCapacity (H ω) Q hQ μSq

theorem ergodicChannelCapacity_def {Ω : Type*} [MeasureSpace Ω] {NT NR : ℕ}
    (H : Ω → Matrix (Fin NR) (Fin NT) ℂ) (Q : Matrix (Fin NT) (Fin NT) ℂ)
    (hQ : Q.IsHermitian) (μSq : ℝ) :
    ergodicChannelCapacity H Q hQ μSq = ∫ ω, instantaneousChannelCapacity (H ω) Q hQ μSq := by
  rfl

theorem ergodicChannelCapacity_nonneg {Ω : Type*} [MeasureSpace Ω] {NT NR : ℕ}
    (H : Ω → Matrix (Fin NR) (Fin NT) ℂ) {Q : Matrix (Fin NT) (Fin NT) ℂ}
    (hQ : Q.PosSemidef) {μSq : ℝ} (hμ : 0 < μSq) :
    0 ≤ ergodicChannelCapacity H Q hQ.isHermitian μSq :=
  integral_nonneg fun ω ↦ instantaneousChannelCapacity_nonneg (H ω) hQ hμ

@[simp]
theorem ergodicChannelCapacity_zero_channel {Ω : Type*} [MeasureSpace Ω] {NT NR : ℕ}
    (Q : Matrix (Fin NT) (Fin NT) ℂ) (hQ : Q.IsHermitian) (μSq : ℝ) :
    ergodicChannelCapacity (fun _ : Ω ↦ (0 : Matrix (Fin NR) (Fin NT) ℂ)) Q hQ μSq = 0 := by
  simp [ergodicChannelCapacity]

/-! ### Determinant-spectrum capacity identity and canonical MIMO capacity bridge -/

/-- For a Hermitian matrix $A \in \mathbb{C}^{\iota \times \iota}$ and real scalar $\alpha$,
$\det(I + \alpha A) = \prod_i (1 + \alpha \tau_i(A))$. -/
theorem det_one_add_smul_eq_prod_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (α : ℝ) :
    (1 + (α : ℂ) • A).det = ∏ i : ι, ((1 + α * hA.eigenvalues i : ℝ) : ℂ) := by
  have h := hA.det_one_sub_smul (-(α : ℂ))
  have h1 : (1 : Matrix ι ι ℂ) - (-(α : ℂ)) • A = 1 + (α : ℂ) • A := by
    rw [neg_smul, sub_neg_eq_add]
  rw [h1] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [neg_mul, sub_neg_eq_add]

/-- For a positive semidefinite matrix $A \in \mathbb{C}^{\iota \times \iota}$ and positive noise
variance $\mu^2 > 0$, the spectral capacity sum $\sum_i \log_2(1 + \tau_i(A) / \mu^2)$ equals the
log-determinant capacity $\log_2 \mathrm{Re}\det(I + \mu^{-2} A)$. -/
theorem spectralCapacitySum_eq_logb_re_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {μSq : ℝ} (hμ : 0 < μSq) :
    spectralCapacitySum hA.isHermitian.eigenvalues μSq =
      Real.logb 2 ((1 + (μSq⁻¹ : ℂ) • A).det.re) := by
  have hdet := det_one_add_smul_eq_prod_eigenvalues hA.isHermitian μSq⁻¹
  have hre : (1 + (μSq⁻¹ : ℂ) • A).det.re =
      ∏ i : ι, (1 + μSq⁻¹ * hA.isHermitian.eigenvalues i) := by
    rw [← Complex.ofReal_inv, hdet, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hre, Real.logb, Real.log_prod]
  · rw [Finset.sum_div]
    unfold spectralCapacitySum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.logb, inv_mul_eq_div]
  · intro i _
    have hnn : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    have hpos : 0 < 1 + μSq⁻¹ * hA.isHermitian.eigenvalues i := by positivity
    exact hpos.ne'

/-- For positive semidefinite transmit covariance $\mathbf{Q}$ and positive noise variance
$\mu^2 > 0$, `instantaneousChannelCapacity` coincides with the canonical
`InformationTheory.mimoInstCapacity` of the SNR matrix
$\mu^{-2}\mathbf{H}\mathbf{Q}\mathbf{H}^H$. -/
theorem instantaneousChannelCapacity_eq_mimoInstCapacity {NT NR : ℕ}
    (H : Matrix (Fin NR) (Fin NT) ℂ) {Q : Matrix (Fin NT) (Fin NT) ℂ}
    (hQ : Q.PosSemidef) {μSq : ℝ} (hμ : 0 < μSq) :
    instantaneousChannelCapacity H Q hQ.isHermitian μSq =
      InformationTheory.mimoInstCapacity ((μSq⁻¹ : ℂ) • spatialCorrelationMatrix H Q) := by
  rw [instantaneousChannelCapacity_def,
    spectralCapacitySum_eq_logb_re_det (posSemidef_spatialCorrelationMatrix H hQ) hμ,
    InformationTheory.mimoInstCapacity_def]

end Papers.arxiv_2412_14657
