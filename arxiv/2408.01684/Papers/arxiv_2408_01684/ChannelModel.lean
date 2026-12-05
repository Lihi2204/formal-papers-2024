module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Near-Field Channel Model and Physical Geometry for Stacked Intelligent Metasurfaces

This module formalizes the system geometry, electromagnetic wave-domain metasurface propagation,
and near-field line-of-sight (LoS) MIMO channel model from Sections II.A, II.B, and V of
Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, and
Iakovos S. Venieris, *"Near-Field Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO
Networks"* (`arXiv:2408.01684v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_01684.phaseShiftEntry`, `Papers.arxiv_2408_01684.phaseShiftVec`,
  `Papers.arxiv_2408_01684.phaseShiftMatrix`, `Papers.arxiv_2408_01684.IsUnitModulus`,
  `Papers.arxiv_2408_01684.unitModulusTorus`,
  `Papers.arxiv_2408_01684.phaseShiftMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2408_01684.isCompact_unitModulusTorus`:
  unit-modulus metasurface phase shifts $\phi_n^l = e^{i \theta_n^l}$, diagonal unitary layer
  matrices $\mathbf{\Phi}^l = \mathrm{diag}(\boldsymbol{\phi}_l) \in \mathrm{U}(N)$, and the
  compact unit-modulus phase-shift torus.
* `Papers.arxiv_2408_01684.rayleighSommerfeldCoeff`,
  `Papers.arxiv_2408_01684.norm_sq_rayleighSommerfeldCoeff`,
  `Papers.arxiv_2408_01684.simChain`, `Papers.arxiv_2408_01684.simLeftFactor`,
  `Papers.arxiv_2408_01684.simRightFactor`, `Papers.arxiv_2408_01684.simChain_eq_mul_layer`,
  `Papers.arxiv_2408_01684.frobenius_norm_phaseShiftMatrix_mul`,
  `Papers.arxiv_2408_01684.frobenius_norm_simChain_le`:
  Rayleigh-Sommerfeld inter-layer diffraction coefficients $w_{n,\tilde{n}}^l$, multi-layer SIM
  transfer matrix $\mathbf{G} = \mathbf{\Phi}^L \mathbf{W}^L \cdots \mathbf{\Phi}^2 \mathbf{W}^2
  \mathbf{\Phi}^1$, per-layer factorization $\mathbf{G} = \mathbf{R}_l \mathbf{\Phi}_l
  \mathbf{J}_l$, and Frobenius-norm invariance and submultiplicative bounds.
* `Papers.arxiv_2408_01684.simElementPos`, `Papers.arxiv_2408_01684.userAntennaPos`,
  `Papers.arxiv_2408_01684.userAntennaPosPolar`, `Papers.arxiv_2408_01684.nearFieldDist`,
  `Papers.arxiv_2408_01684.freeSpacePathLoss`, `Papers.arxiv_2408_01684.nearFieldLoSEntry`,
  `Papers.arxiv_2408_01684.nearFieldLoSMatrix`,
  `Papers.arxiv_2408_01684.inline_users_distinct_nearFieldLoS_norm`,
  `Papers.arxiv_2408_01684.equal_dist_distinct_angles_distinct_nearFieldDist`:
  three-dimensional Euclidean coordinates of the SIM UPA and user ULAs, spherical-wave distances,
  near-field LoS MIMO channels, and both radial and angular near-field discrimination (Remark 1).
* `Papers.arxiv_2408_01684.simLayerSpacing`, `Papers.arxiv_2408_01684.inPlaneMetaAtomDist`,
  `Papers.arxiv_2408_01684.interLayerMetaAtomDist`,
  `Papers.arxiv_2408_01684.interLayerObliquityCos`,
  `Papers.arxiv_2408_01684.bsToFirstLayerDist`,
  `Papers.arxiv_2408_01684.bsToFirstLayerDist_oneBased_eq_zeroBased`,
  `Papers.arxiv_2408_01684.distancePathLoss`:
  physical metasurface geometry, inter-layer obliquity cosine bounds, base-station-to-first-layer
  distances with 1-based/0-based indexing equivalence, and power-law path-loss decay.

## Source correspondence

* Section II.A: metasurface phase-shift vectors $\boldsymbol{\phi}_l$, diagonal matrices
  $\mathbf{\Phi}^l = \mathrm{diag}(\boldsymbol{\phi}_l)$, and the unit-modulus torus
  $|\phi_n^l| = 1$.
* Section II.B, Eqs. (1)-(6) and Remark 1: Rayleigh-Sommerfeld diffraction formula, multi-layer
  SIM transfer matrix $\mathbf{G}$, 3D SIM and user coordinates, spherical-wave near-field LoS
  channel matrix $\mathbf{H}_k$, and polar distance representation.
* Section IV.A.4 (proof of Lemma 1): layer factorization
  $\mathbf{G} = \mathbf{R}_l \mathbf{\Phi}_l \mathbf{J}_l$.
* Section V, Eqs. (32)–(33): physical simulation geometry $d_{\mathrm{SIM}} =
  T_{\mathrm{SIM}} / L$, in-plane and inter-layer unit cell distances $d_{n,\tilde{n}}$ and
  $d_{n,\tilde{n}}^l$, obliquity factor $\cos x_{n,\tilde{n}}^l = d_{\mathrm{SIM}} /
  d_{n,\tilde{n}}^l$, BS-to-first-layer distance $d_{\tilde{n},m}^1$, and path-loss law
  $\tilde{\beta}_k = C_0 (d_k / \hat{d})^{-\alpha}$.

## Formalization notes

* Minor typographical notes in `arXiv:2408.01684v1` are normalized quietly to their standard
  mathematical expressions: in Section II.B the user reference $y$-coordinate is written $y_k$
  (printed as $y_z$ in the user antenna coordinate display), and in Section V Eq. (33) the
  vertical spacing square in $d_{\tilde{n},m}^1$ is $(\lambda / 2)^2 = \lambda^2 / 4$ (printed as
  $\lambda_2 / 4$). No mathematical errors occur in Sections II.A, II.B (near-field), or V.
-/

public section

namespace Papers.arxiv_2408_01684

open scoped Matrix

/-! ### Section II.A: SIM Phase Shifts, Unitary Diagonal Matrices, and Torus -/

/-- Complex phase-shift factor $e^{i \theta}$ produced by a single metasurface unit cell with
phase angle $\theta \in \mathbb{R}$. -/
noncomputable def phaseShiftEntry (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

/-- Definitional expansion of `phaseShiftEntry`. -/
theorem phaseShiftEntry_def (θ : ℝ) :
    phaseShiftEntry θ = Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Vector of $N$ unit-modulus phase shifts $[\phi_1, \dots, \phi_N]^{\mathsf{T}}$ with
$\phi_n = e^{i \theta_n}$. -/
noncomputable def phaseShiftVec {N : ℕ} (θ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ phaseShiftEntry (θ n)

/-- Definitional expansion of `phaseShiftVec`. -/
theorem phaseShiftVec_def {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftVec θ = fun n ↦ phaseShiftEntry (θ n) := by rfl

/-- Entrywise evaluation of `phaseShiftVec`. -/
@[simp, grind =]
theorem phaseShiftVec_apply {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    phaseShiftVec θ n = phaseShiftEntry (θ n) := by rfl

/-- Diagonal phase-shift matrix $\mathbf{\Phi} = \mathrm{diag}(\boldsymbol{\phi}) \in
\mathbb{C}^{N \times N}$ of a single metasurface layer. -/
def phaseShiftMatrix {N : ℕ} (φ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal φ

/-- Definitional expansion of `phaseShiftMatrix`. -/
theorem phaseShiftMatrix_def {N : ℕ} (φ : Fin N → ℂ) :
    phaseShiftMatrix φ = Matrix.diagonal φ := by rfl

/-- Diagonal entries of `phaseShiftMatrix φ` equal the entries of `φ`. -/
@[simp, grind =]
theorem phaseShiftMatrix_apply_same {N : ℕ} (φ : Fin N → ℂ) (n : Fin N) :
    phaseShiftMatrix φ n n = φ n := by
  rw [phaseShiftMatrix_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `phaseShiftMatrix φ` vanish. -/
theorem phaseShiftMatrix_apply_ne {N : ℕ} (φ : Fin N → ℂ) {m n : Fin N} (h : m ≠ n) :
    phaseShiftMatrix φ m n = 0 := by
  rw [phaseShiftMatrix_def, Matrix.diagonal_apply_ne _ h]

/-- Unit-modulus constraint $|\phi_n| = 1$ for all $n$ on a metasurface phase-shift vector
$\boldsymbol{\phi} \in \mathbb{C}^N$. -/
def IsUnitModulus {N : ℕ} (φ : Fin N → ℂ) : Prop := ∀ n : Fin N, ‖φ n‖ = 1

/-- Characterization of the unit-modulus constraint `IsUnitModulus`. -/
@[simp, grind =]
theorem isUnitModulus_iff {N : ℕ} (φ : Fin N → ℂ) :
    IsUnitModulus φ ↔ ∀ n : Fin N, ‖φ n‖ = 1 := by rfl

/-- Compact unit-modulus phase-shift torus $\{ \boldsymbol{\phi} \in \mathbb{C}^N :
|\phi_n| = 1 \text{ for all } n \}$ of a single metasurface layer. -/
def unitModulusTorus (N : ℕ) : Set (Fin N → ℂ) := {φ | IsUnitModulus φ}

/-- Definitional expansion of `unitModulusTorus`. -/
theorem unitModulusTorus_def (N : ℕ) :
    unitModulusTorus N = {φ | IsUnitModulus φ} := by rfl

/-- Membership characterization for `unitModulusTorus`. -/
@[simp, grind =]
theorem mem_unitModulusTorus_iff {N : ℕ} (φ : Fin N → ℂ) :
    φ ∈ unitModulusTorus N ↔ IsUnitModulus φ := by rfl

/-- Every phase-shift entry $e^{i \theta}$ with $\theta \in \mathbb{R}$ has unit modulus. -/
@[simp]
theorem norm_phaseShiftEntry (θ : ℝ) : ‖phaseShiftEntry θ‖ = 1 := by
  rw [phaseShiftEntry_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- Every metasurface phase-shift entry $e^{i \theta}$ is nonzero. -/
theorem phaseShiftEntry_ne_zero (θ : ℝ) : phaseShiftEntry θ ≠ 0 := by
  rw [phaseShiftEntry_def]
  exact Complex.exp_ne_zero _

/-- Phase shifts multiply by adding angles:
$e^{i(\theta_1 + \theta_2)} = e^{i\theta_1} e^{i\theta_2}$. -/
theorem phaseShiftEntry_add (θ₁ θ₂ : ℝ) :
    phaseShiftEntry (θ₁ + θ₂) = phaseShiftEntry θ₁ * phaseShiftEntry θ₂ := by
  rw [phaseShiftEntry_def, phaseShiftEntry_def, phaseShiftEntry_def]
  push_cast
  rw [mul_add, Complex.exp_add]

/-- A zero phase angle yields the unit phase factor $e^{i \cdot 0} = 1$. -/
@[simp]
theorem phaseShiftEntry_zero : phaseShiftEntry 0 = 1 := by
  rw [phaseShiftEntry_def]
  simp

/-- The complex conjugate of a phase-shift entry negates the phase angle:
$\overline{e^{i \theta}} = e^{-i \theta}$. -/
theorem star_phaseShiftEntry (θ : ℝ) : star (phaseShiftEntry θ) = phaseShiftEntry (-θ) := by
  rw [phaseShiftEntry_def, phaseShiftEntry_def]
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) =
    Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Any phase-shift vector parameterized by real angles satisfies the unit-modulus constraint. -/
theorem isUnitModulus_phaseShiftVec {N : ℕ} (θ : Fin N → ℝ) :
    IsUnitModulus (phaseShiftVec θ) := by
  rw [isUnitModulus_iff]
  intro n
  exact norm_phaseShiftEntry (θ n)

/-- Every unit-modulus complex number $z$ with $\|z\| = 1$ admits a unique-representative phase
angle $\theta \in [0, 2\pi)$ such that $e^{i\theta} = z$. -/
theorem exists_angle_phaseShiftEntry {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), phaseShiftEntry θ = z := by
  let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp only [θ]
    split_ifs with h
    · exact ⟨h, Complex.arg_le_pi z |>.trans_lt (by linarith [Real.pi_pos])⟩
    · have hlt := Complex.neg_pi_lt_arg z
      have hle : z.arg < 0 := lt_of_not_ge h
      exact ⟨by linarith, by linarith⟩
  refine ⟨θ, hθ_mem, ?_⟩
  have hexp_mul : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
    dsimp only [θ]
    split_ifs with h
    · rw [mul_comm]
    · push_cast
      rw [mul_add, mul_comm Complex.I (z.arg : ℂ), Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
        simpa [mul_comm, mul_assoc] using Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
  rw [phaseShiftEntry_def, hexp_mul]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- Equivalence between the unit-modulus constraint $|\phi_n| = 1$ and the angle parameterization
$\phi_n = e^{i\theta_n}$ with $\theta_n \in [0, 2\pi)$ (Section II.A). -/
theorem isUnitModulus_iff_exists_phaseShiftVec {N : ℕ} (φ : Fin N → ℂ) :
    IsUnitModulus φ ↔
      ∃ θ : Fin N → ℝ, (∀ n, θ n ∈ Set.Ico 0 (2 * Real.pi)) ∧ φ = phaseShiftVec θ := by
  constructor
  · intro hφ
    have hcoord : ∀ n, ∃ θ ∈ Set.Ico 0 (2 * Real.pi), phaseShiftEntry θ = φ n :=
      fun n ↦ exists_angle_phaseShiftEntry ((isUnitModulus_iff φ).mp hφ n)
    choose θ hθ_mem hθ_eq using hcoord
    exact ⟨θ, hθ_mem, funext fun n ↦ (hθ_eq n).symm⟩
  · rintro ⟨θ, _, rfl⟩
    exact isUnitModulus_phaseShiftVec θ

/-- A unit-modulus complex number $z \in \mathbb{C}$ satisfies $\bar{z} z = 1$. -/
theorem star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  change (starRingEnd ℂ) z * z = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- A unit-modulus complex number $z \in \mathbb{C}$ satisfies $z \bar{z} = 1$. -/
theorem mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]
  exact star_mul_self_of_norm_eq_one hz

/-- The conjugate transpose of a diagonal phase-shift matrix is the diagonal matrix of
conjugated phase shifts. -/
theorem phaseShiftMatrix_conjTranspose {N : ℕ} (φ : Fin N → ℂ) :
    (phaseShiftMatrix φ)ᴴ = Matrix.diagonal (star φ) := by
  rw [phaseShiftMatrix_def, Matrix.diagonal_conjTranspose]

/-- If $\boldsymbol{\phi}$ has unit-modulus entries, then
$\mathbf{\Phi}^{\mathsf{H}} \mathbf{\Phi} = \mathbf{I}_N$. -/
theorem phaseShiftMatrix_conjTranspose_mul_self {N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    (phaseShiftMatrix φ)ᴴ * phaseShiftMatrix φ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix_def, Matrix.diagonal_mul_diagonal]
  suffices h : (fun i : Fin N ↦ (star φ) i * φ i) = fun _ ↦ (1 : ℂ) by
    rw [h, Matrix.diagonal_one]
  funext i
  exact star_mul_self_of_norm_eq_one ((isUnitModulus_iff φ).mp hφ i)

/-- If $\boldsymbol{\phi}$ has unit-modulus entries, then
$\mathbf{\Phi} \mathbf{\Phi}^{\mathsf{H}} = \mathbf{I}_N$. -/
theorem phaseShiftMatrix_mul_conjTranspose_self {N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    phaseShiftMatrix φ * (phaseShiftMatrix φ)ᴴ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix_def, Matrix.diagonal_mul_diagonal]
  suffices h : (fun i : Fin N ↦ φ i * (star φ) i) = fun _ ↦ (1 : ℂ) by
    rw [h, Matrix.diagonal_one]
  funext i
  exact mul_star_self_of_norm_eq_one ((isUnitModulus_iff φ).mp hφ i)

/-- A diagonal phase-shift matrix with unit-modulus entries belongs to the complex unitary group
$\mathrm{U}(N)$. -/
theorem phaseShiftMatrix_mem_unitaryGroup {N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    phaseShiftMatrix φ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change phaseShiftMatrix φ * (phaseShiftMatrix φ)ᴴ = 1
  exact phaseShiftMatrix_mul_conjTranspose_self hφ

/-- The unit-modulus phase-shift torus `unitModulusTorus N` is compact in $\mathbb{C}^N$. -/
theorem isCompact_unitModulusTorus (N : ℕ) : IsCompact (unitModulusTorus N) := by
  have hEq : unitModulusTorus N = Set.univ.pi (fun _ : Fin N ↦ Metric.sphere (0 : ℂ) 1) := by
    ext φ
    simp only [mem_unitModulusTorus_iff, isUnitModulus_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Metric.mem_sphere, dist_zero_right]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

/-- The unit-modulus phase-shift torus `unitModulusTorus N` is closed in $\mathbb{C}^N$. -/
theorem isClosed_unitModulusTorus (N : ℕ) : IsClosed (unitModulusTorus N) :=
  (isCompact_unitModulusTorus N).isClosed

/-! ### Section II.B: Rayleigh-Sommerfeld Diffraction, SIM Chain, and Frobenius Bounds -/

/-- Rayleigh-Sommerfeld diffraction transmission coefficient
$w_{n,\tilde{n}}^l = \frac{A_t \cos x_{n,\tilde{n}}^l}{r_{n,\tilde{n}}^l}
\left(\frac{1}{2\pi r_{n,\tilde{n}}^l} - i \frac{1}{\lambda}\right)
e^{i 2\pi r_{n,\tilde{n}}^l / \lambda}$
from the $\tilde{n}$-th unit cell on layer $l - 1$ to the $n$-th unit cell on layer $l$. -/
noncomputable def rayleighSommerfeldCoeff (A_t cos_x r lam : ℝ) : ℂ :=
  ((A_t * cos_x / r : ℝ) : ℂ) *
    (((1 / (2 * Real.pi * r) : ℝ) : ℂ) - Complex.I * ((1 / lam : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi * r / lam : ℝ) : ℂ))

/-- Definitional expansion of `rayleighSommerfeldCoeff`. -/
theorem rayleighSommerfeldCoeff_def (A_t cos_x r lam : ℝ) :
    rayleighSommerfeldCoeff A_t cos_x r lam =
      ((A_t * cos_x / r : ℝ) : ℂ) *
        (((1 / (2 * Real.pi * r) : ℝ) : ℂ) - Complex.I * ((1 / lam : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * r / lam : ℝ) : ℂ)) := by rfl

/-- Exact squared modulus of the Rayleigh-Sommerfeld diffraction coefficient:
$|w_{n,\tilde{n}}^l|^2 = \left(\frac{A_t \cos x_{n,\tilde{n}}^l}{r_{n,\tilde{n}}^l}\right)^2
\left(\frac{1}{(2\pi r_{n,\tilde{n}}^l)^2} + \frac{1}{\lambda^2}\right)$. -/
theorem norm_sq_rayleighSommerfeldCoeff (A_t cos_x r lam : ℝ) :
    ‖rayleighSommerfeldCoeff A_t cos_x r lam‖ ^ 2 =
      (A_t * cos_x / r) ^ 2 * ((1 / (2 * Real.pi * r)) ^ 2 + (1 / lam) ^ 2) := by
  rw [rayleighSommerfeldCoeff_def]
  have hexp : ‖Complex.exp (Complex.I * ((2 * Real.pi * r / lam : ℝ) : ℂ))‖ = 1 := by
    rw [← phaseShiftEntry_def (2 * Real.pi * r / lam)]
    exact norm_phaseShiftEntry (2 * Real.pi * r / lam)
  rw [norm_mul, norm_mul, hexp, mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- The Rayleigh-Sommerfeld diffraction coefficient is non-vanishing whenever the unit cell area
$A_t$ and obliquity cosine $\cos x$ are nonzero and the distance $r$ and wavelength $\lambda$
are positive. -/
theorem rayleighSommerfeldCoeff_ne_zero {A_t cos_x r lam : ℝ}
    (hA : A_t ≠ 0) (hc : cos_x ≠ 0) (hr : 0 < r) (hlam : 0 < lam) :
    rayleighSommerfeldCoeff A_t cos_x r lam ≠ 0 := by
  intro hzero
  have hsq := norm_sq_rayleighSommerfeldCoeff A_t cos_x r lam
  rw [hzero, norm_zero, sq, zero_mul] at hsq
  have hfac1 : (A_t * cos_x / r) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (mul_ne_zero hA hc) (ne_of_gt hr))
  have hfac2 : 0 < (1 / (2 * Real.pi * r)) ^ 2 + (1 / lam) ^ 2 := by
    have hlam_pos : 0 < (1 / lam) ^ 2 := sq_pos_of_ne_zero (one_div_ne_zero (ne_of_gt hlam))
    linarith [sq_nonneg (1 / (2 * Real.pi * r))]
  exact (mul_ne_zero hfac1 (ne_of_gt hfac2)) hsq.symm

/-- End-to-end wave-domain response matrix
$\mathbf{G} = \mathbf{\Phi}^L \mathbf{W}^L \cdots \mathbf{\Phi}^2 \mathbf{W}^2 \mathbf{\Phi}^1
\in \mathbb{C}^{N \times N}$ of an $L = m + 1$-layer stacked intelligent metasurface with $m$
inter-layer propagation matrices and $m + 1$ diagonal phase-shift layers. -/
def simChain {N : ℕ} :
    (m : ℕ) → (Fin (m + 1) → Fin N → ℂ) → (Fin m → Matrix (Fin N) (Fin N) ℂ) →
      Matrix (Fin N) (Fin N) ℂ
  | 0, Φ, _ => phaseShiftMatrix (Φ 0)
  | m + 1, Φ, W =>
      phaseShiftMatrix (Φ (Fin.last (m + 1))) * W (Fin.last m) *
        simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc)

/-- Single-layer ($L = 1$, $m = 0$) SIM transfer matrix $\mathbf{G} = \mathbf{\Phi}^1$. -/
@[simp, grind =]
theorem simChain_zero {N : ℕ} (Φ : Fin 1 → Fin N → ℂ) (W : Fin 0 → Matrix (Fin N) (Fin N) ℂ) :
    simChain 0 Φ W = phaseShiftMatrix (Φ 0) := by rfl

/-- Recursive step for the $(m + 2)$-layer SIM transfer matrix. -/
@[simp, grind =]
theorem simChain_succ {N : ℕ} (m : ℕ) (Φ : Fin (m + 2) → Fin N → ℂ)
    (W : Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ) :
    simChain (m + 1) Φ W =
      phaseShiftMatrix (Φ (Fin.last (m + 1))) * W (Fin.last m) *
        simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) := by rfl

/-- Explicit two-layer SIM transfer matrix
$\mathbf{G} = \mathbf{\Phi}^2 \mathbf{W}^2 \mathbf{\Phi}^1$ ($m = 1$ transition). -/
theorem simChain_one {N : ℕ} (Φ : Fin 2 → Fin N → ℂ) (W : Fin 1 → Matrix (Fin N) (Fin N) ℂ) :
    simChain 1 Φ W = phaseShiftMatrix (Φ 1) * W 0 * phaseShiftMatrix (Φ 0) := by rfl

/-- Left partial product $\mathbf{R}_l = \mathbf{\Phi}^L \mathbf{W}^L \cdots
\mathbf{\Phi}^{l+1} \mathbf{W}^{l+1} \in \mathbb{C}^{N \times N}$ isolating all metasurface
layers downstream of layer $l$ in $\mathbf{G} = \mathbf{R}_l \mathbf{\Phi}_l \mathbf{J}_l$. -/
def simLeftFactor {N : ℕ} :
    (m : ℕ) → (Fin (m + 1) → Fin N → ℂ) → (Fin m → Matrix (Fin N) (Fin N) ℂ) →
      Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ
  | 0, _, _, _ => 1
  | m + 1, Φ, W, l =>
      Fin.lastCases 1
        (fun l' ↦
          phaseShiftMatrix (Φ (Fin.last (m + 1))) * W (Fin.last m) *
            simLeftFactor m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) l')
        l

/-- Right partial product $\mathbf{J}_l = \mathbf{W}^l \mathbf{\Phi}^{l-1} \mathbf{W}^{l-1} \cdots
\mathbf{\Phi}^1 \in \mathbb{C}^{N \times N}$ isolating all metasurface layers upstream of
layer $l$ in $\mathbf{G} = \mathbf{R}_l \mathbf{\Phi}_l \mathbf{J}_l$. -/
def simRightFactor {N : ℕ} :
    (m : ℕ) → (Fin (m + 1) → Fin N → ℂ) → (Fin m → Matrix (Fin N) (Fin N) ℂ) →
      Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ
  | 0, _, _, _ => 1
  | m + 1, Φ, W, l =>
      Fin.lastCases
        (W (Fin.last m) * simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc))
        (fun l' ↦ simRightFactor m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) l')
        l

/-- For a single-layer SIM ($m = 0$), the left factor $\mathbf{R}_0$ equals $\mathbf{I}_N$. -/
@[simp, grind =]
theorem simLeftFactor_zero_layers {N : ℕ} (Φ : Fin 1 → Fin N → ℂ)
    (W : Fin 0 → Matrix (Fin N) (Fin N) ℂ) (l : Fin 1) :
    simLeftFactor 0 Φ W l = 1 := by rfl

/-- At the outermost layer $l = \mathrm{last}\,m$, the left factor equals $\mathbf{I}_N$. -/
@[simp, grind =]
theorem simLeftFactor_last {N : ℕ} (m : ℕ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) :
    simLeftFactor m Φ W (Fin.last m) = 1 := by
  cases m with
  | zero => exact simLeftFactor_zero_layers Φ W (Fin.last 0)
  | succ m => exact Fin.lastCases_last

/-- Recursive step for `simLeftFactor` on upstream layers `Fin.castSucc l'`. -/
@[simp, grind =]
theorem simLeftFactor_castSucc {N : ℕ} (m : ℕ) (Φ : Fin (m + 2) → Fin N → ℂ)
    (W : Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ) (l' : Fin (m + 1)) :
    simLeftFactor (m + 1) Φ W (Fin.castSucc l') =
      phaseShiftMatrix (Φ (Fin.last (m + 1))) * W (Fin.last m) *
        simLeftFactor m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) l' := by
  exact Fin.lastCases_castSucc l'

/-- For a single-layer SIM ($m = 0$), the right factor $\mathbf{J}_0$ equals $\mathbf{I}_N$. -/
@[simp, grind =]
theorem simRightFactor_zero_layers {N : ℕ} (Φ : Fin 1 → Fin N → ℂ)
    (W : Fin 0 → Matrix (Fin N) (Fin N) ℂ) (l : Fin 1) :
    simRightFactor 0 Φ W l = 1 := by rfl

/-- At the outermost layer $l = \mathrm{last}\,(m + 1)$, the right factor equals
$\mathbf{W}^{m+1} \mathbf{G}_{m}$. -/
@[simp, grind =]
theorem simRightFactor_last {N : ℕ} (m : ℕ) (Φ : Fin (m + 2) → Fin N → ℂ)
    (W : Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ) :
    simRightFactor (m + 1) Φ W (Fin.last (m + 1)) =
      W (Fin.last m) * simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) := by
  exact Fin.lastCases_last

/-- Recursive step for `simRightFactor` on upstream layers `Fin.castSucc l'`. -/
@[simp, grind =]
theorem simRightFactor_castSucc {N : ℕ} (m : ℕ) (Φ : Fin (m + 2) → Fin N → ℂ)
    (W : Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ) (l' : Fin (m + 1)) :
    simRightFactor (m + 1) Φ W (Fin.castSucc l') =
      simRightFactor m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) l' := by
  exact Fin.lastCases_castSucc l'

/-- At the innermost layer $l = 0$, the right factor $\mathbf{J}_0$ equals $\mathbf{I}_N$. -/
@[simp]
theorem simRightFactor_zero {N : ℕ} (m : ℕ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) :
    simRightFactor m Φ W 0 = 1 := by
  induction m with
  | zero => exact simRightFactor_zero_layers Φ W 0
  | succ m ih =>
      have h0 : (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) := rfl
      rw [h0, simRightFactor_castSucc]
      exact ih (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc)

/-- Exact per-layer factorization $\mathbf{G} = \mathbf{R}_l \mathbf{\Phi}_l \mathbf{J}_l$ of the
multi-layer SIM response matrix for every metasurface layer index $l$. -/
theorem simChain_eq_mul_layer {N : ℕ} (m : ℕ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (l : Fin (m + 1)) :
    simChain m Φ W =
      simLeftFactor m Φ W l * phaseShiftMatrix (Φ l) * simRightFactor m Φ W l := by
  induction m with
  | zero =>
      have hl : l = 0 := by ext; omega
      subst hl
      rw [simChain_zero, simLeftFactor_zero_layers, simRightFactor_zero_layers, one_mul, mul_one]
  | succ m ih =>
      refine Fin.lastCases ?_ ?_ l
      · rw [simLeftFactor_last, simRightFactor_last, simChain_succ, one_mul, Matrix.mul_assoc]
      · intro l'
        rw [simLeftFactor_castSucc, simRightFactor_castSucc, simChain_succ]
        have ih' := ih (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) l'
        simp only [Function.comp_apply] at ih'
        rw [ih']
        simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm of a unit-modulus diagonal phase-shift matrix:
$\|\mathbf{\Phi}\|_F = \sqrt{N}$. -/
theorem frobenius_norm_phaseShiftMatrix {N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    ‖phaseShiftMatrix φ‖ = Real.sqrt N := by
  have hsq : ‖phaseShiftMatrix φ‖ ^ 2 = (N : ℝ) := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hrow : ∀ i : Fin N, ∑ j : Fin N, Complex.normSq (phaseShiftMatrix φ i j) = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [phaseShiftMatrix_apply_same, Complex.normSq_eq_norm_sq,
          (isUnitModulus_iff φ).mp hφ i, one_pow]
      · intro j _ hj
        rw [phaseShiftMatrix_apply_ne φ hj.symm, Complex.normSq_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    simp [hrow]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

open scoped Matrix.Norms.Frobenius in
/-- Left multiplication by a unit-modulus diagonal phase-shift matrix preserves the Frobenius
norm: $\|\mathbf{\Phi} \mathbf{A}\|_F = \|\mathbf{A}\|_F$. -/
theorem frobenius_norm_phaseShiftMatrix_mul {N K : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ)
    (A : Matrix (Fin N) (Fin K) ℂ) :
    ‖phaseShiftMatrix φ * A‖ = ‖A‖ := by
  have hsq : ‖phaseShiftMatrix φ * A‖ ^ 2 = ‖A‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phaseShiftMatrix_def, Matrix.diagonal_mul, Complex.normSq_mul,
      Complex.normSq_eq_norm_sq (φ i), (isUnitModulus_iff φ).mp hφ i, one_pow, one_mul]
  have h1 : 0 ≤ ‖phaseShiftMatrix φ * A‖ := norm_nonneg _
  have h2 : 0 ≤ ‖A‖ := norm_nonneg _
  nlinarith

open scoped Matrix.Norms.Frobenius in
/-- Right multiplication by a unit-modulus diagonal phase-shift matrix preserves the Frobenius
norm: $\|\mathbf{A} \mathbf{\Phi}\|_F = \|\mathbf{A}\|_F$. -/
theorem frobenius_norm_mul_phaseShiftMatrix {K N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ)
    (A : Matrix (Fin K) (Fin N) ℂ) :
    ‖A * phaseShiftMatrix φ‖ = ‖A‖ := by
  have hsq : ‖A * phaseShiftMatrix φ‖ ^ 2 = ‖A‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phaseShiftMatrix_def, Matrix.mul_diagonal, Complex.normSq_mul,
      Complex.normSq_eq_norm_sq (φ j), (isUnitModulus_iff φ).mp hφ j, one_pow, mul_one]
  have h1 : 0 ≤ ‖A * phaseShiftMatrix φ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖A‖ := norm_nonneg _
  nlinarith

open scoped Matrix.Norms.Frobenius in
/-- Submultiplicative Frobenius-norm bound for a multi-layer SIM transfer matrix with unit-modulus
phase shifts: $\|\mathbf{G}\|_F \le \sqrt{N} \prod_{j} \|\mathbf{W}_j\|_F$. -/
theorem frobenius_norm_simChain_le {N : ℕ} (m : ℕ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (hΦ : ∀ l, IsUnitModulus (Φ l)) :
    ‖simChain m Φ W‖ ≤ Real.sqrt N * ∏ j : Fin m, ‖W j‖ := by
  induction m with
  | zero =>
      rw [simChain_zero, frobenius_norm_phaseShiftMatrix (hΦ 0), Fin.prod_univ_zero, mul_one]
  | succ m ih =>
      rw [simChain_succ, Matrix.mul_assoc, frobenius_norm_phaseShiftMatrix_mul (hΦ _)]
      have hmul : ‖W (Fin.last m) * simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc)‖ ≤
          ‖W (Fin.last m)‖ * ‖simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc)‖ :=
        Matrix.frobenius_norm_mul _ _
      have hih := ih (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) (fun l ↦ hΦ (Fin.castSucc l))
      simp only [Function.comp_apply] at hih
      calc
        ‖W (Fin.last m) * simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc)‖
          ≤ ‖W (Fin.last m)‖ * ‖simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc)‖ := hmul
        _ ≤ ‖W (Fin.last m)‖ * (Real.sqrt N * ∏ j : Fin m, ‖W (Fin.castSucc j)‖) := by
          gcongr
        _ = Real.sqrt N * ((∏ j : Fin m, ‖W (Fin.castSucc j)‖) * ‖W (Fin.last m)‖) := by ring
        _ = Real.sqrt N * ∏ j : Fin (m + 1), ‖W j‖ := by
          rw [← Fin.prod_univ_castSucc (fun j : Fin (m + 1) ↦ ‖W j‖)]

/-! ### Section II.B: 3D Near-Field Coordinates, Spherical-Wave Channel, and Remark 1 -/

/-- Horizontal ($y$-axis) column index $c_y(n) = n \bmod N_y$ of the $n$-th unit cell on the
outer metasurface layer of a uniform planar array with $N_y$ elements along the $y$-axis. -/
def simColCoord (N_y n : ℕ) : ℕ := n % N_y

/-- Definitional expansion of `simColCoord`. -/
theorem simColCoord_def (N_y n : ℕ) : simColCoord N_y n = n % N_y := by rfl

/-- Vertical ($z$-axis) row index $c_z(n) = \lfloor n / N_y \rfloor$ of the $n$-th unit cell on
the outer metasurface layer of a uniform planar array with $N_y$ elements along the $y$-axis. -/
def simRowCoord (N_y n : ℕ) : ℕ := n / N_y

/-- Definitional expansion of `simRowCoord`. -/
theorem simRowCoord_def (N_y n : ℕ) : simRowCoord N_y n = n / N_y := by rfl

/-- The row and column coordinates $(c_z(n), c_y(n))$ reconstruct the linear unit cell index $n$
via Euclidean division: $N_y c_z(n) + c_y(n) = n$. -/
theorem simRowCoord_mul_add_simColCoord (N_y n : ℕ) :
    N_y * simRowCoord N_y n + simColCoord N_y n = n := by
  rw [simRowCoord_def, simColCoord_def]
  exact Nat.div_add_mod n N_y

/-- Guarded bound on the column coordinate: $c_y(n) < N_y$ whenever $N_y > 0$. -/
theorem simColCoord_lt {N_y : ℕ} (hy : 0 < N_y) (n : ℕ) : simColCoord N_y n < N_y := by
  rw [simColCoord_def]
  exact Nat.mod_lt n hy

/-- Guarded bound on the row coordinate: $c_z(n) < N_z$ whenever $N_y > 0$ and
$n < N_z N_y$. -/
theorem simRowCoord_lt {N_z N_y : ℕ} (hy : 0 < N_y) {n : ℕ} (hn : n < N_z * N_y) :
    simRowCoord N_y n < N_z := by
  rw [simRowCoord_def, Nat.div_lt_iff_lt_mul hy]
  exact hn

/-- Three-dimensional Cartesian coordinates
$\mathbf{s}_n = [0, c_y(n) d_S + y_s, c_z(n) d_S + z_f]^{\mathsf{T}} \in \mathbb{R}^3$
of the $n$-th element of the outer metasurface layer located in the $YZ$-plane. -/
noncomputable def simElementPos (N_y : ℕ) (d_S y_s z_f : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (simColCoord N_y n : ℝ) * d_S + y_s, (simRowCoord N_y n : ℝ) * d_S + z_f]

/-- Definitional expansion of `simElementPos`. -/
theorem simElementPos_def (N_y : ℕ) (d_S y_s z_f : ℝ) (n : ℕ) :
    simElementPos N_y d_S y_s z_f n =
      WithLp.toLp 2
        ![0, (simColCoord N_y n : ℝ) * d_S + y_s, (simRowCoord N_y n : ℝ) * d_S + z_f] := by rfl

/-- The $x$-coordinate of `simElementPos` vanishes. -/
@[simp, grind =]
theorem simElementPos_zero (N_y : ℕ) (d_S y_s z_f : ℝ) (n : ℕ) :
    simElementPos N_y d_S y_s z_f n 0 = 0 := by rfl

/-- The $y$-coordinate of `simElementPos`. -/
@[simp, grind =]
theorem simElementPos_one (N_y : ℕ) (d_S y_s z_f : ℝ) (n : ℕ) :
    simElementPos N_y d_S y_s z_f n 1 = (simColCoord N_y n : ℝ) * d_S + y_s := by rfl

/-- The $z$-coordinate of `simElementPos`. -/
@[simp, grind =]
theorem simElementPos_two (N_y : ℕ) (d_S y_s z_f : ℝ) (n : ℕ) :
    simElementPos N_y d_S y_s z_f n 2 = (simRowCoord N_y n : ℝ) * d_S + z_f := by rfl

/-- Three-dimensional Cartesian coordinates
$\mathbf{u}_m^k = [x_k, m d_m + y_k, 0]^{\mathsf{T}} \in \mathbb{R}^3$
of the $m$-th antenna (0-indexed) of user $k$'s uniform linear array parallel to the $y$-axis in
the $XY$-plane. -/
noncomputable def userAntennaPos (x_k y_k d_m : ℝ) (m : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_k, (m : ℝ) * d_m + y_k, 0]

/-- Definitional expansion of `userAntennaPos`. -/
theorem userAntennaPos_def (x_k y_k d_m : ℝ) (m : ℕ) :
    userAntennaPos x_k y_k d_m m = WithLp.toLp 2 ![x_k, (m : ℝ) * d_m + y_k, 0] := by rfl

/-- The $x$-coordinate of `userAntennaPos`. -/
@[simp, grind =]
theorem userAntennaPos_zero (x_k y_k d_m : ℝ) (m : ℕ) :
    userAntennaPos x_k y_k d_m m 0 = x_k := by rfl

/-- The $y$-coordinate of `userAntennaPos`. -/
@[simp, grind =]
theorem userAntennaPos_one (x_k y_k d_m : ℝ) (m : ℕ) :
    userAntennaPos x_k y_k d_m m 1 = (m : ℝ) * d_m + y_k := by rfl

/-- The $z$-coordinate of `userAntennaPos` vanishes. -/
@[simp, grind =]
theorem userAntennaPos_two (x_k y_k d_m : ℝ) (m : ℕ) :
    userAntennaPos x_k y_k d_m m 2 = 0 := by rfl

/-- Polar-parameterized three-dimensional coordinates
$[\hat{d}_k \cos \hat{\vartheta}_k, \hat{d}_k \sin \hat{\vartheta}_k + m d_m, 0]^{\mathsf{T}}
\in \mathbb{R}^3$ of the $m$-th antenna of user $k$ in terms of user distance $\hat{d}_k$ and
azimuth angle $\hat{\vartheta}_k$. -/
noncomputable def userAntennaPosPolar (d_hat vartheta d_m : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![d_hat * Real.cos vartheta, d_hat * Real.sin vartheta + (m : ℝ) * d_m, 0]

/-- Definitional expansion of `userAntennaPosPolar`. -/
theorem userAntennaPosPolar_def (d_hat vartheta d_m : ℝ) (m : ℕ) :
    userAntennaPosPolar d_hat vartheta d_m m =
      WithLp.toLp 2
        ![d_hat * Real.cos vartheta, d_hat * Real.sin vartheta + (m : ℝ) * d_m, 0] := by rfl

/-- The $x$-coordinate of `userAntennaPosPolar`. -/
@[simp, grind =]
theorem userAntennaPosPolar_zero (d_hat vartheta d_m : ℝ) (m : ℕ) :
    userAntennaPosPolar d_hat vartheta d_m m 0 = d_hat * Real.cos vartheta := by rfl

/-- The $y$-coordinate of `userAntennaPosPolar`. -/
@[simp, grind =]
theorem userAntennaPosPolar_one (d_hat vartheta d_m : ℝ) (m : ℕ) :
    userAntennaPosPolar d_hat vartheta d_m m 1 = d_hat * Real.sin vartheta + (m : ℝ) * d_m := by
  rfl

/-- The $z$-coordinate of `userAntennaPosPolar` vanishes. -/
@[simp, grind =]
theorem userAntennaPosPolar_two (d_hat vartheta d_m : ℝ) (m : ℕ) :
    userAntennaPosPolar d_hat vartheta d_m m 2 = 0 := by rfl

/-- The polar user-antenna position coincides with the Cartesian user-antenna position whenever
$x_k = \hat{d}_k \cos \hat{\vartheta}_k$ and $y_k = \hat{d}_k \sin \hat{\vartheta}_k$. -/
theorem userAntennaPosPolar_eq_userAntennaPos {x_k y_k d_hat vartheta d_m : ℝ}
    (hx : x_k = d_hat * Real.cos vartheta) (hy : y_k = d_hat * Real.sin vartheta) (m : ℕ) :
    userAntennaPosPolar d_hat vartheta d_m m = userAntennaPos x_k y_k d_m m := by
  ext i
  fin_cases i <;> simp [hx, hy, add_comm]

/-- User azimuth angle $\hat{\vartheta}_k = \arctan(y_k / x_k)$ in the $XY$-plane. -/
noncomputable def userAngle (x_k y_k : ℝ) : ℝ := Real.arctan (y_k / x_k)

/-- Definitional expansion of `userAngle`. -/
theorem userAngle_def (x_k y_k : ℝ) : userAngle x_k y_k = Real.arctan (y_k / x_k) := by rfl

/-- For a user at distance $\hat{d}_k > 0$ and angle $\hat{\vartheta}_k \in (-\pi/2, \pi/2)$,
the azimuth angle formula $\arctan(y_k / x_k)$ recovers $\hat{\vartheta}_k$. -/
theorem arctan_userAngle {d_hat vartheta : ℝ} (hd : 0 < d_hat)
    (hθ₁ : -(Real.pi / 2) < vartheta) (hθ₂ : vartheta < Real.pi / 2) :
    userAngle (d_hat * Real.cos vartheta) (d_hat * Real.sin vartheta) = vartheta := by
  rw [userAngle_def, mul_div_mul_left _ _ (ne_of_gt hd), ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hθ₁ hθ₂]

/-- Euclidean distance $r_{mn}^k = \|\mathbf{u}_m^k - \mathbf{s}_n\|_2$ between a user antenna
at $\mathbf{u}$ and a SIM unit cell at $\mathbf{s}$. -/
noncomputable def nearFieldDist (u s : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖u - s‖

/-- Definitional expansion of `nearFieldDist`. -/
theorem nearFieldDist_def (u s : EuclideanSpace ℝ (Fin 3)) :
    nearFieldDist u s = ‖u - s‖ := by rfl

/-- The Euclidean distance `nearFieldDist u s` is non-negative. -/
theorem nearFieldDist_nonneg (u s : EuclideanSpace ℝ (Fin 3)) : 0 ≤ nearFieldDist u s := by
  rw [nearFieldDist_def]
  exact norm_nonneg _

/-- Explicit closed-form squared Euclidean distance between the $m$-th antenna of user $k$ and
the $n$-th SIM unit cell:
$\|\mathbf{u}_m^k - \mathbf{s}_n\|_2^2 = x_k^2 + (m d_m + y_k - (c_y(n) d_S + y_s))^2 +
(c_z(n) d_S + z_f)^2$. -/
theorem nearFieldDist_sq_eq (N_y : ℕ) (d_S y_s z_f x_k y_k d_m : ℝ) (m n : ℕ) :
    nearFieldDist (userAntennaPos x_k y_k d_m m) (simElementPos N_y d_S y_s z_f n) ^ 2 =
      x_k ^ 2 + ((m : ℝ) * d_m + y_k - ((simColCoord N_y n : ℝ) * d_S + y_s)) ^ 2 +
        ((simRowCoord N_y n : ℝ) * d_S + z_f) ^ 2 := by
  rw [nearFieldDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, userAntennaPos_zero, simElementPos_zero, sub_zero, Real.norm_eq_abs,
    sq_abs, userAntennaPos_one, simElementPos_one, userAntennaPos_two, simElementPos_two,
    zero_sub, neg_sq]

/-- Whenever the user's $x$-coordinate $x_k$ is nonzero, the propagation distance $r_{mn}^k$
between any user antenna and any SIM element in the $YZ$-plane is strictly positive. -/
theorem nearFieldDist_pos_of_x_ne_zero (N_y : ℕ) (d_S y_s z_f : ℝ) {x_k : ℝ} (hx : x_k ≠ 0)
    (y_k d_m : ℝ) (m n : ℕ) :
    0 < nearFieldDist (userAntennaPos x_k y_k d_m m) (simElementPos N_y d_S y_s z_f n) := by
  have hsq := nearFieldDist_sq_eq N_y d_S y_s z_f x_k y_k d_m m n
  have hpos : 0 < nearFieldDist (userAntennaPos x_k y_k d_m m)
      (simElementPos N_y d_S y_s z_f n) ^ 2 := by
    rw [hsq]
    linarith [sq_pos_of_ne_zero hx,
      sq_nonneg ((m : ℝ) * d_m + y_k - ((simColCoord N_y n : ℝ) * d_S + y_s)),
      sq_nonneg ((simRowCoord N_y n : ℝ) * d_S + z_f)]
  have hnonneg := nearFieldDist_nonneg
    (userAntennaPos x_k y_k d_m m) (simElementPos N_y d_S y_s z_f n)
  nlinarith

/-- Free-space path-loss amplitude coefficient $\alpha_{mn}^k = \frac{\lambda}{4\pi r_{mn}^k}$. -/
noncomputable def freeSpacePathLoss (lam r : ℝ) : ℝ := lam / (4 * Real.pi * r)

/-- Definitional expansion of `freeSpacePathLoss`. -/
theorem freeSpacePathLoss_def (lam r : ℝ) :
    freeSpacePathLoss lam r = lam / (4 * Real.pi * r) := by rfl

/-- Free-space path-loss is strictly positive when $\lambda > 0$ and $r > 0$. -/
theorem freeSpacePathLoss_pos {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    0 < freeSpacePathLoss lam r := by
  rw [freeSpacePathLoss_def]
  positivity

/-- Spherical-wave near-field line-of-sight channel entry
$[\mathbf{H}_k]_{mn} = \alpha_{mn}^k \exp(-i 2\pi r_{mn}^k / \lambda)$
between the $n$-th SIM unit cell and the $m$-th antenna of user $k$. -/
noncomputable def nearFieldLoSEntry (lam r : ℝ) : ℂ :=
  ((freeSpacePathLoss lam r : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * r / lam : ℝ) : ℂ))

/-- Definitional expansion of `nearFieldLoSEntry`. -/
theorem nearFieldLoSEntry_def (lam r : ℝ) :
    nearFieldLoSEntry lam r = ((freeSpacePathLoss lam r : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi * r / lam : ℝ) : ℂ)) := by rfl

/-- The modulus of the near-field LoS entry $[\mathbf{H}_k]_{mn}$ equals the free-space
path-loss coefficient $\alpha_{mn}^k = \frac{\lambda}{4\pi r_{mn}^k}$ when $\lambda \ge 0$ and
$r > 0$. -/
@[simp]
theorem norm_nearFieldLoSEntry {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r) :
    ‖nearFieldLoSEntry lam r‖ = freeSpacePathLoss lam r := by
  rw [nearFieldLoSEntry_def]
  have hexp : ‖Complex.exp (-Complex.I * ((2 * Real.pi * r / lam : ℝ) : ℂ))‖ = 1 := by
    have hEq : -Complex.I * ((2 * Real.pi * r / lam : ℝ) : ℂ) =
        Complex.I * ((-(2 * Real.pi * r / lam) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hEq, ← phaseShiftEntry_def]
    exact norm_phaseShiftEntry (-(2 * Real.pi * r / lam))
  rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  rw [freeSpacePathLoss_def]
  positivity

/-- Near-field LoS MIMO channel matrix $\mathbf{H}_k \in \mathbb{C}^{M \times N}$ with entries
$[\mathbf{H}_k]_{mn} = \alpha_{mn}^k \exp(-i 2\pi r_{mn}^k / \lambda)$ induced by the pairwise
antenna-to-unit cell distance matrix $r_{mn}^k$. -/
noncomputable def nearFieldLoSMatrix {M N : ℕ} (lam : ℝ) (r : Fin M → Fin N → ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ nearFieldLoSEntry lam (r m n)

/-- Definitional expansion of `nearFieldLoSMatrix`. -/
theorem nearFieldLoSMatrix_def {M N : ℕ} (lam : ℝ) (r : Fin M → Fin N → ℝ) :
    nearFieldLoSMatrix lam r = Matrix.of fun m n ↦ nearFieldLoSEntry lam (r m n) := by rfl

/-- Entrywise evaluation of `nearFieldLoSMatrix`. -/
@[simp, grind =]
theorem nearFieldLoSMatrix_apply {M N : ℕ} (lam : ℝ) (r : Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    nearFieldLoSMatrix lam r m n = nearFieldLoSEntry lam (r m n) := by rfl

/-- Near-field distance recovery at the reference element: for a user at distance
$\hat{d}_k \ge 0$ and azimuth angle $\hat{\vartheta}_k$, the distance from the user reference
antenna ($m = 0$) to the SIM reference unit cell ($n = 0$ at $y_s = z_f = 0$) equals
$\hat{d}_k$. -/
theorem nearFieldDist_userPolar_ref_eq {d_hat : ℝ} (hd : 0 ≤ d_hat)
    (vartheta d_m : ℝ) (N_y : ℕ) (d_S : ℝ) :
    nearFieldDist (userAntennaPosPolar d_hat vartheta d_m 0)
      (simElementPos N_y d_S 0 0 0) = d_hat := by
  rw [userAntennaPosPolar_eq_userAntennaPos (x_k := d_hat * Real.cos vartheta)
    (y_k := d_hat * Real.sin vartheta) rfl rfl 0]
  have hsq := nearFieldDist_sq_eq N_y d_S 0 0
    (d_hat * Real.cos vartheta) (d_hat * Real.sin vartheta) d_m 0 0
  have htrig : (d_hat * Real.cos vartheta) ^ 2 +
      (((0 : ℕ) : ℝ) * d_m + d_hat * Real.sin vartheta -
        ((simColCoord N_y 0 : ℝ) * d_S + 0)) ^ 2 +
      ((simRowCoord N_y 0 : ℝ) * d_S + 0) ^ 2 = d_hat ^ 2 := by
    simp only [simColCoord_def, simRowCoord_def, Nat.zero_mod, Nat.zero_div, CharP.cast_eq_zero]
    calc
      (d_hat * Real.cos vartheta) ^ 2 +
          (0 * d_m + d_hat * Real.sin vartheta - (0 * d_S + 0)) ^ 2 + (0 * d_S + 0) ^ 2
          = d_hat ^ 2 * (Real.cos vartheta ^ 2 + Real.sin vartheta ^ 2) := by ring
      _ = d_hat ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [htrig] at hsq
  have hnn := nearFieldDist_nonneg
    (userAntennaPos (d_hat * Real.cos vartheta) (d_hat * Real.sin vartheta) d_m 0)
    (simElementPos N_y d_S 0 0 0)
  nlinarith [sq_nonneg (nearFieldDist
    (userAntennaPos (d_hat * Real.cos vartheta) (d_hat * Real.sin vartheta) d_m 0)
    (simElementPos N_y d_S 0 0 0) - d_hat)]

/-- Inline-user range discrimination in the near field: two inline users at the same azimuth
angle $\hat{\vartheta}$ but at distinct positive radial distances $\hat{d}_1 \ne \hat{d}_2$
experience strictly distinct near-field path-loss amplitudes to the SIM reference unit cell. -/
theorem inline_users_distinct_nearFieldLoS_norm {lam d_1 d_2 : ℝ} (hlam : 0 < lam)
    (hd1 : 0 < d_1) (hd2 : 0 < d_2) (hne : d_1 ≠ d_2) (vartheta d_m : ℝ) (N_y : ℕ) (d_S : ℝ) :
    ‖nearFieldLoSEntry lam
      (nearFieldDist (userAntennaPosPolar d_1 vartheta d_m 0) (simElementPos N_y d_S 0 0 0))‖ ≠
    ‖nearFieldLoSEntry lam
      (nearFieldDist (userAntennaPosPolar d_2 vartheta d_m 0)
        (simElementPos N_y d_S 0 0 0))‖ := by
  rw [nearFieldDist_userPolar_ref_eq (le_of_lt hd1),
    nearFieldDist_userPolar_ref_eq (le_of_lt hd2),
    norm_nearFieldLoSEntry (le_of_lt hlam) hd1, norm_nearFieldLoSEntry (le_of_lt hlam) hd2,
    freeSpacePathLoss_def, freeSpacePathLoss_def]
  intro hEq
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  rw [div_eq_div_iff (mul_ne_zero hpi (ne_of_gt hd1)) (mul_ne_zero hpi (ne_of_gt hd2))] at hEq
  exact hne (mul_left_cancel₀ hpi (mul_left_cancel₀ (ne_of_gt hlam) hEq.symm))

/-- Angular discrimination at equal radial distance in the near field: two users at the same
positive distance $\hat{d} > 0$ with distinct azimuth angles $\vartheta_1 \ne \vartheta_2$ in
$(-\pi/2, \pi/2)$ experience distinct near-field distances to an off-origin SIM unit cell. -/
theorem equal_dist_distinct_angles_distinct_nearFieldDist
    {d_hat ϑ₁ ϑ₂ : ℝ} (hd : 0 < d_hat)
    (hϑ₁ : ϑ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hϑ₂ : ϑ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hne : ϑ₁ ≠ ϑ₂) (d_m : ℝ) {N_y : ℕ} (hNy : 2 ≤ N_y) {d_S : ℝ} (hdS : 0 < d_S) :
    nearFieldDist (userAntennaPosPolar d_hat ϑ₁ d_m 0) (simElementPos N_y d_S 0 0 1) ≠
      nearFieldDist (userAntennaPosPolar d_hat ϑ₂ d_m 0) (simElementPos N_y d_S 0 0 1) := by
  have hcol : simColCoord N_y 1 = 1 := by
    rw [simColCoord_def]
    exact Nat.mod_eq_of_lt (by omega)
  have hrow : simRowCoord N_y 1 = 0 := by
    rw [simRowCoord_def]
    exact Nat.div_eq_of_lt (by omega)
  have hsq : ∀ ϑ : ℝ,
      nearFieldDist (userAntennaPosPolar d_hat ϑ d_m 0) (simElementPos N_y d_S 0 0 1) ^ 2 =
        d_hat ^ 2 + d_S ^ 2 - 2 * d_hat * d_S * Real.sin ϑ := by
    intro ϑ
    rw [userAntennaPosPolar_eq_userAntennaPos (x_k := d_hat * Real.cos ϑ)
      (y_k := d_hat * Real.sin ϑ) rfl rfl 0,
      nearFieldDist_sq_eq N_y d_S 0 0 (d_hat * Real.cos ϑ) (d_hat * Real.sin ϑ) d_m 0 1]
    rw [hcol, hrow]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, add_zero]
    calc
      (d_hat * Real.cos ϑ) ^ 2 + (d_hat * Real.sin ϑ - d_S) ^ 2 + 0 ^ 2
        = d_hat ^ 2 * (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2) + d_S ^ 2 -
            2 * d_hat * d_S * Real.sin ϑ := by ring
      _ = d_hat ^ 2 + d_S ^ 2 - 2 * d_hat * d_S * Real.sin ϑ := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
  intro heq
  have hsqeq : nearFieldDist (userAntennaPosPolar d_hat ϑ₁ d_m 0)
      (simElementPos N_y d_S 0 0 1) ^ 2 =
      nearFieldDist (userAntennaPosPolar d_hat ϑ₂ d_m 0)
      (simElementPos N_y d_S 0 0 1) ^ 2 := congrArg (· ^ 2) heq
  rw [hsq ϑ₁, hsq ϑ₂] at hsqeq
  have hsin : Real.sin ϑ₁ = Real.sin ϑ₂ := by
    have hcoeff : 2 * d_hat * d_S ≠ 0 := by positivity
    have hdiff : 2 * d_hat * d_S * Real.sin ϑ₁ = 2 * d_hat * d_S * Real.sin ϑ₂ := by linarith
    exact mul_left_cancel₀ hcoeff hdiff
  exact hne (Real.strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self hϑ₁)
    (Set.Ioo_subset_Icc_self hϑ₂) hsin)

/-! ### Section V: Physical Simulation Geometry and Path-Loss Law -/

/-- Inter-layer metasurface spacing $d_{\mathrm{SIM}} = T_{\mathrm{SIM}} / L$ for a stacked
intelligent metasurface of total thickness $T_{\mathrm{SIM}}$ and $L$ metasurface layers. -/
noncomputable def simLayerSpacing (T_SIM : ℝ) (L : ℕ) : ℝ := T_SIM / (L : ℝ)

/-- Definitional expansion of `simLayerSpacing`. -/
theorem simLayerSpacing_def (T_SIM : ℝ) (L : ℕ) :
    simLayerSpacing T_SIM L = T_SIM / (L : ℝ) := by rfl

/-- The inter-layer spacing $d_{\mathrm{SIM}} = T_{\mathrm{SIM}} / L$ is strictly positive when
$T_{\mathrm{SIM}} > 0$ and $L \ge 1$. -/
theorem simLayerSpacing_pos {T_SIM : ℝ} (hT : 0 < T_SIM) {L : ℕ} (hL : 0 < L) :
    0 < simLayerSpacing T_SIM L := by
  rw [simLayerSpacing_def]
  positivity

/-- In-plane transverse distance
$d_{n,\tilde{n}} = \frac{\lambda}{2} \sqrt{\lfloor |n - \tilde{n}| / N_x \rfloor^2 +
(\mathrm{mod}(|n - \tilde{n}|, N_x))^2}$
between the projections of the $n$-th and $\tilde{n}$-th unit cells on a metasurface with $N_x$
elements per row and half-wavelength spacing $\lambda / 2$. -/
noncomputable def inPlaneMetaAtomDist (lam : ℝ) (N_x n n_tilde : ℕ) : ℝ :=
  (lam / 2) * Real.sqrt
    (((((n : ℤ) - (n_tilde : ℤ)).natAbs / N_x : ℕ) : ℝ) ^ 2 +
      ((((n : ℤ) - (n_tilde : ℤ)).natAbs % N_x : ℕ) : ℝ) ^ 2)

/-- Definitional expansion of `inPlaneMetaAtomDist`. -/
theorem inPlaneMetaAtomDist_def (lam : ℝ) (N_x n n_tilde : ℕ) :
    inPlaneMetaAtomDist lam N_x n n_tilde =
      (lam / 2) * Real.sqrt
        (((((n : ℤ) - (n_tilde : ℤ)).natAbs / N_x : ℕ) : ℝ) ^ 2 +
          ((((n : ℤ) - (n_tilde : ℤ)).natAbs % N_x : ℕ) : ℝ) ^ 2) := by rfl

/-- The in-plane distance between a unit cell index and itself is zero. -/
@[simp]
theorem inPlaneMetaAtomDist_self (lam : ℝ) (N_x n : ℕ) :
    inPlaneMetaAtomDist lam N_x n n = 0 := by
  rw [inPlaneMetaAtomDist_def]
  simp

/-- The in-plane unit cell distance is symmetric in $n$ and $\tilde{n}$. -/
theorem inPlaneMetaAtomDist_comm (lam : ℝ) (N_x n n_tilde : ℕ) :
    inPlaneMetaAtomDist lam N_x n n_tilde = inPlaneMetaAtomDist lam N_x n_tilde n := by
  rw [inPlaneMetaAtomDist_def, inPlaneMetaAtomDist_def,
    ← Int.natAbs_neg ((n : ℤ) - (n_tilde : ℤ)), neg_sub]

/-- The in-plane unit cell distance is non-negative when $\lambda \ge 0$. -/
theorem inPlaneMetaAtomDist_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (N_x n n_tilde : ℕ) :
    0 ≤ inPlaneMetaAtomDist lam N_x n n_tilde := by
  rw [inPlaneMetaAtomDist_def]
  positivity

/-- Three-dimensional inter-layer distance
$d_{n,\tilde{n}}^l = \sqrt{d_{\mathrm{SIM}}^2 + d_{n,\tilde{n}}^2}$
between the $\tilde{n}$-th unit cell of layer $l - 1$ and the $n$-th unit cell of layer $l$. -/
noncomputable def interLayerMetaAtomDist (d_SIM lam : ℝ) (N_x n n_tilde : ℕ) : ℝ :=
  Real.sqrt (d_SIM ^ 2 + inPlaneMetaAtomDist lam N_x n n_tilde ^ 2)

/-- Definitional expansion of `interLayerMetaAtomDist`. -/
theorem interLayerMetaAtomDist_def (d_SIM lam : ℝ) (N_x n n_tilde : ℕ) :
    interLayerMetaAtomDist d_SIM lam N_x n n_tilde =
      Real.sqrt (d_SIM ^ 2 + inPlaneMetaAtomDist lam N_x n n_tilde ^ 2) := by rfl

/-- The inter-layer unit cell distance is bounded below by the layer spacing
$d_{\mathrm{SIM}} \ge 0$. -/
theorem le_interLayerMetaAtomDist {d_SIM : ℝ} (hd : 0 ≤ d_SIM) (lam : ℝ) (N_x n n_tilde : ℕ) :
    d_SIM ≤ interLayerMetaAtomDist d_SIM lam N_x n n_tilde := by
  rw [interLayerMetaAtomDist_def]
  refine (Real.sqrt_sq hd).symm.trans_le (Real.sqrt_le_sqrt ?_)
  linarith [sq_nonneg (inPlaneMetaAtomDist lam N_x n n_tilde)]

/-- The inter-layer unit cell distance is strictly positive whenever $d_{\mathrm{SIM}} > 0$. -/
theorem interLayerMetaAtomDist_pos {d_SIM : ℝ} (hd : 0 < d_SIM) (lam : ℝ) (N_x n n_tilde : ℕ) :
    0 < interLayerMetaAtomDist d_SIM lam N_x n n_tilde :=
  lt_of_lt_of_le hd (le_interLayerMetaAtomDist (le_of_lt hd) lam N_x n n_tilde)

/-- For coaxially aligned unit cells ($n = \tilde{n}$), the inter-layer distance equals
$d_{\mathrm{SIM}}$. -/
@[simp]
theorem interLayerMetaAtomDist_self {d_SIM : ℝ} (hd : 0 ≤ d_SIM) (lam : ℝ) (N_x n : ℕ) :
    interLayerMetaAtomDist d_SIM lam N_x n n = d_SIM := by
  rw [interLayerMetaAtomDist_def]
  simp [Real.sqrt_sq hd]

/-- Inter-layer obliquity factor
$\cos x_{n,\tilde{n}}^l = d_{\mathrm{SIM}} / d_{n,\tilde{n}}^l$. -/
noncomputable def interLayerObliquityCos (d_SIM lam : ℝ) (N_x n n_tilde : ℕ) : ℝ :=
  d_SIM / interLayerMetaAtomDist d_SIM lam N_x n n_tilde

/-- Definitional expansion of `interLayerObliquityCos`. -/
theorem interLayerObliquityCos_def (d_SIM lam : ℝ) (N_x n n_tilde : ℕ) :
    interLayerObliquityCos d_SIM lam N_x n n_tilde =
      d_SIM / interLayerMetaAtomDist d_SIM lam N_x n n_tilde := by rfl

/-- The inter-layer obliquity cosine $\cos x_{n,\tilde{n}}^l$ is strictly positive when
$d_{\mathrm{SIM}} > 0$. -/
theorem interLayerObliquityCos_pos {d_SIM : ℝ} (hd : 0 < d_SIM) (lam : ℝ) (N_x n n_tilde : ℕ) :
    0 < interLayerObliquityCos d_SIM lam N_x n n_tilde :=
  div_pos hd (interLayerMetaAtomDist_pos hd lam N_x n n_tilde)

/-- The inter-layer obliquity cosine satisfies $\cos x_{n,\tilde{n}}^l \le 1$ when
$d_{\mathrm{SIM}} > 0$. -/
theorem interLayerObliquityCos_le_one {d_SIM : ℝ} (hd : 0 < d_SIM) (lam : ℝ) (N_x n n_tilde : ℕ) :
    interLayerObliquityCos d_SIM lam N_x n n_tilde ≤ 1 := by
  rw [interLayerObliquityCos_def, div_le_one (interLayerMetaAtomDist_pos hd lam N_x n n_tilde)]
  exact le_interLayerMetaAtomDist (le_of_lt hd) lam N_x n n_tilde

/-- For coaxially aligned unit cells ($n = \tilde{n}$), the obliquity cosine equals $1$ (normal
incidence). -/
@[simp]
theorem interLayerObliquityCos_self {d_SIM : ℝ} (hd : 0 < d_SIM) (lam : ℝ) (N_x n : ℕ) :
    interLayerObliquityCos d_SIM lam N_x n n = 1 := by
  rw [interLayerObliquityCos_def, interLayerMetaAtomDist_self (le_of_lt hd),
    div_self (ne_of_gt hd)]

/-- Transmission distance $d_{\tilde{n},m}^1$ between the $m$-th base-station antenna and the
$\tilde{n}$-th unit cell on the first metasurface layer of an $N_x \times N_y$ metasurface
centered along the $x$-axis at distance $d_{\mathrm{SIM}}$ from an $N_t$-antenna BS ULA. -/
noncomputable def bsToFirstLayerDist (d_SIM lam : ℝ) (N_x N_y N_t n_tilde m : ℕ) : ℝ :=
  Real.sqrt
    (d_SIM ^ 2 +
      ((((((n_tilde - 1) % N_x : ℕ) : ℝ) - ((N_x : ℝ) - 1) / 2) * (lam / 2) -
        (((m : ℝ) - ((N_t : ℝ) + 1) / 2) * (lam / 2))) ^ 2) +
      (((((n_tilde + N_x - 1) / N_x : ℕ) : ℝ) - ((N_y : ℝ) + 1) / 2) ^ 2 * (lam ^ 2 / 4)))

/-- Definitional expansion of `bsToFirstLayerDist`. -/
theorem bsToFirstLayerDist_def (d_SIM lam : ℝ) (N_x N_y N_t n_tilde m : ℕ) :
    bsToFirstLayerDist d_SIM lam N_x N_y N_t n_tilde m =
      Real.sqrt (d_SIM ^ 2 +
        ((((((n_tilde - 1) % N_x : ℕ) : ℝ) - ((N_x : ℝ) - 1) / 2) * (lam / 2) -
          (((m : ℝ) - ((N_t : ℝ) + 1) / 2) * (lam / 2))) ^ 2) +
        (((((n_tilde + N_x - 1) / N_x : ℕ) : ℝ) - ((N_y : ℝ) + 1) / 2) ^ 2 *
          (lam ^ 2 / 4))) := by rfl

/-- Guarded 1-based to 0-based coordinate equivalence for `bsToFirstLayerDist`: when
$1 \le \tilde{n} = n_0 + 1$ and $N_x > 0$, the 1-based remainder $(\tilde{n} - 1) \bmod N_x$
and ceiling quotient $\lceil \tilde{n} / N_x \rceil = (\tilde{n} + N_x - 1) / N_x$ match
$n_0 \bmod N_x$ and $\lfloor n_0 / N_x \rfloor + 1$, giving the centered 0-based distance
formula. -/
theorem bsToFirstLayerDist_oneBased_eq_zeroBased (d_SIM lam : ℝ) {N_x : ℕ} (hNx : 0 < N_x)
    (N_y N_t : ℕ) {n_tilde n₀ : ℕ} (hn : n_tilde = n₀ + 1) (m : ℕ) :
    (n_tilde - 1) % N_x = n₀ % N_x ∧
      (n_tilde + N_x - 1) / N_x = n₀ / N_x + 1 ∧
      bsToFirstLayerDist d_SIM lam N_x N_y N_t n_tilde m =
        Real.sqrt
          (d_SIM ^ 2 +
            ((((n₀ % N_x : ℕ) : ℝ) - ((N_x : ℝ) - 1) / 2) * (lam / 2) -
              (((m : ℝ) - ((N_t : ℝ) + 1) / 2) * (lam / 2))) ^ 2 +
            (((n₀ / N_x : ℕ) : ℝ) - ((N_y : ℝ) - 1) / 2) ^ 2 * (lam ^ 2 / 4)) := by
  subst hn
  have hmod : (n₀ + 1 - 1) % N_x = n₀ % N_x := by simp
  have hdiv : (n₀ + 1 + N_x - 1) / N_x = n₀ / N_x + 1 := by
    have hadd : n₀ + 1 + N_x - 1 = n₀ + N_x := by omega
    rw [hadd, Nat.add_div_right _ hNx]
  refine ⟨hmod, hdiv, ?_⟩
  rw [bsToFirstLayerDist_def, hmod, hdiv]
  congr 2
  push_cast
  ring_nf

/-- The BS-to-first-layer distance is bounded below by $d_{\mathrm{SIM}} \ge 0$. -/
theorem le_bsToFirstLayerDist {d_SIM : ℝ} (hd : 0 ≤ d_SIM) (lam : ℝ)
    (N_x N_y N_t n_tilde m : ℕ) :
    d_SIM ≤ bsToFirstLayerDist d_SIM lam N_x N_y N_t n_tilde m := by
  rw [bsToFirstLayerDist_def]
  refine (Real.sqrt_sq hd).symm.trans_le (Real.sqrt_le_sqrt ?_)
  have h1 : 0 ≤ ((((((n_tilde - 1) % N_x : ℕ) : ℝ) - ((N_x : ℝ) - 1) / 2) * (lam / 2) -
      (((m : ℝ) - ((N_t : ℝ) + 1) / 2) * (lam / 2))) ^ 2) := sq_nonneg _
  have h2 : 0 ≤ ((((n_tilde + N_x - 1) / N_x : ℕ) : ℝ) - ((N_y : ℝ) + 1) / 2) ^ 2 *
      (lam ^ 2 / 4) := by positivity
  linarith

/-- The BS-to-first-layer distance $d_{\tilde{n},m}^1$ is strictly positive when
$d_{\mathrm{SIM}} > 0$. -/
theorem bsToFirstLayerDist_pos {d_SIM : ℝ} (hd : 0 < d_SIM) (lam : ℝ)
    (N_x N_y N_t n_tilde m : ℕ) :
    0 < bsToFirstLayerDist d_SIM lam N_x N_y N_t n_tilde m :=
  lt_of_lt_of_le hd (le_bsToFirstLayerDist (le_of_lt hd) lam N_x N_y N_t n_tilde m)

/-- Distance-dependent power-law path-loss $\tilde{\beta}_k = C_0 (d_k / \hat{d})^{-\alpha}$
with reference path-loss $C_0$ at reference distance $\hat{d}$ and path-loss exponent $\alpha$. -/
noncomputable def distancePathLoss (C_0 d_k d_hat α : ℝ) : ℝ := C_0 * (d_k / d_hat) ^ (-α)

/-- Definitional expansion of `distancePathLoss`. -/
theorem distancePathLoss_def (C_0 d_k d_hat α : ℝ) :
    distancePathLoss C_0 d_k d_hat α = C_0 * (d_k / d_hat) ^ (-α) := by rfl

/-- At the reference distance $d_k = \hat{d} > 0$, the distance path-loss equals $C_0$. -/
@[simp]
theorem distancePathLoss_self (C_0 : ℝ) {d_hat : ℝ} (hd : 0 < d_hat) (α : ℝ) :
    distancePathLoss C_0 d_hat d_hat α = C_0 := by
  rw [distancePathLoss_def, div_self (ne_of_gt hd), Real.one_rpow, mul_one]

/-- The distance path-loss $\tilde{\beta}_k = C_0 (d_k / \hat{d})^{-\alpha}$ is strictly
positive for $C_0 > 0$, $d_k > 0$, and $\hat{d} > 0$. -/
theorem distancePathLoss_pos {C_0 d_k d_hat : ℝ} (hC : 0 < C_0) (hdk : 0 < d_k)
    (hd : 0 < d_hat) (α : ℝ) : 0 < distancePathLoss C_0 d_k d_hat α := by
  rw [distancePathLoss_def]
  exact mul_pos hC (Real.rpow_pos_of_pos (div_pos hdk hd) (-α))

/-- The distance path-loss $\tilde{\beta}_k = C_0 (d_k / \hat{d})^{-\alpha}$ is strictly
decreasing in the user distance $d_k > 0$ when $C_0 > 0$, $\hat{d} > 0$, and $\alpha > 0$. -/
theorem distancePathLoss_strictAnti {C_0 d_1 d_2 d_hat α : ℝ}
    (hC : 0 < C_0) (hd : 0 < d_hat) (hα : 0 < α) (hd1 : 0 < d_1) (h12 : d_1 < d_2) :
    distancePathLoss C_0 d_2 d_hat α < distancePathLoss C_0 d_1 d_hat α := by
  rw [distancePathLoss_def, distancePathLoss_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (div_pos hd1 hd)
    (div_lt_div_of_pos_right h12 hd) (neg_lt_zero.mpr hα)) hC

end Papers.arxiv_2408_01684
