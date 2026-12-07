module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v2),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Core Definitions for Dual-Polarized Beyond Diagonal RIS (`arXiv:2412.16097v2`)

Core definitions and unfolding/`@[simp]` API lemmas for Nerini and Clerckx, *Dual-Polarized Beyond
Diagonal RIS* (`arXiv:2412.16097v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_16097

open scoped ComplexConjugate Matrix

/-- Wireless channel $h = \mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T$ in the cascaded RIS
system model. -/
def cascadedChannel {N : ℕ} (hR : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hT : Fin N → ℂ) : ℂ := hR ⬝ᵥ Θ.mulVec hT

theorem cascadedChannel_def {N : ℕ} (hR : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hT : Fin N → ℂ) :
    cascadedChannel hR Θ hT = hR ⬝ᵥ Θ.mulVec hT := by unfold cascadedChannel; rfl

@[simp]
theorem cascadedChannel_diagonal {N : ℕ} (hR : Fin N → ℂ) (d : Fin N → ℂ) (hT : Fin N → ℂ) :
    cascadedChannel hR (Matrix.diagonal d) hT = ∑ n : Fin N, hR n * d n * hT n := by
  simp only [cascadedChannel, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Received baseband signal $y = h x + n$. -/
def receivedSignal (h x n : ℂ) : ℂ := h * x + n

theorem receivedSignal_def (h x n : ℂ) : receivedSignal h x n = h * x + n := by
  unfold receivedSignal; rfl

/-- Received power $P_R = P_T |\mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T|^2$. -/
noncomputable def cascadedReceivedPower {N : ℕ} (PT : ℝ) (hR : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (hT : Fin N → ℂ) : ℝ := PT * ‖cascadedChannel hR Θ hT‖ ^ 2

theorem cascadedReceivedPower_def {N : ℕ} (PT : ℝ) (hR : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hT : Fin N → ℂ) :
    cascadedReceivedPower PT hR Θ hT = PT * ‖cascadedChannel hR Θ hT‖ ^ 2 := by
  unfold cascadedReceivedPower; rfl

@[simp]
theorem cascadedReceivedPower_one {N : ℕ} (hR : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hT : Fin N → ℂ) : cascadedReceivedPower 1 hR Θ hT = ‖cascadedChannel hR Θ hT‖ ^ 2 := by
  rw [cascadedReceivedPower_def, one_mul]

/-- A lossless BD-RIS of size $N$ has unitary scattering matrix
$\boldsymbol{\Theta} \in \mathrm{U}(N)$. -/
def IsLosslessRIS {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Θ ∈ Matrix.unitaryGroup (Fin N) ℂ

theorem isLosslessRIS_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) :
    IsLosslessRIS Θ = (Θ ∈ Matrix.unitaryGroup (Fin N) ℂ) := by unfold IsLosslessRIS; rfl

@[simp] theorem isLosslessRIS_iff {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ} :
    IsLosslessRIS Θ ↔ Θ ∈ Matrix.unitaryGroup (Fin N) ℂ := by unfold IsLosslessRIS; exact Iff.rfl

/-- A single-connected RIS (D-RIS) has a diagonal unitary scattering matrix. -/
def IsSingleConnectedRIS {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Θ.IsDiag ∧ Θ ∈ Matrix.unitaryGroup (Fin N) ℂ

theorem isSingleConnectedRIS_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) :
    IsSingleConnectedRIS Θ = (Θ.IsDiag ∧ Θ ∈ Matrix.unitaryGroup (Fin N) ℂ) := by
  unfold IsSingleConnectedRIS; rfl

@[simp] theorem isSingleConnectedRIS_iff {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ} :
    IsSingleConnectedRIS Θ ↔ Θ.IsDiag ∧ Θ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  unfold IsSingleConnectedRIS; exact Iff.rfl

theorem IsSingleConnectedRIS.isLosslessRIS {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (h : IsSingleConnectedRIS Θ) : IsLosslessRIS Θ := (isSingleConnectedRIS_iff.mp h).2

/-- Maximum normalized received power $P_R^{\mathrm{Single}}$ of a single-connected RIS. -/
noncomputable def singleReceivedPower {N : ℕ} (hR hT : Fin N → ℂ) : ℝ :=
  (∑ n : Fin N, ‖hR n * hT n‖) ^ 2

theorem singleReceivedPower_def {N : ℕ} (hR hT : Fin N → ℂ) :
    singleReceivedPower hR hT = (∑ n : Fin N, ‖hR n * hT n‖) ^ 2 := by
  unfold singleReceivedPower; rfl

theorem singleReceivedPower_nonneg {N : ℕ} (hR hT : Fin N → ℂ) :
    0 ≤ singleReceivedPower hR hT := by rw [singleReceivedPower_def]; exact sq_nonneg _

/-- Maximum normalized received power $P_R^{\mathrm{Fully}}$ of a fully-connected BD-RIS. -/
noncomputable def fullyReceivedPower {N : ℕ} (hR hT : Fin N → ℂ) : ℝ :=
  (∑ n : Fin N, ‖hR n‖ ^ 2) * (∑ n : Fin N, ‖hT n‖ ^ 2)

theorem fullyReceivedPower_def {N : ℕ} (hR hT : Fin N → ℂ) :
    fullyReceivedPower hR hT = (∑ n : Fin N, ‖hR n‖ ^ 2) * (∑ n : Fin N, ‖hT n‖ ^ 2) := by
  unfold fullyReceivedPower; rfl

theorem fullyReceivedPower_nonneg {N : ℕ} (hR hT : Fin N → ℂ) :
    0 ≤ fullyReceivedPower hR hT := by
  rw [fullyReceivedPower_def]
  exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Antenna and RIS-element polarization state in a dual-polarized wireless system. -/
inductive Polarization : Type | vertical | horizontal
  deriving DecidableEq, Repr, Inhabited

/-- Orthogonal (opposite) polarization state. -/
def Polarization.opposite : Polarization → Polarization
  | .vertical => .horizontal
  | .horizontal => .vertical

@[simp] theorem Polarization.opposite_vertical : Polarization.vertical.opposite = .horizontal := by
  unfold Polarization.opposite; rfl
@[simp] theorem Polarization.opposite_horizontal : Polarization.horizontal.opposite =
  .vertical := by
  unfold Polarization.opposite; rfl
@[simp] theorem Polarization.opposite_opposite (pol : Polarization) :
    pol.opposite.opposite = pol := by cases pol <;> simp
@[simp] theorem Polarization.opposite_ne_self (pol : Polarization) :
    pol.opposite ≠ pol := by cases pol <;> simp
@[simp] theorem Polarization.ne_opposite_self (pol : Polarization) :
    pol ≠ pol.opposite := by cases pol <;> simp
theorem Polarization.eq_opposite_iff {p q : Polarization} : p = q.opposite ↔ p.opposite = q := by
  cases p <;> cases q <;> simp

/-- Polarization of the $n$-th RIS element: first $N / 2$ vertical, remaining horizontal. -/
def risElementPolarization (N : ℕ) (n : Fin N) : Polarization :=
  if (n : ℕ) < N / 2 then .vertical else .horizontal

theorem risElementPolarization_def (N : ℕ) (n : Fin N) :
    risElementPolarization N n = if (n : ℕ) < N / 2 then .vertical else .horizontal := by
  unfold risElementPolarization; rfl
theorem risElementPolarization_of_lt {N : ℕ} {n : Fin N} (h : (n : ℕ) < N / 2) :
    risElementPolarization N n = .vertical := by simp [risElementPolarization, h]
theorem risElementPolarization_of_ge {N : ℕ} {n : Fin N} (h : N / 2 ≤ (n : ℕ)) :
    risElementPolarization N n = .horizontal := by simp [risElementPolarization, not_lt.mpr h]

/-- Vertically polarized RIS elements ($n < N / 2$). -/
def verticalElements (N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun n : Fin N ↦ (n : ℕ) < N / 2

/-- Horizontally polarized RIS elements ($N / 2 \le n < N$). -/
def horizontalElements (N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun n : Fin N ↦ N / 2 ≤ (n : ℕ)

/-- RIS elements having polarization `pol`. -/
def elementsOfPolarization (N : ℕ) (pol : Polarization) : Finset (Fin N) :=
  Finset.univ.filter fun n : Fin N ↦ risElementPolarization N n = pol

@[simp] theorem mem_verticalElements {N : ℕ} {n : Fin N} :
    n ∈ verticalElements N ↔ (n : ℕ) < N / 2 := by simp [verticalElements]
@[simp] theorem mem_horizontalElements {N : ℕ} {n : Fin N} :
    n ∈ horizontalElements N ↔ N / 2 ≤ (n : ℕ) := by simp [horizontalElements]
@[simp] theorem mem_elementsOfPolarization {N : ℕ} {pol : Polarization} {n : Fin N} :
    n ∈ elementsOfPolarization N pol ↔ risElementPolarization N n = pol := by
  simp [elementsOfPolarization]
@[simp] theorem elementsOfPolarization_vertical (N : ℕ) :
    elementsOfPolarization N .vertical = verticalElements N := by
  ext n; simp [risElementPolarization]
@[simp] theorem elementsOfPolarization_horizontal (N : ℕ) :
    elementsOfPolarization N .horizontal = horizontalElements N := by
  ext n; simp [risElementPolarization]

/-- Polarization power-imbalance vector $\mathbf{p} \in \mathbb{R}^N$ ($1$ on co-polarized,
$\sqrt{\chi}$ on cross-polarized elements). -/
noncomputable def polarizationVector (N : ℕ) (pol : Polarization) (χ : ℝ) (n : Fin N) : ℝ :=
  if risElementPolarization N n = pol then 1 else Real.sqrt χ

theorem polarizationVector_def (N : ℕ) (pol : Polarization) (χ : ℝ) (n : Fin N) :
    polarizationVector N pol χ n =
      if risElementPolarization N n = pol then 1 else Real.sqrt χ := by
  unfold polarizationVector; rfl
theorem polarizationVector_of_eq {N : ℕ} {pol : Polarization} {χ : ℝ} {n : Fin N}
    (h : risElementPolarization N n = pol) :
    polarizationVector N pol χ n = 1 := by simp [polarizationVector, h]
theorem polarizationVector_of_ne {N : ℕ} {pol : Polarization} {χ : ℝ} {n : Fin N}
    (h : risElementPolarization N n ≠ pol) :
    polarizationVector N pol χ n = Real.sqrt χ := by simp [polarizationVector, h]
theorem polarizationVector_nonneg (N : ℕ) (pol : Polarization) (χ : ℝ) (n : Fin N) :
    0 ≤ polarizationVector N pol χ n := by
  dsimp [polarizationVector]; split_ifs
  · exact zero_le_one
  · exact Real.sqrt_nonneg χ

/-- Dual-polarized fading channel $\mathbf{h} = \mathbf{p} \odot \tilde{\mathbf{h}}$. -/
noncomputable def polarizedChannel (N : ℕ) (pol : Polarization) (χ : ℝ) (hTilde : Fin N → ℂ)
    (n : Fin N) : ℂ := (polarizationVector N pol χ n : ℂ) * hTilde n

theorem polarizedChannel_def (N : ℕ) (pol : Polarization) (χ : ℝ) (hTilde : Fin N → ℂ)
    (n : Fin N) : polarizedChannel N pol χ hTilde n =
      (polarizationVector N pol χ n : ℂ) * hTilde n := by unfold polarizedChannel; rfl
@[simp] theorem polarizedChannel_apply (N : ℕ) (pol : Polarization) (χ : ℝ) (hTilde : Fin N → ℂ)
    (n : Fin N) : polarizedChannel N pol χ hTilde n =
      (polarizationVector N pol χ n : ℂ) * hTilde n := by unfold polarizedChannel; rfl

/-- Pure line-of-sight (LoS) channel vector $\tilde{h}_n = e^{j \varphi_n}$. -/
noncomputable def losChannel {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) : ℂ :=
  Complex.exp (Complex.I * (φ n : ℂ))

theorem losChannel_def {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) :
    losChannel φ n = Complex.exp (Complex.I * (φ n : ℂ)) := by unfold losChannel; rfl
@[simp] theorem losChannel_apply {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) :
    losChannel φ n = Complex.exp (Complex.I * (φ n : ℂ)) := by unfold losChannel; rfl
theorem norm_losChannel {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) : ‖losChannel φ n‖ = 1 := by
  rw [losChannel_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Predicate that $\tilde{\mathbf{h}} \in \mathbb{C}^N$ is an LoS channel ($|\tilde{h}_n| = 1$). -/
def IsLoSChannel {N : ℕ} (hTilde : Fin N → ℂ) : Prop := ∀ n : Fin N, ‖hTilde n‖ = 1

theorem isLoSChannel_def {N : ℕ} (hTilde : Fin N → ℂ) :
    IsLoSChannel hTilde = (∀ n : Fin N, ‖hTilde n‖ = 1) := by unfold IsLoSChannel; rfl
theorem isLoSChannel_losChannel {N : ℕ} (φ : Fin N → ℝ) :
    IsLoSChannel (losChannel φ) := fun n ↦ norm_losChannel φ n
theorem IsLoSChannel.norm_eq_one {N : ℕ} {hTilde : Fin N → ℂ} (h : IsLoSChannel hTilde)
    (n : Fin N) : ‖hTilde n‖ = 1 := (isLoSChannel_def hTilde ▸ h) n
theorem IsLoSChannel.norm_sq_eq_one {N : ℕ} {hTilde : Fin N → ℂ} (h : IsLoSChannel hTilde)
    (n : Fin N) : ‖hTilde n‖ ^ 2 = 1 := by rw [h.norm_eq_one n, one_pow]

end Papers.arxiv_2412_16097
