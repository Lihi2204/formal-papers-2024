module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v1),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.NeuralKernel.Defs
public import PaperLib.Statistics.GaussianProcess.NeuralKernel.BivariateGaussian
public import PaperLib.Statistics.GaussianProcess.NeuralKernel.PositiveSemidef
public import Papers.arxiv_2406_02105.SetupAndNC1
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Limiting NNGP and NTK Kernels and Gaussian Initialization Expectations

This module formalizes Section 5.1 (Limiting NNGP Kernel), Section 5.2 (Limiting NTK and Remark on
the limiting NTK), and Appendix B (Limiting NNGP and NTK for $\mathrm{ReLU}$) of Vignesh
Kothapalli and Tom Tirer, *"Can Kernel Methods Explain How the Data Affects Neural Collapse?"*
(`arXiv:2406.02105v1`).

## Main declarations

* `Papers.arxiv_2406_02105.nngpPreKernel`: limiting NNGP layer-1 pre-activation kernel
  $K_{GP}^{(1)}(\mathbf{x}, \mathbf{x}') = \sigma_b^2 + \frac{\sigma_w^2}{d_0}
  \langle \mathbf{x}, \mathbf{x}' \rangle$, with symmetry, diagonal nonnegativity/positivity,
  1D specialization `nngpPreKernel_fin_one`, and positive semidefiniteness
  `posSemidef_nngpPreKernel`.
* `Papers.arxiv_2406_02105.subKernelMatrix` and `Papers.arxiv_2406_02105.blockKernelMatrix`:
  class-pair kernel blocks $\mathbf{Q}_{c,c'} \in \mathbb{R}^{n_c \times n_{c'}}$ and full
  $N \times N$ kernel Gram matrix $\mathbf{Q}$, with block-indexing compatibility
  `blockKernelMatrix_sampleFinEquiv`, trace identity `trace_blockKernelMatrix`, and positive
  semidefiniteness inheritance `posSemidef_blockKernelMatrix`.
* `Papers.arxiv_2406_02105.nngpPostKernelErf`, `Papers.arxiv_2406_02105.nngpLayerTwoKernel`,
  `Papers.arxiv_2406_02105.nngpDerivKernelErf`, `Papers.arxiv_2406_02105.ntkKernelGeneral`,
  and `Papers.arxiv_2406_02105.ntkKernelErf`: closed-form $\mathrm{erf}$ NNGP and NTK kernels,
  including the $2 \times 2$ determinant identity `nngpDerivKernelErf_eq_det`, range/positivity
  bounds, and positive semidefiniteness theorems.
* `Papers.arxiv_2406_02105.nngpAngle`, `Papers.arxiv_2406_02105.nngpPostKernelRelu`,
  `Papers.arxiv_2406_02105.nngpDerivKernelRelu`, and `Papers.arxiv_2406_02105.ntkKernelRelu`:
  closed-form $\mathrm{ReLU}$ NNGP and NTK kernels, angle/range bounds, diagonal specializations,
  and unconditional positive semidefiniteness theorems.
* `Papers.arxiv_2406_02105.neuronInitMeasure`, `Papers.arxiv_2406_02105.neuronPreAct`,
  `Papers.arxiv_2406_02105.map_neuronPreAct_pair_neuronInitMeasure`, and
  `Papers.arxiv_2406_02105.twoLayerFCNOfParams`: single-neuron and $d_1$-width Gaussian
  initialization laws for `TwoLayerFCN` and exact expectation identities
  `integral_empiricalPreKernel_twoLayerFCN`, `integral_empiricalPostKernel_erf_twoLayerFCN`, and
  `integral_empiricalPostKernel_relu_twoLayerFCN` recovering the NNGP kernels at any width
  $d_1 \ge 1$ and in the $d_1 \to \infty$ limit.
* `Papers.arxiv_2406_02105.exists_nontrivial_limitingKernels_witness`: concrete non-vacuity
  witness on $d_0 = 2$, $C = 2$ evaluating the NNGP/NTK kernels and `blockKernelMatrix`.

## Source correspondence

* Section 5.1 (`sec:lim_kernels`, Eqs. (10)–(12)): `nngpPreKernel`, `nngpPostKernelErf`,
  `subKernelMatrix`, `blockKernelMatrix`.
* Section 5.2 (`sec:limiting_ntk`, Eqs. (13)–(15) & Remark): `ntkKernelGeneral`,
  `nngpLayerTwoKernel`, `nngpDerivKernelErf`, `nngpDerivKernelErf_eq_det`, `ntkKernelErf`,
  `neuronInitMeasure`, `neuronPreAct`, `map_neuronPreAct_pair_neuronInitMeasure`,
  `integral_empiricalPreKernel_twoLayerFCN`, `integral_empiricalPostKernel_erf_twoLayerFCN`,
  `integral_empiricalPostKernel_relu_twoLayerFCN`.
* Appendix B (`app:lim_nngp_ntk_relu`, Eqs. (22)–(26)): `nngpAngle`, `nngpPostKernelRelu`,
  `nngpDerivKernelRelu`, `ntkKernelRelu`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter PaperLib
open scoped InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Section 5.1: Limiting NNGP Pre-Activation Kernel -/

/-- Limiting NNGP layer-1 pre-activation kernel
$K_{GP}^{(1)}(\mathbf{x}, \mathbf{x}') = \sigma_b^2 + \frac{\sigma_w^2}{d_0}
\langle \mathbf{x}, \mathbf{x}' \rangle$. -/
def nngpPreKernel (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  σ_b ^ 2 + (σ_w ^ 2 / (d₀ : ℝ)) * ⟪x, x'⟫_ℝ

theorem nngpPreKernel_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPreKernel σ_w σ_b x x' = σ_b ^ 2 + (σ_w ^ 2 / (d₀ : ℝ)) * ⟪x, x'⟫_ℝ :=
  rfl

theorem nngpPreKernel_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPreKernel σ_w σ_b x x' = nngpPreKernel σ_w σ_b x' x := by
  simp only [nngpPreKernel_def, real_inner_comm]

theorem nngpPreKernel_self_nonneg (σ_w σ_b : ℝ) {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ nngpPreKernel σ_w σ_b x x := by
  rw [nngpPreKernel_def, real_inner_self_eq_norm_sq]
  positivity

theorem nngpPreKernel_self_pos_iff (σ_w σ_b : ℝ) {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀)) :
    0 < nngpPreKernel σ_w σ_b x x ↔ σ_b ≠ 0 ∨ (0 < d₀ ∧ σ_w ≠ 0 ∧ x ≠ 0) := by
  rw [nngpPreKernel_def, real_inner_self_eq_norm_sq]
  have hb0 : 0 ≤ σ_b ^ 2 := sq_nonneg σ_b
  have hw0 : 0 ≤ (σ_w ^ 2 / (d₀ : ℝ)) * ‖x‖ ^ 2 := by positivity
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hb : σ_b ≠ 0
    · exact Or.inl hb
    · right
      push Not at hb
      subst hb
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
      have h1 : 0 < σ_w ^ 2 / (d₀ : ℝ) := pos_of_mul_pos_left h (sq_nonneg ‖x‖)
      have h2 : 0 < ‖x‖ ^ 2 := pos_of_mul_pos_right h (by positivity)
      have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero fun hd => by simp [hd] at h1
      have hw : σ_w ≠ 0 := fun hw => by simp [hw] at h1
      have hx : x ≠ 0 := norm_ne_zero_iff.mp fun hx => by simp [hx] at h2
      exact ⟨hd₀, hw, hx⟩
  · rcases h with hb | ⟨hd₀, hw, hx⟩
    · linarith [sq_pos_of_ne_zero hb]
    · have hd₀_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀
      have hw_pos : 0 < σ_w ^ 2 := sq_pos_of_ne_zero hw
      have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith [show 0 < (σ_w ^ 2 / (d₀ : ℝ)) * ‖x‖ ^ 2 by positivity]

theorem nngpPreKernel_self_pos {σ_w σ_b : ℝ} {d₀ : ℕ} {x : EuclideanSpace ℝ (Fin d₀)}
    (h : σ_b ≠ 0 ∨ (0 < d₀ ∧ σ_w ≠ 0 ∧ x ≠ 0)) :
    0 < nngpPreKernel σ_w σ_b x x :=
  (nngpPreKernel_self_pos_iff σ_w σ_b x).mpr h

@[simp]
theorem nngpPreKernel_fin_one (σ_w σ_b : ℝ) (x x' : EuclideanSpace ℝ (Fin 1)) :
    nngpPreKernel σ_w σ_b x x' = σ_b ^ 2 + σ_w ^ 2 * (x 0 * x' 0) := by
  rw [nngpPreKernel_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

theorem posSemidef_nngpPreKernel (σ_w σ_b : ℝ) (d₀ : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d₀) => nngpPreKernel σ_w σ_b x y) := by
  have heq :
      (fun x y : EuclideanSpace ℝ (Fin d₀) => nngpPreKernel σ_w σ_b x y) =
        (fun _ _ : EuclideanSpace ℝ (Fin d₀) => σ_b ^ 2) +
          (σ_w ^ 2 / (d₀ : ℝ)) • (fun x y : EuclideanSpace ℝ (Fin d₀) => ⟪x, y⟫_ℝ) := by
    ext x y
    rw [nngpPreKernel_def]
    rfl
  rw [heq]
  exact (TauCeti.posSemidef_const_of_nonneg (sq_nonneg σ_b)).add
    ((posSemidef_inner_gram id).smul (by positivity))

theorem nngpPreKernel_sq_le (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPreKernel σ_w σ_b x x' ^ 2 ≤
      nngpPreKernel σ_w σ_b x x * nngpPreKernel σ_w σ_b x' x' := by
  simpa [RCLike.normSq_eq_def', sq] using
    (posSemidef_nngpPreKernel σ_w σ_b d₀).normSq_le x x'

/-! ### Section 5.1: Block Kernel Gram Matrix -/

/-- Class-pair kernel block $\mathbf{Q}_{c,c'} \in \mathbb{R}^{n_c \times n_{c'}}$ with $(i, j)$
entry $Q(\mathbf{x}^{c, i}, \mathbf{x}^{c', j})$. -/
def subKernelMatrix {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) (c c' : Fin C) :
    Matrix (Fin (n c)) (Fin (n c')) ℝ :=
  Matrix.of fun i j => Q (X ⟨c, i⟩) (X ⟨c', j⟩)

/-- Full $N \times N$ kernel Gram matrix $\mathbf{Q} \in \mathbb{R}^{N \times N}$ indexed by
flat sample indices `Fin (totalSamples n)` via `sampleFinEquiv n`. -/
def blockKernelMatrix {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    Matrix (Fin (totalSamples n)) (Fin (totalSamples n)) ℝ :=
  Matrix.of fun p q => Q (X ((sampleFinEquiv n).symm p)) (X ((sampleFinEquiv n).symm q))

@[simp]
theorem subKernelMatrix_apply {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) (c c' : Fin C) (i : Fin (n c)) (j : Fin (n c')) :
    subKernelMatrix n Q X c c' i j = Q (X ⟨c, i⟩) (X ⟨c', j⟩) :=
  rfl

@[simp]
theorem blockKernelMatrix_apply {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) (p q : Fin (totalSamples n)) :
    blockKernelMatrix n Q X p q =
      Q (X ((sampleFinEquiv n).symm p)) (X ((sampleFinEquiv n).symm q)) :=
  rfl

theorem blockKernelMatrix_sampleFinEquiv {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) (c c' : Fin C) (i : Fin (n c)) (j : Fin (n c')) :
    blockKernelMatrix n Q X (sampleFinEquiv n ⟨c, i⟩) (sampleFinEquiv n ⟨c', j⟩) =
      subKernelMatrix n Q X c c' i j := by
  simp [blockKernelMatrix_apply, subKernelMatrix_apply]

theorem trace_blockKernelMatrix {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    Matrix.trace (blockKernelMatrix n Q X) = ∑ p, Q (X p) (X p) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, blockKernelMatrix_apply]
  exact sum_comp_sampleFinEquiv n fun p => Q (X p) (X p)

theorem blockKernelMatrix_isSymm {C : ℕ} {α : Type*} (n : Fin C → ℕ) {Q : α → α → ℝ}
    (hQ : ∀ x y, Q x y = Q y x) (X : ((c : Fin C) × Fin (n c)) → α) :
    (blockKernelMatrix n Q X).IsSymm := by
  ext p q
  exact hQ _ _

theorem posSemidef_blockKernelMatrix {C : ℕ} {α : Type*} (n : Fin C → ℕ) {Q : α → α → ℝ}
    (hQ : Matrix.PosSemidef Q) (X : ((c : Fin C) × Fin (n c)) → α) :
    (blockKernelMatrix n Q X).PosSemidef := by
  have heq : blockKernelMatrix n Q X =
      (Matrix.of Q).submatrix (fun p => X ((sampleFinEquiv n).symm p))
        (fun p => X ((sampleFinEquiv n).symm p)) := by ext p q; rfl
  rw [heq]
  exact hQ.submatrix fun p => X ((sampleFinEquiv n).symm p)

theorem posSemidef_subKernelMatrix_diag {C : ℕ} {α : Type*} (n : Fin C → ℕ) {Q : α → α → ℝ}
    (hQ : Matrix.PosSemidef Q) (X : ((c : Fin C) × Fin (n c)) → α) (c : Fin C) :
    (subKernelMatrix n Q X c c).PosSemidef := by
  have heq : subKernelMatrix n Q X c c =
      (Matrix.of Q).submatrix (fun i => X ⟨c, i⟩) (fun i => X ⟨c, i⟩) := by ext i j; rfl
  rw [heq]
  exact hQ.submatrix fun i => X ⟨c, i⟩

/-! ### Section 5.1–5.2 & Appendix B: Limiting NNGP and NTK Kernels -/

/-- Limiting NNGP layer-1 post-activation kernel $Q_{GP-Erf}^{(1)}(\mathbf{x}, \mathbf{x}')$
for the $\mathrm{erf}$ activation. -/
def nngpPostKernelErf (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ProbabilityTheory.erfActivationKernel
    (nngpPreKernel σ_w σ_b x x)
    (nngpPreKernel σ_w σ_b x' x')
    (nngpPreKernel σ_w σ_b x x')

theorem nngpPostKernelErf_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPostKernelErf σ_w σ_b x x' =
      ProbabilityTheory.erfActivationKernel
        (nngpPreKernel σ_w σ_b x x)
        (nngpPreKernel σ_w σ_b x' x')
        (nngpPreKernel σ_w σ_b x x') :=
  rfl

theorem nngpPostKernelErf_eq_arcsin (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPostKernelErf σ_w σ_b x x' =
      (2 / Real.pi) * Real.arcsin
        (2 * nngpPreKernel σ_w σ_b x x' /
          (Real.sqrt (1 + 2 * nngpPreKernel σ_w σ_b x x) *
            Real.sqrt (1 + 2 * nngpPreKernel σ_w σ_b x' x'))) := by
  rw [nngpPostKernelErf_def, ProbabilityTheory.erfActivationKernel_def]

theorem nngpPostKernelErf_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPostKernelErf σ_w σ_b x x' = nngpPostKernelErf σ_w σ_b x' x := by
  rw [nngpPostKernelErf_def, nngpPostKernelErf_def,
    ProbabilityTheory.erfActivationKernel_comm, nngpPreKernel_comm σ_w σ_b x x']

theorem abs_nngpPostKernelErf_le_one (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    |nngpPostKernelErf σ_w σ_b x x'| ≤ 1 :=
  ProbabilityTheory.abs_erfActivationKernel_le_one _ _ _

theorem nngpPostKernelErf_self_nonneg (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ nngpPostKernelErf σ_w σ_b x x := by
  have hu : 0 ≤ nngpPreKernel σ_w σ_b x x := nngpPreKernel_self_nonneg σ_w σ_b x
  rw [nngpPostKernelErf_def, ProbabilityTheory.erfActivationKernel_self hu]
  have hasin : 0 ≤ Real.arcsin (2 * nngpPreKernel σ_w σ_b x x /
      (1 + 2 * nngpPreKernel σ_w σ_b x x)) :=
    Real.arcsin_nonneg.mpr (by positivity)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem posSemidef_nngpPostKernelErf (σ_w σ_b : ℝ) (d₀ : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d₀) => nngpPostKernelErf σ_w σ_b x y) :=
  ProbabilityTheory.posSemidef_erfActivationKernel_of_posSemidef
    (posSemidef_nngpPreKernel σ_w σ_b d₀)

/-- Recursive layer-2 NNGP pre-activation kernel
$K_{GP}^{(2)}(\mathbf{x}, \mathbf{x}') = \sigma_b^2 + \sigma_w^2 Q_1(\mathbf{x}, \mathbf{x}')$. -/
def nngpLayerTwoKernel (σ_w σ_b : ℝ) {α : Type*} (Q₁ : α → α → ℝ) (x x' : α) : ℝ :=
  σ_b ^ 2 + σ_w ^ 2 * Q₁ x x'

theorem nngpLayerTwoKernel_def (σ_w σ_b : ℝ) {α : Type*} (Q₁ : α → α → ℝ) (x x' : α) :
    nngpLayerTwoKernel σ_w σ_b Q₁ x x' = σ_b ^ 2 + σ_w ^ 2 * Q₁ x x' :=
  rfl

theorem nngpLayerTwoKernel_comm (σ_w σ_b : ℝ) {α : Type*} {Q₁ : α → α → ℝ}
    (hQ₁ : ∀ x x', Q₁ x x' = Q₁ x' x) (x x' : α) :
    nngpLayerTwoKernel σ_w σ_b Q₁ x x' = nngpLayerTwoKernel σ_w σ_b Q₁ x' x := by
  simp only [nngpLayerTwoKernel_def, hQ₁ x x']

theorem nngpLayerTwoKernel_self_nonneg (σ_w σ_b : ℝ) {α : Type*} {Q₁ : α → α → ℝ}
    {x : α} (hx : 0 ≤ Q₁ x x) :
    0 ≤ nngpLayerTwoKernel σ_w σ_b Q₁ x x := by
  rw [nngpLayerTwoKernel_def]
  positivity

theorem posSemidef_nngpLayerTwoKernel (σ_w σ_b : ℝ) {α : Type*} {Q₁ : α → α → ℝ}
    (hQ₁ : Matrix.PosSemidef Q₁) :
    Matrix.PosSemidef (fun x y : α => nngpLayerTwoKernel σ_w σ_b Q₁ x y) := by
  have heq :
      (fun x y : α => nngpLayerTwoKernel σ_w σ_b Q₁ x y) =
        (fun _ _ : α => σ_b ^ 2) + (σ_w ^ 2) • Q₁ := by
    ext x y
    rw [nngpLayerTwoKernel_def]
    rfl
  rw [heq]
  exact (TauCeti.posSemidef_const_of_nonneg (sq_nonneg σ_b)).add (hQ₁.smul (sq_nonneg σ_w))

/-- Limiting NNGP layer-1 derivative kernel $\dot{Q}_{GP-Erf}^{(1)}(\mathbf{x}, \mathbf{x}')$
for the $\mathrm{erf}$ activation. -/
def nngpDerivKernelErf (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ProbabilityTheory.erfDerivActivationKernel
    (nngpPreKernel σ_w σ_b x x)
    (nngpPreKernel σ_w σ_b x' x')
    (nngpPreKernel σ_w σ_b x x')

theorem nngpDerivKernelErf_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelErf σ_w σ_b x x' =
      ProbabilityTheory.erfDerivActivationKernel
        (nngpPreKernel σ_w σ_b x x)
        (nngpPreKernel σ_w σ_b x' x')
        (nngpPreKernel σ_w σ_b x x') :=
  rfl

/-- Determinant representation of the limiting $\mathrm{erf}$-derivative kernel as
$(4 / \pi) \det(\mathbf{I}_2 + 2 \mathbf{K}^{(1)})^{-1/2}$. -/
theorem nngpDerivKernelErf_eq_det (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelErf σ_w σ_b x x' =
      (4 / Real.pi) *
        (Matrix.det (Matrix.of
          ![![1 + 2 * nngpPreKernel σ_w σ_b x x, 2 * nngpPreKernel σ_w σ_b x x'],
            ![2 * nngpPreKernel σ_w σ_b x' x, 1 + 2 * nngpPreKernel σ_w σ_b x' x']])) ^
          (-(1 : ℝ) / 2) := by
  let u : ℝ := nngpPreKernel σ_w σ_b x x
  let v : ℝ := nngpPreKernel σ_w σ_b x' x'
  let c : ℝ := nngpPreKernel σ_w σ_b x x'
  have hu : 0 ≤ u := nngpPreKernel_self_nonneg σ_w σ_b x
  have hv : 0 ≤ v := nngpPreKernel_self_nonneg σ_w σ_b x'
  have hc : c ^ 2 ≤ u * v := nngpPreKernel_sq_le σ_w σ_b x x'
  have hcomm : nngpPreKernel σ_w σ_b x' x = c := nngpPreKernel_comm σ_w σ_b x' x
  have hdet :
      Matrix.det (Matrix.of
        ![![1 + 2 * nngpPreKernel σ_w σ_b x x, 2 * nngpPreKernel σ_w σ_b x x'],
          ![2 * nngpPreKernel σ_w σ_b x' x, 1 + 2 * nngpPreKernel σ_w σ_b x' x']]) =
        (1 + 2 * u) * (1 + 2 * v) - 4 * c ^ 2 := by
    rw [Matrix.det_fin_two_of]
    change (1 + 2 * u) * (1 + 2 * v) - (2 * c) * (2 * nngpPreKernel σ_w σ_b x' x) = _
    rw [hcomm]; ring
  have hdisc : 0 ≤ (1 + 2 * u) * (1 + 2 * v) - 4 * c ^ 2 := by nlinarith
  rw [nngpDerivKernelErf_def, ProbabilityTheory.erfDerivActivationKernel_def]
  change 4 / Real.pi / Real.sqrt ((1 + 2 * u) * (1 + 2 * v) - 4 * c ^ 2) = _
  rw [hdet, div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hdisc]
  congr 2
  ring

theorem nngpDerivKernelErf_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelErf σ_w σ_b x x' = nngpDerivKernelErf σ_w σ_b x' x := by
  rw [nngpDerivKernelErf_def, nngpDerivKernelErf_def,
    ProbabilityTheory.erfDerivActivationKernel_comm, nngpPreKernel_comm σ_w σ_b x x']

theorem nngpDerivKernelErf_pos (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    0 < nngpDerivKernelErf σ_w σ_b x x' :=
  ProbabilityTheory.erfDerivActivationKernel_pos
    (nngpPreKernel_self_nonneg σ_w σ_b x)
    (nngpPreKernel_self_nonneg σ_w σ_b x')
    (nngpPreKernel_sq_le σ_w σ_b x x')

theorem nngpDerivKernelErf_le_four_div_pi (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelErf σ_w σ_b x x' ≤ 4 / Real.pi := by
  rw [nngpDerivKernelErf_def, ProbabilityTheory.erfDerivActivationKernel_def]
  have hu : 0 ≤ nngpPreKernel σ_w σ_b x x := nngpPreKernel_self_nonneg σ_w σ_b x
  have hv : 0 ≤ nngpPreKernel σ_w σ_b x' x' := nngpPreKernel_self_nonneg σ_w σ_b x'
  have hc : nngpPreKernel σ_w σ_b x x' ^ 2 ≤
      nngpPreKernel σ_w σ_b x x * nngpPreKernel σ_w σ_b x' x' :=
    nngpPreKernel_sq_le σ_w σ_b x x'
  have hge1 : 1 ≤ (1 + 2 * nngpPreKernel σ_w σ_b x x) *
      (1 + 2 * nngpPreKernel σ_w σ_b x' x') - 4 * nngpPreKernel σ_w σ_b x x' ^ 2 := by
    nlinarith
  have hsqrt : 1 ≤ Real.sqrt ((1 + 2 * nngpPreKernel σ_w σ_b x x) *
      (1 + 2 * nngpPreKernel σ_w σ_b x' x') - 4 * nngpPreKernel σ_w σ_b x x' ^ 2) := by
    simpa using Real.sqrt_le_sqrt hge1
  have hpi : 0 < Real.pi := Real.pi_pos
  exact div_le_self (by positivity) hsqrt

theorem posSemidef_nngpDerivKernelErf (σ_w σ_b : ℝ) (d₀ : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d₀) => nngpDerivKernelErf σ_w σ_b x y) :=
  ProbabilityTheory.posSemidef_erfDerivActivationKernel_of_posSemidef
    (posSemidef_nngpPreKernel σ_w σ_b d₀)

/-- General two-layer neural tangent kernel recursive relation
$\Theta^{(2)}_{NTK}(\mathbf{x}, \mathbf{x}') = K_{GP}^{(2)}(\mathbf{x}, \mathbf{x}') +
K_1(\mathbf{x}, \mathbf{x}') \dot{Q}_1(\mathbf{x}, \mathbf{x}')$. -/
def ntkKernelGeneral (σ_w σ_b : ℝ) {α : Type*} (K₁ Q₁ Q₁Dot : α → α → ℝ) (x x' : α) : ℝ :=
  nngpLayerTwoKernel σ_w σ_b Q₁ x x' + K₁ x x' * Q₁Dot x x'

theorem ntkKernelGeneral_def (σ_w σ_b : ℝ) {α : Type*} (K₁ Q₁ Q₁Dot : α → α → ℝ)
    (x x' : α) :
    ntkKernelGeneral σ_w σ_b K₁ Q₁ Q₁Dot x x' =
      nngpLayerTwoKernel σ_w σ_b Q₁ x x' + K₁ x x' * Q₁Dot x x' :=
  rfl

theorem ntkKernelGeneral_comm (σ_w σ_b : ℝ) {α : Type*} {K₁ Q₁ Q₁Dot : α → α → ℝ}
    (hK₁ : ∀ x x', K₁ x x' = K₁ x' x) (hQ₁ : ∀ x x', Q₁ x x' = Q₁ x' x)
    (hQ₁Dot : ∀ x x', Q₁Dot x x' = Q₁Dot x' x) (x x' : α) :
    ntkKernelGeneral σ_w σ_b K₁ Q₁ Q₁Dot x x' =
      ntkKernelGeneral σ_w σ_b K₁ Q₁ Q₁Dot x' x := by
  simp only [ntkKernelGeneral_def, nngpLayerTwoKernel_comm σ_w σ_b hQ₁ x x',
    hK₁ x x', hQ₁Dot x x']

theorem posSemidef_ntkKernelGeneral (σ_w σ_b : ℝ) {α : Type*} {K₁ Q₁ Q₁Dot : α → α → ℝ}
    (hK₁ : Matrix.PosSemidef K₁) (hQ₁ : Matrix.PosSemidef Q₁)
    (hQ₁Dot : Matrix.PosSemidef Q₁Dot) :
    Matrix.PosSemidef (fun x y : α => ntkKernelGeneral σ_w σ_b K₁ Q₁ Q₁Dot x y) := by
  have heq :
      (fun x y : α => ntkKernelGeneral σ_w σ_b K₁ Q₁ Q₁Dot x y) =
        (fun x y : α => nngpLayerTwoKernel σ_w σ_b Q₁ x y) + (K₁ * Q₁Dot) := by
    ext x y
    rw [ntkKernelGeneral_def]
    rfl
  rw [heq]
  exact (posSemidef_nngpLayerTwoKernel σ_w σ_b hQ₁).add (hK₁.hadamard hQ₁Dot)

/-- Limiting two-layer neural tangent kernel $\Theta^{(2)}_{NTK-Erf}(\mathbf{x}, \mathbf{x}')$
for the $\mathrm{erf}$ activation. -/
def ntkKernelErf (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ntkKernelGeneral σ_w σ_b
    (nngpPreKernel σ_w σ_b) (nngpPostKernelErf σ_w σ_b) (nngpDerivKernelErf σ_w σ_b) x x'

theorem ntkKernelErf_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    ntkKernelErf σ_w σ_b x x' =
      nngpLayerTwoKernel σ_w σ_b (nngpPostKernelErf σ_w σ_b) x x' +
        nngpPreKernel σ_w σ_b x x' * nngpDerivKernelErf σ_w σ_b x x' :=
  rfl

theorem ntkKernelErf_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    ntkKernelErf σ_w σ_b x x' = ntkKernelErf σ_w σ_b x' x :=
  ntkKernelGeneral_comm σ_w σ_b (nngpPreKernel_comm σ_w σ_b)
    (nngpPostKernelErf_comm σ_w σ_b) (nngpDerivKernelErf_comm σ_w σ_b) x x'

theorem ntkKernelErf_self_nonneg (σ_w σ_b : ℝ) {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ ntkKernelErf σ_w σ_b x x := by
  rw [ntkKernelErf_def]
  have h1 : 0 ≤ nngpLayerTwoKernel σ_w σ_b (nngpPostKernelErf σ_w σ_b) x x :=
    nngpLayerTwoKernel_self_nonneg σ_w σ_b (nngpPostKernelErf_self_nonneg σ_w σ_b x)
  have h2 : 0 ≤ nngpPreKernel σ_w σ_b x x * nngpDerivKernelErf σ_w σ_b x x :=
    mul_nonneg (nngpPreKernel_self_nonneg σ_w σ_b x) (nngpDerivKernelErf_pos σ_w σ_b x x).le
  linarith

theorem ntkKernelErf_self_pos {σ_w σ_b : ℝ} {d₀ : ℕ} {x : EuclideanSpace ℝ (Fin d₀)}
    (h : σ_b ≠ 0 ∨ (0 < d₀ ∧ σ_w ≠ 0 ∧ x ≠ 0)) :
    0 < ntkKernelErf σ_w σ_b x x := by
  rw [ntkKernelErf_def]
  have h1 : 0 ≤ nngpLayerTwoKernel σ_w σ_b (nngpPostKernelErf σ_w σ_b) x x :=
    nngpLayerTwoKernel_self_nonneg σ_w σ_b (nngpPostKernelErf_self_nonneg σ_w σ_b x)
  have h2 : 0 < nngpPreKernel σ_w σ_b x x * nngpDerivKernelErf σ_w σ_b x x :=
    mul_pos (nngpPreKernel_self_pos h) (nngpDerivKernelErf_pos σ_w σ_b x x)
  linarith

theorem posSemidef_ntkKernelErf (σ_w σ_b : ℝ) (d₀ : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d₀) => ntkKernelErf σ_w σ_b x y) :=
  posSemidef_ntkKernelGeneral σ_w σ_b
    (posSemidef_nngpPreKernel σ_w σ_b d₀)
    (posSemidef_nngpPostKernelErf σ_w σ_b d₀)
    (posSemidef_nngpDerivKernelErf σ_w σ_b d₀)

/-- Arc-cosine correlation angle $\theta(\mathbf{x}, \mathbf{x}') =
\arccos\bigl(K_{GP}^{(1)}(\mathbf{x}, \mathbf{x}') /
\sqrt{K_{GP}^{(1)}(\mathbf{x}, \mathbf{x}) K_{GP}^{(1)}(\mathbf{x}', \mathbf{x}')}\bigr)$
between two inputs under the NNGP pre-activation kernel. -/
def nngpAngle (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ProbabilityTheory.arcCosineAngle
    (nngpPreKernel σ_w σ_b x x)
    (nngpPreKernel σ_w σ_b x' x')
    (nngpPreKernel σ_w σ_b x x')

theorem nngpAngle_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpAngle σ_w σ_b x x' =
      ProbabilityTheory.arcCosineAngle
        (nngpPreKernel σ_w σ_b x x)
        (nngpPreKernel σ_w σ_b x' x')
        (nngpPreKernel σ_w σ_b x x') :=
  rfl

theorem nngpAngle_eq_arccos (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpAngle σ_w σ_b x x' =
      Real.arccos (nngpPreKernel σ_w σ_b x x' /
        Real.sqrt (nngpPreKernel σ_w σ_b x x * nngpPreKernel σ_w σ_b x' x')) := by
  rw [nngpAngle_def, ProbabilityTheory.arcCosineAngle_def]

theorem nngpAngle_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpAngle σ_w σ_b x x' = nngpAngle σ_w σ_b x' x := by
  rw [nngpAngle_def, nngpAngle_def,
    ProbabilityTheory.arcCosineAngle_comm, nngpPreKernel_comm σ_w σ_b x x']

theorem nngpAngle_nonneg (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ nngpAngle σ_w σ_b x x' :=
  ProbabilityTheory.arcCosineAngle_nonneg _ _ _

theorem nngpAngle_le_pi (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpAngle σ_w σ_b x x' ≤ Real.pi :=
  ProbabilityTheory.arcCosineAngle_le_pi _ _ _

theorem nngpAngle_self {σ_w σ_b : ℝ} {d₀ : ℕ} {x : EuclideanSpace ℝ (Fin d₀)}
    (h : σ_b ≠ 0 ∨ (0 < d₀ ∧ σ_w ≠ 0 ∧ x ≠ 0)) :
    nngpAngle σ_w σ_b x x = 0 :=
  ProbabilityTheory.arcCosineAngle_self (nngpPreKernel_self_pos h)

/-- Limiting NNGP layer-1 post-activation kernel $Q_{GP-ReLU}^{(1)}(\mathbf{x}, \mathbf{x}')$
for the $\mathrm{ReLU}$ activation. -/
def nngpPostKernelRelu (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ProbabilityTheory.reluActivationKernel
    (nngpPreKernel σ_w σ_b x x)
    (nngpPreKernel σ_w σ_b x' x')
    (nngpPreKernel σ_w σ_b x x')

theorem nngpPostKernelRelu_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPostKernelRelu σ_w σ_b x x' =
      ProbabilityTheory.reluActivationKernel
        (nngpPreKernel σ_w σ_b x x)
        (nngpPreKernel σ_w σ_b x' x')
        (nngpPreKernel σ_w σ_b x x') :=
  rfl

theorem nngpPostKernelRelu_eq_angle (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPostKernelRelu σ_w σ_b x x' =
      (Real.sqrt (nngpPreKernel σ_w σ_b x x * nngpPreKernel σ_w σ_b x' x') / (2 * Real.pi)) *
        (Real.sin (nngpAngle σ_w σ_b x x') +
          (Real.pi - nngpAngle σ_w σ_b x x') * Real.cos (nngpAngle σ_w σ_b x x')) := by
  rw [nngpPostKernelRelu_def, ProbabilityTheory.reluActivationKernel_def, nngpAngle_def]

theorem nngpPostKernelRelu_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpPostKernelRelu σ_w σ_b x x' = nngpPostKernelRelu σ_w σ_b x' x := by
  rw [nngpPostKernelRelu_def, nngpPostKernelRelu_def,
    ProbabilityTheory.reluActivationKernel_comm, nngpPreKernel_comm σ_w σ_b x x']

theorem nngpPostKernelRelu_nonneg (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ nngpPostKernelRelu σ_w σ_b x x' :=
  ProbabilityTheory.reluActivationKernel_nonneg
    (nngpPreKernel_self_nonneg σ_w σ_b x)
    (nngpPreKernel_self_nonneg σ_w σ_b x')
    (nngpPreKernel_sq_le σ_w σ_b x x')

theorem nngpPostKernelRelu_self (σ_w σ_b : ℝ) {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀)) :
    nngpPostKernelRelu σ_w σ_b x x = nngpPreKernel σ_w σ_b x x / 2 :=
  ProbabilityTheory.reluActivationKernel_self (nngpPreKernel_self_nonneg σ_w σ_b x)

/-- Limiting NNGP layer-1 derivative kernel $\dot{Q}_{GP-ReLU}^{(1)}(\mathbf{x}, \mathbf{x}')$
for the $\mathrm{ReLU}$ activation. -/
def nngpDerivKernelRelu (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ProbabilityTheory.reluDerivActivationKernel
    (nngpPreKernel σ_w σ_b x x)
    (nngpPreKernel σ_w σ_b x' x')
    (nngpPreKernel σ_w σ_b x x')

theorem nngpDerivKernelRelu_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelRelu σ_w σ_b x x' =
      ProbabilityTheory.reluDerivActivationKernel
        (nngpPreKernel σ_w σ_b x x)
        (nngpPreKernel σ_w σ_b x' x')
        (nngpPreKernel σ_w σ_b x x') :=
  rfl

theorem nngpDerivKernelRelu_eq_angle (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelRelu σ_w σ_b x x' =
      (1 / (2 * Real.pi)) * (Real.pi - nngpAngle σ_w σ_b x x') := by
  rw [nngpDerivKernelRelu_def, ProbabilityTheory.reluDerivActivationKernel_def, nngpAngle_def]
  ring

theorem nngpDerivKernelRelu_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelRelu σ_w σ_b x x' = nngpDerivKernelRelu σ_w σ_b x' x := by
  rw [nngpDerivKernelRelu_def, nngpDerivKernelRelu_def,
    ProbabilityTheory.reluDerivActivationKernel_comm, nngpPreKernel_comm σ_w σ_b x x']

theorem nngpDerivKernelRelu_nonneg (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ nngpDerivKernelRelu σ_w σ_b x x' :=
  ProbabilityTheory.reluDerivActivationKernel_nonneg _ _ _

theorem nngpDerivKernelRelu_le_half (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    nngpDerivKernelRelu σ_w σ_b x x' ≤ 1 / 2 :=
  ProbabilityTheory.reluDerivActivationKernel_le_half _ _ _

theorem nngpDerivKernelRelu_self {σ_w σ_b : ℝ} {d₀ : ℕ} {x : EuclideanSpace ℝ (Fin d₀)}
    (h : σ_b ≠ 0 ∨ (0 < d₀ ∧ σ_w ≠ 0 ∧ x ≠ 0)) :
    nngpDerivKernelRelu σ_w σ_b x x = 1 / 2 :=
  ProbabilityTheory.reluDerivActivationKernel_self (nngpPreKernel_self_pos h)

/-- Helper lifting positive semidefiniteness from the positive-diagonal locus `{a // P a}` when
all rows and columns outside `P` vanish identically. -/
private lemma posSemidef_of_pos_locus_and_zero_outside {α : Type*} (M : α → α → ℝ)
    (hSymm : ∀ a b, M b a = M a b) (P : α → Prop)
    (hZero : ∀ a b, ¬ P a → M a b = 0)
    (hPos : ∀ {m : ℕ} (f : Fin m → α), (∀ i, P (f i)) →
      (Matrix.of fun i j => M (f i) (f j)).PosSemidef) :
    Matrix.PosSemidef M := by
  classical
  refine TauCeti.posSemidef_of_support_posSemidef M ?_ fun x => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    exact hSymm a b
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext a b
      exact hSymm a.1 b.1
    · let s : Finset x.support := Finset.univ.filter fun a : x.support => P a.1
      let e : Fin s.card ≃ s := (Finset.equivFin s).symm
      let f : Fin s.card → α := fun i => (e i : α)
      have hf : ∀ i, P (f i) := fun i => (Finset.mem_filter.mp (e i).2).2
      let w : Fin s.card → ℝ := fun i => v (e i).1
      have hquad :
          star v ⬝ᵥ Matrix.mulVec (Matrix.of fun a b : x.support => M a.1 b.1) v =
            star w ⬝ᵥ Matrix.mulVec (Matrix.of fun i j => M (f i) (f j)) w := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
        have hsum_s :
            (∑ a : x.support, ∑ b : x.support, v a * (M a.1 b.1 * v b)) =
              ∑ a ∈ s, ∑ b ∈ s, v a * (M a.1 b.1 * v b) := by
          rw [← Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => ?_)]
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ s) (fun b _ hb => ?_)]
            have hnb : ¬ P b.1 := fun hp => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩)
            have h0 : M a.1 b.1 = 0 := by rw [hSymm]; exact hZero b.1 a.1 hnb
            simp [h0]
          · have hna : ¬ P a.1 := fun hp => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)
            have h0 (b : x.support) : M a.1 b.1 = 0 := hZero a.1 b.1 hna
            simp [h0]
        rw [hsum_s]
        simp_rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
        rfl
      rw [hquad]
      exact (hPos f hf).dotProduct_mulVec_nonneg w

theorem posSemidef_nngpPostKernelRelu (σ_w σ_b : ℝ) (d₀ : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d₀) => nngpPostKernelRelu σ_w σ_b x y) := by
  let K : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₀) → ℝ := nngpPreKernel σ_w σ_b
  have hK := posSemidef_nngpPreKernel σ_w σ_b d₀
  refine posSemidef_of_pos_locus_and_zero_outside
    (fun x y => nngpPostKernelRelu σ_w σ_b x y)
    (fun a b => nngpPostKernelRelu_comm σ_w σ_b b a)
    (fun x => 0 < K x x)
    (fun x y hnx => ?_)
    (fun f hf => ?_)
  · have hx0 : K x x = 0 := le_antisymm (not_lt.mp hnx) (nngpPreKernel_self_nonneg σ_w σ_b x)
    have hxy0 : K x y = 0 := hK.eq_zero_of_apply_self_eq_zero_left hx0
    rw [nngpPostKernelRelu_def]
    change ProbabilityTheory.reluActivationKernel (K x x) (K y y) (K x y) = 0
    rw [hx0, hxy0, ProbabilityTheory.reluActivationKernel_def]
    simp
  · let G : Matrix (Fin _) (Fin _) ℝ := Matrix.of fun i j => K (f i) (f j)
    have hG : G.PosSemidef := hK.submatrix f
    exact ProbabilityTheory.posSemidef_reluActivationKernel_matrix hG hf

theorem posSemidef_nngpDerivKernelRelu (σ_w σ_b : ℝ) (d₀ : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d₀) => nngpDerivKernelRelu σ_w σ_b x y) := by
  let K : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₀) → ℝ := nngpPreKernel σ_w σ_b
  have hK := posSemidef_nngpPreKernel σ_w σ_b d₀
  let N : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₀) → ℝ :=
    fun x y => nngpDerivKernelRelu σ_w σ_b x y - 1 / 4
  have hN : Matrix.PosSemidef N := by
    refine posSemidef_of_pos_locus_and_zero_outside N
      (fun a b => by dsimp only [N]; rw [nngpDerivKernelRelu_comm])
      (fun x => 0 < K x x)
      (fun x y hnx => ?_)
      (fun {m} f hf => ?_)
    · have hx0 : K x x = 0 := le_antisymm (not_lt.mp hnx) (nngpPreKernel_self_nonneg σ_w σ_b x)
      have hxy0 : K x y = 0 := hK.eq_zero_of_apply_self_eq_zero_left hx0
      dsimp only [N]
      rw [nngpDerivKernelRelu_def]
      change ProbabilityTheory.reluDerivActivationKernel (K x x) (K y y) (K x y) - 1 / 4 = 0
      rw [hx0, hxy0, ProbabilityTheory.reluDerivActivationKernel_zero_right]
      ring
    · let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => K (f i) (f j)
      have hG : G.PosSemidef := hK.submatrix f
      let μ : Measure (EuclideanSpace ℝ (Fin m)) := ProbabilityTheory.multivariateGaussian 0 G
      let ind : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)
      have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Ioi
      have hind_sq (t : ℝ) : ind t * ind t = ind t := by
        dsimp only [ind]; by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [ht]
      have hsymm_G (i j : Fin m) : G j i = G i j := by simpa using hG.isHermitian.apply i j
      have hpair (i j : Fin m) :
          (∫ z : EuclideanSpace ℝ (Fin m), ind (z i) * ind (z j) ∂μ) =
            nngpDerivKernelRelu σ_w σ_b (f i) (f j) := by
        let idx : Fin 2 → Fin m := ![i, j]
        have hsub : G.submatrix idx idx = ProbabilityTheory.covMat2 (G i i) (G j j) (G i j) := by
          ext a b
          fin_cases a <;> fin_cases b <;>
            simp [idx, ProbabilityTheory.covMat2_apply_zero_zero,
              ProbabilityTheory.covMat2_apply_zero_one,
              ProbabilityTheory.covMat2_apply_one_zero,
              ProbabilityTheory.covMat2_apply_one_one, hsymm_G]
        have hmap := TauCeti.Probability.map_comp_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin m)) hG idx
        have hm0 : WithLp.toLp 2 (fun k : Fin 2 => (0 : EuclideanSpace ℝ (Fin m)) (idx k)) = 0 := by
          ext k; simp
        rw [hm0, hsub] at hmap
        have hf_meas : StronglyMeasurable
            (fun x : EuclideanSpace ℝ (Fin 2) => ind (x 0) * ind (x 1)) := by
          have hm0' : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
          have hm1' : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
          exact ((hind_meas.comp hm0').mul (hind_meas.comp hm1')).stronglyMeasurable
        have hG_norm : G i j ^ 2 ≤ G i i * G j j := by
          simpa [RCLike.normSq_eq_def', sq] using hG.normSq_le i j
        have hint2' :
            (∫ x : EuclideanSpace ℝ (Fin 2), ind (x 0) * ind (x 1)
              ∂(ProbabilityTheory.multivariateGaussian 0
                (ProbabilityTheory.covMat2 (G i i) (G j j) (G i j)))) =
              ProbabilityTheory.reluDerivActivationKernel (G i i) (G j j) (G i j) :=
          ProbabilityTheory.integral_indicator_pos_mul_indicator_pos_multivariateGaussian
            (hf i) (hf j) hG_norm
        rw [nngpDerivKernelRelu_def]
        change _ = ProbabilityTheory.reluDerivActivationKernel (G i i) (G j j) (G i j)
        rw [← hint2', ← hmap, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
        rfl
      have hmean (i : Fin m) : (∫ z : EuclideanSpace ℝ (Fin m), ind (z i) ∂μ) = 1 / 2 := by
        have hself := hpair i i
        simp_rw [hind_sq] at hself
        rw [hself, nngpDerivKernelRelu_def]
        exact ProbabilityTheory.reluDerivActivationKernel_self (hf i)
      have hmem_raw (i : Fin m) : MemLp (fun z : EuclideanSpace ℝ (Fin m) => ind (z i)) 2 μ := by
        refine MemLp.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
        · exact (hind_meas.comp
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).aestronglyMeasurable
        · dsimp only [ind]; rw [Real.norm_eq_abs]; by_cases hz : z i ∈ Set.Ioi (0 : ℝ) <;> simp [hz]
      have hmem_ind (i : Fin m) :
          MemLp (fun z : EuclideanSpace ℝ (Fin m) => ind (z i) - 1 / 2) 2 μ :=
        (hmem_raw i).sub (memLp_const (1 / 2))
      have hint_ind (i : Fin m) : Integrable (fun z : EuclideanSpace ℝ (Fin m) => ind (z i)) μ :=
        (hmem_raw i).integrable one_le_two
      have hint_prod (i j : Fin m) :
          Integrable (fun z : EuclideanSpace ℝ (Fin m) => ind (z i) * ind (z j)) μ :=
        (hmem_raw i).integrable_mul (hmem_raw j)
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
      · rw [Matrix.isHermitian_iff_isSymm]
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply, N]
        congr 1
        exact nngpDerivKernelRelu_comm σ_w σ_b (f j) (f i)
      · have hint_term (i j : Fin m) :
            Integrable (fun z : EuclideanSpace ℝ (Fin m) =>
              v i * (v j * ((ind (z i) - 1 / 2) * (ind (z j) - 1 / 2)))) μ :=
          (((hmem_ind i).integrable_mul (hmem_ind j)).const_mul (v j)).const_mul (v i)
        have hval_term (i j : Fin m) :
            (∫ z : EuclideanSpace ℝ (Fin m),
              v i * (v j * ((ind (z i) - 1 / 2) * (ind (z j) - 1 / 2))) ∂μ) =
              v i * (N (f i) (f j) * v j) := by
          have hexp (z : EuclideanSpace ℝ (Fin m)) :
              (ind (z i) - 1 / 2) * (ind (z j) - 1 / 2) =
                ind (z i) * ind (z j) - (1 / 2) * ind (z i) -
                  (1 / 2) * ind (z j) + 1 / 4 := by ring
          have h1 : Integrable (fun z => ind (z i) * ind (z j) - (1 / 2) * ind (z i)) μ :=
            (hint_prod i j).sub ((hint_ind i).const_mul (1 / 2))
          have h2 : Integrable (fun z => ind (z i) * ind (z j) - (1 / 2) * ind (z i) -
              (1 / 2) * ind (z j)) μ := h1.sub ((hint_ind j).const_mul (1 / 2))
          simp_rw [hexp]
          rw [integral_const_mul, integral_const_mul,
            integral_add h2 (integrable_const (1 / 4)),
            integral_sub h1 ((hint_ind j).const_mul (1 / 2)),
            integral_sub (hint_prod i j) ((hint_ind i).const_mul (1 / 2)),
            integral_const_mul, integral_const_mul, integral_const,
            hpair i j, hmean i, hmean j]
          simp only [MeasureTheory.probReal_univ, one_smul]; dsimp only [N]; ring
        have hquad :
            star v ⬝ᵥ Matrix.mulVec (Matrix.of fun i j => N (f i) (f j)) v =
              ∫ z : EuclideanSpace ℝ (Fin m), (∑ i : Fin m, v i * (ind (z i) - 1 / 2)) ^ 2 ∂μ := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
          simp_rw [← hval_term]
          have hsum_j (i : Fin m) :
              (∑ j : Fin m, ∫ z : EuclideanSpace ℝ (Fin m),
                v i * (v j * ((ind (z i) - 1 / 2) * (ind (z j) - 1 / 2))) ∂μ) =
                ∫ z : EuclideanSpace ℝ (Fin m),
                  ∑ j : Fin m, v i * (v j * ((ind (z i) - 1 / 2) * (ind (z j) - 1 / 2))) ∂μ :=
            (integral_finsetSum Finset.univ (fun j _ => hint_term i j)).symm
          simp_rw [hsum_j]
          rw [← integral_finsetSum Finset.univ (fun i _ =>
            integrable_finsetSum Finset.univ (fun j _ => hint_term i j))]
          congr 1 with z
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hquad]
        exact integral_nonneg fun z => sq_nonneg _
  have heq :
      (fun x y : EuclideanSpace ℝ (Fin d₀) => nngpDerivKernelRelu σ_w σ_b x y) =
        N + (fun _ _ : EuclideanSpace ℝ (Fin d₀) => (1 / 4 : ℝ)) := by
    ext x y; dsimp only [N]; simp [sub_add_cancel]
  rw [heq]
  exact hN.add (TauCeti.posSemidef_const_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4))

/-- Limiting two-layer neural tangent kernel $\Theta^{(2)}_{NTK-ReLU}(\mathbf{x}, \mathbf{x}')$
for the $\mathrm{ReLU}$ activation. -/
def ntkKernelRelu (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ntkKernelGeneral σ_w σ_b
    (nngpPreKernel σ_w σ_b) (nngpPostKernelRelu σ_w σ_b) (nngpDerivKernelRelu σ_w σ_b) x x'

theorem ntkKernelRelu_def (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    ntkKernelRelu σ_w σ_b x x' =
      nngpLayerTwoKernel σ_w σ_b (nngpPostKernelRelu σ_w σ_b) x x' +
        nngpPreKernel σ_w σ_b x x' * nngpDerivKernelRelu σ_w σ_b x x' :=
  rfl

theorem ntkKernelRelu_comm (σ_w σ_b : ℝ) {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    ntkKernelRelu σ_w σ_b x x' = ntkKernelRelu σ_w σ_b x' x :=
  ntkKernelGeneral_comm σ_w σ_b (nngpPreKernel_comm σ_w σ_b)
    (nngpPostKernelRelu_comm σ_w σ_b) (nngpDerivKernelRelu_comm σ_w σ_b) x x'

theorem ntkKernelRelu_self_nonneg (σ_w σ_b : ℝ) {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ ntkKernelRelu σ_w σ_b x x := by
  rw [ntkKernelRelu_def]
  have h1 : 0 ≤ nngpLayerTwoKernel σ_w σ_b (nngpPostKernelRelu σ_w σ_b) x x :=
    nngpLayerTwoKernel_self_nonneg σ_w σ_b (nngpPostKernelRelu_nonneg σ_w σ_b x x)
  have h2 : 0 ≤ nngpPreKernel σ_w σ_b x x * nngpDerivKernelRelu σ_w σ_b x x :=
    mul_nonneg (nngpPreKernel_self_nonneg σ_w σ_b x) (nngpDerivKernelRelu_nonneg σ_w σ_b x x)
  linarith

theorem ntkKernelRelu_self_pos {σ_w σ_b : ℝ} {d₀ : ℕ} {x : EuclideanSpace ℝ (Fin d₀)}
    (h : σ_b ≠ 0 ∨ (0 < d₀ ∧ σ_w ≠ 0 ∧ x ≠ 0)) :
    0 < ntkKernelRelu σ_w σ_b x x := by
  rw [ntkKernelRelu_def, nngpDerivKernelRelu_self h]
  have h1 : 0 ≤ nngpLayerTwoKernel σ_w σ_b (nngpPostKernelRelu σ_w σ_b) x x :=
    nngpLayerTwoKernel_self_nonneg σ_w σ_b (nngpPostKernelRelu_nonneg σ_w σ_b x x)
  have h2 : 0 < nngpPreKernel σ_w σ_b x x * (1 / 2) := by
    have hp := nngpPreKernel_self_pos h
    linarith
  linarith

theorem posSemidef_ntkKernelRelu (σ_w σ_b : ℝ) (d₀ : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d₀) => ntkKernelRelu σ_w σ_b x y) :=
  posSemidef_ntkKernelGeneral σ_w σ_b
    (posSemidef_nngpPreKernel σ_w σ_b d₀)
    (posSemidef_nngpPostKernelRelu σ_w σ_b d₀)
    (posSemidef_nngpDerivKernelRelu σ_w σ_b d₀)

/-! ### Section 5.1–5.2: Gaussian Initialization Expectation Bridge for `TwoLayerFCN` -/

/-- Single-neuron Gaussian parameter law $\mathcal{N}\bigl(0, \mathrm{diag}(\sigma_b^2,
\sigma_w^2 / d_0, \dots, \sigma_w^2 / d_0)\bigr)$ on `EuclideanSpace ℝ (Fin (d₀ + 1))`, where
index `0` is the bias $b_j^{(1)}$ and indices `k.succ` are the weights $W_{jk}^{(1)}$. -/
def neuronInitMeasure (σ_w σ_b : ℝ) (d₀ : ℕ) : Measure (EuclideanSpace ℝ (Fin (d₀ + 1))) :=
  ProbabilityTheory.multivariateGaussian 0
    (Matrix.diagonal (Fin.cases (σ_b ^ 2) (fun _ => σ_w ^ 2 / (d₀ : ℝ))))

theorem neuronInitMeasure_def (σ_w σ_b : ℝ) (d₀ : ℕ) :
    neuronInitMeasure σ_w σ_b d₀ =
      ProbabilityTheory.multivariateGaussian 0
        (Matrix.diagonal (Fin.cases (σ_b ^ 2) (fun _ => σ_w ^ 2 / (d₀ : ℝ)))) :=
  rfl

/-- `neuronInitMeasure` is a probability measure on `EuclideanSpace ℝ (Fin (d₀ + 1))`. -/
instance instIsProbabilityMeasureNeuronInitMeasure (σ_w σ_b : ℝ) (d₀ : ℕ) :
    MeasureTheory.IsProbabilityMeasure (neuronInitMeasure σ_w σ_b d₀) := by
  dsimp only [neuronInitMeasure]; infer_instance

/-- `neuronInitMeasure` is a Gaussian measure on `EuclideanSpace ℝ (Fin (d₀ + 1))`. -/
instance instIsGaussianNeuronInitMeasure (σ_w σ_b : ℝ) (d₀ : ℕ) :
    ProbabilityTheory.IsGaussian (neuronInitMeasure σ_w σ_b d₀) := by
  dsimp only [neuronInitMeasure]; infer_instance

/-- Single-neuron pre-activation
$z(\mathbf{x}; \theta) = \theta_0 + \sum_{k=1}^{d_0} \theta_k x_k$
for parameter vector $\theta \in \mathbb{R}^{d_0 + 1}$ and input $\mathbf{x} \in \mathbb{R}^{d_0}$.
-/
def neuronPreAct {d₀ : ℕ} (θ : EuclideanSpace ℝ (Fin (d₀ + 1)))
    (x : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  θ 0 + ∑ k : Fin d₀, θ k.succ * x k

theorem neuronPreAct_def {d₀ : ℕ} (θ : EuclideanSpace ℝ (Fin (d₀ + 1)))
    (x : EuclideanSpace ℝ (Fin d₀)) :
    neuronPreAct θ x = θ 0 + ∑ k : Fin d₀, θ k.succ * x k :=
  rfl

private def neuronPreActCLM {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (d₀ + 1))) :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d₀ + 1)) +
    ∑ k : Fin d₀, x k • EuclideanSpace.proj (𝕜 := ℝ) k.succ

private lemma neuronPreActCLM_apply {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀))
    (θ : EuclideanSpace ℝ (Fin (d₀ + 1))) :
    neuronPreActCLM x θ = neuronPreAct θ x := by
  simp only [neuronPreActCLM, add_apply, sum_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, neuronPreAct_def]
  rw [add_right_inj]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma continuous_neuronPreAct {d₀ : ℕ} (x : EuclideanSpace ℝ (Fin d₀)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin (d₀ + 1)) => neuronPreAct θ x) := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin (d₀ + 1)) => neuronPreAct θ x) =
      ⇑(neuronPreActCLM x) :=
    funext fun θ => (neuronPreActCLM_apply x θ).symm
  rw [heq]
  exact (neuronPreActCLM x).continuous

private lemma memLp_two_neuronPreAct (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x : EuclideanSpace ℝ (Fin d₀)) :
    MemLp (fun θ => neuronPreAct θ x) 2 (neuronInitMeasure σ_w σ_b d₀) := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin (d₀ + 1)) => neuronPreAct θ x) =
      ⇑(neuronPreActCLM x) :=
    funext fun θ => (neuronPreActCLM_apply x θ).symm
  rw [heq]
  exact ProbabilityTheory.IsGaussian.memLp_dual (neuronInitMeasure σ_w σ_b d₀)
    (neuronPreActCLM x) 2 (by simp)

private lemma measurable_neuronPreAct_pair {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin (d₀ + 1)) =>
      WithLp.toLp 2 ![neuronPreAct θ x, neuronPreAct θ x']) := by
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_neuronPreAct x).measurable
  · exact (continuous_neuronPreAct x').measurable

/-- Pushforward of the single-neuron Gaussian parameter law under `(neuronPreAct · x,
neuronPreAct · x')` is the centered bivariate Gaussian with `covMat2` covariance given by
`nngpPreKernel`. -/
theorem map_neuronPreAct_pair_neuronInitMeasure (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (neuronInitMeasure σ_w σ_b d₀).map
        (fun θ => WithLp.toLp 2 ![neuronPreAct θ x, neuronPreAct θ x']) =
      ProbabilityTheory.multivariateGaussian 0
        (ProbabilityTheory.covMat2
          (nngpPreKernel σ_w σ_b x x)
          (nngpPreKernel σ_w σ_b x' x')
          (nngpPreKernel σ_w σ_b x x')) := by
  let d : Fin (d₀ + 1) → ℝ := Fin.cases (σ_b ^ 2) (fun _ => σ_w ^ 2 / (d₀ : ℝ))
  let S : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) ℝ := Matrix.diagonal d
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact sq_nonneg σ_b
    · exact div_nonneg (sq_nonneg σ_w) (Nat.cast_nonneg d₀)
  let rowVec : Fin 2 → Fin (d₀ + 1) → ℝ := fun i => Fin.cases 1 (fun k => ![x, x'] i k)
  let L : Matrix (Fin 2) (Fin (d₀ + 1)) ℝ := Matrix.of rowVec
  have hL_apply (θ : EuclideanSpace ℝ (Fin (d₀ + 1))) :
      L.toEuclideanLin θ + 0 = WithLp.toLp 2 ![neuronPreAct θ x, neuronPreAct θ x'] := by
    rw [add_zero]
    ext i
    change (L.mulVec θ.ofLp) i = ![neuronPreAct θ x, neuronPreAct θ x'] i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    fin_cases i <;> simp [L, rowVec, neuronPreAct_def, mul_comm]
  have hinner_eq (u v : EuclideanSpace ℝ (Fin d₀)) :
      ∑ k : Fin d₀, u k * v k = ⟪u, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hcov :
      L * S * L.transpose =
        ProbabilityTheory.covMat2
          (nngpPreKernel σ_w σ_b x x)
          (nngpPreKernel σ_w σ_b x' x')
          (nngpPreKernel σ_w σ_b x x') := by
    ext i j
    rw [Matrix.mul_apply]
    have hrow (a : Fin (d₀ + 1)) : (L * S) i a = L i a * d a := by
      dsimp only [S]; rw [Matrix.mul_diagonal]
    simp_rw [hrow, Matrix.transpose_apply]
    rw [Fin.sum_univ_succ]
    have h0 : L i 0 * d 0 * L j 0 = σ_b ^ 2 := by simp [L, rowVec, d]
    have hsucc :
        (∑ k : Fin d₀, L i k.succ * d k.succ * L j k.succ) =
          (σ_w ^ 2 / (d₀ : ℝ)) * ∑ k : Fin d₀, ![x, x'] i k * ![x, x'] j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [L, rowVec, d, Matrix.of_apply, Fin.cases_succ]
      ring
    rw [h0, hsucc]
    fin_cases i <;> fin_cases j
    · simp [ProbabilityTheory.covMat2_apply_zero_zero, nngpPreKernel_def, hinner_eq]
    · simp [ProbabilityTheory.covMat2_apply_zero_one, nngpPreKernel_def, hinner_eq]
    · simp [ProbabilityTheory.covMat2_apply_one_zero, nngpPreKernel_def, hinner_eq,
        real_inner_comm]
    · simp [ProbabilityTheory.covMat2_apply_one_one, nngpPreKernel_def, hinner_eq]
  have hmean0 : L.toEuclideanLin (0 : EuclideanSpace ℝ (Fin (d₀ + 1))) + 0 = 0 := by simp
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin (d₀ + 1))) hS L 0
  rw [hmean0, hcov] at haff
  rw [neuronInitMeasure_def, ← haff]
  exact congrArg (fun f => (neuronInitMeasure σ_w σ_b d₀).map f)
    (funext fun θ => (hL_apply θ).symm)

private lemma integral_bivariate_neuronInitMeasure (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) (F : ℝ → ℝ → ℝ)
    (hF : StronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => F (z 0) (z 1))) :
    (∫ θ, F (neuronPreAct θ x) (neuronPreAct θ x') ∂(neuronInitMeasure σ_w σ_b d₀)) =
      ∫ z : EuclideanSpace ℝ (Fin 2), F (z 0) (z 1)
        ∂(ProbabilityTheory.multivariateGaussian 0
          (ProbabilityTheory.covMat2
            (nngpPreKernel σ_w σ_b x x)
            (nngpPreKernel σ_w σ_b x' x')
            (nngpPreKernel σ_w σ_b x x'))) := by
  rw [← map_neuronPreAct_pair_neuronInitMeasure σ_w σ_b x x',
    integral_map (measurable_neuronPreAct_pair x x').aemeasurable hF.aestronglyMeasurable]
  rfl

/-- Single-neuron Gaussian expectation of $z(\mathbf{x}; \theta) z(\mathbf{x}'; \theta)$ equals
$K_{GP}^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
theorem integral_neuronPreAct_mul (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (∫ θ, neuronPreAct θ x * neuronPreAct θ x' ∂(neuronInitMeasure σ_w σ_b d₀)) =
      nngpPreKernel σ_w σ_b x x' := by
  let u := nngpPreKernel σ_w σ_b x x
  let v := nngpPreKernel σ_w σ_b x' x'
  let c := nngpPreKernel σ_w σ_b x x'
  let covM := ProbabilityTheory.covMat2 u v c
  have hcovM : covM.PosSemidef := ProbabilityTheory.posSemidef_covMat2
    (nngpPreKernel_self_nonneg σ_w σ_b x)
    (nngpPreKernel_self_nonneg σ_w σ_b x')
    (nngpPreKernel_sq_le σ_w σ_b x x')
  let γ₂ := ProbabilityTheory.multivariateGaussian 0 covM
  have hf_meas : StronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => z 0 * z 1) := by
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (hc0.mul hc1).stronglyMeasurable
  have hp0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) => z 0) 2 γ₂ :=
    ProbabilityTheory.IsGaussian.memLp_dual γ₂
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 2 (by simp)
  have hp1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) => z 1) 2 γ₂ :=
    ProbabilityTheory.IsGaussian.memLp_dual γ₂
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 2 (by simp)
  have hcov_eq := ProbabilityTheory.covariance_eq_sub hp0 hp1
  dsimp only [Pi.mul_apply] at hcov_eq
  have hcov_val : cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0,
      fun z : EuclideanSpace ℝ (Fin 2) => z 1; γ₂] = c := by
    simpa [γ₂, covM, ProbabilityTheory.covMat2_apply_zero_one] using
      ProbabilityTheory.covariance_eval_multivariateGaussian (μ := 0) hcovM 0 1
  have hm0 : (∫ z : EuclideanSpace ℝ (Fin 2), z 0 ∂γ₂) = 0 := by
    simp [γ₂]
  rw [hm0, zero_mul, sub_zero] at hcov_eq
  have hint_z : (∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 ∂γ₂) = c := by
    linarith
  exact (integral_bivariate_neuronInitMeasure σ_w σ_b x x' (· * ·) hf_meas).trans hint_z

/-- Single-neuron Gaussian expectation of $\mathrm{erf}(z(\mathbf{x}; \theta))
\mathrm{erf}(z(\mathbf{x}'; \theta))$ equals $Q_{GP-Erf}^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
theorem integral_erf_neuronPreAct_mul (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (∫ θ, TauCeti.Real.erf (neuronPreAct θ x) * TauCeti.Real.erf (neuronPreAct θ x')
      ∂(neuronInitMeasure σ_w σ_b d₀)) =
      nngpPostKernelErf σ_w σ_b x x' := by
  have hf_meas : StronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 2) => TauCeti.Real.erf (z 0) * TauCeti.Real.erf (z 1)) := by
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact ((TauCeti.Real.continuous_erf.comp hc0).mul
      (TauCeti.Real.continuous_erf.comp hc1)).stronglyMeasurable
  rw [integral_bivariate_neuronInitMeasure σ_w σ_b x x'
      (fun a b => TauCeti.Real.erf a * TauCeti.Real.erf b) hf_meas, nngpPostKernelErf_def]
  exact ProbabilityTheory.integral_erf_mul_erf_multivariateGaussian
    (nngpPreKernel_self_nonneg σ_w σ_b x)
    (nngpPreKernel_self_nonneg σ_w σ_b x')
    (nngpPreKernel_sq_le σ_w σ_b x x')

/-- Single-neuron Gaussian expectation of $\mathrm{erf}'(z(\mathbf{x}; \theta))
\mathrm{erf}'(z(\mathbf{x}'; \theta))$ equals $\dot{Q}_{GP-Erf}^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
theorem integral_deriv_erf_neuronPreAct_mul (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (∫ θ,
      (2 / Real.sqrt Real.pi * Real.exp (-(neuronPreAct θ x) ^ 2)) *
        (2 / Real.sqrt Real.pi * Real.exp (-(neuronPreAct θ x') ^ 2))
      ∂(neuronInitMeasure σ_w σ_b d₀)) =
      nngpDerivKernelErf σ_w σ_b x x' := by
  have hf_meas : StronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 2) =>
        (2 / Real.sqrt Real.pi * Real.exp (-(z 0) ^ 2)) *
          (2 / Real.sqrt Real.pi * Real.exp (-(z 1) ^ 2))) := by
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact ((continuous_const.mul (Real.continuous_exp.comp (hc0.pow 2).neg)).mul
      (continuous_const.mul (Real.continuous_exp.comp (hc1.pow 2).neg))).stronglyMeasurable
  rw [integral_bivariate_neuronInitMeasure σ_w σ_b x x'
      (fun a b => (2 / Real.sqrt Real.pi * Real.exp (-a ^ 2)) *
        (2 / Real.sqrt Real.pi * Real.exp (-b ^ 2))) hf_meas,
    nngpDerivKernelErf_def]
  exact ProbabilityTheory.integral_deriv_erf_mul_deriv_erf_multivariateGaussian
    (nngpPreKernel_self_nonneg σ_w σ_b x)
    (nngpPreKernel_self_nonneg σ_w σ_b x')
    (nngpPreKernel_sq_le σ_w σ_b x x')

/-- Corollary expressing `integral_deriv_erf_neuronPreAct_mul` directly in terms of
`deriv TauCeti.Real.erf`. -/
theorem integral_deriv_erf_fn_neuronPreAct_mul (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (∫ θ, deriv TauCeti.Real.erf (neuronPreAct θ x) *
      deriv TauCeti.Real.erf (neuronPreAct θ x')
      ∂(neuronInitMeasure σ_w σ_b d₀)) =
      nngpDerivKernelErf σ_w σ_b x x' := by
  simpa only [TauCeti.Real.deriv_erf] using integral_deriv_erf_neuronPreAct_mul σ_w σ_b x x'

/-- Helper evaluating the bivariate centered Gaussian $\mathrm{ReLU}$ expectation when the
covariance matrix factors as `M * M.transpose` with a vanishing row in `M`. -/
private lemma integral_relu_covMat2_of_factor {M : Matrix (Fin 2) (Fin 2) ℝ} {u v : ℝ}
    (hMM : M * M.transpose = ProbabilityTheory.covMat2 u v 0)
    (hzero : ∀ z : EuclideanSpace ℝ (Fin 2),
      (M.toEuclideanLin z) 0 = 0 ∨ (M.toEuclideanLin z) 1 = 0)
    (hf_meas : StronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 2) => max 0 (z 0) * max 0 (z 1))) :
    (∫ z : EuclideanSpace ℝ (Fin 2), max 0 (z 0) * max 0 (z 1)
      ∂(ProbabilityTheory.multivariateGaussian 0 (ProbabilityTheory.covMat2 u v 0))) = 0 := by
  have hmap :
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map M.toEuclideanLin =
        ProbabilityTheory.multivariateGaussian 0 (ProbabilityTheory.covMat2 u v 0) := by
    simpa [hMM] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one M 0
  rw [← hmap, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
  have heq :
      (fun z : EuclideanSpace ℝ (Fin 2) =>
        max 0 ((M.toEuclideanLin z) 0) * max 0 ((M.toEuclideanLin z) 1)) = fun _ => 0 := by
    funext z
    rcases hzero z with hz | hz <;> simp [hz]
  rw [heq]; simp

/-- Single-neuron Gaussian expectation of $\max(0, z(\mathbf{x}; \theta))
\max(0, z(\mathbf{x}'; \theta))$ equals $Q_{GP-ReLU}^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
theorem integral_relu_neuronPreAct_mul (σ_w σ_b : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (∫ θ, max 0 (neuronPreAct θ x) * max 0 (neuronPreAct θ x')
      ∂(neuronInitMeasure σ_w σ_b d₀)) =
      nngpPostKernelRelu σ_w σ_b x x' := by
  let u := nngpPreKernel σ_w σ_b x x
  let v := nngpPreKernel σ_w σ_b x' x'
  let c := nngpPreKernel σ_w σ_b x x'
  have hu : 0 ≤ u := nngpPreKernel_self_nonneg σ_w σ_b x
  have hv : 0 ≤ v := nngpPreKernel_self_nonneg σ_w σ_b x'
  have hc : c ^ 2 ≤ u * v := nngpPreKernel_sq_le σ_w σ_b x x'
  have hf_meas : StronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 2) => max 0 (z 0) * max 0 (z 1)) := by
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact ((continuous_const.max hc0).mul (continuous_const.max hc1)).stronglyMeasurable
  rw [integral_bivariate_neuronInitMeasure σ_w σ_b x x'
      (fun a b => max 0 a * max 0 b) hf_meas, nngpPostKernelRelu_def]
  change (∫ z : EuclideanSpace ℝ (Fin 2), max 0 (z 0) * max 0 (z 1)
    ∂(ProbabilityTheory.multivariateGaussian 0 (ProbabilityTheory.covMat2 u v c))) =
    ProbabilityTheory.reluActivationKernel u v c
  rcases hu.eq_or_lt with hu0 | hupos
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, Real.sqrt v]]
    have hMM : M * M.transpose = ProbabilityTheory.covMat2 0 v 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two,
          ProbabilityTheory.covMat2_apply_zero_zero, ProbabilityTheory.covMat2_apply_zero_one,
          ProbabilityTheory.covMat2_apply_one_zero, ProbabilityTheory.covMat2_apply_one_one,
          Real.mul_self_sqrt hv]
    rw [← hu0, hc0, integral_relu_covMat2_of_factor hMM (fun z => Or.inl (by
        simp [M, Matrix.toEuclideanLin, Matrix.toLpLin, dotProduct, Fin.sum_univ_two])) hf_meas,
      ProbabilityTheory.reluActivationKernel_def]; simp
  · rcases hv.eq_or_lt with hv0 | hvpos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![Real.sqrt u, 0], ![0, 0]]
      have hMM : M * M.transpose = ProbabilityTheory.covMat2 u 0 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_two,
            ProbabilityTheory.covMat2_apply_zero_zero, ProbabilityTheory.covMat2_apply_zero_one,
            ProbabilityTheory.covMat2_apply_one_zero, ProbabilityTheory.covMat2_apply_one_one,
            Real.mul_self_sqrt hu]
      rw [← hv0, hc0, integral_relu_covMat2_of_factor hMM (fun z => Or.inr (by
          simp [M, Matrix.toEuclideanLin, Matrix.toLpLin, dotProduct, Fin.sum_univ_two])) hf_meas,
        ProbabilityTheory.reluActivationKernel_def]; simp
    · exact ProbabilityTheory.integral_relu_mul_relu_multivariateGaussian hupos hvpos hc

/-- Construct a `TwoLayerFCN` with activation `φ` from per-neuron layer-1 parameter vectors
`Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1))` (with bias `Θ j 0` and weights `Θ j k.succ`)
and layer-2 parameters `W₂`, `b₂`. -/
def twoLayerFCNOfParams {d₀ d₁ d₂ : ℕ} (φ : ℝ → ℝ)
    (Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ) :
    TwoLayerFCN d₀ d₁ d₂ φ where
  W₁ := Matrix.of fun j k => Θ j k.succ
  b₁ := fun j => Θ j 0
  W₂ := W₂
  b₂ := b₂

theorem twoLayerFCNOfParams_preAct {d₀ d₁ d₂ : ℕ} (φ : ℝ → ℝ)
    (Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) (j : Fin d₁) :
    (twoLayerFCNOfParams φ Θ W₂ b₂).preAct x j = neuronPreAct (Θ j) x := by
  rw [TwoLayerFCN.preAct_apply, neuronPreAct_def]; rfl

theorem twoLayerFCNOfParams_hiddenAct {d₀ d₁ d₂ : ℕ} (φ : ℝ → ℝ)
    (Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) (j : Fin d₁) :
    (twoLayerFCNOfParams φ Θ W₂ b₂).hiddenAct x j = φ (neuronPreAct (Θ j) x) := by
  rw [TwoLayerFCN.hiddenAct_apply, twoLayerFCNOfParams_preAct]

theorem empiricalPreKernel_twoLayerFCNOfParams {d₀ d₁ d₂ : ℕ} (φ : ℝ → ℝ)
    (Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    empiricalPreKernel (twoLayerFCNOfParams φ Θ W₂ b₂) x x' =
      ∑ j : Fin d₁, neuronPreAct (Θ j) x * neuronPreAct (Θ j) x' := by
  rw [empiricalPreKernel_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_trivial, twoLayerFCNOfParams_preAct]; ring

theorem empiricalPostKernel_twoLayerFCNOfParams {d₀ d₁ d₂ : ℕ} (φ : ℝ → ℝ)
    (Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    empiricalPostKernel (twoLayerFCNOfParams φ Θ W₂ b₂) x x' =
      ∑ j : Fin d₁, φ (neuronPreAct (Θ j) x) * φ (neuronPreAct (Θ j) x') := by
  rw [empiricalPostKernel_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_trivial, twoLayerFCNOfParams_hiddenAct]; ring

private lemma integral_sum_pi_neuronInitMeasure {σ_w σ_b : ℝ} {d₀ d₁ : ℕ}
    {g : EuclideanSpace ℝ (Fin (d₀ + 1)) → ℝ}
    (hg : Integrable g (neuronInitMeasure σ_w σ_b d₀)) :
    (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)),
      ∑ j : Fin d₁, g (Θ j)
      ∂(Measure.pi fun _ : Fin d₁ => neuronInitMeasure σ_w σ_b d₀)) =
      (d₁ : ℝ) * ∫ θ, g θ ∂(neuronInitMeasure σ_w σ_b d₀) := by
  let μ₀ := neuronInitMeasure σ_w σ_b d₀
  have hmp (j : Fin d₁) :
      MeasurePreserving (Function.eval j) (Measure.pi fun _ : Fin d₁ => μ₀) μ₀ :=
    measurePreserving_eval (fun _ : Fin d₁ => μ₀) j
  have hint_j (j : Fin d₁) :
      Integrable (fun Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)) => g (Θ j))
        (Measure.pi fun _ : Fin d₁ => μ₀) :=
    (hmp j).integrable_comp hg.aestronglyMeasurable |>.2 hg
  rw [integral_finsetSum Finset.univ (fun j _ => hint_j j)]
  have hterm (j : Fin d₁) :
      (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)), g (Θ j)
        ∂(Measure.pi fun _ : Fin d₁ => μ₀)) = ∫ θ, g θ ∂(neuronInitMeasure σ_w σ_b d₀) := by
    change (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)), g (Θ j)
      ∂(Measure.pi fun _ : Fin d₁ => μ₀)) = ∫ θ, g θ ∂μ₀
    have hg' : AEStronglyMeasurable g ((Measure.pi fun _ : Fin d₁ => μ₀).map (Function.eval j)) :=
      by rw [(hmp j).map_eq]; exact hg.aestronglyMeasurable
    conv_rhs => rw [← (hmp j).map_eq]
    rw [integral_map (measurable_pi_apply j).aemeasurable hg']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact finite-width expectation of the empirical layer-1 pre-activation kernel $K^{(1)}$
for any hidden width $d_1 \ge 1$:
$(1 / d_1) \mathbb{E}[K^{(1)}(\mathbf{x}, \mathbf{x}')] = K_{GP}^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
theorem integral_empiricalPreKernel_twoLayerFCN (σ_w σ_b : ℝ) {d₀ d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (φ : ℝ → ℝ) (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (1 / (d₁ : ℝ)) *
      (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)),
        empiricalPreKernel (twoLayerFCNOfParams φ Θ W₂ b₂) x x'
        ∂(Measure.pi fun _ : Fin d₁ => neuronInitMeasure σ_w σ_b d₀)) =
      nngpPreKernel σ_w σ_b x x' := by
  have hint : Integrable (fun θ => neuronPreAct θ x * neuronPreAct θ x')
      (neuronInitMeasure σ_w σ_b d₀) :=
    (memLp_two_neuronPreAct σ_w σ_b x).integrable_mul (memLp_two_neuronPreAct σ_w σ_b x')
  simp_rw [empiricalPreKernel_twoLayerFCNOfParams]
  rw [integral_sum_pi_neuronInitMeasure hint, integral_neuronPreAct_mul]
  have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Exact finite-width expectation of the empirical layer-1 post-activation kernel $Q^{(1)}$
with $\mathrm{erf}$ activation for any hidden width $d_1 \ge 1$:
$(1 / d_1) \mathbb{E}[Q^{(1)}(\mathbf{x}, \mathbf{x}')] =
Q_{GP-Erf}^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
theorem integral_empiricalPostKernel_erf_twoLayerFCN (σ_w σ_b : ℝ) {d₀ d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (1 / (d₁ : ℝ)) *
      (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)),
        empiricalPostKernel (twoLayerFCNOfParams TauCeti.Real.erf Θ W₂ b₂) x x'
        ∂(Measure.pi fun _ : Fin d₁ => neuronInitMeasure σ_w σ_b d₀)) =
      nngpPostKernelErf σ_w σ_b x x' := by
  have hint : Integrable
      (fun θ => TauCeti.Real.erf (neuronPreAct θ x) * TauCeti.Real.erf (neuronPreAct θ x'))
      (neuronInitMeasure σ_w σ_b d₀) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun θ => ?_)
    · exact ((TauCeti.Real.continuous_erf.comp (continuous_neuronPreAct x)).mul
        (TauCeti.Real.continuous_erf.comp (continuous_neuronPreAct x'))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (TauCeti.Real.abs_erf_lt_one _).le (TauCeti.Real.abs_erf_lt_one _).le
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  simp_rw [empiricalPostKernel_twoLayerFCNOfParams]
  rw [integral_sum_pi_neuronInitMeasure hint, integral_erf_neuronPreAct_mul]
  have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Exact finite-width expectation of the empirical layer-1 post-activation kernel $Q^{(1)}$
with $\mathrm{ReLU}$ activation for any hidden width $d_1 \ge 1$:
$(1 / d_1) \mathbb{E}[Q^{(1)}(\mathbf{x}, \mathbf{x}')] =
Q_{GP-ReLU}^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
theorem integral_empiricalPostKernel_relu_twoLayerFCN (σ_w σ_b : ℝ) {d₀ d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    (1 / (d₁ : ℝ)) *
      (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)),
        empiricalPostKernel (twoLayerFCNOfParams (fun t => max 0 t) Θ W₂ b₂) x x'
        ∂(Measure.pi fun _ : Fin d₁ => neuronInitMeasure σ_w σ_b d₀)) =
      nngpPostKernelRelu σ_w σ_b x x' := by
  have hmem_relu (y : EuclideanSpace ℝ (Fin d₀)) :
      MemLp (fun θ => max 0 (neuronPreAct θ y)) 2 (neuronInitMeasure σ_w σ_b d₀) := by
    refine (memLp_two_neuronPreAct σ_w σ_b y).mono
      ((continuous_const.max (continuous_neuronPreAct y)).aestronglyMeasurable)
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hint : Integrable
      (fun θ => max 0 (neuronPreAct θ x) * max 0 (neuronPreAct θ x'))
      (neuronInitMeasure σ_w σ_b d₀) :=
    (hmem_relu x).integrable_mul (hmem_relu x')
  simp_rw [empiricalPostKernel_twoLayerFCNOfParams]
  rw [integral_sum_pi_neuronInitMeasure hint, integral_relu_neuronPreAct_mul]
  have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Infinite-width limit $d_1 \to \infty$ of the normalized expected empirical pre-activation
kernel. -/
theorem tendsto_empiricalPreKernel_twoLayerFCN (σ_w σ_b : ℝ) {d₀ d₂ : ℕ} (φ : ℝ → ℝ)
    (W₂ : ∀ d₁ : ℕ, Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    Tendsto
      (fun d₁ : ℕ =>
        (1 / (d₁ : ℝ)) *
          (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)),
            empiricalPreKernel (twoLayerFCNOfParams φ Θ (W₂ d₁) b₂) x x'
            ∂(Measure.pi fun _ : Fin d₁ => neuronInitMeasure σ_w σ_b d₀)))
      atTop (𝓝 (nngpPreKernel σ_w σ_b x x')) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun d₁ hd₁ =>
    integral_empiricalPreKernel_twoLayerFCN σ_w σ_b hd₁ φ (W₂ d₁) b₂ x x'

/-- Infinite-width limit $d_1 \to \infty$ of the normalized expected empirical $\mathrm{erf}$
post-activation kernel. -/
theorem tendsto_empiricalPostKernel_erf_twoLayerFCN (σ_w σ_b : ℝ) {d₀ d₂ : ℕ}
    (W₂ : ∀ d₁ : ℕ, Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    Tendsto
      (fun d₁ : ℕ =>
        (1 / (d₁ : ℝ)) *
          (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)),
            empiricalPostKernel (twoLayerFCNOfParams TauCeti.Real.erf Θ (W₂ d₁) b₂) x x'
            ∂(Measure.pi fun _ : Fin d₁ => neuronInitMeasure σ_w σ_b d₀)))
      atTop (𝓝 (nngpPostKernelErf σ_w σ_b x x')) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun d₁ hd₁ =>
    integral_empiricalPostKernel_erf_twoLayerFCN σ_w σ_b hd₁ (W₂ d₁) b₂ x x'

/-- Infinite-width limit $d_1 \to \infty$ of the normalized expected empirical $\mathrm{ReLU}$
post-activation kernel. -/
theorem tendsto_empiricalPostKernel_relu_twoLayerFCN (σ_w σ_b : ℝ) {d₀ d₂ : ℕ}
    (W₂ : ∀ d₁ : ℕ, Matrix (Fin d₂) (Fin d₁) ℝ) (b₂ : Fin d₂ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    Tendsto
      (fun d₁ : ℕ =>
        (1 / (d₁ : ℝ)) *
          (∫ Θ : Fin d₁ → EuclideanSpace ℝ (Fin (d₀ + 1)),
            empiricalPostKernel (twoLayerFCNOfParams (fun t => max 0 t) Θ (W₂ d₁) b₂) x x'
            ∂(Measure.pi fun _ : Fin d₁ => neuronInitMeasure σ_w σ_b d₀)))
      atTop (𝓝 (nngpPostKernelRelu σ_w σ_b x x')) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun d₁ hd₁ =>
    integral_empiricalPostKernel_relu_twoLayerFCN σ_w σ_b hd₁ (W₂ d₁) b₂ x x'

/-! ### Non-Vacuity Witness on `d₀ = 2`, `C = 2` -/

/-- Imbalanced two-class sample counts `![1, 2]` for the concrete $d_0 = 2, C = 2$ witness. -/
def witnessClassCounts : Fin 2 → ℕ :=
  ![1, 2]

theorem witnessClassCounts_eq : witnessClassCounts = ![1, 2] :=
  rfl

/-- Concrete non-vacuity witness on $d_0 = 2$, $C = 2$ with imbalanced class counts
`witnessClassCounts` (`![1, 2]`), $\sigma_w = \sqrt{2}$, and $\sigma_b = 1$, evaluating the
NNGP and NTK kernels for $\mathrm{erf}$ and $\mathrm{ReLU}$ and verifying positive
semidefiniteness of the induced block kernel Gram matrices. -/
theorem exists_nontrivial_limitingKernels_witness :
    ∃ (X : ((c : Fin 2) × Fin (witnessClassCounts c)) → EuclideanSpace ℝ (Fin 2)),
      nngpPreKernel (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨0, ⟨0, by decide⟩⟩) = 2 ∧
      nngpPreKernel (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨1, ⟨0, by decide⟩⟩) = 1 ∧
      nngpPostKernelErf (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨0, ⟨0, by decide⟩⟩) =
        (2 / Real.pi) * Real.arcsin (4 / 5) ∧
      nngpDerivKernelErf (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨0, ⟨0, by decide⟩⟩) =
        4 / (3 * Real.pi) ∧
      nngpAngle (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨1, ⟨0, by decide⟩⟩) = Real.pi / 3 ∧
      nngpPostKernelRelu (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨0, ⟨0, by decide⟩⟩) = 1 ∧
      nngpDerivKernelRelu (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨1, ⟨0, by decide⟩⟩) = 1 / 3 ∧
      ntkKernelRelu (Real.sqrt 2) 1 (X ⟨0, ⟨0, by decide⟩⟩) (X ⟨0, ⟨0, by decide⟩⟩) = 4 ∧
      subKernelMatrix witnessClassCounts (nngpPreKernel (Real.sqrt 2) 1) X
        0 1 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      blockKernelMatrix witnessClassCounts (nngpPreKernel (Real.sqrt 2) 1) X ≠ 0 ∧
      (blockKernelMatrix witnessClassCounts
        (nngpPostKernelErf (Real.sqrt 2) 1) X).PosSemidef ∧
      (blockKernelMatrix witnessClassCounts
        (ntkKernelErf (Real.sqrt 2) 1) X).PosSemidef ∧
      (blockKernelMatrix witnessClassCounts
        (nngpPostKernelRelu (Real.sqrt 2) 1) X).PosSemidef ∧
      (blockKernelMatrix witnessClassCounts
        (ntkKernelRelu (Real.sqrt 2) 1) X).PosSemidef := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let X : ((c : Fin 2) × Fin (witnessClassCounts c)) → EuclideanSpace ℝ (Fin 2) := fun p =>
    match p with
    | ⟨0, _⟩ => x₀
    | ⟨1, ⟨0, _⟩⟩ => x₁
    | ⟨1, ⟨1, _⟩⟩ => x₂
  let p₀₀ : (c : Fin 2) × Fin (witnessClassCounts c) := ⟨0, ⟨0, by decide⟩⟩
  let p₁₀ : (c : Fin 2) × Fin (witnessClassCounts c) := ⟨1, ⟨0, by decide⟩⟩
  let p₁₁ : (c : Fin 2) × Fin (witnessClassCounts c) := ⟨1, ⟨1, by decide⟩⟩
  have hX : X p₀₀ = x₀ ∧ X p₁₀ = x₁ ∧ X p₁₁ = x₂ := ⟨rfl, rfl, rfl⟩
  have hdot (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hK00 : nngpPreKernel (Real.sqrt 2) 1 (X p₀₀) (X p₀₀) = 2 := by
    rw [hX.1, nngpPreKernel_def, hdot, hsq2]; simp [x₀]; norm_num
  have hK10 : nngpPreKernel (Real.sqrt 2) 1 (X p₀₀) (X p₁₀) = 1 := by
    rw [hX.1, hX.2.1, nngpPreKernel_def, hdot, hsq2]; simp [x₀, x₁]
  have hK11 : nngpPreKernel (Real.sqrt 2) 1 (X p₁₀) (X p₁₀) = 2 := by
    rw [hX.2.1, nngpPreKernel_def, hdot, hsq2]; simp [x₁]; norm_num
  have hK02 : nngpPreKernel (Real.sqrt 2) 1 (X p₀₀) (X p₁₁) = 0 := by
    rw [hX.1, hX.2.2, nngpPreKernel_def, hdot, hsq2]; simp [x₀, x₂]
  have hQerf00 : nngpPostKernelErf (Real.sqrt 2) 1 (X p₀₀) (X p₀₀) =
      (2 / Real.pi) * Real.arcsin (4 / 5) := by
    rw [nngpPostKernelErf_def, hK00, ProbabilityTheory.erfActivationKernel_self (by norm_num)]
    norm_num
  have hDerf00 : nngpDerivKernelErf (Real.sqrt 2) 1 (X p₀₀) (X p₀₀) = 4 / (3 * Real.pi) := by
    rw [nngpDerivKernelErf_def, hK00, ProbabilityTheory.erfDerivActivationKernel_self]
    have hsqrt9 : Real.sqrt (1 + 4 * 2) = 3 := by
      rw [show (1 : ℝ) + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt9]; ring
  have hang01 : nngpAngle (Real.sqrt 2) 1 (X p₀₀) (X p₁₀) = Real.pi / 3 := by
    rw [nngpAngle_eq_arccos, hK00, hK11, hK10]
    have hsqrt4 : Real.sqrt (2 * 2) = 2 := by
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hQrelu00 : nngpPostKernelRelu (Real.sqrt 2) 1 (X p₀₀) (X p₀₀) = 1 := by
    rw [nngpPostKernelRelu_self, hK00]; norm_num
  have hDrelu01 : nngpDerivKernelRelu (Real.sqrt 2) 1 (X p₀₀) (X p₁₀) = 1 / 3 := by
    rw [nngpDerivKernelRelu_eq_angle, hang01]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hntkRelu00 : ntkKernelRelu (Real.sqrt 2) 1 (X p₀₀) (X p₀₀) = 4 := by
    rw [ntkKernelRelu_def, nngpLayerTwoKernel_def, hQrelu00, hK00,
      nngpDerivKernelRelu_self (Or.inl one_ne_zero), hsq2]
    norm_num
  have hsub01 :
      subKernelMatrix witnessClassCounts (nngpPreKernel (Real.sqrt 2) 1) X
        0 1 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    rw [subKernelMatrix_apply]
    exact hK02
  have hblock_ne : blockKernelMatrix witnessClassCounts (nngpPreKernel (Real.sqrt 2) 1) X ≠ 0 := by
    intro hzero
    have hentry := congrFun (congrFun hzero (sampleFinEquiv witnessClassCounts p₀₀))
      (sampleFinEquiv witnessClassCounts p₀₀)
    rw [Matrix.zero_apply, blockKernelMatrix_sampleFinEquiv, subKernelMatrix_apply, hK00]
      at hentry
    norm_num at hentry
  exact ⟨X, hK00, hK10, hQerf00, hDerf00, hang01, hQrelu00, hDrelu01, hntkRelu00, hsub01,
    hblock_ne,
    posSemidef_blockKernelMatrix witnessClassCounts
      (posSemidef_nngpPostKernelErf (Real.sqrt 2) 1 2) X,
    posSemidef_blockKernelMatrix witnessClassCounts
      (posSemidef_ntkKernelErf (Real.sqrt 2) 1 2) X,
    posSemidef_blockKernelMatrix witnessClassCounts
      (posSemidef_nngpPostKernelRelu (Real.sqrt 2) 1 2) X,
    posSemidef_blockKernelMatrix witnessClassCounts
      (posSemidef_ntkKernelRelu (Real.sqrt 2) 1 2) X⟩

end Papers.arxiv_2406_02105
