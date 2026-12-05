module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2403_14436.SuperconductingQubits

import Mathlib.Analysis.Complex.Exponential

/-!
# Target State Encoding, Anharmonic Transmon Spectrum, and Multi-Qubit Tensor Extension

This module formalizes the quantum state encoding and initial-state preparation framework in
`main.tex` (`arXiv:2403.14436v1`, Section 5, Subsection 5.4) under
standard Lean axioms:

1. **Single-qubit target state and unit normalization**: the superposition state
   `singleQubitTarget α β` ($\alpha |0\rangle + \beta |1\rangle \in \mathbb{C}^2$) and the norm
   characterization `isNormalizedState_singleQubitTarget_iff` ($|\alpha|^2 + |\beta|^2 = 1$).
2. **Approximate anharmonic transmon spectrum and two-level addressability**: the energy-level
   approximation `transmonApproxEnergy`
   ($E_n = \hbar \omega_0 (n + 1/2) - \frac{E_c}{12}(6 n^2 + 6 n + 3)$), adjacent spacing
   $E_{n+1} - E_n = \hbar \omega_0 - E_c (n + 1)$, constant anharmonicity $-E_c$, selective
   two-level addressability for $E_c \ne 0$ vs. harmonic degeneracy at $E_c = 0$, and the diagonal
   spectral bridge `transmonHamiltonian_eq_diagonal_transmonApproxEnergy` to
   `QuantumInformation.transmonHamiltonian`.
3. **Countable eigenbasis isometric embedding and Bromwich Laplace inversion**: the linear isometry
   `twoLevelEigenbasisIsometry` embedding $\mathbb{C}^2$ into any separable Hilbert space equipped
   with a countable `HilbertBasis ℕ ℂ H`, unconditionally convergent `HasSum` / `tsum` expansion,
   and Bromwich Laplace inversion linearity `bromwichHalfPlane_target_linear` together with
   half-plane Laplace recovery `laplace_bromwichHalfPlane_target_linear`.
4. **Multi-qubit tensor product extension**: product states `multiQubitProductState`, norm
   multiplicativity `norm_multiQubitProductState`, normalization preservation, the indexed tensor
   product equivalence `multiQubitTensorEquiv` via `PiTensorProduct`, and consistency with
   `twoQubitUniformState` at $n = 2$.

## Main declarations

- `Papers.arxiv_2403_14436.singleQubitTarget`,
  `Papers.arxiv_2403_14436.isNormalizedState_singleQubitTarget_iff`
- `Papers.arxiv_2403_14436.transmonApproxEnergy`,
  `Papers.arxiv_2403_14436.transmonApproxEnergy_succ_sub`,
  `Papers.arxiv_2403_14436.transmonApproxEnergy_anharmonicity`,
  `Papers.arxiv_2403_14436.transmonApproxEnergy_twoLevel_addressable`,
  `Papers.arxiv_2403_14436.transmonApproxEnergy_harmonic_degenerate`,
  `Papers.arxiv_2403_14436.transmonHamiltonian_eq_diagonal_transmonApproxEnergy`
- `Papers.arxiv_2403_14436.twoLevelEigenbasisIsometry`,
  `Papers.arxiv_2403_14436.twoLevelEigenbasisIsometry_apply`,
  `Papers.arxiv_2403_14436.hasSum_twoLevelEigenbasisIsometry`,
  `Papers.arxiv_2403_14436.twoLevelEigenbasisIsometry_eq_tsum`,
  `Papers.arxiv_2403_14436.isNormalizedState_twoLevelEigenbasisIsometry_iff`
- `Papers.arxiv_2403_14436.bromwichHalfPlane_target_linear`,
  `Papers.arxiv_2403_14436.laplace_bromwichHalfPlane_target_linear`
- `Papers.arxiv_2403_14436.multiQubitProductState`,
  `Papers.arxiv_2403_14436.norm_multiQubitProductState`,
  `Papers.arxiv_2403_14436.isNormalizedState_multiQubitProductState`,
  `Papers.arxiv_2403_14436.multiQubitTensorEquiv`,
  `Papers.arxiv_2403_14436.multiQubitTensorEquiv_tprod`,
  `Papers.arxiv_2403_14436.multiQubitProductState_two_uniform`

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`, Section 5, Subsection 5.4):
  - `\label{eq_schrodinger_transmon}`: `singleQubitTarget`,
    `isNormalizedState_singleQubitTarget_iff`
  - `\label{eq_spectrum_of_trans}`: `transmonApproxEnergy`, `transmonApproxEnergy_succ_sub`,
    `transmonApproxEnergy_anharmonicity`, `transmonApproxEnergy_twoLevel_addressable`,
    `transmonApproxEnergy_harmonic_degenerate`,
    `transmonHamiltonian_eq_diagonal_transmonApproxEnergy`
  - `\label{eq_inf_dim_state}` and Bromwich Laplace target inversion:
    `twoLevelEigenbasisIsometry`, `hasSum_twoLevelEigenbasisIsometry`,
    `twoLevelEigenbasisIsometry_eq_tsum`, `isNormalizedState_twoLevelEigenbasisIsometry_iff`,
    `bromwichHalfPlane_target_linear`, `laplace_bromwichHalfPlane_target_linear`
  - Multi-qubit tensor product extension: `multiQubitProductState`, `norm_multiQubitProductState`,
    `isNormalizedState_multiQubitProductState`, `multiQubitTensorEquiv`,
    `multiQubitTensorEquiv_tprod`, `multiQubitTensorEquiv_symm_multiQubitProductState`,
    `multiQubitProductState_two_uniform`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_14436

open scoped ComplexConjugate InnerProductSpace Matrix TensorProduct

/-! ### Single-Qubit Target State and Anharmonic Transmon Spectrum -/

section SingleQubitAndSpectrum

/-- The single-qubit target state $|\psi_{\mathrm{target}}\rangle = \alpha |0\rangle +
\beta |1\rangle \in \mathbb{C}^2$. -/
noncomputable def singleQubitTarget (α β : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  α • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
    β • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

lemma singleQubitTarget_def (α β : ℂ) :
    singleQubitTarget α β =
      α • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        β • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rfl

@[simp, grind =]
lemma singleQubitTarget_apply_zero (α β : ℂ) :
    (singleQubitTarget α β).ofLp 0 = α := by
  simp [singleQubitTarget_def]

@[simp, grind =]
lemma singleQubitTarget_apply_one (α β : ℂ) :
    (singleQubitTarget α β).ofLp 1 = β := by
  simp [singleQubitTarget_def]

/-- Characterization of unit normalization for a single-qubit target state:
$\|\alpha |0\rangle + \beta |1\rangle\|_{\mathbb{C}^2} = 1 \iff |\alpha|^2 + |\beta|^2 = 1$. -/
theorem isNormalizedState_singleQubitTarget_iff (α β : ℂ) :
    QuantumInformation.IsNormalizedState (singleQubitTarget α β) ↔
      ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, singleQubitTarget_apply_zero,
    singleQubitTarget_apply_one, one_pow]

/-- Approximate transmon energy eigenvalue
$E_n = \hbar \omega_0 \left(n + \frac{1}{2}\right) - \frac{E_c}{12}(6 n^2 + 6 n + 3)$
for level $n \in \mathbb{N}$. -/
noncomputable def transmonApproxEnergy (hbar ω₀ E_c : ℝ) (n : ℕ) : ℝ :=
  hbar * ω₀ * ((n : ℝ) + 1 / 2) - (E_c / 12) * (6 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 3)

lemma transmonApproxEnergy_def (hbar ω₀ E_c : ℝ) (n : ℕ) :
    transmonApproxEnergy hbar ω₀ E_c n =
      hbar * ω₀ * ((n : ℝ) + 1 / 2) - (E_c / 12) * (6 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 3) := by
  rfl

/-- Adjacent energy level spacing in the approximate transmon spectrum:
$E_{n+1} - E_n = \hbar \omega_0 - E_c (n + 1)$. -/
theorem transmonApproxEnergy_succ_sub (hbar ω₀ E_c : ℝ) (n : ℕ) :
    transmonApproxEnergy hbar ω₀ E_c (n + 1) - transmonApproxEnergy hbar ω₀ E_c n =
      hbar * ω₀ - E_c * ((n : ℝ) + 1) := by
  simp only [transmonApproxEnergy_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Constant anharmonicity between consecutive transition energies in the approximate transmon
spectrum: $(E_{n+2} - E_{n+1}) - (E_{n+1} - E_n) = -E_c$. -/
theorem transmonApproxEnergy_anharmonicity (hbar ω₀ E_c : ℝ) (n : ℕ) :
    (transmonApproxEnergy hbar ω₀ E_c (n + 2) - transmonApproxEnergy hbar ω₀ E_c (n + 1)) -
      (transmonApproxEnergy hbar ω₀ E_c (n + 1) - transmonApproxEnergy hbar ω₀ E_c n) = -E_c := by
  simp only [transmonApproxEnergy_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- When $E_c \ne 0$, the $|1\rangle \to |2\rangle$ transition energy $E_2 - E_1$ differs from
the $|0\rangle \to |1\rangle$ transition energy $E_1 - E_0$, enabling selective two-level
addressability. -/
theorem transmonApproxEnergy_twoLevel_addressable (hbar ω₀ : ℝ) {E_c : ℝ} (hEc : E_c ≠ 0) :
    transmonApproxEnergy hbar ω₀ E_c 2 - transmonApproxEnergy hbar ω₀ E_c 1 ≠
      transmonApproxEnergy hbar ω₀ E_c 1 - transmonApproxEnergy hbar ω₀ E_c 0 := by
  intro heq
  have hanh := transmonApproxEnergy_anharmonicity hbar ω₀ E_c 0
  rw [zero_add] at hanh
  rw [heq, sub_self] at hanh
  exact hEc (neg_eq_zero.mp hanh.symm)

/-- Contrast witness at $E_c = 0$: in the harmonic limit, $E_2 - E_1 = E_1 - E_0$. -/
theorem transmonApproxEnergy_harmonic_degenerate (hbar ω₀ : ℝ) :
    transmonApproxEnergy hbar ω₀ 0 2 - transmonApproxEnergy hbar ω₀ 0 1 =
      transmonApproxEnergy hbar ω₀ 0 1 - transmonApproxEnergy hbar ω₀ 0 0 := by
  have hanh := transmonApproxEnergy_anharmonicity hbar ω₀ 0 0
  rw [zero_add, neg_zero, sub_eq_zero] at hanh
  exact hanh

/-- Spectral bridge identifying the excitation spectrum $E_i - E_0$ of `transmonApproxEnergy` with
the diagonal matrix `QuantumInformation.transmonHamiltonian N (hbar * ω₀ - E_c) E_c`. -/
theorem transmonHamiltonian_eq_diagonal_transmonApproxEnergy (N : ℕ) (hbar ω₀ E_c : ℝ) :
    QuantumInformation.transmonHamiltonian N (hbar * ω₀ - E_c) E_c =
      Matrix.diagonal fun i : Fin N ↦
        ((transmonApproxEnergy hbar ω₀ E_c i - transmonApproxEnergy hbar ω₀ E_c 0 : ℝ) : ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [QuantumInformation.transmonHamiltonian_apply, Matrix.diagonal_apply_eq]
    simp only [↓reduceIte, transmonApproxEnergy_def, Nat.cast_zero, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    push_cast
    ring
  · rw [QuantumInformation.transmonHamiltonian_apply, Matrix.diagonal_apply_ne _ hij]
    simp [hij]

end SingleQubitAndSpectrum

/-! ### Countable Eigenbasis Embedding and Bromwich Laplace Target Inversion -/

section EigenbasisAndLaplace

/-- Isometric embedding of the two-level qubit space $\mathbb{C}^2$ into a separable Hilbert
space $H$ equipped with a countable orthonormal eigenbasis $\{|i\rangle\}_{i \in \mathbb{N}}$,
mapping $\alpha |0\rangle + \beta |1\rangle \mapsto \alpha b_0 + \beta b_1$. -/
noncomputable def twoLevelEigenbasisIsometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] H where
  toFun ψ := ψ.ofLp 0 • b 0 + ψ.ofLp 1 • b 1
  map_add' ψ φ := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have horth : ⟪ψ.ofLp 0 • b 0, ψ.ofLp 1 • b 1⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)]
      simp
    change ‖ψ.ofLp 0 • b 0 + ψ.ofLp 1 • b 1‖ ^ 2 = ‖ψ‖ ^ 2
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    simp only [← sq, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1, mul_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

@[simp, grind =]
theorem twoLevelEigenbasisIsometry_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H)
    (ψ : EuclideanSpace ℂ (Fin 2)) :
    twoLevelEigenbasisIsometry b ψ = ψ.ofLp 0 • b 0 + ψ.ofLp 1 • b 1 := by
  rfl

/-- Evaluation of `twoLevelEigenbasisIsometry` on a single-qubit target state
`singleQubitTarget α β`. -/
theorem twoLevelEigenbasisIsometry_singleQubitTarget {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) (α β : ℂ) :
    twoLevelEigenbasisIsometry b (singleQubitTarget α β) = α • b 0 + β • b 1 := by
  rw [twoLevelEigenbasisIsometry_apply, singleQubitTarget_apply_zero, singleQubitTarget_apply_one]

/-- Unconditional convergence (`HasSum`) of the countable eigenbasis expansion for a two-level
embedded state in `b`. -/
theorem hasSum_twoLevelEigenbasisIsometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H)
    (ψ : EuclideanSpace ℂ (Fin 2)) :
    HasSum (fun i : ℕ ↦ (if h : i < 2 then ψ.ofLp ⟨i, h⟩ else 0) • b i)
      (twoLevelEigenbasisIsometry b ψ) := by
  have hfin : ∑ i ∈ Finset.range 2, (if h : i < 2 then ψ.ofLp ⟨i, h⟩ else 0) • b i =
      twoLevelEigenbasisIsometry b ψ := by
    rw [twoLevelEigenbasisIsometry_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [← hfin]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  simp [Nat.not_lt.mpr hi]

/-- Summability of the countable eigenbasis terms for `twoLevelEigenbasisIsometry b ψ`. -/
theorem summable_twoLevelEigenbasisIsometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H)
    (ψ : EuclideanSpace ℂ (Fin 2)) :
    Summable (fun i : ℕ ↦ (if h : i < 2 then ψ.ofLp ⟨i, h⟩ else 0) • b i) :=
  (hasSum_twoLevelEigenbasisIsometry b ψ).summable

/-- Countable series expansion of `twoLevelEigenbasisIsometry b ψ` in the Hilbert basis `b`. -/
theorem twoLevelEigenbasisIsometry_eq_tsum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H)
    (ψ : EuclideanSpace ℂ (Fin 2)) :
    twoLevelEigenbasisIsometry b ψ =
      ∑' i : ℕ, (if h : i < 2 then ψ.ofLp ⟨i, h⟩ else 0) • b i :=
  (hasSum_twoLevelEigenbasisIsometry b ψ).tsum_eq.symm

/-- Isometric preservation of unit state normalization under `twoLevelEigenbasisIsometry`. -/
theorem isNormalizedState_twoLevelEigenbasisIsometry_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H)
    (ψ : EuclideanSpace ℂ (Fin 2)) :
    QuantumInformation.IsNormalizedState (twoLevelEigenbasisIsometry b ψ) ↔
      QuantumInformation.IsNormalizedState ψ := by
  simp only [QuantumInformation.isNormalizedState_iff, LinearIsometry.norm_map]

private lemma verticalIntegrable_cexp_mul_of_verticalIntegrable {σ : ℝ} {F : ℂ → ℂ}
    (hF : Complex.VerticalIntegrable F σ) (t : ℝ) :
    Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.exp (z * t) * F z) σ := by
  have hf_meas : MeasureTheory.AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t))
      MeasureTheory.volume :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).aestronglyMeasurable
  have hf_bdd : ∀ᵐ y : ℝ ∂MeasureTheory.volume,
      ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)‖ ≤ Real.exp (σ * t) :=
    Filter.Eventually.of_forall fun y : ℝ ↦ by rw [Complex.norm_exp]; simp
  exact hF.bdd_mul hf_meas hf_bdd

/-- Linearity of Bromwich Laplace inversion on a two-level superposition
$\alpha F_0 + \beta F_1$ along a vertical contour $\mathrm{Re}(z) = \sigma$ under vertical
integrability. -/
theorem bromwichHalfPlane_target_linear (σ : ℝ) (α β : ℂ) (F₀ F₁ : ℂ → ℂ) (t : ℝ)
    (hF₀ : Complex.VerticalIntegrable F₀ σ) (hF₁ : Complex.VerticalIntegrable F₁ σ) :
    bromwichHalfPlane σ (α • F₀ + β • F₁) t =
      α * bromwichHalfPlane σ F₀ t + β * bromwichHalfPlane σ F₁ t := by
  have h0 : Complex.VerticalIntegrable
      (fun z : ℂ ↦ α * (Complex.exp (z * t) * F₀ z)) σ :=
    (verticalIntegrable_cexp_mul_of_verticalIntegrable hF₀ t).const_mul α
  have h1 : Complex.VerticalIntegrable
      (fun z : ℂ ↦ β * (Complex.exp (z * t) * F₁ z)) σ :=
    (verticalIntegrable_cexp_mul_of_verticalIntegrable hF₁ t).const_mul β
  have heq : (fun z : ℂ ↦ Complex.exp (z * t) * (α • F₀ + β • F₁) z) =
      fun z : ℂ ↦ α * (Complex.exp (z * t) * F₀ z) + β * (Complex.exp (z * t) * F₁ z) := by
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [bromwichHalfPlane_def, heq, verticalLineIntegral_add h0 h1, verticalLineIntegral_const_mul,
    verticalLineIntegral_const_mul, ← bromwichHalfPlane_def, ← bromwichHalfPlane_def]

/-- Half-plane decay closure and Laplace inversion identity for a two-level target superposition:
when $F_0, F_1$ satisfy `HasHalfPlaneDecay σ₀ 0` and $\sigma_0 < \sigma$, the linear combination
$\overline{\psi}(t) = \alpha \mathcal{L}^{-1}(F_0)(t) + \beta \mathcal{L}^{-1}(F_1)(t)$ via
`bromwichHalfPlane σ` has Laplace transform $\alpha F_0(z) + \beta F_1(z)$ for all
$\sigma_0 < \mathrm{Re}(z)$. -/
theorem laplace_bromwichHalfPlane_target_linear {σ₀ σ : ℝ} (α β : ℂ) {F₀ F₁ : ℂ → ℂ}
    (hF₀ : HasHalfPlaneDecay σ₀ 0 F₀) (hF₁ : HasHalfPlaneDecay σ₀ 0 F₁)
    (hσ : σ₀ < σ) {z : ℂ} (hz : σ₀ < z.re) :
    (∫ t in Set.Ici (0 : ℝ),
        Complex.exp (-z * t) *
          (α * bromwichHalfPlane σ F₀ t + β * bromwichHalfPlane σ F₁ t)) =
      α * F₀ z + β * F₁ z := by
  have hlin : HasHalfPlaneDecay σ₀ 0 (α • F₀ + β • F₁) := by
    change HasHalfPlaneDecay σ₀ 0 (fun w ↦ α * F₀ w + β * F₁ w)
    exact (hF₀.const_mul α).add (hF₁.const_mul β)
  have hcongr :
      (fun t : ℝ ↦ Complex.exp (-z * t) *
          (α * bromwichHalfPlane σ F₀ t + β * bromwichHalfPlane σ F₁ t)) =
        fun t : ℝ ↦ Complex.exp (-z * t) * bromwichHalfPlane σ (α • F₀ + β • F₁) t := by
    ext t
    rw [bromwichHalfPlane_target_linear σ α β F₀ F₁ t
      (hF₀.verticalIntegrable hσ) (hF₁.verticalIntegrable hσ)]
  rw [hcongr, laplace_bromwichHalfPlane_eq hlin hσ hz]
  rfl

end EigenbasisAndLaplace

/-! ### Multi-Qubit Tensor Product Extension -/

section MultiQubitExtension

/-- Multi-qubit product state $\bigotimes_{i=0}^{n-1} |\psi_i\rangle \in
\mathrm{QuantumInformation.QubitSpace}(n)$ formed from $n$ single-qubit states
$\psi_i \in \mathbb{C}^2$. -/
noncomputable def multiQubitProductState (n : ℕ)
    (ψ : Fin n → EuclideanSpace ℂ (Fin 2)) : QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 (fun x : Fin n → Bool ↦ ∏ i : Fin n, (ψ i).ofLp (finTwoEquiv.symm (x i)))

lemma multiQubitProductState_def (n : ℕ) (ψ : Fin n → EuclideanSpace ℂ (Fin 2)) :
    multiQubitProductState n ψ =
      WithLp.toLp 2 (fun x : Fin n → Bool ↦ ∏ i : Fin n, (ψ i).ofLp (finTwoEquiv.symm (x i))) := by
  rfl

@[simp, grind =]
lemma multiQubitProductState_apply (n : ℕ) (ψ : Fin n → EuclideanSpace ℂ (Fin 2))
    (x : Fin n → Bool) :
    (multiQubitProductState n ψ).ofLp x = ∏ i : Fin n, (ψ i).ofLp (finTwoEquiv.symm (x i)) := by
  rfl

/-- Multiplicativity of the Hilbert-space norm on multi-qubit product states:
$\left\|\bigotimes_{i=0}^{n-1} \psi_i\right\| = \prod_{i=0}^{n-1} \|\psi_i\|$. -/
theorem norm_multiQubitProductState (n : ℕ) (ψ : Fin n → EuclideanSpace ℂ (Fin 2)) :
    ‖multiQubitProductState n ψ‖ = ∏ i : Fin n, ‖ψ i‖ := by
  have hnonneg : 0 ≤ ∏ i : Fin n, ‖ψ i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (ψ i)
  refine (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
  have hsum :
      (∑ x : Fin n → Bool, ‖(multiQubitProductState n ψ).ofLp x‖ ^ 2) =
        ∑ x : Fin n → Bool, ∏ i : Fin n, ‖(ψ i).ofLp (finTwoEquiv.symm (x i))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [multiQubitProductState_apply, norm_prod, Finset.prod_pow]
  rw [hsum, (Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
    ‖(ψ i).ofLp (finTwoEquiv.symm b)‖ ^ 2).symm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv finTwoEquiv.symm
    (fun b : Bool ↦ ‖(ψ i).ofLp (finTwoEquiv.symm b)‖ ^ 2)
    (fun a : Fin 2 ↦ ‖(ψ i).ofLp a‖ ^ 2) (fun _ ↦ rfl)

/-- The tensor product of $n$ normalized single-qubit states is a normalized $n$-qubit state. -/
theorem isNormalizedState_multiQubitProductState {n : ℕ}
    {ψ : Fin n → EuclideanSpace ℂ (Fin 2)}
    (hψ : ∀ i : Fin n, QuantumInformation.IsNormalizedState (ψ i)) :
    QuantumInformation.IsNormalizedState (multiQubitProductState n ψ) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_multiQubitProductState]
  exact Finset.prod_eq_one fun i _ ↦ (QuantumInformation.isNormalizedState_iff (ψ i)).mp (hψ i)

/-- Canonical $\mathbb{C}$-linear equivalence bridging the indexed tensor product
$\bigotimes_{i=0}^{n-1} \mathbb{C}^2$ (`PiTensorProduct`) to `QuantumInformation.QubitSpace n`. -/
noncomputable def multiQubitTensorEquiv (n : ℕ) :
    (⨂[ℂ] _ : Fin n, EuclideanSpace ℂ (Fin 2)) ≃ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((PiTensorProduct.congr fun _ : Fin n ↦ WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).trans
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ↦ Fin 2))).trans
    ((LinearEquiv.piCongrLeft' ℂ (fun _ : Fin n → Fin 2 ↦ ℂ)
      (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv)).trans
      (WithLp.linearEquiv 2 ℂ ((Fin n → Bool) → ℂ)).symm)

lemma multiQubitTensorEquiv_def (n : ℕ) :
    multiQubitTensorEquiv n =
      ((PiTensorProduct.congr fun _ : Fin n ↦ WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).trans
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ↦ Fin 2))).trans
        ((LinearEquiv.piCongrLeft' ℂ (fun _ : Fin n → Fin 2 ↦ ℂ)
          (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv)).trans
          (WithLp.linearEquiv 2 ℂ ((Fin n → Bool) → ℂ)).symm) := by
  rfl

/-- `multiQubitTensorEquiv n` sends every pure tensor $\bigotimes_{i=0}^{n-1} \psi_i$ to
`multiQubitProductState n ψ`. -/
@[simp, grind =]
theorem multiQubitTensorEquiv_tprod (n : ℕ) (ψ : Fin n → EuclideanSpace ℂ (Fin 2)) :
    multiQubitTensorEquiv n (⨂ₜ[ℂ] i, ψ i) = multiQubitProductState n ψ := by
  ext x
  simp [multiQubitTensorEquiv_def, PiTensorProduct.congr_tprod]

/-- Inverse characterization: `(multiQubitTensorEquiv n).symm` sends `multiQubitProductState n ψ`
to the pure tensor $\bigotimes_{i=0}^{n-1} \psi_i$. -/
@[simp, grind =]
theorem multiQubitTensorEquiv_symm_multiQubitProductState (n : ℕ)
    (ψ : Fin n → EuclideanSpace ℂ (Fin 2)) :
    (multiQubitTensorEquiv n).symm (multiQubitProductState n ψ) = ⨂ₜ[ℂ] i, ψ i := by
  rw [← multiQubitTensorEquiv_tprod, LinearEquiv.symm_apply_apply]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
    one_div]

/-- For $n = 2$, the tensor square of the single-qubit uniform state
$\frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$ maps under `twoQubitQubitSpaceEquiv` to
`twoQubitUniformState`. -/
theorem multiQubitProductState_two_uniform :
    twoQubitQubitSpaceEquiv
      (multiQubitProductState 2
        (fun _ : Fin 2 ↦
          singleQubitTarget ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) =
      twoQubitUniformState := by
  ext k
  fin_cases k <;> simp [finTwoEquiv, inv_sqrt_two_mul_self]

end MultiQubitExtension

end Papers.arxiv_2403_14436
