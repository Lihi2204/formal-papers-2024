module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v2), https://arxiv.org/abs/2407.13858v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Fidelity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2407_13858.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Ensemble Distance, E-QFIM (Theorem 1), PQC E-QFIM (Lemma 1), and Erratum 1

This module formalizes the ensemble distance properties, the Ensemble Quantum Fisher Information
Metric (E-QFIM), its specialization to layered parameterized quantum circuits (PQCs), and the
explicit 2-qubit PQC counterexample for Equation (5) / Supplementary Note 4 of Sohail, Heidari,
and Pradhan, *Quantum Natural Stochastic Pairwise Coordinate Descent* (`arXiv:2407.13858v2`):

1. **Ensemble distance properties & repaired Eq. (5)** (Eq. (5), `eqn:lowerbound_UhlmannFidelity`,
   and Supplementary Note 4):
   - Zero-distance characterization up to a common global phase `δ ∈ [0, 2π)`
     (`ensembleDistSq_eq_zero_iff`, `ensembleDist_eq_zero_iff`).
   - Repaired fidelity and Bures-distance inequalities via joint concavity of root Uhlmann
     fidelity (`rootUhlmannFidelity_ge_sum_abs_overlap`, `uhlmannFidelity_ge_sq_sum_abs_overlap`,
     `uhlmannFidelity_ge_ensembleFidelity`, `buresDistSq_le_ensembleDistSq`,
     `buresDist_le_ensembleDist`).
   - Monotonicity under arbitrary finite-dimensional CPTP quantum channels
     (`buresDistSq_channel_le_ensembleDistSq`, `buresDist_channel_le_ensembleDist`).
2. **Erratum 1 counterexample**: an explicit 2-qubit, 2-layer `LayeredPQC 2 2` (CNOT entangling
   layer followed by a `PauliAxis.Z` rotation) and pure ensemble showing that the middle inequality
   of Equation (5) (`f_ρ(θ, θ') ≥ ∑_x Q_X(x) |⟨φ_x(θ)|φ_x(θ')⟩|²`) fails (`1/4 < 1/2`).
3. **Theorem 1 (`thm:EQFI`)** (Supplementary Note 5): Hermitian generators `eqfiGenerator`, the
   symmetric positive semidefinite E-QFIM `eqfiMatrix`, exact second-derivative and mixed-partial
   identities (`eqfi_eq_half_second_deriv`, `eqfi_eq_half_mixed_partial`), and reduction to the
   Fubini–Study metric on a single pure state (`eqfiMatrix_pure_eq_fubiniStudyMetric`).
4. **Lemma 1 (`lem:QNN_EQFI`)** (Supplementary Note 6): smoothness `LayeredPQC.unitary_contDiff`,
   generator identification `LayeredPQC.generator_eq_eqfiGenerator`, covariance and diagonal
   formulas (`LayeredPQC.eqfiMatrix_apply`, `LayeredPQC.eqfiMatrix_diag`), and the packaged PQC
   metric `pqcEqfi` (`pqcEqfi_isSymm`, `pqcEqfi_posSemidef`).

## Main declarations

- `ensembleDistSq_eq_zero_iff`, `ensembleDist_eq_zero_iff`
- `rootUhlmannFidelity_ge_sum_abs_overlap`, `uhlmannFidelity_ge_sq_sum_abs_overlap`,
  `uhlmannFidelity_ge_ensembleFidelity`, `buresDistSq_le_ensembleDistSq`,
  `buresDist_le_ensembleDist`, `buresDistSq_channel_le_ensembleDistSq`,
  `buresDist_channel_le_ensembleDist`
- `cnotPerm`, `cnotMatrix`, `cnotUnitary`, `erratum1PQC`, `erratum1Ensemble`, `erratum1Theta0`,
  `erratum1Theta1`, `erratum1_uhlmannFidelity_eq`, `erratum1_sum_sq_overlap_eq`,
  `erratum1_counterexample`
- `eqfiGenerator`, `eqfiGenerator_eq_neg_I_mul`, `eqfiGenerator_isHermitian`, `eqfiMatrix`,
  `eqfiMatrix_isSymm`, `eqfiMatrix_posSemidef`, `eqfi_eq_half_second_deriv`,
  `eqfi_eq_half_mixed_partial`, `eqfiMatrix_pure_eq_fubiniStudyMetric`
- `LayeredPQC.unitary_contDiff`, `LayeredPQC.generator_eq_eqfiGenerator`,
  `LayeredPQC.eqfiMatrix_apply`, `LayeredPQC.eqfiMatrix_diag`, `pqcEqfi`, `pqcEqfi_isSymm`,
  `pqcEqfi_posSemidef`
-/

public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2407_13858

private lemma ensembleOverlap_eq {χ ι : Type*} [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) :
    ensembleOverlap p φ ψ = ∑ x : χ, (p x : ℂ) * (star (φ x) ⬝ᵥ ψ x) := rfl

private lemma ensembleDist_eq {χ ι : Type*} [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) :
    ensembleDist p φ ψ = Real.sqrt (ensembleDistSq p φ ψ) := rfl

private lemma singleQubitRot_eq (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) :
    singleQubitRot σ α =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • σ := rfl

private lemma pauliMat_Z_eq : pauliMat .Z = TauCeti.pauli ![0, 0, 1] := rfl

private lemma paramLayer_eq {d L : ℕ} (C : LayeredPQC d L) (a : Fin L) (θ : Fin L × Fin d → ℝ) :
    C.paramLayer a θ =
      tensorQubitOps fun p ↦ singleQubitRot (pauliMat (C.pauli a p)) (θ (a, p)) := rfl

private lemma layerUnitary_eq {d L : ℕ} (C : LayeredPQC d L) (a : Fin L)
    (θ : Fin L × Fin d → ℝ) :
    C.layerUnitary a θ =
      (C.fixedGate a : Matrix (QubitIdx d) (QubitIdx d) ℂ) * C.paramLayer a θ := rfl

private lemma unitary_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) :
    C.unitary θ = C.layerProd θ 0 L := rfl

private lemma layerProd_zero_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) (lo : ℕ) :
    C.layerProd θ lo 0 = 1 := rfl

private lemma layerProd_succ_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (lo hi : ℕ) :
    C.layerProd θ lo (hi + 1) =
      if lo ≤ hi then
        (if h : hi < L then C.layerUnitary ⟨hi, h⟩ θ else 1) * C.layerProd θ lo hi
      else 1 := rfl

private lemma generator_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (k : Fin L × Fin d) :
    C.generator θ k =
      (C.layerProd θ 0 k.1.1)ᴴ * ((1 / 2 : ℂ) • C.sigmaOp k.1 k.2) * C.layerProd θ 0 k.1.1 := rfl

private lemma evolve_prob_eq {χ ι : Type*} [Fintype χ] [Fintype ι] [DecidableEq ι]
    (E : PureEnsemble χ ι) (U : Matrix.unitaryGroup ι ℂ) :
    (E.evolve U).prob = E.prob := rfl

private lemma evolve_state_eq {χ ι : Type*} [Fintype χ] [Fintype ι] [DecidableEq ι]
    (E : PureEnsemble χ ι) (U : Matrix.unitaryGroup ι ℂ) (x : χ) :
    (E.evolve U).state x = (U : Matrix ι ι ℂ).mulVec (E.state x) := rfl

private lemma unitaryElem_val {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) :
    (C.unitaryElem θ : Matrix (QubitIdx d) (QubitIdx d) ℂ) = C.unitary θ := rfl

private lemma partialDerivMat_apply {κ ι : Type*} [DecidableEq κ]
    (U : (κ → ℝ) → Matrix ι ι ℂ) (θ : κ → ℝ) (k : κ) (r s : ι) :
    partialDerivMat U θ k r s = deriv (fun t : ℝ ↦ U (Function.update θ k t) r s) (θ k) := rfl

private lemma fubiniStudyMetric_apply {κ ι : Type*} [Fintype ι] [DecidableEq κ]
    (φ : (κ → ℝ) → (ι → ℂ)) (θ : κ → ℝ) (i j : κ) :
    fubiniStudyMetric φ θ i j =
      ((star (fun r ↦ deriv (fun t ↦ φ (Function.update θ i t) r) (θ i)) ⬝ᵥ
          (fun r ↦ deriv (fun t ↦ φ (Function.update θ j t) r) (θ j))) -
        (star (fun r ↦ deriv (fun t ↦ φ (Function.update θ i t) r) (θ i)) ⬝ᵥ φ θ) *
          (star (φ θ) ⬝ᵥ (fun r ↦ deriv (fun t ↦ φ (Function.update θ j t) r) (θ j)))).re := rfl

/-! ### 1. Ensemble distance properties, repaired Eq. (5), and CPTP monotonicity -/

section EnsembleProperties

variable {χ ι κ : Type*}

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma exists_phase_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 2 * Real.pi ∧ u = Complex.exp (Complex.I * (δ : ℂ)) := by
  have harg := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at harg
  by_cases h0 : 0 ≤ Complex.arg u
  · refine ⟨Complex.arg u, h0, ?_, ?_⟩
    · linarith [Complex.arg_le_pi u, Real.pi_pos]
    · rw [mul_comm, harg]
  · push Not at h0
    refine ⟨Complex.arg u + 2 * Real.pi, ?_, ?_, ?_⟩
    · linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
    · linarith
    · have hexp : Complex.exp (Complex.I * ((Complex.arg u + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add,
          Complex.exp_add, mul_comm Complex.I (Complex.arg u : ℂ)]
        have h2pi : Complex.I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℝ) * Complex.I := by
          push_cast; ring
        rw [h2pi, Complex.exp_mul_I]
        simp
      rw [hexp, harg]

/-- **Supplementary Note 4 (zero squared ensemble distance)**: for probability weights `p` and
normalized pure states `φ, ψ`, `ensembleDistSq p φ ψ = 0` if and only if there is a single global
phase `δ ∈ [0, 2π)` such that `ψ x = exp(i δ) • φ x` for every `x` with `0 < p x`. -/
theorem ensembleDistSq_eq_zero_iff [Fintype χ] [Fintype ι]
    {p : χ → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {φ ψ : χ → (ι → ℂ)} (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (hψ : ∀ x, ∑ i, ‖ψ x i‖ ^ 2 = 1) :
    ensembleDistSq p φ ψ = 0 ↔
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < 2 * Real.pi ∧
        ∀ x, 0 < p x → ψ x = Complex.exp (Complex.I * (δ : ℂ)) • φ x := by
  rw [ensembleDistSq_eq]
  constructor
  · intro h0
    set u : ℂ := ensembleOverlap p φ ψ
    have hu : ‖u‖ = 1 := by linarith
    have hu2 : star u * u = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu,
        one_pow, Complex.ofReal_one]
    obtain ⟨δ, hδ0, hδ2, hu_eq⟩ := exists_phase_of_norm_eq_one hu
    refine ⟨δ, hδ0, hδ2, fun x hpx ↦ ?_⟩
    rw [← hu_eq]
    have hdiff_id : ∀ y : χ, ∑ i : ι, ‖ψ y i - u * φ y i‖ ^ 2 =
        2 - 2 * (star u * (star (φ y) ⬝ᵥ ψ y)).re := by
      intro y
      have hterm : ∀ i : ι, ‖ψ y i - u * φ y i‖ ^ 2 =
          ‖ψ y i‖ ^ 2 + ‖φ y i‖ ^ 2 - 2 * (star u * (star (φ y i) * ψ y i)).re := by
        intro i
        have h3 : (star (ψ y i) * (u * φ y i)).re = (star u * (star (φ y i) * ψ y i)).re := by
          have hconj : star (star u * (star (φ y i) * ψ y i)) = star (ψ y i) * (u * φ y i) := by
            simp only [star_mul', star_star]; ring
          rw [← hconj, Complex.star_def, Complex.conj_re]
        have hexp : star (ψ y i - u * φ y i) * (ψ y i - u * φ y i) =
            star (ψ y i) * ψ y i + (star u * u) * (star (φ y i) * φ y i) -
              star (ψ y i) * (u * φ y i) - star u * (star (φ y i) * ψ y i) := by
          simp only [star_sub, star_mul']; ring
        rw [← re_star_mul_self, hexp, hu2, one_mul, Complex.sub_re, Complex.sub_re,
          Complex.add_re, re_star_mul_self, re_star_mul_self, h3]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hψ y, hφ y,
        ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
      simp only [dotProduct, Pi.star_apply]
      ring
    have htotal : ∑ y : χ, p y * ∑ i : ι, ‖ψ y i - u * φ y i‖ ^ 2 = 0 := by
      simp_rw [hdiff_id, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      have hre : ∑ y : χ, p y * (2 * (star u * (star (φ y) ⬝ᵥ ψ y)).re) =
          2 * (star u * u).re := by
        have hmul : ∀ y : χ, p y * (2 * (star u * (star (φ y) ⬝ᵥ ψ y)).re) =
            2 * (star u * ((p y : ℂ) * (star (φ y) ⬝ᵥ ψ y))).re := by
          intro y
          have : star u * ((p y : ℂ) * (star (φ y) ⬝ᵥ ψ y)) =
              (p y : ℂ) * (star u * (star (φ y) ⬝ᵥ ψ y)) := by ring
          rw [this, Complex.re_ofReal_mul]; ring
        simp_rw [hmul, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
        rfl
      linarith [hre, show (star u * u).re = 1 by rw [hu2]; simp]
    have hx_zero : p x * ∑ i : ι, ‖ψ x i - u * φ x i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (hp y) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).mp htotal x (Finset.mem_univ x)
    have hsum_zero : ∑ i : ι, ‖ψ x i - u * φ x i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hx_zero).resolve_left (ne_of_gt hpx)
    ext i
    have hi : ‖ψ x i - u * φ x i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
  · rintro ⟨δ, _, _, hphase⟩
    set u : ℂ := Complex.exp (Complex.I * (δ : ℂ))
    have hu : ‖u‖ = 1 := by
      rw [show u = Complex.exp ((δ : ℂ) * Complex.I) by simp [u, mul_comm],
        Complex.norm_exp_ofReal_mul_I]
    have hover : ensembleOverlap p φ ψ = u := by
      rw [ensembleOverlap_eq]
      have hterm : ∀ x : χ, (p x : ℂ) * (star (φ x) ⬝ᵥ ψ x) = (p x : ℂ) * u := by
        intro x
        rcases (hp x).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [hphase x hpos, dotProduct_smul, smul_eq_mul, dotProduct_star_self_eq, hφ x,
            Complex.ofReal_one, mul_one]
      simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
    rw [hover, hu]; ring

/-- **Supplementary Note 4 (zero ensemble distance)**: `ensembleDist p φ ψ = 0` if and only if
there exists `δ ∈ [0, 2π)` such that `ψ x = exp(i δ) • φ x` for all `x` with `0 < p x`. -/
theorem ensembleDist_eq_zero_iff [Fintype χ] [Fintype ι]
    {p : χ → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {φ ψ : χ → (ι → ℂ)} (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (hψ : ∀ x, ∑ i, ‖ψ x i‖ ^ 2 = 1) :
    ensembleDist p φ ψ = 0 ↔
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < 2 * Real.pi ∧
        ∀ x, 0 < p x → ψ x = Complex.exp (Complex.I * (δ : ℂ)) • φ x := by
  rw [ensembleDist_eq, Real.sqrt_eq_zero (ensembleDistSq_nonneg hp hsum hφ hψ),
    ensembleDistSq_eq_zero_iff hp hsum hφ hψ]

private lemma density_eq_real_smul_sum [Fintype χ] [Fintype ι] (E : PureEnsemble χ ι) :
    E.density = ∑ x : χ, E.prob x • pureDensity (E.state x) := by
  rw [PureEnsemble.density_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ext i j; simp [Complex.real_smul]

/-- **Repaired Equation (5) (root fidelity form)**: by joint concavity of root Uhlmann fidelity,
`∑ x, Q_X(x) |⟨φ_x | ψ_x⟩| ≤ F_root(ρ_φ, ρ_ψ)` whenever `E₁` and `E₂` share weights. -/
theorem rootUhlmannFidelity_ge_sum_abs_overlap [Fintype χ] [Fintype ι]
    {E₁ E₂ : PureEnsemble χ ι} (hp : E₁.prob = E₂.prob) :
    ∑ x : χ, E₁.prob x * ‖star (E₁.state x) ⬝ᵥ E₂.state x‖ ≤
      Matrix.rootUhlmannFidelity E₁.density E₂.density := by
  have hconc := Matrix.sum_smul_rootUhlmannFidelity_le (𝕜 := ℂ) Finset.univ E₁.prob
    (fun x _ ↦ E₁.prob_nonneg x)
    (fun x _ ↦ pureDensity_posSemidef (E₁.state x))
    (fun x _ ↦ pureDensity_posSemidef (E₂.state x))
  rw [← density_eq_real_smul_sum E₁, show ∑ x : χ, E₁.prob x • pureDensity (E₂.state x) =
      E₂.density by rw [hp, ← density_eq_real_smul_sum]] at hconc
  have hterm : ∑ x : χ, E₁.prob x *
      Matrix.rootUhlmannFidelity (pureDensity (E₁.state x)) (pureDensity (E₂.state x)) =
      ∑ x : χ, E₁.prob x * ‖star (E₁.state x) ⬝ᵥ E₂.state x‖ := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change E₁.prob x *
        Matrix.rootUhlmannFidelity (Matrix.vecMulVec (E₁.state x) (star (E₁.state x)))
          (Matrix.vecMulVec (E₂.state x) (star (E₂.state x))) = _
    rw [Matrix.rootUhlmannFidelity_pure_pure]; rfl
  rwa [hterm] at hconc

/-- **Repaired Equation (5) (squared-mean overlap form)**:
`(∑ x, Q_X(x) |⟨φ_x | ψ_x⟩|)² ≤ F(ρ_φ, ρ_ψ)` whenever `E₁.prob = E₂.prob`. -/
theorem uhlmannFidelity_ge_sq_sum_abs_overlap [Fintype χ] [Fintype ι]
    {E₁ E₂ : PureEnsemble χ ι} (hp : E₁.prob = E₂.prob) :
    (∑ x : χ, E₁.prob x * ‖star (E₁.state x) ⬝ᵥ E₂.state x‖) ^ 2 ≤
      Matrix.uhlmannFidelity E₁.density E₂.density := by
  rw [Matrix.uhlmannFidelity_def]
  have hnn : 0 ≤ ∑ x : χ, E₁.prob x * ‖star (E₁.state x) ⬝ᵥ E₂.state x‖ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (E₁.prob_nonneg x) (norm_nonneg _)
  nlinarith [rootUhlmannFidelity_ge_sum_abs_overlap hp]

private lemma norm_ensembleOverlap_le_sum_abs [Fintype χ] [Fintype ι]
    (E₁ E₂ : PureEnsemble χ ι) :
    ‖ensembleOverlap E₁.prob E₁.state E₂.state‖ ≤
      ∑ x : χ, E₁.prob x * ‖star (E₁.state x) ⬝ᵥ E₂.state x‖ := by
  calc ‖ensembleOverlap E₁.prob E₁.state E₂.state‖
      ≤ ∑ x : χ, ‖(E₁.prob x : ℂ) * (star (E₁.state x) ⬝ᵥ E₂.state x)‖ := norm_sum_le _ _
    _ = ∑ x : χ, E₁.prob x * ‖star (E₁.state x) ⬝ᵥ E₂.state x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E₁.prob_nonneg x)]

/-- **Repaired Equation (5) (outer inequality)**: ensemble fidelity lower-bounds Uhlmann fidelity,
`f_E ≤ F(ρ_φ, ρ_ψ)`. -/
theorem uhlmannFidelity_ge_ensembleFidelity [Fintype χ] [Fintype ι]
    {E₁ E₂ : PureEnsemble χ ι} (hp : E₁.prob = E₂.prob) :
    ensembleFidelity E₁.prob E₁.state E₂.state ≤
      Matrix.uhlmannFidelity E₁.density E₂.density := by
  rw [ensembleFidelity_def]
  have hsq : ‖ensembleOverlap E₁.prob E₁.state E₂.state‖ ^ 2 ≤
      (∑ x : χ, E₁.prob x * ‖star (E₁.state x) ⬝ᵥ E₂.state x‖) ^ 2 := by
    nlinarith [norm_ensembleOverlap_le_sum_abs E₁ E₂,
      norm_nonneg (ensembleOverlap E₁.prob E₁.state E₂.state)]
  exact hsq.trans (uhlmannFidelity_ge_sq_sum_abs_overlap hp)

/-- Squared Bures distance is bounded above by squared ensemble distance (`d_B² ≤ d_E²`). -/
theorem buresDistSq_le_ensembleDistSq [Fintype χ] [Fintype ι]
    {E₁ E₂ : PureEnsemble χ ι} (hp : E₁.prob = E₂.prob) :
    Matrix.buresDistSq E₁.density E₂.density ≤ ensembleDistSq E₁.prob E₁.state E₂.state := by
  rw [Matrix.buresDistSq_def, ensembleDistSq_eq]
  linarith [(norm_ensembleOverlap_le_sum_abs E₁ E₂).trans
    (rootUhlmannFidelity_ge_sum_abs_overlap hp)]

/-- Bures distance is bounded above by ensemble distance (`d_B ≤ d_E`). -/
theorem buresDist_le_ensembleDist [Fintype χ] [Fintype ι]
    {E₁ E₂ : PureEnsemble χ ι} (hp : E₁.prob = E₂.prob) :
    Matrix.buresDist E₁.density E₂.density ≤ ensembleDist E₁.prob E₁.state E₂.state :=
  Real.sqrt_le_sqrt (buresDistSq_le_ensembleDistSq hp)

/-- **Supplementary Note 4 (CPTP channel monotonicity, squared form)**: for any CPTP quantum
channel `Φ` and ensembles `E₁, E₂` with equal weights, `d_B(Φ(ρ₁), Φ(ρ₂))² ≤ d_E(E₁, E₂)²`. -/
theorem buresDistSq_channel_le_ensembleDistSq [Fintype χ] [Fintype ι] [Fintype κ]
    (Φ : QuantumInformation.QuantumChannel ι κ)
    {E₁ E₂ : PureEnsemble χ ι} (hp : E₁.prob = E₂.prob) :
    Matrix.buresDistSq
        (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix E₁.density)))
        (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix E₂.density))) ≤
      ensembleDistSq E₁.prob E₁.state E₂.state := by
  have hdpi := Φ.buresDistSq_le
    (CStarMatrix.nonneg_iff_posSemidef.mpr E₁.density_posSemidef)
    (CStarMatrix.nonneg_iff_posSemidef.mpr E₂.density_posSemidef)
  exact hdpi.trans (buresDistSq_le_ensembleDistSq hp)

/-- **Supplementary Note 4 (CPTP channel monotonicity)**: for any CPTP quantum channel `Φ` and
ensembles `E₁, E₂` with equal weights, `d_B(Φ(ρ₁), Φ(ρ₂)) ≤ d_E(E₁, E₂)`. -/
theorem buresDist_channel_le_ensembleDist [Fintype χ] [Fintype ι] [Fintype κ]
    (Φ : QuantumInformation.QuantumChannel ι κ)
    {E₁ E₂ : PureEnsemble χ ι} (hp : E₁.prob = E₂.prob) :
    Matrix.buresDist
        (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix E₁.density)))
        (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix E₂.density))) ≤
      ensembleDist E₁.prob E₁.state E₂.state :=
  Real.sqrt_le_sqrt (buresDistSq_channel_le_ensembleDistSq Φ hp)

end EnsembleProperties

/-! ### 2. Erratum 1 counterexample on a genuine 2-qubit, 2-layer `LayeredPQC 2 2` -/

section Erratum1Counterexample

private lemma ne_00_01 : (![0, 0] : QubitIdx 2) ≠ ![0, 1] := by decide
private lemma ne_00_10 : (![0, 0] : QubitIdx 2) ≠ ![1, 0] := by decide
private lemma ne_00_11 : (![0, 0] : QubitIdx 2) ≠ ![1, 1] := by decide
private lemma ne_01_10 : (![0, 1] : QubitIdx 2) ≠ ![1, 0] := by decide
private lemma ne_01_11 : (![0, 1] : QubitIdx 2) ≠ ![1, 1] := by decide
private lemma ne_10_11 : (![1, 0] : QubitIdx 2) ≠ ![1, 1] := by decide

private lemma qubitIdx_two_cases (x : QubitIdx 2) :
    x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
  have h0 : x 0 = 0 ∨ x 0 = 1 := by rcases x 0 with ⟨v, hv⟩; interval_cases v <;> simp
  have h1 : x 1 = 0 ∨ x 1 = 1 := by rcases x 1 with ⟨v, hv⟩; interval_cases v <;> simp
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; ext q; fin_cases q <;> simp [h0, h1]
  · right; left; ext q; fin_cases q <;> simp [h0, h1]
  · right; right; left; ext q; fin_cases q <;> simp [h0, h1]
  · right; right; right; ext q; fin_cases q <;> simp [h0, h1]

private lemma sum_qubitIdx_two {α : Type*} [AddCommMonoid α] (f : QubitIdx 2 → α) :
    ∑ x : QubitIdx 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  have heq : (Finset.univ : Finset (QubitIdx 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact qubitIdx_two_cases x
  rw [heq]
  simp [Finset.sum_insert, add_assoc]

/-- Two-qubit CNOT basis permutation `(a, b) ↦ (a, a ⊕ b)` on `QubitIdx 2`. -/
@[expose]
def cnotPerm (x : QubitIdx 2) : QubitIdx 2 :=
  fun q ↦ if q = 0 then x 0 else x 0 + x 1

private lemma cnotPerm_involutive (x : QubitIdx 2) : cnotPerm (cnotPerm x) = x := by
  rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;> ext q <;> fin_cases q <;> decide

/-- Explicit `4 × 4` two-qubit CNOT matrix on `QubitIdx 2`. -/
@[expose]
def cnotMatrix : Matrix (QubitIdx 2) (QubitIdx 2) ℂ :=
  Matrix.of fun x y ↦ if x = cnotPerm y then 1 else 0

/-- The two-qubit CNOT matrix is unitary. -/
lemma cnotMatrix_mem_unitaryGroup : cnotMatrix ∈ Matrix.unitaryGroup (QubitIdx 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cnotMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hterm : ∀ z : QubitIdx 2,
      star (if z = cnotPerm x then (1 : ℂ) else 0) * (if z = cnotPerm y then 1 else 0) =
        if z = cnotPerm x then (if z = cnotPerm y then 1 else 0) else 0 := by
    intro z; split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heq : cnotPerm x = cnotPerm y ↔ x = y :=
    ⟨fun h ↦ by simpa [cnotPerm_involutive] using congrArg cnotPerm h, fun h ↦ by rw [h]⟩
  simp [heq]

/-- Two-qubit CNOT unitary element in `Matrix.unitaryGroup (QubitIdx 2) ℂ`. -/
@[expose]
def cnotUnitary : Matrix.unitaryGroup (QubitIdx 2) ℂ :=
  ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩

/-- 2-qubit, 2-layer PQC witness for Erratum 1: CNOT entangling layer 0, identity fixed gate on
layer 1, and `PauliAxis.Z` rotations. -/
@[expose]
def erratum1PQC : LayeredPQC 2 2 where
  pauli := fun _ _ ↦ PauliAxis.Z
  fixedGate := ![cnotUnitary, 1]

/-- 2-state pure ensemble on 2 qubits with equal weights `1/2`, `|φ₀⟩ = |00⟩`, and
`|φ₁⟩ = (|01⟩ + |11⟩) / √2`. -/
@[expose]
def erratum1Ensemble : PureEnsemble (Fin 2) (QubitIdx 2) where
  prob := ![1 / 2, 1 / 2]
  prob_nonneg x := by fin_cases x <;> norm_num
  sum_prob := by simp [Fin.sum_univ_two]; norm_num
  state := ![
    fun x ↦ if x = ![0, 0] then 1 else 0,
    fun x ↦ if x 1 = 1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0]
  state_norm x := by
    fin_cases x
    · rw [sum_qubitIdx_two]
      simp [ne_00_01.symm, ne_00_10.symm, ne_00_11.symm]
    · rw [sum_qubitIdx_two]
      simp [Real.sq_sqrt]
      norm_num

/-- Reference parameter vector `θ₀ = 0` for the Erratum 1 counterexample. -/
def erratum1Theta0 : Fin 2 × Fin 2 → ℝ := 0

/-- Perturbed parameter vector `θ₁` with `θ₁ (1, 1) = π` and `0` elsewhere. -/
def erratum1Theta1 : Fin 2 × Fin 2 → ℝ :=
  Function.update 0 ((1 : Fin 2), (1 : Fin 2)) Real.pi

private lemma singleQubitRot_zero (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitRot σ 0 = 1 := by simp [singleQubitRot_eq]

private lemma singleQubitRot_pauliZ_pi :
    singleQubitRot (pauliMat .Z) Real.pi = (-Complex.I) • pauliMat .Z := by
  ext i j; simp [singleQubitRot_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma erratum1_unitary_theta0 :
    erratum1PQC.unitary erratum1Theta0 = cnotMatrix := by
  have h0 : erratum1PQC.paramLayer 0 erratum1Theta0 = 1 := by
    simp [paramLayer_eq, erratum1Theta0, singleQubitRot_zero]
  have h1 : erratum1PQC.paramLayer 1 erratum1Theta0 = 1 := by
    simp [paramLayer_eq, erratum1Theta0, singleQubitRot_zero]
  rw [unitary_eq, erratum1PQC.layerProd_succ _ (by omega : 0 ≤ 1) (by omega : 1 < 2),
    erratum1PQC.layerProd_succ _ (by omega : 0 ≤ 0) (by omega : 0 < 2),
    erratum1PQC.layerProd_of_le _ (le_refl 0), mul_one,
    layerUnitary_eq, layerUnitary_eq]
  change _ * erratum1PQC.paramLayer 1 _ * (_ * erratum1PQC.paramLayer 0 _) = _
  rw [h0, h1]
  simp [erratum1PQC, cnotUnitary]

private lemma erratum1_unitary_theta1 :
    erratum1PQC.unitary erratum1Theta1 =
      Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 1 = 0 then -Complex.I else Complex.I) *
        cnotMatrix := by
  have h0 : erratum1PQC.paramLayer 0 erratum1Theta1 = 1 := by
    have hfun : (fun p : Fin 2 ↦
        singleQubitRot (pauliMat (erratum1PQC.pauli 0 p)) (erratum1Theta1 (0, p))) =
        fun _ ↦ 1 := by
      ext p i j
      simp [erratum1Theta1, singleQubitRot_zero]
    rw [paramLayer_eq, hfun, tensorQubitOps_one]
  have h1 : erratum1PQC.paramLayer 1 erratum1Theta1 =
      Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 1 = 0 then -Complex.I else Complex.I) := by
    ext x y
    simp only [paramLayer_eq, tensorQubitOps_apply, Fin.prod_univ_two, erratum1PQC,
      Matrix.diagonal_apply]
    have hne0 : ((1 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2)) := by decide
    rw [show erratum1Theta1 (1, 0) = 0 by simp [erratum1Theta1, hne0],
      show erratum1Theta1 (1, 1) = Real.pi by simp [erratum1Theta1],
      singleQubitRot_zero, singleQubitRot_pauliZ_pi]
    have hZ : ∀ a b : Fin 2, ((-Complex.I) • pauliMat .Z) a b =
        if a = b then (if a = 0 then -Complex.I else Complex.I) else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [pauliMat_Z_eq, TauCeti.pauli_apply]
    rw [hZ]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
        by_contra h; push Not at h
        exact hxy (funext fun q ↦ by fin_cases q <;> simp [h])
      rcases hne with hne | hne
      · simp [hxy, Matrix.one_apply_ne hne]
      · simp [hxy, hne]
  rw [unitary_eq, erratum1PQC.layerProd_succ _ (by omega : 0 ≤ 1) (by omega : 1 < 2),
    erratum1PQC.layerProd_succ _ (by omega : 0 ≤ 0) (by omega : 0 < 2),
    erratum1PQC.layerProd_of_le _ (le_refl 0), mul_one,
    layerUnitary_eq, layerUnitary_eq]
  change _ * erratum1PQC.paramLayer 1 _ * (_ * erratum1PQC.paramLayer 0 _) = _
  rw [h0, h1]
  simp [erratum1PQC, cnotUnitary]

private lemma cnotMatrix_mulVec (v : QubitIdx 2 → ℂ) (x : QubitIdx 2) :
    cnotMatrix.mulVec v x = v (cnotPerm x) := by
  simp only [Matrix.mulVec, dotProduct, cnotMatrix, Matrix.of_apply]
  have hterm : ∀ y : QubitIdx 2, (if x = cnotPerm y then (1 : ℂ) else 0) * v y =
      if y = cnotPerm x then v y else 0 := by
    intro y
    have hiff : x = cnotPerm y ↔ y = cnotPerm x :=
      ⟨fun h ↦ by rw [h, cnotPerm_involutive], fun h ↦ by rw [h, cnotPerm_involutive]⟩
    by_cases hy : y = cnotPerm x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hy) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hy h), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hy),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy), zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private def erratum1Basis : Matrix (QubitIdx 2) (Fin 4) ℂ :=
  Matrix.of fun x j ↦
    match j with
    | 0 => if x = ![0, 0] then 1 else 0
    | 1 => if x = ![0, 1] ∨ x = ![1, 0] then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
    | 2 => if x = ![0, 1] then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
           else if x = ![1, 0] then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
    | 3 => if x = ![1, 1] then 1 else 0

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

private lemma erratum1Basis_isometry : erratum1Basisᴴ * erratum1Basis = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, sum_qubitIdx_two]
  fin_cases i <;> fin_cases j <;>
    simp [erratum1Basis, ne_00_01.symm, ne_00_10.symm, ne_00_11.symm, ne_01_10.symm,
      ne_01_11.symm, ne_10_11.symm, inv_sqrt_two_mul_self] <;> ring

private lemma erratum1_state_evolve0 (x : QubitIdx 2) :
    ((erratum1PQC.unitary erratum1Theta0).mulVec (erratum1Ensemble.state 0) x =
      erratum1Basis x 0) ∧
    ((erratum1PQC.unitary erratum1Theta0).mulVec (erratum1Ensemble.state 1) x =
      erratum1Basis x 1) := by
  rw [erratum1_unitary_theta0, cnotMatrix_mulVec, cnotMatrix_mulVec]
  have hc00 : cnotPerm ![0, 0] = ![0, 0] := by ext q; fin_cases q <;> decide
  have hc01 : cnotPerm ![0, 1] = ![0, 1] := by ext q; fin_cases q <;> decide
  have hc10 : cnotPerm ![1, 0] = ![1, 1] := by ext q; fin_cases q <;> decide
  have hc11 : cnotPerm ![1, 1] = ![1, 0] := by ext q; fin_cases q <;> decide
  rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;>
    simp [erratum1Ensemble, erratum1Basis, hc00, hc01, hc10, hc11,
      ne_00_01.symm, ne_00_10.symm, ne_00_11.symm, ne_01_11.symm, ne_10_11.symm]

private lemma erratum1_state_evolve1 (x : QubitIdx 2) :
    ((erratum1PQC.unitary erratum1Theta1).mulVec (erratum1Ensemble.state 0) x =
      -Complex.I * erratum1Basis x 0) ∧
    ((erratum1PQC.unitary erratum1Theta1).mulVec (erratum1Ensemble.state 1) x =
      Complex.I * erratum1Basis x 2) := by
  rw [erratum1_unitary_theta1]
  simp_rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have h0 := (erratum1_state_evolve0 x).1
  have h1 := (erratum1_state_evolve0 x).2
  rw [erratum1_unitary_theta0] at h0 h1
  rw [h0, h1]
  rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;>
    simp [erratum1Basis, ne_00_01.symm, ne_00_10.symm,
      ne_00_11.symm, ne_01_10.symm, ne_01_11.symm, ne_10_11.symm]

/-- Exact Uhlmann fidelity `F(ρ(θ₀), ρ(θ₁)) = 1/4` for the 2-qubit PQC Erratum 1 witness. -/
theorem erratum1_uhlmannFidelity_eq :
    Matrix.uhlmannFidelity
        (erratum1Ensemble.evolve (erratum1PQC.unitaryElem erratum1Theta0)).density
        (erratum1Ensemble.evolve (erratum1PQC.unitaryElem erratum1Theta1)).density =
      1 / 4 := by
  let d0 : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
  let d1 : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]
  let D0 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i ↦ (d0 i : ℂ)
  let D1 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i ↦ (d1 i : ℂ)
  have hd0 : ∀ i, 0 ≤ d0 i := fun i ↦ by fin_cases i <;> norm_num [d0]
  have hd1 : ∀ i, 0 ≤ d1 i := fun i ↦ by fin_cases i <;> norm_num [d1]
  have hD0_psd : D0.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hd0 i)
  have hD1_psd : D1.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hd1 i)
  have hp0 : erratum1Ensemble.prob 0 = 1 / 2 := rfl
  have hp1 : erratum1Ensemble.prob 1 = 1 / 2 := rfl
  have hρ0 : (erratum1Ensemble.evolve (erratum1PQC.unitaryElem erratum1Theta0)).density =
      erratum1Basis * D0 * erratum1Basisᴴ := by
    ext x y
    simp only [PureEnsemble.density_def, evolve_prob_eq, evolve_state_eq, unitaryElem_val,
      Matrix.sum_apply, Matrix.smul_apply, pureDensity_apply, Fin.sum_univ_two, smul_eq_mul,
      hp0, hp1, Matrix.mul_apply, Matrix.conjTranspose_apply, D0, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    rw [(erratum1_state_evolve0 x).1, (erratum1_state_evolve0 y).1,
      (erratum1_state_evolve0 x).2, (erratum1_state_evolve0 y).2]
    simp [d0]; ring
  have hρ1 : (erratum1Ensemble.evolve (erratum1PQC.unitaryElem erratum1Theta1)).density =
      erratum1Basis * D1 * erratum1Basisᴴ := by
    ext x y
    simp only [PureEnsemble.density_def, evolve_prob_eq, evolve_state_eq, unitaryElem_val,
      Matrix.sum_apply, Matrix.smul_apply, pureDensity_apply, Fin.sum_univ_two, smul_eq_mul,
      hp0, hp1, Matrix.mul_apply, Matrix.conjTranspose_apply, D1, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    rw [(erratum1_state_evolve1 x).1, (erratum1_state_evolve1 y).1,
      (erratum1_state_evolve1 x).2, (erratum1_state_evolve1 y).2]
    simp only [d1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.ofReal_zero,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_zero, zero_mul, add_zero,
      zero_add, ite_true, Fin.reduceEq, ite_false]
    linear_combination -(1 / 2 : ℂ) *
      (erratum1Basis x 0 * (starRingEnd ℂ) (erratum1Basis y 0) +
        erratum1Basis x 2 * (starRingEnd ℂ) (erratum1Basis y 2)) * Complex.I_sq
  rw [Matrix.uhlmannFidelity_def, hρ0, hρ1,
    hD0_psd.rootUhlmannFidelity_conj_of_conjTranspose_mul_self erratum1Basis_isometry hD1_psd]
  have hdiag : D0.rootUhlmannFidelity D1 = ∑ i : Fin 4, Real.sqrt (d0 i * d1 i) :=
    Matrix.rootUhlmannFidelity_diagonal (𝕜 := ℂ) hd0 hd1
  rw [hdiag]
  simp only [Fin.sum_univ_four, d0, d1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := Real.sqrt_mul_self (by norm_num)
  norm_num [hsq]

/-- Weighted average squared overlap equals `1/2` for the 2-qubit PQC Erratum 1 witness. -/
theorem erratum1_sum_sq_overlap_eq :
    ∑ x : Fin 2, erratum1Ensemble.prob x *
        ‖star ((erratum1PQC.unitary erratum1Theta0).mulVec (erratum1Ensemble.state x)) ⬝ᵥ
          ((erratum1PQC.unitary erratum1Theta1).mulVec (erratum1Ensemble.state x))‖ ^ 2 =
      1 / 2 := by
  have h0 : star ((erratum1PQC.unitary erratum1Theta0).mulVec (erratum1Ensemble.state 0)) ⬝ᵥ
      ((erratum1PQC.unitary erratum1Theta1).mulVec (erratum1Ensemble.state 0)) = -Complex.I := by
    simp only [dotProduct, Pi.star_apply, sum_qubitIdx_two,
      (erratum1_state_evolve0 _).1, (erratum1_state_evolve1 _).1]
    simp [erratum1Basis, ne_00_01.symm, ne_00_10.symm, ne_00_11.symm]
  have h1 : star ((erratum1PQC.unitary erratum1Theta0).mulVec (erratum1Ensemble.state 1)) ⬝ᵥ
      ((erratum1PQC.unitary erratum1Theta1).mulVec (erratum1Ensemble.state 1)) = 0 := by
    simp only [dotProduct, Pi.star_apply, sum_qubitIdx_two,
      (erratum1_state_evolve0 _).2, (erratum1_state_evolve1 _).2]
    simp [erratum1Basis, ne_01_10.symm, ne_01_11.symm, ne_10_11.symm]
  have hp0 : erratum1Ensemble.prob 0 = 1 / 2 := rfl
  have hp1 : erratum1Ensemble.prob 1 = 1 / 2 := rfl
  rw [Fin.sum_univ_two, h0, h1, hp0, hp1]
  norm_num

/-- **Erratum 1 counterexample**: on a genuine 2-qubit, 2-layer `LayeredPQC 2 2` and pure
ensemble, Uhlmann fidelity (`1/4`) is strictly smaller than the weighted average of squared
pure-state overlaps (`1/2`), refuting the middle inequality of Eq. (5)
(`eqn:lowerbound_UhlmannFidelity`) and step (a) of Supplementary Note 4. -/
theorem erratum1_counterexample :
    Matrix.uhlmannFidelity
        (erratum1Ensemble.evolve (erratum1PQC.unitaryElem erratum1Theta0)).density
        (erratum1Ensemble.evolve (erratum1PQC.unitaryElem erratum1Theta1)).density <
      ∑ x : Fin 2, erratum1Ensemble.prob x *
        ‖star ((erratum1PQC.unitary erratum1Theta0).mulVec (erratum1Ensemble.state x)) ⬝ᵥ
          ((erratum1PQC.unitary erratum1Theta1).mulVec (erratum1Ensemble.state x))‖ ^ 2 := by
  rw [erratum1_uhlmannFidelity_eq, erratum1_sum_sq_overlap_eq]
  norm_num

end Erratum1Counterexample

/-! ### 3. Theorem 1: Ensemble Quantum Fisher Information Metric (`thm:EQFI`) -/

section Theorem1EQFI

variable {χ κ ι : Type*}

/-- Hermitian generator `Υ_k(θ) = i U(θ)ᴴ ∂_k U(θ)` of a parameterized unitary family
(Theorem 1, `thm:EQFI`). -/
def eqfiGenerator [Fintype ι] [DecidableEq κ]
    (U : (κ → ℝ) → Matrix ι ι ℂ) (θ : κ → ℝ) (k : κ) : Matrix ι ι ℂ :=
  Complex.I • ((U θ)ᴴ * partialDerivMat U θ k)

/-- Definitional unfolding of `eqfiGenerator`. -/
lemma eqfiGenerator_def [Fintype ι] [DecidableEq κ]
    (U : (κ → ℝ) → Matrix ι ι ℂ) (θ : κ → ℝ) (k : κ) :
    eqfiGenerator U θ k = Complex.I • ((U θ)ᴴ * partialDerivMat U θ k) := by rfl

private lemma deriv_unitary_conjTranspose_mul_self [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t₀ : ℝ}
    (hfU : ∀ t, f t ∈ Matrix.unitaryGroup ι ℂ)
    (hfd : ∀ r c, HasDerivAt (fun t ↦ f t r c) (f' r c) t₀) :
    f'ᴴ * f t₀ + (f t₀)ᴴ * f' = 0 := by
  ext r c
  have hconst : (fun t : ℝ ↦ ∑ m : ι, star (f t m r) * f t m c) =
      fun _ ↦ (1 : Matrix ι ι ℂ) r c := by
    funext t
    have ht : (f t)ᴴ * f t = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 (hfU t)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun ht r) c
  have hd1 : HasDerivAt (fun t : ℝ ↦ ∑ m : ι, star (f t m r) * f t m c)
      (∑ m : ι, (star (f' m r) * f t₀ m c + star (f t₀ m r) * f' m c)) t₀ :=
    HasDerivAt.fun_sum fun m _ ↦ (hfd m r).star.fun_mul (hfd m c)
  have hd0 : HasDerivAt (fun t : ℝ ↦ ∑ m : ι, star (f t m r) * f t m c) 0 t₀ := by
    rw [hconst]; exact hasDerivAt_const t₀ _
  simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib]
    using hd1.unique hd0

/-- Equivalent form `Υ_k(θ) = -i (∂_k U(θ))ᴴ U(θ)` for any entrywise differentiable unitary
family `U` (Theorem 1). -/
theorem eqfiGenerator_eq_neg_I_mul [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {U : (κ → ℝ) → Matrix ι ι ℂ} {θ : κ → ℝ} {k : κ}
    (hU : ∀ θ', U θ' ∈ Matrix.unitaryGroup ι ℂ)
    (hd : ∀ r s, DifferentiableAt ℝ (fun t : ℝ ↦ U (Function.update θ k t) r s) (θ k)) :
    eqfiGenerator U θ k = (-Complex.I) • ((partialDerivMat U θ k)ᴴ * U θ) := by
  have hsum : (partialDerivMat U θ k)ᴴ * U θ + (U θ)ᴴ * partialDerivMat U θ k = 0 := by
    have h := deriv_unitary_conjTranspose_mul_self (f := fun t ↦ U (Function.update θ k t))
      (f' := partialDerivMat U θ k) (t₀ := θ k) (fun t ↦ hU _) (fun r c ↦ (hd r c).hasDerivAt)
    simpa [Function.update_eq_self] using h
  rw [eqfiGenerator, eq_neg_of_add_eq_zero_right hsum, smul_neg, neg_smul]

/-- For an entrywise differentiable unitary family `U`, every generator `eqfiGenerator U θ k` is
Hermitian (Theorem 1). -/
lemma eqfiGenerator_isHermitian [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {U : (κ → ℝ) → Matrix ι ι ℂ} {θ : κ → ℝ} {k : κ}
    (hU : ∀ θ', U θ' ∈ Matrix.unitaryGroup ι ℂ)
    (hd : ∀ r s, DifferentiableAt ℝ (fun t : ℝ ↦ U (Function.update θ k t) r s) (θ k)) :
    (eqfiGenerator U θ k).IsHermitian := by
  rw [Matrix.IsHermitian, eqfiGenerator, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [hI, ← eqfiGenerator_eq_neg_I_mul hU hd, eqfiGenerator]

/-- Ensemble Quantum Fisher Information Metric (E-QFIM) matrix
`F_{(i,j)}(θ) = Cov(Υ_i(θ), Υ_j(θ))_ρ` (Theorem 1, `eqn:thm:EQFI`). -/
def eqfiMatrix [Fintype χ] [Fintype ι] [DecidableEq κ]
    (U : (κ → ℝ) → Matrix ι ι ℂ) (E : PureEnsemble χ ι) (θ : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ observableCov (eqfiGenerator U θ i) (eqfiGenerator U θ j) E.density

/-- Definitional unfolding of `eqfiMatrix`. -/
lemma eqfiMatrix_def [Fintype χ] [Fintype ι] [DecidableEq κ]
    (U : (κ → ℝ) → Matrix ι ι ℂ) (E : PureEnsemble χ ι) (θ : κ → ℝ) :
    eqfiMatrix U E θ =
      Matrix.of fun i j ↦
        observableCov (eqfiGenerator U θ i) (eqfiGenerator U θ j) E.density := by rfl

/-- `eqfiMatrix U E θ` is symmetric. -/
lemma eqfiMatrix_isSymm [Fintype χ] [Fintype ι] [DecidableEq κ]
    (U : (κ → ℝ) → Matrix ι ι ℂ) (E : PureEnsemble χ ι) (θ : κ → ℝ) :
    (eqfiMatrix U E θ).IsSymm := by
  ext i j; simp [eqfiMatrix, observableCov_comm _ _ E.density]

/-- `eqfiMatrix U E θ` is real symmetric positive semidefinite for any differentiable unitary
family `U`. -/
theorem eqfiMatrix_posSemidef [Fintype χ] [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    {U : (κ → ℝ) → Matrix ι ι ℂ} (E : PureEnsemble χ ι) {θ : κ → ℝ}
    (hU : ∀ θ', U θ' ∈ Matrix.unitaryGroup ι ℂ)
    (hd : ∀ k r s, DifferentiableAt ℝ (fun t : ℝ ↦ U (Function.update θ k t) r s) (θ k)) :
    (eqfiMatrix U E θ).PosSemidef :=
  posSemidef_observableCov (fun k ↦ eqfiGenerator_isHermitian hU (hd k)) E.density_isDensityMatrix

private lemma hasDerivAt_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ} (hF : Differentiable ℝ F) (x v : E) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (fderiv ℝ F x v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hFx : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa using (hF x).hasFDerivAt
  exact hFx.comp_hasDerivAt 0 hline

private lemma fderiv_eq_sum_partialDeriv [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → ℂ} (hF : Differentiable ℝ F) (θ v : κ → ℝ) :
    fderiv ℝ F θ v = ∑ k : κ, (v k : ℂ) * deriv (fun t : ℝ ↦ F (Function.update θ k t)) (θ k) := by
  have hv : v = ∑ k : κ, v k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Complex.real_smul]
  congr 1
  have hupd : (fun t : ℝ ↦ Function.update θ k t) =
      fun t : ℝ ↦ θ + (t - θ k) • Pi.single k (1 : ℝ) := by
    funext t; ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update θ k t) (Pi.single k (1 : ℝ)) (θ k) := by
    rw [hupd]
    simpa using (((hasDerivAt_id (θ k)).sub_const (θ k)).smul_const
      (Pi.single k (1 : ℝ))).const_add θ
  have hFθ : HasFDerivAt F (fderiv ℝ F θ) (Function.update θ k (θ k)) := by
    simpa [Function.update_eq_self] using (hF θ).hasFDerivAt
  exact (hFθ.comp_hasDerivAt (θ k) hline).deriv.symm

private lemma differentiableAt_fderiv_along_line [Fintype κ]
    {F : (κ → ℝ) → ℂ} (hF : ContDiff ℝ 2 F) (θ u v : κ → ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ fderiv ℝ F (θ + s • u) v) 0 := by
  have hfdiff : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hline : DifferentiableAt ℝ (fun s : ℝ ↦ θ + s • u) 0 :=
    (differentiableAt_const θ).add (differentiableAt_id.smul_const u)
  exact ((ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp _ (hfdiff _)).comp 0 hline

private lemma half_mixed_partial_ensembleDistSq [Fintype χ] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : (κ → ℝ) → Matrix ι ι ℂ} (E : PureEnsemble χ ι) (θ u v : κ → ℝ)
    (hU : ∀ θ', U θ' ∈ Matrix.unitaryGroup ι ℂ)
    (hU_diff : ∀ r s, ContDiff ℝ 2 (fun θ' ↦ U θ' r s)) :
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
          (fun x ↦ (U (θ + s • u + t • v)).mulVec (E.state x))) 0) 0 =
      u ⬝ᵥ (eqfiMatrix U E θ).mulVec v := by
  have hdiff : ∀ r s, Differentiable ℝ (fun θ' ↦ U θ' r s) :=
    fun r s ↦ (hU_diff r s).differentiable (by norm_num)
  have hcoord_diff : ∀ k r s,
      DifferentiableAt ℝ (fun t : ℝ ↦ U (Function.update θ k t) r s) (θ k) := by
    intro k r s
    have hupd : (fun t : ℝ ↦ Function.update θ k t) =
        fun t : ℝ ↦ θ + (t - θ k) • Pi.single k (1 : ℝ) := by
      funext t; ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [show (fun t : ℝ ↦ U (Function.update θ k t) r s) =
        (fun θ' ↦ U θ' r s) ∘ (fun t : ℝ ↦ Function.update θ k t) from rfl]
    refine (hdiff r s _).comp (θ k) ?_
    rw [hupd]
    exact (differentiableAt_const θ).add
      ((differentiableAt_id.sub (differentiableAt_const (θ k))).smul_const _)
  -- Directional derivatives D(w) and directional Hermitian generators Y(w)
  let D : (κ → ℝ) → Matrix ι ι ℂ :=
    fun w ↦ Matrix.of fun r c ↦ fderiv ℝ (fun θ' ↦ U θ' r c) θ w
  let Y : (κ → ℝ) → Matrix ι ι ℂ :=
    fun w ↦ ∑ k : κ, (w k : ℂ) • eqfiGenerator U θ k
  let Dv : ℝ → Matrix ι ι ℂ :=
    fun s ↦ Matrix.of fun r c ↦ fderiv ℝ (fun θ' ↦ U θ' r c) (θ + s • u) v
  let D2 : Matrix ι ι ℂ := Matrix.of fun r c ↦ deriv (fun s : ℝ ↦ Dv s r c) 0
  have hDv0 : Dv 0 = D v := by simp [Dv, D]
  have hUU : U θ * (U θ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).1 (hU θ)
  have hU'U : (U θ)ᴴ * U θ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 (hU θ)
  have hY_herm : ∀ w : κ → ℝ, (Y w).IsHermitian := fun w ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (eqfiGenerator_isHermitian hU (hcoord_diff k)).eq,
      Complex.star_def, Complex.conj_ofReal]
  have hU_mul_D : ∀ w : κ → ℝ, (U θ)ᴴ * D w = (-Complex.I) • Y w := fun w ↦ by
    have hDw : D w = ∑ k : κ, (w k : ℂ) • partialDerivMat U θ k := by
      ext r c
      simp only [D, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        partialDerivMat_apply]
      exact fderiv_eq_sum_partialDeriv (hdiff r c) θ w
    rw [hDw, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, eqfiGenerator, smul_smul, smul_smul]
    congr 1; linear_combination (w k : ℂ) * Complex.I_sq
  have hD_mul_U : ∀ w : κ → ℝ, (D w)ᴴ * U θ = Complex.I • Y w := fun w ↦ by
    have h := congrArg Matrix.conjTranspose (hU_mul_D w)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      (hY_herm w).eq] at h
    simpa [Complex.star_def] using h
  have hD_mul_D : ∀ w₁ w₂ : κ → ℝ, (D w₁)ᴴ * D w₂ = Y w₁ * Y w₂ := fun w₁ w₂ ↦ by
    calc (D w₁)ᴴ * D w₂ = ((D w₁)ᴴ * U θ) * ((U θ)ᴴ * D w₂) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U θ), hUU, one_mul]
      _ = (Complex.I • Y w₁) * ((-Complex.I) • Y w₂) := by rw [hD_mul_U, hU_mul_D]
      _ = (Complex.I * (-Complex.I)) • (Y w₁ * Y w₂) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = Y w₁ * Y w₂ := by
          rw [show Complex.I * (-Complex.I) = 1 by linear_combination -Complex.I_sq, one_smul]
  -- Entrywise derivatives along s and t
  have hDv_diff : ∀ r c, HasDerivAt (fun s : ℝ ↦ Dv s r c) (D2 r c) 0 := fun r c ↦
    (differentiableAt_fderiv_along_line (hU_diff r c) θ u v).hasDerivAt
  have hU_t : ∀ (s : ℝ) (r c : ι),
      HasDerivAt (fun t : ℝ ↦ U (θ + s • u + t • v) r c) (Dv s r c) 0 :=
    fun s r c ↦ hasDerivAt_comp_add_smul (hdiff r c) (θ + s • u) v
  have hU_s : ∀ r c, HasDerivAt (fun s : ℝ ↦ U (θ + s • u) r c) (D u r c) 0 :=
    fun r c ↦ hasDerivAt_comp_add_smul (hdiff r c) θ u
  -- Differentiate unitarity in t (at every s), then in s (at 0)
  have hunit_t : ∀ s : ℝ, (Dv s)ᴴ * U (θ + s • u) + (U (θ + s • u))ᴴ * Dv s = 0 := fun s ↦ by
    have h := deriv_unitary_conjTranspose_mul_self
      (f := fun t ↦ U (θ + s • u + t • v)) (f' := Dv s) (t₀ := 0) (fun t ↦ hU _) (hU_t s)
    simpa [zero_smul, add_zero] using h
  have hunit_st : D2ᴴ * U θ + (D v)ᴴ * D u + (D u)ᴴ * D v + (U θ)ᴴ * D2 = 0 := by
    ext r c
    have hconst : (fun s : ℝ ↦ ∑ m : ι,
        (star (Dv s m r) * U (θ + s • u) m c + star (U (θ + s • u) m r) * Dv s m c)) =
        fun _ ↦ 0 := by
      funext s
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib]
        using congrFun (congrFun (hunit_t s) r) c
    have hd1 : HasDerivAt (fun s : ℝ ↦ ∑ m : ι,
        (star (Dv s m r) * U (θ + s • u) m c + star (U (θ + s • u) m r) * Dv s m c))
        (∑ m : ι, ((star (D2 m r) * U θ m c + star (Dv 0 m r) * D u m c) +
          (star (D u m r) * Dv 0 m c + star (U θ m r) * D2 m c))) 0 := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have ha := (hDv_diff m r).star.fun_mul (hU_s m c)
      have hb := (hU_s m r).star.fun_mul (hDv_diff m c)
      simpa [zero_smul, add_zero] using ha.fun_add hb
    have hd0 : HasDerivAt (fun s : ℝ ↦ ∑ m : ι,
        (star (Dv s m r) * U (θ + s • u) m c + star (U (θ + s • u) m r) * Dv s m c)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 _
    have heq := hd1.unique hd0
    simp only [hDv0, Finset.sum_add_distrib, ← add_assoc] at heq
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using heq
  -- Overlap trace w(s, t) = Tr(U(θ)ᴴ U(θ + s u + t v) ρ)
  let w : ℝ → ℝ → ℂ := fun s t ↦ ((U θ)ᴴ * U (θ + s • u + t • v) * E.density).trace
  let wt : ℝ → ℂ := fun s ↦ ((U θ)ᴴ * Dv s * E.density).trace
  let ws0 : ℂ := ((U θ)ᴴ * D u * E.density).trace
  let wts0 : ℂ := ((U θ)ᴴ * D2 * E.density).trace
  have htrace_deriv : ∀ {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {x₀ : ℝ},
      (∀ r c, HasDerivAt (fun t ↦ f t r c) (f' r c) x₀) →
      HasDerivAt (fun t ↦ ((U θ)ᴴ * f t * E.density).trace)
        (((U θ)ᴴ * f' * E.density).trace) x₀ := by
    intro f f' x₀ hf
    have hfun : (fun t : ℝ ↦ ((U θ)ᴴ * f t * E.density).trace) =
        fun t ↦ ∑ i : ι, ∑ r : ι, ∑ c : ι, ((U θ)ᴴ i r * E.density c i) * f t r c := by
      funext t
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hfun]
    have hd := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
          (hf r c).const_mul ((U θ)ᴴ i r * E.density c i)
    refine hd.congr_deriv ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hw_t : ∀ s : ℝ, HasDerivAt (fun t ↦ w s t) (wt s) 0 := fun s ↦ htrace_deriv (hU_t s)
  have hw_s0 : HasDerivAt (fun s ↦ w s 0) ws0 0 := by
    simpa [w] using htrace_deriv hU_s
  have hwt_s0 : HasDerivAt wt wts0 0 := htrace_deriv hDv_diff
  -- Real/imaginary parts and squared norm N(s) = a(s)² + b(s)²
  let a : ℝ → ℝ := fun s ↦ (w s 0).re
  let b : ℝ → ℝ := fun s ↦ (w s 0).im
  let at_ : ℝ → ℝ := fun s ↦ (wt s).re
  let bt_ : ℝ → ℝ := fun s ↦ (wt s).im
  let N : ℝ → ℝ := fun s ↦ a s ^ 2 + b s ^ 2
  have ha0 : a 0 = 1 := by simp [a, w, hU'U, E.density_trace]
  have hb0 : b 0 = 0 := by simp [b, w, hU'U, E.density_trace]
  have hN0 : N 0 = 1 := by simp [N, ha0, hb0]
  have ha_s0 : HasDerivAt a ws0.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hw_s0
  have hb_s0 : HasDerivAt b ws0.im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hw_s0
  have hat_s0 : HasDerivAt at_ wts0.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hwt_s0
  have hbt_s0 : HasDerivAt bt_ wts0.im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hwt_s0
  have htr_D : ∀ w₀ : κ → ℝ,
      ((U θ)ᴴ * D w₀ * E.density).trace = (-Complex.I) * (Y w₀ * E.density).trace := fun w₀ ↦ by
    simp [hU_mul_D w₀, Matrix.trace_smul]
  have hws0_re : ws0.re = 0 := by
    rw [show ws0 = (-Complex.I) * (Y u * E.density).trace from htr_D u, Complex.mul_re]
    simp [trace_mul_im_eq_zero_of_isHermitian (hY_herm u) E.density_isDensityMatrix.isHermitian]
  have hws0_im : ws0.im = -(Y u * E.density).trace.re := by
    rw [show ws0 = (-Complex.I) * (Y u * E.density).trace from htr_D u, Complex.mul_im]; simp
  have hwt0_re : at_ 0 = 0 := by
    rw [show at_ 0 = ((U θ)ᴴ * D v * E.density).trace.re by simp [at_, wt, hDv0], htr_D v,
      Complex.mul_re]
    simp [trace_mul_im_eq_zero_of_isHermitian (hY_herm v) E.density_isDensityMatrix.isHermitian]
  have hwt0_im : bt_ 0 = -(Y v * E.density).trace.re := by
    rw [show bt_ 0 = ((U θ)ᴴ * D v * E.density).trace.im by simp [bt_, wt, hDv0], htr_D v,
      Complex.mul_im]; simp
  -- Inner t-derivative on a neighborhood of s = 0
  have hN_cont : ContinuousAt N 0 := (ha_s0.continuousAt.pow 2).add (hb_s0.continuousAt.pow 2)
  have hN_ev : ∀ᶠ s in nhds (0 : ℝ), N s ≠ 0 :=
    hN_cont.eventually_ne (by rw [hN0]; norm_num)
  have hinner_ev :
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
          (fun x ↦ (U (θ + s • u + t • v)).mulVec (E.state x))) 0) =ᶠ[nhds 0]
      fun s : ℝ ↦ (-2 : ℝ) * (a s * at_ s + b s * bt_ s) / Real.sqrt (N s) := by
    filter_upwards [hN_ev] with s hNs
    have hfun : (fun t : ℝ ↦ ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
          (fun x ↦ (U (θ + s • u + t • v)).mulVec (E.state x))) =
        fun t ↦ 2 - 2 * Real.sqrt ((w s t).re ^ 2 + (w s t).im ^ 2) := by
      funext t
      rw [ensembleDistSq_eq, ensembleOverlap_unitary]
      congr 2; rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    rw [hfun]
    have hre : HasDerivAt (fun t ↦ (w s t).re) (at_ s) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hw_t s)
    have him : HasDerivAt (fun t ↦ (w s t).im) (bt_ s) 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hw_t s)
    have hsq : HasDerivAt (fun t ↦ (w s t).re ^ 2 + (w s t).im ^ 2)
        (2 * a s * at_ s + 2 * b s * bt_ s) 0 := by
      simpa [a, b, mul_assoc] using (hre.fun_pow 2).fun_add (him.fun_pow 2)
    have hdist := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub ((hsq.sqrt hNs).const_mul 2)
    rw [hdist.deriv]
    have hsq_ne : Real.sqrt (N s) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hNs.symm)).ne'
    dsimp only [N, a, b] at hsq_ne ⊢
    field_simp [hsq_ne]; ring
  -- Outer s-derivative at s = 0
  have hnum : HasDerivAt (fun s ↦ (-2 : ℝ) * (a s * at_ s + b s * bt_ s))
      ((-2 : ℝ) * (wts0.re + ws0.im * bt_ 0)) 0 := by
    refine (((ha_s0.fun_mul hat_s0).fun_add (hb_s0.fun_mul hbt_s0)).const_mul (-2 : ℝ)).congr_deriv
      ?_
    rw [ha0, hb0, hws0_re, hwt0_re]; ring
  have hden : HasDerivAt (fun s ↦ Real.sqrt (N s))
      ((2 * a 0 * ws0.re + 2 * b 0 * ws0.im) / (2 * Real.sqrt (N 0))) 0 := by
    have hN_d : HasDerivAt N (2 * a 0 * ws0.re + 2 * b 0 * ws0.im) 0 := by
      simpa [N, mul_assoc] using (ha_s0.fun_pow 2).fun_add (hb_s0.fun_pow 2)
    exact hN_d.sqrt (by rw [hN0]; norm_num)
  have hquot : HasDerivAt (fun s ↦ (-2 : ℝ) * (a s * at_ s + b s * bt_ s) / Real.sqrt (N s))
      ((-2 : ℝ) * (wts0.re + ws0.im * bt_ 0)) 0 := by
    refine (hnum.div hden (by rw [hN0]; norm_num)).congr_deriv ?_
    rw [ha0, hb0, hwt0_re, hN0]; norm_num
  rw [hinner_ev.deriv_eq, hquot.deriv]
  -- Evaluate -wts0.re = Re Tr(Y u * Y v * ρ) from hunit_st
  have hwts0_re : -wts0.re = (Y u * Y v * E.density).trace.re := by
    have hM_add : D2ᴴ * U θ + (U θ)ᴴ * D2 = -(Y v * Y u + Y u * Y v) := by
      have h := hunit_st
      rw [hD_mul_D v u, hD_mul_D u v] at h
      ext r c
      have hrc := congrFun (congrFun h r) c
      simp only [Matrix.add_apply, Matrix.zero_apply] at hrc
      simp only [Matrix.add_apply, Matrix.neg_apply]
      linear_combination hrc
    have hconj_tr : (D2ᴴ * U θ * E.density).trace.re = wts0.re := by
      have hstar : (D2ᴴ * U θ * E.density).trace = star wts0 := by
        dsimp only [wts0]
        rw [← Matrix.trace_conjTranspose]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          E.density_isDensityMatrix.isHermitian.eq]
        rw [Matrix.trace_mul_comm]
      rw [hstar, Complex.star_def, Complex.conj_re]
    have htr_lhs : ((D2ᴴ * U θ + (U θ)ᴴ * D2) * E.density).trace.re = 2 * wts0.re := by
      rw [add_mul, Matrix.trace_add, Complex.add_re, hconj_tr]; ring
    have htr_rhs : (-(Y v * Y u + Y u * Y v) * E.density).trace.re =
        -2 * (Y u * Y v * E.density).trace.re := by
      rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, add_mul, Matrix.trace_add,
        Complex.add_re, trace_mul_mul_conj_of_isHermitian (hY_herm u) (hY_herm v)
          E.density_isDensityMatrix.isHermitian, Complex.star_def, Complex.conj_re]
      ring
    have htr_eq := congrArg (fun M : Matrix ι ι ℂ ↦ (M * E.density).trace.re) hM_add
    rw [htr_lhs, htr_rhs] at htr_eq; linarith
  -- Expand observableCov (Y u) (Y v) E.density bilinearly into uᵀ F(θ) v
  have hcov : (1 / 2 : ℝ) * ((-2 : ℝ) * (wts0.re + ws0.im * bt_ 0)) =
      observableCov (Y u) (Y v) E.density := by
    rw [observableCov_eq_re_mul_re_of_isHermitian (hY_herm u) (hY_herm v)
      E.density_isDensityMatrix.isHermitian, hws0_im, hwt0_im]
    linarith
  rw [hcov, observableCov_eq_re_sub_of_isHermitian (hY_herm u) (hY_herm v)
    E.density_isDensityMatrix.isHermitian]
  have h1 : (Y u * Y v * E.density).trace =
      ∑ i : κ, ∑ j : κ, ((u i * v j : ℝ) : ℂ) *
        (eqfiGenerator U θ i * eqfiGenerator U θ j * E.density).trace := by
    simp only [Y, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
  have h2 : (Y u * E.density).trace * (Y v * E.density).trace =
      ∑ i : κ, ∑ j : κ, ((u i * v j : ℝ) : ℂ) *
        ((eqfiGenerator U θ i * E.density).trace * (eqfiGenerator U θ j * E.density).trace) := by
    simp only [Y, Matrix.trace_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  have hexp : (Y u * Y v * E.density).trace - (Y u * E.density).trace * (Y v * E.density).trace =
      ∑ i : κ, ∑ j : κ, ((u i * v j : ℝ) : ℂ) *
        ((eqfiGenerator U θ i * eqfiGenerator U θ j * E.density).trace -
          (eqfiGenerator U θ i * E.density).trace * (eqfiGenerator U θ j * E.density).trace) := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, eqfiMatrix, Matrix.of_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_ofReal_mul,
    observableCov_eq_re_sub_of_isHermitian (eqfiGenerator_isHermitian hU (hcoord_diff i))
      (eqfiGenerator_isHermitian hU (hcoord_diff j)) E.density_isDensityMatrix.isHermitian]
  ring

/-- **Theorem 1 (`thm:EQFI`, mixed partial derivative form)**: for any `C²` unitary family `U`
and pure ensemble `E`, `(1/2) ∂_i ∂_j d_E²(E(θ), E(θ + δ))|_{δ=0} = eqfiMatrix U E θ i j`. -/
theorem eqfi_eq_half_mixed_partial [Fintype χ] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : (κ → ℝ) → Matrix ι ι ℂ} (E : PureEnsemble χ ι) (θ : κ → ℝ) (i j : κ)
    (hU : ∀ θ', U θ' ∈ Matrix.unitaryGroup ι ℂ)
    (hU_diff : ∀ r s, ContDiff ℝ 2 (fun θ' ↦ U θ' r s)) :
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
          (fun x ↦ (U (θ + s • Pi.single i 1 + t • Pi.single j 1)).mulVec (E.state x))) 0) 0 =
      eqfiMatrix U E θ i j := by
  rw [half_mixed_partial_ensembleDistSq E θ (Pi.single i 1) (Pi.single j 1) hU hU_diff]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- **Theorem 1 (`thm:EQFI`, directional second derivative form)**: for any `C²` unitary family
`U`, pure ensemble `E`, and tangent direction `v`,
`(1/2) (d²/dt²) d_E²(E(θ), E(θ + t v))|_{t=0} = vᵀ F(θ) v`. -/
theorem eqfi_eq_half_second_deriv [Fintype χ] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : (κ → ℝ) → Matrix ι ι ℂ} (E : PureEnsemble χ ι) (θ v : κ → ℝ)
    (hU : ∀ θ', U θ' ∈ Matrix.unitaryGroup ι ℂ)
    (hU_diff : ∀ r s, ContDiff ℝ 2 (fun θ' ↦ U θ' r s)) :
    (1 / 2 : ℝ) * deriv (deriv (fun t : ℝ ↦
        ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
          (fun x ↦ (U (θ + t • v)).mulVec (E.state x)))) 0 =
      v ⬝ᵥ (eqfiMatrix U E θ).mulVec v := by
  let g : ℝ → ℝ := fun r ↦
    ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
      (fun x ↦ (U (θ + r • v)).mulVec (E.state x))
  have hshift : (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
        (fun x ↦ (U (θ + s • v + t • v)).mulVec (E.state x))) 0) = deriv g := by
    funext s
    have hfun : (fun t : ℝ ↦
        ensembleDistSq E.prob (fun x ↦ (U θ).mulVec (E.state x))
          (fun x ↦ (U (θ + s • v + t • v)).mulVec (E.state x))) =
        fun t ↦ g (s + t) := by
      funext t; simp [g, add_assoc, add_smul]
    rw [hfun, deriv_comp_const_add g s 0, add_zero]
  have hmix := half_mixed_partial_ensembleDistSq E θ v v hU hU_diff
  rwa [hshift] at hmix

/-- **Reduction to Fubini–Study metric** (`ArticleFile_npj.tex:4135`): for a 1-element pure
ensemble `E : PureEnsemble (Fin 1) ι` with `E.state 0 = φ₀`, the E-QFIM `eqfiMatrix U E θ`
coincides with `fubiniStudyMetric (fun θ' ↦ (U θ').mulVec φ₀) θ`. -/
theorem eqfiMatrix_pure_eq_fubiniStudyMetric [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {U : (κ → ℝ) → Matrix ι ι ℂ} (E : PureEnsemble (Fin 1) ι) (θ : κ → ℝ)
    (hU : ∀ θ', U θ' ∈ Matrix.unitaryGroup ι ℂ)
    (hd : ∀ k r s, DifferentiableAt ℝ (fun t : ℝ ↦ U (Function.update θ k t) r s) (θ k)) :
    eqfiMatrix U E θ = fubiniStudyMetric (fun θ' ↦ (U θ').mulVec (E.state 0)) θ := by
  have hp0 : E.prob 0 = 1 := by simpa [Fin.sum_univ_one] using E.sum_prob
  have hdens : E.density = pureDensity (E.state 0) := by simp [PureEnsemble.density_def, hp0]
  have hUU : U θ * (U θ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).1 (hU θ)
  have hdstate : ∀ k : κ,
      (fun r ↦ deriv (fun t : ℝ ↦ ((U (Function.update θ k t)).mulVec (E.state 0)) r) (θ k)) =
      (partialDerivMat U θ k).mulVec (E.state 0) := by
    intro k; ext r
    have hdsum : HasDerivAt
        (fun t : ℝ ↦ ∑ s : ι, U (Function.update θ k t) r s * E.state 0 s)
        (∑ s : ι, partialDerivMat U θ k r s * E.state 0 s) (θ k) :=
      HasDerivAt.fun_sum fun s _ ↦ (hd k r s).hasDerivAt.mul_const (E.state 0 s)
    simpa [Matrix.mulVec, dotProduct] using hdsum.deriv
  ext i j
  simp only [eqfiMatrix, fubiniStudyMetric_apply, Matrix.of_apply, hdstate]
  rw [observableCov_eq_re_sub_of_isHermitian (eqfiGenerator_isHermitian hU (hd i))
    (eqfiGenerator_isHermitian hU (hd j)) E.density_isDensityMatrix.isHermitian, hdens]
  have hGi_l : (partialDerivMat U θ i)ᴴ * U θ = Complex.I • eqfiGenerator U θ i := by
    rw [eqfiGenerator_eq_neg_I_mul hU (hd i), smul_smul,
      show Complex.I * (-Complex.I) = 1 by linear_combination -Complex.I_sq, one_smul]
  have hGj_r : (U θ)ᴴ * partialDerivMat U θ j = (-Complex.I) • eqfiGenerator U θ j := by
    rw [eqfiGenerator, smul_smul,
      show (-Complex.I) * Complex.I = 1 by linear_combination -Complex.I_sq, one_smul]
  have h1 : star ((partialDerivMat U θ i).mulVec (E.state 0)) ⬝ᵥ
      ((partialDerivMat U θ j).mulVec (E.state 0)) =
      (eqfiGenerator U θ i * eqfiGenerator U θ j * pureDensity (E.state 0)).trace := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← trace_mul_pureDensity]
    congr 2
    calc (partialDerivMat U θ i)ᴴ * partialDerivMat U θ j
        = ((partialDerivMat U θ i)ᴴ * U θ) * ((U θ)ᴴ * partialDerivMat U θ j) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U θ), hUU, one_mul]
      _ = (Complex.I • eqfiGenerator U θ i) * ((-Complex.I) • eqfiGenerator U θ j) := by
            rw [hGi_l, hGj_r]
      _ = eqfiGenerator U θ i * eqfiGenerator U θ j := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              show Complex.I * (-Complex.I) = 1 by linear_combination -Complex.I_sq, one_smul]
  have h2 : star ((partialDerivMat U θ i).mulVec (E.state 0)) ⬝ᵥ ((U θ).mulVec (E.state 0)) =
      Complex.I * (eqfiGenerator U θ i * pureDensity (E.state 0)).trace := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hGi_l,
      ← trace_mul_pureDensity, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h3 : star ((U θ).mulVec (E.state 0)) ⬝ᵥ ((partialDerivMat U θ j).mulVec (E.state 0)) =
      (-Complex.I) * (eqfiGenerator U θ j * pureDensity (E.state 0)).trace := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hGj_r,
      ← trace_mul_pureDensity, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h1, h2, h3]
  congr 1
  linear_combination
    -((eqfiGenerator U θ i * pureDensity (E.state 0)).trace *
      (eqfiGenerator U θ j * pureDensity (E.state 0)).trace) * Complex.I_sq

end Theorem1EQFI

/-! ### 4. Lemma 1: E-QFIM for layered parameterized quantum circuits (`lem:QNN_EQFI`) -/

section Lemma1PQCEQFI

private lemma contDiff_singleQubitRot_apply {d L : ℕ} (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin L × Fin d) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun θ : Fin L × Fin d → ℝ ↦ singleQubitRot σ (θ k) i j) := by
  have hcoord : ContDiff ℝ ⊤ (fun θ : Fin L × Fin d → ℝ ↦ θ k / 2) :=
    (contDiff_apply ℝ (fun _ : Fin L × Fin d ↦ ℝ) k).div_const 2
  have hcos : ContDiff ℝ ⊤ (fun θ : Fin L × Fin d → ℝ ↦ (Real.cos (θ k / 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hcoord)
  have hsin : ContDiff ℝ ⊤ (fun θ : Fin L × Fin d → ℝ ↦ (Real.sin (θ k / 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hcoord)
  have hfun : (fun θ : Fin L × Fin d → ℝ ↦ singleQubitRot σ (θ k) i j) =
      fun θ ↦ (Real.cos (θ k / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j -
        (Complex.I * (Real.sin (θ k / 2) : ℂ)) * σ i j := by
    funext θ; simp [singleQubitRot_eq]
  rw [hfun]
  exact (hcos.mul contDiff_const).sub ((contDiff_const.mul hsin).mul contDiff_const)

private lemma contDiff_layerUnitary_apply {d L : ℕ} (C : LayeredPQC d L) (a : Fin L)
    (x y : QubitIdx d) :
    ContDiff ℝ ⊤ (fun θ ↦ C.layerUnitary a θ x y) := by
  have hparam : ∀ z : QubitIdx d, ContDiff ℝ ⊤ (fun θ ↦ C.paramLayer a θ z y) := fun z ↦ by
    simpa [paramLayer_eq, tensorQubitOps_apply] using
      contDiff_prod fun p (_ : p ∈ Finset.univ) ↦
        contDiff_singleQubitRot_apply (pauliMat (C.pauli a p)) (a, p) (z p) (y p)
  have hfun : (fun θ ↦ C.layerUnitary a θ x y) =
      fun θ ↦ ∑ z : QubitIdx d, (C.fixedGate a : Matrix (QubitIdx d) (QubitIdx d) ℂ) x z *
        C.paramLayer a θ z y := by
    funext θ; simp [layerUnitary_eq, Matrix.mul_apply]
  rw [hfun]
  exact ContDiff.sum fun z _ ↦ contDiff_const.mul (hparam z)

private lemma contDiff_layerProd_apply {d L : ℕ} (C : LayeredPQC d L) (lo hi : ℕ) :
    ∀ x y : QubitIdx d, ContDiff ℝ ⊤ (fun θ ↦ C.layerProd θ lo hi x y) := by
  induction hi with
  | zero =>
    intro x y
    simpa [layerProd_zero_eq] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : Fin L × Fin d → ℝ ↦ (1 : Matrix _ _ ℂ) x y))
  | succ k ih =>
    intro x y
    by_cases hlo : lo ≤ k
    · by_cases hk : k < L
      · have hfun : (fun θ ↦ C.layerProd θ lo (k + 1) x y) =
            fun θ ↦ ∑ z : QubitIdx d, C.layerUnitary ⟨k, hk⟩ θ x z * C.layerProd θ lo k z y := by
          funext θ; rw [C.layerProd_succ θ hlo hk, Matrix.mul_apply]
        rw [hfun]
        exact ContDiff.sum fun z _ ↦ (contDiff_layerUnitary_apply C ⟨k, hk⟩ x z).mul (ih z y)
      · have hfun : (fun θ ↦ C.layerProd θ lo (k + 1) x y) = fun θ ↦ C.layerProd θ lo k x y := by
          funext θ; simp [layerProd_succ_eq, hlo, hk]
        rw [hfun]; exact ih x y
    · have hfun : (fun θ ↦ C.layerProd θ lo (k + 1) x y) = fun _ ↦ (1 : Matrix _ _ ℂ) x y := by
        funext θ; simp [layerProd_succ_eq, hlo]
      rw [hfun]; exact contDiff_const

/-- Every entry of a layered PQC unitary `θ ↦ C.unitary θ x y` is smooth (`ContDiff ℝ ⊤`), and in
particular `C²`. -/
theorem LayeredPQC.unitary_contDiff {d L : ℕ} (C : LayeredPQC d L) (x y : QubitIdx d) :
    ContDiff ℝ ⊤ (fun θ ↦ C.unitary θ x y) :=
  contDiff_layerProd_apply C 0 L x y

/-- **Lemma 1 (generator identification)**: the explicit PQC generator `C.generator θ k` coincides
with the E-QFIM generator `eqfiGenerator C.unitary θ k` (Supplementary Note 6). -/
theorem LayeredPQC.generator_eq_eqfiGenerator {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (k : Fin L × Fin d) :
    C.generator θ k = eqfiGenerator C.unitary θ k := by
  rcases k with ⟨a, p⟩
  rw [eqfiGenerator, C.pqc_partialDeriv θ a p]
  have hsplit : C.unitary θ = C.layerProd θ a.1 L * C.layerProd θ 0 a.1 :=
    (C.layerProd_mul_layerProd θ (Nat.zero_le a.1) (le_of_lt a.2)).symm
  have hW : (C.layerProd θ a.1 L)ᴴ * C.layerProd θ a.1 L = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').1 (C.layerProd_mem_unitaryGroup θ a.1 L)
  have hcoeff : Complex.I * (-(Complex.I / 2 : ℂ)) = (1 / 2 : ℂ) := by
    linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  rw [hsplit, Matrix.conjTranspose_mul, Matrix.mul_smul, smul_smul, hcoeff]
  calc C.generator θ (a, p)
      = (1 / 2 : ℂ) • ((C.layerProd θ 0 a.1)ᴴ * C.sigmaOp a p * C.layerProd θ 0 a.1) := by
          simp only [generator_eq, Matrix.mul_smul, Matrix.smul_mul]
    _ = (1 / 2 : ℂ) • ((C.layerProd θ 0 a.1)ᴴ * ((C.layerProd θ a.1 L)ᴴ * C.layerProd θ a.1 L) *
          C.sigmaOp a p * C.layerProd θ 0 a.1) := by
          rw [hW, mul_one]
    _ = (1 / 2 : ℂ) • ((C.layerProd θ 0 a.1)ᴴ * (C.layerProd θ a.1 L)ᴴ *
          (C.layerProd θ a.1 L * C.sigmaOp a p * C.layerProd θ 0 a.1)) := by
          simp only [Matrix.mul_assoc]

/-- **Lemma 1 (`lem:QNN_EQFI`)**: entry `(k, l)` of the PQC E-QFIM equals the observable
covariance `Cov(Υ_k, Υ_l)_ρ` of the explicit PQC generators `C.generator`. -/
theorem LayeredPQC.eqfiMatrix_apply {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (θ : Fin L × Fin d → ℝ) (k l : Fin L × Fin d) :
    eqfiMatrix C.unitary E θ k l = observableCov (C.generator θ k) (C.generator θ l) E.density := by
  simp [eqfiMatrix_def C.unitary E θ, C.generator_eq_eqfiGenerator]

/-- **Diagonal E-QFIM formula (`eq:2x2_EQFI`)**: for every PQC parameter coordinate `k`,
`F_{(k,k)}(θ) = 1/4 - (Re Tr(Υ_k ρ))²`. -/
theorem LayeredPQC.eqfiMatrix_diag {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (θ : Fin L × Fin d → ℝ) (k : Fin L × Fin d) :
    eqfiMatrix C.unitary E θ k k = 1 / 4 - ((C.generator θ k * E.density).trace.re) ^ 2 := by
  rw [C.eqfiMatrix_apply]
  exact observableCov_self_of_sq_eq_quarter (C.generator_isHermitian θ k)
    (C.generator_mul_self θ k) E.density_isDensityMatrix

/-- Packaged E-QFIM `F(θ)` for a layered PQC `C` and pure ensemble `E`. -/
@[expose]
def pqcEqfi {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (θ : Fin L × Fin d → ℝ) : Matrix (Fin L × Fin d) (Fin L × Fin d) ℝ :=
  eqfiMatrix C.unitary E θ

/-- Definitional unfolding of `pqcEqfi`. -/
lemma pqcEqfi_def {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (θ : Fin L × Fin d → ℝ) :
    pqcEqfi C E θ = eqfiMatrix C.unitary E θ := by rfl

/-- The PQC E-QFIM `pqcEqfi C E θ` is symmetric. -/
lemma pqcEqfi_isSymm {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (θ : Fin L × Fin d → ℝ) :
    (pqcEqfi C E θ).IsSymm :=
  eqfiMatrix_isSymm C.unitary E θ

/-- The PQC E-QFIM `pqcEqfi C E θ` is positive semidefinite. -/
theorem pqcEqfi_posSemidef {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (θ : Fin L × Fin d → ℝ) :
    (pqcEqfi C E θ).PosSemidef := by
  have heq : pqcEqfi C E θ =
      Matrix.of fun k l ↦ observableCov (C.generator θ k) (C.generator θ l) E.density := by
    ext k l; exact C.eqfiMatrix_apply E θ k l
  rw [heq]
  exact posSemidef_observableCov (fun k ↦ C.generator_isHermitian θ k) E.density_isDensityMatrix

end Lemma1PQCEQFI

end Papers.arxiv_2407_13858
