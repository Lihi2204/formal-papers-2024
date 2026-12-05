module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne,
"Dynamical and invariance algebras of the d-dimensional Dunkl-Coulomb problem",
arXiv:2410.07862 (v2; Rep. Math. Phys. 96 (2025) 147-158), https://arxiv.org/abs/2410.07862v2.
Original paper copyright (c) 2024-2025 Christiane Quesne, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_07862/README.md.
-/

public import Papers.arxiv_2410_07862.SchrodingerLRL

/-!
# Quadratic Laplace-Runge-Lenz Casimir Identity

Completion of Section 5 of `arXiv:2410.07862v2` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` under standard Lean axioms: the decomposition
of `ò` (`lrlVectorSq`), the explicit intermediate operator expansions `x(H - E) · x(H - E)` and
`B · x(H - E) + x(H - E) · B` (lines 582–610), the factored form
`(J² + ((d - 1) / 2 + S_μ)²)(-Δ_μ - 2 α r⁻¹) + α²` (lines 614–619), the Schrödinger quadratic
Casimir identity `ò = 2 H (J² + ((d - 1) / 2 + S_μ)²) + α²`, and its
`μ = 0` and `d = 3, μ = 0` specializations.

## Main declarations

- `Papers.arxiv_2410_07862.lrlVectorSq_eq_decomp`:
  `ò = B² + x(H - E)·x(H - E) + (B·x(H - E) + x(H - E)·B)`.
- `Papers.arxiv_2410_07862.sum_coordOp_shiftedH_sq`:
  explicit expansion of `x(H - E) · x(H - E)` (lines 589–594).
- `Papers.arxiv_2410_07862.sum_sturmB_coordOp_shiftedH_anticomm`:
  explicit expansion of `B · x(H - E) + x(H - E) · B` (lines 598–610).
- `Papers.arxiv_2410_07862.lrlVectorSq_eq_factored`:
  factored expansion of `ò` (lines 614–619).
- `Papers.arxiv_2410_07862.lrlVectorSq_eq`:
  quadratic LRL Casimir identity `ò = 2 H (J² + ((d - 1) / 2 + S_μ)²) + α²`.
- `Papers.arxiv_2410_07862.lrlVectorSq_zero_param`,
  `Papers.arxiv_2410_07862.lrlVectorSq_three_zero_param`:
  classical `μ = 0` and `d = 3, μ = 0` specializations.

## Source correspondence

- `arXiv:2410.07862v2` (`Dunkl-Coulomb-d-2---copie.tex`, Section 5, lines 571–625):
  - Lines 582–619: `Papers.arxiv_2410_07862.lrlVectorSq_eq_decomp`,
    `Papers.arxiv_2410_07862.sum_coordOp_shiftedH_sq`,
    `Papers.arxiv_2410_07862.sum_sturmB_coordOp_shiftedH_anticomm`,
    `Papers.arxiv_2410_07862.lrlVectorSq_eq_factored`.
  - `\label{eq:rel-2}` (line 572) and classical `d = 3, μ = 0` limit (line 625):
    `Papers.arxiv_2410_07862.lrlVectorSq_eq`,
    `Papers.arxiv_2410_07862.lrlVectorSq_zero_param`,
    `Papers.arxiv_2410_07862.lrlVectorSq_three_zero_param`.

## Formalization notes

- None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus QuantumInformation

private theorem commutatorOp_dunklAngularSq_coulombHamiltonian {d : ℕ} [NeZero d]
    (μ : Fin d → ℝ) (α : ℝ) :
    commutatorOp (dunklAngularSq μ) (coulombHamiltonian μ α) = 0 := by
  rw [dunklAngularSq_def, commutatorOp_smul_left, commutatorOp_sum_left]
  have hterm : ∀ i j : Fin d, commutatorOp (dunklAngular μ i j ^ 2) (coulombHamiltonian μ α) = 0 :=
    fun i j ↦ by
    rw [commutatorOp_sq_left, commutatorOp_dunklAngular_coulombHamiltonian, mul_zero, zero_mul,
      add_zero]
  simp [commutatorOp_sum_left, hterm]

section QuadraticExpansions

/-- Decomposition `ò = B² + x(H - E)·x(H - E) + (B·x(H - E) + x(H - E)·B)` (line 582,
`d ≥ 1`). -/
theorem lrlVectorSq_eq_decomp {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α E : ℝ) :
    lrlVectorSq μ α = sturmBSq μ E +
      (∑ i : Fin d, (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) ^ 2) +
      ∑ i : Fin d, (sturmB μ E i * (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) +
        (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) * sturmB μ E i) := by
  have hterm : ∀ i : Fin d, lrlVector μ α i ^ 2 = sturmB μ E i ^ 2 +
      (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) ^ 2 +
      (sturmB μ E i * (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) +
        (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) * sturmB μ E i) := fun i ↦ by
    rw [← lrlVector_eq_sturmB_add μ α E i, sq, add_mul, mul_add, mul_add, ← sq, ← sq]; abel
  rw [lrlVectorSq_def, sturmBSq_def, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_add_distrib, Finset.sum_add_distrib]

private theorem radialOp_sq_mul_dunklLaplacian_mul_radialInvOp {d : ℕ} [NeZero d]
    (μ : Fin d → ℝ) :
    radialOp d ^ 2 * dunklLaplacian μ * radialInvOp d =
      radialOp d * dunklLaplacian μ -
        (2 : ℂ) • (radialInvOp d * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) := by
  have h21 : radialOp d ^ 2 * radialInvOp d = radialOp d := by
    rw [sq, mul_assoc, radialOp_mul_radialInvOp d, mul_one]
  have hinv3 : radialOp d ^ 2 * radialInvOp d ^ 3 = radialInvOp d := by
    rw [← radialZPowOp_natCast (d := d) 2, ← radialZPowOp_neg_natCast (d := d) 3,
      ← radialZPowOp_add, show ((2 : ℕ) : ℤ) + -((3 : ℕ) : ℤ) = -1 by norm_num,
      radialZPowOp_neg_one]
  rw [mul_assoc (radialOp d ^ 2), mul_eq_swap_add_commutatorOp (dunklLaplacian μ),
    commutatorOp_dunklLaplacian_radialInvOp, mul_add, ← mul_assoc (radialOp d ^ 2), h21,
    mul_smul_comm, ← mul_assoc (radialOp d ^ 2), hinv3, neg_smul]
  abel

private theorem linear_sq_expand {d : ℕ} (α E : ℝ)
    (R2 EOp S Δ Rinv R : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ))
    (hCR : R2 * Rinv = R) (hRR : R * Rinv = 1)
    (hMid : ((2 : ℂ)⁻¹) • (R2 * Δ * Rinv) + EOp * Rinv + ((2 : ℂ)⁻¹) • (R * Δ) =
      (R2 * Δ + (2 : ℂ) • EOp + (((d : ℂ) - 1) / 2) • 1 + S) * Rinv) :
    (-((2 : ℂ)⁻¹) • (R2 * Δ) - EOp - (α : ℂ) • R - (E : ℂ) • R2) *
        (-((2 : ℂ)⁻¹) • Δ - (α : ℂ) • Rinv - (E : ℂ) • 1) =
      ((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) + ((2 : ℂ)⁻¹) • (EOp * Δ) +
        (R2 * Δ + (2 : ℂ) • EOp + (((d : ℂ) - 1) / 2) • 1 + S) * ((α : ℂ) • Rinv) +
        ((α ^ 2 : ℝ) : ℂ) • 1 + (E : ℂ) • (R2 * Δ + EOp + (2 * (α : ℂ)) • R) +
        ((E ^ 2 : ℝ) : ℂ) • R2 := by
  have h1 := congrArg ((α : ℂ) • ·) hMid
  simp only [smul_add, smul_smul] at h1
  rw [show (α : ℂ) * (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (α : ℂ) by ring] at h1
  rw [sub_mul, sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub,
    mul_sub]
  simp only [neg_mul, Algebra.smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, hCR, hRR]
  rw [mul_assoc R2 Δ Δ, ← sq Δ,
    show -((2 : ℂ)⁻¹ * -((2 : ℂ)⁻¹)) = (4 : ℂ)⁻¹ by norm_num,
    show (α : ℂ) * -((2 : ℂ)⁻¹) = -((2 : ℂ)⁻¹ * (α : ℂ)) by ring,
    show (E : ℂ) * -((2 : ℂ)⁻¹) = -((2 : ℂ)⁻¹ * (E : ℂ)) by ring,
    show (α : ℂ) * (α : ℂ) = ((α ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (E : ℂ) * (E : ℂ) = ((E ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (E : ℂ) * (α : ℂ) = (α : ℂ) * (E : ℂ) by ring]
  rw [← h1]
  have h2α : (2 * (α : ℂ)) • R = (α : ℂ) • R + (α : ℂ) • R := by
    rw [show 2 * (α : ℂ) = (α : ℂ) + (α : ℂ) by ring, add_smul]
  have hEΔ : (E : ℂ) • (R2 * Δ) =
      ((2 : ℂ)⁻¹ * (E : ℂ)) • (R2 * Δ) + ((2 : ℂ)⁻¹ * (E : ℂ)) • (R2 * Δ) := by
    rw [← add_smul]; congr 1; ring
  simp only [smul_add, neg_smul]
  rw [h2α, hEΔ]
  simp only [smul_add, smul_smul, show (E : ℂ) * (α : ℂ) = (α : ℂ) * (E : ℂ) by ring, mul_assoc]
  abel

/-- Expansion of `x(H - E) · x(H - E)` (lines 589–594 of `arXiv:2410.07862v2`, `d ≥ 1`). -/
theorem sum_coordOp_shiftedH_sq {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α E : ℝ) :
    (∑ i : Fin d, (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) ^ 2) =
      ((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) +
        ((2 : ℂ)⁻¹) • (dunklEuler μ * dunklLaplacian μ) +
        (radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • dunklEuler μ +
          (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * ((α : ℂ) • radialInvOp d) +
        ((α ^ 2 : ℝ) : ℂ) • 1 +
        (E : ℂ) • (radialOp d ^ 2 * dunklLaplacian μ + dunklEuler μ +
          (2 * (α : ℂ)) • radialOp d) +
        ((E ^ 2 : ℝ) : ℂ) • radialOp d ^ 2 := by
  set H' : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    coulombHamiltonian μ α - (E : ℂ) • 1
  have hXH : ∀ i : Fin d, H' * coordOp d i = coordOp d i * H' - dunklOp μ i := fun i ↦ by
    dsimp only [H']
    rw [sub_mul, mul_sub, mul_eq_swap_add_commutatorOp (coulombHamiltonian μ α),
      commutatorOp_skew, commutatorOp_coordOp_coulombHamiltonian, Algebra.smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]; abel
  have hsumL : (∑ i : Fin d, coordOp d i * H' * coordOp d i) =
      -((2 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ) - dunklEuler μ -
        (α : ℂ) • radialOp d - (E : ℂ) • radialOp d ^ 2 := by
    have hterm : ∀ i : Fin d, coordOp d i * H' * coordOp d i =
        coordOp d i ^ 2 * H' - coordOp d i * dunklOp μ i := fun i ↦ by
      rw [mul_assoc (coordOp d i), hXH i, mul_sub, ← mul_assoc, ← sq]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_coordOp_sq_eq_radialOp_sq, ← dunklEuler_def]
    dsimp only [H']
    rw [coulombHamiltonian_def, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      mul_one, sq (radialOp d), mul_assoc (radialOp d) (radialOp d) (radialInvOp d),
      radialOp_mul_radialInvOp, mul_one, ← sq (radialOp d)]; abel
  have hα_mid : ((2 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ * radialInvOp d) +
      dunklEuler μ * radialInvOp d + ((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ) =
      (radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • dunklEuler μ +
        (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * radialInvOp d := by
    have hEr : dunklEuler μ * radialInvOp d = radialInvOp d * (dunklEuler μ - 1) := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklEuler_radialInvOp, mul_sub, mul_one]; abel
    have hSr : reflSum μ * radialInvOp d = radialInvOp d * reflSum μ := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_reflSum_radialInvOp, add_zero]
    have hΔ2 : ((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ) +
        ((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ) = radialOp d * dunklLaplacian μ := by
      rw [← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
    have hc_eq : -radialInvOp d + -((((d : ℂ) - 3) / 2) • radialInvOp d) =
        -(((d : ℂ) - 3) • radialInvOp d) - (2 : ℂ) • radialInvOp d +
          (((d : ℂ) - 1) / 2) • radialInvOp d := by
      rw [← one_smul ℂ (radialInvOp d)]
      simp only [← neg_smul, ← add_smul, ← sub_smul, smul_smul]
      congr 1; ring
    rw [add_mul, add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      radialOp_sq_mul_dunklLaplacian_mul_radialInvOp, hEr, hSr, smul_sub, smul_smul,
      show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]
    simp only [mul_add, mul_sub, mul_one, one_mul, smul_add, smul_sub, mul_smul_comm, smul_smul]
    rw [show (2 : ℂ) * (((d : ℂ) - 3) / 2) = (d : ℂ) - 3 by ring]
    have hR : ((2 : ℂ) • (radialInvOp d * dunklEuler μ)) =
        radialInvOp d * dunklEuler μ + radialInvOp d * dunklEuler μ := two_smul ℂ _
    have hS : ((2 : ℂ) • (radialInvOp d * reflSum μ)) =
        radialInvOp d * reflSum μ + radialInvOp d * reflSum μ := two_smul ℂ _
    calc ((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ) -
          (radialInvOp d * dunklEuler μ + (((d : ℂ) - 3) / 2) • radialInvOp d +
            radialInvOp d * reflSum μ) +
          (radialInvOp d * dunklEuler μ - radialInvOp d) +
          ((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ)
        = (((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ) +
            ((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ)) +
            ((-radialInvOp d + -((((d : ℂ) - 3) / 2) • radialInvOp d)) -
              radialInvOp d * reflSum μ) := by abel
      _ = radialOp d * dunklLaplacian μ +
            (-(((d : ℂ) - 3) • radialInvOp d) - (2 : ℂ) • radialInvOp d +
              (((d : ℂ) - 1) / 2) • radialInvOp d - radialInvOp d * reflSum μ) := by
          rw [hΔ2, hc_eq]
      _ = radialOp d * dunklLaplacian μ -
            ((2 : ℂ) • (radialInvOp d * dunklEuler μ) + ((d : ℂ) - 3) • radialInvOp d +
              (2 : ℂ) • (radialInvOp d * reflSum μ)) +
            ((2 : ℂ) • (radialInvOp d * dunklEuler μ) - (2 : ℂ) • radialInvOp d) +
            (((d : ℂ) - 1) / 2) • radialInvOp d + radialInvOp d * reflSum μ := by
          rw [hR, hS]; abel
  have hCR : radialOp d ^ 2 * radialInvOp d = radialOp d := by
    rw [sq, mul_assoc, radialOp_mul_radialInvOp, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [sq, ← mul_assoc (coordOp d i * H') (coordOp d i) H'],
    ← Finset.sum_mul, hsumL]
  dsimp only [H']
  rw [coulombHamiltonian_def]
  exact linear_sq_expand α E (radialOp d ^ 2) (dunklEuler μ) (reflSum μ) (dunklLaplacian μ)
    (radialInvOp d) (radialOp d) hCR (radialOp_mul_radialInvOp d) hα_mid

private theorem linear_anticomm_expand {d : ℕ} (α E : ℝ)
    (R2 M Δ Rinv R : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) (hCR : R2 * Rinv = R) :
    (-(R2 * Δ) + (2 : ℂ) • M + (2 * (E : ℂ)) • R2) *
        (-((2 : ℂ)⁻¹) • Δ - (α : ℂ) • Rinv - (E : ℂ) • 1) =
      ((2 : ℂ)⁻¹) • (R2 * Δ ^ 2) - M * Δ + (R2 * Δ - (2 : ℂ) • M) * ((α : ℂ) • Rinv) +
        (E : ℂ) • (-(2 : ℂ) • M - (2 * (α : ℂ)) • R) - (2 * ((E ^ 2 : ℝ) : ℂ)) • R2 := by
  have hc1 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  have hc2 : (2 : ℂ)⁻¹ * (2 * (E : ℂ)) = (E : ℂ) := by ring
  have hc3 : (α : ℂ) * (2 * (E : ℂ)) = (E : ℂ) * (2 * (α : ℂ)) := by ring
  have hc4 : (E : ℂ) * (2 * (E : ℂ)) = 2 * ((E ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hc5 : (α : ℂ) * 2 = 2 * (α : ℂ) := by ring
  have hc6 : (E : ℂ) * 2 = 2 * (E : ℂ) := by ring
  rw [add_mul, add_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
  simp only [neg_mul, mul_neg, Algebra.smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, hCR,
    sub_mul, smul_sub, smul_neg, neg_smul, neg_neg]
  rw [mul_assoc R2 Δ Δ, ← sq Δ, hc1, one_smul, hc2, hc3, hc4, hc5, hc6]
  abel

/-- Expansion of `B · x(H - E) + x(H - E) · B` (lines 598–610 of `arXiv:2410.07862v2`,
`d ≥ 1`). -/
theorem sum_sturmB_coordOp_shiftedH_anticomm {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α E : ℝ) :
    (∑ i : Fin d, (sturmB μ E i * (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) +
        (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) * sturmB μ E i)) =
      ((2 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) -
        (dunklEuler μ ^ 2 + ((2 : ℂ) • dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) *
          ((((d : ℂ) - 1) / 2) • 1 + reflSum μ)) * dunklLaplacian μ +
        (radialOp d ^ 2 * dunklLaplacian μ - (2 : ℂ) • (dunklEuler μ ^ 2 +
          ((2 : ℂ) • dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) *
          ((((d : ℂ) - 1) / 2) • 1 + reflSum μ))) * ((α : ℂ) • radialInvOp d) +
        (E : ℂ) • (-(2 : ℂ) • (dunklEuler μ ^ 2 +
          ((2 : ℂ) • dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) *
          ((((d : ℂ) - 1) / 2) • 1 + reflSum μ)) - (2 * (α : ℂ)) • radialOp d) -
        (2 * ((E ^ 2 : ℝ) : ℂ)) • radialOp d ^ 2 := by
  set H' : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    coulombHamiltonian μ α - (E : ℂ) • 1
  set H1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ
  set K0 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (((d : ℂ) - 1) / 2) • 1 + reflSum μ
  set M : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ ^ 2 + ((2 : ℂ) • dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) * K0
  have hHB : ∀ i : Fin d, H' * sturmB μ E i = (sturmB μ E i + dunklOp μ i) * H' := fun i ↦ by
    have hcomm := commutatorOp_sturmB_coulombHamiltonian_eq μ α E i
    dsimp only [H']
    rw [sub_mul, mul_eq_swap_add_commutatorOp (coulombHamiltonian μ α), commutatorOp_skew,
      hcomm, neg_neg, add_mul, mul_sub, mul_sub]
    simp only [Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  have hX_H1 : ∀ i : Fin d, coordOp d i * H1 = (H1 - 1) * coordOp d i := fun i ↦ by
    have h := commutatorOp_dunklEuler_add_reflSum_coordOp μ i
    rw [commutatorOp_eq_mul_sub_mul] at h
    have heq : coordOp d i * (dunklEuler μ + reflSum μ) =
        (dunklEuler μ + reflSum μ) * coordOp d i - coordOp d i := by
      calc coordOp d i * (dunklEuler μ + reflSum μ)
          = (dunklEuler μ + reflSum μ) * coordOp d i -
              ((dunklEuler μ + reflSum μ) * coordOp d i -
                coordOp d i * (dunklEuler μ + reflSum μ)) := by abel
        _ = (dunklEuler μ + reflSum μ) * coordOp d i - coordOp d i := by rw [h]
    dsimp only [H1]
    calc coordOp d i * (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ)
        = coordOp d i * (dunklEuler μ + reflSum μ) + (((d : ℂ) - 1) / 2) • coordOp d i := by
          rw [add_right_comm (dunklEuler μ), mul_add, mul_smul_comm, mul_one]
      _ = (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ - 1) * coordOp d i := by
          rw [heq, sub_mul, add_mul, add_mul, add_mul, one_mul, Algebra.smul_mul_assoc,
            one_mul]; abel
  have hsum_XD : ∑ i : Fin d, coordOp d i * dunklOp μ i = dunklEuler μ := by
    rw [← dunklEuler_def]
  have hsum_DX : ∑ i : Fin d, dunklOp μ i * coordOp d i =
      dunklEuler μ + (d : ℂ) • 1 + (2 : ℂ) • reflSum μ := by
    simp only [dunklOp_mul_coordOp, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← dunklEuler_def]
    simp only [two_smul, add_assoc]
    congr 2
    rw [reflSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← two_mul]
  have hpoly : H1 * (dunklEuler μ + (d : ℂ) • 1 + (2 : ℂ) • reflSum μ) +
      H1 * dunklEuler μ = (2 : ℂ) • M + dunklEuler μ := by
    have hK0 : H1 = dunklEuler μ + K0 := add_assoc _ _ _
    have hK0_comm : K0 * dunklEuler μ = dunklEuler μ * K0 := by
      dsimp only [K0]
      rw [add_mul, mul_add, Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        reflSum_mul_dunklEuler]
    have h2K0 : (dunklEuler μ + (d : ℂ) • 1 + (2 : ℂ) • reflSum μ) =
        dunklEuler μ + (2 : ℂ) • K0 + 1 := by
      dsimp only [K0]
      rw [smul_add, smul_smul, show (2 : ℂ) * (((d : ℂ) - 1) / 2) = (d : ℂ) - 1 by ring,
        sub_smul, one_smul]; abel
    have hhalf : ((2 : ℂ) • dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) =
        (2 : ℂ) • dunklEuler μ + K0 +
          ((2 : ℂ)⁻¹) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) := by
      dsimp only [K0]
      rw [← add_assoc, add_right_comm ((2 : ℂ) • dunklEuler μ),
        show ((d : ℂ) / 2) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) =
          (((d : ℂ) - 1) / 2) • 1 + ((2 : ℂ)⁻¹) • 1 by
          rw [← add_smul]; congr 1; ring]
      abel
    dsimp only [M]
    rw [hK0, h2K0, hhalf]
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, mul_smul_comm,
      hK0_comm, ← sq, smul_add]
    rw [smul_smul (2 : ℂ) (2 : ℂ)⁻¹ K0, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
    simp only [two_smul]
    abel
  have hsum_left : (∑ i : Fin d, (sturmB μ E i * coordOp d i + coordOp d i * sturmB μ E i +
      coordOp d i * dunklOp μ i)) = -(radialOp d ^ 2 * dunklLaplacian μ) +
      (2 : ℂ) • M + (2 * (E : ℂ)) • radialOp d ^ 2 := by
    have hBsplit : ∀ i : Fin d, sturmB μ E i =
        -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) + H1 * dunklOp μ i +
          (E : ℂ) • coordOp d i := fun i ↦ by
      rw [sturmB_eq_right_dunklOp, smul_add, smul_add, smul_neg, ← neg_smul, smul_smul,
        show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul, smul_smul,
        show (2 : ℂ)⁻¹ * (2 * (E : ℂ)) = (E : ℂ) by ring]
    have hXΔX : ∑ i : Fin d, coordOp d i * dunklLaplacian μ * coordOp d i =
        radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • dunklEuler μ := by
      have ht : ∀ i : Fin d, coordOp d i * dunklLaplacian μ * coordOp d i =
          coordOp d i ^ 2 * dunklLaplacian μ + (2 : ℂ) • (coordOp d i * dunklOp μ i) := fun i ↦ by
        have h := commutatorOp_dunklLaplacian_coordOp μ i
        rw [commutatorOp_eq_mul_sub_mul] at h
        rw [mul_assoc, eq_add_of_sub_eq' h, mul_add, mul_smul_comm, ← mul_assoc, ← sq]
      rw [Finset.sum_congr rfl fun i _ ↦ ht i, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_coordOp_sq_eq_radialOp_sq, ← Finset.smul_sum, hsum_XD]
    have hterm : ∀ i : Fin d, sturmB μ E i * coordOp d i + coordOp d i * sturmB μ E i +
        coordOp d i * dunklOp μ i =
        -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ * coordOp d i +
          coordOp d i ^ 2 * dunklLaplacian μ) +
          (H1 * (dunklOp μ i * coordOp d i) + H1 * (coordOp d i * dunklOp μ i)) +
          (2 * (E : ℂ)) • coordOp d i ^ 2 := fun i ↦ by
      rw [hBsplit i]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, mul_smul_comm]
      rw [← mul_assoc (coordOp d i) H1 (dunklOp μ i), hX_H1 i, mul_assoc (H1 - 1),
        ← mul_assoc (coordOp d i) (coordOp d i), ← sq, ← mul_assoc H1,
        sub_mul (H1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) 1, one_mul,
        show (2 * (E : ℂ)) • coordOp d i ^ 2 =
          (E : ℂ) • coordOp d i ^ 2 + (E : ℂ) • coordOp d i ^ 2 by rw [← add_smul]; congr 1; ring]
      simp only [smul_add]; abel
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, Finset.sum_add_distrib, hXΔX, ← Finset.sum_mul,
      sum_coordOp_sq_eq_radialOp_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_DX, hsum_XD, hpoly, ← Finset.smul_sum, sum_coordOp_sq_eq_radialOp_sq]
    have h2r : radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • dunklEuler μ +
        radialOp d ^ 2 * dunklLaplacian μ =
        (2 : ℂ) • (radialOp d ^ 2 * dunklLaplacian μ) + (2 : ℂ) • dunklEuler μ := by
      rw [two_smul ℂ (radialOp d ^ 2 * dunklLaplacian μ)]; abel
    rw [h2r, smul_add, smul_smul, smul_smul, show -((2 : ℂ)⁻¹) * 2 = -1 by norm_num]
    simp only [neg_one_smul]; abel
  have hCR : radialOp d ^ 2 * radialInvOp d = radialOp d := by
    rw [sq, mul_assoc, radialOp_mul_radialInvOp, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_assoc (coordOp d i) H' (sturmB μ E i), hHB i,
        ← mul_assoc (coordOp d i) (sturmB μ E i + dunklOp μ i) H', mul_add (coordOp d i),
        add_mul (coordOp d i * sturmB μ E i), ← mul_assoc (sturmB μ E i), ← add_mul, ← add_mul,
        ← add_assoc (sturmB μ E i * coordOp d i)],
    ← Finset.sum_mul, hsum_left]
  dsimp only [H']
  rw [coulombHamiltonian_def]
  exact linear_anticomm_expand α E (radialOp d ^ 2) M (dunklLaplacian μ) (radialInvOp d)
    (radialOp d) hCR

/-- Factored quadratic expansion of `ò` (lines 614–619 of `arXiv:2410.07862v2`, `d ≥ 1`). -/
theorem lrlVectorSq_eq_factored {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ) :
    lrlVectorSq μ α =
      (-(radialOp d ^ 2 * dunklLaplacian μ) + dunklEuler μ ^ 2 +
        dunklEuler μ * (((d : ℂ) - 2) • 1 + (2 : ℂ) • reflSum μ) +
        ((((d : ℂ) - 1) / 2) • 1 + reflSum μ) ^ 2) *
        (-dunklLaplacian μ - (2 * (α : ℂ)) • radialInvOp d) +
      ((α ^ 2 : ℝ) : ℂ) • 1 := by
  set K0 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (((d : ℂ) - 1) / 2) • 1 + reflSum μ
  set C : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ ^ 2 + dunklEuler μ * (((d : ℂ) - 2) • 1 + (2 : ℂ) • reflSum μ) + K0 ^ 2
  set M : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ ^ 2 + ((2 : ℂ) • dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) * K0
  have hK0_comm : K0 * dunklEuler μ = dunklEuler μ * K0 := by
    dsimp only [K0]
    rw [add_mul, mul_add, Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      reflSum_mul_dunklEuler]
  have hM_eq : M = C + dunklEuler μ + ((2 : ℂ)⁻¹) • K0 := by
    have hc1 : ((d : ℂ) - 2) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) +
        (2 : ℂ) • reflSum μ = (2 : ℂ) • K0 - 1 := by
      dsimp only [K0]
      rw [smul_add, smul_smul, show (2 : ℂ) * (((d : ℂ) - 1) / 2) = (d : ℂ) - 1 by ring,
        show (d : ℂ) - 2 = ((d : ℂ) - 1) - 1 by ring, sub_smul, one_smul]; abel
    have hc2 : (2 : ℂ) • dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ =
        (2 : ℂ) • dunklEuler μ + K0 + ((2 : ℂ)⁻¹) • 1 := by
      dsimp only [K0]
      rw [← add_assoc, add_right_comm ((2 : ℂ) • dunklEuler μ),
        show ((d : ℂ) / 2) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) =
          (((d : ℂ) - 1) / 2) • 1 + ((2 : ℂ)⁻¹) • 1 by
          rw [← add_smul]; congr 1; ring]
      abel
    dsimp only [M, C]
    rw [hc1, hc2]
    simp only [mul_sub, add_mul, mul_one, one_mul, Algebra.smul_mul_assoc, mul_smul_comm, ← sq]
    abel
  have hB0 : sturmBSq μ 0 = ((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) +
      ((2 : ℂ)⁻¹) • (dunklEuler μ * dunklLaplacian μ) + ((2 : ℂ)⁻¹) • (K0 * dunklLaplacian μ) := by
    rw [sturmBSq_eq_expanded_of_neZero μ 0]
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0)]
    rw [← reflSum_mul_dunklLaplacian]
    simp only [add_mul, smul_add, Algebra.smul_mul_assoc, smul_smul, one_mul]
    rw [show (4 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ by norm_num]
    have hK0Δ : ((4 : ℂ)⁻¹ * ((d : ℂ) - 1)) • dunklLaplacian μ +
        ((2 : ℂ)⁻¹) • (reflSum μ * dunklLaplacian μ) =
        ((2 : ℂ)⁻¹) • (K0 * dunklLaplacian μ) := by
      dsimp only [K0]
      rw [add_mul, Algebra.smul_mul_assoc, smul_add, smul_smul]
      congr 2; ring
    rw [add_assoc ((4 : ℂ)⁻¹ • (radialOp d ^ 2 * dunklLaplacian μ ^ 2)),
      add_assoc ((2 : ℂ)⁻¹ • (dunklEuler μ * dunklLaplacian μ)), hK0Δ, ← add_assoc]
  have hcomb : ∀ R2 Δ Ainv : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      (((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) + ((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) + ((2 : ℂ)⁻¹) • (K0 * Δ)) +
        (((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) + ((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) +
          (R2 * Δ + (2 : ℂ) • dunklEuler μ + K0) * Ainv + ((α ^ 2 : ℝ) : ℂ) • 1) +
        (((2 : ℂ)⁻¹) • (R2 * Δ ^ 2) - M * Δ + (R2 * Δ - (2 : ℂ) • M) * Ainv) =
      (-(R2 * Δ) + C) * (-Δ - (2 : ℂ) • Ainv) + ((α ^ 2 : ℝ) : ℂ) • 1 := fun R2 Δ Ainv ↦ by
    rw [hM_eq, add_mul (C + dunklEuler μ), add_mul C (dunklEuler μ), Algebra.smul_mul_assoc]
    have h4 : ((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) + ((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) +
        ((2 : ℂ)⁻¹) • (R2 * Δ ^ 2) = R2 * Δ ^ 2 := by
      rw [← add_smul, ← add_smul, show (4 : ℂ)⁻¹ + (4 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num,
        one_smul]
    have hE2 : ((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) + ((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) =
        dunklEuler μ * Δ := by
      rw [← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
    have hK2 : (2 : ℂ) • (((2 : ℂ)⁻¹) • K0) = K0 := by
      rw [smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
    rw [smul_add, smul_add, hK2]
    have hLHS : (((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) + ((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) +
          ((2 : ℂ)⁻¹) • (K0 * Δ)) +
        (((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) + ((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) +
          (R2 * Δ + (2 : ℂ) • dunklEuler μ + K0) * Ainv + ((α ^ 2 : ℝ) : ℂ) • 1) +
        (((2 : ℂ)⁻¹) • (R2 * Δ ^ 2) - (C * Δ + dunklEuler μ * Δ + ((2 : ℂ)⁻¹) • (K0 * Δ)) +
          (R2 * Δ - ((2 : ℂ) • C + (2 : ℂ) • dunklEuler μ + K0)) * Ainv) =
        (((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) + ((4 : ℂ)⁻¹) • (R2 * Δ ^ 2) +
          ((2 : ℂ)⁻¹) • (R2 * Δ ^ 2)) +
        (((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) + ((2 : ℂ)⁻¹) • (dunklEuler μ * Δ) -
          dunklEuler μ * Δ) - C * Δ +
        (R2 * Δ * Ainv + R2 * Δ * Ainv) - (C * Ainv + C * Ainv) + ((α ^ 2 : ℝ) : ℂ) • 1 := by
      simp only [add_mul, sub_mul, two_smul ℂ]; abel
    rw [hLHS, h4, hE2, sub_self, add_zero]
    simp only [add_mul, mul_add, mul_sub, neg_mul, mul_neg, two_smul ℂ]
    rw [mul_assoc R2 Δ Δ, ← sq Δ]
    abel
  rw [lrlVectorSq_eq_decomp μ α 0, hB0, sum_coordOp_shiftedH_sq μ α 0,
    sum_sturmB_coordOp_shiftedH_anticomm μ α 0]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, zero_pow (by decide : 2 ≠ 0), sub_zero,
    add_zero]
  rw [show radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • dunklEuler μ +
      (((d : ℂ) - 1) / 2) • 1 + reflSum μ =
      radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • dunklEuler μ + K0 from add_assoc _ _ _]
  change (((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) +
      ((2 : ℂ)⁻¹) • (dunklEuler μ * dunklLaplacian μ) + ((2 : ℂ)⁻¹) • (K0 * dunklLaplacian μ)) +
      (((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) +
        ((2 : ℂ)⁻¹) • (dunklEuler μ * dunklLaplacian μ) +
        (radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • dunklEuler μ + K0) *
          ((α : ℂ) • radialInvOp d) + ((α ^ 2 : ℝ) : ℂ) • 1) +
      (((2 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) - M * dunklLaplacian μ +
        (radialOp d ^ 2 * dunklLaplacian μ - (2 : ℂ) • M) * ((α : ℂ) • radialInvOp d)) = _
  rw [hcomb (radialOp d ^ 2) (dunklLaplacian μ) ((α : ℂ) • radialInvOp d), smul_smul]
  dsimp only [C, K0]
  simp only [add_assoc]

/-- Quadratic LRL Casimir identity (`\label{eq:rel-2}`, line 572 of `arXiv:2410.07862v2`):
`ò = 2 H (J² + ((d - 1) / 2 + S_μ)²) + α²` (`d ≥ 1`). -/
theorem lrlVectorSq_eq {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ) :
    lrlVectorSq μ α =
      (2 : ℂ) • (coulombHamiltonian μ α *
        (dunklAngularSq μ + ((((d : ℂ) - 1) / 2) • 1 + reflSum μ) ^ 2)) +
      ((α ^ 2 : ℝ) : ℂ) • 1 := by
  set K0 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (((d : ℂ) - 1) / 2) • 1 + reflSum μ
  have hH2 : -dunklLaplacian μ - (2 * (α : ℂ)) • radialInvOp d =
      (2 : ℂ) • coulombHamiltonian μ α := by
    rw [coulombHamiltonian_def, smul_sub, smul_smul, smul_smul,
      show (2 : ℂ) * -((2 : ℂ)⁻¹) = -1 by norm_num, neg_one_smul]
  have hK0H : K0 * coulombHamiltonian μ α = coulombHamiltonian μ α * K0 := by
    apply (commutatorOp_eq_zero_iff_mul _ _).mp
    dsimp only [K0]
    rw [commutatorOp_add_left, commutatorOp_smul_left, commutatorOp_one_left, smul_zero, zero_add,
      commutatorOp_reflSum_coulombHamiltonian]
  have hJH : (dunklAngularSq μ + K0 ^ 2) * coulombHamiltonian μ α =
      coulombHamiltonian μ α * (dunklAngularSq μ + K0 ^ 2) := by
    have hJ := (commutatorOp_eq_zero_iff_mul _ _).mp
      (commutatorOp_dunklAngularSq_coulombHamiltonian μ α)
    rw [add_mul, mul_add, hJ, sq K0, mul_assoc, hK0H, ← mul_assoc, hK0H, mul_assoc]
  rw [lrlVectorSq_eq_factored, hH2, mul_smul_comm, ← dunklAngularSq_eq_of_neZero, hJH]

end QuadraticExpansions

/-! ### Classical `μ = 0` and Three-Dimensional `d = 3, μ = 0` Quadratic Specializations -/

section QuadraticSpecializations

/-- Classical `μ = 0` specialization of `lrlVectorSq_eq`:
`ò = 2 H_0 (J² + ((d - 1)² / 4) · 1) + α²` (`d ≥ 1`). -/
theorem lrlVectorSq_zero_param {d : ℕ} [NeZero d] (α : ℝ) :
    lrlVectorSq (0 : Fin d → ℝ) α =
      (2 : ℂ) • (coulombHamiltonian (0 : Fin d → ℝ) α *
        (dunklAngularSq (0 : Fin d → ℝ) + ((((d : ℂ) - 1) ^ 2 / 4)) • 1)) +
      ((α ^ 2 : ℝ) : ℂ) • 1 := by
  rw [lrlVectorSq_eq, reflSum_zero_param, add_zero,
    sq ((((d : ℂ) - 1) / 2) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ))),
    Algebra.smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    show (((d : ℂ) - 1) / 2) * (((d : ℂ) - 1) / 2) = ((d : ℂ) - 1) ^ 2 / 4 by ring]

/-- Three-dimensional classical `d = 3, μ = 0` specialization of `lrlVectorSq_eq` (line 625 of
`arXiv:2410.07862v2`), recovering `ò = 2 H_0 (J² + 1) + α²`. -/
theorem lrlVectorSq_three_zero_param (α : ℝ) :
    lrlVectorSq (0 : Fin 3 → ℝ) α =
      (2 : ℂ) • (coulombHamiltonian (0 : Fin 3 → ℝ) α *
        (dunklAngularSq (0 : Fin 3 → ℝ) + 1)) +
      ((α ^ 2 : ℝ) : ℂ) • 1 := by
  rw [lrlVectorSq_zero_param]
  have h3 : (((3 : ℕ) : ℂ) - 1) ^ 2 / 4 = 1 := by norm_num
  rw [h3, one_smul]

end QuadraticSpecializations

end Papers.arxiv_2410_07862
