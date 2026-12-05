module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Ru Lee, "Determination of the
   Hamiltonian from the Equations of Motion with Illustration from Examples", arXiv:2406.10925
   (v1), https://arxiv.org/abs/2406.10925. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_10925/README.md.
-/

public import Papers.arxiv_2406_10925.Defs
public import Papers.arxiv_2406_10925.EvolutionDefs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Illustrative Examples: Bateman–Bender Oscillators and Dual System

Linear Hamiltonian examples from Chung-Ru Lee, *Determination of the Hamiltonian from the Equations
of Motion with Illustration from Examples* (`arXiv:2406.10925v1`): Bateman–Bender coupled
oscillators (`benderStdMatrix`, `benderCanonicalH`, `benderConservedH`, `benderSymplecticForm`),
and the dual Bateman–Bender system (`dualBenderMatrix`, `dualBenderA * dualBenderS`,
`dualBenderSymplecticForm`, `dualBenderH`, `dualBenderCanH`, `charpoly_dualBenderMatrix`,
`dualBender_rootSq_neg_iff`). The 8-dimensional interactive pair of PT-symmetric systems lives in
`Papers.arxiv_2406_10925.InteractivePair`.

## Main declarations

- `Papers.arxiv_2406_10925.benderB1`, `Papers.arxiv_2406_10925.benderB2`,
  `Papers.arxiv_2406_10925.benderStdMatrix`, `Papers.arxiv_2406_10925.benderCanonicalH`,
  `Papers.arxiv_2406_10925.benderConservedH`, `Papers.arxiv_2406_10925.benderSymplecticForm`,
  `Papers.arxiv_2406_10925.hamiltonianVec_benderSymplecticForm_coords`,
  `Papers.arxiv_2406_10925.poissonBracket_coord_benderSymplecticForm`
- `Papers.arxiv_2406_10925.dualBenderB1`, `Papers.arxiv_2406_10925.dualBenderB2`,
  `Papers.arxiv_2406_10925.dualBenderMatrix`,
  `Papers.arxiv_2406_10925.satisfiesSecondOrderMotion_dualBender_iff`,
  `Papers.arxiv_2406_10925.dualBenderH`, `Papers.arxiv_2406_10925.dualBenderSymplecticForm`,
  `Papers.arxiv_2406_10925.dualBenderCanH`, `Papers.arxiv_2406_10925.charpoly_dualBenderMatrix`,
  `Papers.arxiv_2406_10925.charpoly_dualBenderMatrix_eq_prod`,
  `Papers.arxiv_2406_10925.charpoly_dualBenderMatrix_eval_rootSq`,
  `Papers.arxiv_2406_10925.exists_dualBenderMatrix_rootSqPlus`,
  `Papers.arxiv_2406_10925.exists_dualBenderMatrix_rootSqMinus_of_abs_lt_one`,
  `Papers.arxiv_2406_10925.dualBender_rootSq_neg_iff`

## Source correspondence

- `main.tex`: lines 144–188, lines 421–463.

## Formalization Notes

- `main.tex` line 462 states $t^2 < 0$ occurs when $\lambda < 1$; the true equivalence is
  $|\lambda| < 1$ (`dualBender_rootSq_neg_iff`), refuted at $\gamma = 0, \lambda = -2$
  (`dualBender_neg_two_counterexample`), where $\lambda < 1$ holds yet $r_- = 1 > 0$.
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix

/-! ### Private matrix and block helpers -/

private def swap2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swap2_mul_self : swap2 * swap2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, swap2]

private lemma isSymm_swap2 : swap2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap2]

private def swap2GL : GL (Fin 2) ℝ := ⟨swap2, swap2, swap2_mul_self, swap2_mul_self⟩

private lemma isUnit_swap2 : IsUnit swap2 := ⟨swap2GL, rfl⟩

private lemma isAlternating_fromBlocks_symp {n : ℕ} {J W : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hW : Wᵀ = -W) (hWd : ∀ i, W i i = 0) :
    (fromBlocks 0 J (-J) W).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [fromBlocks_transpose, transpose_zero, transpose_neg, hJ.eq, hW, fromBlocks_neg,
      neg_zero, neg_neg]
  · cases i with | inl i => simp | inr i => exact hWd i

private lemma fromBlocks_symp_mul_inv {n : ℕ} {J W : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = 1) :
    fromBlocks 0 J (-J) W * fromBlocks (J * W * J) (-J) J 0 = 1 := by
  rw [fromBlocks_multiply]
  simp only [zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, hJ]
  have h1 : -(J * (J * W * J)) + W * J = 0 := by
    rw [← Matrix.mul_assoc J (J * W) J, ← Matrix.mul_assoc J J W, hJ, one_mul, neg_add_cancel]
  rw [h1]; simp [← fromBlocks_one]

private lemma fromBlocks_symp_inv_mul {n : ℕ} {J W : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = 1) :
    fromBlocks (J * W * J) (-J) J 0 * fromBlocks 0 J (-J) W = 1 := by
  rw [fromBlocks_multiply]
  simp only [zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, hJ]
  have h1 : J * W * J * J + -(J * W) = 0 := by
    rw [Matrix.mul_assoc (J * W) J J, hJ, mul_one, add_neg_cancel]
  rw [h1]; simp [← fromBlocks_one]

private lemma isUnit_fromBlocks_symp {n : ℕ} {J W : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = 1) :
    IsUnit (fromBlocks 0 J (-J) W) :=
  ⟨⟨fromBlocks 0 J (-J) W, fromBlocks (J * W * J) (-J) J 0,
    fromBlocks_symp_mul_inv hJ, fromBlocks_symp_inv_mul hJ⟩, rfl⟩

private lemma inv_fromBlocks_symp {n : ℕ} {J W : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = 1) :
    (fromBlocks 0 J (-J) W)⁻¹ = fromBlocks (J * W * J) (-J) J 0 :=
  inv_eq_right_inv (fromBlocks_symp_mul_inv hJ)

private lemma isConj_neg_stdEvolutionMatrix {n : ℕ} {R B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hRR : R * R = 1) (hB₁ : R * B₁ = -B₁ * R) (hB₂ : R * B₂ = B₂ * R) :
    IsConj (stdEvolutionMatrix B₁ B₂) (-stdEvolutionMatrix B₁ B₂) := by
  let K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks (-R) 0 0 R
  have hKK : K * K = 1 := by simp [K, fromBlocks_multiply, hRR, ← fromBlocks_one]
  refine ⟨⟨K, K, hKK, hKK⟩, ?_⟩
  change K * stdEvolutionMatrix B₁ B₂ = (-stdEvolutionMatrix B₁ B₂) * K
  rw [stdEvolutionMatrix_def, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, neg_zero, one_mul, mul_one, neg_mul,
    mul_neg, neg_neg, hB₁, hB₂]

private lemma isPConj_of_mul_eq {n : ℕ} {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (h : (upperBlockGL T X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * W =
      M * (upperBlockGL T X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) : IsPConj M W := by
  rw [isPConj_iff]; refine ⟨T, X, ?_⟩
  rw [← one_mul W, ← Units.val_one, ← inv_mul_cancel (upperBlockGL T X), Units.val_mul,
    Matrix.mul_assoc, h, ← Matrix.mul_assoc]

private lemma quad_fromBlocks_apply {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ)
    (ξ : PhaseSpace n) :
    quadraticHamiltonian (fromBlocks A B C D) ξ =
      (1 / 2 : ℝ) * (∑ i, ξ (Sum.inl i) * ((∑ j, A i j * ξ (Sum.inl j)) +
          ∑ j, B i j * ξ (Sum.inr j)) +
        ∑ i, ξ (Sum.inr i) * ((∑ j, C i j * ξ (Sum.inl j)) +
          ∑ j, D i j * ξ (Sum.inr j))) := by
  rw [quadraticHamiltonian_def]
  conv_lhs => rw [← phaseVec_momentum_position ξ]
  rw [fromBlocks_mulVec_phaseVec, dotProduct_phaseVec]
  simp only [dotProduct, Pi.add_apply, mulVec_apply_eq_sum, momentumCoord_apply,
    positionCoord_apply]

private lemma satisfiesSecondOrderMotion_of_canonical_blocks {n : ℕ}
    {S₁₁ S₁₂ S₂₁ S₂₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS_eq : S = fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)
    (hS : S.IsSymm) (h21 : IsUnit S₁₁) (hB₁ : S₁₁ * (-S₂₁) * S₁₁⁻¹ + S₁₂ = B₁)
    (hB₂ : S₁₁ * (-S₂₂) - S₁₁ * (-S₂₁) * S₁₁⁻¹ * S₁₂ = B₂) {ξ : ℝ → PhaseSpace n}
    (hξ : ∀ t, HasDerivAt ξ (hamiltonianVec (canonicalSymplecticForm n)
      (quadraticHamiltonian S) (ξ t)) t) :
    SatisfiesSecondOrderMotion B₁ B₂ (fun t ↦ positionCoord (ξ t)) := by
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 0 (-1) 1 0 * S
  have h1st : SatisfiesFirstOrderEvolution M ξ := by
    rw [satisfiesFirstOrderEvolution_iff]; refine ⟨_, hξ, fun t ↦ ?_⟩
    rw [hamiltonianVec_quadraticHamiltonian (canonicalSymplecticForm n) hS,
      symplecticMatrix_canonicalSymplecticForm, inv_canonicalSymplecticMatrix]
  have hM : M = fromBlocks (-S₂₁) (-S₂₂) S₁₁ S₁₂ := by simp [M, hS_eq, fromBlocks_multiply]
  have hm21 : block21 M = S₁₁ := by rw [hM, block21_fromBlocks]
  have hres := satisfiesSecondOrderMotion_of_firstOrder (hm21 ▸ h21) h1st
  rwa [motionB1_def, motionB2_def, hM, block11_fromBlocks, block12_fromBlocks,
    block21_fromBlocks, block22_fromBlocks, hB₁, hB₂] at hres

/-! ### 1. Introduction: Bateman–Bender coupled oscillators -/

/-- Damping/gain matrix $B_1(\gamma) = \mathrm{diag}(-\gamma, \gamma)$ of the Bateman–Bender
system. -/
def benderB1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then -γ else γ) else 0

@[simp]
theorem benderB1_apply (γ : ℝ) (i j : Fin 2) :
    benderB1 γ i j = if i = j then (if i = 0 then -γ else γ) else 0 := by rfl

/-- Coupling matrix $B_2(\lambda) = \begin{pmatrix} -1 & -\lambda \\ -\lambda & -1 \end{pmatrix}$
of the Bateman–Bender system. -/
def benderB2 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else -lam

@[simp]
theorem benderB2_apply (lam : ℝ) (i j : Fin 2) :
    benderB2 lam i j = if i = j then -1 else -lam := by rfl

/-- Standard first-order evolution matrix for the Bateman–Bender coupled oscillators. -/
def benderStdMatrix (γ lam : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  stdEvolutionMatrix (benderB1 γ) (benderB2 lam)

theorem benderStdMatrix_def (γ lam : ℝ) :
    benderStdMatrix γ lam = stdEvolutionMatrix (benderB1 γ) (benderB2 lam) := by rfl

/-- Coordinate characterization of `SatisfiesSecondOrderMotion (benderB1 γ) (benderB2 lam) x`. -/
theorem satisfiesSecondOrderMotion_bender_iff (γ lam : ℝ) (x : ℝ → Fin 2 → ℝ) :
    SatisfiesSecondOrderMotion (benderB1 γ) (benderB2 lam) x ↔
      ∃ x' x'' : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧ (∀ t, HasDerivAt x' (x'' t) t) ∧
        ∀ t, x'' t 0 + γ * x' t 0 + x t 0 = -lam * x t 1 ∧
          x'' t 1 - γ * x' t 1 + x t 1 = -lam * x t 0 := by
  rw [satisfiesSecondOrderMotion_iff]
  refine exists₂_congr fun x' x'' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ ?_
  simp only [funext_iff, Pi.sub_apply, Pi.zero_apply, Fin.forall_fin_two, mulVec_apply_eq_sum,
    Fin.sum_univ_two, benderB1_apply, benderB2_apply]
  norm_num
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Symmetric Hessian matrix for Bender's non-standard canonical quadratic Hamiltonian. -/
noncomputable def benderCanonicalS (γ lam : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (Matrix.of fun i j ↦ if i = j then 0 else 1)
    (Matrix.of fun i j ↦ if i = j then (if i = 0 then -(γ / 2) else γ / 2) else 0)
    (Matrix.of fun i j ↦ if i = j then (if i = 0 then -(γ / 2) else γ / 2) else 0)
    (Matrix.of fun i j ↦ if i = j then lam else 1 - γ ^ 2 / 4)

/-- Bender's canonical Hamiltonian $pq + \frac{1}{2}\gamma(yq - xp) +
(1 - \frac{1}{4}\gamma^2)xy + \frac{1}{2}\lambda(x^2 + y^2)$. -/
noncomputable def benderCanonicalH (γ lam : ℝ) : PhaseSpace 2 → ℝ :=
  quadraticHamiltonian (benderCanonicalS γ lam)

theorem benderCanonicalH_def (γ lam : ℝ) :
    benderCanonicalH γ lam = quadraticHamiltonian (benderCanonicalS γ lam) := by rfl

theorem isSymm_benderCanonicalS (γ lam : ℝ) : (benderCanonicalS γ lam).IsSymm := by
  rw [benderCanonicalS]
  refine IsSymm.fromBlocks ?_ ?_ ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem benderCanonicalH_apply (γ lam : ℝ) (ξ : PhaseSpace 2) :
    benderCanonicalH γ lam ξ =
      ξ (Sum.inl 0) * ξ (Sum.inl 1) +
        (1 / 2 : ℝ) * γ * (ξ (Sum.inr 1) * ξ (Sum.inl 1) - ξ (Sum.inr 0) * ξ (Sum.inl 0)) +
        (1 - (1 / 4 : ℝ) * γ ^ 2) * (ξ (Sum.inr 0) * ξ (Sum.inr 1)) +
        (1 / 2 : ℝ) * lam * (ξ (Sum.inr 0) ^ 2 + ξ (Sum.inr 1) ^ 2) := by
  rw [benderCanonicalH_def, benderCanonicalS, quad_fromBlocks_apply]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]; norm_num; ring

theorem hamiltonianVec_canonical_benderCanonicalH_mulVec (γ lam : ℝ) (ξ : PhaseSpace 2) :
    hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) ξ =
      (fromBlocks 0 (-1) 1 0 * benderCanonicalS γ lam) *ᵥ ξ := by
  rw [benderCanonicalH_def,
    hamiltonianVec_quadraticHamiltonian (canonicalSymplecticForm 2) (isSymm_benderCanonicalS γ lam),
    symplecticMatrix_canonicalSymplecticForm, inv_canonicalSymplecticMatrix]

/-- Coordinate formulas for the canonical Hamiltonian vector field of `benderCanonicalH γ lam`,
showing $\dot{x} = q - \frac{\gamma}{2} x$ and $\dot{y} = p + \frac{\gamma}{2} y$. -/
theorem hamiltonianVec_canonical_benderCanonicalH (γ lam : ℝ) (ξ : PhaseSpace 2) :
    hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) ξ (Sum.inl 0) =
      (γ / 2) * ξ (Sum.inl 0) - lam * ξ (Sum.inr 0) - (1 - γ ^ 2 / 4) * ξ (Sum.inr 1) ∧
    hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) ξ (Sum.inl 1) =
      -(γ / 2) * ξ (Sum.inl 1) - (1 - γ ^ 2 / 4) * ξ (Sum.inr 0) - lam * ξ (Sum.inr 1) ∧
    hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) ξ (Sum.inr 0) =
      ξ (Sum.inl 1) - (γ / 2) * ξ (Sum.inr 0) ∧
    hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) ξ (Sum.inr 1) =
      ξ (Sum.inl 0) + (γ / 2) * ξ (Sum.inr 1) := by
  have hv := hamiltonianVec_canonical_benderCanonicalH_mulVec γ lam ξ
  rw [benderCanonicalS, fromBlocks_multiply] at hv
  conv_rhs at hv => rw [← phaseVec_momentum_position ξ, fromBlocks_mulVec_phaseVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv]; simp [mulVec_apply_eq_sum, Fin.sum_univ_two]; ring
  · rw [hv]; simp [mulVec_apply_eq_sum, Fin.sum_univ_two]; ring
  · rw [hv]; simp [mulVec_apply_eq_sum, Fin.sum_univ_two]; ring
  · rw [hv]; simp [mulVec_apply_eq_sum, Fin.sum_univ_two]

/-- Equivalent shifted-momentum relations $q = \dot{x} + \frac{\gamma}{2} x$ and
$p = \dot{y} - \frac{\gamma}{2} y$ along `benderCanonicalH γ lam`. -/
theorem benderCanonicalH_shifted_momenta (γ lam : ℝ) (ξ : PhaseSpace 2) :
    ξ (Sum.inl 1) =
      hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) ξ (Sum.inr 0) +
        (γ / 2) * ξ (Sum.inr 0) ∧
    ξ (Sum.inl 0) =
      hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) ξ (Sum.inr 1) -
        (γ / 2) * ξ (Sum.inr 1) := by
  obtain ⟨_, _, h2, h3⟩ := hamiltonianVec_canonical_benderCanonicalH γ lam ξ
  exact ⟨by linarith, by linarith⟩

theorem isPConj_benderStdMatrix_canonical (γ lam : ℝ) :
    IsPConj (benderStdMatrix γ lam) (fromBlocks 0 (-1) 1 0 * benderCanonicalS γ lam) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then -(γ / 2) else γ / 2) else 0
  refine isPConj_of_mul_eq swap2GL X ?_
  rw [coe_upperBlockGL, benderStdMatrix_def, stdEvolutionMatrix_def, benderCanonicalS,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, swap2GL, swap2, X]; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, swap2GL, swap2, X] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [swap2GL, swap2]
  · simp [X]

theorem allowsCanonicalHamiltonian_bender_can (γ lam : ℝ) :
    AllowsCanonicalHamiltonian (fromBlocks 0 (-1) 1 0 * benderCanonicalS γ lam) :=
  (allowsCanonicalHamiltonian_iff _).mpr
    ⟨benderCanonicalS γ lam, isSymm_benderCanonicalS γ lam, rfl⟩

/-- Every canonical Hamiltonian trajectory of `benderCanonicalH γ lam` solves the Bateman–Bender
second-order equations of motion. -/
theorem satisfiesSecondOrderMotion_of_benderCanonical (γ lam : ℝ) {ξ : ℝ → PhaseSpace 2}
    (hξ : ∀ t, HasDerivAt ξ
      (hamiltonianVec (canonicalSymplecticForm 2) (benderCanonicalH γ lam) (ξ t)) t) :
    SatisfiesSecondOrderMotion (benderB1 γ) (benderB2 lam) (fun t ↦ positionCoord (ξ t)) := by
  let s12 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then -(γ / 2) else γ / 2) else 0
  let s22 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then lam else 1 - γ ^ 2 / 4
  have hs11 : (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) = swap2 := rfl
  have hS : benderCanonicalS γ lam = fromBlocks swap2 s12 s12 s22 := by
    rw [benderCanonicalS, hs11]
  have hinv : swap2⁻¹ = swap2 := inv_eq_right_inv swap2_mul_self
  refine satisfiesSecondOrderMotion_of_canonical_blocks hS
    (isSymm_benderCanonicalS γ lam) isUnit_swap2 ?_ ?_ hξ
  · rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, swap2, s12]; ring
  · rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, swap2, s12, s22] <;> ring

/-- Hessian matrix of the conserved quantity $pq + xy + \frac{\lambda}{2}(x^2 + y^2)$. -/
def benderConservedS (lam : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (Matrix.of fun i j ↦ if i = j then 0 else 1) 0 0
    (Matrix.of fun i j ↦ if i = j then lam else 1)

/-- Conserved quantity $pq + xy + \frac{\lambda}{2}(x^2 + y^2)$ for the Bateman–Bender
system. -/
noncomputable def benderConservedH (lam : ℝ) : PhaseSpace 2 → ℝ :=
  quadraticHamiltonian (benderConservedS lam)

theorem benderConservedH_def (lam : ℝ) :
    benderConservedH lam = quadraticHamiltonian (benderConservedS lam) := by rfl

theorem isSymm_benderConservedS (lam : ℝ) : (benderConservedS lam).IsSymm := by
  rw [benderConservedS]
  refine IsSymm.fromBlocks ?_ transpose_zero ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem benderConservedH_apply (lam : ℝ) (ξ : PhaseSpace 2) :
    benderConservedH lam ξ =
      ξ (Sum.inl 0) * ξ (Sum.inl 1) + ξ (Sum.inr 0) * ξ (Sum.inr 1) +
        (lam / 2) * (ξ (Sum.inr 0) ^ 2 + ξ (Sum.inr 1) ^ 2) := by
  rw [benderConservedH_def, benderConservedS, quad_fromBlocks_apply]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.zero_apply, Fin.isValue]; norm_num; ring

/-- `benderConservedH lam` is conserved along solutions of the Bateman–Bender equations of motion
with conventional momenta $\mathbf{p} = \dot{\mathbf{x}}$. -/
theorem hasDerivAt_benderConservedH_eq_zero (γ lam : ℝ) {x x' x'' : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx' : HasDerivAt x (x' t) t) (hx'' : HasDerivAt x' (x'' t) t)
    (hode : x'' t - benderB1 γ *ᵥ x' t - benderB2 lam *ᵥ x t = 0) :
    HasDerivAt (fun s ↦ benderConservedH lam (phaseVec (x' s) (x s))) 0 t := by
  have hfn : (fun s ↦ benderConservedH lam (phaseVec (x' s) (x s))) =
      fun s ↦ x' s 0 * x' s 1 + x s 0 * x s 1 + (lam / 2) * (x s 0 ^ 2 + x s 1 ^ 2) := by
    ext s; rw [benderConservedH_apply]; simp only [phaseVec_inl, phaseVec_inr]
  rw [hfn]; rw [hasDerivAt_pi] at hx' hx''
  have hd := (((hx'' 0).mul (hx'' 1)).add ((hx' 0).mul (hx' 1))).add
    ((((hx' 0).pow 2).add ((hx' 1).pow 2)).const_mul (lam / 2))
  have heq0 : x'' t 0 = -γ * x' t 0 - x t 0 - lam * x t 1 := by
    have h0 := congrFun hode 0
    simp only [Pi.sub_apply, Pi.zero_apply, mulVec_apply_eq_sum, Fin.sum_univ_two,
      benderB1_apply, benderB2_apply] at h0; norm_num at h0; linarith
  have heq1 : x'' t 1 = γ * x' t 1 - lam * x t 0 - x t 1 := by
    have h1 := congrFun hode 1
    simp only [Pi.sub_apply, Pi.zero_apply, mulVec_apply_eq_sum, Fin.sum_univ_two,
      benderB1_apply, benderB2_apply] at h1; norm_num at h1; linarith
  convert hd using 1
  rw [heq0, heq1]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-- For $\gamma \neq 0$, `benderConservedH lam` equipped with `canonicalSymplecticForm 2` does not
generate `benderStdMatrix γ lam`. -/
theorem hamiltonianVec_canonical_benderConservedH_ne (γ lam : ℝ) (hγ : γ ≠ 0) :
    hamiltonianVec (canonicalSymplecticForm 2) (benderConservedH lam) ≠
      fun ξ ↦ benderStdMatrix γ lam *ᵥ ξ := by
  intro heq
  let ξ0 : PhaseSpace 2 := phaseVec (fun _ ↦ 1) 0
  have hval := congrFun (congrFun heq ξ0) (Sum.inl 0)
  rw [benderConservedH_def,
    hamiltonianVec_quadraticHamiltonian (canonicalSymplecticForm 2) (isSymm_benderConservedS lam),
    symplecticMatrix_canonicalSymplecticForm, inv_canonicalSymplecticMatrix,
    benderConservedS, benderStdMatrix_def, stdEvolutionMatrix_def, fromBlocks_multiply] at hval
  conv_lhs at hval => rw [fromBlocks_mulVec_phaseVec]
  conv_rhs at hval => rw [fromBlocks_mulVec_phaseVec]
  suffices (0 : ℝ) = -γ from hγ (by linarith)
  simpa [ξ0, mulVec_apply_eq_sum, Fin.sum_univ_two] using hval

/-- Matrix of $\omega = dp \wedge dy + dq \wedge dx + \gamma\, dx \wedge dy$ on `PhaseSpace 2`. -/
def benderSymplecticMatrix (γ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 0 (Matrix.of fun i j ↦ if i = j then 0 else 1)
    (-Matrix.of fun i j ↦ if i = j then 0 else 1)
    (Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then γ else -γ))

theorem isAlternating_benderSymplecticMatrix (γ : ℝ) :
    (benderSymplecticMatrix γ).IsAlternating := by
  rw [benderSymplecticMatrix]
  refine isAlternating_fromBlocks_symp isSymm_swap2 ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp

theorem isUnit_benderSymplecticMatrix (γ : ℝ) : IsUnit (benderSymplecticMatrix γ) := by
  rw [benderSymplecticMatrix]; exact isUnit_fromBlocks_symp swap2_mul_self

/-- Non-canonical symplectic form $\omega = dp \wedge dy + dq \wedge dx + \gamma\, dx \wedge dy$. -/
noncomputable def benderSymplecticForm (γ : ℝ) : TauCeti.SymplecticForm (PhaseSpace 2) :=
  symplecticFormOfMatrix (benderSymplecticMatrix γ)
    (isAlternating_benderSymplecticMatrix γ) (isUnit_benderSymplecticMatrix γ)

theorem benderSymplecticForm_def (γ : ℝ) :
    benderSymplecticForm γ = symplecticFormOfMatrix (benderSymplecticMatrix γ)
      (isAlternating_benderSymplecticMatrix γ) (isUnit_benderSymplecticMatrix γ) := by rfl

@[simp]
theorem symplecticMatrix_benderSymplecticForm (γ : ℝ) :
    symplecticMatrix (benderSymplecticForm γ) = benderSymplecticMatrix γ := by
  rw [benderSymplecticForm_def, symplecticMatrix_symplecticFormOfMatrix]

private lemma inv_benderSymplecticMatrix (γ : ℝ) :
    (benderSymplecticMatrix γ)⁻¹ =
      fromBlocks (Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -γ else γ))
        (-swap2) swap2 0 := by
  have hs : (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) = swap2 := rfl
  rw [benderSymplecticMatrix, hs, inv_fromBlocks_symp swap2_mul_self]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, swap2]

/-- Poisson brackets $\{p, q\} = -\gamma$, $\{p, y\} = -1$, and $\{q, x\} = -1$ under
`benderSymplecticForm γ`. -/
theorem poissonBracket_benderSymplecticForm (γ : ℝ) (ξ : PhaseSpace 2) :
    poissonBracket (benderSymplecticForm γ) (fun η ↦ η (Sum.inl 0))
        (fun η ↦ η (Sum.inl 1)) ξ = -γ ∧
      poissonBracket (benderSymplecticForm γ) (fun η ↦ η (Sum.inl 0))
        (fun η ↦ η (Sum.inr 1)) ξ = -1 ∧
      poissonBracket (benderSymplecticForm γ) (fun η ↦ η (Sum.inl 1))
        (fun η ↦ η (Sum.inr 0)) ξ = -1 := by
  simp only [poissonBracket_coords_eq_inv, symplecticMatrix_benderSymplecticForm,
    inv_benderSymplecticMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.of_apply,
    Matrix.neg_apply, swap2]
  norm_num

theorem hamiltonianVec_benderSymplecticForm_conservedH (γ lam : ℝ) (ξ : PhaseSpace 2) :
    hamiltonianVec (benderSymplecticForm γ) (benderConservedH lam) ξ =
      benderStdMatrix γ lam *ᵥ ξ := by
  have hs : (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) = swap2 := rfl
  rw [benderConservedH_def,
    hamiltonianVec_quadraticHamiltonian (benderSymplecticForm γ) (isSymm_benderConservedS lam),
    symplecticMatrix_benderSymplecticForm, inv_benderSymplecticMatrix, benderConservedS, hs,
    benderStdMatrix_def, stdEvolutionMatrix_def, fromBlocks_multiply]
  congr 2
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, swap2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, swap2]
  · rw [mul_zero, add_zero]; exact swap2_mul_self
  · simp

/-- Explicit coordinate equations of the Hamiltonian vector field of `benderConservedH lam` under
`benderSymplecticForm γ`: $\dot{p} = -\gamma p - x - \lambda y$,
$\dot{q} = \gamma q - \lambda x - y$, $\dot{x} = p$, $\dot{y} = q$. -/
theorem hamiltonianVec_benderSymplecticForm_coords (γ lam : ℝ) (ξ : PhaseSpace 2) :
    hamiltonianVec (benderSymplecticForm γ) (benderConservedH lam) ξ (Sum.inl 0) =
      -γ * ξ (Sum.inl 0) - ξ (Sum.inr 0) - lam * ξ (Sum.inr 1) ∧
    hamiltonianVec (benderSymplecticForm γ) (benderConservedH lam) ξ (Sum.inl 1) =
      γ * ξ (Sum.inl 1) - lam * ξ (Sum.inr 0) - ξ (Sum.inr 1) ∧
    hamiltonianVec (benderSymplecticForm γ) (benderConservedH lam) ξ (Sum.inr 0) =
      ξ (Sum.inl 0) ∧
    hamiltonianVec (benderSymplecticForm γ) (benderConservedH lam) ξ (Sum.inr 1) =
      ξ (Sum.inl 1) := by
  have hv := hamiltonianVec_benderSymplecticForm_conservedH γ lam ξ
  rw [benderStdMatrix_def, stdEvolutionMatrix_def] at hv
  conv_rhs at hv => rw [← phaseVec_momentum_position ξ, fromBlocks_mulVec_phaseVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv]; simp [mulVec_apply_eq_sum, Fin.sum_univ_two]; ring
  · rw [hv]; simp [mulVec_apply_eq_sum, Fin.sum_univ_two]; ring
  · rw [hv]; simp
  · rw [hv]; simp

/-- Poisson-bracket form of Hamilton's equations $\dot{\xi}_i = \{\xi_i, H\}$ for
`benderConservedH lam` under `benderSymplecticForm γ`. -/
theorem poissonBracket_coord_benderSymplecticForm (γ lam : ℝ) (ξ : PhaseSpace 2) :
    poissonBracket (benderSymplecticForm γ) (fun η ↦ η (Sum.inl 0))
        (benderConservedH lam) ξ =
      -γ * ξ (Sum.inl 0) - ξ (Sum.inr 0) - lam * ξ (Sum.inr 1) ∧
    poissonBracket (benderSymplecticForm γ) (fun η ↦ η (Sum.inl 1))
        (benderConservedH lam) ξ =
      γ * ξ (Sum.inl 1) - lam * ξ (Sum.inr 0) - ξ (Sum.inr 1) ∧
    poissonBracket (benderSymplecticForm γ) (fun η ↦ η (Sum.inr 0))
        (benderConservedH lam) ξ = ξ (Sum.inl 0) ∧
    poissonBracket (benderSymplecticForm γ) (fun η ↦ η (Sum.inr 1))
        (benderConservedH lam) ξ = ξ (Sum.inl 1) := by
  simp only [poissonBracket_coord]
  exact hamiltonianVec_benderSymplecticForm_coords γ lam ξ

theorem allowsHamiltonian_benderStdMatrix (γ lam : ℝ) :
    AllowsHamiltonian (benderStdMatrix γ lam) := by
  rw [allowsHamiltonian_def]
  exact ⟨benderSymplecticForm γ, benderConservedS lam, isSymm_benderConservedS lam,
    fun ξ ↦ hamiltonianVec_benderSymplecticForm_conservedH γ lam ξ⟩

/-! ### 2. Section 4.1: Dual to the Bateman–Bender system -/

/-- Gyroscopic matrix $B_1(\gamma) = \begin{pmatrix} 0 & -\gamma \\ \gamma & 0 \end{pmatrix}$ of
the dual Bateman–Bender system. -/
def dualBenderB1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -γ else γ)

@[simp]
theorem dualBenderB1_apply (γ : ℝ) (i j : Fin 2) :
    dualBenderB1 γ i j = if i = j then 0 else (if i = 0 then -γ else γ) := by rfl

/-- Coupling matrix $B_2(\lambda)$ of the dual Bateman–Bender system. -/
def dualBenderB2 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := benderB2 lam

@[simp]
theorem dualBenderB2_apply (lam : ℝ) (i j : Fin 2) :
    dualBenderB2 lam i j = if i = j then -1 else -lam := by rfl

/-- Standard first-order evolution matrix for the dual Bateman–Bender system. -/
def dualBenderMatrix (γ lam : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  stdEvolutionMatrix (dualBenderB1 γ) (dualBenderB2 lam)

theorem dualBenderMatrix_def (γ lam : ℝ) :
    dualBenderMatrix γ lam = stdEvolutionMatrix (dualBenderB1 γ) (dualBenderB2 lam) := by rfl

/-- Coordinate characterization of `SatisfiesSecondOrderMotion (dualBenderB1 γ) (dualBenderB2 lam)`
matching $\ddot{x} + \gamma \dot{y} + x = -\lambda y$ and
$\ddot{y} - \gamma \dot{x} + y = -\lambda x$. -/
theorem satisfiesSecondOrderMotion_dualBender_iff (γ lam : ℝ) (x : ℝ → Fin 2 → ℝ) :
    SatisfiesSecondOrderMotion (dualBenderB1 γ) (dualBenderB2 lam) x ↔
      ∃ x' x'' : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧ (∀ t, HasDerivAt x' (x'' t) t) ∧
        ∀ t, x'' t 0 + γ * x' t 1 + x t 0 = -lam * x t 1 ∧
          x'' t 1 - γ * x' t 0 + x t 1 = -lam * x t 0 := by
  rw [satisfiesSecondOrderMotion_iff]
  refine exists₂_congr fun x' x'' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ ?_
  simp only [funext_iff, Pi.sub_apply, Pi.zero_apply, Fin.forall_fin_two, mulVec_apply_eq_sum,
    Fin.sum_univ_two, dualBenderB1_apply, dualBenderB2_apply]
  norm_num
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Alternating factor $A(\gamma)$ in $M = A(\gamma) S(\lambda)$ for `dualBenderMatrix γ lam`. -/
def dualBenderA (γ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (dualBenderB1 γ) (-1) 1 0

theorem dualBenderA_def (γ : ℝ) : dualBenderA γ = fromBlocks (dualBenderB1 γ) (-1) 1 0 := by rfl

/-- Symmetric factor $S(\lambda)$ in $M = A(\gamma) S(\lambda)$ for `dualBenderMatrix γ lam`. -/
def dualBenderS (lam : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 1 0 0 (Matrix.of fun i j ↦ if i = j then 1 else lam)

theorem isAlternating_dualBenderA (γ : ℝ) : (dualBenderA γ).IsAlternating := by
  rw [dualBenderA_def, Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [fromBlocks_transpose, transpose_zero, transpose_one, transpose_neg, transpose_one,
      fromBlocks_neg, neg_zero, neg_neg]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  · cases i with | inl i => fin_cases i <;> simp | inr i => simp

/-- Symplectic matrix of $\omega = dp \wedge dx + dq \wedge dy - \gamma\, dx \wedge dy$. -/
def dualBenderSymplecticMatrix (γ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 0 1 (-1) (dualBenderB1 γ)

theorem dualBenderSymplecticMatrix_def (γ : ℝ) :
    dualBenderSymplecticMatrix γ = fromBlocks 0 1 (-1) (dualBenderB1 γ) := by rfl

theorem isAlternating_dualBenderSymplecticMatrix (γ : ℝ) :
    (dualBenderSymplecticMatrix γ).IsAlternating := by
  rw [dualBenderSymplecticMatrix_def]
  refine isAlternating_fromBlocks_symp isSymm_one ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp

theorem isUnit_dualBenderSymplecticMatrix (γ : ℝ) : IsUnit (dualBenderSymplecticMatrix γ) := by
  rw [dualBenderSymplecticMatrix_def]; exact isUnit_fromBlocks_symp (one_mul 1)

theorem inv_dualBenderSymplecticMatrix (γ : ℝ) :
    (dualBenderSymplecticMatrix γ)⁻¹ = dualBenderA γ := by
  rw [dualBenderSymplecticMatrix_def, inv_fromBlocks_symp (one_mul 1), one_mul, mul_one,
    dualBenderA_def]

theorem isUnit_dualBenderA (γ : ℝ) : IsUnit (dualBenderA γ) := by
  rw [← inv_dualBenderSymplecticMatrix γ]
  obtain ⟨U, hU⟩ := isUnit_dualBenderSymplecticMatrix γ
  have hinv : (dualBenderSymplecticMatrix γ)⁻¹ = (↑U⁻¹ : Matrix _ _ ℝ) := by
    rw [← hU]; exact inv_eq_right_inv U.mul_inv
  rw [hinv]; exact U⁻¹.isUnit

theorem isSymm_dualBenderS (lam : ℝ) : (dualBenderS lam).IsSymm := by
  rw [dualBenderS]
  refine IsSymm.fromBlocks isSymm_one transpose_zero ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem dualBenderMatrix_eq_mul (γ lam : ℝ) :
    dualBenderMatrix γ lam = dualBenderA γ * dualBenderS lam := by
  rw [dualBenderMatrix_def, stdEvolutionMatrix_def, dualBenderA_def, dualBenderS,
    fromBlocks_multiply]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, neg_mul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Non-canonical symplectic form $\omega = dp \wedge dx + dq \wedge dy - \gamma\, dx \wedge dy$. -/
noncomputable def dualBenderSymplecticForm (γ : ℝ) : TauCeti.SymplecticForm (PhaseSpace 2) :=
  symplecticFormOfMatrix (dualBenderSymplecticMatrix γ)
    (isAlternating_dualBenderSymplecticMatrix γ) (isUnit_dualBenderSymplecticMatrix γ)

theorem dualBenderSymplecticForm_def (γ : ℝ) :
    dualBenderSymplecticForm γ = symplecticFormOfMatrix (dualBenderSymplecticMatrix γ)
      (isAlternating_dualBenderSymplecticMatrix γ) (isUnit_dualBenderSymplecticMatrix γ) := by
  rfl

@[simp]
theorem symplecticMatrix_dualBenderSymplecticForm (γ : ℝ) :
    symplecticMatrix (dualBenderSymplecticForm γ) = dualBenderSymplecticMatrix γ := by
  rw [dualBenderSymplecticForm_def, symplecticMatrix_symplecticFormOfMatrix]

/-- Non-canonical Hamiltonian $H = \frac{1}{2}(p^2 + q^2) + \frac{1}{2}(x^2 + y^2) + \lambda xy$
for the dual Bateman–Bender system. -/
noncomputable def dualBenderH (lam : ℝ) : PhaseSpace 2 → ℝ :=
  quadraticHamiltonian (dualBenderS lam)

theorem dualBenderH_def (lam : ℝ) : dualBenderH lam = quadraticHamiltonian (dualBenderS lam) := by
  rfl

theorem dualBenderH_apply (lam : ℝ) (ξ : PhaseSpace 2) :
    dualBenderH lam ξ =
      (1 / 2 : ℝ) * (ξ (Sum.inl 0) ^ 2 + ξ (Sum.inl 1) ^ 2) +
        (1 / 2 : ℝ) * (ξ (Sum.inr 0) ^ 2 + ξ (Sum.inr 1) ^ 2) +
        lam * (ξ (Sum.inr 0) * ξ (Sum.inr 1)) := by
  rw [dualBenderH_def, dualBenderS, quad_fromBlocks_apply]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.zero_apply, one_apply_eq, one_apply_ne,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, ne_eq, not_false_eq_true]; ring

theorem hamiltonianVec_dualBender (γ lam : ℝ) (ξ : PhaseSpace 2) :
    hamiltonianVec (dualBenderSymplecticForm γ) (dualBenderH lam) ξ =
      dualBenderMatrix γ lam *ᵥ ξ := by
  rw [dualBenderH_def,
    hamiltonianVec_quadraticHamiltonian (dualBenderSymplecticForm γ) (isSymm_dualBenderS lam),
    symplecticMatrix_dualBenderSymplecticForm, inv_dualBenderSymplecticMatrix,
    ← dualBenderMatrix_eq_mul]

theorem allowsHamiltonian_dualBenderMatrix (γ lam : ℝ) :
    AllowsHamiltonian (dualBenderMatrix γ lam) := by
  rw [allowsHamiltonian_def]
  exact ⟨dualBenderSymplecticForm γ, dualBenderS lam, isSymm_dualBenderS lam,
    fun ξ ↦ hamiltonianVec_dualBender γ lam ξ⟩

theorem isConj_neg_dualBenderMatrix (γ lam : ℝ) :
    IsConj (dualBenderMatrix γ lam) (-dualBenderMatrix γ lam) := by
  rw [dualBenderMatrix_def]
  refine isConj_neg_stdEvolutionMatrix swap2_mul_self ?_ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, swap2])

/-- Symmetric Hessian matrix for the canonical Hamiltonian of the dual Bateman–Bender system. -/
noncomputable def dualBenderCanS (γ lam : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 1
    (Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -(γ / 2) else γ / 2))
    (-Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -(γ / 2) else γ / 2))
    (Matrix.of fun i j ↦ if i = j then 1 + γ ^ 2 / 4 else lam)

/-- Canonical Hamiltonian
$H_{\mathrm{can}} = \frac{1}{2}(p^2 + q^2) + \frac{\gamma}{2}(qx - py) + \lambda xy +
\frac{1}{2}(1 + \frac{\gamma^2}{4})(x^2 + y^2)$ for the dual Bateman–Bender system. -/
noncomputable def dualBenderCanH (γ lam : ℝ) : PhaseSpace 2 → ℝ :=
  quadraticHamiltonian (dualBenderCanS γ lam)

theorem dualBenderCanH_def (γ lam : ℝ) :
    dualBenderCanH γ lam = quadraticHamiltonian (dualBenderCanS γ lam) := by rfl

theorem isSymm_dualBenderCanS (γ lam : ℝ) : (dualBenderCanS γ lam).IsSymm := by
  rw [dualBenderCanS]
  refine IsSymm.fromBlocks isSymm_one ?_ ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem dualBenderCanH_apply (γ lam : ℝ) (ξ : PhaseSpace 2) :
    dualBenderCanH γ lam ξ =
      (1 / 2 : ℝ) * (ξ (Sum.inl 0) ^ 2 + ξ (Sum.inl 1) ^ 2) +
        (γ / 2) * (ξ (Sum.inl 1) * ξ (Sum.inr 0) - ξ (Sum.inl 0) * ξ (Sum.inr 1)) +
        lam * (ξ (Sum.inr 0) * ξ (Sum.inr 1)) +
        (1 / 2 : ℝ) * (1 + γ ^ 2 / 4) * (ξ (Sum.inr 0) ^ 2 + ξ (Sum.inr 1) ^ 2) := by
  rw [dualBenderCanH_def, dualBenderCanS, quad_fromBlocks_apply]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.neg_apply, one_apply_eq, one_apply_ne,
    Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true]; norm_num; ring

theorem allowsCanonicalHamiltonian_dualBender_can (γ lam : ℝ) :
    AllowsCanonicalHamiltonian (fromBlocks 0 (-1) 1 0 * dualBenderCanS γ lam) :=
  (allowsCanonicalHamiltonian_iff _).mpr ⟨dualBenderCanS γ lam, isSymm_dualBenderCanS γ lam, rfl⟩

theorem isPConj_dualBenderMatrix_canonical (γ lam : ℝ) :
    IsPConj (dualBenderMatrix γ lam) (fromBlocks 0 (-1) 1 0 * dualBenderCanS γ lam) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -(γ / 2) else γ / 2)
  refine isPConj_of_mul_eq (1 : GL (Fin 2) ℝ) X ?_
  rw [coe_upperBlockGL, Units.val_one, dualBenderMatrix_def, stdEvolutionMatrix_def,
    dualBenderCanS, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X]; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, X] <;> ring
  · simp
  · simp [X]

theorem satisfiesSecondOrderMotion_of_dualBenderCanonical (γ lam : ℝ) {ξ : ℝ → PhaseSpace 2}
    (hξ : ∀ t, HasDerivAt ξ
      (hamiltonianVec (canonicalSymplecticForm 2) (dualBenderCanH γ lam) (ξ t)) t) :
    SatisfiesSecondOrderMotion (dualBenderB1 γ) (dualBenderB2 lam)
      (fun t ↦ positionCoord (ξ t)) := by
  refine satisfiesSecondOrderMotion_of_canonical_blocks (by rw [dualBenderCanS])
    (isSymm_dualBenderCanS γ lam) isUnit_one ?_ ?_ hξ
  · rw [inv_one, one_mul, mul_one]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  · rw [inv_one, one_mul, mul_one]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Characteristic polynomial $t^4 + (2 + \gamma^2) t^2 + (1 - \lambda^2)$ of
`dualBenderMatrix γ lam`. -/
theorem charpoly_dualBenderMatrix (γ lam : ℝ) :
    (dualBenderMatrix γ lam).charpoly =
      Polynomial.X ^ 4 + Polynomial.C (2 + γ ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (1 - lam ^ 2) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := fun k ↦ match k with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      invFun := fun k ↦ match k with
        | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
      left_inv := fun k ↦ by rcases k with i | i <;> fin_cases i <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := reindex e e (dualBenderMatrix γ lam)
  let P : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => Polynomial.X
    | 0, 1 => Polynomial.C γ | 1, 0 => -Polynomial.C γ
    | 0, 2 | 1, 3 => 1 | 0, 3 | 1, 2 => Polynomial.C lam | 2, 0 | 3, 1 => -1 | _, _ => 0
  have hP : M4.charmatrix = P := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M4, reindex_apply, e, dualBenderMatrix_def, stdEvolutionMatrix_def, P]
  rw [← charpoly_reindex e (dualBenderMatrix γ lam)]
  change M4.charmatrix.det = _
  rw [hP, Matrix.det_fin_four]
  simp only [P, Matrix.of_apply, map_add, map_sub, map_pow, Polynomial.C_ofNat, Polynomial.C_1]
  ring

/-- Larger-magnitude root square $r_+ = -\frac{1}{2}(2 + \gamma^2 + \sqrt{\gamma^4 + 4\gamma^2 +
4\lambda^2})$. -/
noncomputable def dualBenderRootSqPlus (γ lam : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (2 + γ ^ 2 + Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2))

/-- Smaller-magnitude root square $r_- = -\frac{1}{2}(2 + \gamma^2 - \sqrt{\gamma^4 + 4\gamma^2 +
4\lambda^2})$. -/
noncomputable def dualBenderRootSqMinus (γ lam : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (2 + γ ^ 2 - Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2))

theorem dualBender_rootSq_eval (γ lam : ℝ) :
    (dualBenderRootSqPlus γ lam ^ 2 + (2 + γ ^ 2) * dualBenderRootSqPlus γ lam +
        (1 - lam ^ 2) = 0) ∧
      (dualBenderRootSqMinus γ lam ^ 2 + (2 + γ ^ 2) * dualBenderRootSqMinus γ lam +
        (1 - lam ^ 2) = 0) := by
  have hsq : Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2) ^ 2 =
      γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2 := Real.sq_sqrt (by positivity)
  constructor <;> dsimp only [dualBenderRootSqPlus, dualBenderRootSqMinus] <;>
    (linear_combination (1 / 4 : ℝ) * hsq)

/-- Polynomial factorization $\det(t\mathbb{1}_4 - M) = (t^2 - r_+)(t^2 - r_-)$ in
`Polynomial ℝ`. -/
theorem charpoly_dualBenderMatrix_eq_prod (γ lam : ℝ) :
    (dualBenderMatrix γ lam).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (dualBenderRootSqPlus γ lam)) *
        (Polynomial.X ^ 2 - Polynomial.C (dualBenderRootSqMinus γ lam)) := by
  have hsq : Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2) ^ 2 =
      γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hsum : dualBenderRootSqPlus γ lam + dualBenderRootSqMinus γ lam = -(2 + γ ^ 2) := by
    dsimp only [dualBenderRootSqPlus, dualBenderRootSqMinus]; ring
  have hprod : dualBenderRootSqPlus γ lam * dualBenderRootSqMinus γ lam = 1 - lam ^ 2 := by
    dsimp only [dualBenderRootSqPlus, dualBenderRootSqMinus]
    linear_combination -(1 / 4 : ℝ) * hsq
  rw [charpoly_dualBenderMatrix]
  calc
    Polynomial.X ^ 4 + Polynomial.C (2 + γ ^ 2) * Polynomial.X ^ 2 + Polynomial.C (1 - lam ^ 2)
      = Polynomial.X ^ 4 -
          Polynomial.C (dualBenderRootSqPlus γ lam + dualBenderRootSqMinus γ lam) *
            Polynomial.X ^ 2 +
          Polynomial.C (dualBenderRootSqPlus γ lam * dualBenderRootSqMinus γ lam) := by
        rw [hsum, hprod, map_neg, neg_mul, sub_neg_eq_add]
    _ = (Polynomial.X ^ 2 - Polynomial.C (dualBenderRootSqPlus γ lam)) *
          (Polynomial.X ^ 2 - Polynomial.C (dualBenderRootSqMinus γ lam)) := by
        simp only [map_add, map_mul]; ring

/-- Factoring identity for the characteristic polynomial of `dualBenderMatrix γ lam` evaluated at
$t \in \mathbb{R}$: $\det(t\mathbb{1}_4 - M) = (t^2 - r_+)(t^2 - r_-)$. -/
theorem charpoly_dualBenderMatrix_eval_eq (γ lam t : ℝ) :
    (dualBenderMatrix γ lam).charpoly.eval t =
      (t ^ 2 - dualBenderRootSqPlus γ lam) * (t ^ 2 - dualBenderRootSqMinus γ lam) := by
  rw [charpoly_dualBenderMatrix_eq_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Factoring identity for the characteristic polynomial of `dualBenderMatrix γ lam` evaluated at
$t \in \mathbb{C}$: $\det(t\mathbb{1}_4 - M) = (t^2 - r_+)(t^2 - r_-)$. -/
theorem charpoly_dualBenderMatrix_aeval_eq (γ lam : ℝ) (t : ℂ) :
    Polynomial.aeval t (dualBenderMatrix γ lam).charpoly =
      (t ^ 2 - (dualBenderRootSqPlus γ lam : ℂ)) *
        (t ^ 2 - (dualBenderRootSqMinus γ lam : ℂ)) := by
  rw [charpoly_dualBenderMatrix_eq_prod]
  simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap]

/-- A complex number $t \in \mathbb{C}$ is a root of the characteristic polynomial of
`dualBenderMatrix γ lam` if and only if $t^2 = r_+$ or $t^2 = r_-$. -/
theorem charpoly_dualBenderMatrix_eval_rootSq (γ lam : ℝ) (t : ℂ) :
    Polynomial.aeval t (dualBenderMatrix γ lam).charpoly = 0 ↔
      t ^ 2 = (dualBenderRootSqPlus γ lam : ℂ) ∨
        t ^ 2 = (dualBenderRootSqMinus γ lam : ℂ) := by
  rw [charpoly_dualBenderMatrix_aeval_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma dualBenderRootSqPlus_lt_zero (γ lam : ℝ) : dualBenderRootSqPlus γ lam < 0 := by
  have h0 : 0 ≤ Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2) := Real.sqrt_nonneg _
  have hpos : 0 < 2 + γ ^ 2 + Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2) := by positivity
  dsimp only [dualBenderRootSqPlus]; linarith

/-- Both root squares $r_+$ and $r_-$ are negative if and only if $|\lambda| < 1$. -/
theorem dualBender_rootSq_neg_iff (γ lam : ℝ) :
    (dualBenderRootSqPlus γ lam < 0 ∧ dualBenderRootSqMinus γ lam < 0) ↔ |lam| < 1 := by
  have h2 : 0 < 2 + γ ^ 2 := by positivity
  rw [and_iff_right (dualBenderRootSqPlus_lt_zero γ lam)]; dsimp only [dualBenderRootSqMinus]
  have hlt : -(1 / 2 : ℝ) * (2 + γ ^ 2 - Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2)) < 0 ↔
      Real.sqrt (γ ^ 4 + 4 * γ ^ 2 + 4 * lam ^ 2) < 2 + γ ^ 2 := ⟨fun h ↦ by linarith,
    fun h ↦ by linarith⟩
  rw [hlt, Real.sqrt_lt' h2, ← sq_lt_one_iff_abs_lt_one]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma exists_complex_imag_root_of_lt_zero {r : ℝ} (hr : r < 0) :
    ∃ t : ℂ, t.re = 0 ∧ t.im ≠ 0 ∧ t ^ 2 = (r : ℂ) := by
  refine ⟨(Real.sqrt (-r) : ℂ) * Complex.I, ?_, ?_, ?_⟩
  · simp [Complex.mul_re]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hr))
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hr.le),
      Complex.ofReal_neg]
    ring

/-- For all $\gamma, \lambda \in \mathbb{R}$, there exists a purely imaginary root
$t \in \mathbb{C}$ of the characteristic polynomial with $t^2 = r_+$. -/
theorem exists_dualBenderMatrix_rootSqPlus (γ lam : ℝ) :
    ∃ t : ℂ, t.re = 0 ∧ t.im ≠ 0 ∧ t ^ 2 = (dualBenderRootSqPlus γ lam : ℂ) ∧
      Polynomial.aeval t (dualBenderMatrix γ lam).charpoly = 0 := by
  obtain ⟨t, hre, him, hsq⟩ :=
    exists_complex_imag_root_of_lt_zero (dualBenderRootSqPlus_lt_zero γ lam)
  exact ⟨t, hre, him, hsq, (charpoly_dualBenderMatrix_eval_rootSq γ lam t).mpr (Or.inl hsq)⟩

/-- For all $\gamma, \lambda \in \mathbb{R}$, there exists a complex root $t \in \mathbb{C}$ of
the characteristic polynomial with $t^2 = r_-$. -/
theorem exists_dualBenderMatrix_rootSqMinus (γ lam : ℝ) :
    ∃ t : ℂ, t ^ 2 = (dualBenderRootSqMinus γ lam : ℂ) ∧
      Polynomial.aeval t (dualBenderMatrix γ lam).charpoly = 0 := by
  rcases lt_or_ge (dualBenderRootSqMinus γ lam) 0 with hr | hr
  · obtain ⟨t, -, -, hsq⟩ := exists_complex_imag_root_of_lt_zero hr
    exact ⟨t, hsq, (charpoly_dualBenderMatrix_eval_rootSq γ lam t).mpr (Or.inr hsq)⟩
  · refine ⟨(Real.sqrt (dualBenderRootSqMinus γ lam) : ℂ), ?_, ?_⟩
    · rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
    · rw [charpoly_dualBenderMatrix_eval_rootSq]
      exact Or.inr (by rw [← Complex.ofReal_pow, Real.sq_sqrt hr])

/-- In the oscillatory regime $|\lambda| < 1$, there exists a purely imaginary root
$t \in \mathbb{C}$ of the characteristic polynomial with $t^2 = r_-$. -/
theorem exists_dualBenderMatrix_rootSqMinus_of_abs_lt_one {γ lam : ℝ} (hlam : |lam| < 1) :
    ∃ t : ℂ, t.re = 0 ∧ t.im ≠ 0 ∧ t ^ 2 = (dualBenderRootSqMinus γ lam : ℂ) ∧
      Polynomial.aeval t (dualBenderMatrix γ lam).charpoly = 0 := by
  have hr : dualBenderRootSqMinus γ lam < 0 := ((dualBender_rootSq_neg_iff γ lam).mpr hlam).2
  obtain ⟨t, hre, him, hsq⟩ := exists_complex_imag_root_of_lt_zero hr
  exact ⟨t, hre, him, hsq, (charpoly_dualBenderMatrix_eval_rootSq γ lam t).mpr (Or.inr hsq)⟩

/-- Counterexample at $\gamma = 0, \lambda = -2$: $\lambda < 1$ holds yet $r_- = 1 > 0$. -/
theorem dualBender_neg_two_counterexample :
    ((-2 : ℝ) < 1) ∧ dualBenderRootSqMinus 0 (-2) = 1 ∧ 0 < dualBenderRootSqMinus 0 (-2) := by
  have hsq : Real.sqrt ((0 : ℝ) ^ 4 + 4 * 0 ^ 2 + 4 * (-2) ^ 2) = 4 := by
    rw [show (0 : ℝ) ^ 4 + 4 * 0 ^ 2 + 4 * (-2) ^ 2 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hval : dualBenderRootSqMinus 0 (-2) = 1 := by
    dsimp only [dualBenderRootSqMinus]; rw [hsq]; norm_num
  exact ⟨by norm_num, hval, by linarith⟩

end Papers.arxiv_2406_10925
