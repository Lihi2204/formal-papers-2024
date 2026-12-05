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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Interactive Pair of PT-Symmetric Systems (Section 4.2)

Formalization of Section 4.2 (`main.tex` lines 464–486) for Chung-Ru
Lee, *Determination of the Hamiltonian from the Equations of Motion with Illustration from Examples*
(`arXiv:2406.10925v1`): the 8-dimensional cross-coupled pair of PT-symmetric oscillators on
`PhaseSpace 4`, its coordinate second-order characterization
`satisfiesSecondOrderMotion_interactivePair_iff`, non-canonical Hamiltonian pair
(`interactivePairH`, `interactivePairSymplecticForm`), and canonical surgery representation
(`interactivePairCanH`, `isPConj_interactivePairMatrix_canonical`,
`satisfiesSecondOrderMotion_of_interactivePairCanonical`).

## Main declarations

- `Papers.arxiv_2406_10925.interactivePairB1`, `Papers.arxiv_2406_10925.interactivePairB2`,
  `Papers.arxiv_2406_10925.interactivePairMatrix`,
  `Papers.arxiv_2406_10925.satisfiesSecondOrderMotion_interactivePair_iff`
- `Papers.arxiv_2406_10925.interactivePairSymplecticMatrix`,
  `Papers.arxiv_2406_10925.interactivePairSymplecticForm`,
  `Papers.arxiv_2406_10925.interactivePairS`, `Papers.arxiv_2406_10925.interactivePairH`,
  `Papers.arxiv_2406_10925.hamiltonianVec_interactivePair`,
  `Papers.arxiv_2406_10925.allowsHamiltonian_interactivePairMatrix`,
  `Papers.arxiv_2406_10925.isConj_neg_interactivePairMatrix`
- `Papers.arxiv_2406_10925.interactivePairCanS`,
  `Papers.arxiv_2406_10925.interactivePairCanH`,
  `Papers.arxiv_2406_10925.allowsCanonicalHamiltonian_interactivePair_can`,
  `Papers.arxiv_2406_10925.isPConj_interactivePairMatrix_canonical`,
  `Papers.arxiv_2406_10925.satisfiesSecondOrderMotion_of_interactivePairCanonical`

## Source correspondence

- `main.tex`: lines 464–486.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix

/-! ### Private swap and block-matrix helpers -/

private def swapIdx4 (i : Fin 4) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2

private lemma swapIdx4_involutive (i : Fin 4) : swapIdx4 (swapIdx4 i) = i := by
  fin_cases i <;> rfl

private def swap4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ if j = swapIdx4 i then (1 : ℝ) else 0

private lemma swap4_mul_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (swap4 * M) i j = M (swapIdx4 i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapIdx4 i)]
  · simp [swap4]
  · intro k _ hk; simp [swap4, hk]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma mul_swap4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M * swap4) i j = M i (swapIdx4 j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapIdx4 j)]
  · simp [swap4, swapIdx4_involutive]
  · intro k _ hk
    have hne : j ≠ swapIdx4 k := fun h ↦ hk (by rw [h, swapIdx4_involutive])
    simp [swap4, hne]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma swap4_mul_self : swap4 * swap4 = 1 := by
  ext i j
  rw [swap4_mul_apply]
  simp only [swap4, Matrix.of_apply, swapIdx4_involutive, Matrix.one_apply, eq_comm]

private lemma isSymm_swap4 : swap4.IsSymm := by
  ext i j
  simp only [transpose_apply, swap4, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [swapIdx4]

private def swap4GL : GL (Fin 4) ℝ := ⟨swap4, swap4, swap4_mul_self, swap4_mul_self⟩

private lemma isUnit_swap4 : IsUnit swap4 := ⟨swap4GL, rfl⟩

private lemma forall_fin_four (P : Fin 4 → Prop) :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mul_diag4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) (i j : Fin 4) :
    (M * (Matrix.of fun a b : Fin 4 ↦ if a = b then d a else 0)) i j = M i j * d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hk; exact absurd (Finset.mem_univ _) hk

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
  calc W = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * W := (one_mul W).symm
    _ = ((↑(upperBlockGL T X)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix _ _ ℝ) *
          ((upperBlockGL T X : GL (Fin n ⊕ Fin n) ℝ) : Matrix _ _ ℝ) * W := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = ((↑(upperBlockGL T X)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix _ _ ℝ) *
          (((upperBlockGL T X : GL (Fin n ⊕ Fin n) ℝ) : Matrix _ _ ℝ) * W) := Matrix.mul_assoc _ _ _
    _ = ((↑(upperBlockGL T X)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix _ _ ℝ) * M *
          ((upperBlockGL T X : GL (Fin n ⊕ Fin n) ℝ) : Matrix _ _ ℝ) := by rw [h, Matrix.mul_assoc]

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
  have hmB1 : motionB1 M = B₁ := by
    rw [motionB1_def, hM, block11_fromBlocks, block21_fromBlocks, block22_fromBlocks, hB₁]
  have hmB2 : motionB2 M = B₂ := by
    rw [motionB2_def, hM, block11_fromBlocks, block12_fromBlocks, block21_fromBlocks,
      block22_fromBlocks, hB₂]
  have hres := satisfiesSecondOrderMotion_of_firstOrder (hm21 ▸ h21) h1st
  rwa [hmB1, hmB2] at hres

/-! ### Section 4.2: Interactive pair of PT-symmetric systems -/

/-- Damping/gain matrix $B_1(\gamma_1, \gamma_2) = \mathrm{diag}(-\gamma_1, \gamma_1, -\gamma_2,
\gamma_2)$ of the interactive pair. -/
def interactivePairB1 (γ₁ γ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then -γ₁ else if i = 1 then γ₁ else if i = 2 then -γ₂ else γ₂)
    else 0

@[simp]
theorem interactivePairB1_apply (γ₁ γ₂ : ℝ) (i j : Fin 4) :
    interactivePairB1 γ₁ γ₂ i j =
      if i = j then (if i = 0 then -γ₁ else if i = 1 then γ₁ else if i = 2 then -γ₂ else γ₂)
      else 0 := by rfl

/-- Coupling matrix $B_2(\lambda_1, \lambda_2)$ of the interactive pair. -/
def interactivePairB2 (lam₁ lam₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -lam₁
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -lam₂
    else 0

@[simp]
theorem interactivePairB2_apply (lam₁ lam₂ : ℝ) (i j : Fin 4) :
    interactivePairB2 lam₁ lam₂ i j =
      if i = j then -1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -lam₁
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -lam₂
      else 0 := by rfl

/-- Standard evolution matrix on `PhaseSpace 4` for the interactive pair. -/
def interactivePairMatrix (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  stdEvolutionMatrix (interactivePairB1 γ₁ γ₂) (interactivePairB2 lam₁ lam₂)

theorem interactivePairMatrix_def (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    interactivePairMatrix γ₁ γ₂ lam₁ lam₂ =
      stdEvolutionMatrix (interactivePairB1 γ₁ γ₂) (interactivePairB2 lam₁ lam₂) := by rfl

/-- Coordinate characterization of `SatisfiesSecondOrderMotion` for the interactive pair
$(x_1, y_1, x_2, y_2)$ matching `main.tex` eq. `\label{eq:interaction}`. -/
theorem satisfiesSecondOrderMotion_interactivePair_iff (γ₁ γ₂ lam₁ lam₂ : ℝ)
    (x : ℝ → Fin 4 → ℝ) :
    SatisfiesSecondOrderMotion (interactivePairB1 γ₁ γ₂) (interactivePairB2 lam₁ lam₂) x ↔
      ∃ x' x'' : ℝ → Fin 4 → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧ (∀ t, HasDerivAt x' (x'' t) t) ∧
        ∀ t,
          (x'' t 0 + γ₁ * x' t 0 + x t 0 = -lam₁ * x t 2 - lam₂ * x t 3) ∧
          (x'' t 1 - γ₁ * x' t 1 + x t 1 = -lam₂ * x t 2 - lam₁ * x t 3) ∧
          (x'' t 2 + γ₂ * x' t 2 + x t 2 = -lam₁ * x t 0 - lam₂ * x t 1) ∧
          (x'' t 3 - γ₂ * x' t 3 + x t 3 = -lam₂ * x t 0 - lam₁ * x t 1) := by
  rw [satisfiesSecondOrderMotion_iff]
  refine exists₂_congr fun x' x'' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ ?_
  simp only [funext_iff, Pi.sub_apply, Pi.zero_apply, forall_fin_four, mulVec_apply_eq_sum,
    Fin.sum_univ_four, interactivePairB1_apply, interactivePairB2_apply]
  norm_num
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Symplectic matrix of $\omega = \sum_{i=1}^2 (dp_i \wedge dy_i + dq_i \wedge dx_i) +
\gamma_1 dx_1 \wedge dy_1 + \gamma_2 dx_2 \wedge dy_2$ on `PhaseSpace 4`. -/
def interactivePairSymplecticMatrix (γ₁ γ₂ : ℝ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  fromBlocks 0
    (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2) then 1 else 0)
    (-Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2) then 1 else 0)
    (Matrix.of fun i j : Fin 4 ↦
      if i = 0 ∧ j = 1 then γ₁ else if i = 1 ∧ j = 0 then -γ₁
      else if i = 2 ∧ j = 3 then γ₂ else if i = 3 ∧ j = 2 then -γ₂ else 0)

theorem isAlternating_interactivePairSymplecticMatrix (γ₁ γ₂ : ℝ) :
    (interactivePairSymplecticMatrix γ₁ γ₂).IsAlternating := by
  have hs : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  rw [interactivePairSymplecticMatrix, hs]
  refine isAlternating_fromBlocks_symp isSymm_swap4 ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp

theorem isUnit_interactivePairSymplecticMatrix (γ₁ γ₂ : ℝ) :
    IsUnit (interactivePairSymplecticMatrix γ₁ γ₂) := by
  have hs : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  rw [interactivePairSymplecticMatrix, hs]
  exact isUnit_fromBlocks_symp swap4_mul_self

/-- Non-canonical symplectic form on `PhaseSpace 4` for the interactive pair. -/
noncomputable def interactivePairSymplecticForm (γ₁ γ₂ : ℝ) :
    TauCeti.SymplecticForm (PhaseSpace 4) :=
  symplecticFormOfMatrix (interactivePairSymplecticMatrix γ₁ γ₂)
    (isAlternating_interactivePairSymplecticMatrix γ₁ γ₂)
    (isUnit_interactivePairSymplecticMatrix γ₁ γ₂)

theorem interactivePairSymplecticForm_def (γ₁ γ₂ : ℝ) :
    interactivePairSymplecticForm γ₁ γ₂ = symplecticFormOfMatrix
      (interactivePairSymplecticMatrix γ₁ γ₂)
      (isAlternating_interactivePairSymplecticMatrix γ₁ γ₂)
      (isUnit_interactivePairSymplecticMatrix γ₁ γ₂) := by rfl

@[simp]
theorem symplecticMatrix_interactivePairSymplecticForm (γ₁ γ₂ : ℝ) :
    symplecticMatrix (interactivePairSymplecticForm γ₁ γ₂) =
      interactivePairSymplecticMatrix γ₁ γ₂ := by
  rw [interactivePairSymplecticForm_def, symplecticMatrix_symplecticFormOfMatrix]

private lemma inv_interactivePairSymplecticMatrix (γ₁ γ₂ : ℝ) :
    (interactivePairSymplecticMatrix γ₁ γ₂)⁻¹ =
      fromBlocks (Matrix.of fun i j : Fin 4 ↦
          if i = 0 ∧ j = 1 then -γ₁ else if i = 1 ∧ j = 0 then γ₁
          else if i = 2 ∧ j = 3 then -γ₂ else if i = 3 ∧ j = 2 then γ₂ else 0)
        (-swap4) swap4 0 := by
  have hs : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  rw [interactivePairSymplecticMatrix, hs, inv_fromBlocks_symp swap4_mul_self]
  congr 1; ext i j
  rw [Matrix.mul_assoc, swap4_mul_apply, mul_swap4_apply]
  fin_cases i <;> fin_cases j <;> simp [swapIdx4]

/-- Hessian matrix of the non-canonical Hamiltonian for the interactive pair. -/
def interactivePairS (lam₁ lam₂ : ℝ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  fromBlocks
    (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2) then 1 else 0)
    0 0
    (Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then lam₁
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then lam₂
      else 0)

/-- Non-canonical Hamiltonian $H = \sum_{i=1}^2 (p_i q_i + x_i y_i) +
\lambda_1 (x_1 y_2 + x_2 y_1) + \lambda_2 (x_1 x_2 + y_1 y_2)$ for the interactive pair. -/
noncomputable def interactivePairH (lam₁ lam₂ : ℝ) : PhaseSpace 4 → ℝ :=
  quadraticHamiltonian (interactivePairS lam₁ lam₂)

theorem interactivePairH_def (lam₁ lam₂ : ℝ) :
    interactivePairH lam₁ lam₂ = quadraticHamiltonian (interactivePairS lam₁ lam₂) := by rfl

theorem isSymm_interactivePairS (lam₁ lam₂ : ℝ) : (interactivePairS lam₁ lam₂).IsSymm := by
  have hs : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  rw [interactivePairS, hs]
  refine IsSymm.fromBlocks isSymm_swap4 transpose_zero ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem interactivePairH_apply (lam₁ lam₂ : ℝ) (ξ : PhaseSpace 4) :
    interactivePairH lam₁ lam₂ ξ =
      ξ (Sum.inl 0) * ξ (Sum.inl 1) + ξ (Sum.inl 2) * ξ (Sum.inl 3) +
        (ξ (Sum.inr 0) * ξ (Sum.inr 1) + ξ (Sum.inr 2) * ξ (Sum.inr 3)) +
        lam₁ * (ξ (Sum.inr 0) * ξ (Sum.inr 3) + ξ (Sum.inr 2) * ξ (Sum.inr 1)) +
        lam₂ * (ξ (Sum.inr 0) * ξ (Sum.inr 2) + ξ (Sum.inr 1) * ξ (Sum.inr 3)) := by
  rw [interactivePairH_def, interactivePairS, quad_fromBlocks_apply]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Fin.isValue]
  norm_num; ring

theorem hamiltonianVec_interactivePair (γ₁ γ₂ lam₁ lam₂ : ℝ) (ξ : PhaseSpace 4) :
    hamiltonianVec (interactivePairSymplecticForm γ₁ γ₂) (interactivePairH lam₁ lam₂) ξ =
      interactivePairMatrix γ₁ γ₂ lam₁ lam₂ *ᵥ ξ := by
  have hs : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  rw [interactivePairH_def,
    hamiltonianVec_quadraticHamiltonian (interactivePairSymplecticForm γ₁ γ₂)
      (isSymm_interactivePairS lam₁ lam₂),
    symplecticMatrix_interactivePairSymplecticForm, inv_interactivePairSymplecticMatrix,
    interactivePairS, hs, interactivePairMatrix_def, stdEvolutionMatrix_def, fromBlocks_multiply]
  congr 2
  · ext i j; simp only [Matrix.add_apply, mul_zero, mul_swap4_apply]
    fin_cases i <;> fin_cases j <;> simp [swapIdx4]
  · ext i j; simp only [Matrix.add_apply, mul_zero, Matrix.neg_apply, neg_mul, swap4_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [swapIdx4]
  · simp [swap4_mul_self]
  · simp

theorem allowsHamiltonian_interactivePairMatrix (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    AllowsHamiltonian (interactivePairMatrix γ₁ γ₂ lam₁ lam₂) := by
  rw [allowsHamiltonian_def]
  exact ⟨interactivePairSymplecticForm γ₁ γ₂, interactivePairS lam₁ lam₂,
    isSymm_interactivePairS lam₁ lam₂,
    fun ξ ↦ hamiltonianVec_interactivePair γ₁ γ₂ lam₁ lam₂ ξ⟩

theorem isConj_neg_interactivePairMatrix (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    IsConj (interactivePairMatrix γ₁ γ₂ lam₁ lam₂)
      (-interactivePairMatrix γ₁ γ₂ lam₁ lam₂) := by
  rw [interactivePairMatrix_def]
  refine isConj_neg_stdEvolutionMatrix swap4_mul_self ?_ ?_
  · ext i j; rw [swap4_mul_apply, neg_mul, Matrix.neg_apply, mul_swap4_apply]
    fin_cases i <;> fin_cases j <;> simp [swapIdx4]
  · ext i j; rw [swap4_mul_apply, mul_swap4_apply]
    fin_cases i <;> fin_cases j <;> simp [swapIdx4]

/-- Symmetric Hessian matrix for the canonical Hamiltonian of the interactive pair. -/
noncomputable def interactivePairCanS (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  fromBlocks
    (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2) then 1 else 0)
    (Matrix.of fun i j : Fin 4 ↦
      if i = j then (if i = 0 then -(γ₁ / 2) else if i = 1 then γ₁ / 2
        else if i = 2 then -(γ₂ / 2) else γ₂ / 2) else 0)
    (Matrix.of fun i j : Fin 4 ↦
      if i = j then (if i = 0 then -(γ₁ / 2) else if i = 1 then γ₁ / 2
        else if i = 2 then -(γ₂ / 2) else γ₂ / 2) else 0)
    (Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 - γ₁ ^ 2 / 4
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 - γ₂ ^ 2 / 4
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then lam₁
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then lam₂
      else 0)

/-- Canonical quadratic Hamiltonian on `PhaseSpace 4` for the interactive pair. -/
noncomputable def interactivePairCanH (γ₁ γ₂ lam₁ lam₂ : ℝ) : PhaseSpace 4 → ℝ :=
  quadraticHamiltonian (interactivePairCanS γ₁ γ₂ lam₁ lam₂)

theorem interactivePairCanH_def (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    interactivePairCanH γ₁ γ₂ lam₁ lam₂ =
      quadraticHamiltonian (interactivePairCanS γ₁ γ₂ lam₁ lam₂) := by rfl

theorem isSymm_interactivePairCanS (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    (interactivePairCanS γ₁ γ₂ lam₁ lam₂).IsSymm := by
  have hs : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  rw [interactivePairCanS, hs]
  refine IsSymm.fromBlocks isSymm_swap4 ?_ ?_
  · ext i j; by_cases h : i = j <;> simp [h, eq_comm]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

theorem interactivePairCanH_apply (γ₁ γ₂ lam₁ lam₂ : ℝ) (ξ : PhaseSpace 4) :
    interactivePairCanH γ₁ γ₂ lam₁ lam₂ ξ =
      ξ (Sum.inl 0) * ξ (Sum.inl 1) + (1 - (1 / 4 : ℝ) * γ₁ ^ 2) * (ξ (Sum.inr 0) * ξ (Sum.inr 1)) -
        (1 / 2 : ℝ) * γ₁ * (ξ (Sum.inl 0) * ξ (Sum.inr 0) - ξ (Sum.inl 1) * ξ (Sum.inr 1)) +
        (ξ (Sum.inl 2) * ξ (Sum.inl 3) +
          (1 - (1 / 4 : ℝ) * γ₂ ^ 2) * (ξ (Sum.inr 2) * ξ (Sum.inr 3)) -
          (1 / 2 : ℝ) * γ₂ * (ξ (Sum.inl 2) * ξ (Sum.inr 2) - ξ (Sum.inl 3) * ξ (Sum.inr 3))) +
        lam₁ * (ξ (Sum.inr 0) * ξ (Sum.inr 3) + ξ (Sum.inr 1) * ξ (Sum.inr 2)) +
        lam₂ * (ξ (Sum.inr 0) * ξ (Sum.inr 2) + ξ (Sum.inr 1) * ξ (Sum.inr 3)) := by
  rw [interactivePairCanH_def, interactivePairCanS, quad_fromBlocks_apply]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Fin.isValue]; norm_num; ring

theorem allowsCanonicalHamiltonian_interactivePair_can (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    AllowsCanonicalHamiltonian (fromBlocks 0 (-1) 1 0 * interactivePairCanS γ₁ γ₂ lam₁ lam₂) :=
  (allowsCanonicalHamiltonian_iff _).mpr
    ⟨interactivePairCanS γ₁ γ₂ lam₁ lam₂, isSymm_interactivePairCanS γ₁ γ₂ lam₁ lam₂, rfl⟩

theorem isPConj_interactivePairMatrix_canonical (γ₁ γ₂ lam₁ lam₂ : ℝ) :
    IsPConj (interactivePairMatrix γ₁ γ₂ lam₁ lam₂)
      (fromBlocks 0 (-1) 1 0 * interactivePairCanS γ₁ γ₂ lam₁ lam₂) := by
  let d : Fin 4 → ℝ := fun i ↦
    if i = 0 then -(γ₁ / 2) else if i = 1 then γ₁ / 2 else if i = 2 then -(γ₂ / 2) else γ₂ / 2
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then d i else 0
  have hs11 : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  have hX : (Matrix.of fun i j : Fin 4 ↦
      if i = j then (if i = 0 then -(γ₁ / 2) else if i = 1 then γ₁ / 2
        else if i = 2 then -(γ₂ / 2) else γ₂ / 2) else 0) = X := rfl
  have hT : (swap4GL : Matrix (Fin 4) (Fin 4) ℝ) = swap4 := rfl
  refine isPConj_of_mul_eq swap4GL X ?_
  rw [coe_upperBlockGL, hT, interactivePairMatrix_def, stdEvolutionMatrix_def, interactivePairCanS,
    hs11, hX, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
  simp only [zero_mul, one_mul, zero_add, add_zero, neg_one_mul, mul_zero, mul_one]
  congr 1
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, swap4_mul_apply, mul_swap4_apply,
      mul_swap4_apply]
    fin_cases i <;> fin_cases j <;> simp [swapIdx4, X, d] <;> ring
  · ext i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, swap4_mul_apply]
    simp_rw [show X = Matrix.of fun a b : Fin 4 ↦ if a = b then d a else 0 from rfl,
      mul_diag4_apply]
    fin_cases i <;> fin_cases j <;> simp [swapIdx4, d] <;> ring

theorem satisfiesSecondOrderMotion_of_interactivePairCanonical (γ₁ γ₂ lam₁ lam₂ : ℝ)
    {ξ : ℝ → PhaseSpace 4}
    (hξ : ∀ t, HasDerivAt ξ (hamiltonianVec (canonicalSymplecticForm 4)
      (interactivePairCanH γ₁ γ₂ lam₁ lam₂) (ξ t)) t) :
    SatisfiesSecondOrderMotion (interactivePairB1 γ₁ γ₂) (interactivePairB2 lam₁ lam₂)
      (fun t ↦ positionCoord (ξ t)) := by
  let d : Fin 4 → ℝ := fun i ↦
    if i = 0 then -(γ₁ / 2) else if i = 1 then γ₁ / 2 else if i = 2 then -(γ₂ / 2) else γ₂ / 2
  let s12 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then d i else 0
  let s22 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 - γ₁ ^ 2 / 4
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 - γ₂ ^ 2 / 4
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then lam₁
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then lam₂
    else 0
  have hs11 : (Matrix.of fun i j : Fin 4 ↦
      if j = (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2)
      then (1 : ℝ) else 0) = swap4 := rfl
  have hs12 : (Matrix.of fun i j : Fin 4 ↦
      if i = j then (if i = 0 then -(γ₁ / 2) else if i = 1 then γ₁ / 2
        else if i = 2 then -(γ₂ / 2) else γ₂ / 2) else 0) = s12 := rfl
  have hS : interactivePairCanS γ₁ γ₂ lam₁ lam₂ = fromBlocks swap4 s12 s12 s22 := by
    rw [interactivePairCanS, hs11, hs12]
  have hinv : swap4⁻¹ = swap4 := inv_eq_right_inv swap4_mul_self
  refine satisfiesSecondOrderMotion_of_canonical_blocks hS
    (isSymm_interactivePairCanS γ₁ γ₂ lam₁ lam₂) isUnit_swap4 ?_ ?_ hξ
  · rw [hinv]; ext i j
    simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, swap4_mul_apply, mul_swap4_apply]
    fin_cases i <;> fin_cases j <;> simp [swapIdx4, s12, d] <;> ring
  · rw [hinv]; ext i j
    simp only [Matrix.sub_apply, Matrix.mul_neg, Matrix.neg_apply, s12, mul_diag4_apply,
      swap4_mul_apply, mul_swap4_apply, s22]
    fin_cases i <;> fin_cases j <;> simp [swap4, swapIdx4, d] <;> ring

end Papers.arxiv_2406_10925
