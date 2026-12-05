module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Joshi, Helena Šmigoc, "Arbitrarily
   Finely Divisible Matrices", arXiv:2409.11125, https://arxiv.org/abs/2409.11125. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11125.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Parametric Rank-Two Block Family and Sufficiency (`arXiv:2409.11125`, Section 7)

Formalizes `\eqref{eq:matrix_rank2}`, its algebraic/stochastic/spectral properties, and the
sufficiency direction of Theorem `\label{thm:rank2}` from Priyanka Joshi and Helena Šmigoc,
*Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Sum-reindexing and parametric rank-two block family**: `sumFinEquiv`, `reindexSum`, and
  `rankTwoBlockMatrix α μ w v` implementing `\eqref{eq:matrix_rank2}`.
* **Semigroup law, powers, row-stochasticity, and irreducibility**: `rankTwoBlockMatrix_mul`,
  `rankTwoBlockMatrix_pow`, `rankTwoBlockMatrix_mulVec_one`,
  `rankTwoBlockMatrix_mem_rowStochastic_iff`, and `isIrreducible_rankTwoBlockMatrix_of_lt_one`.
* **Rank and spectrum**: `charpoly_map_ofReal`, `rank_rankTwoBlockMatrix`,
  `charpoly_rankTwoBlockMatrix`, and `nonzeroSpectrum_rankTwoBlockMatrix_map_ofReal`.
* **Sufficiency direction of Theorem 7.1**: `stochasticRootExponents_rankTwoBlockMatrix_of_pos`,
  `stochasticRootExponents_rankTwoBlockMatrix_of_neg_alpha_one`,
  `stochasticRootExponents_eq_posNat_of_isPermSimilar_rankTwo`, and
  `stochasticRootExponents_eq_odd_of_isPermSimilar_rankTwo`.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 1. Sum-reindexing and the rank-two block family -/

section RankTwoDef

/-- Canonical equivalence `Fin n₁ ⊕ Fin n₂ ≃ Fin n` induced by `h : n₁ + n₂ = n`. -/
def sumFinEquiv {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- Reindex a two-block square matrix on `Fin n₁ ⊕ Fin n₂` to `Fin n` along `h : n₁ + n₂ = n`. -/
def reindexSum {n₁ n₂ n : ℕ} {R : Type*} (h : n₁ + n₂ = n)
    (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) : Matrix (Fin n) (Fin n) R :=
  M.reindex (sumFinEquiv h) (sumFinEquiv h)

theorem reindexSum_def {n₁ n₂ n : ℕ} {R : Type*} (h : n₁ + n₂ = n)
    (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) :
    reindexSum h M = M.reindex (sumFinEquiv h) (sumFinEquiv h) := rfl

theorem reindexSum_pow {n₁ n₂ n : ℕ} {R : Type*} [Semiring R] (h : n₁ + n₂ = n)
    (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) (c : ℕ) :
    (reindexSum h M) ^ c = reindexSum h (M ^ c) :=
  (map_pow (Matrix.reindexRingEquiv R (sumFinEquiv h)) M c).symm

theorem reindexSum_mem_rowStochastic_iff {n₁ n₂ n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (h : n₁ + n₂ = n) (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) :
    reindexSum h M ∈ rowStochastic R (Fin n) ↔ M ∈ rowStochastic R (Fin n₁ ⊕ Fin n₂) :=
  reindex_mem_rowStochastic_iff

theorem reindexSum_isIrreducible_iff {n₁ n₂ n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    (h : n₁ + n₂ = n) (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) :
    (reindexSum h M).IsIrreducible ↔ M.IsIrreducible :=
  isIrreducible_reindex_iff (sumFinEquiv h) M

theorem reindexSum_rank {n₁ n₂ n : ℕ} {R : Type*} [CommSemiring R] (h : n₁ + n₂ = n)
    (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) :
    (reindexSum h M).rank = M.rank :=
  rank_reindex (sumFinEquiv h) (sumFinEquiv h) M

theorem reindexSum_charpoly {n₁ n₂ n : ℕ} {R : Type*} [CommRing R] (h : n₁ + n₂ = n)
    (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) :
    (reindexSum h M).charpoly = M.charpoly :=
  charpoly_reindex (sumFinEquiv h) M

/-- Parametric rank-two block family `B(α, μ)` from `\eqref{eq:matrix_rank2}` of `arXiv:2409.11125`:
`((1 + α)⁻¹) • fromBlocks ((α + μ) • vecMulVec 1 w) ((1 - μ) • vecMulVec 1 v)
  ((α * (1 - μ)) • vecMulVec 1 w) ((1 + α * μ) • vecMulVec 1 v)`. -/
noncomputable def rankTwoBlockMatrix {n₁ n₂ : ℕ} (α μ : ℝ) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  (1 + α)⁻¹ • Matrix.fromBlocks
    ((α + μ) • Matrix.vecMulVec 1 w) ((1 - μ) • Matrix.vecMulVec 1 v)
    ((α * (1 - μ)) • Matrix.vecMulVec 1 w) ((1 + α * μ) • Matrix.vecMulVec 1 v)

theorem rankTwoBlockMatrix_def {n₁ n₂ : ℕ} (α μ : ℝ) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) :
    rankTwoBlockMatrix α μ w v =
      (1 + α)⁻¹ • Matrix.fromBlocks
        ((α + μ) • Matrix.vecMulVec 1 w) ((1 - μ) • Matrix.vecMulVec 1 v)
        ((α * (1 - μ)) • Matrix.vecMulVec 1 w) ((1 + α * μ) • Matrix.vecMulVec 1 v) := rfl

@[simp, grind =]
theorem rankTwoBlockMatrix_apply_inl_inl {n₁ n₂ : ℕ} (α μ : ℝ) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ)
    (i j : Fin n₁) :
    rankTwoBlockMatrix α μ w v (Sum.inl i) (Sum.inl j) = (1 + α)⁻¹ * ((α + μ) * w j) := by
  simp [rankTwoBlockMatrix_def]

@[simp, grind =]
theorem rankTwoBlockMatrix_apply_inl_inr {n₁ n₂ : ℕ} (α μ : ℝ) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ)
    (i : Fin n₁) (j : Fin n₂) :
    rankTwoBlockMatrix α μ w v (Sum.inl i) (Sum.inr j) = (1 + α)⁻¹ * ((1 - μ) * v j) := by
  simp [rankTwoBlockMatrix_def]

@[simp, grind =]
theorem rankTwoBlockMatrix_apply_inr_inl {n₁ n₂ : ℕ} (α μ : ℝ) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ)
    (i : Fin n₂) (j : Fin n₁) :
    rankTwoBlockMatrix α μ w v (Sum.inr i) (Sum.inl j) = (1 + α)⁻¹ * (α * (1 - μ) * w j) := by
  simp [rankTwoBlockMatrix_def]

@[simp, grind =]
theorem rankTwoBlockMatrix_apply_inr_inr {n₁ n₂ : ℕ} (α μ : ℝ) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ)
    (i j : Fin n₂) :
    rankTwoBlockMatrix α μ w v (Sum.inr i) (Sum.inr j) = (1 + α)⁻¹ * ((1 + α * μ) * v j) := by
  simp [rankTwoBlockMatrix_def]

end RankTwoDef

/-! ### 2. Semigroup law, powers, and row-stochasticity -/

section RankTwoAlgebra

/-- Multiplicative semigroup law `B(α, μ₁) * B(α, μ₂) = B(α, μ₁ * μ₂)` when `1 + α ≠ 0` and
`∑ i, w i = ∑ j, v j = 1`. -/
theorem rankTwoBlockMatrix_mul {n₁ n₂ : ℕ} {α : ℝ} (hα : 1 + α ≠ 0) (μ₁ μ₂ : ℝ)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    rankTwoBlockMatrix α μ₁ w v * rankTwoBlockMatrix α μ₂ w v =
      rankTwoBlockMatrix α (μ₁ * μ₂) w v := by
  have hsum_w : ∀ a b u : ℝ, ∑ x : Fin n₁, (1 + α)⁻¹ * (a * w x) * ((1 + α)⁻¹ * (b * u)) =
      (1 + α)⁻¹ * (1 + α)⁻¹ * (a * b * u) := fun a b u ↦ by
    calc _ = (1 + α)⁻¹ * (1 + α)⁻¹ * (a * b * u) * ∑ x : Fin n₁, w x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [hw, mul_one]
  have hsum_v : ∀ a b u : ℝ, ∑ x : Fin n₂, (1 + α)⁻¹ * (a * v x) * ((1 + α)⁻¹ * (b * u)) =
      (1 + α)⁻¹ * (1 + α)⁻¹ * (a * b * u) := fun a b u ↦ by
    calc _ = (1 + α)⁻¹ * (1 + α)⁻¹ * (a * b * u) * ∑ x : Fin n₂, v x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [hv, mul_one]
  ext p q; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases p with i | i <;> rcases q with j | j <;>
    · simp only [rankTwoBlockMatrix_apply_inl_inl, rankTwoBlockMatrix_apply_inl_inr,
        rankTwoBlockMatrix_apply_inr_inl, rankTwoBlockMatrix_apply_inr_inr]
      rw [hsum_w, hsum_v]; field_simp [hα]; ring

/-- Positive integer power law `B(α, μ) ^ c = B(α, μ ^ c)` for `1 ≤ c`. -/
theorem rankTwoBlockMatrix_pow {n₁ n₂ : ℕ} {α : ℝ} (hα : 1 + α ≠ 0) (μ : ℝ)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    {c : ℕ} (hc : 1 ≤ c) :
    (rankTwoBlockMatrix α μ w v) ^ c = rankTwoBlockMatrix α (μ ^ c) w v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih (by omega), rankTwoBlockMatrix_mul hα _ _ hw hv, ← pow_succ]

/-- Every `rankTwoBlockMatrix α μ w v` has row sums equal to `1` when `1 + α ≠ 0` and
`∑ i, w i = ∑ j, v j = 1`. -/
theorem rankTwoBlockMatrix_mulVec_one {n₁ n₂ : ℕ} {α : ℝ} (hα : 1 + α ≠ 0) (μ : ℝ)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    rankTwoBlockMatrix α μ w v *ᵥ 1 = 1 := by
  ext p; rcases p with i | i <;>
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, rankTwoBlockMatrix_apply_inl_inl,
        rankTwoBlockMatrix_apply_inl_inr, rankTwoBlockMatrix_apply_inr_inl,
        rankTwoBlockMatrix_apply_inr_inr, Pi.one_apply, mul_one, ← Finset.mul_sum, hw, hv,
        ← mul_add]
      field_simp [hα]; ring

/-- Row-stochasticity criterion for `rankTwoBlockMatrix α μ w v` (`0 < α`, `1 ≤ n₁`, `1 ≤ n₂`,
`w, v > 0` normalized): `B(α, μ) ∈ rowStochastic` iff `max (-α) (-α⁻¹) ≤ μ ∧ μ ≤ 1`. -/
theorem rankTwoBlockMatrix_mem_rowStochastic_iff {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {α : ℝ} (hα : 0 < α) (μ : ℝ) {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hv_pos : ∀ j, 0 < v j)
    (hw_sum : ∑ i, w i = 1) (hv_sum : ∑ j, v j = 1) :
    rankTwoBlockMatrix α μ w v ∈ rowStochastic ℝ (Fin n₁ ⊕ Fin n₂) ↔
      max (-α) (-α⁻¹) ≤ μ ∧ μ ≤ 1 := by
  have h1α : 0 < 1 + α := by linarith
  have hinv : 0 < (1 + α)⁻¹ := inv_pos.mpr h1α
  let i₀ : Fin n₁ := ⟨0, hn₁⟩; let j₀ : Fin n₂ := ⟨0, hn₂⟩
  rw [mem_rowStochastic]
  refine ⟨fun ⟨hnn, _⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have e11 := hnn (Sum.inl i₀) (Sum.inl i₀); simp only [rankTwoBlockMatrix_apply_inl_inl] at e11
    have e12 := hnn (Sum.inl i₀) (Sum.inr j₀); simp only [rankTwoBlockMatrix_apply_inl_inr] at e12
    have e22 := hnn (Sum.inr j₀) (Sum.inr j₀); simp only [rankTwoBlockMatrix_apply_inr_inr] at e22
    have h11 := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right e11 hinv) (hw_pos i₀)
    have h12 := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right e12 hinv) (hv_pos j₀)
    have h22 := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right e22 hinv) (hv_pos j₀)
    have hneg_inv : -α⁻¹ ≤ μ := by
      have : 0 ≤ α⁻¹ * (1 + α * μ) := mul_nonneg (inv_nonneg.mpr hα.le) h22
      have : α⁻¹ * (1 + α * μ) = α⁻¹ + μ := by
        rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      linarith
    exact ⟨max_le (by linarith) hneg_inv, by linarith⟩
  · refine ⟨fun p q ↦ ?_, rankTwoBlockMatrix_mulVec_one h1α.ne' μ hw_sum hv_sum⟩
    have hneg_α : -α ≤ μ := le_trans (le_max_left _ _) hlo
    have hneg_inv : -α⁻¹ ≤ μ := le_trans (le_max_right _ _) hlo
    have h22_nn : 0 ≤ 1 + α * μ := by
      have : 0 ≤ α * (α⁻¹ + μ) := mul_nonneg hα.le (by linarith)
      have : α * (α⁻¹ + μ) = 1 + α * μ := by rw [mul_add, mul_inv_cancel₀ hα.ne']
      linarith
    rcases p with i | i <;> rcases q with j | j
    · simp only [rankTwoBlockMatrix_apply_inl_inl]
      exact mul_nonneg hinv.le (mul_nonneg (by linarith) (hw_pos j).le)
    · simp only [rankTwoBlockMatrix_apply_inl_inr]
      exact mul_nonneg hinv.le (mul_nonneg (by linarith) (hv_pos j).le)
    · simp only [rankTwoBlockMatrix_apply_inr_inl]
      exact mul_nonneg hinv.le (mul_nonneg (mul_nonneg hα.le (by linarith)) (hw_pos j).le)
    · simp only [rankTwoBlockMatrix_apply_inr_inr]
      exact mul_nonneg hinv.le (mul_nonneg h22_nn (hv_pos j).le)

/-- When `μ < 1` (and `max (-α) (-α⁻¹) ≤ μ`, `0 < α`), `rankTwoBlockMatrix α μ w v` is
irreducible because the off-diagonal blocks are strictly positive. -/
theorem isIrreducible_rankTwoBlockMatrix_of_lt_one {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {α : ℝ} (hα : 0 < α) {μ : ℝ} (hlo : max (-α) (-α⁻¹) ≤ μ) (hhi : μ < 1)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw_pos : ∀ i, 0 < w i) (hv_pos : ∀ j, 0 < v j)
    (hw_sum : ∑ i, w i = 1) (hv_sum : ∑ j, v j = 1) :
    (rankTwoBlockMatrix α μ w v).IsIrreducible := by
  let B := rankTwoBlockMatrix α μ w v
  have hsto :=
    (rankTwoBlockMatrix_mem_rowStochastic_iff hn₁ hn₂ hα μ hw_pos hv_pos hw_sum hv_sum).mpr
      ⟨hlo, hhi.le⟩
  rw [isIrreducible_iff_forall_hasAccess hsto.1]
  have hinv : 0 < (1 + α)⁻¹ := inv_pos.mpr (by linarith)
  have h12 : ∀ (i : Fin n₁) (j : Fin n₂), 0 < B (Sum.inl i) (Sum.inr j) := fun i j ↦ by
    simp only [B, rankTwoBlockMatrix_apply_inl_inr]
    exact mul_pos hinv (mul_pos (by linarith) (hv_pos j))
  have h21 : ∀ (i : Fin n₂) (j : Fin n₁), 0 < B (Sum.inr i) (Sum.inl j) := fun i j ↦ by
    simp only [B, rankTwoBlockMatrix_apply_inr_inl]
    exact mul_pos hinv (mul_pos (mul_pos hα (by linarith)) (hw_pos j))
  let i₀ : Fin n₁ := ⟨0, hn₁⟩; let j₀ : Fin n₂ := ⟨0, hn₂⟩
  intro p q; rcases p with i | i <;> rcases q with j | j
  · refine ⟨2, by omega, ?_⟩; rw [sq, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (h12 i j₀) (h21 j₀ j))
      (Finset.single_le_sum (f := fun x ↦ B (Sum.inl i) x * B x (Sum.inl j))
        (fun x _ ↦ mul_nonneg (hsto.1 _ _) (hsto.1 _ _)) (Finset.mem_univ (Sum.inr j₀)))
  · exact ⟨1, le_rfl, by rw [pow_one]; exact h12 i j⟩
  · exact ⟨1, le_rfl, by rw [pow_one]; exact h21 i j⟩
  · refine ⟨2, by omega, ?_⟩; rw [sq, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (h21 i i₀) (h12 i₀ j))
      (Finset.single_le_sum (f := fun x ↦ B (Sum.inr i) x * B x (Sum.inr j))
        (fun x _ ↦ mul_nonneg (hsto.1 _ _) (hsto.1 _ _)) (Finset.mem_univ (Sum.inl i₀)))

end RankTwoAlgebra

/-! ### 3. Rank and spectrum of `rankTwoBlockMatrix` -/

section RankTwoSpectrum

lemma charpoly_map_ofReal {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  Matrix.charpoly_map M Complex.ofRealHom

lemma map_ofReal_pow {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ) (c : ℕ) :
    (M ^ c).map Complex.ofReal = (M.map Complex.ofReal) ^ c := by
  induction c with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply]

private lemma rankTwoBlockMatrix_mulVec_decomp {n₁ n₂ : ℕ} (α μ : ℝ)
    (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (x : Fin n₁ ⊕ Fin n₂ → ℝ) :
    (rankTwoBlockMatrix α μ w v).mulVecLin x =
      ((1 + α)⁻¹ * ((α + μ) * (w ⬝ᵥ fun j ↦ x (Sum.inl j)) +
        (1 - μ) * (v ⬝ᵥ fun j ↦ x (Sum.inr j)))) •
          Sum.elim (fun _ : Fin n₁ ↦ (1 : ℝ)) (fun _ : Fin n₂ ↦ (0 : ℝ)) +
      ((1 + α)⁻¹ * (α * (1 - μ) * (w ⬝ᵥ fun j ↦ x (Sum.inl j)) +
        (1 + α * μ) * (v ⬝ᵥ fun j ↦ x (Sum.inr j)))) •
          Sum.elim (fun _ : Fin n₁ ↦ (0 : ℝ)) (fun _ : Fin n₂ ↦ (1 : ℝ)) := by
  have hw_fac : ∀ c : ℝ, ∑ j : Fin n₁, (1 + α)⁻¹ * (c * w j) * x (Sum.inl j) =
      (1 + α)⁻¹ * (c * (w ⬝ᵥ fun j ↦ x (Sum.inl j))) := fun c ↦ by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hv_fac : ∀ c : ℝ, ∑ j : Fin n₂, (1 + α)⁻¹ * (c * v j) * x (Sum.inr j) =
      (1 + α)⁻¹ * (c * (v ⬝ᵥ fun j ↦ x (Sum.inr j))) := fun c ↦ by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext p; rcases p with i | i <;>
    · simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
        rankTwoBlockMatrix_apply_inl_inl, rankTwoBlockMatrix_apply_inl_inr,
        rankTwoBlockMatrix_apply_inr_inl, rankTwoBlockMatrix_apply_inr_inr,
        Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
      rw [hw_fac, hv_fac]; dsimp only [dotProduct]; ring

/-- When `1 ≤ n₁`, `1 ≤ n₂`, `0 < α`, `w, v > 0`, and `μ ≠ 0`, `rankTwoBlockMatrix α μ w v` has
rank `2`. -/
theorem rank_rankTwoBlockMatrix {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {α : ℝ} (hα : 0 < α) {μ : ℝ} (hμ : μ ≠ 0) {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hv_pos : ∀ j, 0 < v j) :
    (rankTwoBlockMatrix α μ w v).rank = 2 := by
  let i₀ : Fin n₁ := ⟨0, hn₁⟩; let j₀ : Fin n₂ := ⟨0, hn₂⟩
  let b₁ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let b₂ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hle : (rankTwoBlockMatrix α μ w v).rank ≤ 2 := by
    have hsub : LinearMap.range (rankTwoBlockMatrix α μ w v).mulVecLin ≤
        Submodule.span ℝ (Set.range ![b₁, b₂]) := by
      rintro _ ⟨x, rfl⟩; rw [rankTwoBlockMatrix_mulVec_decomp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hcard : (Set.range ![b₁, b₂]).toFinset.card ≤ 2 := by
      rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)
    exact le_trans (Submodule.finrank_mono hsub)
      (le_trans (finrank_span_le_card (Set.range ![b₁, b₂])) hcard)
  have hge : 2 ≤ (rankTwoBlockMatrix α μ w v).rank := by
    let B := rankTwoBlockMatrix α μ w v
    let c₁ : LinearMap.range B.mulVecLin := ⟨B *ᵥ Pi.single (Sum.inl i₀) 1, ⟨_, rfl⟩⟩
    let c₂ : LinearMap.range B.mulVecLin := ⟨B *ᵥ Pi.single (Sum.inr j₀) 1, ⟨_, rfl⟩⟩
    have hli : LinearIndependent ℝ ![c₁, c₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hc1_0 : (c₁ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inl i₀) = (1 + α)⁻¹ * ((α + μ) * w i₀) := by
        simp [c₁, mulVec, dotProduct, Pi.single_apply, B]
      have hc1_1 : (c₁ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inr j₀) =
          (1 + α)⁻¹ * (α * (1 - μ) * w i₀) := by
        simp [c₁, mulVec, dotProduct, Pi.single_apply, B]
      have hc2_0 : (c₂ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inl i₀) = (1 + α)⁻¹ * ((1 - μ) * v j₀) := by
        simp [c₂, mulVec, dotProduct, Pi.single_apply, B]
      have hc2_1 : (c₂ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inr j₀) =
          (1 + α)⁻¹ * ((1 + α * μ) * v j₀) := by
        simp [c₂, mulVec, dotProduct, Pi.single_apply, B]
      have h0 : g 0 * (c₁ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inl i₀) +
          g 1 * (c₂ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inl i₀) = 0 := by
        have h := congrArg (fun (x : LinearMap.range B.mulVecLin) ↦ x.1 (Sum.inl i₀)) hg
        simpa [Fin.sum_univ_two] using h
      have h1 : g 0 * (c₁ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inr j₀) +
          g 1 * (c₂ : Fin n₁ ⊕ Fin n₂ → ℝ) (Sum.inr j₀) = 0 := by
        have h := congrArg (fun (x : LinearMap.range B.mulVecLin) ↦ x.1 (Sum.inr j₀)) hg
        simpa [Fin.sum_univ_two] using h
      rw [hc1_0, hc2_0] at h0; rw [hc1_1, hc2_1] at h1
      have h1α : 1 + α ≠ 0 := by linarith
      have hdet : ((1 + α)⁻¹ * ((α + μ) * w i₀)) * ((1 + α)⁻¹ * ((1 + α * μ) * v j₀)) -
          ((1 + α)⁻¹ * ((1 - μ) * v j₀)) * ((1 + α)⁻¹ * (α * (1 - μ) * w i₀)) ≠ 0 := by
        have hfac : (1 + α)⁻¹ * ((α + μ) * w i₀) * ((1 + α)⁻¹ * ((1 + α * μ) * v j₀)) -
            (1 + α)⁻¹ * ((1 - μ) * v j₀) * ((1 + α)⁻¹ * (α * (1 - μ) * w i₀)) =
              w i₀ * v j₀ * μ := by
          have h1' : (α + μ) * (1 + α * μ) - (1 - μ) * (α * (1 - μ)) =
              (1 + α) * (1 + α) * μ := by ring
          calc _ = (1 + α)⁻¹ * (1 + α)⁻¹ * (w i₀ * v j₀) *
                  ((α + μ) * (1 + α * μ) - (1 - μ) * (α * (1 - μ))) := by ring
            _ = (1 + α)⁻¹ * (1 + α)⁻¹ * (w i₀ * v j₀) * ((1 + α) * (1 + α) * μ) := by rw [h1']
            _ = w i₀ * v j₀ * μ := by field_simp [h1α]
        rw [hfac]; exact mul_ne_zero (mul_ne_zero (hw_pos i₀).ne' (hv_pos j₀).ne') hμ
      have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
        linear_combination ((1 + α)⁻¹ * ((1 + α * μ) * v j₀)) * h0 -
          ((1 + α)⁻¹ * ((1 - μ) * v j₀)) * h1)).resolve_right hdet
      have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
        linear_combination -((1 + α)⁻¹ * (α * (1 - μ) * w i₀)) * h0 +
          ((1 + α)⁻¹ * ((α + μ) * w i₀)) * h1)).resolve_right hdet
      intro i; fin_cases i <;> assumption
    simpa [Matrix.rank] using hli.fintype_card_le_finrank
  omega

/-- Characteristic polynomial of `rankTwoBlockMatrix α μ w v` when `1 ≤ n₁`, `1 ≤ n₂`,
`1 + α ≠ 0`, and `∑ i, w i = ∑ j, v j = 1`. -/
theorem charpoly_rankTwoBlockMatrix {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {α : ℝ} (hα : 1 + α ≠ 0) (μ : ℝ) {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ}
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    (rankTwoBlockMatrix α μ w v).charpoly = (X - 1) * (X - C μ) * X ^ (n₁ + n₂ - 2) := by
  let B := rankTwoBlockMatrix α μ w v
  let b₁ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let b₂ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let W : Submodule ℝ (Fin n₁ ⊕ Fin n₂ → ℝ) := Submodule.span ℝ (Set.range ![b₁, b₂])
  have hli : LinearIndependent ℝ ![b₁, b₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congrFun hg (Sum.inl ⟨0, hn₁⟩); have h1 := congrFun hg (Sum.inr ⟨0, hn₂⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, b₁, b₂, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero,
      add_zero, zero_add, Pi.zero_apply] at h0 h1
    intro i; fin_cases i <;> assumption
  let basW : Module.Basis (Fin 2) ℝ W := Module.Basis.span hli
  have hb₁_mul : B.mulVecLin b₁ =
      ((1 + α)⁻¹ * (α + μ)) • b₁ + ((1 + α)⁻¹ * (α * (1 - μ))) • b₂ := by
    ext p; rcases p with i | i <;>
      simp [B, b₁, b₂, mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.mul_sum, hw]
  have hb₂_mul : B.mulVecLin b₂ =
      ((1 + α)⁻¹ * (1 - μ)) • b₁ + ((1 + α)⁻¹ * (1 + α * μ)) • b₂ := by
    ext p; rcases p with i | i <;>
      simp [B, b₁, b₂, mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.mul_sum, hv]
  have hrange : LinearMap.range B.mulVecLin ≤ W := by
    rintro _ ⟨x, rfl⟩; change rankTwoBlockMatrix α μ w v *ᵥ x ∈ W
    rw [← mulVecLin_apply, rankTwoBlockMatrix_mulVec_decomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hW_inv : W ≤ W.comap B.mulVecLin := fun x _ ↦ hrange ⟨x, rfl⟩
  rw [← Matrix.charpoly_mulVecLin B,
    LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W B.mulVecLin hW_inv]
  have hrest : (B.mulVecLin.restrict hW_inv).charpoly = (X - 1) * (X - C μ) := by
    rw [← LinearMap.charpoly_toMatrix _ basW, Matrix.charpoly_fin_two,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    let M := LinearMap.toMatrix basW basW (B.mulVecLin.restrict hW_inv)
    have hbas0 : (basW 0 : Fin n₁ ⊕ Fin n₂ → ℝ) = b₁ :=
      congrArg Subtype.val (Module.Basis.span_apply hli 0)
    have hbas1 : (basW 1 : Fin n₁ ⊕ Fin n₂ → ℝ) = b₂ :=
      congrArg Subtype.val (Module.Basis.span_apply hli 1)
    have h0 : B.mulVecLin.restrict hW_inv (basW 0) =
        ((1 + α)⁻¹ * (α + μ)) • basW 0 + ((1 + α)⁻¹ * (α * (1 - μ))) • basW 1 := by
      ext p
      change (B.mulVecLin (basW 0 : Fin n₁ ⊕ Fin n₂ → ℝ)) p =
        ((1 + α)⁻¹ * (α + μ)) * (basW 0 : Fin n₁ ⊕ Fin n₂ → ℝ) p +
          ((1 + α)⁻¹ * (α * (1 - μ))) * (basW 1 : Fin n₁ ⊕ Fin n₂ → ℝ) p
      rw [hbas0, hbas1]; exact congrFun hb₁_mul p
    have h1 : B.mulVecLin.restrict hW_inv (basW 1) =
        ((1 + α)⁻¹ * (1 - μ)) • basW 0 + ((1 + α)⁻¹ * (1 + α * μ)) • basW 1 := by
      ext p
      change (B.mulVecLin (basW 1 : Fin n₁ ⊕ Fin n₂ → ℝ)) p =
        ((1 + α)⁻¹ * (1 - μ)) * (basW 0 : Fin n₁ ⊕ Fin n₂ → ℝ) p +
          ((1 + α)⁻¹ * (1 + α * μ)) * (basW 1 : Fin n₁ ⊕ Fin n₂ → ℝ) p
      rw [hbas0, hbas1]; exact congrFun hb₂_mul p
    have hM00 : M 0 0 = (1 + α)⁻¹ * (α + μ) := by simp [M, LinearMap.toMatrix_apply, h0]
    have hM10 : M 1 0 = (1 + α)⁻¹ * (α * (1 - μ)) := by simp [M, LinearMap.toMatrix_apply, h0]
    have hM01 : M 0 1 = (1 + α)⁻¹ * (1 - μ) := by simp [M, LinearMap.toMatrix_apply, h1]
    have hM11 : M 1 1 = (1 + α)⁻¹ * (1 + α * μ) := by simp [M, LinearMap.toMatrix_apply, h1]
    change X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) = (X - 1) * (X - C μ)
    rw [hM00, hM01, hM10, hM11]
    have htr : (1 + α)⁻¹ * (α + μ) + (1 + α)⁻¹ * (1 + α * μ) = 1 + μ := by
      rw [← mul_add, show (α + μ) + (1 + α * μ) = (1 + α) * (1 + μ) by ring,
        inv_mul_cancel_left₀ hα]
    have hdet : (1 + α)⁻¹ * (α + μ) * ((1 + α)⁻¹ * (1 + α * μ)) -
        (1 + α)⁻¹ * (1 - μ) * ((1 + α)⁻¹ * (α * (1 - μ))) = μ := by
      have hnum : (α + μ) * (1 + α * μ) - (1 - μ) * (α * (1 - μ)) = (1 + α) * (1 + α) * μ := by
        ring
      calc _ = (1 + α)⁻¹ * (1 + α)⁻¹ * ((α + μ) * (1 + α * μ) - (1 - μ) * (α * (1 - μ))) := by ring
        _ = (1 + α)⁻¹ * (1 + α)⁻¹ * ((1 + α) * (1 + α) * μ) := by rw [hnum]
        _ = μ := by field_simp [hα]
    rw [htr, hdet]; simp only [map_add, C_1]; ring
  have hquot_zero : W.mapQ W B.mulVecLin hW_inv = 0 := by
    ext x; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hrange ⟨_, rfl⟩)
  have hdim_Q : Module.finrank ℝ ((Fin n₁ ⊕ Fin n₂ → ℝ) ⧸ W) = n₁ + n₂ - 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    simp only [Module.finrank_eq_card_basis basW, Module.finrank_pi, Fintype.card_sum,
      Fintype.card_fin] at hadd; omega
  rw [hrest, hquot_zero, LinearMap.charpoly_zero, hdim_Q]

/-- Nonzero complex spectrum of `rankTwoBlockMatrix α μ w v` is `{1, (μ : ℂ)}` when `μ ≠ 0`. -/
theorem nonzeroSpectrum_rankTwoBlockMatrix_map_ofReal {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {α : ℝ} (hα : 1 + α ≠ 0) {μ : ℝ} (hμ0 : μ ≠ 0)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    nonzeroSpectrum ((rankTwoBlockMatrix α μ w v).map Complex.ofReal) = {1, (μ : ℂ)} := by
  have hchar : ((rankTwoBlockMatrix α μ w v).map Complex.ofReal).charpoly =
      (X - 1) * (X - C (μ : ℂ)) * X ^ (n₁ + n₂ - 2) := by
    rw [charpoly_map_ofReal, charpoly_rankTwoBlockMatrix hn₁ hn₂ hα μ hw hv]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  ext z; rw [mem_nonzeroSpectrum, hchar]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow, mul_eq_zero, sub_eq_zero,
    pow_eq_zero_iff', Finset.mem_insert, Finset.mem_singleton]
  have hμC0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
  refine ⟨by rintro ⟨hz0, (rfl | rfl) | ⟨rfl, _⟩⟩ <;>
    [exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hz0], ?_⟩
  rintro (rfl | rfl)
  · exact ⟨one_ne_zero, Or.inl (Or.inl rfl)⟩
  · exact ⟨hμC0, Or.inl (Or.inr rfl)⟩

end RankTwoSpectrum

/-! ### 4. Sufficiency direction of Theorem 7.1 -/

section RankTwoSufficiency

private lemma charpoly_pow_roots_end {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (c : ℕ) :
    (f ^ c).charpoly.roots = f.charpoly.roots.map (fun z : ℂ ↦ z ^ c) := by
  generalize hdim : Module.finrank ℂ V = d
  induction d generalizing V with
  | zero =>
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
    rw [Subsingleton.elim (f ^ c) 0, Subsingleton.elim f 0, LinearMap.charpoly_zero, hdim]; simp
  | succ m ih =>
    have hpos : 0 < Module.finrank ℂ V := by omega
    have _ : Nontrivial V := Module.finrank_pos_iff.mp hpos
    have hdeg : f.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (LinearMap.charpoly_monic f).ne_zero,
        LinearMap.charpoly_natDegree]; exact Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨μ, hroot⟩ := IsAlgClosed.exists_root f.charpoly hdeg
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly
      (f := f) (μ := μ)).mpr hroot).exists_hasEigenvector
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range ![v])
    have hfv : f v = μ • v := hv.apply_eq_smul
    have hfpow : ∀ k : ℕ, (f ^ k) v = (μ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ j ihj => rw [pow_succ, mul_apply_eq_comp, hfv, map_smul, ihj, smul_smul, ← pow_succ']
    have hW_invk : ∀ k : ℕ, W ≤ W.comap (f ^ k) := fun k x hx ↦ by
      rw [Submodule.mem_comap]
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
        (by simpa [W, Matrix.range_cons, Matrix.range_empty] using hx)
      rw [map_smul, hfpow k]
      exact Submodule.smul_mem W _ (Submodule.smul_mem W _ (Submodule.subset_span ⟨0, rfl⟩))
    have hliW : LinearIndependent ℂ ![v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hg
      intro i; fin_cases i; exact (smul_eq_zero.mp hg).resolve_right hv.2
    let basW : Module.Basis (Fin 1) ℂ W := Module.Basis.span hliW
    have hbas0 : (basW 0 : V) = v := congrArg Subtype.val (Module.Basis.span_apply hliW 0)
    have hrestk : ∀ k : ℕ, ((f ^ k).restrict (hW_invk k)).charpoly = X - C (μ ^ k) := fun k ↦ by
      rw [← LinearMap.charpoly_toMatrix _ basW, Matrix.charpoly, Matrix.det_fin_one]
      have h0 : (f ^ k).restrict (hW_invk k) (basW 0) = (μ ^ k) • basW 0 := by
        ext; change ((f ^ k) (basW 0 : V)) = (μ ^ k) • (basW 0 : V); rw [hbas0]; exact hfpow k
      simp [LinearMap.toMatrix_apply, h0]
    have hW_inv1 : W ≤ W.comap f := by simpa [pow_one] using hW_invk 1
    have hmapQ_pow : W.mapQ W (f ^ c) (hW_invk c) = (W.mapQ W f hW_inv1) ^ c := by
      clear ih
      induction c with
      | zero => ext x; simp
      | succ k ihk =>
        ext x
        have hstep : (f ^ (k + 1)) x = f ((f ^ k) x) := by rw [pow_succ', mul_apply_eq_comp]
        have h1 : W.mapQ W (f ^ (k + 1)) (hW_invk (k + 1)) (W.mkQ x) =
            W.mapQ W f hW_inv1 (W.mapQ W (f ^ k) (hW_invk k) (W.mkQ x)) :=
          congrArg W.mkQ hstep
        dsimp only [LinearMap.comp_apply]
        rw [h1, ihk, pow_succ', mul_apply_eq_comp]
    have hdimQ : Module.finrank ℂ (V ⧸ W) = m := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_eq_card_basis basW, Fintype.card_fin] at hadd; omega
    have hcp1 : f.charpoly = (X - C μ) * (W.mapQ W f hW_inv1).charpoly := by
      have hmapQ1 : W.mapQ W (f ^ 1) (hW_invk 1) = W.mapQ W f hW_inv1 := by
        ext x; simp
      calc f.charpoly = (f ^ 1).charpoly := by rw [pow_one]
        _ = ((f ^ 1).restrict (hW_invk 1)).charpoly * (W.mapQ W (f ^ 1) (hW_invk 1)).charpoly :=
            LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W (f ^ 1) (hW_invk 1)
        _ = (X - C μ) * (W.mapQ W f hW_inv1).charpoly := by rw [hrestk 1, pow_one, hmapQ1]
    have hcpc : (f ^ c).charpoly =
        (X - C (μ ^ c)) * ((W.mapQ W f hW_inv1) ^ c).charpoly := by
      rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W (f ^ c) (hW_invk c),
        hrestk c, hmapQ_pow]
    have hne1 := mul_ne_zero (X_sub_C_ne_zero μ)
      (LinearMap.charpoly_monic (W.mapQ W f hW_inv1)).ne_zero
    have hnec := mul_ne_zero (X_sub_C_ne_zero (μ ^ c))
      (LinearMap.charpoly_monic ((W.mapQ W f hW_inv1) ^ c)).ne_zero
    rw [hcpc, Polynomial.roots_mul hnec, Polynomial.roots_X_sub_C,
      ih (W.mapQ W f hW_inv1) hdimQ,
      hcp1, Polynomial.roots_mul hne1, Polynomial.roots_X_sub_C, Multiset.map_add,
      Multiset.map_singleton]

lemma charpoly_pow_roots_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (c : ℕ) :
    (B ^ c).charpoly.roots = B.charpoly.roots.map (fun z : ℂ ↦ z ^ c) := by
  have hmul : (B ^ c).mulVecLin = B.mulVecLin ^ c := by
    induction c with
    | zero => ext x i; simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih]; rfl
  rw [← Matrix.charpoly_mulVecLin, ← Matrix.charpoly_mulVecLin, hmul]
  exact charpoly_pow_roots_end B.mulVecLin c

lemma rootMultiplicity_map_ofReal_conj (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).rootMultiplicity (star z) =
      (p.map Complex.ofRealHom).rootMultiplicity z := by
  by_cases hp : p = 0; · simp [hp]
  have hpC : p.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hp
  have hfix : (p.map Complex.ofRealHom).map (starRingEnd ℂ) = p.map Complex.ofRealHom := by
    rw [Polynomial.map_map]; congr 1; ext x; simp
  have hmul_symm : ∀ w : ℂ, (p.map Complex.ofRealHom).rootMultiplicity w ≤
      (p.map Complex.ofRealHom).rootMultiplicity (star w) := fun w ↦ by
    have hdvd := Polynomial.map_dvd (starRingEnd ℂ)
      (Polynomial.pow_rootMultiplicity_dvd (p.map Complex.ofRealHom) w)
    rw [hfix, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hdvd
    exact (Polynomial.le_rootMultiplicity_iff hpC).mpr hdvd
  exact le_antisymm (by simpa [star_star] using hmul_symm (star z)) (hmul_symm z)

/-- When `0 < α` and `0 < lam ≤ 1`, every positive natural number `c ≥ 1` belongs to
`stochasticRootExponents (rankTwoBlockMatrix α lam w v)`. -/
theorem stochasticRootExponents_rankTwoBlockMatrix_of_pos {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {α : ℝ} (hα : 0 < α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw_pos : ∀ i, 0 < w i) (hv_pos : ∀ j, 0 < v j)
    (hw_sum : ∑ i, w i = 1) (hv_sum : ∑ j, v j = 1) :
    stochasticRootExponents (rankTwoBlockMatrix α lam w v) = posNat := by
  ext c; simp only [mem_stochasticRootExponents, mem_posNat]
  refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, ?_⟩⟩
  have h1α : 1 + α ≠ 0 := by linarith
  let μ : ℝ := lam ^ ((c : ℝ)⁻¹)
  have hlo : max (-α) (-α⁻¹) ≤ μ := le_trans
    (max_le (neg_nonpos.mpr hα.le) (neg_nonpos.mpr (inv_nonneg.mpr hα.le)))
    (Real.rpow_pos_of_pos hlam0 _).le
  refine ⟨rankTwoBlockMatrix α μ w v,
    (rankTwoBlockMatrix_mem_rowStochastic_iff hn₁ hn₂ hα μ hw_pos hv_pos hw_sum hv_sum).mpr
      ⟨hlo, Real.rpow_le_one hlam0.le hlam1 (inv_nonneg.mpr (Nat.cast_nonneg c))⟩, ?_⟩
  rw [rankTwoBlockMatrix_pow h1α μ hw_sum hv_sum hc]; congr 1; dsimp only [μ]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- No even exponent can lie in `realRootExponents A` (nor `stochasticRootExponents A`) when `A`
has a negative real eigenvalue `lam < 0` of odd algebraic multiplicity. -/
theorem not_even_mem_realRootExponents_of_odd_algMult_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ}
    {lam : ℝ} (hlam : lam < 0) (hodd : Odd (algMult (lam : ℂ) (A.map Complex.ofReal)))
    {c : ℕ} (heven : Even c) :
    c ∉ realRootExponents A := by
  classical
  rintro ⟨_, B, _, hpow⟩
  let BC : Matrix ι ι ℂ := B.map Complex.ofReal
  have hchar_pow : (A.map Complex.ofReal).charpoly.roots =
      BC.charpoly.roots.map (fun z : ℂ ↦ z ^ c) := by
    rw [← hpow, map_ofReal_pow, charpoly_pow_roots_matrix BC c]
  have hmult_eq : algMult (lam : ℂ) (A.map Complex.ofReal) =
      Multiset.countP (fun z : ℂ ↦ z ^ c = (lam : ℂ)) BC.charpoly.roots := by
    rw [algMult_def, ← Polynomial.count_roots, hchar_pow]
    induction BC.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | @cons z m ihm =>
      rw [Multiset.map_cons, Multiset.count_cons, Multiset.countP_cons, ihm]
      by_cases hz : z ^ c = (lam : ℂ)
      · simp [hz]
      · simp [hz, Ne.symm hz]
  let S : Finset ℂ := BC.charpoly.roots.toFinset.filter (fun z : ℂ ↦ z ^ c = (lam : ℂ))
  have hno_real : ∀ z ∈ S, star z ≠ z := fun z hz hstar ↦ by
    have hz_pow : z ^ c = (lam : ℂ) := (Finset.mem_filter.mp hz).2
    have him : z.im = 0 := by have him' := congrArg Complex.im hstar; simp at him'; linarith
    obtain ⟨k, rfl⟩ := heven
    rw [show z = (z.re : ℂ) from Complex.ext rfl him, ← Complex.ofReal_pow,
      Complex.ofReal_inj] at hz_pow
    have hnonneg : 0 ≤ z.re ^ (k + k) := by rw [← two_mul, pow_mul']; exact sq_nonneg _
    linarith
  have hcount_star : ∀ z : ℂ, BC.charpoly.roots.count (star z) = BC.charpoly.roots.count z :=
    fun z ↦ by
      rw [Polynomial.count_roots, Polynomial.count_roots, charpoly_map_ofReal]
      exact rootMultiplicity_map_ofReal_conj B.charpoly z
  have hstar_mem : ∀ z ∈ S, star z ∈ S := fun z hz ↦ by
    obtain ⟨hz_root, hz_pow⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Multiset.mem_toFinset, ← Multiset.count_pos] at hz_root ⊢; rwa [hcount_star]
    · rw [← star_pow, hz_pow, Complex.star_def, Complex.conj_ofReal]
  have hsum_S : algMult (lam : ℂ) (A.map Complex.ofReal) =
      ∑ z ∈ S, BC.charpoly.roots.count z := by
    rw [hmult_eq, Multiset.countP_eq_card_filter]
    have hfilter_eq : Multiset.filter (fun z : ℂ ↦ z ^ c = (lam : ℂ)) BC.charpoly.roots =
        S.val.bind (fun z ↦ Multiset.replicate (BC.charpoly.roots.count z) z) := by
      ext w; rw [Multiset.count_filter, Multiset.count_bind]
      by_cases hw : w ^ c = (lam : ℂ)
      · rw [ite_eq_left hw]
        by_cases hmem : w ∈ BC.charpoly.roots
        · have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, hw⟩
          change _ = ∑ z ∈ S, Multiset.count w (Multiset.replicate (BC.charpoly.roots.count z) z)
          rw [Finset.sum_eq_single w]
          · simp
          · intro b _ hbw; rw [Multiset.count_replicate, ite_eq_right hbw]
          · intro hnot; exact absurd hwS hnot
        · rw [Multiset.count_eq_zero.mpr hmem]; symm
          change ∑ z ∈ S, Multiset.count w (Multiset.replicate (BC.charpoly.roots.count z) z) = 0
          exact Finset.sum_eq_zero fun b hb ↦ by
            have hbw : b ≠ w := fun h ↦
              hmem (h ▸ Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
            rw [Multiset.count_replicate, ite_eq_right hbw]
      · rw [ite_eq_right hw]; symm
        change ∑ z ∈ S, Multiset.count w (Multiset.replicate (BC.charpoly.roots.count z) z) = 0
        exact Finset.sum_eq_zero fun b hb ↦ by
          have hbw : b ≠ w := fun h ↦ hw (h ▸ (Finset.mem_filter.mp hb).2)
          rw [Multiset.count_replicate, ite_eq_right hbw]
    rw [hfilter_eq, Multiset.card_bind]; simp [Finset.sum_map_val]
  have heven_sum : Even (∑ z ∈ S, BC.charpoly.roots.count z) := by
    let S_pos : Finset ℂ := S.filter (fun z : ℂ ↦ 0 < z.im)
    have hpart : S = S_pos ∪ S_pos.image star := by
      ext z; simp only [S_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_or_gt_of_ne
            (fun him : z.im = 0 ↦ hno_real z hz (Complex.ext rfl (by simp [him]))) with h | h
        · exact Or.inr ⟨star z, ⟨hstar_mem z hz, by simpa using h⟩, star_star z⟩
        · exact Or.inl ⟨hz, h⟩
      · rcases h with ⟨hz, _⟩ | ⟨w, ⟨hw, _⟩, rfl⟩
        · exact hz
        · exact hstar_mem w hw
    have hdisj : Disjoint S_pos (S_pos.image star) := by
      rw [Finset.disjoint_left]; intro z hz hmem
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
      have h1 := (Finset.mem_filter.mp hz).2; have h2 := (Finset.mem_filter.mp hw).2
      simp at h1; linarith
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ star_injective h)]
    simp_rw [hcount_star, ← Finset.sum_add_distrib, ← two_mul]
    exact Finset.even_sum (f := fun z ↦ 2 * BC.charpoly.roots.count z) (fun _ _ ↦ even_two_mul _)
  rw [hsum_S] at hodd; exact Nat.not_even_iff_odd.mpr hodd heven_sum

/-- When `-1 ≤ lam < 0` and `α = 1`, `stochasticRootExponents (rankTwoBlockMatrix 1 lam w v)`
equals `arithProgNat 2 1` (the set of odd positive integers). -/
theorem stochasticRootExponents_rankTwoBlockMatrix_of_neg_alpha_one {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {lam : ℝ} (hlam_lo : -1 ≤ lam) (hlam0 : lam < 0)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw_pos : ∀ i, 0 < w i) (hv_pos : ∀ j, 0 < v j)
    (hw_sum : ∑ i, w i = 1) (hv_sum : ∑ j, v j = 1) :
    stochasticRootExponents (rankTwoBlockMatrix 1 lam w v) = arithProgNat 2 1 := by
  have h1α : (1 : ℝ) + 1 ≠ 0 := by norm_num
  have hchar : ((rankTwoBlockMatrix 1 lam w v).map Complex.ofReal).charpoly =
      (X - 1) * (X - C (lam : ℂ)) * X ^ (n₁ + n₂ - 2) := by
    rw [charpoly_map_ofReal, charpoly_rankTwoBlockMatrix hn₁ hn₂ h1α lam hw_sum hv_sum]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  have hmult : algMult (lam : ℂ) ((rankTwoBlockMatrix 1 lam w v).map Complex.ofReal) = 1 := by
    rw [algMult_def, hchar]
    have hne12 : (X - 1 : ℂ[X]) * (X - C (lam : ℂ)) ≠ 0 :=
      mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℂ)) (X_sub_C_ne_zero _)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne12 (pow_ne_zero _ X_ne_zero)),
      Polynomial.rootMultiplicity_mul hne12]
    have hlamC1 : (lam : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hm1 : (X - 1 : ℂ[X]).rootMultiplicity (lam : ℂ) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [sub_eq_zero, hlamC1])
    have hm3 : (X ^ (n₁ + n₂ - 2) : ℂ[X]).rootMultiplicity (lam : ℂ) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [Complex.ofReal_ne_zero.mpr hlam0.ne])
    rw [hm1, Polynomial.rootMultiplicity_X_sub_C, hm3]; simp
  ext c; simp only [arithProgNat_two_one_eq_odd, Set.mem_ofPred_eq, mem_stochasticRootExponents]
  constructor
  · rintro ⟨hc, R, _, hpow⟩
    by_contra hnot_odd
    have heven : Even c := Nat.not_odd_iff_even.mp hnot_odd
    exact not_even_mem_realRootExponents_of_odd_algMult_neg
      (A := rankTwoBlockMatrix 1 lam w v) (lam := lam) hlam0
      (by rw [hmult]; exact odd_one) heven ⟨hc, R, Set.mem_univ _, hpow⟩
  · rintro ⟨k, rfl⟩
    refine ⟨by omega, ?_⟩
    let pos_lam : ℝ := -lam
    have hpos_lam : 0 < pos_lam := by dsimp [pos_lam]; linarith
    let μ : ℝ := -(pos_lam ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹))
    have hpos_rpow : 0 < pos_lam ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos_lam _
    have hle1 : pos_lam ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one hpos_lam.le (by dsimp [pos_lam]; linarith)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hlo : max (-(1 : ℝ)) (-(1 : ℝ)⁻¹) ≤ μ := by
      have hmax : max (-(1 : ℝ)) (-(1 : ℝ)⁻¹) = -1 := by norm_num
      rw [hmax]; dsimp [μ]; linarith
    refine ⟨rankTwoBlockMatrix 1 μ w v,
      (rankTwoBlockMatrix_mem_rowStochastic_iff hn₁ hn₂ zero_lt_one μ hw_pos hv_pos hw_sum
        hv_sum).mpr ⟨hlo, by dsimp [μ]; linarith⟩, ?_⟩
    rw [rankTwoBlockMatrix_pow h1α μ hw_sum hv_sum (by omega)]; congr 1; dsimp only [μ]
    rw [Odd.neg_pow ⟨k, rfl⟩, ← Real.rpow_natCast, ← Real.rpow_mul hpos_lam.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    dsimp [pos_lam]; ring

private lemma stochasticRootExponents_reindexSum {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n)
    (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    stochasticRootExponents (reindexSum h M) = stochasticRootExponents M := by
  ext c; simp only [mem_stochasticRootExponents, and_congr_right_iff]; intro _
  refine ⟨fun ⟨B, hB, hpow⟩ ↦ ⟨B.reindex (sumFinEquiv h).symm (sumFinEquiv h).symm,
      reindex_mem_rowStochastic hB, ?_⟩,
    fun ⟨B, hB, hpow⟩ ↦ ⟨reindexSum h B, (reindexSum_mem_rowStochastic_iff h B).mpr hB,
      by rw [reindexSum_pow, hpow]⟩⟩
  have hp := (map_pow (Matrix.reindexRingEquiv ℝ (sumFinEquiv h).symm) B c).symm
  change (B.reindex (sumFinEquiv h).symm (sumFinEquiv h).symm) ^ c =
    (B ^ c).reindex (sumFinEquiv h).symm (sumFinEquiv h).symm at hp
  rw [hp, hpow, reindexSum_def]; ext x y; simp

/-- Sufficiency (`0 < lam ≤ 1`, `0 < α`) for
`IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v))`. -/
theorem stochasticRootExponents_eq_posNat_of_isPermSimilar_rankTwo {n₁ n₂ n : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h : n₁ + n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℝ} {α lam : ℝ} (hα : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw_pos : ∀ i, 0 < w i) (hv_pos : ∀ j, 0 < v j)
    (hw_sum : ∑ i, w i = 1) (hv_sum : ∑ j, v j = 1)
    (hsim : IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v))) :
    stochasticRootExponents A = posNat := by
  rw [isPermSimilar_stochasticRootExponents_eq hsim, stochasticRootExponents_reindexSum]
  exact stochasticRootExponents_rankTwoBlockMatrix_of_pos hn₁ hn₂ hα hlam0 hlam1
    hw_pos hv_pos hw_sum hv_sum

/-- Sufficiency (`-1 ≤ lam < 0`, `α = 1`) for
`IsPermSimilar A (reindexSum h (rankTwoBlockMatrix 1 lam w v))`. -/
theorem stochasticRootExponents_eq_odd_of_isPermSimilar_rankTwo {n₁ n₂ n : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h : n₁ + n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hlam_lo : -1 ≤ lam) (hlam0 : lam < 0)
    {w : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hw_pos : ∀ i, 0 < w i) (hv_pos : ∀ j, 0 < v j)
    (hw_sum : ∑ i, w i = 1) (hv_sum : ∑ j, v j = 1)
    (hsim : IsPermSimilar A (reindexSum h (rankTwoBlockMatrix 1 lam w v))) :
    stochasticRootExponents A = arithProgNat 2 1 := by
  rw [isPermSimilar_stochasticRootExponents_eq hsim, stochasticRootExponents_reindexSum]
  exact stochasticRootExponents_rankTwoBlockMatrix_of_neg_alpha_one hn₁ hn₂ hlam_lo hlam0
    hw_pos hv_pos hw_sum hv_sum

end RankTwoSufficiency

/-! ### 5. Spectral and eigenvector lemmas for rank-two stochastic matrices -/

section RankTwoSpectralHelpers

lemma abs_le_one_of_isRoot_charpoly_of_mem_rowStochastic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n))
    {lam : ℝ} (hroot : A.charpoly.IsRoot lam) : |lam| ≤ 1 := by
  rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
  obtain ⟨u, hu⟩ := hroot.exists_hasEigenvector
  have hAu : A *ᵥ u = lam • u := hu.apply_eq_smul
  have _ : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hu.2 (Subsingleton.elim _ _)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |u i|)
    Finset.univ_nonempty
  have hpos : 0 < |u i₀| := by
    by_contra hle; push Not at hle
    exact hu.2 (funext fun i ↦ abs_nonpos_iff.mp (le_trans (hi₀ i (Finset.mem_univ i)) hle))
  have hbound : |lam| * |u i₀| ≤ 1 * |u i₀| := by
    calc |lam| * |u i₀| = |∑ j, A i₀ j * u j| := by
          have := congrFun hAu i₀
          simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at this; rw [this, abs_mul]
      _ ≤ ∑ j : Fin n, |A i₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, A i₀ j * |u i₀| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hA)]
          exact mul_le_mul_of_nonneg_left
            (hi₀ j (Finset.mem_univ j)) (nonneg_of_mem_rowStochastic hA)
      _ = 1 * |u i₀| := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hA i₀]
  exact le_of_mul_le_mul_right hbound hpos

lemma irreducible_right_one_eig_const {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hP_irr : P.IsIrreducible)
    {u : ι → ℝ} (hu : P *ᵥ u = u) (i j : ι) : u i = u j := by
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let y : ι → ℝ := fun k ↦ u k - m₀
  have hy_eig : P *ᵥ y = (1 : ℝ) • y := by
    rw [show y = u - m₀ • 1 from funext fun k ↦ by simp [y], Matrix.mulVec_sub,
      Matrix.mulVec_smul, hu, one_vecMul_of_mem_rowStochastic hP, one_smul]
  have hy0 : y = 0 := by
    by_contra hne0
    obtain ⟨c, _, hc_eq⟩ := hP_irr.exists_pos_eq_smul_of_mulVec_eq_smul (v := (1 : ι → ℝ))
      (fun _ ↦ zero_lt_one) (by rw [one_smul]; exact one_vecMul_of_mem_rowStochastic hP)
      (fun k ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ k))) hne0 hy_eig
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    have h0 := congrFun hc_eq k_min; simp [hk_min] at h0; linarith
  have hi0 := congrFun hy0 i; have hj0 := congrFun hy0 j; dsimp [y] at hi0 hj0; linarith

lemma irreducible_left_one_eig_smul_stationary {ι : Type*} [Fintype ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} {π₀ : ι → ℝ}
    (hπ₀ : IsStationaryDist P π₀) (hπ₀_uniq : ∀ u, IsStationaryDist P u → u = π₀)
    {y : ι → ℝ} (hyP : y ᵥ* P = y) : ∃ b : ℝ, y = b • π₀ := by
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty π₀
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hπ₀.1 i
  let M : ℝ := w_min⁻¹ * (∑ i, |y i| + 1)
  have hM_pos : 0 < M := mul_pos (inv_pos.mpr hw_min_pos)
    (by have : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith)
  let z : ι → ℝ := fun i ↦ y i + M * π₀ i
  have hz_pos : ∀ i, 0 < z i := fun i ↦ by
    have hle1 : |y i| ≤ ∑ k, |y k| :=
      Finset.single_le_sum (f := fun k ↦ |y k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hneg : -(∑ k, |y k|) ≤ y i := by linarith [neg_abs_le (y i)]
    have hMw : ∑ k, |y k| + 1 ≤ M * π₀ i := by
      calc ∑ k, |y k| + 1 = M * w_min := by dsimp [M]; field_simp [hw_min_pos.ne']
        _ ≤ M * π₀ i := mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hM_pos.le
    dsimp [z]; linarith
  have hz_sum_pos : 0 < ∑ i, z i := Finset.sum_pos (fun i _ ↦ hz_pos i) Finset.univ_nonempty
  let z_norm : ι → ℝ := (∑ i, z i)⁻¹ • z
  have hz_stat : IsStationaryDist P z_norm := by
    refine ⟨fun i ↦ mul_pos (inv_pos.mpr hz_sum_pos) (hz_pos i), ?_, ?_⟩
    · simp only [z_norm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hz_sum_pos.ne'
    · dsimp only [z_norm]; rw [Matrix.smul_vecMul]; congr 1
      rw [show z = y + M • π₀ from rfl, Matrix.add_vecMul, Matrix.smul_vecMul, hyP, hπ₀.2.2]
  have hz_eq_π := hπ₀_uniq z_norm hz_stat
  refine ⟨(∑ i, z i) - M, funext fun i ↦ ?_⟩
  have hi := congrFun hz_eq_π i; simp only [z_norm, Pi.smul_apply, smul_eq_mul] at hi
  have hzi : z i = (∑ k, z k) * π₀ i := by
    calc z i = (∑ k, z k) * ((∑ k, z k)⁻¹ * z i) := by field_simp [hz_sum_pos.ne']
      _ = (∑ k, z k) * π₀ i := by rw [hi]
  dsimp [z] at hzi; simp only [Pi.smul_apply, smul_eq_mul]; linarith

lemma abs_mulVec_eq_of_neg_one_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L ∈ rowStochastic ℝ ι) {π : ι → ℝ} (hπ : IsStationaryDist L π)
    {z : ι → ℝ} (hz : L *ᵥ z = (-1 : ℝ) • z) :
    L *ᵥ (fun p ↦ |z p|) = fun p ↦ |z p| := by
  let za : ι → ℝ := fun p ↦ |z p|
  have hle : ∀ p, za p ≤ (L *ᵥ za) p := fun p ↦ by
    have hp : (L *ᵥ z) p = -z p := by simpa using congrFun hz p
    calc za p = |(L *ᵥ z) p| := by rw [hp, abs_neg]
      _ ≤ ∑ q, |L p q * z q| := Finset.abs_sum_le_sum_abs _ _
      _ = (L *ᵥ za) p := Finset.sum_congr rfl fun q _ ↦ by
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hL)]
  have hsum0 : ∑ p, π p * ((L *ᵥ za) p - za p) = 0 := by
    have h1 : ∑ p, π p * (L *ᵥ za) p = ∑ p, π p * za p := by
      change π ⬝ᵥ (L *ᵥ za) = π ⬝ᵥ za; rw [Matrix.dotProduct_mulVec, hπ.2.2]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
  ext p
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    mul_nonneg (hπ.1 q).le (sub_nonneg.mpr (hle q))).mp hsum0 p (Finset.mem_univ p)
  have hdiff0 := (mul_eq_zero.mp hterm).resolve_left (hπ.1 p).ne'; linarith

lemma simple_real_eig_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A' : Matrix ι ι ℝ} {lam : ℝ} (hmlam : algMult (lam : ℂ) (A'.map Complex.ofReal) = 1)
    {u : ι → ℝ} (hu_ne : u ≠ 0) (hu : A' *ᵥ u = lam • u)
    (y : ι → ℝ) (hy : A' *ᵥ y = lam • y) : ∃ s : ℝ, y = s • u := by
  by_contra hnot; push Not at hnot
  have hliR : LinearIndependent ℝ ![u, y] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne; apply hnot (-(g 1)⁻¹ * g 0)
      funext p; have hp := congrFun hg p
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
      calc y p = (g 1)⁻¹ * (g 1 * y p) := by field_simp [hg1_ne]
        _ = -(g 1)⁻¹ * g 0 * u p := by linear_combination (g 1)⁻¹ * hp
    have hg0 : g 0 = 0 := by
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hu_ne
      have hgp := congrFun hg p
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hg1, zero_mul, add_zero, Pi.zero_apply] at hgp
      exact (mul_eq_zero.mp hgp).resolve_right hp
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> assumption
  let fC : Fin 2 → (ι → ℂ) := ![fun p ↦ (u p : ℂ), fun p ↦ (y p : ℂ)]
  have hliC : LinearIndependent ℂ fC := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hre : ∑ j : Fin 2, (g j).re • ![u, y] j = 0 := by
      funext p; simpa [Fin.sum_univ_two, fC] using congrArg Complex.re (congrFun hg p)
    have him : ∑ j : Fin 2, (g j).im • ![u, y] j = 0 := by
      funext p; simpa [Fin.sum_univ_two, fC] using congrArg Complex.im (congrFun hg p)
    intro i; exact Complex.ext (Fintype.linearIndependent_iff.mp hliR _ hre i)
      (Fintype.linearIndependent_iff.mp hliR _ him i)
  have hsubC : Submodule.span ℂ (Set.range fC) ≤
      rightGenEigenspace (lam : ℂ) (A'.map Complex.ofReal) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    refine mem_rightGenEigenspace_of_mulVec_eq_smul ?_; ext p; fin_cases i
    · simpa [fC, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hu p)
    · simpa [fC, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hy p)
  have hle2 := Submodule.finrank_mono hsubC
  rw [finrank_span_eq_card hliC, finrank_rightGenEigenspace_eq_algMult, hmlam] at hle2
  simp at hle2

lemma rankTwo_entry_of_invariant_dual_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A' : Matrix ι ι ℝ} (hA'_rank : A'.rank = 2)
    {u₁ u₂ φ₁ φ₂ : ι → ℝ} (hli : LinearIndependent ℝ ![u₁, u₂])
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    (hAu₁ : A' *ᵥ u₁ = a₁₁ • u₁ + a₂₁ • u₂) (hAu₂ : A' *ᵥ u₂ = a₁₂ • u₁ + a₂₂ • u₂)
    (hφ₁A : φ₁ ᵥ* A' = a₁₁ • φ₁ + a₁₂ • φ₂) (hφ₂A : φ₂ ᵥ* A' = a₂₁ • φ₁ + a₂₂ • φ₂)
    (h11 : φ₁ ⬝ᵥ u₁ = 1) (h12 : φ₁ ⬝ᵥ u₂ = 0)
    (h21 : φ₂ ⬝ᵥ u₁ = 0) (h22 : φ₂ ⬝ᵥ u₂ = 1) (p q : ι) :
    A' p q = (φ₁ ⬝ᵥ Pi.single q 1) * (a₁₁ * u₁ p + a₂₁ * u₂ p) +
      (φ₂ ⬝ᵥ Pi.single q 1) * (a₁₂ * u₁ p + a₂₂ * u₂ p) := by
  let d : ℝ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  let E : Submodule ℝ (ι → ℝ) := Submodule.span ℝ (Set.range ![u₁, u₂])
  have hE_le : E ≤ LinearMap.range A'.mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · refine ⟨d⁻¹ • (a₂₂ • u₁ - a₂₁ • u₂), ?_⟩
      change A' *ᵥ (d⁻¹ • (a₂₂ • u₁ - a₂₁ • u₂)) = u₁
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hAu₁, hAu₂]
      funext k; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      calc d⁻¹ * (a₂₂ * (a₁₁ * u₁ k + a₂₁ * u₂ k) - a₂₁ * (a₁₂ * u₁ k + a₂₂ * u₂ k))
          = (d⁻¹ * (a₁₁ * a₂₂ - a₁₂ * a₂₁)) * u₁ k := by ring
        _ = u₁ k := by dsimp [d]; rw [inv_mul_cancel₀ hdet, one_mul]
    · refine ⟨d⁻¹ • (-a₁₂ • u₁ + a₁₁ • u₂), ?_⟩
      change A' *ᵥ (d⁻¹ • (-a₁₂ • u₁ + a₁₁ • u₂)) = u₂
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAu₁, hAu₂]
      funext k; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      calc d⁻¹ * (-a₁₂ * (a₁₁ * u₁ k + a₂₁ * u₂ k) + a₁₁ * (a₁₂ * u₁ k + a₂₂ * u₂ k))
          = (d⁻¹ * (a₁₁ * a₂₂ - a₁₂ * a₂₁)) * u₂ k := by ring
        _ = u₂ k := by dsimp [d]; rw [inv_mul_cancel₀ hdet, one_mul]
  have hrange_eq : LinearMap.range A'.mulVecLin = E :=
    (Submodule.eq_of_le_of_finrank_eq hE_le
      (by rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hA'_rank.symm)).symm
  have hV₀_zero : ∀ z : ι → ℝ, φ₁ ⬝ᵥ z = 0 → φ₂ ⬝ᵥ z = 0 → A' *ᵥ z = 0 := by
    intro z hz1 hz2
    have hmemE : A' *ᵥ z ∈ E := by rw [← hrange_eq]; exact ⟨z, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmemE; obtain ⟨g, hg⟩ := hmemE
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hp1 : φ₁ ⬝ᵥ (A' *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, hφ₁A, add_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, hz1, hz2, mul_zero, mul_zero, add_zero]
    have hp2 : φ₂ ⬝ᵥ (A' *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, hφ₂A, add_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, hz1, hz2, mul_zero, mul_zero, add_zero]
    rw [← hg, dotProduct_add, dotProduct_smul, dotProduct_smul, h11, h12,
      smul_eq_mul, smul_eq_mul] at hp1
    rw [← hg, dotProduct_add, dotProduct_smul, dotProduct_smul, h21, h22,
      smul_eq_mul, smul_eq_mul] at hp2
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    rw [← hg, hg0, hg1, zero_smul, zero_smul, add_zero]
  let e_q : ι → ℝ := Pi.single q 1
  let b₁ : ℝ := φ₁ ⬝ᵥ e_q; let b₂ : ℝ := φ₂ ⬝ᵥ e_q
  let z : ι → ℝ := e_q - b₁ • u₁ - b₂ • u₂
  have hz1 : φ₁ ⬝ᵥ z = 0 := by
    dsimp only [z, b₁]; rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      h11, h12]; ring
  have hz2 : φ₂ ⬝ᵥ z = 0 := by
    dsimp only [z, b₂]; rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      h21, h22]; ring
  have hA_col : A' *ᵥ e_q = b₁ • (a₁₁ • u₁ + a₂₁ • u₂) + b₂ • (a₁₂ • u₁ + a₂₂ • u₂) := by
    have heq : e_q = b₁ • u₁ + b₂ • u₂ + z := by dsimp only [z]; abel
    rw [heq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hAu₁, hAu₂, hV₀_zero z hz1 hz2, add_zero]
  have hp_eq : A' p q = (A' *ᵥ e_q) p := by
    simp only [mulVec, dotProduct, e_q, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hp_eq, hA_col]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₁, b₂, e_q]

lemma algMult_rankTwo_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hrank : A.rank = 2) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hspec : nonzeroSpectrum (A.map Complex.ofReal) = {1, (lam : ℂ)}) :
    2 ≤ n ∧ algMult 1 (A.map Complex.ofReal) = 1 ∧
      algMult (lam : ℂ) (A.map Complex.ofReal) = 1 ∧
      algMult 0 (A.map Complex.ofReal) = n - 2 := by
  have hn2 : 2 ≤ n := by
    calc 2 = A.rank := hrank.symm
      _ ≤ Fintype.card (Fin n) := Matrix.rank_le_card_height A
      _ = n := Fintype.card_fin n
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have hm1 : algMult 1 AC = 1 := by
    rw [algMult_def, charpoly_map_ofReal, ← map_one Complex.ofRealHom,
      ← Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective]
    refine hirr.rootMultiplicity_charpoly_eq_one (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
    ext i; exact (congrFun (one_vecMul_of_mem_rowStochastic hA) i).trans (by simp)
  have hmlam_pos : 1 ≤ algMult (lam : ℂ) AC := by
    have hmem : (lam : ℂ) ∈ nonzeroSpectrum AC := by rw [hspec]; simp
    rw [mem_nonzeroSpectrum, ← algMult_pos_iff] at hmem; exact hmem.2
  have hm0_ge : n - 2 ≤ algMult 0 AC := by
    have hkerR : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n - 2 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hr : Module.finrank ℝ (LinearMap.range A.mulVecLin) = 2 := hrank
      rw [Module.finrank_pi, Fintype.card_fin] at hnull; omega
    let bR := Module.finBasis ℝ (LinearMap.ker A.mulVecLin)
    let fC : Fin (Module.finrank ℝ (LinearMap.ker A.mulVecLin)) → (Fin n → ℂ) :=
      fun k i ↦ ((bR k : Fin n → ℝ) i : ℂ)
    have hfC_li : LinearIndependent ℂ fC := by
      rw [Fintype.linearIndependent_iff]; intro g hg k
      have hre : ∑ j, (g j).re • (bR j : Fin n → ℝ) = 0 := by
        ext i; simpa [fC, Finset.sum_apply] using congrArg Complex.re (congrFun hg i)
      have him : ∑ j, (g j).im • (bR j : Fin n → ℝ) = 0 := by
        ext i; simpa [fC, Finset.sum_apply] using congrArg Complex.im (congrFun hg i)
      have hb_li := Fintype.linearIndependent_iff.mp
        (bR.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype (Submodule.ker_subtype _))
      exact Complex.ext (hb_li _ hre k) (hb_li _ him k)
    have hfC_ker : ∀ k, fC k ∈ rightGenEigenspace 0 AC := fun k ↦ by
      refine mem_rightGenEigenspace_of_mulVec_eq_smul ?_; ext i
      have h0 : (A *ᵥ (bR k : Fin n → ℝ)) i = 0 := congrFun (bR k).2 i
      simp only [AC, mulVec, dotProduct, Matrix.map_apply, fC, zero_smul, Pi.zero_apply]
      have hcast : (∑ j : Fin n, ((A i j : ℂ) * (((bR k : Fin n → ℝ) j : ℂ)))) =
          (((∑ j : Fin n, A i j * (bR k : Fin n → ℝ) j) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; simpa [mulVec, dotProduct] using congrArg Complex.ofReal h0
    have hcard_bR : Fintype.card (Fin (Module.finrank ℝ (LinearMap.ker A.mulVecLin))) = n - 2 := by
      rw [Fintype.card_fin]; exact hkerR
    rw [← finrank_rightGenEigenspace_eq_algMult 0 AC, ← hcard_bR, ← finrank_span_eq_card hfC_li]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hfC_ker k))
  have hsum := sum_algMult_eq_card AC
  rw [Fintype.card_fin] at hsum
  have hsub_roots : AC.charpoly.roots.toFinset ⊆ ({0, 1, (lam : ℂ)} : Finset ℂ) := by
    intro z hz; by_cases hz0 : z = 0; · simp [hz0]
    have hmem : z ∈ nonzeroSpectrum AC := by
      rw [nonzeroSpectrum_def]; exact Finset.mem_erase.mpr ⟨hz0, hz⟩
    rw [hspec] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl <;> simp
  have heq_sum : ∑ z ∈ AC.charpoly.roots.toFinset, algMult z AC =
      ∑ z ∈ ({0, 1, (lam : ℂ)} : Finset ℂ), algMult z AC := by
    refine Finset.sum_subset hsub_roots fun z _ hnot ↦ ?_
    rw [algMult_def]
    exact Polynomial.rootMultiplicity_eq_zero fun hr ↦ hnot
      (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic AC).ne_zero).mpr hr))
  have hlamC0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0
  have hlamC1 : (lam : ℂ) ≠ 1 := fun h ↦ hlam1 (Complex.ofReal_injective h)
  rw [hsum, Finset.sum_insert (by simp [hlamC0.symm]),
    Finset.sum_insert (by simp [hlamC1.symm]), Finset.sum_singleton, hm1] at heq_sum
  have hlam_eq : algMult (lam : ℂ) AC = 1 := by omega
  have hm0_eq : algMult 0 AC = n - 2 := by omega
  exact ⟨hn2, hm1, hlam_eq, hm0_eq⟩

lemma charpoly_rankTwo_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hrank : A.rank = 2) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hspec : nonzeroSpectrum (A.map Complex.ofReal) = {1, (lam : ℂ)}) :
    A.charpoly = (X - 1) * (X - C lam) * X ^ (n - 2) := by
  obtain ⟨_, hm1, hmlam, hm0⟩ := algMult_rankTwo_spectrum hA hirr hrank hlam0 hlam1 hspec
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have hsplit : AC.charpoly =
      ∏ z ∈ AC.charpoly.roots.toFinset, (X - C z) ^ AC.charpoly.rootMultiplicity z := by
    have hs := (IsAlgClosed.splits AC.charpoly).eq_prod_roots
    rw [(Matrix.charpoly_monic AC).leadingCoeff, map_one, one_mul] at hs
    conv_lhs => rw [hs]
    rw [Finset.prod_multiset_map_count]
    exact Finset.prod_congr rfl fun z _ ↦ by rw [Polynomial.count_roots]
  have hsub_roots : AC.charpoly.roots.toFinset ⊆ ({0, 1, (lam : ℂ)} : Finset ℂ) := by
    intro z hz; by_cases hz0 : z = 0; · simp [hz0]
    have hmem : z ∈ nonzeroSpectrum AC := by
      rw [nonzeroSpectrum_def]; exact Finset.mem_erase.mpr ⟨hz0, hz⟩
    rw [hspec] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl <;> simp
  have hprod : ∏ z ∈ AC.charpoly.roots.toFinset, (X - C z) ^ AC.charpoly.rootMultiplicity z =
      ∏ z ∈ ({0, 1, (lam : ℂ)} : Finset ℂ), (X - C z) ^ AC.charpoly.rootMultiplicity z := by
    refine Finset.prod_subset hsub_roots fun z _ hnot ↦ ?_
    have hr0 : AC.charpoly.rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero fun hr ↦ hnot
        (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (Matrix.charpoly_monic AC).ne_zero).mpr hr))
    rw [hr0, pow_zero]
  have hlamC0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0
  have hlamC1 : (lam : ℂ) ≠ 1 := fun h ↦ hlam1 (Complex.ofReal_injective h)
  have hAC_cp : AC.charpoly = (X - 1) * (X - C (lam : ℂ)) * X ^ (n - 2) := by
    rw [hsplit, hprod, Finset.prod_insert (by simp [hlamC0.symm]),
      Finset.prod_insert (by simp [hlamC1.symm]), Finset.prod_singleton,
      ← algMult_def, ← algMult_def, ← algMult_def, hm0, hm1, hmlam]
    simp only [map_zero, sub_zero, pow_one, map_one]; ring
  have htargetC : ((X - 1) * (X - C lam) * X ^ (n - 2) : ℝ[X]).map Complex.ofRealHom =
      (X - 1) * (X - C (lam : ℂ)) * X ^ (n - 2) := by
    simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow]
  have hmapA : AC.charpoly = A.charpoly.map Complex.ofRealHom := charpoly_map_ofReal A
  rw [hmapA, ← htargetC] at hAC_cp
  exact Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective hAC_cp

lemma isIrreducible_of_pow_isIrreducible' {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) {c : ℕ} (hc : 1 ≤ c) (hpow : B ^ c = A)
    (hirr : A.IsIrreducible) : B.IsIrreducible := by
  rw [isIrreducible_iff_forall_hasAccess hB_nn]; intro i j
  obtain ⟨m, hm1, hm_pos⟩ := hirr.hasAccess i j
  exact ⟨c * m, Nat.mul_pos hc hm1, by rwa [pow_mul, hpow]⟩

lemma commute_of_mem_stochasticRootLimits' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A L : Matrix ι ι ℝ} (hL : L ∈ stochasticRootLimits A) : Commute A L := by
  obtain ⟨c, B, _, _, _, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
  have hcommB : ∀ i : ℕ, A * B i = B i * A := fun i ↦ by
    rw [← hpow i]; exact (Commute.self_pow (B i) (c i)).symm
  have hl : Tendsto (fun i : ℕ ↦ A * B i) atTop (𝓝 (A * L)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto L).comp hlim
  have hr : Tendsto (fun i : ℕ ↦ B i * A) atTop (𝓝 (L * A)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto L).comp hlim
  simp_rw [hcommB] at hl; exact tendsto_nhds_unique hl hr

lemma isPermSimilar_reindexSum_of_reindex_symm {n₁ n₂ n : ℕ} (hsum : n₁ + n₂ = n)
    (σ : Fin n₁ ⊕ Fin n₂ ≃ Fin n) {A : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    (hA : A.reindex σ.symm σ.symm = M) : IsPermSimilar A (reindexSum hsum M) := by
  refine ⟨σ.symm.trans (sumFinEquiv hsum), ext fun p q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (sumFinEquiv hsum).surjective p
  obtain ⟨y, rfl⟩ := (sumFinEquiv hsum).surjective q
  have hxy := congrFun (congrFun hA x) y
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm] at hxy
  simpa [reindexSum_def, reindex_apply, submatrix_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply] using hxy

end RankTwoSpectralHelpers

end Papers.arxiv_2409_11125
