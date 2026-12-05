module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The 2×2 Hermitian Matrix and Strictly Diagonally Dominant Unique-Max Preservers

This module defines the $2 \times 2$ Hermitian matrix
`C(β) = [[1, β], [conj β, 1]]` over `𝕜` (`[RCLike 𝕜]`) and establishes the characterization of
strictly diagonally dominant matrices whose transpose preserves the index of a unique maximal
coordinate in modulus.

## Main declarations

- `Matrix.hermitianTwoMatrix`: the $2 \times 2$ Hermitian matrix `[[1, β], [star β, 1]]`.
- `Matrix.hermitianTwoMatrix_mulVec_norm_sq_sub`: the algebraic identity
  `‖(hermitianTwoMatrix β *ᵥ x) 0‖ ^ 2 - ‖(hermitianTwoMatrix β *ᵥ x) 1‖ ^ 2 =`
  `(1 - ‖β‖ ^ 2) * (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2)`.
- `Matrix.hermitianTwoMatrix_mulVec_norm_le_iff` (and swapped / strict variants):
  preservation of coordinate-modulus ordering for `‖β‖ < 1`.
- `Matrix.hermitianTwoMatrix_isUnit`: invertibility of `hermitianTwoMatrix β` when `‖β‖ < 1`.
- `Matrix.strictlyDiagDom_preserves_unique_max_iff`: characterization of strictly diagonally
  dominant matrices whose transpose preserves the unique maximal coordinate index.
- `Matrix.strictlyDiagDom_eq_smul_one_of_three_le`: specialization for `3 ≤ n` yielding a
  positive real scalar multiple of the identity matrix.
- `Matrix.strictlyDiagDom_three_eq_smul_one`: specialization to `Fin 3`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2407.19276v1):
- `p-3.2old` (part (a.2)): `Matrix.hermitianTwoMatrix` and its norm-ordering and unit API.
- `A-matrix`: `Matrix.strictlyDiagDom_preserves_unique_max_iff`,
  `Matrix.strictlyDiagDom_eq_smul_one_of_three_le`,
  `Matrix.strictlyDiagDom_three_eq_smul_one`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_19276

open _root_.Matrix

namespace Matrix

section HermitianTwoMatrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The $2 \times 2$ Hermitian matrix `[[1, β], [star β, 1]]` over an `RCLike` scalar field `𝕜`. -/
@[expose]
def hermitianTwoMatrix (β : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => β
    | 1, 0 => star β
    | 1, 1 => 1

/-- Definitional unfolding of `hermitianTwoMatrix`. -/
theorem hermitianTwoMatrix_def (β : 𝕜) :
    hermitianTwoMatrix β =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => β
        | 1, 0 => star β
        | 1, 1 => 1 :=
  rfl

@[simp, grind =]
theorem hermitianTwoMatrix_apply (β : 𝕜) (i j : Fin 2) :
    hermitianTwoMatrix β i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => β
      | 1, 0 => star β
      | 1, 1 => 1 :=
  rfl

/-- `hermitianTwoMatrix β` is Hermitian (equals its conjugate transpose). -/
@[simp, grind =]
theorem hermitianTwoMatrix_conjTranspose (β : 𝕜) :
    (hermitianTwoMatrix β)ᴴ = hermitianTwoMatrix β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `hermitianTwoMatrix 0` is the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem hermitianTwoMatrix_zero :
    hermitianTwoMatrix (0 : 𝕜) = (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise formulas for multiplying a vector by `hermitianTwoMatrix β`. -/
@[simp]
theorem hermitianTwoMatrix_mulVec_zero (β : 𝕜) (x : Fin 2 → 𝕜) :
    (hermitianTwoMatrix β *ᵥ x) 0 = x 0 + β * x 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Entrywise formula for the second coordinate of `hermitianTwoMatrix β *ᵥ x`. -/
@[simp]
theorem hermitianTwoMatrix_mulVec_one (β : 𝕜) (x : Fin 2 → 𝕜) :
    (hermitianTwoMatrix β *ᵥ x) 1 = star β * x 0 + x 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The squared-norm difference of the two coordinates of `hermitianTwoMatrix β *ᵥ x` equals
`1 - ‖β‖ ^ 2` times the squared-norm difference of the two coordinates of `x`. -/
theorem hermitianTwoMatrix_mulVec_norm_sq_sub (β : 𝕜) (x : Fin 2 → 𝕜) :
    ‖(hermitianTwoMatrix β *ᵥ x) 0‖ ^ 2 - ‖(hermitianTwoMatrix β *ᵥ x) 1‖ ^ 2 =
      (1 - ‖β‖ ^ 2) * (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) := by
  rw [hermitianTwoMatrix_mulVec_zero, hermitianTwoMatrix_mulVec_one]
  have h0 : ‖x 0 + β * x 1‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖β‖ ^ 2 * ‖x 1‖ ^ 2 +
        2 * RCLike.re (x 0 * (starRingEnd 𝕜 β * starRingEnd 𝕜 (x 1))) := by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_add, RCLike.normSq_mul, RCLike.normSq_eq_def',
      RCLike.normSq_eq_def', RCLike.normSq_eq_def', map_mul (starRingEnd 𝕜)]
  have h1 : ‖star β * x 0 + x 1‖ ^ 2 =
      ‖β‖ ^ 2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 +
        2 * RCLike.re (starRingEnd 𝕜 β * x 0 * starRingEnd 𝕜 (x 1)) := by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_add, RCLike.normSq_mul, RCLike.star_def,
      RCLike.normSq_conj, RCLike.normSq_eq_def', RCLike.normSq_eq_def', RCLike.normSq_eq_def']
  have hre : x 0 * (starRingEnd 𝕜 β * starRingEnd 𝕜 (x 1)) =
      starRingEnd 𝕜 β * x 0 * starRingEnd 𝕜 (x 1) := by ring
  rw [h0, h1, hre]
  ring

/-- For `‖β‖ < 1`, `hermitianTwoMatrix β` preserves the inequality `‖x 1‖ ≤ ‖x 0‖`. -/
theorem hermitianTwoMatrix_mulVec_norm_le_iff {β : 𝕜} (hβ : ‖β‖ < 1) (x : Fin 2 → 𝕜) :
    ‖(hermitianTwoMatrix β *ᵥ x) 1‖ ≤ ‖(hermitianTwoMatrix β *ᵥ x) 0‖ ↔ ‖x 1‖ ≤ ‖x 0‖ := by
  have hpos : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a ≤ b ↔ 0 ≤ b ^ 2 - a ^ 2) := fun a b ha hb ↦ by
    constructor <;> intro h <;> nlinarith
  rw [hsq _ _ (norm_nonneg _) (norm_nonneg _), hsq _ _ (norm_nonneg _) (norm_nonneg _),
    hermitianTwoMatrix_mulVec_norm_sq_sub]
  constructor
  · intro h
    exact nonneg_of_mul_nonneg_right h hpos
  · intro h
    exact mul_nonneg hpos.le h

/-- For `‖β‖ < 1`, `hermitianTwoMatrix β` preserves the inequality `‖x 0‖ ≤ ‖x 1‖`. -/
theorem hermitianTwoMatrix_mulVec_norm_le_iff' {β : 𝕜} (hβ : ‖β‖ < 1) (x : Fin 2 → 𝕜) :
    ‖(hermitianTwoMatrix β *ᵥ x) 0‖ ≤ ‖(hermitianTwoMatrix β *ᵥ x) 1‖ ↔ ‖x 0‖ ≤ ‖x 1‖ := by
  have hpos : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a ≤ b ↔ a ^ 2 - b ^ 2 ≤ 0) := fun a b ha hb ↦ by
    constructor <;> intro h <;> nlinarith
  rw [hsq _ _ (norm_nonneg _) (norm_nonneg _), hsq _ _ (norm_nonneg _) (norm_nonneg _),
    hermitianTwoMatrix_mulVec_norm_sq_sub]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- For `‖β‖ < 1`, `hermitianTwoMatrix β` preserves the strict inequality `‖x 1‖ < ‖x 0‖`. -/
theorem hermitianTwoMatrix_mulVec_norm_lt_iff {β : 𝕜} (hβ : ‖β‖ < 1) (x : Fin 2 → 𝕜) :
    ‖(hermitianTwoMatrix β *ᵥ x) 1‖ < ‖(hermitianTwoMatrix β *ᵥ x) 0‖ ↔ ‖x 1‖ < ‖x 0‖ := by
  rw [← not_le, ← not_le, hermitianTwoMatrix_mulVec_norm_le_iff' hβ]

/-- For `‖β‖ < 1`, `hermitianTwoMatrix β` preserves the strict inequality `‖x 0‖ < ‖x 1‖`. -/
theorem hermitianTwoMatrix_mulVec_norm_lt_iff' {β : 𝕜} (hβ : ‖β‖ < 1) (x : Fin 2 → 𝕜) :
    ‖(hermitianTwoMatrix β *ᵥ x) 0‖ < ‖(hermitianTwoMatrix β *ᵥ x) 1‖ ↔ ‖x 0‖ < ‖x 1‖ := by
  rw [← not_le, ← not_le, hermitianTwoMatrix_mulVec_norm_le_iff hβ]

/-- Explicit right-inverse identity for `hermitianTwoMatrix β` when `‖β‖ < 1`. -/
theorem hermitianTwoMatrix_mul_inv_smul_neg {β : 𝕜} (hβ : ‖β‖ < 1) :
    hermitianTwoMatrix β * (((1 - ‖β‖ ^ 2)⁻¹ : ℝ) • hermitianTwoMatrix (-β)) = 1 := by
  have hne : (1 - ‖β‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg β]
  have hprod :
      hermitianTwoMatrix β * hermitianTwoMatrix (-β) =
        ((1 - ‖β‖ ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, RCLike.real_smul_eq_coe_mul,
        RCLike.mul_conj, RCLike.conj_mul, sub_eq_add_neg, add_comm]
  rw [mul_smul_comm, hprod, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Explicit left-inverse identity for `hermitianTwoMatrix β` when `‖β‖ < 1`. -/
theorem hermitianTwoMatrix_inv_smul_neg_mul {β : 𝕜} (hβ : ‖β‖ < 1) :
    (((1 - ‖β‖ ^ 2)⁻¹ : ℝ) • hermitianTwoMatrix (-β)) * hermitianTwoMatrix β = 1 := by
  have h := hermitianTwoMatrix_mul_inv_smul_neg (β := -β) (by simpa using hβ)
  rw [neg_neg, norm_neg] at h
  rw [smul_mul_assoc, ← mul_smul_comm]
  exact h

/-- For `‖β‖ < 1`, `hermitianTwoMatrix β` is a unit in `Matrix (Fin 2) (Fin 2) 𝕜` with explicit
inverse `(1 - ‖β‖ ^ 2)⁻¹ • hermitianTwoMatrix (-β)`. -/
theorem hermitianTwoMatrix_isUnit {β : 𝕜} (hβ : ‖β‖ < 1) :
    IsUnit (hermitianTwoMatrix β) :=
  ⟨⟨hermitianTwoMatrix β, ((1 - ‖β‖ ^ 2)⁻¹ : ℝ) • hermitianTwoMatrix (-β),
    hermitianTwoMatrix_mul_inv_smul_neg hβ, hermitianTwoMatrix_inv_smul_neg_mul hβ⟩, rfl⟩

end HermitianTwoMatrix

section StrictlyDiagDom

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Continuity extension of unique-maximum preservation: if `x` attains its maximal coordinate
modulus `M` on a nonempty index set `S` and is strictly smaller off `S`, then `Aᵀ *ᵥ x` attains
its maximal coordinate modulus on every index of `S`. -/
private lemma preserves_max_set_of_unique_max {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜}
    (hpres : ∀ (x : Fin n → 𝕜) (r : Fin n),
      (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin n, s ≠ r → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖)
    {x : Fin n → 𝕜} {S : Finset (Fin n)} {M : ℝ} (hM : 0 < M)
    (hxS : ∀ i ∈ S, ‖x i‖ = M) (hxNot : ∀ j ∉ S, ‖x j‖ < M)
    {r : Fin n} (hr : r ∈ S) (s : Fin n) :
    ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖ := by
  classical
  by_cases hsr : s = r
  · rw [hsr]
  let e : Fin n → 𝕜 := Pi.single r (x r)
  have hpert : ∀ t : ℝ, 0 < t →
      ‖(Aᵀ *ᵥ (x + (t : 𝕜) • e)) s‖ ≤ ‖(Aᵀ *ᵥ (x + (t : 𝕜) • e)) r‖ := by
    intro t ht
    apply hpres _ r _ s hsr
    intro k hk
    have hkr : (x + (t : 𝕜) • e) k = x k := by
      simp [e, Pi.single_eq_of_ne hk]
    have hrr : (x + (t : 𝕜) • e) r = ((1 + t : ℝ) : 𝕜) * x r := by
      simp [e, add_mul, RCLike.real_smul_eq_coe_mul]
    rw [hkr, hrr, norm_mul, RCLike.norm_ofReal, abs_of_pos (by linarith : 0 < 1 + t), hxS r hr]
    by_cases hkS : k ∈ S
    · rw [hxS k hkS]
      nlinarith
    · linarith [hxNot k hkS, mul_pos ht hM]
  have hlin : ∀ t : ℝ,
      Aᵀ *ᵥ (x + (t : 𝕜) • e) = Aᵀ *ᵥ x + (t : 𝕜) • (Aᵀ *ᵥ e) := fun t ↦ by
    rw [mulVec_add, mulVec_smul]
  by_contra hlt
  push Not at hlt
  set δ : ℝ := ‖(Aᵀ *ᵥ x) s‖ - ‖(Aᵀ *ᵥ x) r‖
  have hδ : 0 < δ := sub_pos.mpr hlt
  set B : ℝ := ‖(Aᵀ *ᵥ e) s‖ + ‖(Aᵀ *ᵥ e) r‖ + 1
  have hB : 0 < B := by positivity
  set t : ℝ := δ / (2 * B)
  have ht : 0 < t := div_pos hδ (by positivity)
  have hle := hpert t ht
  rw [hlin t] at hle
  have h1 : ‖(Aᵀ *ᵥ x) s‖ - t * ‖(Aᵀ *ᵥ e) s‖ ≤
      ‖(Aᵀ *ᵥ x + (t : 𝕜) • (Aᵀ *ᵥ e)) s‖ := by
    have hsub := norm_sub_norm_le ((Aᵀ *ᵥ x) s) (-((t : 𝕜) * (Aᵀ *ᵥ e) s))
    rw [sub_neg_eq_add, norm_neg, norm_mul, RCLike.norm_ofReal, abs_of_pos ht] at hsub
    exact hsub
  have h2 : ‖(Aᵀ *ᵥ x + (t : 𝕜) • (Aᵀ *ᵥ e)) r‖ ≤
      ‖(Aᵀ *ᵥ x) r‖ + t * ‖(Aᵀ *ᵥ e) r‖ := by
    have hadd := norm_add_le ((Aᵀ *ᵥ x) r) ((t : 𝕜) * (Aᵀ *ᵥ e) r)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht] at hadd
    exact hadd
  have h3 : δ ≤ t * (‖(Aᵀ *ᵥ e) s‖ + ‖(Aᵀ *ᵥ e) r‖) := by
    dsimp [δ]
    linarith
  have h4 : t * (‖(Aᵀ *ᵥ e) s‖ + ‖(Aᵀ *ᵥ e) r‖) < t * B := by
    apply mul_lt_mul_of_pos_left _ ht
    dsimp [B]
    linarith
  have h5 : t * B = δ / 2 := by
    dsimp [t]
    field_simp [hB.ne']
  linarith

/-- Corollary of `preserves_max_set_of_unique_max`: on the maximal-modulus set `S`,
all coordinates of `Aᵀ *ᵥ x` have the same norm. -/
private lemma preserves_max_set_eq_of_unique_max {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜}
    (hpres : ∀ (x : Fin n → 𝕜) (r : Fin n),
      (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin n, s ≠ r → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖)
    {x : Fin n → 𝕜} {S : Finset (Fin n)} {M : ℝ} (hM : 0 < M)
    (hxS : ∀ i ∈ S, ‖x i‖ = M) (hxNot : ∀ j ∉ S, ‖x j‖ < M)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    ‖(Aᵀ *ᵥ x) i‖ = ‖(Aᵀ *ᵥ x) j‖ :=
  le_antisymm
    (preserves_max_set_of_unique_max hpres hM hxS hxNot hj i)
    (preserves_max_set_of_unique_max hpres hM hxS hxNot hi j)

/-- Conjugating a matrix by a permutation `σ` and a diagonal phase `d` with `∀ i, ‖d i‖ = 1`
gives `B i j = d i * A (σ i) (σ j) * star (d j)`. -/
private def conjPermPhase {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ d i * A (σ i) (σ j) * star (d j)

private lemma conjPermPhase_transpose_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → 𝕜) (x : Fin n → 𝕜) (j : Fin n) :
    ((conjPermPhase A σ d)ᵀ *ᵥ x) j =
      star (d j) * (Aᵀ *ᵥ (fun k ↦ d (σ.symm k) * x (σ.symm k))) (σ j) := by
  simp only [conjPermPhase, mulVec, dotProduct, transpose_apply, of_apply]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- `conjPermPhase` preserves the unique-maximum-coordinate property when `‖d i‖ = 1`. -/
private lemma conjPermPhase_preserves {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hpres : ∀ (x : Fin n → 𝕜) (r : Fin n),
      (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin n, s ≠ r → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖)
    (σ : Equiv.Perm (Fin n)) {d : Fin n → 𝕜} (hd : ∀ i, ‖d i‖ = 1) :
    ∀ (x : Fin n → 𝕜) (r : Fin n),
      (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin n, s ≠ r →
          ‖((conjPermPhase A σ d)ᵀ *ᵥ x) s‖ ≤ ‖((conjPermPhase A σ d)ᵀ *ᵥ x) r‖ := by
  intro x r hxr s hsr
  rw [conjPermPhase_transpose_mulVec, conjPermPhase_transpose_mulVec,
    norm_mul, norm_mul, norm_star, norm_star, hd s, hd r, one_mul, one_mul]
  apply hpres (fun k ↦ d (σ.symm k) * x (σ.symm k)) (σ r) _ (σ s) (σ.injective.ne hsr)
  intro k hk
  simp only [norm_mul, hd, one_mul, Equiv.symm_apply_apply]
  apply hxr (σ.symm k)
  intro heq
  apply hk
  rw [← heq, Equiv.apply_symm_apply]

/-- `conjPermPhase` preserves the diagonal-dominance hypothesis when `‖d i‖ = 1`. -/
private lemma conjPermPhase_diagDom {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hdom :
      (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A j k‖ < r) ∨
      (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A k j‖ < r))
    (σ : Equiv.Perm (Fin n)) {d : Fin n → 𝕜} (hd : ∀ i, ‖d i‖ = 1) :
    (∀ j k : Fin n, j ≠ k →
        ∃ r : ℝ, conjPermPhase A σ d j j = (r : 𝕜) ∧ ‖conjPermPhase A σ d j k‖ < r) ∨
      (∀ j k : Fin n, j ≠ k →
        ∃ r : ℝ, conjPermPhase A σ d j j = (r : 𝕜) ∧ ‖conjPermPhase A σ d k j‖ < r) := by
  have hdd : ∀ j : Fin n, d j * star (d j) = 1 := fun j ↦ by
    rw [RCLike.star_def, RCLike.mul_conj, hd j]
    simp
  have hdiag : ∀ j : Fin n, conjPermPhase A σ d j j = A (σ j) (σ j) := fun j ↦ by
    simp only [conjPermPhase, of_apply]
    calc
      d j * A (σ j) (σ j) * star (d j) = (d j * star (d j)) * A (σ j) (σ j) := by ring
      _ = A (σ j) (σ j) := by rw [hdd j, one_mul]
  have hnorm : ∀ j k : Fin n, ‖conjPermPhase A σ d j k‖ = ‖A (σ j) (σ k)‖ := fun j k ↦ by
    simp only [conjPermPhase, of_apply, norm_mul, norm_star, hd, one_mul, mul_one]
  rcases hdom with hrow | hcol
  · left
    intro j k hjk
    obtain ⟨r, hr, hlt⟩ := hrow (σ j) (σ k) (σ.injective.ne hjk)
    exact ⟨r, by rw [hdiag j, hr], by rw [hnorm j k]; exact hlt⟩
  · right
    intro j k hjk
    obtain ⟨r, hr, hlt⟩ := hcol (σ j) (σ k) (σ.injective.ne hjk)
    exact ⟨r, by rw [hdiag j, hr], by rw [hnorm k j]; exact hlt⟩

/-- If `z : 𝕜` satisfies `‖z‖ ≤ RCLike.re z`, then `z = (‖z‖ : 𝕜)` (already in Mathlib via
`RCLike.norm_le_re_iff_eq_norm`). If a finite sum of elements in `𝕜` has norm equal to the sum
of their norms, and one term `a j0` is a positive real, then every term `a i` is a nonnegative
real equal to `(‖a i‖ : 𝕜)`. -/
private lemma eq_ofReal_norm_of_norm_sum_eq_sum_norm {ι : Type*} [Fintype ι]
    (a : ι → 𝕜) (hsum : ‖∑ i, a i‖ = ∑ i, ‖a i‖)
    {j0 : ι} {r : ℝ} (hr : 0 < r) (hj0 : a j0 = (r : 𝕜)) :
    ∀ i, a i = (‖a i‖ : 𝕜) := by
  set S : 𝕜 := ∑ i, a i
  have hSnorm : ‖S‖ = ∑ i, ‖a i‖ := hsum
  have hSpos : 0 < ‖S‖ := by
    rw [hSnorm]
    have hj0_norm : ‖a j0‖ = r := by rw [hj0, RCLike.norm_ofReal, abs_of_pos hr]
    calc
      0 < r := hr
      _ = ‖a j0‖ := hj0_norm.symm
      _ ≤ ∑ i, ‖a i‖ := Finset.single_le_sum (fun i _ ↦ norm_nonneg (a i)) (Finset.mem_univ j0)
  have hSne : S ≠ 0 := norm_ne_zero_iff.mp hSpos.ne'
  set u : 𝕜 := star S / (‖S‖ : 𝕜)
  have hunorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hSpos, div_self hSpos.ne']
  have huS : u * S = (‖S‖ : 𝕜) := by
    dsimp [u]
    rw [div_mul_eq_mul_div, RCLike.conj_mul, sq]
    have hne : ((‖S‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hSpos.ne'
    rw [mul_div_cancel_right₀ _ hne]
  have hre_sum : ∑ i, RCLike.re (u * a i) = ∑ i, ‖a i‖ := by
    rw [← map_sum, ← Finset.mul_sum, huS, RCLike.ofReal_re, hSnorm]
  have hle : ∀ i, RCLike.re (u * a i) ≤ ‖a i‖ := fun i ↦ by
    calc
      RCLike.re (u * a i) ≤ ‖u * a i‖ := RCLike.re_le_norm _
      _ = ‖a i‖ := by rw [norm_mul, hunorm, one_mul]
  have heq : ∀ i, RCLike.re (u * a i) = ‖a i‖ := fun i ↦ by
    by_contra hne
    have hlt : RCLike.re (u * a i) < ‖a i‖ := lt_of_le_of_ne (hle i) hne
    have hstrict : ∑ k, RCLike.re (u * a k) < ∑ k, ‖a k‖ :=
      Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  have hua : ∀ i, u * a i = (‖a i‖ : 𝕜) := fun i ↦ by
    have hnorm_ua : ‖u * a i‖ = ‖a i‖ := by rw [norm_mul, hunorm, one_mul]
    have h := (RCLike.norm_le_re_iff_eq_norm (z := u * a i)).mp (by rw [hnorm_ua, heq i])
    rw [hnorm_ua] at h
    exact h
  have hu1 : u = 1 := by
    have h0 := hua j0
    rw [hj0, RCLike.norm_ofReal, abs_of_pos hr] at h0
    have hrne : (r : 𝕜) ≠ 0 := by exact_mod_cast hr.ne'
    exact mul_right_cancel₀ hrne (by simpa using h0)
  intro i
  simpa [hu1] using hua i

/-- Core real-nonnegative case for strictly diagonally dominant unique-max preservation: if `B` is
normalized so that all entries of `B` are nonnegative reals `b i j ≥ 0` with equal column sums
`s > 0`, and `B` satisfies strict diagonal dominance and unique-maximum preservation, then:
- all diagonal entries are equal: `b i i = b j j`;
- `B` is symmetric: `b i j = b j i`;
- if `3 ≤ n`, all off-diagonal entries vanish: `b i j = 0` for `i ≠ j`. -/
private lemma normalized_real_structure {n : ℕ}
    {B : Matrix (Fin n) (Fin n) 𝕜} (b : Fin n → Fin n → ℝ)
    (hB : ∀ i j, B i j = (b i j : 𝕜))
    (hb_nonneg : ∀ i j, 0 ≤ b i j)
    (hdom :
      (∀ j k : Fin n, j ≠ k → b j k < b j j) ∨
      (∀ j k : Fin n, j ≠ k → b k j < b j j))
    (hcolsum : ∀ j k : Fin n, ∑ i, b i j = ∑ i, b i k)
    (hpres : ∀ (x : Fin n → 𝕜) (r : Fin n),
      (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin n, s ≠ r → ‖(Bᵀ *ᵥ x) s‖ ≤ ‖(Bᵀ *ᵥ x) r‖) :
    (∀ i j : Fin n, b i i = b j j) ∧
    (∀ i j : Fin n, b i j = b j i) ∧
    (3 ≤ n → ∀ i j : Fin n, i ≠ j → b i j = 0) := by
  classical
  -- Step 1: For any `i ≠ j`, test `x = e_i + e_j` and `x = e_i - e_j`.
  have hpair : ∀ i j : Fin n, i ≠ j → b i i = b j j ∧ b i j = b j i := by
    intro i j hij
    -- First test x₁ = e_i + e_j
    let x1 : Fin n → 𝕜 := fun k ↦ if k = i ∨ k = j then 1 else 0
    have hx1S : ∀ k ∈ ({i, j} : Finset (Fin n)), ‖x1 k‖ = 1 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simp [x1]
      · rw [Finset.mem_singleton.mp hk']; simp [x1]
    have hx1Not : ∀ k ∉ ({i, j} : Finset (Fin n)), ‖x1 k‖ < 1 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [x1, hk.1, hk.2]
    have heq1 := preserves_max_set_eq_of_unique_max hpres zero_lt_one hx1S hx1Not
      (Finset.mem_insert_self i {j}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have hcalc1 : ∀ m : Fin n, (Bᵀ *ᵥ x1) m = ((b i m + b j m : ℝ) : 𝕜) := by
      intro m
      simp only [mulVec, dotProduct, transpose_apply, hB, x1]
      have hsum : ∑ k : Fin n, (b k m : 𝕜) * (if k = i ∨ k = j then (1 : 𝕜) else 0) =
          (b i m : 𝕜) + (b j m : 𝕜) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        have hzero : ∑ k ∈ (Finset.univ.erase i).erase j,
            (b k m : 𝕜) * (if k = i ∨ k = j then (1 : 𝕜) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [hzero, add_zero]
        simp
      rw [hsum]
      simp
    rw [hcalc1 i, hcalc1 j, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (add_nonneg (hb_nonneg i i) (hb_nonneg j i)),
      abs_of_nonneg (add_nonneg (hb_nonneg i j) (hb_nonneg j j))] at heq1
    -- Second test x₂ = e_i - e_j
    let x2 : Fin n → 𝕜 := fun k ↦ if k = i then 1 else if k = j then -1 else 0
    have hx2S : ∀ k ∈ ({i, j} : Finset (Fin n)), ‖x2 k‖ = 1 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simp [x2]
      · rw [Finset.mem_singleton.mp hk']; simp [x2, hij.symm]
    have hx2Not : ∀ k ∉ ({i, j} : Finset (Fin n)), ‖x2 k‖ < 1 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [x2, hk.1, hk.2]
    have heq2 := preserves_max_set_eq_of_unique_max hpres zero_lt_one hx2S hx2Not
      (Finset.mem_insert_self i {j}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have hcalc2 : ∀ m : Fin n, (Bᵀ *ᵥ x2) m = ((b i m - b j m : ℝ) : 𝕜) := by
      intro m
      simp only [mulVec, dotProduct, transpose_apply, hB, x2]
      have hsum : ∑ k : Fin n, (b k m : 𝕜) * (if k = i then (1 : 𝕜) else if k = j then -1 else 0) =
          (b i m : 𝕜) * 1 + (b j m : 𝕜) * (-1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        have hzero : ∑ k ∈ (Finset.univ.erase i).erase j,
            (b k m : 𝕜) * (if k = i then (1 : 𝕜) else if k = j then -1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [hzero, add_zero]
        simp [hij.symm]
      rw [hsum]
      simp [sub_eq_add_neg]
    rw [hcalc2 i, hcalc2 j, RCLike.norm_ofReal, RCLike.norm_ofReal] at heq2
    -- Use strict diagonal dominance to pin down the sign in `heq2`
    rcases hdom with hrow | hcol
    · have h1 := hrow i j hij
      have h2 := hrow j i hij.symm
      -- `b i i + b j i = b i j + b j j` and `|b i i - b j i| = |b i j - b j j|`
      -- If `b i i - b j i = b i j - b j j`, adding `heq1` gives `b i i = b i j`, contradicting `h1`
      rcases abs_eq_abs.mp heq2 with hsame | hopp
      · exfalso; linarith
      · constructor <;> linarith
    · have h1 := hcol i j hij
      have h2 := hcol j i hij.symm
      rw [abs_of_pos (sub_pos.mpr h1), abs_of_neg (sub_neg.mpr h2)] at heq2
      constructor <;> linarith
  have hdiag : ∀ i j : Fin n, b i i = b j j := fun i j ↦ by
    by_cases hij : i = j
    · rw [hij]
    · exact (hpair i j hij).1
  have hsymm : ∀ i j : Fin n, b i j = b j i := fun i j ↦ by
    by_cases hij : i = j
    · rw [hij]
    · exact (hpair i j hij).2
  refine ⟨hdiag, hsymm, ?_⟩
  -- Step 2: When `3 ≤ n`, show all off-diagonal entries are equal, then 0.
  intro hn3
  have hdom_off : ∀ i j : Fin n, i ≠ j → b i j < b i i := by
    intro i j hij
    rcases hdom with hrow | hcol
    · exact hrow i j hij
    · rw [hsymm i j]; exact hcol i j hij
  -- For distinct j, k, l, test `x` with `-1` at `j` and `1` elsewhere.
  have hoff_same_row : ∀ j k l : Fin n, j ≠ k → j ≠ l → b j k = b j l := by
    intro j k l hjk hjl
    let x : Fin n → 𝕜 := fun m ↦ if m = j then -1 else 1
    have hxS : ∀ m ∈ (Finset.univ : Finset (Fin n)), ‖x m‖ = 1 := fun m _ ↦ by
      by_cases hmj : m = j <;> simp [x, hmj]
    have hxNot : ∀ m ∉ (Finset.univ : Finset (Fin n)), ‖x m‖ < 1 := fun m hm ↦
      (hm (Finset.mem_univ m)).elim
    have heq := preserves_max_set_eq_of_unique_max hpres zero_lt_one hxS hxNot
      (Finset.mem_univ k) (Finset.mem_univ l)
    have hcalc : ∀ m : Fin n, (Bᵀ *ᵥ x) m = (((∑ i, b i m) - 2 * b j m : ℝ) : 𝕜) := by
      intro m
      simp only [mulVec, dotProduct, transpose_apply, hB, x]
      have hsplit : ∑ i : Fin n, (b i m : 𝕜) * (if i = j then (-1 : 𝕜) else 1) =
          (∑ i : Fin n, (b i m : 𝕜)) - 2 * (b j m : 𝕜) := by
        rw [← Finset.add_sum_erase Finset.univ
            (fun i ↦ (b i m : 𝕜) * (if i = j then (-1 : 𝕜) else 1)) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ (b i m : 𝕜)) (Finset.mem_univ j)]
        have hrest : ∑ i ∈ Finset.univ.erase j, (b i m : 𝕜) * (if i = j then (-1 : 𝕜) else 1) =
            ∑ i ∈ Finset.univ.erase j, (b i m : 𝕜) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [hrest]
        simp only [↓reduceIte]
        ring
      rw [hsplit]
      push_cast
      rfl
    have hpos : ∀ m : Fin n, j ≠ m → 0 < (∑ i, b i m) - 2 * b j m := by
      intro m hjm
      have hsplit : ∑ i : Fin n, b i m = b j m + b m m +
          ∑ i ∈ (Finset.univ.erase j).erase m, b i m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hm : m ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩
        rw [← Finset.add_sum_erase _ _ hm]
        ring
      have hrem : 0 ≤ ∑ i ∈ (Finset.univ.erase j).erase m, b i m :=
        Finset.sum_nonneg fun i _ ↦ hb_nonneg i m
      have hlt : b j m < b m m := by
        rw [hsymm j m]
        exact hdom_off m j hjm.symm
      linarith
    rw [hcalc k, hcalc l, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (hpos k hjk), abs_of_pos (hpos l hjl), hcolsum k l] at heq
    linarith
  -- Deduce all off-diagonal entries equal a single constant `c = b i0 j0`.
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨1, by omega⟩
  have hi0j0 : i0 ≠ j0 := by
    intro h
    have hv : i0.val = j0.val := congrArg Fin.val h
    simp [i0, j0] at hv
  set a : ℝ := b i0 i0
  set c : ℝ := b i0 j0
  have hdiag_a : ∀ i : Fin n, b i i = a := fun i ↦ hdiag i i0
  have hoff_c : ∀ i j : Fin n, i ≠ j → b i j = c := by
    intro i j hij
    by_cases hi : i = i0
    · rw [hi]; exact hoff_same_row i0 j j0 (hi ▸ hij) hi0j0
    · by_cases hj : j = i0
      · rw [hj, hsymm i i0]; exact hoff_same_row i0 i j0 (Ne.symm hi) hi0j0
      · calc
          b i j = b i i0 := hoff_same_row i j i0 hij hi
          _ = b i0 i := hsymm i i0
          _ = b i0 j0 := hoff_same_row i0 i j0 (Ne.symm hi) hi0j0
  -- Test `u = (1, -1, ..., -1)` at coordinates `i0` and `j0`.
  let u : Fin n → 𝕜 := fun m ↦ if m = i0 then 1 else -1
  have huS : ∀ m ∈ (Finset.univ : Finset (Fin n)), ‖u m‖ = 1 := fun m _ ↦ by
    by_cases hm : m = i0 <;> simp [u, hm]
  have huNot : ∀ m ∉ (Finset.univ : Finset (Fin n)), ‖u m‖ < 1 := fun m hm ↦
    (hm (Finset.mem_univ m)).elim
  have hequ := preserves_max_set_eq_of_unique_max hpres zero_lt_one huS huNot
    (Finset.mem_univ i0) (Finset.mem_univ j0)
  have hbu_i0 : (Bᵀ *ᵥ u) i0 = ((a - ((n : ℝ) - 1) * c : ℝ) : 𝕜) := by
    simp only [mulVec, dotProduct, transpose_apply, hB, u]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte, mul_one, hdiag_a i0]
    have hrest : ∑ i ∈ Finset.univ.erase i0, (b i i0 : 𝕜) * (if i = i0 then (1 : 𝕜) else -1) =
        ∑ _i ∈ Finset.univ.erase i0, (-(c : 𝕜)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), hoff_c i i0 hne, mul_neg_one]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn1k : ((n - 1 : ℕ) : 𝕜) = (((n : ℝ) - 1 : ℝ) : 𝕜) := by exact_mod_cast hn1
    rw [hn1k]
    push_cast
    ring
  have hbu_j0 : (Bᵀ *ᵥ u) j0 = ((-(a + ((n : ℝ) - 3) * c) : ℝ) : 𝕜) := by
    simp only [mulVec, dotProduct, transpose_apply, hB, u]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hjmem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi0j0.symm, Finset.mem_univ j0⟩
    rw [← Finset.add_sum_erase _ _ hjmem]
    simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ (hi0j0.symm h).elim), mul_one,
      mul_neg_one, hoff_c i0 j0 hi0j0, hdiag_a j0]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase j0,
        (b i j0 : 𝕜) * (if i = i0 then (1 : 𝕜) else -1) =
        ∑ _i ∈ (Finset.univ.erase i0).erase j0, (-(c : 𝕜)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne_j0 : i ≠ j0 := (Finset.mem_erase.mp hi).1
      have hne_i0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne_i0 h).elim), hoff_c i j0 hne_j0, mul_neg_one]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hjmem,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn2 : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have : n - 1 - 1 = n - 2 := by omega
      rw [this, Nat.cast_sub (by omega : 2 ≤ n)]
      simp
    have hcast : ((n - 1 - 1 : ℕ) : 𝕜) = (((n : ℝ) - 2 : ℝ) : 𝕜) := by
      exact_mod_cast hn2
    rw [hcast]
    push_cast
    ring
  rw [hbu_i0, hbu_j0, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_neg] at hequ
  have ha_gt_c : c < a := hdom_off i0 j0 hi0j0
  have hc_nonneg : 0 ≤ c := hb_nonneg i0 j0
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hrhs_pos : 0 < a + ((n : ℝ) - 3) * c := by nlinarith
  rw [abs_of_pos hrhs_pos] at hequ
  have hc_zero : c = 0 := by
    rcases (abs_eq hrhs_pos.le).mp hequ with h1 | h2
    · nlinarith
    · nlinarith
  intro i j hij
  rw [hoff_c i j hij, hc_zero]

/-- Backward direction of `strictlyDiagDom_preserves_unique_max_iff` for the `n = 2` Hermitian
case. -/
private lemma preserves_unique_max_of_hermitian_two
    (A : Matrix (Fin 2) (Fin 2) 𝕜) (hAherm : A = Aᴴ)
    {r : ℝ} (hA00 : A 0 0 = (r : 𝕜)) (hA11 : A 1 1 = (r : 𝕜)) (hlt : ‖A 0 1‖ < r) :
    ∀ (x : Fin 2 → 𝕜) (p : Fin 2),
      (∀ s : Fin 2, s ≠ p → ‖x s‖ < ‖x p‖) →
        ∀ s : Fin 2, s ≠ p → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) p‖ := by
  intro x p hxp q hqp
  have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hlt
  have hrne : (r : 𝕜) ≠ 0 := by exact_mod_cast hrpos.ne'
  set β : 𝕜 := star (A 0 1) / (r : 𝕜)
  have hβ : ‖β‖ < 1 := by
    dsimp [β]
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hrpos]
    exact (div_lt_one hrpos).mpr hlt
  have hA10 : A 1 0 = star (A 0 1) := by
    have := congrFun (congrFun hAherm 1) 0
    simpa [conjTranspose_apply] using this
  have hAt : Aᵀ = (r : 𝕜) • hermitianTwoMatrix β := by
    ext i j
    fin_cases i <;> fin_cases j
    · change A 0 0 = (r : 𝕜) * 1
      simpa using hA00
    · change A 1 0 = (r : 𝕜) * β
      rw [hA10]
      exact (mul_div_cancel₀ _ hrne).symm
    · change A 0 1 = (r : 𝕜) * star β
      dsimp [β]
      rw [map_div₀, RingHomCompTriple.comp_apply, RCLike.conj_ofReal]
      simp only [RingHom.id_apply]
      exact (mul_div_cancel₀ _ hrne).symm
    · change A 1 1 = (r : 𝕜) * 1
      simpa using hA11
  rw [hAt, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  fin_cases p <;> fin_cases q
  · exact (hqp rfl).elim
  · exact (hermitianTwoMatrix_mulVec_norm_le_iff hβ x).mpr (hxp 1 one_ne_zero).le
  · exact (hermitianTwoMatrix_mulVec_norm_le_iff' hβ x).mpr (hxp 0 zero_ne_one).le
  · exact (hqp rfl).elim

/-- Let `A` be a strictly row- or column-diagonally dominant `n × n` matrix over `𝕜`
(`[RCLike 𝕜]`, `[NeZero n]`) with real diagonal entries exceeding the moduli of all off-diagonal
entries in their row or column. Then `Aᵀ` preserves the index of a unique maximal coordinate
modulus if and only if either `n = 2` and `A` is Hermitian with equal diagonal entries exceeding
`‖A 0 1‖`, or `A = A 0 0 • 1`. -/
theorem strictlyDiagDom_preserves_unique_max_iff {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hdom :
      (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A j k‖ < r) ∨
      (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A k j‖ < r)) :
    (∀ (x : Fin n → 𝕜) (r : Fin n),
        (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
          ∀ s : Fin n, s ≠ r → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖) ↔
      ((∃ hn : n = 2, A = Aᴴ ∧
          ∃ r : ℝ, A ⟨0, by omega⟩ ⟨0, by omega⟩ = (r : 𝕜) ∧
            A ⟨1, by omega⟩ ⟨1, by omega⟩ = (r : 𝕜) ∧
            ‖A ⟨0, by omega⟩ ⟨1, by omega⟩‖ < r) ∨
        A = A ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos n⟩ • (1 : Matrix (Fin n) (Fin n) 𝕜)) := by
  classical
  constructor
  · intro hpres
    by_cases hn1 : n = 1
    · right
      ext i j
      have hi : i = ⟨0, NeZero.pos n⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, NeZero.pos n⟩ := Fin.ext (by omega)
      subst hi; subst hj
      simp
    have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
    obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ∑ i, ‖A i j‖)
      hne_univ
    let i0 : Fin n := ⟨0, NeZero.pos n⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap i0 k0
    let d : Fin n → 𝕜 := fun i ↦
      if i = i0 then 1
      else if A (σ i) (σ i0) = 0 then 1
      else star (A (σ i) (σ i0)) / (‖A (σ i) (σ i0)‖ : 𝕜)
    have hd_norm : ∀ i, ‖d i‖ = 1 := by
      intro i
      dsimp [d]
      split_ifs with h1 h2
      · simp
      · simp
      · have hpos : 0 < ‖A (σ i) (σ i0)‖ := norm_pos_iff.mpr h2
        rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']
    set B : Matrix (Fin n) (Fin n) 𝕜 := conjPermPhase A σ d with hB_def
    have hB_pres : ∀ (x : Fin n → 𝕜) (r : Fin n),
        (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
          ∀ s : Fin n, s ≠ r → ‖(Bᵀ *ᵥ x) s‖ ≤ ‖(Bᵀ *ᵥ x) r‖ :=
      conjPermPhase_preserves hpres σ hd_norm
    have hB_dom :
        (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, B j j = (r : 𝕜) ∧ ‖B j k‖ < r) ∨
        (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, B j j = (r : 𝕜) ∧ ‖B k j‖ < r) :=
      conjPermPhase_diagDom hdom σ hd_norm
    have hB_diag_pos : ∀ j : Fin n, ∃ r : ℝ, 0 < r ∧ B j j = (r : 𝕜) := by
      intro j
      obtain ⟨k, hkj⟩ : ∃ k : Fin n, j ≠ k := by
        by_cases hj0 : j = i0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          rw [hj0]
          intro h
          have hv := congrArg Fin.val h
          simp [i0] at hv
        · exact ⟨i0, hj0⟩
      rcases hB_dom with hrow | hcol
      · obtain ⟨r, hr, hlt⟩ := hrow j k hkj
        exact ⟨r, lt_of_le_of_lt (norm_nonneg _) hlt, hr⟩
      · obtain ⟨r, hr, hlt⟩ := hcol j k hkj
        exact ⟨r, lt_of_le_of_lt (norm_nonneg _) hlt, hr⟩
    have hB_col0 : ∀ i : Fin n, B i i0 = (‖B i i0‖ : 𝕜) := by
      intro i
      by_cases hi : i = i0
      · subst hi
        obtain ⟨r, hr, hBi0⟩ := hB_diag_pos i0
        rw [hBi0, RCLike.norm_ofReal, abs_of_pos hr]
      · simp only [hB_def, conjPermPhase, of_apply]
        have hdi0 : d i0 = 1 := by simp [d]
        rw [hdi0, star_one, mul_one]
        dsimp [d]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
        split_ifs with hz
        · simp [hz]
        · have hpos : 0 < ‖A (σ i) (σ i0)‖ := norm_pos_iff.mpr hz
          have hne : ((‖A (σ i) (σ i0)‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
          have hval : starRingEnd 𝕜 (A (σ i) (σ i0)) / (‖A (σ i) (σ i0)‖ : 𝕜) * A (σ i) (σ i0) =
              (‖A (σ i) (σ i0)‖ : 𝕜) := by
            rw [div_mul_eq_mul_div, RCLike.conj_mul, sq, mul_div_cancel_right₀ _ hne]
          rw [hval, RCLike.norm_ofReal, abs_of_pos hpos]
    have hB_col0_max : ∀ j : Fin n, ∑ i, ‖B i j‖ ≤ ∑ i, ‖B i i0‖ := by
      intro j
      have hBnorm : ∀ i m : Fin n, ‖B i m‖ = ‖A (σ i) (σ m)‖ := fun i m ↦ by
        simp [hB_def, conjPermPhase, norm_mul, hd_norm]
      simp_rw [hBnorm]
      rw [Fintype.sum_equiv σ (fun i ↦ ‖A (σ i) (σ j)‖) (fun i ↦ ‖A i (σ j)‖) (fun _ ↦ rfl),
        Fintype.sum_equiv σ (fun i ↦ ‖A (σ i) (σ i0)‖) (fun i ↦ ‖A i (σ i0)‖) (fun _ ↦ rfl)]
      have hσ0 : σ i0 = k0 := Equiv.swap_apply_left i0 k0
      rw [hσ0]
      exact hk0_max (σ j) (Finset.mem_univ _)
    have hB_all_nonneg_and_sum :
        (∀ i j : Fin n, B i j = (‖B i j‖ : 𝕜)) ∧
        (∀ j k : Fin n, ∑ i, ‖B i j‖ = ∑ i, ‖B i k‖) := by
      let ones : Fin n → 𝕜 := fun _ ↦ 1
      have h1S : ∀ m ∈ (Finset.univ : Finset (Fin n)), ‖ones m‖ = 1 := fun _ _ ↦ norm_one
      have h1Not : ∀ m ∉ (Finset.univ : Finset (Fin n)), ‖ones m‖ < 1 := fun m hm ↦
        (hm (Finset.mem_univ m)).elim
      have hnorm_eq : ∀ j : Fin n, ‖∑ i, B i j‖ = ∑ i, ‖B i i0‖ := by
        intro j
        have heq := preserves_max_set_eq_of_unique_max hB_pres zero_lt_one h1S h1Not
          (Finset.mem_univ j) (Finset.mem_univ i0)
        simp only [mulVec, dotProduct, transpose_apply, ones, mul_one] at heq
        rw [heq]
        have hsum0 : ∑ i, B i i0 = ((∑ i, ‖B i i0‖ : ℝ) : 𝕜) := by
          calc
            ∑ i, B i i0 = ∑ i, (‖B i i0‖ : 𝕜) := Finset.sum_congr rfl fun i _ ↦ hB_col0 i
            _ = ((∑ i, ‖B i i0‖ : ℝ) : 𝕜) := (map_sum (algebraMap ℝ 𝕜) _ _).symm
        rw [hsum0, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      have hcol_norm_eq : ∀ j : Fin n, ∑ i, ‖B i j‖ = ∑ i, ‖B i i0‖ := by
        intro j
        apply le_antisymm (hB_col0_max j)
        rw [← hnorm_eq j]
        exact norm_sum_le Finset.univ (fun i ↦ B i j)
      refine ⟨?_, fun j k ↦ by rw [hcol_norm_eq j, hcol_norm_eq k]⟩
      intro i j
      obtain ⟨r, hr, hBjj⟩ := hB_diag_pos j
      exact eq_ofReal_norm_of_norm_sum_eq_sum_norm (fun k ↦ B k j)
        (by rw [hnorm_eq j, hcol_norm_eq j]) hr hBjj i
    let b : Fin n → Fin n → ℝ := fun i j ↦ ‖B i j‖
    have hb_dom :
        (∀ j k : Fin n, j ≠ k → b j k < b j j) ∨
        (∀ j k : Fin n, j ≠ k → b k j < b j j) := by
      rcases hB_dom with hrow | hcol
      · left
        intro j k hjk
        obtain ⟨r, hr, hlt⟩ := hrow j k hjk
        have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hlt
        have hbjj : b j j = r := by dsimp [b]; rw [hr, RCLike.norm_ofReal, abs_of_pos hrpos]
        rw [hbjj]
        exact hlt
      · right
        intro j k hjk
        obtain ⟨r, hr, hlt⟩ := hcol j k hjk
        have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hlt
        have hbjj : b j j = r := by dsimp [b]; rw [hr, RCLike.norm_ofReal, abs_of_pos hrpos]
        rw [hbjj]
        exact hlt
    obtain ⟨hb_diag, hb_symm, hb_three⟩ := normalized_real_structure b
      hB_all_nonneg_and_sum.1 (fun i j ↦ norm_nonneg (B i j)) hb_dom hB_all_nonneg_and_sum.2 hB_pres
    have hdd : ∀ m : Fin n, star (d m) * d m = 1 := fun m ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, hd_norm m]; simp
    have hB_eq_A : ∀ i j : Fin n, A (σ i) (σ j) = star (d i) * B i j * d j := by
      intro i j
      simp only [hB_def, conjPermPhase, of_apply]
      calc
        A (σ i) (σ j) = 1 * A (σ i) (σ j) * 1 := by ring
        _ = (star (d i) * d i) * A (σ i) (σ j) * (star (d j) * d j) := by rw [hdd i, hdd j]
        _ = star (d i) * (d i * A (σ i) (σ j) * star (d j)) * d j := by ring
    have hA_diag : ∀ m : Fin n, A m m = (b i0 i0 : 𝕜) := fun m ↦ by
      rw [← Equiv.apply_symm_apply σ m, hB_eq_A (σ.symm m) (σ.symm m)]
      calc
        star (d (σ.symm m)) * B (σ.symm m) (σ.symm m) * d (σ.symm m) =
            (star (d (σ.symm m)) * d (σ.symm m)) * B (σ.symm m) (σ.symm m) := by ring
        _ = B (σ.symm m) (σ.symm m) := by rw [hdd, one_mul]
        _ = (b i0 i0 : 𝕜) := by
          rw [hB_all_nonneg_and_sum.1]
          exact congrArg (fun t : ℝ ↦ (t : 𝕜)) (hb_diag (σ.symm m) i0)
    by_cases hn2_eq : n = 2
    · left
      refine ⟨hn2_eq, ?_, ?_⟩
      · ext i j
        have hBs : B = Bᴴ := by
          ext p q
          rw [conjTranspose_apply, hB_all_nonneg_and_sum.1 p q, hB_all_nonneg_and_sum.1 q p,
            RCLike.star_def, RCLike.conj_ofReal]
          exact congrArg (fun t : ℝ ↦ (t : 𝕜)) (hb_symm p q)
        rw [← Equiv.apply_symm_apply σ i, ← Equiv.apply_symm_apply σ j]
        simp only [conjTranspose_apply]
        rw [hB_eq_A (σ.symm i) (σ.symm j), hB_eq_A (σ.symm j) (σ.symm i)]
        have hBpq : star (B (σ.symm j) (σ.symm i)) = B (σ.symm i) (σ.symm j) := by
          have := congrFun (congrFun hBs (σ.symm i)) (σ.symm j)
          simpa [conjTranspose_apply] using this.symm
        simp only [star_mul, star_star, hBpq]
        ring
      · let idx0 : Fin n := ⟨0, by omega⟩
        let idx1 : Fin n := ⟨1, by omega⟩
        have h01 : idx0 ≠ idx1 := by
          intro h
          have hv := congrArg Fin.val h
          simp [idx0, idx1] at hv
        refine ⟨b i0 i0, hA_diag idx0, hA_diag idx1, ?_⟩
        change ‖A idx0 idx1‖ < b i0 i0
        rw [← Equiv.apply_symm_apply σ idx0, ← Equiv.apply_symm_apply σ idx1,
          hB_eq_A (σ.symm idx0) (σ.symm idx1)]
        simp only [norm_mul, norm_star, hd_norm, one_mul, mul_one]
        have hne' : σ.symm idx0 ≠ σ.symm idx1 := σ.symm.injective.ne h01
        rcases hb_dom with hrow | hcol
        · rw [← hb_diag (σ.symm idx0) i0]
          exact hrow (σ.symm idx0) (σ.symm idx1) hne'
        · rw [← hb_diag (σ.symm idx1) i0]
          exact hcol (σ.symm idx1) (σ.symm idx0) hne'.symm
    · right
      have hoff0 := hb_three (by omega)
      ext i j
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hA_diag i0]
      by_cases hij : i = j
      · subst hij; simp [hA_diag i]
      · simp only [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), mul_zero]
        rw [← Equiv.apply_symm_apply σ i, ← Equiv.apply_symm_apply σ j,
          hB_eq_A (σ.symm i) (σ.symm j), hB_all_nonneg_and_sum.1,
          show ‖B (σ.symm i) (σ.symm j)‖ = 0 from
            hoff0 (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)]
        simp
  · rintro (⟨hn2, hAherm, r, hA00, hA11, hlt⟩ | hAscal)
    · subst hn2
      exact preserves_unique_max_of_hermitian_two A hAherm hA00 hA11 hlt
    · intro x p hxp q hqp
      rw [hAscal, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hxp q hqp).le (norm_nonneg _)

/-- For `3 ≤ n`, a strictly diagonally dominant `n × n` matrix whose transpose preserves the
unique maximal coordinate modulus is a positive real scalar multiple of the identity matrix. -/
theorem strictlyDiagDom_eq_smul_one_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hdom :
      (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A j k‖ < r) ∨
      (∀ j k : Fin n, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A k j‖ < r))
    (hpres : ∀ (x : Fin n → 𝕜) (r : Fin n),
      (∀ s : Fin n, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin n, s ≠ r → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖) :
    ∃ γ : ℝ, 0 < γ ∧ A = (γ : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  have _ : NeZero n := ⟨by omega⟩
  have hiff := (strictlyDiagDom_preserves_unique_max_iff A hdom).mp hpres
  rcases hiff with ⟨hn2, _⟩ | hscal
  · omega
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [i0, i1] at hv
    rcases hdom with hrow | hcol
    · obtain ⟨γ, hγ, hlt⟩ := hrow i0 i1 h01
      refine ⟨γ, lt_of_le_of_lt (norm_nonneg _) hlt, ?_⟩
      rw [hscal, show A ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos n⟩ = (γ : 𝕜) from hγ]
    · obtain ⟨γ, hγ, hlt⟩ := hcol i0 i1 h01
      refine ⟨γ, lt_of_le_of_lt (norm_nonneg _) hlt, ?_⟩
      rw [hscal, show A ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos n⟩ = (γ : 𝕜) from hγ]

/-- Specialization of `strictlyDiagDom_eq_smul_one_of_three_le` to `3 × 3` matrices. -/
theorem strictlyDiagDom_three_eq_smul_one
    (A : Matrix (Fin 3) (Fin 3) 𝕜)
    (hdom :
      (∀ j k : Fin 3, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A j k‖ < r) ∨
      (∀ j k : Fin 3, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A k j‖ < r))
    (hpres : ∀ (x : Fin 3 → 𝕜) (r : Fin 3),
      (∀ s : Fin 3, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin 3, s ≠ r → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖) :
    ∃ γ : ℝ, 0 < γ ∧ A = (γ : 𝕜) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) :=
  strictlyDiagDom_eq_smul_one_of_three_le (le_refl 3) A hdom hpres

end StrictlyDiagDom

end Matrix

end Papers.arxiv_2407_19276
