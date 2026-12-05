module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2403_10626.Defs

/-!
# Skew-Symmetric Matrix Mutation Congruence and Associated $\mathbb{F}_2$-Quadratic Forms

This module establishes the unimodular integer congruence and $\mathbb{F}_2$-quadratic form
invariance of skew-symmetric matrix mutation for Seven and Ünal (`arXiv:2403.10626v2`):

1. **Mutation involution congruence matrix $E(B, k)$**: `mutationCongrMatrix B k` satisfies
   `mutationCongrMatrix B k * mutationCongrMatrix B k = 1`, `(mutationCongrMatrix B k).det = -1`,
   and `(mutationCongrMatrix B k)ᵀ * B * mutationCongrMatrix B k = TauCeti.squareMatrixMutation B k`
   for skew-symmetric `B`, showing that mutation-equivalent skew-symmetric integer matrices are
   unimodularly congruent over $\mathbb{Z}$ (`IsMutationEquivalent.isCongruentInt`) and have equal
   modulo-$2$ rank (`IsMutationEquivalent.rank_mod2Map_eq`).
2. **Invariance of the skew quadratic form $Q_B$**: `skewQuadFormStepIsometryEquiv` and
   `skewQuadFormIsometryEquivOfWord` construct explicit $\mathbb{F}_2$-quadratic isometries along
   single mutations and arbitrary mutation words, yielding
   `IsMutationEquivalent.equivalent_skewQuadForm`.
3. **Invariance of companion associated quadratic forms $q_A$**: combining the companion identity
   `assocQuadForm_eq_skewQuadForm` with `IsMutationEquivalent.equivalent_skewQuadForm` proves that
   quasi-Cartan companions of mutation-equivalent skew-symmetric matrices have isomorphic
   associated quadratic forms (`equivalent_assocQuadForm_of_isMutationEquivalent`) and equal
   modulo-$2$ rank (`rank_mod2Map_eq_of_isMutationEquivalent`).

## Main declarations

- `Papers.«arxiv-2403.10626».mutationCongrMatrix`,
  `Papers.«arxiv-2403.10626».mutationCongrMatrix_mul_self`,
  `Papers.«arxiv-2403.10626».det_mutationCongrMatrix`,
  `Papers.«arxiv-2403.10626».isUnimodular_mutationCongrMatrix`,
  `Papers.«arxiv-2403.10626».mutationCongrMatrix_congr_eq_squareMatrixMutation`,
  `Papers.«arxiv-2403.10626».isCongruentInt_squareMatrixMutation`,
  `Papers.«arxiv-2403.10626».IsMutationEquivalent.isCongruentInt`,
  `Papers.«arxiv-2403.10626».IsCongruentInt.rank_mod2Map_eq`,
  `Papers.«arxiv-2403.10626».IsMutationEquivalent.rank_mod2Map_eq`
- `Papers.«arxiv-2403.10626».mutationCongrMod2LinearEquiv`,
  `Papers.«arxiv-2403.10626».skewQuadForm_comp_mutationCongrMatrix`,
  `Papers.«arxiv-2403.10626».skewQuadFormStepIsometryEquiv`,
  `Papers.«arxiv-2403.10626».skewQuadFormIsometryEquivOfWord`,
  `Papers.«arxiv-2403.10626».IsMutationEquivalent.nonempty_isometryEquiv_skewQuadForm`,
  `Papers.«arxiv-2403.10626».IsMutationEquivalent.equivalent_skewQuadForm`
- `Papers.«arxiv-2403.10626».mod2Map_eq_of_isQuasiCartanCompanion`,
  `Papers.«arxiv-2403.10626».rank_mod2Map_eq_of_isMutationEquivalent`,
  `Papers.«arxiv-2403.10626».nonempty_isometryEquiv_assocQuadForm_of_mutEquiv`,
  `Papers.«arxiv-2403.10626».equivalent_assocQuadForm_of_isMutationEquivalent`

## Source correspondence

- `eq:matrix-mutation`: `mutationCongrMatrix`,
  `mutationCongrMatrix_congr_eq_squareMatrixMutation`,
  `IsMutationEquivalent.isCongruentInt`, `IsCongruentInt.rank_mod2Map_eq`,
  `IsMutationEquivalent.rank_mod2Map_eq`.
- `prop:skew-quad`: `skewQuadFormStepIsometryEquiv`, `skewQuadFormIsometryEquivOfWord`,
  `IsMutationEquivalent.nonempty_isometryEquiv_skewQuadForm`,
  `IsMutationEquivalent.equivalent_skewQuadForm`.
- `cor:skew-quad`: `nonempty_isometryEquiv_assocQuadForm_of_mutEquiv`,
  `equivalent_assocQuadForm_of_isMutationEquivalent`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_10626

/-! ### 1. Mutation Involution Congruence Matrix and Integer Congruence -/

section MutationCongruenceInt

/-- Elementary unimodular involution matrix `E(B, k)` realizing single-step mutation in direction
`k` of a skew-symmetric integer matrix `B` via `E(B, k)ᵀ * B * E(B, k)`. -/
def mutationCongrMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = k then (if j = k then -1 else (B k j)⁺) else (if i = j then 1 else 0)

theorem mutationCongrMatrix_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    mutationCongrMatrix B k =
      Matrix.of fun i j ↦
        if i = k then (if j = k then -1 else (B k j)⁺) else (if i = j then 1 else 0) := rfl

@[simp, grind =]
theorem mutationCongrMatrix_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k i j : Fin n) :
    mutationCongrMatrix B k i j =
      if i = k then (if j = k then -1 else (B k j)⁺) else (if i = j then 1 else 0) := rfl

/-- The transpose of `mutationCongrMatrix B k` is the elementary row-transvection-negation matrix
`TauCeti.rowTransvectionNegMatrix k (fun j ↦ (B k j)⁺)`. -/
theorem transpose_mutationCongrMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (mutationCongrMatrix B k)ᵀ = TauCeti.rowTransvectionNegMatrix k (fun j ↦ (B k j)⁺) := by
  ext i j
  rw [Matrix.transpose_apply, mutationCongrMatrix_apply, TauCeti.rowTransvectionNegMatrix_apply]
  by_cases hj : j = k <;> by_cases hi : i = k
  · subst hi hj
    simp only [↓reduceIte, Matrix.one_apply_eq, Function.update_self, Pi.single_eq_same, mul_one]
    omega
  · subst hj
    simp only [↓reduceIte, hi, Matrix.one_apply_ne hi, Function.update_of_ne hi,
      Pi.single_eq_same, Pi.neg_apply, mul_one, zero_sub, neg_neg]
  · subst hi
    have hij : i ≠ j := Ne.symm hj
    simp only [hj, ↓reduceIte, Matrix.one_apply_ne hij, Pi.single_eq_of_ne hj, mul_zero,
      sub_zero]
  · simp only [hj, ↓reduceIte, Matrix.one_apply, Pi.single_eq_of_ne hj, mul_zero, sub_zero,
      eq_comm]

/-- `mutationCongrMatrix B k` is an involution (`E(B, k) * E(B, k) = 1`). -/
@[simp, grind =]
theorem mutationCongrMatrix_mul_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    mutationCongrMatrix B k * mutationCongrMatrix B k = 1 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, transpose_mutationCongrMatrix,
    TauCeti.rowTransvectionNegMatrix_mul_self, Matrix.transpose_one]

/-- The determinant of `mutationCongrMatrix B k` equals `-1`. -/
@[simp, grind =]
theorem det_mutationCongrMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (mutationCongrMatrix B k).det = -1 := by
  rw [← Matrix.det_transpose, transpose_mutationCongrMatrix, TauCeti.det_rowTransvectionNegMatrix]

/-- `mutationCongrMatrix B k` is unimodular over `ℤ` for every `B` and `k`. -/
theorem isUnimodular_mutationCongrMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    IsUnimodular (mutationCongrMatrix B k) :=
  Or.inr (det_mutationCongrMatrix B k)

private theorem transpose_mutationCongrMatrix_mul_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (k i j : Fin n) :
    ((mutationCongrMatrix B k)ᵀ * B) i j =
      if i = k then -B k j else B i j + (B k i)⁺ * B k j := by
  rw [transpose_mutationCongrMatrix, TauCeti.rowTransvectionNegMatrix_mul_apply]

private theorem mul_mutationCongrMatrix_apply {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℤ)
    (k i j : Fin n) :
    (M * mutationCongrMatrix B k) i j =
      if j = k then -M i k else M i j + (B k j)⁺ * M i k := by
  have h := TauCeti.rowTransvectionNegMatrix_mul_apply k (fun m ↦ (B k m)⁺) Mᵀ j i
  rw [← transpose_mutationCongrMatrix, ← Matrix.transpose_mul] at h
  simpa only [Matrix.transpose_apply] using h

private theorem mul_posPart_add_negPart_mul (a b : ℤ) :
    a * b⁺ + a⁻ * b = a⁺ * b⁺ - a⁻ * b⁻ := by
  have ha : a = a⁺ - a⁻ := (posPart_sub_negPart a).symm
  have hb : b = b⁺ - b⁻ := (posPart_sub_negPart b).symm
  calc
    a * b⁺ + a⁻ * b = (a⁺ - a⁻) * b⁺ + a⁻ * (b⁺ - b⁻) := by rw [← ha, ← hb]
    _ = a⁺ * b⁺ - a⁻ * b⁻ := by ring

/-- For any skew-symmetric integer matrix `B`, congruence by `mutationCongrMatrix B k` equals the
single-step matrix mutation `TauCeti.squareMatrixMutation B k`. -/
theorem mutationCongrMatrix_congr_eq_squareMatrixMutation {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) (k : Fin n) :
    (mutationCongrMatrix B k)ᵀ * B * mutationCongrMatrix B k =
      TauCeti.squareMatrixMutation B k := by
  have hkk : B k k = 0 := diag_eq_zero_of_skew hB k
  ext i j
  rw [mul_mutationCongrMatrix_apply]
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte, transpose_mutationCongrMatrix_mul_apply,
      TauCeti.squareMatrixMutation_apply_col]
    by_cases hi : i = j
    · subst hi; simp [hkk]
    · simp [hi, hkk]
  · simp only [hj, ↓reduceIte, transpose_mutationCongrMatrix_mul_apply]
    by_cases hi : i = k
    · subst hi
      simp [TauCeti.squareMatrixMutation_apply_row, hkk]
    · rw [TauCeti.squareMatrixMutation_apply_of_ne hi hj]
      have hskew : B k i = -B i k := by
        have h := congr_fun (congr_fun hB i) k
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
      have hpos : (B k i)⁺ = (B i k)⁻ := by rw [hskew, posPart_neg]
      simp only [hi, ↓reduceIte, hkk, mul_zero, add_zero, hpos]
      have hident := mul_posPart_add_negPart_mul (B i k) (B k j)
      linarith

/-- Any single-step mutation of a skew-symmetric integer matrix `B` is unimodularly congruent over
`ℤ` to `B`. -/
theorem isCongruentInt_squareMatrixMutation {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k : Fin n) :
    IsCongruentInt B (TauCeti.squareMatrixMutation B k) :=
  ⟨mutationCongrMatrix B k, isUnimodular_mutationCongrMatrix B k,
    mutationCongrMatrix_congr_eq_squareMatrixMutation hB k⟩

/-- Skew-symmetric integer matrices that are mutation equivalent are unimodularly congruent over
`ℤ`. -/
theorem IsMutationEquivalent.isCongruentInt {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (hMut : IsMutationEquivalent B B') :
    IsCongruentInt B B' := by
  obtain ⟨w, rfl⟩ := hMut
  induction w generalizing B with
  | nil => exact IsCongruentInt.refl B
  | cons k w ih =>
    exact (isCongruentInt_squareMatrixMutation hB k).trans (ih (squareMatrixMutation_skew hB k))

/-- Unimodular congruence over `ℤ` preserves the `ZMod 2`-rank of modulo-`2` reductions. -/
theorem IsCongruentInt.rank_mod2Map_eq {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsCongruentInt B B') :
    (mod2Map B).rank = (mod2Map B').rank := by
  obtain ⟨P, hP, rfl⟩ := h
  have hunit : IsUnit (mod2Map P).det := by
    rw [det_mod2Map]; rcases hP with hd | hd <;> simp [hd]
  have hunitT : IsUnit ((mod2Map P)ᵀ).det := by
    rw [Matrix.det_transpose]; exact hunit
  rw [mod2Map_mul, mod2Map_mul, mod2Map_transpose,
    Matrix.rank_mul_eq_left_of_isUnit_det (mod2Map P) _ hunit,
    Matrix.rank_mul_eq_right_of_isUnit_det (mod2Map P)ᵀ _ hunitT]

/-- Mutation-equivalent skew-symmetric integer matrices have the same modulo-`2` rank. -/
theorem IsMutationEquivalent.rank_mod2Map_eq {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (hMut : IsMutationEquivalent B B') :
    (mod2Map B).rank = (mod2Map B').rank :=
  (hMut.isCongruentInt hB).rank_mod2Map_eq

/-- Every quasi-Cartan companion `A` of a skew-symmetric integer matrix `B` has the same modulo-`2`
reduction as `B`. -/
theorem mod2Map_eq_of_isQuasiCartanCompanion {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℤ}
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1)) :
    mod2Map A = mod2Map B := by
  rcases isQuasiCartanCompanion_const_one_iff.mp hBA with ⟨hBskew, ⟨_, hAdiag⟩, habs⟩
  ext i j
  rw [mod2Map_apply, mod2Map_apply]
  by_cases hij : i = j
  · subst hij
    rw [hAdiag i, diag_eq_zero_of_skew hBskew i]
    decide
  · rw [← ZMod.intCast_abs_mod_two (A i j), ← ZMod.intCast_abs_mod_two (B i j), habs i j hij]

/-- Quasi-Cartan companions of mutation-equivalent skew-symmetric integer matrices have equal
modulo-`2` rank. -/
theorem rank_mod2Map_eq_of_isMutationEquivalent {n : ℕ}
    {B B' A A' : Matrix (Fin n) (Fin n) ℤ}
    (hMut : IsMutationEquivalent B B')
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1))
    (hB'A' : TauCeti.IsQuasiCartanCompanion B' A' (fun _ ↦ 1)) :
    (mod2Map A).rank = (mod2Map A').rank := by
  rw [mod2Map_eq_of_isQuasiCartanCompanion hBA, mod2Map_eq_of_isQuasiCartanCompanion hB'A']
  exact hMut.rank_mod2Map_eq (isQuasiCartanCompanion_const_one_iff.mp hBA).1

end MutationCongruenceInt

/-! ### 2. Mutation Invariance of the Skew Quadratic Form $Q_B$ and Companion Form $q_A$ -/

section SkewQuadFormInvariance

/-- Explicit `ZMod 2`-linear involution on `Fin n → ZMod 2` induced by column-vector multiplication
by `mod2Map (mutationCongrMatrix B k)`. -/
def mutationCongrMod2LinearEquiv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun u := mod2Map (mutationCongrMatrix B k) *ᵥ u
  map_add' u v := Matrix.mulVec_add _ u v
  map_smul' c u := by simp [Matrix.mulVec_smul]
  invFun u := mod2Map (mutationCongrMatrix B k) *ᵥ u
  left_inv u := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← mod2Map_mul, mutationCongrMatrix_mul_self, mod2Map_one,
      Matrix.one_mulVec]
  right_inv u := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← mod2Map_mul, mutationCongrMatrix_mul_self, mod2Map_one,
      Matrix.one_mulVec]

theorem mutationCongrMod2LinearEquiv_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (mutationCongrMod2LinearEquiv B k : (Fin n → ZMod 2) → (Fin n → ZMod 2)) =
      fun u ↦ mod2Map (mutationCongrMatrix B k) *ᵥ u := rfl

@[simp, grind =]
theorem mutationCongrMod2LinearEquiv_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n)
    (u : Fin n → ZMod 2) :
    mutationCongrMod2LinearEquiv B k u = mod2Map (mutationCongrMatrix B k) *ᵥ u := rfl

@[simp, grind =]
theorem mutationCongrMod2LinearEquiv_symm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (mutationCongrMod2LinearEquiv B k).symm = mutationCongrMod2LinearEquiv B k := rfl

private theorem quadForm_add_apply {n : ℕ}
    (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)) (x y : Fin n → ZMod 2) :
    Q (x + y) = Q x + Q y + Q.polarBilin x y := by
  rw [QuadraticMap.polarBilin_apply_apply Q x y, QuadraticMap.polar]
  ring

private theorem mod2Map_mutationCongrMatrix_mulVec_single_same {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    mod2Map (mutationCongrMatrix B k) *ᵥ Pi.single k (1 : ZMod 2) = Pi.single k (1 : ZMod 2) := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, mod2Map_apply, mutationCongrMatrix_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, Pi.single_eq_same]
    decide
  · simp [hik]

private theorem mod2Map_mutationCongrMatrix_mulVec_single_of_ne {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) {k j : Fin n} (hjk : j ≠ k) :
    mod2Map (mutationCongrMatrix B k) *ᵥ Pi.single j (1 : ZMod 2) =
      Pi.single j (1 : ZMod 2) + (((B k j)⁺ : ℤ) : ZMod 2) • Pi.single k (1 : ZMod 2) := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, mod2Map_apply, mutationCongrMatrix_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    simp [hjk, Ne.symm hjk]
  · by_cases hij : i = j
    · subst hij
      simp [hik]
    · simp [hik, hij]

/-- Composing `skewQuadForm B hB` with `Matrix.toLin' (mod2Map (mutationCongrMatrix B k))` yields
`skewQuadForm` of the mutated skew-symmetric matrix `TauCeti.squareMatrixMutation B k`. -/
theorem skewQuadForm_comp_mutationCongrMatrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k : Fin n) :
    (skewQuadForm B hB).comp (Matrix.toLin' (mod2Map (mutationCongrMatrix B k))) =
      skewQuadForm (TauCeti.squareMatrixMutation B k) (squareMatrixMutation_skew hB k) := by
  refine eq_skewQuadForm_of_polarBilin_and_single (squareMatrixMutation_skew hB k) _ ?_ ?_
  · refine LinearMap.ext₂ fun u w ↦ ?_
    rw [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply, polarBilin_skewQuadForm,
      Matrix.toLin'_apply, Matrix.toLin'_apply, ← mod2Bilin_congr,
      mutationCongrMatrix_congr_eq_squareMatrixMutation hB k]
  · intro j
    rw [QuadraticMap.comp_apply, Matrix.toLin'_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [mod2Map_mutationCongrMatrix_mulVec_single_same, skewQuadForm_single_one]
    · rw [mod2Map_mutationCongrMatrix_mulVec_single_of_ne B hjk, quadForm_add_apply,
        skewQuadForm_single_one, QuadraticMap.map_smul, skewQuadForm_single_one, smul_eq_mul,
        mul_one, polarBilin_skewQuadForm, LinearMap.map_smul, smul_eq_mul]
      have hbil : mod2Bilin B (Pi.single j (1 : ZMod 2)) (Pi.single k (1 : ZMod 2)) =
          (B j k : ZMod 2) := by
        rw [mod2Bilin_apply, Matrix.mulVec_single_one, dotProduct_comm,
          dotProduct_single_one, Matrix.col_apply, mod2Map_apply]
      rw [hbil]
      rcases le_or_gt (B k j) 0 with hle | hgt
      · rw [posPart_eq_zero.mpr hle, Int.cast_zero]
        ring
      · rw [posPart_eq_self.mpr hgt.le]
        have hskew : B j k = -B k j := by
          have h := congr_fun (congr_fun hB k) j
          simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
        rw [hskew, Int.cast_neg]
        ring

/-- Explicit isometric equivalence between `skewQuadForm` of `TauCeti.squareMatrixMutation B k` and
`skewQuadForm B hB` induced by `mutationCongrMod2LinearEquiv B k`. -/
def skewQuadFormStepIsometryEquiv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k : Fin n) :
    (skewQuadForm (TauCeti.squareMatrixMutation B k)
      (squareMatrixMutation_skew hB k)).IsometryEquiv (skewQuadForm B hB) where
  toLinearEquiv := mutationCongrMod2LinearEquiv B k
  map_app' u := by
    change skewQuadForm B hB (mod2Map (mutationCongrMatrix B k) *ᵥ u) = _
    have h := QuadraticMap.congr_fun (skewQuadForm_comp_mutationCongrMatrix hB k) u
    simpa only [QuadraticMap.comp_apply, Matrix.toLin'_apply] using h

theorem skewQuadFormStepIsometryEquiv_toLinearEquiv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k : Fin n) :
    (skewQuadFormStepIsometryEquiv hB k).toLinearEquiv = mutationCongrMod2LinearEquiv B k := rfl

@[simp, grind =]
theorem skewQuadFormStepIsometryEquiv_apply {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k : Fin n) (u : Fin n → ZMod 2) :
    skewQuadFormStepIsometryEquiv hB k u = mod2Map (mutationCongrMatrix B k) *ᵥ u := rfl

@[simp, grind =]
theorem skewQuadFormStepIsometryEquiv_symm_apply {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k : Fin n) (u : Fin n → ZMod 2) :
    (skewQuadFormStepIsometryEquiv hB k).symm u = mod2Map (mutationCongrMatrix B k) *ᵥ u := rfl

/-- Mutating a skew-symmetric integer matrix `B` along any word `w` preserves skew-symmetry. -/
theorem matrixAtWord_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (w : List (Fin n)) :
    (TauCeti.matrixAtWord B w)ᵀ = -TauCeti.matrixAtWord B w :=
  IsMutationEquivalent.skew hB ⟨w, rfl⟩

/-- Explicit isometric equivalence between `skewQuadForm B hB` and `skewQuadForm` of
`TauCeti.matrixAtWord B w` along any mutation word `w : List (Fin n)`. -/
def skewQuadFormIsometryEquivOfWord {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) :
    (w : List (Fin n)) →
      (skewQuadForm B hB).IsometryEquiv
        (skewQuadForm (TauCeti.matrixAtWord B w) (matrixAtWord_skew hB w))
  | [] => QuadraticMap.IsometryEquiv.refl (skewQuadForm B hB)
  | k :: w =>
      (skewQuadFormStepIsometryEquiv hB k).symm.trans
        (skewQuadFormIsometryEquivOfWord (squareMatrixMutation_skew hB k) w)

@[simp, grind =]
theorem skewQuadFormIsometryEquivOfWord_nil {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) :
    skewQuadFormIsometryEquivOfWord hB [] =
      QuadraticMap.IsometryEquiv.refl (skewQuadForm B hB) := rfl

@[simp, grind =]
theorem skewQuadFormIsometryEquivOfWord_cons {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k : Fin n) (w : List (Fin n)) :
    skewQuadFormIsometryEquivOfWord hB (k :: w) =
      (skewQuadFormStepIsometryEquiv hB k).symm.trans
        (skewQuadFormIsometryEquivOfWord (squareMatrixMutation_skew hB k) w) := rfl

/-- Mutation-equivalent skew-symmetric integer matrices have isometrically equivalent `ZMod 2`-skew
quadratic forms (`Nonempty` form). -/
theorem IsMutationEquivalent.nonempty_isometryEquiv_skewQuadForm {n : ℕ}
    {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) (hB' : B'ᵀ = -B')
    (hMut : IsMutationEquivalent B B') :
    Nonempty ((skewQuadForm B hB).IsometryEquiv (skewQuadForm B' hB')) := by
  obtain ⟨w, rfl⟩ := hMut
  exact ⟨skewQuadFormIsometryEquivOfWord hB w⟩

/-- Mutation-equivalent skew-symmetric integer matrices have isomorphic `ZMod 2`-skew quadratic
forms `Q_B` and `Q_{B'}`. -/
theorem IsMutationEquivalent.equivalent_skewQuadForm {n : ℕ}
    {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) (hB' : B'ᵀ = -B')
    (hMut : IsMutationEquivalent B B') :
    (skewQuadForm B hB).Equivalent (skewQuadForm B' hB') :=
  hMut.nonempty_isometryEquiv_skewQuadForm hB hB'

/-- Quasi-Cartan companions `A` and `A'` of mutation-equivalent skew-symmetric integer matrices `B`
and `B'` have isometrically equivalent associated quadratic forms (`Nonempty` form). -/
theorem nonempty_isometryEquiv_assocQuadForm_of_mutEquiv {n : ℕ}
    {B B' A A' : Matrix (Fin n) (Fin n) ℤ}
    (hMut : IsMutationEquivalent B B')
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1))
    (hB'A' : TauCeti.IsQuasiCartanCompanion B' A' (fun _ ↦ 1)) :
    Nonempty
      ((assocQuadForm A
        (isQuasiCartanCompanion_const_one_iff.mp hBA).2.1.isEvenDiagSymm).IsometryEquiv
        (assocQuadForm A'
          (isQuasiCartanCompanion_const_one_iff.mp hB'A').2.1.isEvenDiagSymm)) := by
  rw [assocQuadForm_eq_skewQuadForm hBA, assocQuadForm_eq_skewQuadForm hB'A']
  exact hMut.nonempty_isometryEquiv_skewQuadForm
    (isQuasiCartanCompanion_const_one_iff.mp hBA).1
    (isQuasiCartanCompanion_const_one_iff.mp hB'A').1

/-- Quasi-Cartan companions `A` and `A'` of mutation-equivalent skew-symmetric integer matrices `B`
and `B'` have isomorphic associated `ZMod 2`-quadratic forms `q_A` and `q_{A'}`. -/
theorem equivalent_assocQuadForm_of_isMutationEquivalent {n : ℕ}
    {B B' A A' : Matrix (Fin n) (Fin n) ℤ}
    (hMut : IsMutationEquivalent B B')
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1))
    (hB'A' : TauCeti.IsQuasiCartanCompanion B' A' (fun _ ↦ 1)) :
    (assocQuadForm A (isQuasiCartanCompanion_const_one_iff.mp hBA).2.1.isEvenDiagSymm).Equivalent
      (assocQuadForm A' (isQuasiCartanCompanion_const_one_iff.mp hB'A').2.1.isEvenDiagSymm) :=
  nonempty_isometryEquiv_assocQuadForm_of_mutEquiv hMut hBA hB'A'

end SkewQuadFormInvariance

end Papers.arxiv_2403_10626
