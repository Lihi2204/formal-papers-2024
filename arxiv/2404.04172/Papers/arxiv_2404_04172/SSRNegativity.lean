module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shapourian–Shiozaki–Ryu Fermionic Negativity Block Calculus (`SSR,44`–`SSR,61`, L1192–1341)

This module formalizes the Grassmann covariance block calculus for Shapourian–Shiozaki–Ryu (SSR)
fermionic logarithmic negativity in Supplementary Material Section VI (`Thermal_area_main.tex`,
lines 1192–1341): the partial time-reversal permutation matrix `T` (`SSR,44`), transformed
skew-symmetric matrices `S'`, `S''`, Schur-complement matrix `B` (`SSR,52`), output covariance
inverse `Γ'` (`SSR,51`), covariance matrix `C`, occupation log-sum identity (`SSR,60`–`SSR,61`),
and explicit `n_A = 1, n_B = 0` single-mode Pfaffian evaluation, using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».ssrSplitEquiv`, `ssrBlock11`, `ssrBlock12`, `ssrBlock21`,
  `ssrBlock22`: canonical `n × n` block decomposition of `2n × 2n` Grassmann matrices.
- `Papers.«arxiv-2404.04172».ssrT`, `ssrT_transpose`, `ssrT_mul_conjTranspose`, `det_ssrT`:
  partial time-reversal matrix `T` (`Tᵀ = T`, `T Tᴴ = 1`, `det T = 1`).
- `Papers.«arxiv-2404.04172».ssrSPrime`, `ssrSDoublePrime`, `ssrB`, `ssrGammaPrime`, `ssrCovC`:
  SSR partial time-reversal covariance block matrices.
- `Papers.«arxiv-2404.04172».isAlternating_ssrSPrime`, `isAlternating_ssrSDoublePrime`,
  `isAlternating_ssrB`, `isAlternating_ssrGammaPrime`: alternating (skew-symmetric) invariance
  of `S'`, `S''`, `B`, and `Γ'`.
- `Papers.«arxiv-2404.04172».ssr_occupation_log_sum_eq`, `ssrGammaPrime_single_mode`,
  `ssr_single_mode_pfaffian_identity`: occupation log-sum equivalence and single-mode Pfaffian
  evaluation.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- SM Section VI (`SSR,44`–`SSR,61`, lines 1192–1341): `ssrT`, `ssrSPrime`, `ssrSDoublePrime`,
  `ssrB`, `ssrGammaPrime`, `ssrCovC`, `isAlternating_ssr*`, `ssr_occupation_log_sum_eq`,
  `ssr_single_mode_pfaffian_identity`.

## Formalization notes

- At `Thermal_area_main.tex:1333`, the second equality drops `(-1)^{n^2}` under the radical;
  the exact `1/2`-mode sign cancellation is proved in `ssr_single_mode_pfaffian_identity` and
  refuted without the sign in `ErrataWitnesses.lean` (`l1286_missing_sign_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix

/-- Canonical sum-to-`Fin (2 * n)` index splitting `[0, n) ⊕ [n, 2n) ≃ Fin (2 * n)`. -/
def ssrSplitEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

private def ssrFourEquiv (nA nB : ℕ) :
    (Fin nA ⊕ Fin nB) ⊕ (Fin nA ⊕ Fin nB) ≃ Fin (2 * (nA + nB)) :=
  (finSumFinEquiv.sumCongr finSumFinEquiv).trans (ssrSplitEquiv (nA + nB))

private def blockJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (Matrix.fromBlocks 0 (-1) (1 : Matrix (Fin n) (Fin n) ℂ) 0).reindex
    (ssrSplitEquiv n) (ssrSplitEquiv n)

private lemma isAlternating_blockJ (n : ℕ) : (blockJ n).IsAlternating := by
  have hJ :
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) (-1)
        (1 : Matrix (Fin n) (Fin n) ℂ) 0).IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, ?_⟩
    · simp [fromBlocks_transpose, fromBlocks_neg]
    · rintro (i | i) <;> simp
  exact hJ.reindex (ssrSplitEquiv n)

/-- Block extraction `(1,1)` of a `2n × 2n` matrix `Z` (`L1204`). -/
def ssrBlock11 {n : ℕ} (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z.reindex (ssrSplitEquiv n).symm (ssrSplitEquiv n).symm).toBlocks₁₁

/-- Block extraction `(1,2)` of a `2n × 2n` matrix `Z` (`L1204`). -/
def ssrBlock12 {n : ℕ} (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z.reindex (ssrSplitEquiv n).symm (ssrSplitEquiv n).symm).toBlocks₁₂

/-- Block extraction `(2,1)` of a `2n × 2n` matrix `Z` (`L1204`). -/
def ssrBlock21 {n : ℕ} (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z.reindex (ssrSplitEquiv n).symm (ssrSplitEquiv n).symm).toBlocks₂₁

/-- Block extraction `(2,2)` of a `2n × 2n` matrix `Z` (`L1204`). -/
def ssrBlock22 {n : ℕ} (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z.reindex (ssrSplitEquiv n).symm (ssrSplitEquiv n).symm).toBlocks₂₂

private lemma isAlternating_of_blocks {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsAlternating) (hD : D.IsAlternating) (hBC : C = -Bᵀ) :
    ((Matrix.fromBlocks A B C D).reindex (ssrSplitEquiv n) (ssrSplitEquiv n)).IsAlternating := by
  have hFB : (Matrix.fromBlocks A B C D).IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, ?_⟩
    · rw [fromBlocks_transpose, fromBlocks_neg, hA.transpose_eq_neg, hD.transpose_eq_neg, hBC,
        transpose_neg, transpose_transpose, neg_neg]
    · rintro (i | i) <;> simp [hA.diag_eq_zero, hD.diag_eq_zero]
  exact hFB.reindex (ssrSplitEquiv n)

private lemma isAlternating_blocks {n : ℕ} {Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hZ : Z.IsAlternating) :
    (ssrBlock11 Z).IsAlternating ∧ (ssrBlock22 Z).IsAlternating ∧
      ssrBlock21 Z = -(ssrBlock12 Z)ᵀ := by
  have hR := hZ.reindex (ssrSplitEquiv n).symm
  refine ⟨Matrix.isAlternating_iff.mpr ⟨?_, fun i ↦ hR.diag_eq_zero (Sum.inl i)⟩,
    Matrix.isAlternating_iff.mpr ⟨?_, fun i ↦ hR.diag_eq_zero (Sum.inr i)⟩, ?_⟩
  · ext i j; exact hR.apply_symm (Sum.inl i) (Sum.inl j)
  · ext i j; exact hR.apply_symm (Sum.inr i) (Sum.inr j)
  · ext i j; exact hR.apply_symm (Sum.inl j) (Sum.inr i)

/-- Partial time-reversal Grassmann rearrangement matrix `T` (`SSR,44`, L1256). -/
def ssrT (nA nB : ℕ) : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ :=
  (Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix (Fin nA) (Fin nA) ℂ) 0 0 1)
    (Matrix.fromBlocks (-Complex.I • 1) 0 0 0)
    (Matrix.fromBlocks (-Complex.I • 1) 0 0 0)
    (Matrix.fromBlocks 0 0 0 1)).reindex (ssrFourEquiv nA nB) (ssrFourEquiv nA nB)

theorem ssrT_transpose (nA nB : ℕ) : (ssrT nA nB)ᵀ = ssrT nA nB := by
  rw [ssrT, reindex_apply, Matrix.transpose_submatrix]
  congr 1
  simp [fromBlocks_transpose]

theorem ssrT_mul_conjTranspose (nA nB : ℕ) : ssrT nA nB * (ssrT nA nB)ᴴ = 1 := by
  rw [ssrT, reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  let M : Matrix ((Fin nA ⊕ Fin nB) ⊕ (Fin nA ⊕ Fin nB))
      ((Fin nA ⊕ Fin nB) ⊕ (Fin nA ⊕ Fin nB)) ℂ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks 0 0 0 1)
      (Matrix.fromBlocks (-Complex.I • 1) 0 0 0)
      (Matrix.fromBlocks (-Complex.I • 1) 0 0 0)
      (Matrix.fromBlocks 0 0 0 1)
  have hmul : M * Mᴴ = 1 := by
    dsimp only [M]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add, smul_smul,
      ← fromBlocks_one]
  change (M * Mᴴ).submatrix _ _ = 1
  rw [hmul]
  ext i j
  simp [Matrix.one_apply, (ssrFourEquiv nA nB).symm.injective.eq_iff]

theorem det_ssrT (nA nB : ℕ) : (ssrT nA nB).det = 1 := by
  let eBlock : (Fin nA ⊕ Fin nB) ⊕ (Fin nA ⊕ Fin nB) ≃
      (Fin 2 × Fin nA) ⊕ (Fin 2 × Fin nB) :=
    { toFun := Sum.elim
        (Sum.elim (fun a ↦ Sum.inl (0, a)) (fun b ↦ Sum.inr (0, b)))
        (Sum.elim (fun a ↦ Sum.inl (1, a)) (fun b ↦ Sum.inr (1, b)))
      invFun := Sum.elim
        (fun p ↦ if p.1 = 0 then Sum.inl (Sum.inl p.2) else Sum.inr (Sum.inl p.2))
        (fun p ↦ if p.1 = 0 then Sum.inl (Sum.inr p.2) else Sum.inr (Sum.inr p.2))
      left_inv := by rintro ((a | b) | (a | b)) <;> simp
      right_inv := by rintro (⟨k, a⟩ | ⟨k, b⟩) <;> fin_cases k <;> simp }
  rw [ssrT, det_reindex_self, ← det_reindex_self eBlock]
  have heq :
      (Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix (Fin nA) (Fin nA) ℂ) 0 0 1)
        (Matrix.fromBlocks (-Complex.I • 1) 0 0 0)
        (Matrix.fromBlocks (-Complex.I • 1) 0 0 0)
        (Matrix.fromBlocks 0 0 0 1)).reindex eBlock eBlock =
      Matrix.fromBlocks
        (blockDiagonal fun _ : Fin nA ↦ !![(0 : ℂ), -Complex.I; -Complex.I, 0])
        0 0 1 := by
    ext x y
    rcases x with ⟨i, a⟩ | ⟨i, b⟩ <;> rcases y with ⟨j, a'⟩ | ⟨j, b'⟩
    · fin_cases i <;> fin_cases j <;> by_cases ha : a = a' <;>
        simp [eBlock, blockDiagonal_apply, ha]
    · fin_cases i <;> fin_cases j <;> simp [eBlock]
    · fin_cases i <;> fin_cases j <;> simp [eBlock]
    · fin_cases i <;> fin_cases j <;> by_cases hb : b = b' <;>
        simp [eBlock, hb]
  rw [heq, det_fromBlocks_zero₂₁, det_one, mul_one, det_blockDiagonal]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [det_fin_two]
  simp

/-- Transformed partial time-reversal matrix `S'` (`SSR,46`, L1265). -/
def ssrSPrime (nA nB : ℕ) (Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ) :
    Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ :=
  ssrT nA nB * (Γ + blockJ (nA + nB)) * ssrT nA nB

/-- Adjoint partial time-reversal matrix `S''` (`SSR,47`, L1269). -/
def ssrSDoublePrime (nA nB : ℕ)
    (Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ) :
    Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ :=
  let S' := ssrSPrime nA nB Γ
  (Matrix.fromBlocks (ssrBlock22 S')ᴴ (ssrBlock12 S')ᴴ (ssrBlock21 S')ᴴ (ssrBlock11 S')ᴴ).reindex
    (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))

/-- Schur-complement matrix `B` (`SSR,52`, L1281). -/
def ssrB (nA nB : ℕ) (Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ) :
    Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ :=
  let S' := ssrSPrime nA nB Γ
  let S'' := ssrSDoublePrime nA nB Γ
  (Matrix.fromBlocks (ssrBlock11 S') (-1) 1 (ssrBlock22 S'')).reindex
    (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))

/-- Output covariance-inverse matrix `Γ'` (`SSR,51`, L1282–1291). -/
def ssrGammaPrime (nA nB : ℕ) (Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ) :
    Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ :=
  let S' := ssrSPrime nA nB Γ
  let S'' := ssrSDoublePrime nA nB Γ
  let B := ssrB nA nB Γ
  let K₁ := (Matrix.fromBlocks 0 (ssrBlock12 S'') (ssrBlock21 S') 0).reindex
    (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))
  let K₂ := (Matrix.fromBlocks 0 (ssrBlock12 S') (ssrBlock21 S'') 0).reindex
    (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))
  let D₀ := (Matrix.fromBlocks (ssrBlock11 S'') 0 0 (ssrBlock22 S')).reindex
    (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))
  (-(K₁ * B⁻¹ * K₂)) + D₀ - blockJ (nA + nB)

/-- Covariance matrix `C` of `ρ''` (`L1310`). -/
def ssrCovC (n : ℕ) (Γ' : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  let G := Γ'⁻¹
  (Matrix.fromBlocks (ssrBlock21 G) (ssrBlock22 G)ᵀ (ssrBlock11 G)ᵀ (1 + ssrBlock12 G)).reindex
    (ssrSplitEquiv n) (ssrSplitEquiv n)

theorem isAlternating_ssrSPrime {nA nB : ℕ}
    {Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ} (hΓ : Γ.IsAlternating) :
    (ssrSPrime nA nB Γ).IsAlternating := by
  have hM := hΓ.add (isAlternating_blockJ (nA + nB))
  have hc := hM.congr (ssrT nA nB)
  simpa only [ssrSPrime, ssrT_transpose] using hc

theorem isAlternating_ssrSDoublePrime {nA nB : ℕ}
    {Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ} (hΓ : Γ.IsAlternating) :
    (ssrSDoublePrime nA nB Γ).IsAlternating := by
  obtain ⟨h11, h22, h21⟩ := isAlternating_blocks (isAlternating_ssrSPrime hΓ)
  refine isAlternating_of_blocks
    (Matrix.isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩)
    (Matrix.isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩) ?_
  · ext i j; simp [conjTranspose_apply, h22.apply_symm i j]
  · simp [conjTranspose_apply, h22.diag_eq_zero i]
  · ext i j; simp [conjTranspose_apply, h11.apply_symm i j]
  · simp [conjTranspose_apply, h11.diag_eq_zero i]
  · ext i j
    have h21_eq := congrFun (congrFun h21 j) i
    simp [conjTranspose_apply, h21_eq]

theorem isAlternating_ssrB {nA nB : ℕ}
    {Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ} (hΓ : Γ.IsAlternating) :
    (ssrB nA nB Γ).IsAlternating := by
  obtain ⟨h11, _, _⟩ := isAlternating_blocks (isAlternating_ssrSPrime hΓ)
  obtain ⟨_, h22'', _⟩ := isAlternating_blocks (isAlternating_ssrSDoublePrime hΓ)
  exact isAlternating_of_blocks h11 h22'' (by simp)

theorem isAlternating_ssrGammaPrime {nA nB : ℕ}
    {Γ : Matrix (Fin (2 * (nA + nB))) (Fin (2 * (nA + nB))) ℂ} (hΓ : Γ.IsAlternating)
    (hBdet : (ssrB nA nB Γ).det ≠ 0) :
    (ssrGammaPrime nA nB Γ).IsAlternating := by
  let S' := ssrSPrime nA nB Γ
  let S'' := ssrSDoublePrime nA nB Γ
  let B := ssrB nA nB Γ
  have hB : B.IsAlternating := isAlternating_ssrB hΓ
  have hS' := isAlternating_ssrSPrime hΓ
  have hS'' := isAlternating_ssrSDoublePrime hΓ
  obtain ⟨h11', h22', h21'⟩ := isAlternating_blocks hS'
  obtain ⟨h11'', h22'', h21''⟩ := isAlternating_blocks hS''
  let K₁ := (Matrix.fromBlocks 0 (ssrBlock12 S'') (ssrBlock21 S') 0).reindex
    (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))
  let K₂ := (Matrix.fromBlocks 0 (ssrBlock12 S') (ssrBlock21 S'') 0).reindex
    (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))
  have h12'' : ssrBlock12 S'' = -(ssrBlock21 S'')ᵀ := by
    rw [h21'', transpose_neg, transpose_transpose, neg_neg]
  have hK12 : K₁ᵀ = -K₂ := by
    dsimp only [K₁, K₂]
    rw [reindex_apply, reindex_apply, Matrix.transpose_submatrix]
    ext x y
    simp only [Matrix.neg_apply, submatrix_apply, fromBlocks_transpose]
    rcases (ssrSplitEquiv (nA + nB)).symm x with i | i <;>
      rcases (ssrSplitEquiv (nA + nB)).symm y with j | j
    · simp
    · simpa using congrFun (congrFun h21' j) i
    · simpa using congrFun (congrFun h12'' j) i
    · simp
  have hK21 : K₂ᵀ = -K₁ := by
    calc K₂ᵀ = (-(-K₂))ᵀ := by simp
      _ = (-(K₁ᵀ))ᵀ := by rw [hK12]
      _ = -K₁ := by rw [transpose_neg, transpose_transpose]
  have hB_inv_mul : B * B⁻¹ = 1 := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet)
  have hnegB_inv : (-B)⁻¹ = -B⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [neg_mul_neg, hB_inv_mul])
  have hBinvT : (B⁻¹)ᵀ = -B⁻¹ := by
    rw [transpose_nonsing_inv, hB.transpose_eq_neg, hnegB_inv]
  have hQuadT : (-(K₁ * B⁻¹ * K₂))ᵀ = -(-(K₁ * B⁻¹ * K₂)) := by
    rw [transpose_neg, transpose_mul, transpose_mul, hK21, hBinvT, hK12]
    simp [Matrix.mul_assoc]
  have hQuad : (-(K₁ * B⁻¹ * K₂)).IsAlternating :=
    (isAlternating_iff_transpose_eq_neg (fun x hx ↦ by
      have : (2 : ℂ) * x = 0 := by linear_combination hx
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)) _).mpr hQuadT
  have hD0 : ((Matrix.fromBlocks (ssrBlock11 S'') 0 0 (ssrBlock22 S')).reindex
      (ssrSplitEquiv (nA + nB)) (ssrSplitEquiv (nA + nB))).IsAlternating :=
    isAlternating_of_blocks h11'' h22' (by simp)
  exact (hQuad.add hD0).sub (isAlternating_blockJ (nA + nB))

/-- Algebraic and log-sum equivalence between the fermionic occupation numbers
`n_i = (exp(ε_i) + 1)⁻¹`, `1 - n_i = exp(ε_i) / (exp(ε_i) + 1)`, and the SSR negativity
expression (`L1333`, `SSR,60` L1338, `SSR,61` L1339). -/
theorem ssr_occupation_log_sum_eq {n : ℕ} {prefactor : ℝ} (hp : 0 < prefactor)
    (ε : Fin n → ℝ) :
    (∀ i : Fin n,
      Real.sqrt (1 / (Real.exp (ε i) + 1)) +
          Real.sqrt (Real.exp (ε i) / (Real.exp (ε i) + 1)) =
        (1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i))) ∧
    Real.log (Real.sqrt prefactor *
        ∏ i : Fin n, (1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i))) =
      (1 / 2 : ℝ) * Real.log prefactor +
        ∑ i : Fin n, (Real.log (1 + Real.exp (-ε i / 2)) -
          (1 / 2 : ℝ) * Real.log (1 + Real.exp (-ε i))) ∧
    Real.log (Real.sqrt prefactor *
        ∏ i : Fin n, (1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i))) =
      (1 / 2 : ℝ) * Real.log prefactor +
        ∑ i : Fin n, Real.log
          (Real.sqrt (1 / (Real.exp (ε i) + 1)) +
            Real.sqrt (Real.exp (ε i) / (Real.exp (ε i) + 1))) := by
  have hpt (i : Fin n) :
      Real.sqrt (1 / (Real.exp (ε i) + 1)) +
          Real.sqrt (Real.exp (ε i) / (Real.exp (ε i) + 1)) =
        (1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i)) := by
    have hden_pos : 0 < Real.exp (ε i) + 1 := by positivity
    have hnum_pos : 0 < 1 + Real.exp (-ε i) := by positivity
    have hsqrt_num : Real.sqrt (1 + Real.exp (-ε i)) =
        Real.exp (-ε i / 2) * Real.sqrt (Real.exp (ε i) + 1) := by
      have harg : 1 + Real.exp (-ε i) = (Real.exp (-ε i / 2)) ^ 2 * (Real.exp (ε i) + 1) := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (-ε i / 2) = -ε i by ring, mul_add, ← Real.exp_add]
        simp [add_comm]
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h1 : Real.sqrt (1 / (Real.exp (ε i) + 1)) = 1 / Real.sqrt (Real.exp (ε i) + 1) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h2 : Real.sqrt (Real.exp (ε i) / (Real.exp (ε i) + 1)) =
        Real.exp (ε i / 2) / Real.sqrt (Real.exp (ε i) + 1) := by
      rw [Real.sqrt_div (Real.exp_pos _).le,
        show Real.exp (ε i) = (Real.exp (ε i / 2)) ^ 2 by
          rw [← Real.exp_nat_mul]; congr 1; ring,
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [h1, h2, ← add_div, div_eq_div_iff (Real.sqrt_ne_zero'.mpr hden_pos)
      (Real.sqrt_ne_zero'.mpr hnum_pos), hsqrt_num]
    have hexp_mul : Real.exp (-ε i / 2) * (1 + Real.exp (ε i / 2)) =
        Real.exp (-ε i / 2) + 1 := by
      rw [mul_add, mul_one, ← Real.exp_add, show -ε i / 2 + ε i / 2 = 0 by ring, Real.exp_zero]
    calc (1 + Real.exp (ε i / 2)) * (Real.exp (-ε i / 2) * Real.sqrt (Real.exp (ε i) + 1))
        = (Real.exp (-ε i / 2) * (1 + Real.exp (ε i / 2))) * Real.sqrt (Real.exp (ε i) + 1) := by
          ring
      _ = (Real.exp (-ε i / 2) + 1) * Real.sqrt (Real.exp (ε i) + 1) := by rw [hexp_mul]
      _ = (1 + Real.exp (-ε i / 2)) * Real.sqrt (Real.exp (ε i) + 1) := by ring
  have hfac_pos (i : Fin n) :
      0 < (1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i)) := by positivity
  have hprod_pos :
      0 < ∏ i : Fin n, (1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i)) :=
    Finset.prod_pos fun i _ ↦ hfac_pos i
  have hlog_prod :
      Real.log (Real.sqrt prefactor *
          ∏ i : Fin n, (1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i))) =
        (1 / 2 : ℝ) * Real.log prefactor +
          ∑ i : Fin n, Real.log ((1 + Real.exp (-ε i / 2)) / Real.sqrt (1 + Real.exp (-ε i))) := by
    rw [Real.log_mul (Real.sqrt_pos.mpr hp).ne' hprod_pos.ne', Real.log_sqrt hp.le,
      Real.log_prod fun i _ ↦ (hfac_pos i).ne', one_div]
    ring
  refine ⟨hpt, ?_, ?_⟩
  · rw [hlog_prod]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (by positivity) (Real.sqrt_ne_zero'.mpr (by positivity)),
      Real.log_sqrt (by positivity), one_div]
    ring
  · rw [hlog_prod]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.log (hpt i).symm

private lemma sum_fin_two_mul_one {α : Type*} [AddCommMonoid α]
    (f : Fin (2 * (1 + 0)) → α) :
    ∑ x : Fin (2 * (1 + 0)), f x = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma fin_two_mul_one_cases (i : Fin (2 * (1 + 0))) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma of_fin_two_eq (a b : ℂ) :
    (!![0, a; b, 0] : Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ) =
      Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
        if i = j then 0 else if i = 0 then a else b) := by
  ext i j
  rcases fin_two_mul_one_cases i with rfl | rfl <;>
    rcases fin_two_mul_one_cases j with rfl | rfl <;> rfl

private lemma ssrSplitEquiv_symm_zero :
    (ssrSplitEquiv (1 + 0)).symm 0 = Sum.inl 0 := by decide

private lemma ssrSplitEquiv_symm_one :
    (ssrSplitEquiv (1 + 0)).symm 1 = Sum.inr 0 := by decide

private lemma ssrSplitEquiv_inl_zero :
    ssrSplitEquiv (1 + 0) (Sum.inl 0) = 0 := by decide

private lemma ssrSplitEquiv_inr_zero :
    ssrSplitEquiv (1 + 0) (Sum.inr 0) = 1 := by decide

private lemma ssrFourEquiv_symm_zero :
    (ssrFourEquiv 1 0).symm 0 = Sum.inl (Sum.inl 0) := by decide

private lemma ssrFourEquiv_symm_one :
    (ssrFourEquiv 1 0).symm 1 = Sum.inr (Sum.inl 0) := by decide

private lemma ssrSPrime_single_mode_of (γ : ℝ) :
    ssrSPrime 1 0 (Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
        if i = j then 0 else if i = 0 then (γ : ℂ) else -(γ : ℂ))) =
      Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
        if i = j then 0 else if i = 0 then (γ - 1 : ℂ) else -((γ - 1 : ℂ))) := by
  ext i j
  rcases fin_two_mul_one_cases i with rfl | rfl <;>
    rcases fin_two_mul_one_cases j with rfl | rfl <;>
    ( simp only [ssrSPrime, ssrT, blockJ, reindex_apply, submatrix_apply, Matrix.mul_apply,
        sum_fin_two_mul_one, Matrix.add_apply, Matrix.of_apply,
        ssrFourEquiv_symm_zero, ssrFourEquiv_symm_one,
        ssrSplitEquiv_symm_zero, ssrSplitEquiv_symm_one,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      simp only [Matrix.zero_apply, ↓reduceIte, add_zero, mul_zero, Fin.isValue,
        Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.add_zero, Nat.reduceMul,
        one_ne_zero, neg_mul, zero_add, zero_ne_one, Matrix.neg_apply, zero_mul, mul_neg,
        neg_zero] )
  all_goals (ring_nf; simp only [Complex.I_sq]); ring

private lemma ssrSPrime_single_mode (γ : ℝ) :
    ssrSPrime 1 0 (!![0, (γ : ℂ); -(γ : ℂ), 0] :
        Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ) =
      !![0, (γ - 1 : ℂ); -((γ - 1 : ℂ)), 0] := by
  rw [of_fin_two_eq, of_fin_two_eq]
  exact ssrSPrime_single_mode_of γ

private lemma ssrSDoublePrime_single_mode_of (γ : ℝ) :
    ssrSDoublePrime 1 0 (Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
        if i = j then 0 else if i = 0 then (γ : ℂ) else -(γ : ℂ))) =
      Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
        if i = j then 0 else if i = 0 then (γ - 1 : ℂ) else -((γ - 1 : ℂ))) := by
  ext i j
  rcases fin_two_mul_one_cases i with rfl | rfl <;>
    rcases fin_two_mul_one_cases j with rfl | rfl <;>
    · simp only [ssrSDoublePrime, ssrSPrime_single_mode_of, ssrBlock11, ssrBlock12,
        ssrBlock21, ssrBlock22, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
        reindex_apply, submatrix_apply, Equiv.symm_symm,
        ssrSplitEquiv_symm_zero, ssrSplitEquiv_symm_one,
        ssrSplitEquiv_inl_zero, ssrSplitEquiv_inr_zero,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        conjTranspose_apply, Matrix.of_apply]
      simp [Complex.conj_ofReal]

private lemma ssrB_single_mode_of (γ : ℝ) :
    ssrB 1 0 (Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
        if i = j then 0 else if i = 0 then (γ : ℂ) else -(γ : ℂ))) =
      Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
        if i = j then 0 else if i = 0 then (-1 : ℂ) else 1) := by
  ext i j
  rcases fin_two_mul_one_cases i with rfl | rfl <;>
    rcases fin_two_mul_one_cases j with rfl | rfl <;>
    · simp only [ssrB, ssrSPrime_single_mode_of, ssrSDoublePrime_single_mode_of,
        ssrBlock11, ssrBlock22, toBlocks₁₁, toBlocks₂₂, reindex_apply, submatrix_apply,
        Equiv.symm_symm, ssrSplitEquiv_symm_zero, ssrSplitEquiv_symm_one,
        ssrSplitEquiv_inl_zero, ssrSplitEquiv_inr_zero,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.of_apply]
      simp

private lemma ssrB_single_mode (γ : ℝ) :
    ssrB 1 0 (!![0, (γ : ℂ); -(γ : ℂ), 0] :
        Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ) =
      !![0, (-1 : ℂ); 1, 0] := by
  rw [of_fin_two_eq, of_fin_two_eq]
  exact ssrB_single_mode_of γ

/-- Explicit single-mode (`n_A = 1, n_B = 0`) output matrix `ssrGammaPrime 1 0 Γ` for
`Γ = !![0, γ; -γ, 0]`. -/
theorem ssrGammaPrime_single_mode (γ : ℝ) :
    let Γ : Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ :=
      !![0, (γ : ℂ); -(γ : ℂ), 0]
    ssrGammaPrime 1 0 Γ =
      !![0, (((γ - 1) ^ 2 + 1 : ℝ) : ℂ); -((((γ - 1) ^ 2 + 1 : ℝ) : ℂ)), 0] := by
  dsimp only
  rw [of_fin_two_eq, of_fin_two_eq]
  have hB_inv :
      (ssrB 1 0 (Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
          if i = j then 0 else if i = 0 then (γ : ℂ) else -(γ : ℂ))))⁻¹ =
        Matrix.of (fun i j : Fin (2 * (1 + 0)) ↦
          if i = j then 0 else if i = 0 then (1 : ℂ) else -1) := by
    rw [ssrB_single_mode_of]
    apply Matrix.inv_eq_right_inv
    ext i j
    rcases fin_two_mul_one_cases i with rfl | rfl <;>
      rcases fin_two_mul_one_cases j with rfl | rfl <;>
      simp [Matrix.mul_apply]
  ext i j
  rcases fin_two_mul_one_cases i with rfl | rfl <;>
    rcases fin_two_mul_one_cases j with rfl | rfl <;>
    ( simp only [ssrGammaPrime, ssrSPrime_single_mode_of, ssrSDoublePrime_single_mode_of,
        hB_inv, blockJ, ssrBlock11, ssrBlock12, ssrBlock21, ssrBlock22,
        toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, reindex_apply, submatrix_apply,
        Equiv.symm_symm, Matrix.mul_apply, sum_fin_two_mul_one,
        ssrSplitEquiv_symm_zero, ssrSplitEquiv_symm_one,
        ssrSplitEquiv_inl_zero, ssrSplitEquiv_inr_zero,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      simp )
  all_goals ring

/-- Explicit `n_A = 1, n_B = 0` thermal fermion Pfaffian identity: for any `2 × 2` alternating
covariance matrix `Γ = !![0, γ; -γ, 0]` (`γ : ℝ`), `(-1)^(1^2) * Pf[B] = 1` and
`Pf[Γ'] = (γ - 1)^2 + 1 > 0`. -/
theorem ssr_single_mode_pfaffian_identity (γ : ℝ) :
    let Γ : Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ :=
      !![0, (γ : ℂ); -(γ : ℂ), 0]
    ∃ (hB : (ssrB 1 0 Γ).IsAlternating) (hΓ' : (ssrGammaPrime 1 0 Γ).IsAlternating),
      (-1 : ℂ) ^ (1 ^ 2) * hB.pfaffian = 1 ∧
        (hΓ'.pfaffian).re = (γ - 1) ^ 2 + 1 ∧ 0 < (hΓ'.pfaffian).re := by
  let Γ : Matrix (Fin (2 * (1 + 0))) (Fin (2 * (1 + 0))) ℂ :=
    !![0, (γ : ℂ); -(γ : ℂ), 0]
  have hΓ : Γ.IsAlternating := Matrix.isAlternating_iff.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Γ], fun i ↦ by fin_cases i <;> simp [Γ]⟩
  have hB_det : (ssrB 1 0 Γ).det = 1 := by
    dsimp only [Γ]
    rw [ssrB_single_mode, det_fin_two]; norm_num
  have hB_alt := isAlternating_ssrB hΓ
  have hΓ'_alt := isAlternating_ssrGammaPrime hΓ (by rw [hB_det]; exact one_ne_zero)
  have hpf : (hΓ'_alt.pfaffian).re = (γ - 1) ^ 2 + 1 := by
    rw [hΓ'_alt.pfaffian_one, ssrGammaPrime_single_mode γ]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
  refine ⟨hB_alt, hΓ'_alt, ?_, hpf, by rw [hpf]; positivity⟩
  · rw [hB_alt.pfaffian_one, ssrB_single_mode]
    norm_num

end Papers.arxiv_2404_04172
