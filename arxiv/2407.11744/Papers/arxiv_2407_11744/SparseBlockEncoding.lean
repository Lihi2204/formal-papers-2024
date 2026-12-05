module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2407_11744.BlockEncoding

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sparse-Access Block Encoding and Sz.-Nagy Unitary Dilation

This module formalizes Appendix A's sparse-access matrix block-encoding lemma
(`lemma: As`, `main.tex:675-678`, Gilyén et al. 2019 Lemma 48), together with the canonical
1-ancilla-qubit Sz.-Nagy / Halmos unitary dilation of Hermitian contractions and the positive
semidefinite square-root perturbation inequality `‖√X - √Y‖ ≤ √‖X - Y‖` used both for the
original quantum power-method unitary (`eqn: kiteration`, `main.tex:117-128`) and for QSVT
robustness (`lemma: qsvt`, `main.tex:218-229`).

## Main definitions

* `Papers.arxiv_2407_11744.SparseMatrixAccess`: `s`-sparse oracle access to an `n × n` matrix
  `A` with entrywise bound `‖A i j‖ ≤ 1`.
* `Papers.arxiv_2407_11744.entryRotGate`: single-qubit `2 × 2` unitary encoding a complex entry
  `z` with `‖z‖ ≤ 1`.
* `Papers.arxiv_2407_11744.szNagyDefect`, `szNagyDilation`: canonical Hermitian square-root
  defect `√(I - M²)` and 1-ancilla unitary block encoding of a Hermitian contraction `M`.

## Main results

* `Papers.arxiv_2407_11744.l2_opNorm_le_of_sparse`: Schur-test `L2` operator norm bound
  `‖B‖ ≤ s * ε` for `s`-sparse matrices with entries bounded by `ε`.
* `Papers.arxiv_2407_11744.lemma_As_exact`, `lemma_As`: exact and `ε`-approximate unitary
  block encodings of `A / s` (`lemma: As`, `main.tex:675-678`).
* `Papers.arxiv_2407_11744.isExactBlockEncoding_szNagyDilation`: exact 1-ancilla unitary block
  encoding of any Hermitian contraction `M`.
* `Papers.arxiv_2407_11744.l2_opNorm_szNagyDefect_sub_le`: operator square-root perturbation
  bound `‖√(I - A²) - √(I - B²)‖ ≤ √(2 ‖A - B‖)`.
-/

public section

namespace Papers.arxiv_2407_11744

open Matrix Finset Cslib.Quantum
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

/-! ### Sparse-access matrix structure and Schur-test operator norm bound -/

/-- Oracle access to an `s`-sparse `n × n` complex matrix `A` with `‖A i j‖ ≤ 1` (`lemma: As`,
`main.tex:675-678`, Gilyén et al. Lemma 48). -/
structure SparseMatrixAccess (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) where
  /-- Row-sparsity index map listing at most `s` distinct candidate column indices per row. -/
  rowIdx : Fin n → Fin s → Fin n
  /-- Column-sparsity index map listing at most `s` distinct candidate row indices per column. -/
  colIdx : Fin n → Fin s → Fin n
  /-- Distinctness of candidate column indices in each row. -/
  rowIdx_inj : ∀ i, Function.Injective (rowIdx i)
  /-- Distinctness of candidate row indices in each column. -/
  colIdx_inj : ∀ j, Function.Injective (colIdx j)
  /-- Entrywise bound `|A i j| ≤ 1`. -/
  entry_norm_le_one : ∀ i j, ‖A i j‖ ≤ 1
  /-- Every nonzero entry's column index appears in `rowIdx i`. -/
  row_support : ∀ i j, A i j ≠ 0 → ∃ l : Fin s, rowIdx i l = j
  /-- Every nonzero entry's row index appears in `colIdx j`. -/
  col_support : ∀ i j, A i j ≠ 0 → ∃ l : Fin s, colIdx j l = i

/-- Schur-test operator norm bound: if every nonzero entry of `B` lies in the `s`-sparse supports
`(rowIdx, colIdx)` and has norm at most `ε`, then `‖B‖ ≤ s * ε`. -/
theorem l2_opNorm_le_of_sparse {n s : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (rowIdx colIdx : Fin n → Fin s → Fin n)
    (hrow : ∀ i j, B i j ≠ 0 → ∃ l : Fin s, rowIdx i l = j)
    (hcol : ∀ i j, B i j ≠ 0 → ∃ l : Fin s, colIdx j l = i)
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ i j, ‖B i j‖ ≤ ε) :
    ‖B‖ ≤ (s : ℝ) * ε := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg s) hε) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) hε) (norm_nonneg v))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
  have hrow_exact : ∀ i : Fin n,
      ‖(toEuclideanCLM (𝕜 := ℂ) B v).ofLp i‖ ^ 2 ≤
        (s : ℝ) * ε ^ 2 *
          ∑ j : Fin n, if B i j ≠ 0 then ‖v.ofLp j‖ ^ 2 else 0 := by
    intro i
    let S := Finset.univ.filter (fun j : Fin n ↦ B i j ≠ 0)
    have hScard : S.card ≤ s := by
      have hsub : S ⊆ Finset.univ.image (rowIdx i) := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨l, rfl⟩ := hrow i j hj
        exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
    have hsum_eq : (toEuclideanCLM (𝕜 := ℂ) B v).ofLp i =
        ∑ j ∈ S, B i j * v.ofLp j := by
      simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      simp [hj]
    have hle : ‖(toEuclideanCLM (𝕜 := ℂ) B v).ofLp i‖ ≤
        ∑ j ∈ S, ε * ‖v.ofLp j‖ := by
      rw [hsum_eq]
      calc ‖∑ j ∈ S, B i j * v.ofLp j‖
          ≤ ∑ j ∈ S, ‖B i j * v.ofLp j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ S, ε * ‖v.ofLp j‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ ε * ‖v.ofLp j‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow,
      ← Finset.mul_sum] at hcs
    have hScardR : (S.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hScard
    have hsum_ite : ∑ j ∈ S, ‖v.ofLp j‖ ^ 2 =
        ∑ j : Fin n, if B i j ≠ 0 then ‖v.ofLp j‖ ^ 2 else 0 := by
      simp [S, Finset.sum_filter]
    calc ‖(toEuclideanCLM (𝕜 := ℂ) B v).ofLp i‖ ^ 2
        ≤ (∑ j ∈ S, ε * ‖v.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ε ^ 2 * (∑ j ∈ S, ‖v.ofLp j‖) ^ 2 := by rw [← Finset.mul_sum, mul_pow]
      _ ≤ (S.card : ℝ) * (ε ^ 2 * ∑ j ∈ S, ‖v.ofLp j‖ ^ 2) := hcs
      _ ≤ (s : ℝ) * (ε ^ 2 * ∑ j ∈ S, ‖v.ofLp j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hScardR (by positivity)
      _ = (s : ℝ) * ε ^ 2 * ∑ j : Fin n, if B i j ≠ 0 then ‖v.ofLp j‖ ^ 2 else 0 := by
          rw [hsum_ite]; ring
  calc ∑ i : Fin n, ‖(toEuclideanCLM (𝕜 := ℂ) B v).ofLp i‖ ^ 2
      ≤ ∑ i : Fin n, ((s : ℝ) * ε ^ 2 *
          ∑ j : Fin n, if B i j ≠ 0 then ‖v.ofLp j‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ ↦ hrow_exact i
    _ = (s : ℝ) * ε ^ 2 *
          ∑ j : Fin n, (∑ i : Fin n, if B i j ≠ 0 then ‖v.ofLp j‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (s : ℝ) * ε ^ 2 * ∑ j : Fin n, ((s : ℝ) * ‖v.ofLp j‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        let C := Finset.univ.filter (fun i : Fin n ↦ B i j ≠ 0)
        have hCcard : C.card ≤ s := by
          have hsub : C ⊆ Finset.univ.image (colIdx j) := by
            intro i hi
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            obtain ⟨l, rfl⟩ := hcol i j hi
            exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hsumC : (∑ i : Fin n, if B i j ≠ 0 then ‖v.ofLp j‖ ^ 2 else 0) =
            (C.card : ℝ) * ‖v.ofLp j‖ ^ 2 := by
          rw [← Finset.sum_filter]
          simp [C]
        rw [hsumC]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCcard) (sq_nonneg _)
    _ = (s : ℝ) ^ 2 * ε ^ 2 * ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-! ### Lemma `lemma: As` (Gilyén et al. Lemma 48, `main.tex:675-678`) -/

/-- Single-qubit `2 × 2` unitary rotation encoding a complex scalar `z` (`‖z‖ ≤ 1`) in its
`(false, false)` entry. -/
noncomputable def entryRotGate (z : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => z
    | false, true  => -(Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)
    | true,  false => (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)
    | true,  true  => star z

theorem entryRotGate_mem_unitaryGroup {z : ℂ} (hz : ‖z‖ ≤ 1) :
    entryRotGate z ∈ unitaryGroup Bool ℂ := by
  have hnn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set r : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have hsq : z * (starRingEnd ℂ) z + ((r : ℂ) ^ 2) = 1 := by
    have hr : (r : ℂ) ^ 2 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]
    rw [hr, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [entryRotGate, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
      of_apply, Fintype.sum_bool, Matrix.one_apply, Complex.star_def, map_neg,
      Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      starRingEnd_self_apply]
  · linear_combination hsq
  · ring
  · ring
  · linear_combination hsq

/-- Controlled entry-rotation unitary on `(Bool × Fin n) × Fin n` applying `entryRotGate (A i j)`
to the `Bool` qubit conditioned on `(i, j)`. -/
noncomputable def controlledEntryRot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix ((Bool × Fin n) × Fin n) ((Bool × Fin n) × Fin n) ℂ :=
  fun p q ↦ if p.1.2 = q.1.2 ∧ p.2 = q.2 then entryRotGate (A p.1.2 p.2) p.1.1 q.1.1 else 0

theorem controlledEntryRot_mem_unitaryGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    controlledEntryRot A ∈ unitaryGroup ((Bool × Fin n) × Fin n) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext ⟨⟨b₁, i₁⟩, j₁⟩ ⟨⟨b₂, i₂⟩, j₂⟩
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, controlledEntryRot,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hij : i₁ = i₂ ∧ j₁ = j₂
  · rcases hij with ⟨rfl, rfl⟩
    have hunit := congrFun (congrFun (mem_unitaryGroup_iff.mp
      (entryRotGate_mem_unitaryGroup (hA i₁ j₁))) b₁) b₂
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
      Matrix.one_apply] at hunit
    rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ b : Bool, ∑ l : Fin n,
          (if i₁ = k ∧ j₁ = l then entryRotGate (A i₁ j₁) b₁ b else 0) *
            star (if i₁ = k ∧ j₁ = l then entryRotGate (A i₁ j₁) b₂ b else 0)
        = ∑ b : Bool, entryRotGate (A i₁ j₁) b₁ b * star (entryRotGate (A i₁ j₁) b₂ b) := by
          rw [Finset.sum_eq_single i₁]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_eq_single j₁]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · simp
          · intro k _ hk; refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
            simp [Ne.symm hk]
          · simp
      _ = if b₁ = b₂ then 1 else 0 := hunit
      _ = if ((b₁, i₁), j₁) = ((b₂, i₁), j₁) then 1 else 0 := by simp
  · have hne : ((b₁, i₁), j₁) ≠ ((b₂, i₂), j₂) := by
      intro h; simp only [Prod.mk.injEq] at h; exact hij ⟨h.1.2, h.2⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : i₁ = k ∧ j₁ = l
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬(i₂ = i₁ ∧ j₂ = j₁) := fun ⟨hi, hj⟩ ↦ hij ⟨hi.symm, hj.symm⟩
      simp [h2]
    · simp [h1]

/-- Controlled column-index preparation unitary `∑_j O_c(j) ⊗ |j⟩⟨j|` on `Fin n × Fin n`. -/
private def ctrlIndexUnitary {n : ℕ} (O : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun p q ↦ if p.2 = q.2 then O p.2 p.1 q.1 else 0

private theorem ctrlIndexUnitary_mem_unitaryGroup {n : ℕ}
    {O : Fin n → Matrix (Fin n) (Fin n) ℂ} (hO : ∀ j, O j ∈ unitaryGroup (Fin n) ℂ) :
    ctrlIndexUnitary O ∈ unitaryGroup (Fin n × Fin n) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, ctrlIndexUnitary,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hj : j₁ = j₂
  · subst hj
    have hunit := congrFun (congrFun (mem_unitaryGroup_iff.mp (hO j₁)) i₁) i₂
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
      Matrix.one_apply] at hunit
    calc ∑ a : Fin n, ∑ b : Fin n,
          (if j₁ = b then O j₁ i₁ a else 0) * star (if j₁ = b then O j₁ i₂ a else 0)
        = ∑ a : Fin n, O j₁ i₁ a * star (O j₁ i₂ a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
      _ = if i₁ = i₂ then 1 else 0 := hunit
      _ = if (i₁, j₁) = (i₂, j₁) then 1 else 0 := by simp
  · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hj (congrArg Prod.snd h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : j₁ = b
    · subst h1; simp [Ne.symm hj]
    · simp [h1]

/-- **Lemma `lemma: As` (exact sparse-access block encoding)** (`main.tex:675-678`, Gilyén et al.
2019 Lemma 48): given `s`-sparse oracle access to an `n × n` matrix `A` (`n > 0`, `s > 0`,
`|A i j| ≤ 1`), there exists an exact unitary block encoding of `(1/s) • A` on `(Bool × Fin n) ×
Fin n` built from the row/column index preparation unitaries, `SWAP`, and `controlledEntryRot A`. -/
theorem lemma_As_exact {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : SparseMatrixAccess n s A) :
    ∃ U : Matrix ((Bool × Fin n) × Fin n) ((Bool × Fin n) × Fin n) ℂ,
      IsExactBlockEncoding (false, (⟨0, hn⟩ : Fin n)) (((s : ℂ)⁻¹) • A) U := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let z₀ : Fin n := ⟨0, hn⟩
  -- For each index `j`, construct unit vector `(1/√s) ∑_l |idx j l⟩` and its preparing unitary
  have hprep : ∀ (idx : Fin n → Fin s → Fin n), (∀ j, Function.Injective (idx j)) →
      ∃ O : Fin n → Matrix (Fin n) (Fin n) ℂ,
        (∀ j, O j ∈ unitaryGroup (Fin n) ℂ) ∧
        ∀ j k, O j k z₀ =
          if ∃ l : Fin s, idx j l = k then (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
    intro idx hinj
    have hvec : ∀ j : Fin n, ∃ P : Matrix (Fin n) (Fin n) ℂ,
        P ∈ unitaryGroup (Fin n) ℂ ∧
        ∀ k, P k z₀ =
          if ∃ l : Fin s, idx j l = k then (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
      intro j
      classical
      let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k ↦
        if ∃ l : Fin s, idx j l = k then (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) else 0
      have hv : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          let S := Finset.univ.image (idx j)
          have hmem : ∀ k : Fin n, (∃ l : Fin s, idx j l = k) ↔ k ∈ S := by
            intro k; simp [S]
          have hsum : ∑ k : Fin n, ‖v.ofLp k‖ ^ 2 =
              ∑ k ∈ S, ((Real.sqrt (s : ℝ))⁻¹) ^ 2 := by
            have h1 : ∑ k : Fin n, ‖v.ofLp k‖ ^ 2 =
                ∑ k : Fin n, if k ∈ S then ((Real.sqrt (s : ℝ))⁻¹) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [v, hmem k]
              split_ifs
              · simp [Complex.norm_real]
              · simp
            rw [h1, ← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ∈ S) = S := by
              ext k; simp
            rw [hfilt]
          rw [hsum, Finset.sum_const, Finset.card_image_of_injective _ (hinj j),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
            Real.sq_sqrt (le_of_lt hs_pos), mul_inv_cancel₀ (ne_of_gt hs_pos)]
        nlinarith [norm_nonneg v]
      exact exists_unitary_col_eq z₀ hv
    choose O hOunit hOcol using hvec
    exact ⟨O, hOunit, hOcol⟩
  obtain ⟨Oc, hOc_u, hOc_col⟩ := hprep hA.colIdx hA.colIdx_inj
  obtain ⟨Or_, hOr_u, hOr_col⟩ := hprep hA.rowIdx hA.rowIdx_inj
  let Vc : Matrix ((Bool × Fin n) × Fin n) ((Bool × Fin n) × Fin n) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ ctrlIndexUnitary Oc).submatrix
      (Equiv.prodAssoc Bool (Fin n) (Fin n)) (Equiv.prodAssoc Bool (Fin n) (Fin n))
  let Vr : Matrix ((Bool × Fin n) × Fin n) ((Bool × Fin n) × Fin n) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ ctrlIndexUnitary Or_).submatrix
      (Equiv.prodAssoc Bool (Fin n) (Fin n)) (Equiv.prodAssoc Bool (Fin n) (Fin n))
  let Sw : Matrix ((Bool × Fin n) × Fin n) ((Bool × Fin n) × Fin n) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ swapMatrix (Fin n)).submatrix
      (Equiv.prodAssoc Bool (Fin n) (Fin n)) (Equiv.prodAssoc Bool (Fin n) (Fin n))
  let U := Vrᴴ * Sw * controlledEntryRot A * Vc
  have hVc_u : Vc ∈ unitaryGroup ((Bool × Fin n) × Fin n) ℂ :=
    submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (one_mem _) (ctrlIndexUnitary_mem_unitaryGroup hOc_u))
  have hVr_u : Vr ∈ unitaryGroup ((Bool × Fin n) × Fin n) ℂ :=
    submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (one_mem _) (ctrlIndexUnitary_mem_unitaryGroup hOr_u))
  have hSw_u : Sw ∈ unitaryGroup ((Bool × Fin n) × Fin n) ℂ :=
    submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (one_mem _) (swapMatrix_mem_unitaryGroup (Fin n)))
  refine ⟨U, (isExactBlockEncoding_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · exact mul_mem (mul_mem (mul_mem (conjTranspose_mem_unitaryGroup hVr_u) hSw_u)
      (controlledEntryRot_mem_unitaryGroup hA.entry_norm_le_one)) hVc_u
  · ext i j
    -- Compute `(Vrᴴ * Sw * controlledEntryRot A * Vc) ((false, z₀), i) ((false, z₀), j)`
    have hUc : ∀ (b : Bool) (k l : Fin n),
        Vc ((b, k), l) ((false, z₀), j) =
          if b = false ∧ l = j then Oc j k z₀ else 0 := by
      intro b k l
      simp only [Vc, submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply,
        Matrix.one_apply, ctrlIndexUnitary]
      by_cases hb : b = false
      · by_cases hl : l = j
        · subst hb; subst hl; simp
        · simp [hb, hl]
      · simp [hb]
    have hUr : ∀ (b : Bool) (k l : Fin n),
        Vrᴴ ((false, z₀), i) ((b, k), l) =
          if b = false ∧ l = i then star (Or_ i k z₀) else 0 := by
      intro b k l
      simp only [Vr, conjTranspose_apply, submatrix_apply, Equiv.prodAssoc_apply,
        kroneckerMap_apply, Matrix.one_apply, ctrlIndexUnitary]
      by_cases hb : b = false
      · by_cases hl : l = i
        · subst hb; subst hl; simp
        · simp [hb, hl]
      · simp [hb]
    have hSw_mul : ∀ (b : Bool) (k l : Fin n),
        (Vrᴴ * Sw) ((false, z₀), i) ((b, k), l) =
          if b = false ∧ k = i then star (Or_ i l z₀) else 0 := by
      intro b k l
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, hUr]
      rw [Finset.sum_eq_single false]
      · rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, Sw, submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply,
              Matrix.one_apply, swapMatrix_apply, true_and, and_true, mul_ite, mul_one, mul_zero]
            by_cases hb : b = false
            · by_cases hk : k = i
              · subst hb; subst hk; simp
              · simp [hb, hk, Ne.symm hk]
            · simp [hb]
          · intro l' _ hl'; simp [hl']
          · simp
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun l' _ ↦ ?_
          by_cases hl' : l' = i
          · subst hl'
            simp [Sw, submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply,
              swapMatrix_apply, hk']
          · simp [hl']
        · simp
      · intro b' _ hb'; refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
        simp [hb']
      · simp
    have hMid : ∀ (b : Bool) (k l : Fin n),
        (Vrᴴ * Sw * controlledEntryRot A) ((false, z₀), i) ((b, k), l) =
          if k = i then star (Or_ i l z₀) * entryRotGate (A i l) false b else 0 := by
      intro b k l
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, hSw_mul, controlledEntryRot]
      rw [Finset.sum_eq_single false]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single l]
          · by_cases hk : k = i
            · subst hk; simp
            · simp [hk, Ne.symm hk]
          · intro l' _ hl'; simp [hl']
          · simp
        · intro k' _ hk'; refine Finset.sum_eq_zero fun l' _ ↦ ?_; simp [hk']
        · simp
      · intro b' _ hb'; refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
        simp [hb']
      · simp
    rw [topLeftBlock_apply]
    change (Vrᴴ * Sw * controlledEntryRot A * Vc) ((false, z₀), i) ((false, z₀), j) =
      (((s : ℂ)⁻¹) • A) i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hMid, hUc, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single false]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, entryRotGate, of_apply, hOr_col, hOc_col]
          by_cases hAij : A i j = 0
          · simp [hAij]
          · obtain ⟨lr, hlr⟩ := hA.row_support i j hAij
            obtain ⟨lc, hlc⟩ := hA.col_support i j hAij
            have h1 : ∃ l : Fin s, hA.rowIdx i l = j := ⟨lr, hlr⟩
            have h2 : ∃ l : Fin s, hA.colIdx j l = i := ⟨lc, hlc⟩
            simp only [h1, h2, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            have hsq : (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) = (s : ℂ)⁻¹ := by
              rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hs_pos)]
              push_cast
              rfl
            calc (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) * A i j *
                    (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ)
                = ((((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ)) * A i j := by ring
              _ = (s : ℂ)⁻¹ * A i j := by rw [hsq]
        · intro l _ hl; simp [hl]
        · simp
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [hk]
      · simp
    · intro b _ hb; refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      simp [hb]
    · simp

/-- **Lemma `lemma: As` (`ε`-approximate sparse-access block encoding)** (`main.tex:675-678`):
given an `ε`-accurate entry oracle `Ã` sharing the `s`-sparse support of `A` (`‖A i j - Ã i j‖ ≤ ε`
and `‖Ã i j‖ ≤ 1`), the sparse-access unitary for `Ã` is a `(1, ε)`-block-encoding of
`(1/s) • A`. -/
theorem lemma_As {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {A Ã : Matrix (Fin n) (Fin n) ℂ}
    (hA : SparseMatrixAccess n s A) (hÃ : SparseMatrixAccess n s Ã)
    (hrow_eq : hÃ.rowIdx = hA.rowIdx) (hcol_eq : hÃ.colIdx = hA.colIdx)
    {ε : ℝ} (hε : 0 ≤ ε) (happrox : ∀ i j, ‖A i j - Ã i j‖ ≤ ε) :
    ∃ U : Matrix ((Bool × Fin n) × Fin n) ((Bool × Fin n) × Fin n) ℂ,
      IsBlockEncoding (false, (⟨0, hn⟩ : Fin n)) 1 ε (((s : ℂ)⁻¹) • A) U := by
  obtain ⟨U, hU⟩ := lemma_As_exact hn hs hÃ
  rw [isExactBlockEncoding_iff] at hU
  refine ⟨U, (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hU.1, ?_⟩⟩
  rw [Complex.ofReal_one, one_smul, hU.2, ← smul_sub, norm_smul, norm_inv,
    Complex.norm_natCast]
  have hrow_diff : ∀ i j, (A - Ã) i j ≠ 0 → ∃ l : Fin s, hA.rowIdx i l = j := by
    intro i j hne
    by_cases h1 : A i j ≠ 0
    · exact hA.row_support i j h1
    · push Not at h1
      have h2 : Ã i j ≠ 0 := by intro h0; apply hne; simp [h1, h0]
      rw [← hrow_eq]
      exact hÃ.row_support i j h2
  have hcol_diff : ∀ i j, (A - Ã) i j ≠ 0 → ∃ l : Fin s, hA.colIdx j l = i := by
    intro i j hne
    by_cases h1 : A i j ≠ 0
    · exact hA.col_support i j h1
    · push Not at h1
      have h2 : Ã i j ≠ 0 := by intro h0; apply hne; simp [h1, h0]
      rw [← hcol_eq]
      exact hÃ.col_support i j h2
  have hschur := l2_opNorm_le_of_sparse (A - Ã) hA.rowIdx hA.colIdx hrow_diff hcol_diff hε happrox
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  calc (s : ℝ)⁻¹ * ‖A - Ã‖ ≤ (s : ℝ)⁻¹ * ((s : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hschur (inv_nonneg.mpr (le_of_lt hs_pos))
    _ = ε := by field_simp [ne_of_gt hs_pos]

/-! ### Sz.-Nagy / Halmos Unitary Dilation & Square-Root Perturbation Inequality -/

/-- Spectral defect operator `√(I - M²)` for a Hermitian matrix `M`. -/
noncomputable def szNagyDefect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : Matrix ι ι ℂ :=
  (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun i ↦ (Real.sqrt (1 - (hM.eigenvalues i) ^ 2) : ℂ)) *
    (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

theorem szNagyDefect_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : (szNagyDefect hM).IsHermitian := by
  change ((hM.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun i ↦ (Real.sqrt (1 - (hM.eigenvalues i) ^ 2) : ℂ)) *
    (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ)ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  congr 1
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.conj_ofReal]
  · simp [hij, Ne.symm hij]

theorem szNagyDefect_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : (szNagyDefect hM).PosSemidef := by
  have hdiag : (diagonal (fun i ↦ (Real.sqrt (1 - (hM.eigenvalues i) ^ 2) : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact_mod_cast Real.sqrt_nonneg _
  simpa [szNagyDefect] using hdiag.mul_mul_conjTranspose_same (hM.eigenvectorUnitary : Matrix ι ι ℂ)

/-- Eigenvalues of a Hermitian contraction satisfy `|λ_i| ≤ 1`. -/
theorem abs_eigenvalues_le_one_of_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hnorm : ‖M‖ ≤ 1) (i : ι) :
    |hM.eigenvalues i| ≤ 1 := by
  have heig : ‖hM.eigenvalues‖ = ‖M‖ := (hM.l2_opNorm_eq_norm_eigenvalues).symm
  have hi : ‖hM.eigenvalues i‖ ≤ ‖hM.eigenvalues‖ := norm_le_pi_norm hM.eigenvalues i
  rw [Real.norm_eq_abs, heig] at hi
  exact hi.trans hnorm

theorem szNagyDefect_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hnorm : ‖M‖ ≤ 1) :
    szNagyDefect hM * szNagyDefect hM = 1 - M * M := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUUh : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have hMspec : M = U * diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hM.spectral_theorem
  have hM2 : M * M = U * diagonal (fun i ↦ ((hM.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
    calc M * M = (U * diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ) *
            (U * diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ) := by rw [← hMspec]
      _ = U * (diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ (hM.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hM.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
          rw [hUhU, mul_one, diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  have hD2 : szNagyDefect hM * szNagyDefect hM =
      U * diagonal (fun i ↦ (1 - (hM.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
    calc szNagyDefect hM * szNagyDefect hM
        = U * (diagonal (fun i ↦ (Real.sqrt (1 - (hM.eigenvalues i) ^ 2) : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ (Real.sqrt (1 - (hM.eigenvalues i) ^ 2) : ℂ))) * Uᴴ := by
          simp only [szNagyDefect, U, Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (1 - (hM.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
          rw [hUhU, mul_one, diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            have hle := abs_eigenvalues_le_one_of_norm_le_one hM hnorm i
            have hnn : 0 ≤ 1 - (hM.eigenvalues i) ^ 2 := by
              nlinarith [sq_abs (hM.eigenvalues i), abs_nonneg (hM.eigenvalues i)]
            simp only [diagonal_apply_eq]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
            push_cast; rfl
          · simp [hij]
  rw [hD2, hM2]
  calc U * diagonal (fun i ↦ (1 - (hM.eigenvalues i : ℂ) ^ 2)) * Uᴴ
      = U * (1 - diagonal (fun i ↦ (hM.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    _ = U * Uᴴ - U * diagonal (fun i ↦ (hM.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
        rw [mul_sub, mul_one, sub_mul]
    _ = 1 - U * diagonal (fun i ↦ (hM.eigenvalues i : ℂ) ^ 2) * Uᴴ := by rw [hUUh]

theorem mul_szNagyDefect_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M * szNagyDefect hM = szNagyDefect hM * M := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  set d₁ : Matrix ι ι ℂ := diagonal (fun i ↦ (hM.eigenvalues i : ℂ))
  set d₂ : Matrix ι ι ℂ := diagonal (fun i ↦ (Real.sqrt (1 - (hM.eigenvalues i) ^ 2) : ℂ))
  have hUhU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have hMspec : M = U * d₁ * Uᴴ := by
    simpa [U, d₁, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hM.spectral_theorem
  have hDspec : szNagyDefect hM = U * d₂ * Uᴴ := rfl
  have hdcomm : d₁ * d₂ = d₂ * d₁ := by
    simp only [d₁, d₂, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  calc M * szNagyDefect hM
      = (U * d₁ * Uᴴ) * (U * d₂ * Uᴴ) := by rw [← hMspec, ← hDspec]
    _ = U * (d₁ * (Uᴴ * U) * d₂) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (d₂ * (Uᴴ * U) * d₁) * Uᴴ := by rw [hUhU, mul_one, mul_one, hdcomm]
    _ = (U * d₂ * Uᴴ) * (U * d₁ * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = szNagyDefect hM * M := by rw [← hMspec, ← hDspec]

/-- Canonical 1-ancilla-qubit Sz.-Nagy / Halmos unitary dilation
`[[M, √(I - M²)], [√(I - M²), -M]]` of a Hermitian contraction `M`. -/
noncomputable def szNagyDilation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  fun p q ↦
    match p.1, q.1 with
    | false, false => M p.2 q.2
    | false, true  => szNagyDefect hM p.2 q.2
    | true,  false => szNagyDefect hM p.2 q.2
    | true,  true  => -M p.2 q.2

theorem szNagyDilation_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : (szNagyDilation hM).IsHermitian := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  have hMh := congrFun (congrFun hM i) j
  have hDh := congrFun (congrFun (szNagyDefect_isHermitian hM) i) j
  cases b₁ <;> cases b₂ <;>
    simp [szNagyDilation, conjTranspose_apply, ← hMh, ← hDh]

/-- `szNagyDilation hM` is an exact 1-ancilla-qubit unitary block encoding of `M` whenever `M` is
Hermitian with `‖M‖ ≤ 1`. -/
theorem isExactBlockEncoding_szNagyDilation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hnorm : ‖M‖ ≤ 1) :
    IsExactBlockEncoding false M (szNagyDilation hM) := by
  rw [isExactBlockEncoding_iff]
  refine ⟨?_, by ext i j; rw [topLeftBlock_apply]; rfl⟩
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, szNagyDilation_isHermitian hM]
  have hD2 := szNagyDefect_mul_self hM hnorm
  have hcomm := mul_szNagyDefect_comm hM
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, szNagyDilation,
      Matrix.one_apply, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and,
      true_and, ↓reduceIte, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
  · have h1 := congrFun (congrFun hD2 i) j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply] at h1
    linear_combination h1
  · have h1 := congrFun (congrFun hcomm i) j
    simp only [Matrix.mul_apply] at h1
    linear_combination h1
  · have h1 := congrFun (congrFun hcomm i) j
    simp only [Matrix.mul_apply] at h1
    linear_combination -h1
  · have h1 := congrFun (congrFun hD2 i) j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply] at h1
    linear_combination h1

/-- **Birman–Koplienko–Solomyak / Bhatia square-root perturbation inequality**:
for any two positive semidefinite matrices `A, B`, `‖A - B‖ ≤ √‖A² - B²‖`. -/
theorem l2_opNorm_sub_le_sqrt_sq_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖A - B‖ ≤ Real.sqrt ‖A * A - B * B‖ := by
  by_cases hne : Nonempty ι
  · have hAB : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
    rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _), hAB.l2_opNorm_eq_norm_eigenvalues]
    have hpi : ∀ i : ι, |hAB.eigenvalues i| ^ 2 ≤ ‖A * A - B * B‖ := by
      intro i
      set lam := hAB.eigenvalues i
      let v : EuclideanSpace ℂ ι := hAB.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hAB.eigenvectorBasis.orthonormal.1 i
      have hv_eig : toEuclideanCLM (𝕜 := ℂ) (A - B) v = (lam : ℂ) • v := by
        ext j
        have := congrFun (hAB.mulVec_eigenvectorBasis i) j
        simpa only [Matrix.ofLp_toEuclideanCLM, v, lam, PiLp.smul_apply, Pi.smul_apply,
          smul_eq_mul, Complex.real_smul] using this
      have hquad : ∀ (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (μ : ℝ),
          0 ≤ μ → toEuclideanCLM (𝕜 := ℂ) (P - Q) v = (μ : ℂ) • v →
          μ ^ 2 ≤ ‖P * P - Q * Q‖ := by
        intro P Q hP hQ μ hμ hve
        have hPv : toEuclideanCLM (𝕜 := ℂ) P v = toEuclideanCLM (𝕜 := ℂ) Q v + (μ : ℂ) • v := by
          have hsub : toEuclideanCLM (𝕜 := ℂ) P v - toEuclideanCLM (𝕜 := ℂ) Q v = (μ : ℂ) • v := by
            rw [map_sub] at hve
            exact hve
          rw [← hsub]; abel
        have hinner : inner ℂ v (toEuclideanCLM (𝕜 := ℂ) (P * P - Q * Q) v) =
            ((‖toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 - ‖toEuclideanCLM (𝕜 := ℂ) Q v‖ ^ 2 : ℝ) : ℂ) := by
          have hsq_inner : ∀ (M : Matrix ι ι ℂ), M.PosSemidef →
              inner ℂ v (toEuclideanCLM (𝕜 := ℂ) (M * M) v) =
                ((‖toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 : ℝ) : ℂ) := by
            intro M hM
            have hmul : toEuclideanCLM (𝕜 := ℂ) (M * M) v =
                toEuclideanCLM (𝕜 := ℂ) M (toEuclideanCLM (𝕜 := ℂ) M v) := by
              ext k; simp [mulVec_mulVec]
            rw [hmul]
            have h1 := ContinuousLinearMap.adjoint_inner_right
              (toEuclideanCLM (𝕜 := ℂ) M) v (toEuclideanCLM (𝕜 := ℂ) M v)
            have hself : ContinuousLinearMap.adjoint (toEuclideanCLM (𝕜 := ℂ) M) =
                toEuclideanCLM (𝕜 := ℂ) M := by
              change star (toEuclideanCLM (𝕜 := ℂ) M) = toEuclideanCLM (𝕜 := ℂ) M
              rw [← map_star, star_eq_conjTranspose, hM.isHermitian]
            rw [hself] at h1
            rw [h1, inner_self_eq_norm_sq_to_K]
            simp
          rw [map_sub, sub_apply, inner_sub_right, hsq_inner P hP, hsq_inner Q hQ,
            Complex.ofReal_sub]
        have hQnn : 0 ≤ RCLike.re (inner ℂ v (toEuclideanCLM (𝕜 := ℂ) Q v)) := by
          have := hQ.re_dotProduct_nonneg v.ofLp
          convert this using 2
          rw [PiLp.inner_apply, dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [RCLike.inner_apply, mul_comm]
        have hdiff : μ ^ 2 ≤
            ‖toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 - ‖toEuclideanCLM (𝕜 := ℂ) Q v‖ ^ 2 := by
          rw [hPv, norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ,
            hv_norm, mul_one, inner_smul_right]
          have hre : RCLike.re ((μ : ℂ) * inner ℂ (toEuclideanCLM (𝕜 := ℂ) Q v) v) =
              μ * RCLike.re (inner ℂ v (toEuclideanCLM (𝕜 := ℂ) Q v)) := by
            rw [← inner_conj_symm (𝕜 := ℂ) (toEuclideanCLM (𝕜 := ℂ) Q v) v]
            simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.conj_re]
          rw [hre]
          nlinarith [mul_nonneg hμ hQnn]
        have hcs : ‖toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 - ‖toEuclideanCLM (𝕜 := ℂ) Q v‖ ^ 2 ≤
            ‖P * P - Q * Q‖ := by
          calc ‖toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 - ‖toEuclideanCLM (𝕜 := ℂ) Q v‖ ^ 2
              ≤ |‖toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 - ‖toEuclideanCLM (𝕜 := ℂ) Q v‖ ^ 2| :=
                le_abs_self _
            _ = ‖inner ℂ v (toEuclideanCLM (𝕜 := ℂ) (P * P - Q * Q) v)‖ := by
                rw [hinner, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖v‖ * ‖toEuclideanCLM (𝕜 := ℂ) (P * P - Q * Q) v‖ := norm_inner_le_norm _ _
            _ ≤ 1 * (‖P * P - Q * Q‖ * 1) := by
                rw [hv_norm, one_mul, mul_one, Matrix.cstar_norm_def]
                simpa [hv_norm] using
                  ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℂ) (P * P - Q * Q)) v
            _ = ‖P * P - Q * Q‖ := by ring
        exact hdiff.trans hcs
      by_cases hlam : 0 ≤ lam
      · rw [abs_of_nonneg hlam]
        exact hquad A B hA hB lam hlam hv_eig
      · push Not at hlam
        rw [abs_of_neg hlam]
        have hve' : toEuclideanCLM (𝕜 := ℂ) (B - A) v = ((-lam : ℝ) : ℂ) • v := by
          have : B - A = -(A - B) := (neg_sub A B).symm
          rw [this, map_neg, neg_apply, hv_eig, Complex.ofReal_neg, neg_smul]
        have hres := hquad B A hB hA (-lam) (by linarith) hve'
        have hsym : ‖B * B - A * A‖ = ‖A * A - B * B‖ := norm_sub_rev _ _
        rwa [hsym] at hres
    have hle : ‖hAB.eigenvalues‖ ≤ Real.sqrt ‖A * A - B * B‖ := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (norm_nonneg _)]
      exact hpi i
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at hsq
  · rw [not_nonempty_iff] at hne
    have h0 : A - B = 0 := Subsingleton.elim _ _
    simp [h0]

/-- Defect operator perturbation bound for Hermitian contractions `A, B` (`‖A‖ ≤ 1`, `‖B‖ ≤ 1`):
`‖szNagyDefect hA - szNagyDefect hB‖ ≤ √(2 ‖A - B‖)`. -/
theorem l2_opNorm_szNagyDefect_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAnorm : ‖A‖ ≤ 1) (hBnorm : ‖B‖ ≤ 1) :
    ‖szNagyDefect hA - szNagyDefect hB‖ ≤ Real.sqrt (2 * ‖A - B‖) := by
  have h1 := l2_opNorm_sub_le_sqrt_sq_sub_sq
    (szNagyDefect_posSemidef hA) (szNagyDefect_posSemidef hB)
  rw [szNagyDefect_mul_self hA hAnorm, szNagyDefect_mul_self hB hBnorm] at h1
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  have hrew : (1 - A * A) - (1 - B * B) = -(A * (A - B) + (A - B) * B) := by
    simp only [mul_sub, sub_mul]; abel
  rw [hrew, norm_neg]
  calc ‖A * (A - B) + (A - B) * B‖
      ≤ ‖A * (A - B)‖ + ‖(A - B) * B‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖A - B‖ + ‖A - B‖ * ‖B‖ := add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ ≤ 1 * ‖A - B‖ + ‖A - B‖ * 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hBnorm (norm_nonneg _))
    _ = 2 * ‖A - B‖ := by ring

/-- Perturbation bound for Sz.-Nagy dilations of Hermitian contractions `A, B`:
`‖szNagyDilation hA - szNagyDilation hB‖ ≤ ‖A - B‖ + √(2 ‖A - B‖)`. -/
theorem l2_opNorm_szNagyDilation_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAnorm : ‖A‖ ≤ 1) (hBnorm : ‖B‖ ≤ 1) :
    ‖szNagyDilation hA - szNagyDilation hB‖ ≤ ‖A - B‖ + Real.sqrt (2 * ‖A - B‖) := by
  have hsplit : szNagyDilation hA - szNagyDilation hB =
      pauliZ ⊗ₖ (A - B) + pauliX ⊗ₖ (szNagyDefect hA - szNagyDefect hB) := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;>
      simp [szNagyDilation, pauliZ_apply, pauliX_apply, sub_eq_add_neg, add_comm]
  rw [hsplit]
  have hZ : ‖pauliZ‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup pauliZ_mem_unitaryGroup
  have hX : ‖pauliX‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup pauliX_mem_unitaryGroup
  calc ‖pauliZ ⊗ₖ (A - B) + pauliX ⊗ₖ (szNagyDefect hA - szNagyDefect hB)‖
      ≤ ‖pauliZ ⊗ₖ (A - B)‖ + ‖pauliX ⊗ₖ (szNagyDefect hA - szNagyDefect hB)‖ :=
        norm_add_le _ _
    _ ≤ ‖pauliZ‖ * ‖A - B‖ + ‖pauliX‖ * ‖szNagyDefect hA - szNagyDefect hB‖ :=
        add_le_add (l2_opNorm_kronecker_le _ _) (l2_opNorm_kronecker_le _ _)
    _ ≤ 1 * ‖A - B‖ + 1 * Real.sqrt (2 * ‖A - B‖) :=
        add_le_add (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))
          (mul_le_mul hX (l2_opNorm_szNagyDefect_sub_le hA hB hAnorm hBnorm)
            (norm_nonneg _) zero_le_one)
    _ = ‖A - B‖ + Real.sqrt (2 * ‖A - B‖) := by ring

end Papers.arxiv_2407_11744
