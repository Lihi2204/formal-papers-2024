module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v1), https://arxiv.org/abs/2407.13858v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Papers.arxiv_2407_13858.Algorithm2QNSCD
public import Papers.arxiv_2407_13858.EnsembleMetric
public import Papers.arxiv_2407_13858.GradEstimator
public import Papers.arxiv_2407_13858.QFIMEstimator
public import Papers.arxiv_2407_13858.UpdateEquiv

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basic

/-!
# Convergence Analysis of 2-QNSCD (Theorem 3, Supplementary Note 13)

This module formalizes the convergence analysis of Algorithm 1 (2-QNSCD) from Theorem 3
(`thm:2QNCDconv`) of Sohail, Heidari, and Pradhan, *Quantum Natural Stochastic Pairwise Coordinate
Descent* (`arXiv:2407.13858v1`), following Supplementary Note 13.

## Source correspondence

- `ArticleFile_npj.tex` lines 4257–4295 (Assumptions 1–2, Theorem 3 `thm:2QNCDconv`,
  `eq:2QNCDconvergence_rate`)
- `SupplementMaterial_npj.tex` lines 773–821 (Supplementary Note 13, `eqn:T1_T2_2QNCDconv`)

## Formalization Notes

See `README.md#formalization-notes` for `arXiv:2407.13858v1`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2407_13858

/-! ### 1. PQC Loss, Gradient, and Pairwise Metric Expectation -/

section Helpers

/-- Expected PQC loss `L(θ) = expectedLoss Q φ Λ ℓ (C.unitary θ)`. -/
def pqcLoss {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (C : LayeredPQC d L) (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (θ : Coord d L → ℝ) : ℝ :=
  expectedLoss Q φ Λ ℓ (C.unitary θ)

lemma pqcLoss_def {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (C : LayeredPQC d L) (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (θ : Coord d L → ℝ) :
    pqcLoss C Q φ Λ ℓ θ = expectedLoss Q φ Λ ℓ (C.unitary θ) := by
  unfold pqcLoss; rfl

/-- Exact coordinate partial derivative `∂_k L(θ)` of the PQC expected loss. -/
def pqcLossGrad {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (C : LayeredPQC d L) (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (θ : Coord d L → ℝ) (k : Coord d L) : ℝ :=
  deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k)

lemma pqcLossGrad_def {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (C : LayeredPQC d L) (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (θ : Coord d L → ℝ) (k : Coord d L) :
    pqcLossGrad C Q φ Λ ℓ θ k =
      deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) := by
  unfold pqcLossGrad; rfl

/-- Sparse pairwise gradient vector `∇L(i, j) = g_i e_i + g_j e_j` (`SupplementMaterial_npj.tex`).
-/
def gradPairVec {κ : Type*} [DecidableEq κ] (g : κ → ℝ) (i j : κ) : κ → ℝ :=
  g i • Pi.single i 1 + g j • Pi.single j 1

lemma gradPairVec_def {κ : Type*} [DecidableEq κ] (g : κ → ℝ) (i j : κ) :
    gradPairVec g i j = g i • Pi.single i 1 + g j • Pi.single j 1 := by
  unfold gradPairVec; rfl

lemma gradPairVec_apply {κ : Type*} [DecidableEq κ] (g : κ → ℝ) (i j k : κ) :
    gradPairVec g i j k =
      g i * (if k = i then 1 else 0) + g j * (if k = j then 1 else 0) := by
  simp [gradPairVec_def, Pi.single_apply]

lemma gradPairVec_eq_embedVec {d L : ℕ} (g : Coord d L → ℝ) (i j : Coord d L) :
    gradPairVec g i j =
      embedVec (orderedPair i j).1 (orderedPair i j).2 (orderedGradVec i j (g i) (g j)) := by
  rw [gradPairVec_def, embedVec_orderedGradVec_eq]

/-- Expected shifted absolute matrix `𝔼[|Z̃(i, j) - (2β/c) I|]` for a fixed pair `(i, j)`. -/
def expectedShiftedZ {d L : ℕ} {χ : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (β : ℝ) (θ : Coord d L → ℝ) (i j : Coord d L) :
    Matrix (Coord d L) (Coord d L) ℝ :=
  let c := Fintype.card (Coord d L)
  ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
    qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω •
      matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1)

lemma expectedShiftedZ_def {d L : ℕ} {χ : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (β : ℝ) (θ : Coord d L → ℝ) (i j : Coord d L) :
    expectedShiftedZ C E β θ i j =
      ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
        qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω •
          matAbs (zTildeMat (Fintype.card (Coord d L)) β i j ω -
            (2 * β / (Fintype.card (Coord d L) : ℝ)) • 1) := by
  unfold expectedShiftedZ; rfl

/-- Expected `2 × 2` shifted E-QFIM submatrix `(F_{[a,b]}/(c-1) + (β - 2β/c) I₂)`
(Supplementary Note 13, step (b)). -/
def expectedShiftedZSubmat {d L : ℕ} {χ : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (β : ℝ) (θ : Coord d L → ℝ) (a b : Coord d L) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := Fintype.card (Coord d L)
  let F := pqcEqfi C E θ
  Matrix.of
    ![![F a a / ((c : ℝ) - 1) + β - 2 * β / (c : ℝ), F a b],
      ![F b a, F b b / ((c : ℝ) - 1) + β - 2 * β / (c : ℝ)]]

lemma expectedShiftedZSubmat_def {d L : ℕ} {χ : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (β : ℝ) (θ : Coord d L → ℝ) (a b : Coord d L) :
    expectedShiftedZSubmat C E β θ a b =
      Matrix.of
        ![![pqcEqfi C E θ a a / ((Fintype.card (Coord d L) : ℝ) - 1) + β -
              2 * β / (Fintype.card (Coord d L) : ℝ), pqcEqfi C E θ a b],
          ![pqcEqfi C E θ b a,
            pqcEqfi C E θ b b / ((Fintype.card (Coord d L) : ℝ) - 1) + β -
              2 * β / (Fintype.card (Coord d L) : ℝ)]] := by
  unfold expectedShiftedZSubmat; rfl

private lemma convexSum_posDef₂ {ι₁ ι₂ n : Type*} [Fintype ι₁] [Fintype ι₂]
    {w : ι₁ → ι₂ → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j) (hw_sum : ∑ i, ∑ j, w i j = 1)
    {A : ι₂ → Matrix n n ℝ} (hA : ∀ j, (A j).PosDef) :
    (∑ i, ∑ j, w i j • A j).PosDef := by
  classical
  have hne₁ : ∑ i : ι₁, ∑ j : ι₂, w i j ≠ 0 := by rw [hw_sum]; exact one_ne_zero
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne₁
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi₀
  have hj₀_pos : 0 < w i₀ j₀ := lt_of_le_of_ne (hw_nonneg i₀ j₀) (Ne.symm hj₀)
  have h0 : (w i₀ j₀ • A j₀).PosDef := (hA j₀).smul hj₀_pos
  have hpsd : ∀ i j, (w i j • A j).PosSemidef := fun i j ↦
    (hA j).posSemidef.smul (hw_nonneg i j)
  have hrow0 : (∑ j : ι₂, w i₀ j • A j).PosDef := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w i₀ j • A j) (Finset.mem_univ j₀)]
    refine h0.add_posSemidef ?_
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun j _ ↦ hpsd i₀ j
  have hrest : (∑ i ∈ Finset.univ.erase i₀, ∑ j : ι₂, w i j • A j).PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun i _ ↦
        Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
          Matrix.PosSemidef.zero fun j _ ↦ hpsd i j
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : ι₂, w i j • A j) (Finset.mem_univ i₀)]
  exact hrow0.add_posSemidef hrest

/-- Positive definiteness of `expectedShiftedZ C E β θ i j` when `2 < c`, `β > c/(2(c-2))`,
and `i ≠ j`. -/
theorem expectedShiftedZ_posDef {d L : ℕ} {χ : Type*} [Fintype χ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) :
    (expectedShiftedZ C E β θ i j).PosDef := by
  rw [expectedShiftedZ_def]
  exact convexSum_posDef₂
    (fun xs ω ↦ qfimSampleProb_nonneg C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω)
    (sum_qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2)
    (fun ω ↦ posDef_matAbs_zTildeMat_sub hc hβ hij ω)

private lemma embedSubmat_sub {κ : Type*} [DecidableEq κ] (i j : κ)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    embedSubmat i j (A - B) = embedSubmat i j A - embedSubmat i j B := by
  ext a b
  rw [Matrix.sub_apply, embedSubmat_apply, embedSubmat_apply, embedSubmat_apply]
  split_ifs <;> simp

private lemma diagOffBlock_orderedPair_eq {d L : ℕ} (i j : Coord d L) (r : ℝ) :
    diagOffBlock (orderedPair i j).1 (orderedPair i j).2 r = diagOffBlock i j r := by
  ext a b
  rw [diagOffBlock_apply, diagOffBlock_apply, orderedPair_def]
  by_cases h : i.1.1 ≤ j.1.1 <;> simp [h, or_comm]

private lemma embedSubmat_orderedPair_smul_one {d L : ℕ} {i j : Coord d L} (hij : i ≠ j) (r : ℝ) :
    embedSubmat (orderedPair i j).1 (orderedPair i j).2 (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      embedSubmat i j (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext a b
  rw [embedSubmat_apply, embedSubmat_apply, orderedPair_def]
  by_cases h : i.1.1 ≤ j.1.1
  · simp [h]
  · simp only [h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all

/-- Block decomposition of `expectedShiftedZ` (Supplementary Note 13, step (b)). -/
theorem expectedShiftedZ_eq {d L : ℕ} {χ : Type*} [Fintype χ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) :
    let c := Fintype.card (Coord d L)
    let k₁ := (orderedPair i j).1
    let k₂ := (orderedPair i j).2
    expectedShiftedZ C E β θ i j =
      embedSubmat k₁ k₂ (expectedShiftedZSubmat C E β θ k₁ k₂) +
        diagOffBlock k₁ k₂ (2 * β / (c : ℝ)) := by
  intro c k₁ k₂
  have h1 := sum_qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2
  have hzt := expected_zTildeMat_eq C θ E (Fintype.card (Coord d L)) β hij
  have hmat : ∀ ω : QFIMOutcome,
      matAbs (zTildeMat (Fintype.card (Coord d L)) β i j ω -
          (2 * β / (Fintype.card (Coord d L) : ℝ)) • 1) =
        (zTildeMat (Fintype.card (Coord d L)) β i j ω -
          embedSubmat (orderedPair i j).1 (orderedPair i j).2
            ((2 * β / (Fintype.card (Coord d L) : ℝ)) • 1)) +
          diagOffBlock (orderedPair i j).1 (orderedPair i j).2
            (2 * β / (Fintype.card (Coord d L) : ℝ)) := fun ω ↦ by
    rw [matAbs_zTildeMat_sub_eq hc hβ hij ω, shiftedZSubmat_def, embedSubmat_sub, ← zTildeMat_def]
  rw [expectedShiftedZ_def]
  simp_rw [hmat, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only [c, k₁, k₂]
  rw [hzt]
  simp_rw [← Finset.sum_smul]
  rw [h1, one_smul, one_smul]
  congr 1
  rw [embedSubmat_orderedPair_smul_one hij]
  ext a b
  rw [Matrix.sub_apply, embedSubmat_apply, embedSubmat_apply, embedSubmat_apply,
    expectedShiftedZSubmat_def, orderedPair_def]
  by_cases h : i.1.1 ≤ j.1.1 <;>
  · simp only [h, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, pqcEqfi_def, C.eqfiMatrix_apply]
    by_cases hai : a = i <;> by_cases hbi : b = i <;>
      by_cases haj : a = j <;> by_cases hbj : b = j <;>
      simp [hai, hbi, haj, hbj, hij, hij.symm]

private lemma expectedShiftedZ_eq_pair {d L : ℕ} {χ : Type*} [Fintype χ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) :
    let c := Fintype.card (Coord d L)
    expectedShiftedZ C E β θ i j =
      embedSubmat i j (expectedShiftedZSubmat C E β θ i j) +
        diagOffBlock i j (2 * β / (c : ℝ)) := by
  intro c
  rw [expectedShiftedZ_eq hc C E hβ θ hij, diagOffBlock_orderedPair_eq]
  congr 1
  ext a b
  rw [embedSubmat_apply, embedSubmat_apply, orderedPair_def]
  by_cases h : i.1.1 ≤ j.1.1
  · simp [h]
  · simp only [h, ↓reduceIte, expectedShiftedZSubmat_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hai : a = i <;> by_cases hbi : b = i <;>
      by_cases haj : a = j <;> by_cases hbj : b = j <;>
      simp [hai, hbi, haj, hbj, hij, hij.symm]

private lemma sum_offDiag_eq_sum_erase {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : κ → κ → ℝ) :
    ∑ p ∈ (Finset.univ : Finset κ).offDiag, f p.1 p.2 =
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i, f i j := by
  have hoff : (Finset.univ : Finset κ).offDiag =
      (Finset.univ.sigma fun i : κ ↦ Finset.univ.erase i).map
        ⟨fun s ↦ (s.1, s.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_erase, true_and, and_true, Sigma.exists]
    exact ⟨fun h ↦ ⟨i, j, h.symm, rfl⟩, fun ⟨a, b, h, hab⟩ ↦ by cases hab; exact h.symm⟩
  rw [hoff, Finset.sum_map, Finset.sum_sigma]; rfl

/-- Exact off-diagonal average of pairwise gradients (`SupplementMaterial_npj.tex:802`). -/
theorem sum_offDiag_gradPairVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hc : 2 ≤ Fintype.card κ) (g : κ → ℝ) :
    ∑ p ∈ (Finset.univ : Finset κ).offDiag,
        (((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1))⁻¹) • gradPairVec g p.1 p.2 =
      (2 / (Fintype.card κ : ℝ)) • g := by
  have hc0 : (0 : ℝ) < (Fintype.card κ : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hc1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hc
    linarith
  funext k
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, gradPairVec_apply, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, g p.1 * (if k = p.1 then 1 else 0) =
      ((Fintype.card κ : ℝ) - 1) * g k := by
    rw [sum_offDiag_eq_sum_erase (fun i _ ↦ g i * (if k = i then 1 else 0))]
    simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte, mul_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card κ), Nat.cast_one]
  have h2 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, g p.2 * (if k = p.2 then 1 else 0) =
      ((Fintype.card κ : ℝ) - 1) * g k := by
    rw [sum_offDiag_eq_sum_erase (fun _ j ↦ g j * (if k = j then 1 else 0))]
    have hinner : ∀ i : κ, ∑ j ∈ Finset.univ.erase i, g j * (if k = j then 1 else 0) =
        if k = i then 0 else g k := by
      intro i
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      · simp only [hki, ↓reduceIte]
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
          (fun hk ↦ absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) hk)]
        simp
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun i : κ ↦ ¬k = i)) = Finset.univ.erase k := by
      ext i; simp [eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card κ), Nat.cast_one]
  rw [h1, h2]
  field_simp [hc0.ne', hc1.ne']
  norm_num

private lemma card_filter_offDiag_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (r : κ) :
    ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.1 = r).card = Fintype.card κ - 1 ∧
      ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.2 = r).card = Fintype.card κ - 1 := by
  have hcard : ((Finset.univ : Finset κ).erase r).card = Fintype.card κ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  constructor
  · have hf : ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.1 = r) =
        ((Finset.univ : Finset κ).erase r).image (fun j ↦ (r, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      exact ⟨fun ⟨hij, hi⟩ ↦ ⟨j, ⟨hi ▸ hij.symm, trivial⟩, hi.symm, rfl⟩,
        fun ⟨_, ⟨hj, _⟩, hi, hj'⟩ ↦ ⟨hi ▸ hj' ▸ hj.symm, hi.symm⟩⟩
    rw [hf, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hcard]
  · have hf : ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.2 = r) =
        ((Finset.univ : Finset κ).erase r).image (fun i ↦ (i, r)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      exact ⟨fun ⟨hij, hj⟩ ↦ ⟨i, ⟨hj ▸ hij, trivial⟩, rfl, hj.symm⟩,
        fun ⟨_, ⟨hi, _⟩, hi', hj⟩ ↦ ⟨hi' ▸ hj ▸ hi, hj.symm⟩⟩
    rw [hf, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hcard]

private lemma card_filter_offDiag_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hc : 2 ≤ Fintype.card κ) (r : κ) :
    ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ¬(ij.1 = r ∨ ij.2 = r)).card =
      (Fintype.card κ - 2) * (Fintype.card κ - 1) := by
  let s := (Finset.univ : Finset κ).offDiag
  let s1 := s.filter fun ij ↦ ij.1 = r
  let s2 := s.filter fun ij ↦ ij.2 = r
  let s3 := s.filter fun ij ↦ ¬(ij.1 = r ∨ ij.2 = r)
  have hdisj12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun ij h1 h2 ↦ by
    have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp h1).1).2.2
    exact hne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hunion : s1 ∪ s2 ∪ s3 = s := by
    ext ij
    simp only [Finset.mem_union, Finset.mem_filter, s1, s2, s3]
    tauto
  have hdisj123 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_left.mpr fun ij h12 h3 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, s1, s2, s3] at h12 h3
    tauto
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12] at htot
  have hcards : s.card = Fintype.card κ * (Fintype.card κ - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]
  rw [(card_filter_offDiag_eq r).1, (card_filter_offDiag_eq r).2, hcards] at htot
  have hle : 2 * (Fintype.card κ - 1) ≤ Fintype.card κ * (Fintype.card κ - 1) :=
    Nat.mul_le_mul_right _ hc
  zify [hle, hc, (by omega : 1 ≤ Fintype.card κ)] at htot ⊢
  linarith

/-- Exact off-diagonal average of `expectedShiftedZ` (`SupplementMaterial_npj.tex:802`). -/
theorem sum_offDiag_expectedShiftedZ {d L : ℕ} {χ : Type*} [Fintype χ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) :
    let c := Fintype.card (Coord d L)
    ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        (((c : ℝ) * ((c : ℝ) - 1))⁻¹) • expectedShiftedZ C E β θ p.1 p.2 =
      (2 / (c : ℝ)) • (((c : ℝ) - 1)⁻¹ • pqcEqfi C E θ +
        (2 * ((c : ℝ) - 2) / (c : ℝ) * β) • (1 : Matrix (Coord d L) (Coord d L) ℝ)) := by
  dsimp only
  have hc0 : (0 : ℝ) < (Fintype.card (Coord d L) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card (Coord d L))
  have hc1 : (0 : ℝ) < (Fintype.card (Coord d L) : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (Fintype.card (Coord d L) : ℝ) := by exact_mod_cast hc
    linarith
  have hc2 : (0 : ℝ) < (Fintype.card (Coord d L) : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (Fintype.card (Coord d L) : ℝ) := by exact_mod_cast hc
    linarith
  set F := pqcEqfi C E θ
  have hsymm : ∀ r s : Coord d L, F s r = F r s := fun r s ↦ by
    have hs := pqcEqfi_isSymm C E θ
    exact congrFun (congrFun hs.eq r) s
  rw [← Finset.smul_sum]
  ext r s
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
  have hcongr : ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
      expectedShiftedZ C E β θ p.1 p.2 r s =
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        (embedSubmat p.1 p.2 (expectedShiftedZSubmat C E β θ p.1 p.2) r s +
          diagOffBlock p.1 p.2 (2 * β / (Fintype.card (Coord d L) : ℝ)) r s) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [expectedShiftedZ_eq_pair hc C E hβ θ (Finset.mem_offDiag.mp hp).2.2, Matrix.add_apply]
  rw [hcongr, Finset.sum_add_distrib]
  by_cases hrs : r = s
  · subst hrs
    have hsub_term : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        embedSubmat p.1 p.2 (expectedShiftedZSubmat C E β θ p.1 p.2) r r =
          (if p.1 = r then F r r / ((Fintype.card (Coord d L) : ℝ) - 1) + β -
              2 * β / (Fintype.card (Coord d L) : ℝ) else 0) +
            (if p.2 = r then F r r / ((Fintype.card (Coord d L) : ℝ) - 1) + β -
              2 * β / (Fintype.card (Coord d L) : ℝ) else 0) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      simp only [embedSubmat_apply, expectedShiftedZSubmat_def, Matrix.of_apply]
      by_cases h1 : p.1 = r
      · have h2 : p.2 ≠ r := by rw [← h1]; exact hne.symm
        simp [h1, h2, F]
      · by_cases h2 : p.2 = r
        · simp [h1, h2, Ne.symm h1, F]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    have hsub_sum : ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        embedSubmat p.1 p.2 (expectedShiftedZSubmat C E β θ p.1 p.2) r r =
        2 * ((Fintype.card (Coord d L) : ℝ) - 1) *
          (F r r / ((Fintype.card (Coord d L) : ℝ) - 1) + β -
            2 * β / (Fintype.card (Coord d L) : ℝ)) := by
      rw [Finset.sum_congr rfl hsub_term, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        (card_filter_offDiag_eq r).1, (card_filter_offDiag_eq r).2]
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card (Coord d L)), Nat.cast_one]
      ring
    have hdiag_term : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        diagOffBlock p.1 p.2 (2 * β / (Fintype.card (Coord d L) : ℝ)) r r =
          if ¬(p.1 = r ∨ p.2 = r) then 2 * β / (Fintype.card (Coord d L) : ℝ) else 0 := by
      intro p _
      rw [diagOffBlock_apply]
      by_cases h1 : p.1 = r ∨ p.2 = r
      · have h1' : r = p.1 ∨ r = p.2 := by simpa only [eq_comm] using h1
        simp [h1, h1']
      · have h1' : ¬(r = p.1 ∨ r = p.2) := by simpa only [eq_comm] using h1
        simp [h1, h1']
    have hdiag_sum : ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        diagOffBlock p.1 p.2 (2 * β / (Fintype.card (Coord d L) : ℝ)) r r =
        ((Fintype.card (Coord d L) : ℝ) - 2) * ((Fintype.card (Coord d L) : ℝ) - 1) *
          (2 * β / (Fintype.card (Coord d L) : ℝ)) := by
      rw [Finset.sum_congr rfl hdiag_term, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul,
        card_filter_offDiag_ne (by omega : 2 ≤ Fintype.card (Coord d L)) r,
        Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ Fintype.card (Coord d L)),
        Nat.cast_sub (by omega : 1 ≤ Fintype.card (Coord d L)), Nat.cast_ofNat, Nat.cast_one]
    rw [hsub_sum, hdiag_sum, Matrix.one_apply_eq]
    field_simp [hc0.ne', hc1.ne']
    ring
  · have hsub_term : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        embedSubmat p.1 p.2 (expectedShiftedZSubmat C E β θ p.1 p.2) r s =
          (if p = (r, s) then F r s else 0) + (if p = (s, r) then F r s else 0) := by
      intro ⟨i, j⟩ _
      simp only [embedSubmat_apply, expectedShiftedZSubmat_def, Matrix.of_apply, Prod.mk.injEq]
      by_cases h1 : i = r ∧ j = s
      · rcases h1 with ⟨rfl, rfl⟩; simp [hrs, Ne.symm hrs, F]
      · by_cases h2 : i = s ∧ j = r
        · rcases h2 with ⟨rfl, rfl⟩; simp [hrs, Ne.symm hrs, hsymm j i, F]
        · have hri : ¬(r = i ∧ s = i) := fun ⟨a, b⟩ ↦ hrs (a.trans b.symm)
          have hrj : ¬(r = j ∧ s = j) := fun ⟨a, b⟩ ↦ hrs (a.trans b.symm)
          have h1' : ¬(r = i ∧ s = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
          have h2' : ¬(r = j ∧ s = i) := fun ⟨a, b⟩ ↦ h2 ⟨b.symm, a.symm⟩
          simp [hri, hrj, h1', h2', h1, h2]
    have hsub_sum : ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        embedSubmat p.1 p.2 (expectedShiftedZSubmat C E β θ p.1 p.2) r s = 2 * F r s := by
      rw [Finset.sum_congr rfl hsub_term, Finset.sum_add_distrib]
      have hm1 : (r, s) ∈ (Finset.univ : Finset (Coord d L)).offDiag := by simp [hrs]
      have hm2 : (s, r) ∈ (Finset.univ : Finset (Coord d L)).offDiag := by simp [Ne.symm hrs]
      simp only [Finset.sum_ite_eq', hm1, hm2, ↓reduceIte]; ring
    have hdiag_sum : ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        diagOffBlock p.1 p.2 (2 * β / (Fintype.card (Coord d L) : ℝ)) r s = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [diagOffBlock_apply]; simp [hrs]
    rw [hsub_sum, hdiag_sum, add_zero, Matrix.one_apply_ne hrs]
    field_simp [hc0.ne', hc1.ne']
    ring

/-! ### 2. Operator Jensen, Kiefer Inequality, and Loewner Antitonicity -/

private lemma dotProduct_le_of_le {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hAB : A ≤ B) (v : n → ℝ) : v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v := by
  have h := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
  exact h

/-- **Step (a) — Operator Jensen (`Matrix.convexOn_posDef_inv`)**:
`(𝔼[|Z̃(i, j) - (2β/c) I|])⁻¹ ≤ 𝔼[|Z̃(i, j) - (2β/c) I|⁻¹]`. -/
theorem inv_expectedShiftedZ_le {d L : ℕ} {χ : Type*} [Fintype χ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) :
    let c := Fintype.card (Coord d L)
    (expectedShiftedZ C E β θ i j)⁻¹ ≤
      ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
        qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω •
          (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1))⁻¹ := by
  intro c
  have hsum : ∑ p ∈ (Finset.univ : Finset ((χ × χ × χ × χ) × QFIMOutcome)),
      qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type']
    exact sum_qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2
  have hj := Matrix.convexOn_posDef_inv.map_sum_le
    (t := (Finset.univ : Finset ((χ × χ × χ × χ) × QFIMOutcome)))
    (w := fun p ↦ qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 p.1 p.2)
    (p := fun p ↦ matAbs (zTildeMat c β i j p.2 - (2 * β / (c : ℝ)) • 1))
    (fun p _ ↦ qfimSampleProb_nonneg C θ E (orderedPair i j).1 (orderedPair i j).2 p.1 p.2)
    hsum (fun p _ ↦ posDef_matAbs_zTildeMat_sub hc hβ hij p.2)
  rw [expectedShiftedZ_def]
  rw [← Fintype.sum_prod_type' (fun xs ω ↦ qfimSampleProb C θ E (orderedPair i j).1
      (orderedPair i j).2 xs ω • matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1)),
    ← Fintype.sum_prod_type' (fun xs ω ↦ qfimSampleProb C θ E (orderedPair i j).1
      (orderedPair i j).2 xs ω • (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1))⁻¹)]
  exact hj

/-- **Step (a) quadratic-form form**:
`vᵀ (𝔼[|Z̃ - (2β/c) I|])⁻¹ v ≤ vᵀ (𝔼[|Z̃ - (2β/c) I|⁻¹]) v`. -/
lemma quad_inv_expectedShiftedZ_le {d L : ℕ} {χ : Type*} [Fintype χ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) (v : Coord d L → ℝ) :
    let c := Fintype.card (Coord d L)
    v ⬝ᵥ (expectedShiftedZ C E β θ i j)⁻¹ *ᵥ v ≤
      v ⬝ᵥ (∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
        qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω •
          (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1))⁻¹) *ᵥ v :=
  dotProduct_le_of_le (inv_expectedShiftedZ_le hc C E hβ θ hij) v

private lemma quadOverLin_colVec_smul {n : Type*} [Fintype n] [DecidableEq n]
    {a : ℝ} (ha : a ≠ 0) (v : n → ℝ) (M : Matrix n n ℝ) :
    Matrix.quadOverLin (a • Matrix.of fun r (_ : Fin 1) ↦ v r) (a • M) 0 0 =
      a * (v ⬝ᵥ M⁻¹ *ᵥ v) := by
  have hinv : (a • M)⁻¹ = a⁻¹ • M⁻¹ := by
    let _ : Invertible a := invertibleOfNonzero ha
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M a hdet, invOf_eq_inv]
    · have hadet : ¬ IsUnit (a • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hadet, smul_zero]
  rw [Matrix.quadOverLin_def]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, hinv,
    smul_smul, Matrix.smul_apply, smul_eq_mul]
  have hquad : (Matrix.of (fun r (_ : Fin 1) ↦ v r))ᴴ * M⁻¹ *
      Matrix.of (fun r (_ : Fin 1) ↦ v r) =
      Matrix.of fun (_ _ : Fin 1) ↦ v ⬝ᵥ M⁻¹ *ᵥ v := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, Matrix.of_apply]
  field_simp [ha]

/-- **Steps (c) and (d) — Kiefer inequality (`Matrix.quadOverLin_sum_le`) and Loewner
antitonicity (`Matrix.PosDef.inv_le_inv`)**:
`(2 / c) * (gᵀ (regEqfiMetric F β θ)⁻¹ g) ≤
  ∑_{i ≠ j} (c(c-1))⁻¹ * (gradPairVec g i j)ᵀ (expectedShiftedZ)⁻¹ (gradPairVec g i j)`. -/
theorem regEqfiMetric_quad_le_sum_offDiag_inv_expectedShiftedZ
    {d L : ℕ} {χ : Type*} [Fintype χ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) (g : Coord d L → ℝ) :
    let c := Fintype.card (Coord d L)
    (2 / (c : ℝ)) * (g ⬝ᵥ (regEqfiMetric (pqcEqfi C E) β θ)⁻¹ *ᵥ g) ≤
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
          (gradPairVec g p.1 p.2 ⬝ᵥ (expectedShiftedZ C E β θ p.1 p.2)⁻¹ *ᵥ
            gradPairVec g p.1 p.2) := by
  dsimp only
  have hc0 : (0 : ℝ) < (Fintype.card (Coord d L) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card (Coord d L))
  have hc1 : (0 : ℝ) < (Fintype.card (Coord d L) : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (Fintype.card (Coord d L) : ℝ) := by exact_mod_cast hc
    linarith
  have hc2 : (0 : ℝ) < (Fintype.card (Coord d L) : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (Fintype.card (Coord d L) : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  set F := pqcEqfi C E θ
  set M : Matrix (Coord d L) (Coord d L) ℝ :=
    ((Fintype.card (Coord d L) : ℝ) - 1)⁻¹ • F +
      (2 * ((Fintype.card (Coord d L) : ℝ) - 2) / (Fintype.card (Coord d L) : ℝ) * β) •
        (1 : Matrix (Coord d L) (Coord d L) ℝ)
  have hM_pd : M.PosDef := by
    have h1psd : (((Fintype.card (Coord d L) : ℝ) - 1)⁻¹ • F).PosSemidef :=
      (pqcEqfi_posSemidef C E θ).smul (inv_nonneg.mpr hc1.le)
    have h2pd : ((2 * ((Fintype.card (Coord d L) : ℝ) - 2) / (Fintype.card (Coord d L) : ℝ) * β) •
        (1 : Matrix (Coord d L) (Coord d L) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    simpa only [M, add_comm] using h2pd.add_posSemidef h1psd
  have hM_le : M ≤ regEqfiMetric (pqcEqfi C E) β θ := by
    rw [Matrix.le_iff, regEqfiMetric_def]
    have hdiff : ((Fintype.card (Coord d L) : ℝ) - 1)⁻¹ • F +
        (2 * β) • (1 : Matrix (Coord d L) (Coord d L) ℝ) - M =
        (4 * β / (Fintype.card (Coord d L) : ℝ)) • (1 : Matrix (Coord d L) (Coord d L) ℝ) := by
      simp only [M]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      split_ifs <;> field_simp [hc0.ne'] <;> ring
    rw [hdiff]
    exact Matrix.PosSemidef.one.smul (by positivity)
  have hinv_le : (regEqfiMetric (pqcEqfi C E) β θ)⁻¹ ≤ M⁻¹ := hM_pd.inv_le_inv hM_le
  have hstep_d : (2 / (Fintype.card (Coord d L) : ℝ)) *
        (g ⬝ᵥ (regEqfiMetric (pqcEqfi C E) β θ)⁻¹ *ᵥ g) ≤
      (2 / (Fintype.card (Coord d L) : ℝ)) * (g ⬝ᵥ M⁻¹ *ᵥ g) :=
    mul_le_mul_of_nonneg_left (dotProduct_le_of_le hinv_le g) (by positivity)
  have hoff_ne : (Finset.univ : Finset (Coord d L)).offDiag.Nonempty := by
    have hcard1 : 1 < (Finset.univ : Finset (Coord d L)).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨i₀, _, j₀, _, hij₀⟩ := Finset.one_lt_card.mp hcard1
    exact ⟨(i₀, j₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij₀⟩⟩
  set w : ℝ := ((Fintype.card (Coord d L) : ℝ) * ((Fintype.card (Coord d L) : ℝ) - 1))⁻¹
  have hw_pos : 0 < w := by positivity
  let X : Coord d L × Coord d L → Matrix (Coord d L) (Fin 1) ℝ :=
    fun p ↦ w • Matrix.of fun r (_ : Fin 1) ↦ gradPairVec g p.1 p.2 r
  let Y : Coord d L × Coord d L → Matrix (Coord d L) (Coord d L) ℝ :=
    fun p ↦ w • expectedShiftedZ C E β θ p.1 p.2
  have hY_pd : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag, (Y p).PosDef := fun p hp ↦
    (expectedShiftedZ_posDef hc C E hβ θ (Finset.mem_offDiag.mp hp).2.2).smul hw_pos
  have hk := Matrix.quadOverLin_sum_le hoff_ne X hY_pd
  have hsumX : ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag, X p =
      ((2 / (Fintype.card (Coord d L) : ℝ)) • Matrix.of fun r (_ : Fin 1) ↦ g r) := by
    have hvec := sum_offDiag_gradPairVec (by omega : 2 ≤ Fintype.card (Coord d L)) g
    ext r _
    simp only [Matrix.sum_apply, X, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hrow := congrFun hvec r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
    exact hrow
  have hsumY : ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag, Y p =
      (2 / (Fintype.card (Coord d L) : ℝ)) • M := by
    simpa only [Y] using sum_offDiag_expectedShiftedZ hc C E hβ θ
  rw [hsumX, hsumY] at hk
  have hstep_c := dotProduct_le_of_le hk ![1]
  have h00 : ∀ A B : Matrix (Fin 1) (Fin 1) ℝ,
      ![(1 : ℝ)] ⬝ᵥ A *ᵥ ![1] ≤ ![(1 : ℝ)] ⬝ᵥ B *ᵥ ![1] → A 0 0 ≤ B 0 0 := fun A B h ↦ by
    simpa [dotProduct, Matrix.mulVec] using h
  have h00' := h00 _ _ hstep_c
  rw [quadOverLin_colVec_smul (by positivity : (2 / (Fintype.card (Coord d L) : ℝ)) ≠ 0)] at h00'
  have hrhs : (∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
      Matrix.quadOverLin (X p) (Y p)) 0 0 =
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        w * (gradPairVec g p.1 p.2 ⬝ᵥ (expectedShiftedZ C E β θ p.1 p.2)⁻¹ *ᵥ
          gradPairVec g p.1 p.2) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact quadOverLin_colVec_smul hw_pos.ne' (gradPairVec g p.1 p.2)
      (expectedShiftedZ C E β θ p.1 p.2)
  rw [hrhs] at h00'
  exact hstep_d.trans h00'

/-! ### 3. Algebraic Recurrence Unrolling -/

private lemma geometric_recurrence_sum_le {u : ℕ → ℝ} {r b : ℝ}
    (hr1 : r ≤ 1)
    (hstep : ∀ t : ℕ, u (t + 1) ≤ (1 - r) * u t + b) (t : ℕ) :
    u t ≤ (1 - r) ^ t * u 0 + b * ∑ k ∈ Finset.range t, (1 - r) ^ k := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', pow_zero, pow_succ']
    have hmul := mul_le_mul_of_nonneg_left ih h1r
    have hnext := (hstep m).trans (add_le_add hmul le_rfl)
    have hcalc : (1 - r) * ((1 - r) ^ m * u 0 + b * ∑ k ∈ Finset.range m, (1 - r) ^ k) + b =
        (1 - r) * (1 - r) ^ m * u 0 +
          b * ((∑ k ∈ Finset.range m, (1 - r) ^ (k + 1)) + 1) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (1 - r) b, mul_assoc b (1 - r),
        Finset.mul_sum]
      simp_rw [← pow_succ']
      ring
    linarith [hnext, hcalc]

/-- Algebraic recurrence unrolling (`SupplementMaterial_npj.tex:815-820`): from
`u (t + 1) ≤ (1 - r) * u t + b` with `0 < r ≤ 1` and `0 ≤ b`, deduce `u t ≤ (1 - r)^t u 0 + b / r`.
-/
lemma geometric_recurrence_le {u : ℕ → ℝ} {r b : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hb : 0 ≤ b)
    (hstep : ∀ t : ℕ, u (t + 1) ≤ (1 - r) * u t + b) (t : ℕ) :
    u t ≤ (1 - r) ^ t * u 0 + b / r := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hsum : ∑ k ∈ Finset.range t, (1 - r) ^ k ≤ r⁻¹ := by
    have hg := mul_neg_geom_sum (1 - r) t
    have hle1 : r * ∑ k ∈ Finset.range t, (1 - r) ^ k ≤ 1 := by
      have : 1 - (1 - r) = r := by ring
      rw [this] at hg
      linarith [pow_nonneg h1r t]
    rwa [inv_eq_one_div, le_div_iff₀' hr0]
  exact (geometric_recurrence_sum_le hr1 hstep t).trans
    (add_le_add le_rfl (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hsum hb))

/-- Asymptotic limsup bound from a geometric recurrence bound. -/
lemma limsup_le_of_geometric_bound {u : ℕ → ℝ} {q u0 Δ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hu0 : ∀ t, 0 ≤ u t)
    (hbound : ∀ t, u t ≤ q ^ t * u0 + Δ) :
    Filter.limsup u Filter.atTop ≤ Δ := by
  have htend : Tendsto (fun t : ℕ ↦ q ^ t * u0 + Δ) Filter.atTop (𝓝 Δ) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const u0
    simpa only [zero_mul, zero_add] using hpow.add_const Δ
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hu0
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ ↦ q ^ t * u0 + Δ) :=
    htend.isBoundedUnder_le
  have hle : Filter.limsup u Filter.atTop ≤
      Filter.limsup (fun t : ℕ ↦ q ^ t * u0 + Δ) Filter.atTop :=
    Filter.limsup_le_limsup (Eventually.of_forall hbound) hcob hbdd
  exact hle.trans_eq htend.limsup_eq

/-- Expected coordinate gradient estimator equals `pqcLossGrad C Q φ Λ ℓ θ k`. -/
lemma expected_coordGradEst_eq_pqcLossGrad {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (C : LayeredPQC d L) (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (θ : Coord d L → ℝ) (k : Coord d L) :
    ∑ g : (χ × γ) × (γ × Fin 2),
        (Q g.1 * gradOutcomeProb C θ Λ k.1 k.2 (φ g.1.1) g.2) * coordGradEst ℓ g.1.2 g.2 =
      pqcLossGrad C Q φ Λ ℓ θ k := by
  rw [pqcLossGrad_def, expectedLoss_partialDeriv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  exact unbiased_coordGradEst C θ Λ ℓ k.1 k.2 (φ xy.1) xy.2

private lemma dotProduct_mulVec_le_l2_opNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ^ 2 ≤
      (‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ^ 2 =
      (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    change ‖M.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 = (M *ᵥ v) ⬝ᵥ (M *ᵥ v)
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hrhs : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hlhs, mul_pow, hrhs] at hsq
  exact hsq

private lemma exists_loss_bound {χ γ : Type*} [Fintype χ] [Fintype γ]
    (Q : χ × γ → ℝ) (hQ_sum : ∑ xy : χ × γ, Q xy = 1) (ℓ : γ → γ → ℝ) :
    ∃ B : ℝ, ∀ y yhat : γ, |ℓ y yhat| ≤ B := by
  classical
  by_cases hne : (Finset.univ : Finset (γ × γ)).Nonempty
  · exact ⟨Finset.univ.sup' hne (fun p ↦ |ℓ p.1 p.2|),
      fun y yhat ↦ Finset.le_sup' (fun p : γ × γ ↦ |ℓ p.1 p.2|) (Finset.mem_univ (y, yhat))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hempty : IsEmpty γ := ⟨fun y ↦ by
      have hm : (y, y) ∈ (Finset.univ : Finset (γ × γ)) := Finset.mem_univ _
      rw [hne] at hm; exact Finset.notMem_empty _ hm⟩
    have hsum0 : ∑ xy : χ × γ, Q xy = 0 := Finset.sum_eq_zero fun xy _ ↦ hempty.elim xy.2
    exact absurd (hsum0.symm.trans hQ_sum) zero_ne_one

private lemma sum_stepSampleProb_mul {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (θ : Coord d L → ℝ) (F : StepSample d L χ γ → ℝ) :
    let c := Fintype.card (Coord d L)
    ∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s * F s =
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
          ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
            qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
              ∑ g₁ : (χ × γ) × (γ × Fin 2), ∑ g₂ : (χ × γ) × (γ × Fin 2),
                (Q g₁.1 * gradOutcomeProb C θ Λ p.1.1 p.1.2 (φ g₁.1.1) g₁.2) *
                  (Q g₂.1 * gradOutcomeProb C θ Λ p.2.1 p.2.2 (φ g₂.1.1) g₂.2) *
                  F (p.1, p.2, xs, ω, g₁, g₂) := by
  let e : (Coord d L × Coord d L) ×
      ((χ × χ × χ × χ) × QFIMOutcome × ((χ × γ) × (γ × Fin 2)) × ((χ × γ) × (γ × Fin 2))) ≃
      StepSample d L χ γ := Equiv.prodAssoc _ _ _
  have hsplit : (∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s * F s) =
      ∑ p : Coord d L × Coord d L,
        ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × ((χ × γ) × (γ × Fin 2)) ×
          ((χ × γ) × (γ × Fin 2)),
          stepSampleProb C E Q φ Λ θ (p.1, p.2, rest) * F (p.1, p.2, rest) := by
    rw [← Fintype.sum_equiv e _ (fun s ↦ stepSampleProb C E Q φ Λ θ s * F s) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    rfl
  rw [hsplit]
  have hfilt : (Finset.univ.filter fun p : Coord d L × Coord d L ↦ p.1 ≠ p.2) =
      (Finset.univ : Finset (Coord d L)).offDiag := by ext ⟨i, j⟩; simp
  have hdiag : ∑ p : Coord d L × Coord d L,
      ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × ((χ × γ) × (γ × Fin 2)) ×
        ((χ × γ) × (γ × Fin 2)),
        stepSampleProb C E Q φ Λ θ (p.1, p.2, rest) * F (p.1, p.2, rest) =
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × ((χ × γ) × (γ × Fin 2)) ×
          ((χ × γ) × (γ × Fin 2)),
          stepSampleProb C E Q φ Λ θ (p.1, p.2, rest) * F (p.1, p.2, rest) := by
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hne : p.1 ≠ p.2
    · simp [hne]
    · simp only [hne, ↓reduceIte]
      exact Finset.sum_eq_zero fun rest _ ↦ by
        rcases rest with ⟨xs, ω, g₁, g₂⟩; simp [stepSampleProb_apply, hne]
  rw [hdiag]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Fintype.sum_prod_type, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  simp only [stepSampleProb_apply, ne_eq, hne, not_false_eq_true, ↓reduceIte]; ring

private lemma grad_dist_sum_eq_one {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (C : LayeredPQC d L) {Q : χ × γ → ℝ} (hQ_sum : ∑ xy, Q xy = 1)
    {φ : χ → (QubitIdx d → ℂ)} (hφ : ∀ x, ∑ k, ‖φ x k‖ ^ 2 = 1)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (θ : Coord d L → ℝ) (k : Coord d L) :
    ∑ g : (χ × γ) × (γ × Fin 2), Q g.1 * gradOutcomeProb C θ Λ k.1 k.2 (φ g.1.1) g.2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ xy : χ × γ,
      ∑ o : γ × Fin 2, Q xy * gradOutcomeProb C θ Λ k.1 k.2 (φ xy.1) o = Q xy := fun xy ↦ by
    rw [← Finset.mul_sum, Fintype.sum_prod_type,
      sum_gradOutcomeProb_eq_one C θ Λ k.1 k.2 (hφ xy.1), mul_one]
  simp_rw [hinner, hQ_sum]

private lemma offDiag_card_cast {κ : Type*} [Fintype κ] (hc : 1 ≤ Fintype.card κ) :
    ((Finset.univ : Finset κ).offDiag.card : ℝ) =
      (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ,
    show Fintype.card κ * Fintype.card κ - Fintype.card κ =
        Fintype.card κ * (Fintype.card κ - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
    Nat.cast_mul, Nat.cast_sub hc, Nat.cast_one]

private lemma sum_offDiag_inv_card_eq_one {κ : Type*} [Fintype κ] (hc : 2 ≤ Fintype.card κ) :
    ∑ _p ∈ (Finset.univ : Finset κ).offDiag,
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1))⁻¹ = 1 := by
  have hc0 : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hc1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hc
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, offDiag_card_cast (by omega)]
  exact mul_inv_cancel₀ (mul_ne_zero hc0.ne' hc1.ne')

private lemma embedVec_eq_add_smul {κ : Type*} [DecidableEq κ] (i j : κ) (v : Fin 2 → ℝ) :
    embedVec i j v = v 0 • Pi.single i 1 + v 1 • Pi.single j 1 := by
  ext k; simp [embedVec_apply, Pi.single_apply]

private lemma gradEstimator_eq_add_basis {κ : Type*} [DecidableEq κ]
    (c : ℕ) (i j : κ) (gi gj : ℝ) :
    gradEstimator c i j gi gj =
      gi • gradEstimator c i j 1 0 + gj • gradEstimator c i j 0 1 := by
  ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradEstimator_apply]; ring

private lemma dotProduct_gradPairVec_embedVec {d L : ℕ} (g : Coord d L → ℝ)
    {i j : Coord d L} (hij : i ≠ j) (w : Fin 2 → ℝ) :
    let k₁ := (orderedPair i j).1
    let k₂ := (orderedPair i j).2
    g ⬝ᵥ embedVec k₁ k₂ w = gradPairVec g i j ⬝ᵥ embedVec k₁ k₂ w := by
  intro k₁ k₂
  have hne : k₁ ≠ k₂ := orderedPair_fst_ne_snd hij
  rw [dotProduct_embedVec hne g w, dotProduct_embedVec hne (gradPairVec g i j) w]
  congr 1
  dsimp only [k₁, k₂]; rw [orderedPair_def]
  split_ifs <;> · ext idx; fin_cases idx <;> simp [gradPairVec_apply, hij, hij.symm]

private lemma inv_matAbs_zTildeMat_mulVec_gradPairVec {d L : ℕ} {c : ℕ} {β : ℝ}
    (hc : 2 < c) (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β)
    (g : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) (ω : QFIMOutcome) :
    (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ gradPairVec g i j =
      embedVec (orderedPair i j).1 (orderedPair i j).2
        ((shiftedZSubmat c β ω)⁻¹ *ᵥ orderedGradVec i j (g i) (g j)) := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  have hr_pos : 0 < 2 * β / (c : ℝ) := by positivity
  have hne : (orderedPair i j).1 ≠ (orderedPair i j).2 := orderedPair_fst_ne_snd hij
  rw [matAbs_zTildeMat_sub_eq hc hβ hij ω,
    inv_embedSubmat_add_diagOffBlock hne (shiftedZSubmat_posDef hc hβ ω) hr_pos.ne',
    gradPairVec_eq_embedVec, Matrix.add_mulVec, embedSubmat_mulVec_embedVec hne,
    diagOffBlock_mulVec_embedVec, add_zero]

private lemma dotProduct_sum_smul_mulVec {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (w : ι₁ → ι₂ → ℝ) (A : ι₂ → Matrix κ κ ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (∑ i : ι₁, ∑ j : ι₂, w i j • A j) *ᵥ v =
      ∑ i : ι₁, ∑ j : ι₂, w i j * (v ⬝ᵥ A j *ᵥ v) := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private lemma t1_inner_pair_eq {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (Q : χ × γ → ℝ) (hQ_sum : ∑ xy, Q xy = 1)
    {φ : χ → (QubitIdx d → ℂ)} (hφ : ∀ x, ∑ k, ‖φ x k‖ ^ 2 = 1)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) (ω : QFIMOutcome) :
    let c := Fintype.card (Coord d L)
    let gL := pqcLossGrad C Q φ Λ ℓ θ
    ∑ g₁ : (χ × γ) × (γ × Fin 2), ∑ g₂ : (χ × γ) × (γ × Fin 2),
        (Q g₁.1 * gradOutcomeProb C θ Λ i.1 i.2 (φ g₁.1.1) g₁.2) *
          (Q g₂.1 * gradOutcomeProb C θ Λ j.1 j.2 (φ g₂.1.1) g₂.2) *
          (gL ⬝ᵥ ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ
            gradEstimator c i j (coordGradEst ℓ g₁.1.2 g₁.2) (coordGradEst ℓ g₂.1.2 g₂.2))) =
      ((c : ℝ) - 1)⁻¹ *
        (gradPairVec gL i j ⬝ᵥ
          (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
            gradPairVec gL i j) := by
  intro c gL
  let M : Matrix (Coord d L) (Coord d L) ℝ := (matAbs (zBarMat c β i j ω))⁻¹
  let P₁ : (χ × γ) × (γ × Fin 2) → ℝ := fun g ↦ Q g.1 * gradOutcomeProb C θ Λ i.1 i.2 (φ g.1.1) g.2
  let P₂ : (χ × γ) × (γ × Fin 2) → ℝ := fun g ↦ Q g.1 * gradOutcomeProb C θ Λ j.1 j.2 (φ g.1.1) g.2
  let c₁ : ℝ := gL ⬝ᵥ (M *ᵥ gradEstimator c i j 1 0)
  let c₂ : ℝ := gL ⬝ᵥ (M *ᵥ gradEstimator c i j 0 1)
  have hlin : ∀ a b : ℝ, gL ⬝ᵥ (M *ᵥ gradEstimator c i j a b) = a * c₁ + b * c₂ := fun a b ↦ by
    rw [gradEstimator_eq_add_basis c i j a b, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  have hsum1 := grad_dist_sum_eq_one C hQ_sum hφ Λ θ i
  have hsum2 := grad_dist_sum_eq_one C hQ_sum hφ Λ θ j
  have hexp1 := expected_coordGradEst_eq_pqcLossGrad C Q φ Λ ℓ θ i
  have hexp2 := expected_coordGradEst_eq_pqcLossGrad C Q φ Λ ℓ θ j
  have hstep : ∑ g₁, ∑ g₂, P₁ g₁ * P₂ g₂ * (gL ⬝ᵥ (M *ᵥ gradEstimator c i j
        (coordGradEst ℓ g₁.1.2 g₁.2) (coordGradEst ℓ g₂.1.2 g₂.2))) =
      gL i * c₁ + gL j * c₂ := by
    simp_rw [hlin, mul_add, Finset.sum_add_distrib]
    have ht1 : ∑ g₁, ∑ g₂, P₁ g₁ * P₂ g₂ * (coordGradEst ℓ g₁.1.2 g₁.2 * c₁) = gL i * c₁ := by
      simp_rw [show ∀ g₁ g₂, P₁ g₁ * P₂ g₂ * (coordGradEst ℓ g₁.1.2 g₁.2 * c₁) =
          (P₁ g₁ * coordGradEst ℓ g₁.1.2 g₁.2 * c₁) * P₂ g₂ from fun _ _ ↦ by ring,
        ← Finset.mul_sum]
      dsimp only [P₁, P₂]
      rw [hsum2]
      simp_rw [mul_one, ← Finset.sum_mul, hexp1]; rfl
    have ht2 : ∑ g₁, ∑ g₂, P₁ g₁ * P₂ g₂ * (coordGradEst ℓ g₂.1.2 g₂.2 * c₂) = gL j * c₂ := by
      simp_rw [show ∀ g₁ g₂, P₁ g₁ * P₂ g₂ * (coordGradEst ℓ g₂.1.2 g₂.2 * c₂) =
          P₁ g₁ * (P₂ g₂ * coordGradEst ℓ g₂.1.2 g₂.2 * c₂) from fun _ _ ↦ by ring,
        ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [P₁, P₂]
      rw [hexp2, hsum1, one_mul]
    rw [ht1, ht2]
  change ∑ g₁, ∑ g₂, P₁ g₁ * P₂ g₂ * (gL ⬝ᵥ (M *ᵥ _)) = _
  rw [hstep, ← hlin (gL i) (gL j)]
  have hup := (twoQnscd_updateVec_equiv hc hβ hij ω (gL i) (gL j)).2.1
  dsimp only [M]
  rw [hup, dotProduct_smul, smul_eq_mul, dotProduct_gradPairVec_embedVec gL hij,
    ← inv_matAbs_zTildeMat_mulVec_gradPairVec hc hβ gL hij ω]

end Helpers

/-! ### 4. Second-Moment Bound (`T₂`) and One-Step Conditional Descent -/

/-- **Step `T₂` second-moment bound (`SupplementMaterial_npj.tex:786-792`)**:
for `2 < c`, `β > c/(2(c-2))`, and any step size `η`, the expected squared step norm satisfies
`𝔼[(θ' - θ)ᵀ(θ' - θ)] ≤ (η² / (c - 1)²) α²`. -/
theorem step_t2_bound {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Q : χ × γ → ℝ} (hQ_nonneg : ∀ xy, 0 ≤ Q xy) (hQ_sum : ∑ xy, Q xy = 1)
    {φ : χ → (QubitIdx d → ℂ)} (hφ : ∀ x, ∑ k, ‖φ x k‖ ^ 2 = 1)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ) {β : ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (η : ℝ) (θ : Coord d L → ℝ) :
    let c := Fintype.card (Coord d L)
    ∑ s : StepSample d L χ γ,
        stepSampleProb C E Q φ Λ θ s *
          ((qnscdStep ℓ β η θ s - θ) ⬝ᵥ (qnscdStep ℓ β η θ s - θ)) ≤
      (η ^ 2 / ((c : ℝ) - 1) ^ 2) * twoQnscdAlphaSq C E Q φ Λ ℓ β := by
  intro c
  obtain ⟨B, hB⟩ := exists_loss_bound Q hQ_sum ℓ
  have hstep : ∀ {i j : Coord d L} (hij : i ≠ j) (ω : QFIMOutcome) (gi gj : ℝ),
      ((-(η • ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj))) ⬝ᵥ
        (-(η • ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj)))) ≤
        η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 * (‖(shiftedZSubmat c β ω)⁻¹‖ ^ 2 * (gi ^ 2 + gj ^ 2)) := by
    intro i j hij ω gi gj
    have hup := (twoQnscd_updateVec_equiv hc hβ hij ω gi gj).2.1
    rw [dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, hup, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      embedVec_dotProduct_embedVec (orderedPair_fst_ne_snd hij)]
    have hnorm := dotProduct_mulVec_le_l2_opNorm_sq (shiftedZSubmat c β ω)⁻¹
      (orderedGradVec i j gi gj)
    rw [orderedGradVec_dotProduct_self] at hnorm
    have hle := mul_le_mul_of_nonneg_left hnorm
      (mul_nonneg (sq_nonneg η) (sq_nonneg (((c : ℝ) - 1)⁻¹)))
    nlinarith [sq η, sq ((c : ℝ) - 1)⁻¹]
  rw [sum_stepSampleProb_mul]
  have hpair_le : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
      ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
        ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            ∑ g₁ : (χ × γ) × (γ × Fin 2), ∑ g₂ : (χ × γ) × (γ × Fin 2),
              (Q g₁.1 * gradOutcomeProb C θ Λ p.1.1 p.1.2 (φ g₁.1.1) g₁.2) *
                (Q g₂.1 * gradOutcomeProb C θ Λ p.2.1 p.2.2 (φ g₂.1.1) g₂.2) *
                ((qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) ⬝ᵥ
                  (qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) ≤
        ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
          (η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 * twoQnscdAlphaSq C E Q φ Λ ℓ β) := by
    intro p hp
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hinner1 : ∀ xs ω,
        ∑ g₁ : (χ × γ) × (γ × Fin 2), ∑ g₂ : (χ × γ) × (γ × Fin 2),
          (Q g₁.1 * gradOutcomeProb C θ Λ p.1.1 p.1.2 (φ g₁.1.1) g₁.2) *
            (Q g₂.1 * gradOutcomeProb C θ Λ p.2.1 p.2.2 (φ g₂.1.1) g₂.2) *
            ((qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) ⬝ᵥ
              (qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) ≤
          η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 * ‖(shiftedZSubmat c β ω)⁻¹‖ ^ 2 *
            stepGradPairSqMoment C Q φ Λ ℓ θ p.1 p.2 := fun xs ω ↦ by
      rw [stepGradPairSqMoment_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun g₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g₂ _ ↦ ?_
      have hp_nn : 0 ≤ (Q g₁.1 * gradOutcomeProb C θ Λ p.1.1 p.1.2 (φ g₁.1.1) g₁.2) *
          (Q g₂.1 * gradOutcomeProb C θ Λ p.2.1 p.2.2 (φ g₂.1.1) g₂.2) :=
        mul_nonneg (mul_nonneg (hQ_nonneg _) (gradOutcomeProb_nonneg C θ Λ p.1.1 p.1.2 _ _))
          (mul_nonneg (hQ_nonneg _) (gradOutcomeProb_nonneg C θ Λ p.2.1 p.2.2 _ _))
      rw [show qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ =
            -(η • ((matAbs (zBarMat c β p.1 p.2 ω))⁻¹ *ᵥ gradEstimator c p.1 p.2
              (coordGradEst ℓ g₁.1.2 g₁.2) (coordGradEst ℓ g₂.1.2 g₂.2))) by
          rw [qnscdStep_def]; abel]
      exact (mul_le_mul_of_nonneg_left
        (hstep hij ω (coordGradEst ℓ g₁.1.2 g₁.2) (coordGradEst ℓ g₂.1.2 g₂.2)) hp_nn).trans_eq
        (by ring)
    have hsum_xs :
        ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            ∑ g₁ : (χ × γ) × (γ × Fin 2), ∑ g₂ : (χ × γ) × (γ × Fin 2),
              (Q g₁.1 * gradOutcomeProb C θ Λ p.1.1 p.1.2 (φ g₁.1.1) g₁.2) *
                (Q g₂.1 * gradOutcomeProb C θ Λ p.2.1 p.2.2 (φ g₂.1.1) g₂.2) *
                ((qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) ⬝ᵥ
                  (qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) ≤
          η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 *
            (stepInvZSqMoment C E β θ p.1 p.2 * stepGradPairSqMoment C Q φ Λ ℓ θ p.1 p.2) := by
      refine (Finset.sum_le_sum fun xs _ ↦ Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (hinner1 xs ω) (qfimSampleProb_nonneg C θ E _ _ xs ω)).trans_eq ?_
      dsimp only [c]
      rw [stepInvZSqMoment_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    have h2c : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_left (hsum_xs.trans (mul_le_mul_of_nonneg_left
      (stepMomentPair_le_twoQnscdAlphaSq hc C E hQ_nonneg hQ_sum hφ Λ hB hβ θ hij) (by positivity)))
      (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
  exact (Finset.sum_le_sum hpair_le).trans_eq (by
    rw [← Finset.sum_mul, sum_offDiag_inv_card_eq_one (by omega), one_mul, div_eq_mul_inv,
      inv_pow])

/-- **One-step conditional expectation descent (`SupplementMaterial_npj.tex:811-812`)**:
for any `θ ∈ Ω` under `IsPairwiseSmoothOn Ω` and `SatisfiesRegQGIOn Ω`, with `η = β / Ls₂` and
`β > c / (2 * (c - 2))`,
`𝔼[L(θ') - L(θ*) | θ] ≤ (1 - 4 μ̄ β / (c (c - 1) Ls₂)) (L(θ) - L(θ*)) + α² β² / (2 (c - 1)² Ls₂)`.
-/
theorem one_step_qnscd_descent {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Q : χ × γ → ℝ} (hQ_nonneg : ∀ xy, 0 ≤ Q xy) (hQ_sum : ∑ xy, Q xy = 1)
    {φ : χ → (QubitIdx d → ℂ)} (hφ : ∀ x, ∑ k, ‖φ x k‖ ^ 2 = 1)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    {Ω : Set (Coord d L → ℝ)} {Ls₂ β μBar : ℝ} {θStar : Coord d L → ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (hSmooth : IsPairwiseSmoothOn Ω Ls₂ (pqcLoss C Q φ Λ ℓ) (pqcLossGrad C Q φ Λ ℓ))
    (hQGI : SatisfiesRegQGIOn Ω (pqcEqfi C E) β μBar θStar
      (pqcLoss C Q φ Λ ℓ) (pqcLossGrad C Q φ Λ ℓ))
    {θ : Coord d L → ℝ} (hθ : θ ∈ Ω) :
    let c := Fintype.card (Coord d L)
    let η := β / Ls₂
    ∑ s : StepSample d L χ γ,
        stepSampleProb C E Q φ Λ θ s *
          (pqcLoss C Q φ Λ ℓ (qnscdStep ℓ β η θ s) - pqcLoss C Q φ Λ ℓ θStar) ≤
      (1 - 4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)) *
          (pqcLoss C Q φ Λ ℓ θ - pqcLoss C Q φ Λ ℓ θStar) +
        twoQnscdAlphaSq C E Q φ Λ ℓ β * β ^ 2 / (2 * ((c : ℝ) - 1) ^ 2 * Ls₂) := by
  intro c η
  obtain ⟨hLs, hup⟩ := (isPairwiseSmoothOn_iff _ _ _ _).mp hSmooth
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  have hη_pos : 0 < η := div_pos hβ_pos hLs
  let gL := pqcLossGrad C Q φ Λ ℓ θ
  let Lfn := pqcLoss C Q φ Λ ℓ
  have hsample : ∀ (i j : Coord d L) (hij : i ≠ j) xs ω g₁ g₂,
      let s : StepSample d L χ γ := (i, j, xs, ω, g₁, g₂)
      Lfn (qnscdStep ℓ β η θ s) - Lfn θStar ≤
        (Lfn θ - Lfn θStar) + gL ⬝ᵥ (qnscdStep ℓ β η θ s - θ) +
          (Ls₂ / 2) * ((qnscdStep ℓ β η θ s - θ) ⬝ᵥ (qnscdStep ℓ β η θ s - θ)) := by
    intro i j hij xs ω g₁ g₂ s
    let gi := coordGradEst ℓ g₁.1.2 g₁.2
    let gj := coordGradEst ℓ g₂.1.2 g₂.2
    let k₁ := (orderedPair i j).1
    let k₂ := (orderedPair i j).2
    let w : Fin 2 → ℝ := (shiftedZSubmat c β ω)⁻¹ *ᵥ orderedGradVec i j gi gj
    have hup_s := (twoQnscd_updateVec_equiv hc hβ hij ω gi gj).2.1
    have hstep_vec : qnscdStep ℓ β η θ s - θ =
        (-(η * ((c : ℝ) - 1)⁻¹ * w 0)) • Pi.single k₁ 1 +
          (-(η * ((c : ℝ) - 1)⁻¹ * w 1)) • Pi.single k₂ 1 := by
      rw [show qnscdStep ℓ β η θ s - θ =
            -(η • ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj)) by
          rw [qnscdStep_def]; abel, hup_s, embedVec_eq_add_smul]
      ext k; simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hsm := hup k₁ k₂ θ hθ (-(η * ((c : ℝ) - 1)⁻¹ * w 0)) (-(η * ((c : ℝ) - 1)⁻¹ * w 1))
    dsimp only at hsm
    rw [← hstep_vec, show θ + (qnscdStep ℓ β η θ s - θ) = qnscdStep ℓ β η θ s by abel] at hsm
    linarith
  have hsum_le :
      ∑ s : StepSample d L χ γ,
          stepSampleProb C E Q φ Λ θ s * (Lfn (qnscdStep ℓ β η θ s) - Lfn θStar) ≤
      ∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s *
        ((Lfn θ - Lfn θStar) + gL ⬝ᵥ (qnscdStep ℓ β η θ s - θ) +
          (Ls₂ / 2) * ((qnscdStep ℓ β η θ s - θ) ⬝ᵥ (qnscdStep ℓ β η θ s - θ))) := by
    rw [sum_stepSampleProb_mul, sum_stepSampleProb_mul]
    refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun xs _ ↦ Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun g₁ _ ↦ Finset.sum_le_sum fun g₂ _ ↦ mul_le_mul_of_nonneg_left
          (hsample p.1 p.2 (Finset.mem_offDiag.mp hp).2.2 xs ω g₁ g₂)
          (mul_nonneg (mul_nonneg (hQ_nonneg _) (gradOutcomeProb_nonneg C θ Λ p.1.1 p.1.2 _ _))
            (mul_nonneg (hQ_nonneg _) (gradOutcomeProb_nonneg C θ Λ p.2.1 p.2.2 _ _))))
        (qfimSampleProb_nonneg C θ E _ _ xs ω)) (by positivity)
  have hsplit_rhs :
      ∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s *
        ((Lfn θ - Lfn θStar) + gL ⬝ᵥ (qnscdStep ℓ β η θ s - θ) +
          (Ls₂ / 2) * ((qnscdStep ℓ β η θ s - θ) ⬝ᵥ (qnscdStep ℓ β η θ s - θ))) =
      (Lfn θ - Lfn θStar) +
        (∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s *
          (gL ⬝ᵥ (qnscdStep ℓ β η θ s - θ))) +
        (Ls₂ / 2) * (∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s *
          ((qnscdStep ℓ β η θ s - θ) ⬝ᵥ (qnscdStep ℓ β η θ s - θ))) := by
    have hconst : ∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s * (Lfn θ - Lfn θStar) =
        Lfn θ - Lfn θStar := by
      rw [← Finset.sum_mul, sum_stepSampleProb_eq_one (by omega) C E hQ_sum hφ Λ θ, one_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, hconst, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have ht1_eq :
      ∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s * (gL ⬝ᵥ (qnscdStep ℓ β η θ s - θ)) =
      -(η * ((c : ℝ) - 1)⁻¹) *
        ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
          ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
            ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
              qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
                (gradPairVec gL p.1 p.2 ⬝ᵥ
                  (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                    gradPairVec gL p.1 p.2) := by
    rw [sum_stepSampleProb_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hinner : ∀ xs ω,
        ∑ g₁ : (χ × γ) × (γ × Fin 2), ∑ g₂ : (χ × γ) × (γ × Fin 2),
          (Q g₁.1 * gradOutcomeProb C θ Λ p.1.1 p.1.2 (φ g₁.1.1) g₁.2) *
            (Q g₂.1 * gradOutcomeProb C θ Λ p.2.1 p.2.2 (φ g₂.1.1) g₂.2) *
            (gL ⬝ᵥ (qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) =
          -(η * ((c : ℝ) - 1)⁻¹) *
            (gradPairVec gL p.1 p.2 ⬝ᵥ
              (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                gradPairVec gL p.1 p.2) := fun xs ω ↦ by
      have hsub_dot : ∀ g₁ g₂ : (χ × γ) × (γ × Fin 2),
          gL ⬝ᵥ (qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) =
            (-η) * (gL ⬝ᵥ ((matAbs (zBarMat c β p.1 p.2 ω))⁻¹ *ᵥ gradEstimator c p.1 p.2
              (coordGradEst ℓ g₁.1.2 g₁.2) (coordGradEst ℓ g₂.1.2 g₂.2))) := fun g₁ g₂ ↦ by
        rw [show qnscdStep ℓ β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ =
              -(η • ((matAbs (zBarMat c β p.1 p.2 ω))⁻¹ *ᵥ gradEstimator c p.1 p.2
                (coordGradEst ℓ g₁.1.2 g₁.2) (coordGradEst ℓ g₂.1.2 g₂.2))) by
            rw [qnscdStep_def]; abel, dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
      simp_rw [hsub_dot, show ∀ a b, a * (-η * b) = (-η) * (a * b) from fun _ _ ↦ by ring,
        ← Finset.mul_sum]
      rw [t1_inner_pair_eq hc C Q hQ_sum hφ Λ ℓ hβ θ hij ω]; ring
    simp_rw [hinner, show ∀ a b : ℝ, a * (-(η * ((c : ℝ) - 1)⁻¹) * b) =
        -(η * ((c : ℝ) - 1)⁻¹) * (a * b) from fun _ _ ↦ by ring, ← Finset.mul_sum]
    ring
  have ht1_lb :
      (4 * μBar / (c : ℝ)) * (Lfn θ - Lfn θStar) ≤
        ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
          ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
            ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
              qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
                (gradPairVec gL p.1 p.2 ⬝ᵥ
                  (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                    gradPairVec gL p.1 p.2) := by
    have hstep_a : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        gradPairVec gL p.1 p.2 ⬝ᵥ (expectedShiftedZ C E β θ p.1 p.2)⁻¹ *ᵥ gradPairVec gL p.1 p.2 ≤
          ∑ xs, ∑ ω, qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            (gradPairVec gL p.1 p.2 ⬝ᵥ
              (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                gradPairVec gL p.1 p.2) := fun p hp ↦ by
      have hq := quad_inv_expectedShiftedZ_le hc C E hβ θ (Finset.mem_offDiag.mp hp).2.2
        (gradPairVec gL p.1 p.2)
      dsimp only at hq; rwa [dotProduct_sum_smul_mulVec] at hq
    have hsum_cd_a := (regEqfiMetric_quad_le_sum_offDiag_inv_expectedShiftedZ hc C E hβ θ gL).trans
      (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hstep_a p hp) (by positivity))
    have hqgi := (satisfiesRegQGIOn_iff _ _ _ _ _ _ _).mp hQGI θ hθ
    have he := mul_le_mul_of_nonneg_left hqgi (by positivity : 0 ≤ 4 / (c : ℝ))
    have hlhs_eq : (4 / (c : ℝ)) * (μBar * (Lfn θ - Lfn θStar)) =
        (4 * μBar / (c : ℝ)) * (Lfn θ - Lfn θStar) := by ring
    have hrhs_eq : (4 / (c : ℝ)) *
        ((1 / 2 : ℝ) * (gL ⬝ᵥ (regEqfiMetric (pqcEqfi C E) β θ)⁻¹.mulVec gL)) =
        (2 / (c : ℝ)) * (gL ⬝ᵥ (regEqfiMetric (pqcEqfi C E) β θ)⁻¹ *ᵥ gL) := by ring
    rw [hlhs_eq, hrhs_eq] at he
    exact he.trans hsum_cd_a
  have ht1_ub :
      ∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s * (gL ⬝ᵥ (qnscdStep ℓ β η θ s - θ)) ≤
        -(4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)) * (Lfn θ - Lfn θStar) := by
    rw [ht1_eq]
    have hmul := mul_le_mul_of_nonneg_left ht1_lb (mul_nonneg hη_pos.le (inv_nonneg.mpr hc1.le))
    have hrhs_simp : -(η * ((c : ℝ) - 1)⁻¹) * ((4 * μBar / (c : ℝ)) * (Lfn θ - Lfn θStar)) =
        -(4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)) * (Lfn θ - Lfn θStar) := by
      dsimp only [η]; field_simp [hc0.ne', hc1.ne', hLs.ne']
    linarith [hmul, hrhs_simp]
  have ht2_ub :
      (Ls₂ / 2) * ∑ s : StepSample d L χ γ, stepSampleProb C E Q φ Λ θ s *
          ((qnscdStep ℓ β η θ s - θ) ⬝ᵥ (qnscdStep ℓ β η θ s - θ)) ≤
        twoQnscdAlphaSq C E Q φ Λ ℓ β * β ^ 2 / (2 * ((c : ℝ) - 1) ^ 2 * Ls₂) := by
    have hmul := mul_le_mul_of_nonneg_left (step_t2_bound hc C E hQ_nonneg hQ_sum hφ Λ ℓ hβ η θ)
      (by positivity : 0 ≤ Ls₂ / 2)
    exact hmul.trans_eq (by dsimp only [c, η]; field_simp [hc1.ne', hLs.ne'])
  rw [hsplit_rhs] at hsum_le
  linarith [hsum_le, ht1_ub, ht2_ub]

/-! ### 5. Basin Contraction and Main Convergence Theorems (Theorem 3) -/

/-- **Basin automatic contraction bound**: on any domain `Ω` satisfying `IsPairwiseSmoothOn Ω` and
`SatisfiesRegQGIOn Ω`, either `L` is constant (`= L θStar`) throughout `Ω` or
`4 μ̄ β ≤ c Ls₂`, so `4 μ̄ β / (c (c - 1) Ls₂) ≤ (c - 1)⁻¹ ≤ 1 / 2` and
`4 μ̄ β / (c² Ls₂) ≤ c⁻¹ < 1 / 2`. -/
theorem basin_contraction_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : Set (κ → ℝ)} {F : (κ → ℝ) → Matrix κ κ ℝ} {Ls₂ β μBar : ℝ} {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hc : 2 < Fintype.card κ) (hβ : 0 < β) (hPSD : ∀ θ, (F θ).PosSemidef)
    (hmin : ∀ θ, L θStar ≤ L θ)
    (hSmooth : IsPairwiseSmoothOn Ω Ls₂ L gradL)
    (hQGI : SatisfiesRegQGIOn Ω F β μBar θStar L gradL) :
    (∀ θ ∈ Ω, L θ = L θStar) ∨
      (4 * μBar * β ≤ (Fintype.card κ : ℝ) * Ls₂ ∧
        4 * μBar * β / ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) * Ls₂) ≤
          ((Fintype.card κ : ℝ) - 1)⁻¹ ∧
        4 * μBar * β / ((Fintype.card κ : ℝ) ^ 2 * Ls₂) ≤ (Fintype.card κ : ℝ)⁻¹) := by
  by_cases hconst : ∀ θ ∈ Ω, L θ = L θStar
  · exact Or.inl hconst
  · right
    push Not at hconst
    obtain ⟨θ, hθ, hne⟩ := hconst
    have hpos : 0 < L θ - L θStar := sub_pos.mpr (lt_of_le_of_ne (hmin θ) (Ne.symm hne))
    obtain ⟨hLs, hup⟩ := (isPairwiseSmoothOn_iff _ _ _ _).mp hSmooth
    have hc0 : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card κ)
    have hc1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
      have h2 : (2 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hc
      linarith
    have hpl : 2 * β * μBar * (L θ - L θStar) ≤ (1 / 2 : ℝ) * (gradL θ ⬝ᵥ gradL θ) := by
      have h1 := mul_le_mul_of_nonneg_left ((satisfiesRegQGIOn_iff _ _ _ _ _ _ _).mp hQGI θ hθ)
        (by positivity : 0 ≤ 2 * β)
      have h2 := mul_le_mul_of_nonneg_left
        (dotProduct_inv_regEqfiMetric_le (by omega) hβ hPSD θ (gradL θ)) (by positivity : 0 ≤ β)
      have hcancel : β * ((2 * β)⁻¹ * (gradL θ ⬝ᵥ gradL θ)) =
          (1 / 2 : ℝ) * (gradL θ ⬝ᵥ gradL θ) := by field_simp [hβ.ne']
      linarith [h1, h2, hcancel]
    have hgrad : gradL θ ⬝ᵥ gradL θ ≤ (Fintype.card κ : ℝ) * Ls₂ * (L θ - L θStar) := by
      have hpair : ∀ i j : κ, i ≠ j →
          (gradL θ i) ^ 2 + (gradL θ j) ^ 2 ≤ 2 * Ls₂ * (L θ - L θStar) := fun i j hij ↦ by
        set αi := -(gradL θ i) / Ls₂
        set αj := -(gradL θ j) / Ls₂
        set d : κ → ℝ := αi • Pi.single i 1 + αj • Pi.single j 1
        have hstep := hup i j θ hθ αi αj
        change L (θ + d) ≤ L θ + gradL θ ⬝ᵥ d + (Ls₂ / 2) * (d ⬝ᵥ d) at hstep
        have hdot : gradL θ ⬝ᵥ d = αi * gradL θ i + αj * gradL θ j := by
          simp [d, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single]
        have hnorm : d ⬝ᵥ d = αi ^ 2 + αj ^ 2 := by
          simp [d, dotProduct_add, dotProduct_smul, smul_eq_mul,
            dotProduct_single, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, sq]
        rw [hdot, hnorm] at hstep
        have hsimp : αi * gradL θ i + αj * gradL θ j + Ls₂ / 2 * (αi ^ 2 + αj ^ 2) =
            -(((gradL θ i) ^ 2 + (gradL θ j) ^ 2) / (2 * Ls₂)) := by
          simp only [αi, αj]; field_simp [hLs.ne']; ring
        have hdiff : ((gradL θ i) ^ 2 + (gradL θ j) ^ 2) / (2 * Ls₂) ≤ L θ - L θStar := by
          linarith [hstep, hmin (θ + d), hsimp]
        exact (div_le_iff₀' (by positivity)).mp hdiff
      have hsum := Finset.sum_le_sum fun p (hp : p ∈ (Finset.univ : Finset κ).offDiag) ↦
        hpair p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      have h1 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, (gradL θ p.1) ^ 2 =
          ((Fintype.card κ : ℝ) - 1) * (gradL θ ⬝ᵥ gradL θ) := by
        rw [sum_offDiag_eq_sum_erase (fun i _ ↦ (gradL θ i) ^ 2)]
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ Fintype.card κ),
          Nat.cast_one]
        simp only [dotProduct, sq]
      have h2 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, (gradL θ p.2) ^ 2 =
          ((Fintype.card κ : ℝ) - 1) * (gradL θ ⬝ᵥ gradL θ) := by
        rw [← h1]
        exact Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
            exact hp.symm)
          (fun _ _ _ _ hpq ↦ Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
          (fun q hq ↦ ⟨(q.2, q.1), by
            simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢
            exact hq.symm, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [Finset.sum_add_distrib, h1, h2, Finset.sum_const, nsmul_eq_mul,
        offDiag_card_cast (by omega : 1 ≤ Fintype.card κ)] at hsum
      nlinarith
    have hmain : 4 * μBar * β ≤ (Fintype.card κ : ℝ) * Ls₂ :=
      le_of_mul_le_mul_right (by linarith : (4 * μBar * β) * (L θ - L θStar) ≤
        ((Fintype.card κ : ℝ) * Ls₂) * (L θ - L θStar)) hpos
    refine ⟨hmain, (div_le_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩
    · exact hmain.trans_eq (by field_simp [hc1.ne'])
    · exact hmain.trans_eq (by field_simp [hc0.ne'])

/-- **Basin-restricted Theorem 3 (`thm:2QNCDconv`)**: convergence of Algorithm 1 (2-QNSCD) on any
trajectory-invariant basin `Ω` satisfying Assumptions 1 and 2 (`IsPairwiseSmoothOn Ω`,
`SatisfiesRegQGIOn Ω`). Gives both the finite-iteration exponential bound (Eq.
`eq:2QNCDconvergence_rate`) and the asymptotic `limsup` neighborhood bound. -/
theorem twoQnscd_convergence_on {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Q : χ × γ → ℝ} (hQ_nonneg : ∀ xy, 0 ≤ Q xy) (hQ_sum : ∑ xy, Q xy = 1)
    {φ : χ → (QubitIdx d → ℂ)} (hφ : ∀ x, ∑ k, ‖φ x k‖ ^ 2 = 1)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    {Ω : Set (Coord d L → ℝ)} {Ls₂ β μBar : ℝ} {θStar θ₀ : Coord d L → ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (hμ : 0 < μBar)
    (hmin : ∀ θ, pqcLoss C Q φ Λ ℓ θStar ≤ pqcLoss C Q φ Λ ℓ θ)
    (hSmooth : IsPairwiseSmoothOn Ω Ls₂ (pqcLoss C Q φ Λ ℓ) (pqcLossGrad C Q φ Λ ℓ))
    (hQGI : SatisfiesRegQGIOn Ω (pqcEqfi C E) β μBar θStar
      (pqcLoss C Q φ Λ ℓ) (pqcLossGrad C Q φ Λ ℓ))
    (hΩ : ∀ (t : ℕ) (path : Fin t → StepSample d L χ γ),
      0 < qnscdPathProb C E Q φ Λ ℓ β (β / Ls₂) θ₀ path →
      qnscdPathState ℓ β (β / Ls₂) θ₀ path ∈ Ω) :
    let c := Fintype.card (Coord d L)
    let αSq := twoQnscdAlphaSq C E Q φ Λ ℓ β
    let Lfn := pqcLoss C Q φ Λ ℓ
    let η := β / Ls₂
    (∀ t : ℕ,
      qnscdExpectation C E Q φ Λ ℓ β η θ₀ t (fun θ ↦ Lfn θ - Lfn θStar) ≤
        (1 - 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)) ^ t * (Lfn θ₀ - Lfn θStar) +
          αSq * β / (4 * μBar)) ∧
    Filter.limsup
      (fun t : ℕ ↦ qnscdExpectation C E Q φ Λ ℓ β η θ₀ t (fun θ ↦ Lfn θ - Lfn θStar))
      Filter.atTop ≤ αSq * β / (4 * μBar) := by
  intro c αSq Lfn η
  obtain ⟨B, hB⟩ := exists_loss_bound Q hQ_sum ℓ
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  have hLs : 0 < Ls₂ := ((isPairwiseSmoothOn_iff _ _ _ _).mp hSmooth).1
  have hα_nonneg : 0 ≤ αSq :=
    (twoQnscdAlphaSq_nonneg_and_le hc C E hQ_nonneg hQ_sum hφ Λ hB hβ).1
  have hΔ_nonneg : 0 ≤ αSq * β / (4 * μBar) := by positivity
  have hθ₀ : θ₀ ∈ Ω := by
    have hp0 : 0 < qnscdPathProb C E Q φ Λ ℓ β η θ₀ Fin.elim0 := by
      rw [qnscdPathProb_zero]; exact zero_lt_one
    have hs0 := hΩ 0 Fin.elim0 hp0
    rwa [qnscdPathState_zero] at hs0
  let u : ℕ → ℝ := fun t ↦ qnscdExpectation C E Q φ Λ ℓ β η θ₀ t (fun θ ↦ Lfn θ - Lfn θStar)
  rcases basin_contraction_le hc hβ_pos (pqcEqfi_posSemidef C E) hmin hSmooth hQGI with
      hconst | ⟨_, hr_le1, _⟩
  · have hu_zero : ∀ t : ℕ, u t = 0 := fun t ↦ by
      dsimp only [u]
      rw [qnscdExpectation_def]
      refine Finset.sum_eq_zero fun path _ ↦ ?_
      have hnn := qnscdPathProb_nonneg C E hQ_nonneg φ Λ ℓ β η θ₀ path
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, zero_mul]
      · have hcp := hconst _ (hΩ t path hpos)
        dsimp only [Lfn, η] at hcp ⊢
        rw [hcp, sub_self, mul_zero]
    have h0_diff : Lfn θ₀ - Lfn θStar = 0 := sub_eq_zero.mpr (hconst θ₀ hθ₀)
    refine ⟨fun t ↦ ?_, ?_⟩
    · change u t ≤ _; rw [hu_zero t, h0_diff, mul_zero, zero_add]; exact hΔ_nonneg
    · change Filter.limsup u Filter.atTop ≤ _
      rw [show u = fun _ ↦ (0 : ℝ) from funext hu_zero]
      exact tendsto_const_nhds.limsup_eq.le.trans hΔ_nonneg
  · let r : ℝ := 4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)
    let r' : ℝ := 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)
    let b : ℝ := αSq * β ^ 2 / (2 * ((c : ℝ) - 1) ^ 2 * Ls₂)
    have hr0 : 0 < r := by positivity
    have hr'0 : 0 < r' := by positivity
    have hc_ge3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 3 ≤ c)
    have hr1 : r ≤ 1 := hr_le1.trans ((inv_le_one₀ hc1).mpr (by linarith))
    have hr'_le_r : r' ≤ r :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hb0 : 0 ≤ b := by positivity
    have hstep : ∀ t : ℕ, u (t + 1) ≤ (1 - r) * u t + b := fun t ↦ by
      dsimp only [u]; rw [qnscdExpectation_succ]
      have hmono := qnscdExpectation_mono_on C E hQ_nonneg φ Λ ℓ β η θ₀ t
        (f := fun θ ↦ ∑ s : StepSample d L χ γ,
          stepSampleProb C E Q φ Λ θ s * (Lfn (qnscdStep ℓ β η θ s) - Lfn θStar))
        (g := fun θ ↦ (1 - r) * (Lfn θ - Lfn θStar) + b)
        fun path hp ↦ one_step_qnscd_descent hc C E hQ_nonneg hQ_sum hφ Λ ℓ hβ hSmooth hQGI
          (hΩ t path hp)
      rwa [qnscdExpectation_add, qnscdExpectation_const_mul,
        qnscdExpectation_const (by omega) C E hQ_sum hφ Λ] at hmono
    have hrec : ∀ t : ℕ, u t ≤ (1 - r) ^ t * (Lfn θ₀ - Lfn θStar) + b / r := fun t ↦ by
      have h := geometric_recurrence_le hr0 hr1 hb0 hstep t
      have hu0 : u 0 = Lfn θ₀ - Lfn θStar := by simp [u]
      rwa [hu0] at h
    have hbr : b / r ≤ αSq * β / (4 * μBar) := by
      have heq : b / r = ((c : ℝ) / (2 * ((c : ℝ) - 1))) * (αSq * β / (4 * μBar)) := by
        dsimp only [b, r]; field_simp [hc0.ne', hc1.ne', hLs.ne', hβ_pos.ne', hμ.ne']
      rw [heq]
      exact mul_le_of_le_one_left hΔ_nonneg ((div_le_one (by positivity)).mpr (by linarith))
    have h1r_le : 1 - r ≤ 1 - r' := sub_le_sub_left hr'_le_r 1
    have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hbound : ∀ t : ℕ,
        u t ≤ (1 - r') ^ t * (Lfn θ₀ - Lfn θStar) + αSq * β / (4 * μBar) := fun t ↦
      (hrec t).trans (add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h1r_nn h1r_le t) (sub_nonneg.mpr (hmin θ₀))) hbr)
    have hu_nn : ∀ t : ℕ, 0 ≤ u t := fun t ↦ by
      have h := qnscdExpectation_mono C E hQ_nonneg φ Λ ℓ β η θ₀ t
        (f := fun _ ↦ (0 : ℝ)) (g := fun θ ↦ Lfn θ - Lfn θStar)
        (fun θ ↦ sub_nonneg.mpr (hmin θ))
      rwa [qnscdExpectation_const (by omega) C E hQ_sum hφ Λ] at h
    exact ⟨hbound, limsup_le_of_geometric_bound (h1r_nn.trans h1r_le) (sub_lt_self 1 hr'0) hu_nn
      hbound⟩

/-- **Theorem 3 (`thm:2QNCDconv`, `ArticleFile_npj.tex:4277-4294`)**: global convergence of
Algorithm 1 (2-QNSCD) under pairwise `L₂`-smoothness (`IsPairwiseSmooth`, Assumption 1) and
regularized QGI (`SatisfiesRegQGI`, Assumption 2) with fixed step size `η = β / Ls₂`, `c > 2`,
and `β > c / (2 * (c - 2))` (Remark 2). -/
theorem twoQnscd_convergence {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Q : χ × γ → ℝ} (hQ_nonneg : ∀ xy, 0 ≤ Q xy) (hQ_sum : ∑ xy, Q xy = 1)
    {φ : χ → (QubitIdx d → ℂ)} (hφ : ∀ x, ∑ k, ‖φ x k‖ ^ 2 = 1)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    {Ls₂ β μBar : ℝ} {θStar θ₀ : Coord d L → ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (hμ : 0 < μBar)
    (hmin : ∀ θ, pqcLoss C Q φ Λ ℓ θStar ≤ pqcLoss C Q φ Λ ℓ θ)
    (hSmooth : IsPairwiseSmooth Ls₂ (pqcLoss C Q φ Λ ℓ) (pqcLossGrad C Q φ Λ ℓ))
    (hQGI : SatisfiesRegQGI (pqcEqfi C E) β μBar θStar
      (pqcLoss C Q φ Λ ℓ) (pqcLossGrad C Q φ Λ ℓ)) :
    let c := Fintype.card (Coord d L)
    let αSq := twoQnscdAlphaSq C E Q φ Λ ℓ β
    let Lfn := pqcLoss C Q φ Λ ℓ
    let η := β / Ls₂
    (∀ t : ℕ,
      qnscdExpectation C E Q φ Λ ℓ β η θ₀ t (fun θ ↦ Lfn θ - Lfn θStar) ≤
        (1 - 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)) ^ t * (Lfn θ₀ - Lfn θStar) +
          αSq * β / (4 * μBar)) ∧
    Filter.limsup
      (fun t : ℕ ↦ qnscdExpectation C E Q φ Λ ℓ β η θ₀ t (fun θ ↦ Lfn θ - Lfn θStar))
      Filter.atTop ≤ αSq * β / (4 * μBar) :=
  twoQnscd_convergence_on hc C E hQ_nonneg hQ_sum hφ Λ ℓ hβ hμ hmin
    ((isPairwiseSmoothOn_univ_iff _ _ _).mpr hSmooth)
    ((satisfiesRegQGIOn_univ_iff _ _ _ _ _ _).mpr hQGI)
    (fun _ _ _ ↦ Set.mem_univ _)

end Papers.arxiv_2407_13858
