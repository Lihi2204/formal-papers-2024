module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.SparseEmbeddings.Antiferro

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Neutral-Atom Rydberg Penalty Chain for Antiferromagnetic Embedding (`lem:penalty-chain`)

Formalizes the 1D neutral-atom Rydberg penalty Hamiltonian (`appendix.tex:1557-1595`,
`\label{lem:penalty-chain}`) for `N > 1` (`n = N - 1` atoms at spacing `r > 0`) and gives the full
repaired proof of exact `N`-fold ground-state degeneracy on `antiferroCode N` with spectral gap
`≥ (247 / 256) * (C6 / r^6)`.

## Main declarations

- `Papers.arxiv_2401_08550.chainAtomPos`, `rydbergChainPenalty`, `paperDetuning`,
  `repairedDetuning`, `repairedDetuning_eq_doubleSum`, `rydbergChainUnitGroundEnergy`.
- `Papers.arxiv_2401_08550.isHermitian_rydbergChainPenalty`,
  `hasMaxPauliWeight_rydbergChainPenalty`, `rydbergChainPenalty_eq_queraForm`.
- `Papers.arxiv_2401_08550.rydbergChainEnergy`, `rydbergChainPenalty_apply`,
  `rydbergChainPenalty_mulVec_single`, `penaltyChain_groundSpace_eq_antiferro`,
  `paperDetuning_n3_not_degenerate`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`, `appendix.tex:1557-1595` (`\label{lem:penalty-chain}`,
`\label{eqn:chain-penalty}`, `\label{eqn:detuning-chain}`).

## Formalization notes

In `appendix.tex:1567` (`eqn:detuning-chain`), the detuning formula for 1-based even `j` swaps the
two upper limits and omits `+1` on the odd-distance limit (and `appendix.tex:1566` omits `m=1` on
the second sum), causing `paperDetuning C6 r 2 1 = 0` at `N = 3`
(`paperDetuning_n3_not_degenerate`). `repairedDetuning` fixes this for all `N > 1`
(`penaltyChain_groundSpace_eq_antiferro`).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Rydberg Chain Positions, Penalty Hamiltonian, and Detuning Formulas -/

/-- Position vector `r_j = (0, j * r)` of atom `j : Fin n` on a 1D chain of spacing `r`. -/
def chainAtomPos {n : ℕ} (r : ℝ) (j : Fin n) : ℝ × ℝ := (0, (j.1 : ℝ) * r)

theorem chainAtomPos_def {n : ℕ} (r : ℝ) (j : Fin n) :
    chainAtomPos r j = (0, (j.1 : ℝ) * r) := by unfold chainAtomPos; rfl

theorem norm_chainAtomPos_sub {n : ℕ} {r : ℝ} (hr : 0 < r) {j k : Fin n} (hjk : j < k) :
    ‖chainAtomPos r j - chainAtomPos r k‖ = ((k.1 - j.1 : ℕ) : ℝ) * r := by
  rw [chainAtomPos_def, chainAtomPos_def, Prod.norm_def]
  have h1 : ((0, (j.1 : ℝ) * r) - (0, (k.1 : ℝ) * r) : ℝ × ℝ) =
      (0, ((j.1 : ℝ) - (k.1 : ℝ)) * r) := by ext <;> simp; ring
  rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_mul, abs_of_pos hr]
  have hlt : (j.1 : ℝ) < k.1 := by exact_mod_cast hjk
  rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, Nat.cast_sub (Fin.le_of_lt hjk),
    max_eq_right (mul_nonneg (by linarith) hr.le)]

/-- Neutral-atom Rydberg penalty Hamiltonian (`eqn:chain-penalty`, `appendix.tex:1561`):
`H_pen = ∑_{j < k} (C6 / ‖r_j - r_k‖^6) n̂_j n̂_k - ∑_j Δ_j n̂_j`. -/
def rydbergChainPenalty {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) : QubitOp n :=
  (∑ j : Fin n, ∑ k : Fin n, if j < k then
    ((C6 / ‖chainAtomPos r j - chainAtomPos r k‖ ^ 6 : ℝ) : ℂ) •
      (numberOpAt j * numberOpAt k) else 0) -
  ∑ j : Fin n, (Δ j : ℂ) • numberOpAt j

theorem rydbergChainPenalty_def {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) :
    rydbergChainPenalty C6 r Δ =
      (∑ j : Fin n, ∑ k : Fin n, if j < k then
        ((C6 / ‖chainAtomPos r j - chainAtomPos r k‖ ^ 6 : ℝ) : ℂ) •
          (numberOpAt j * numberOpAt k) else 0) -
      ∑ j : Fin n, (Δ j : ℂ) • numberOpAt j := by unfold rydbergChainPenalty; rfl

/-- Literal detuning formula from `eqn:detuning-chain` (`appendix.tex:1565-1568`), expressed in
0-based `Fin n` (`j₁ = j.1 + 1` in 1-based indexing). -/
def paperDetuning (C6 r : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  if j.1 % 2 = 0 then
    (C6 / r ^ 6) *
      ((∑ m ∈ Finset.Icc 1 ((n - j.1) / 2), 1 / ((2 * m - 1 : ℕ) : ℝ) ^ 6) +
        (∑ m ∈ Finset.Icc 1 ((j.1 + 1) / 2), 1 / ((2 * m : ℕ) : ℝ) ^ 6))
  else
    (C6 / r ^ 6) *
      ((∑ m ∈ Finset.Icc 1 ((n - (j.1 + 1)) / 2), 1 / ((2 * m - 1 : ℕ) : ℝ) ^ 6) +
        (∑ m ∈ Finset.Icc 1 (j.1 / 2), 1 / ((2 * m : ℕ) : ℝ) ^ 6))

theorem paperDetuning_def (C6 r : ℝ) (n : ℕ) (j : Fin n) :
    paperDetuning C6 r n j =
      if j.1 % 2 = 0 then
        (C6 / r ^ 6) *
          ((∑ m ∈ Finset.Icc 1 ((n - j.1) / 2), 1 / ((2 * m - 1 : ℕ) : ℝ) ^ 6) +
            (∑ m ∈ Finset.Icc 1 ((j.1 + 1) / 2), 1 / ((2 * m : ℕ) : ℝ) ^ 6))
      else
        (C6 / r ^ 6) *
          ((∑ m ∈ Finset.Icc 1 ((n - (j.1 + 1)) / 2), 1 / ((2 * m - 1 : ℕ) : ℝ) ^ 6) +
            (∑ m ∈ Finset.Icc 1 (j.1 / 2), 1 / ((2 * m : ℕ) : ℝ) ^ 6)) := by
  unfold paperDetuning; rfl

/-- Repaired local detuning `Δ_j` (`appendix.tex:1565-1568`), summing `|k - j|^{-6}` over
`(k < j ∧ k even) ∨ (j < k ∧ k odd)` in 0-based `Fin n`. -/
def repairedDetuning (C6 r : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  (C6 / r ^ 6) * ∑ k : Fin n,
    if (k.1 < j.1 ∧ k.1 % 2 = 0) ∨ (j.1 < k.1 ∧ k.1 % 2 = 1) then
      1 / ((Int.natAbs ((k.1 : ℤ) - j.1) : ℕ) : ℝ) ^ 6
    else 0

theorem repairedDetuning_def (C6 r : ℝ) (n : ℕ) (j : Fin n) :
    repairedDetuning C6 r n j = (C6 / r ^ 6) * ∑ k : Fin n,
      if (k.1 < j.1 ∧ k.1 % 2 = 0) ∨ (j.1 < k.1 ∧ k.1 % 2 = 1) then
        1 / ((Int.natAbs ((k.1 : ℤ) - j.1) : ℕ) : ℝ) ^ 6
      else 0 := by unfold repairedDetuning; rfl

private lemma sum_filter_gt_odd_eq_Icc {n : ℕ} (j : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 % 2 = 1),
      (1 : ℝ) / ((k.1 - j.1 : ℕ) : ℝ) ^ 6) =
      ∑ m ∈ Finset.Icc 1 ((n - j.1 - (j.1 % 2)) / 2),
        (1 : ℝ) / ((2 * m - (1 - j.1 % 2) : ℕ) : ℝ) ^ 6 := by
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
  · refine Finset.sum_bij (fun k _ ↦ (k.1 - j.1 + 1) / 2)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega))
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have hjl := j.isLt
        refine ⟨⟨j.1 + (2 * m - 1), by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        congr 2; exact_mod_cast (by omega : k.1 - j.1 = 2 * ((k.1 - j.1 + 1) / 2) - (1 - j.1 % 2)))
  · refine Finset.sum_bij (fun k _ ↦ (k.1 - j.1) / 2)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega))
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have hjl := j.isLt
        refine ⟨⟨j.1 + 2 * m, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        congr 2; exact_mod_cast (by omega : k.1 - j.1 = 2 * ((k.1 - j.1) / 2) - (1 - j.1 % 2)))

private lemma sum_filter_lt_even_eq_Icc {n : ℕ} (j : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1 ∧ k.1 % 2 = 0),
      (1 : ℝ) / ((j.1 - k.1 : ℕ) : ℝ) ^ 6) =
      ∑ m ∈ Finset.Icc 1 ((j.1 + 1) / 2),
        (1 : ℝ) / ((2 * m - j.1 % 2 : ℕ) : ℝ) ^ 6 := by
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
  · refine Finset.sum_bij (fun k _ ↦ (j.1 - k.1) / 2)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega))
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have hjl := j.isLt
        refine ⟨⟨j.1 - 2 * m, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        congr 2; exact_mod_cast (by omega : j.1 - k.1 = 2 * ((j.1 - k.1) / 2) - j.1 % 2))
  · refine Finset.sum_bij (fun k _ ↦ (j.1 - k.1 + 1) / 2)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega))
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have hjl := j.isLt
        refine ⟨⟨j.1 + 1 - 2 * m, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        congr 2; exact_mod_cast (by omega : j.1 - k.1 = 2 * ((j.1 - k.1 + 1) / 2) - j.1 % 2))

/-- Closed-form double-sum equivalence for `repairedDetuning`, correcting `appendix.tex:1566-1567`
for even 1-based `j` (`j.1 % 2 = 1`). -/
theorem repairedDetuning_eq_doubleSum (C6 r : ℝ) (n : ℕ) (j : Fin n) :
    repairedDetuning C6 r n j =
      if j.1 % 2 = 0 then
        (C6 / r ^ 6) *
          ((∑ m ∈ Finset.Icc 1 ((n - j.1) / 2), 1 / ((2 * m - 1 : ℕ) : ℝ) ^ 6) +
            (∑ m ∈ Finset.Icc 1 ((j.1 + 1) / 2), 1 / ((2 * m : ℕ) : ℝ) ^ 6))
      else
        (C6 / r ^ 6) *
          ((∑ m ∈ Finset.Icc 1 ((j.1 + 1) / 2), 1 / ((2 * m - 1 : ℕ) : ℝ) ^ 6) +
            (∑ m ∈ Finset.Icc 1 ((n - 1 - j.1) / 2), 1 / ((2 * m : ℕ) : ℝ) ^ 6)) := by
  rw [repairedDetuning_def]
  have hsplit : (∑ k : Fin n,
      if (k.1 < j.1 ∧ k.1 % 2 = 0) ∨ (j.1 < k.1 ∧ k.1 % 2 = 1) then
        1 / ((Int.natAbs ((k.1 : ℤ) - j.1) : ℕ) : ℝ) ^ 6 else 0) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 % 2 = 1),
        1 / ((k.1 - j.1 : ℕ) : ℝ) ^ 6) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1 ∧ k.1 % 2 = 0),
        1 / ((j.1 - k.1 : ℕ) : ℝ) ^ 6) := by
    have hpt : ∀ k : Fin n,
        (if (k.1 < j.1 ∧ k.1 % 2 = 0) ∨ (j.1 < k.1 ∧ k.1 % 2 = 1) then
          1 / ((Int.natAbs ((k.1 : ℤ) - j.1) : ℕ) : ℝ) ^ 6 else 0) =
        (if j.1 < k.1 ∧ k.1 % 2 = 1 then 1 / ((k.1 - j.1 : ℕ) : ℝ) ^ 6 else 0) +
        (if k.1 < j.1 ∧ k.1 % 2 = 0 then 1 / ((j.1 - k.1 : ℕ) : ℝ) ^ 6 else 0) := fun k ↦ by
      rcases lt_trichotomy k.1 j.1 with hkj | hkj | hjk <;>
        rcases Nat.mod_two_eq_zero_or_one k.1 with hk0 | hk1
      · have habs : Int.natAbs ((k.1 : ℤ) - j.1) = j.1 - k.1 := by omega
        simp [hkj, hk0, habs, show ¬ j.1 < k.1 by omega]
      · simp [hkj, hk1, show ¬ j.1 < k.1 by omega]
      · simp [hkj]
      · simp [hkj]
      · simp [hjk, hk0, show ¬ k.1 < j.1 by omega]
      · have habs : Int.natAbs ((k.1 : ℤ) - j.1) = k.1 - j.1 := by omega
        simp [hjk, hk1, habs, show ¬ k.1 < j.1 by omega]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_filter]
  rw [hsplit, sum_filter_gt_odd_eq_Icc j, sum_filter_lt_even_eq_Icc j]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hp | hp
  · simp [hp]
  · simp [hp, one_ne_zero, add_comm, show n - j.1 - 1 = n - 1 - j.1 by omega]

/-! ### 2. Hermiticity, Pauli Locality, QuEra Algebraic Form, and Basis Spectrum -/

private lemma numberOpAt_mul_comm {n : ℕ} (j k : Fin n) :
    numberOpAt j * numberOpAt k = numberOpAt k * numberOpAt j := by
  ext σ τ; simp only [Matrix.mul_apply, numberOpAt_apply]
  by_cases hst : σ = τ
  · subst hst
    rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [Ne.symm hρ])
      (fun hm ↦ absurd (Finset.mem_univ σ) hm),
      Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [Ne.symm hρ])
      (fun hm ↦ absurd (Finset.mem_univ σ) hm)]
    by_cases hj : σ j = 1 <;> by_cases hk : σ k = 1 <;> simp [hj, hk]
  · simp [hst, Finset.sum_eq_zero]

private lemma numberOpAt_mul_numberOpAt_apply {n : ℕ} (j k : Fin n) (σ τ : QubitBasis n) :
    (numberOpAt j * numberOpAt k) σ τ = if σ = τ ∧ σ j = 1 ∧ σ k = 1 then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hst : σ = τ
  · subst hst
    rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [numberOpAt_apply, Ne.symm hρ])
      (fun hm ↦ absurd (Finset.mem_univ σ) hm)]
    by_cases hj : σ j = 1 <;> by_cases hk : σ k = 1 <;> simp [numberOpAt_apply, hj, hk]
  · simp only [hst, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun ρ _ ↦ by
      by_cases h1 : σ = ρ <;> [subst h1; skip] <;> simp [numberOpAt_apply, hst, ‹_›]

theorem isHermitian_rydbergChainPenalty {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) :
    (rydbergChainPenalty C6 r Δ).IsHermitian := by
  rw [rydbergChainPenalty_def]
  refine Matrix.IsHermitian.sub ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, (isHermitian_numberOpAt k).eq, (isHermitian_numberOpAt j).eq,
        numberOpAt_mul_comm]
    · simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_numberOpAt j).eq]

theorem hasMaxPauliWeight_rydbergChainPenalty {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) :
    HasMaxPauliWeight 2 (rydbergChainPenalty C6 r Δ) := by
  have hmul : ∀ j k : Fin n, HasMaxPauliWeight 2 (numberOpAt j * numberOpAt k) := fun j k ↦ by
    have heq : numberOpAt j * numberOpAt k =
        ((4⁻¹ : ℝ) : ℂ) • (1 - pauliZAt j - pauliZAt k + pauliZAt j * pauliZAt k) := by
      rw [numberOpAt_def, numberOpAt_def, smul_mul_smul_comm,
        show ((2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹) = ((4⁻¹ : ℝ) : ℂ) by norm_num]
      congr 1; noncomm_ring
    rw [heq]
    exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_add (hasMaxPauliWeight_sub
      (hasMaxPauliWeight_sub (hasMaxPauliWeight_one 2)
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_pauliZAt j)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_pauliZAt k)))
      (hasMaxPauliWeight_pauliZAt_mul j k))
  rw [rydbergChainPenalty_def]
  refine hasMaxPauliWeight_sub
    (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_sum _ _ fun k _ ↦ ?_)
    (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_smul _
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_numberOpAt j)))
  split_ifs
  · exact hasMaxPauliWeight_smul _ (hmul j k)
  · exact hasMaxPauliWeight_zero 2

/-- Native QuEra Pauli expansion (`appendix.tex:1551, 1561`) of `rydbergChainPenalty`: expresses
`H_pen` as scalar shifts, `Z_j` fields, and `ZZ` couplings with `(C6 / ‖r_j - r_k‖^6) / 4 ≥ 0`. -/
theorem rydbergChainPenalty_eq_queraForm {n : ℕ} {C6 : ℝ} (hC6 : 0 ≤ C6)
    (r : ℝ) (Δ : Fin n → ℝ) :
    rydbergChainPenalty C6 r Δ =
      (∑ j : Fin n, ∑ k : Fin n, if j < k then
        let α : ℝ := C6 / ‖chainAtomPos r j - chainAtomPos r k‖ ^ 6
        ((α / 4 : ℝ) : ℂ) • (1 : QubitOp n) + ((-α / 4 : ℝ) : ℂ) • pauliZAt j +
          ((-α / 4 : ℝ) : ℂ) • pauliZAt k + ((α / 4 : ℝ) : ℂ) • (pauliZAt j * pauliZAt k)
      else 0) +
      ∑ j : Fin n,
        (((-Δ j / 2 : ℝ) : ℂ) • (1 : QubitOp n) + ((Δ j / 2 : ℝ) : ℂ) • pauliZAt j) ∧
    (∀ j k : Fin n, 0 ≤ (C6 / ‖chainAtomPos r j - chainAtomPos r k‖ ^ 6) / 4) := by
  refine ⟨?_, fun j k ↦ div_nonneg (div_nonneg hC6 (pow_nonneg (norm_nonneg _) 6)) (by norm_num)⟩
  rw [rydbergChainPenalty_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · simp only [numberOpAt_def, smul_mul_smul_comm]
      ext σ τ
      simp only [Matrix.smul_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      push_cast; ring
    · rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [numberOpAt_def]
    ext σ τ; by_cases hst : σ = τ <;> simp [hst, Matrix.sub_apply, Matrix.add_apply]; ring

/-- Diagonal energy eigenvalue `E(σ)` of `rydbergChainPenalty C6 r Δ` on basis state `σ`. -/
def rydbergChainEnergy {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) (σ : QubitBasis n) : ℝ :=
  (∑ j : Fin n, ∑ k : Fin n,
    if j < k ∧ σ j = 1 ∧ σ k = 1 then
      C6 / ‖chainAtomPos r j - chainAtomPos r k‖ ^ 6 else 0) -
  ∑ j : Fin n, if σ j = 1 then Δ j else 0

theorem rydbergChainEnergy_def {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) (σ : QubitBasis n) :
    rydbergChainEnergy C6 r Δ σ =
      (∑ j : Fin n, ∑ k : Fin n,
        if j < k ∧ σ j = 1 ∧ σ k = 1 then
          C6 / ‖chainAtomPos r j - chainAtomPos r k‖ ^ 6 else 0) -
      ∑ j : Fin n, if σ j = 1 then Δ j else 0 := by unfold rydbergChainEnergy; rfl

theorem rydbergChainPenalty_apply {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) (σ τ : QubitBasis n) :
    rydbergChainPenalty C6 r Δ σ τ =
      if σ = τ then (rydbergChainEnergy C6 r Δ σ : ℂ) else 0 := by
  rw [rydbergChainPenalty_def, rydbergChainEnergy_def, Matrix.sub_apply]
  simp_rw [Matrix.sum_apply]
  by_cases hst : σ = τ
  · subst hst; simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j < k <;> by_cases h1 : σ j = 1 ∧ σ k = 1 <;>
        simp [hjk, h1, numberOpAt_mul_numberOpAt_apply]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : σ j = 1 <;> simp [hj, numberOpAt_apply]
  · simp only [hst, ↓reduceIte]
    have h1 : (∑ j : Fin n, ∑ k : Fin n, (if j < k then
        ((C6 / ‖chainAtomPos r j - chainAtomPos r k‖ ^ 6 : ℝ) : ℂ) •
          (numberOpAt j * numberOpAt k) else 0) σ τ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        split_ifs <;> simp [numberOpAt_mul_numberOpAt_apply, hst]
    have h2 : (∑ j : Fin n, ((Δ j : ℂ) • numberOpAt j) σ τ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [numberOpAt_apply, hst]
    rw [h1, h2, sub_zero]

/-- Every computational basis vector `|σ⟩` is an eigenstate of `rydbergChainPenalty C6 r Δ`. -/
theorem rydbergChainPenalty_mulVec_single {n : ℕ} (C6 r : ℝ) (Δ : Fin n → ℝ) (σ : QubitBasis n) :
    rydbergChainPenalty C6 r Δ *ᵥ Pi.single σ (1 : ℂ) =
      (rydbergChainEnergy C6 r Δ σ : ℂ) • Pi.single σ (1 : ℂ) := by
  ext τ
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single σ
    (fun ρ _ hρ ↦ by simp [Pi.single_eq_of_ne hρ])
    (fun hm ↦ absurd (Finset.mem_univ σ) hm),
    Pi.single_eq_same, mul_one, rydbergChainPenalty_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  by_cases hts : τ = σ
  · subst hts; simp
  · simp [hts]

/-! ### 3. Repaired `lem:penalty-chain` Proof for All `N > 1` -/

/-- Unitless (`C6 = r = 1`) ground-state energy of `rydbergChainPenalty` on `n` qubits. -/
def rydbergChainUnitGroundEnergy (n : ℕ) : ℝ :=
  -(∑ j : Fin n, ∑ k : Fin n,
    if j.1 < k.1 ∧ j.1 % 2 = 0 ∧ k.1 % 2 = 1 then
      1 / ((k.1 - j.1 : ℕ) : ℝ) ^ 6 else 0)

theorem rydbergChainUnitGroundEnergy_def (n : ℕ) :
    rydbergChainUnitGroundEnergy n =
      -(∑ j : Fin n, ∑ k : Fin n,
        if j.1 < k.1 ∧ j.1 % 2 = 0 ∧ k.1 % 2 = 1 then
          1 / ((k.1 - j.1 : ℕ) : ℝ) ^ 6 else 0) := by
  unfold rydbergChainUnitGroundEnergy; rfl

private noncomputable def unitChainEnergy (n : ℕ) (σ : QubitBasis n) : ℝ :=
  (∑ j : Fin n, ∑ k : Fin n,
    if j < k ∧ σ j = 1 ∧ σ k = 1 then 1 / ((k.1 - j.1 : ℕ) : ℝ) ^ 6 else 0) -
  ∑ j : Fin n, if σ j = 1 then
    ∑ k : Fin n,
      if (k.1 < j.1 ∧ k.1 % 2 = 0) ∨ (j.1 < k.1 ∧ k.1 % 2 = 1) then
        1 / ((Int.natAbs ((k.1 : ℤ) - j.1) : ℕ) : ℝ) ^ 6 else 0
    else 0

private lemma rydbergChainEnergy_repaired_eq {n : ℕ} (C6 : ℝ) {r : ℝ} (hr : 0 < r)
    (σ : QubitBasis n) :
    rydbergChainEnergy C6 r (repairedDetuning C6 r n) σ = (C6 / r ^ 6) * unitChainEnergy n σ := by
  rw [rydbergChainEnergy_def, unitChainEnergy, mul_sub]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · rw [norm_chainAtomPos_sub hr hjk.1, mul_pow]
      have hne : ((k.1 - j.1 : ℕ) : ℝ) ≠ 0 := by
        have : j.1 < k.1 := hjk.1; exact_mod_cast (by omega : k.1 - j.1 ≠ 0)
      field_simp [hne, hr.ne']
    · ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · exact (repairedDetuning_def C6 r n j).symm
    · ring

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma unitChainEnergy_sub_ground_eq {n : ℕ} (σ : QubitBasis n) :
    let b : Fin n → ℝ := fun j ↦ if σ j = 1 then 1 else 0
    let y : Fin n → ℝ := fun j ↦ if j.1 % 2 = 0 then b j else 1 - b j
    unitChainEnergy n σ - rydbergChainUnitGroundEnergy n =
      ∑ j : Fin n, ∑ k : Fin n, if j < k then
        ((-1 : ℝ) ^ (k.1 - j.1 + 1) / ((k.1 - j.1 : ℕ) : ℝ) ^ 6) * ((1 - y j) * y k) else 0 := by
  intro b y
  let w : Fin n → Fin n → ℝ := fun j k ↦ 1 / ((k.1 - j.1 : ℕ) : ℝ) ^ 6
  have h1 : (∑ j : Fin n, if σ j = 1 then
      ∑ k : Fin n, if (k.1 < j.1 ∧ k.1 % 2 = 0) ∨ (j.1 < k.1 ∧ k.1 % 2 = 1) then
        1 / ((Int.natAbs ((k.1 : ℤ) - j.1) : ℕ) : ℝ) ^ 6 else 0 else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if j < k then
        w j k * ((if k.1 % 2 = 1 then b j else 0) + (if j.1 % 2 = 0 then b k else 0)) else 0 := by
    have hsplit : ∀ j : Fin n, (if σ j = 1 then
        ∑ k : Fin n, if (k.1 < j.1 ∧ k.1 % 2 = 0) ∨ (j.1 < k.1 ∧ k.1 % 2 = 1) then
          1 / ((Int.natAbs ((k.1 : ℤ) - j.1) : ℕ) : ℝ) ^ 6 else 0 else 0) =
        (∑ k : Fin n, if j < k ∧ k.1 % 2 = 1 then w j k * b j else 0) +
        (∑ k : Fin n, if k < j ∧ k.1 % 2 = 0 then w k j * b j else 0) := fun j ↦ by
      rw [← Finset.sum_add_distrib]
      by_cases hj : σ j = 1
      · simp only [hj, ↓reduceIte, b, mul_one]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases lt_trichotomy j.1 k.1 with hjk | hjk | hkj <;>
          rcases Nat.mod_two_eq_zero_or_one k.1 with hk0 | hk1
        · simp [Fin.lt_def, hjk, hk0, show ¬ k.1 < j.1 by omega]
        · have habs : Int.natAbs ((k.1 : ℤ) - j.1) = k.1 - j.1 := by omega
          simp [Fin.lt_def, hjk, hk1, habs, w, show ¬ k.1 < j.1 by omega]
        · have heq : j = k := Fin.ext hjk; subst heq; simp
        · have heq : j = k := Fin.ext hjk; subst heq; simp
        · have habs : Int.natAbs ((k.1 : ℤ) - j.1) = j.1 - k.1 := by omega
          simp [Fin.lt_def, hkj, hk0, habs, w, show ¬ j.1 < k.1 by omega]
        · simp [Fin.lt_def, hkj, hk1, show ¬ j.1 < k.1 by omega]
      · simp [hj, b]
    simp_rw [hsplit, Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j < k <;> by_cases hk1 : k.1 % 2 = 1 <;> by_cases hj0 : j.1 % 2 = 0 <;>
      simp [hjk, hk1, hj0, mul_add]
  have h0 : (∑ j : Fin n, ∑ k : Fin n,
      if j < k ∧ σ j = 1 ∧ σ k = 1 then 1 / ((k.1 - j.1 : ℕ) : ℝ) ^ 6 else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if j < k then w j k * (b j * b k) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases hjk : j < k <;> by_cases hj : σ j = 1 <;> by_cases hk : σ k = 1 <;>
        simp [hjk, hj, hk, b, w]
  have hg : rydbergChainUnitGroundEnergy n =
      -∑ j : Fin n, ∑ k : Fin n,
        if j < k then w j k * (if j.1 % 2 = 0 ∧ k.1 % 2 = 1 then 1 else 0) else 0 := by
    rw [rydbergChainUnitGroundEnergy_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j.1 < k.1 <;> by_cases hj0 : j.1 % 2 = 0 <;> by_cases hk1 : k.1 % 2 = 1 <;>
      simp [Fin.lt_def, hjk, hj0, hk1, w]
  rw [unitChainEnergy, h0, h1, hg, sub_neg_eq_add, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    have hjk' : j.1 < k.1 := Fin.lt_def.mp hjk
    have hpow : (-1 : ℝ) ^ (k.1 - j.1 + 1) =
        if j.1 % 2 = 0 then (if k.1 % 2 = 1 then 1 else -1)
        else (if k.1 % 2 = 0 then 1 else -1) := by
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
        rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk
      · simp [hj, hk, (show Odd (k.1 - j.1 + 1) from ⟨(k.1 - j.1) / 2, by omega⟩).neg_one_pow]
      · simp [hj, hk,
          (show Even (k.1 - j.1 + 1) from ⟨(k.1 - j.1 + 1) / 2, by omega⟩).neg_one_pow]
      · simp [hj, hk,
          (show Even (k.1 - j.1 + 1) from ⟨(k.1 - j.1 + 1) / 2, by omega⟩).neg_one_pow]
      · simp [hj, hk, (show Odd (k.1 - j.1 + 1) from ⟨(k.1 - j.1) / 2, by omega⟩).neg_one_pow]
    rw [hpow]; dsimp only [y, w]
    rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
      rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk <;> simp [hj, hk] <;> ring
  · simp [hjk]

private lemma card_fin_filter_lt (n a : ℕ) (ha : a ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < a).card = a := by
  calc (Finset.univ.filter fun j : Fin n ↦ j.1 < a).card
      = ((Finset.univ.filter fun j : Fin n ↦ j.1 < a).image (fun j : Fin n ↦ j.1)).card :=
        (Finset.card_image_of_injOn fun j₁ _ j₂ _ h ↦ Fin.ext h).symm
    _ = (Finset.range a).card := by
        congr 1; ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_range]
        exact ⟨fun ⟨j, hj, hjx⟩ ↦ hjx ▸ hj, fun hx ↦ ⟨⟨x, hx.trans_le ha⟩, hx, rfl⟩⟩
    _ = a := Finset.card_range a

private lemma unary_inv_exists {n : ℕ} {τ : QubitBasis n}
    (hno : ∀ j : Fin n, (hj : j.1 + 1 < n) → ¬ (τ j = 0 ∧ τ ⟨j.1 + 1, hj⟩ = 1)) :
    ∃ m : Fin (n + 1), τ = unaryCode (n + 1) m := by
  have hmono : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < n) →
      τ ⟨b, hb⟩ = 1 → τ ⟨a, hab.trans_lt hb⟩ = 1 := fun a b hab hb htb ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact htb
    | succ k hk ih =>
      have hk1 : k < n := by omega
      rcases zmod2_cases (τ ⟨k, hk1⟩) with h0 | h1
      · exact absurd ⟨h0, htb⟩ (hno ⟨k, hk1⟩ hb)
      · exact ih hk1 h1
  let S := Finset.univ.filter fun j : Fin n ↦ τ j = 1
  have hS_lt : S.card < n + 1 := Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
  refine ⟨⟨S.card, hS_lt⟩, funext fun i ↦ ?_⟩
  have hi_lt := i.isLt; rw [unaryCode_apply]
  rcases zmod2_cases (τ i) with hi0 | hi1
  · have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have h1 := hmono i.1 j.1 (by omega) j.2 hj
      rw [hi0] at h1; exact absurd h1 (by decide)
    have hcard : S.card ≤ i.1 :=
      (Finset.card_le_card hsub).trans (card_fin_filter_lt n i.1 hi_lt.le).le
    simp [hi0, show ¬ i.1 < S.card by omega]
  · have hsup : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) ⊆ S := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hmono j.1 i.1 (by omega) hi_lt hi1
    have hcard : i.1 + 1 ≤ S.card :=
      (card_fin_filter_lt n (i.1 + 1) hi_lt).symm.le.trans (Finset.card_le_card hsup)
    simp [hi1, show i.1 < S.card by omega]

private lemma inv_step_exists {n : ℕ} (τ : QubitBasis n) {j k : Fin n} (hjk : j.1 < k.1)
    (hj : τ j = 0) (hk : τ k = 1) :
    ∃ r : Fin n, ∃ hr : r.1 + 1 < n,
      j.1 ≤ r.1 ∧ r.1 < k.1 ∧ τ r = 0 ∧ τ ⟨r.1 + 1, hr⟩ = 1 := by
  have hk_lt := k.isLt
  have hall : ∀ m : ℕ, (hm : m ≤ k.1 - j.1) →
      (∀ r : Fin n, ∀ hr : r.1 + 1 < n, j.1 ≤ r.1 → r.1 < k.1 →
        ¬ (τ r = 0 ∧ τ ⟨r.1 + 1, hr⟩ = 1)) →
      τ ⟨j.1 + m, by omega⟩ = 0 := fun m hm hno ↦ by
    induction m with
    | zero => simpa using hj
    | succ m ih =>
      have hm' : j.1 + m < k.1 := by omega
      have h0 : τ ⟨j.1 + m, by omega⟩ = 0 := ih (by omega)
      rcases zmod2_cases (τ ⟨j.1 + m + 1, by omega⟩) with hz | ho
      · exact hz
      · exact absurd ⟨h0, ho⟩ (hno ⟨j.1 + m, by omega⟩ (by dsimp; omega) (by dsimp; omega) hm')
  by_contra hnone; push Not at hnone
  have hcontra := hall (k.1 - j.1) le_rfl (fun r hr h1 h2 hp ↦ hnone r hr h1 h2 hp.1 hp.2)
  have hkj : (⟨j.1 + (k.1 - j.1), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
  rw [hkj, hk] at hcontra; exact absurd hcontra (by decide)

private lemma inv_count_le_mul {n : ℕ} (τ : QubitBasis n) (d : ℕ) (hd : 1 ≤ d) :
    let S₁ := Finset.univ.filter fun r : Fin n ↦
      ∃ hr : r.1 + 1 < n, τ r = 0 ∧ τ ⟨r.1 + 1, hr⟩ = 1
    let Sd := Finset.univ.filter fun j : Fin n ↦
      ∃ hd : j.1 + d < n, τ j = 0 ∧ τ ⟨j.1 + d, hd⟩ = 1
    Sd.card ≤ d * S₁.card := by
  intro S₁ Sd
  have hsub : Sd ⊆ S₁.biUnion (fun r ↦ Finset.univ.filter fun j : Fin n ↦
      j.1 ≤ r.1 ∧ r.1 < j.1 + d) := fun j hj ↦ by
    simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hjd, hj0, hjd1⟩
    obtain ⟨r, hr, hjr, hrjd, hr0, hr1⟩ :=
      inv_step_exists τ (k := ⟨j.1 + d, hjd⟩) (by dsimp only; omega) hj0 hjd1
    exact Finset.mem_biUnion.mpr ⟨r,
      by simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hr, hr0, hr1⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hjr, hrjd⟩⟩
  have hbox : ∀ r : Fin n,
      (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ r.1 ∧ r.1 < j.1 + d).card ≤ d := fun r ↦ by
    let F := Finset.univ.filter fun j : Fin n ↦ j.1 ≤ r.1 ∧ r.1 < j.1 + d
    calc F.card = (F.image (fun j : Fin n ↦ r.1 - j.1)).card :=
          (Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ by
            simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            exact Fin.ext (by omega)).symm
      _ ≤ (Finset.range d).card := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (by omega)
      _ = d := Finset.card_range d
  calc Sd.card
      ≤ (S₁.biUnion (fun r ↦ Finset.univ.filter fun j : Fin n ↦ j.1 ≤ r.1 ∧ r.1 < j.1 + d)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ S₁, (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ r.1 ∧ r.1 < j.1 + d).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ S₁, d := Finset.sum_le_sum fun r _ ↦ hbox r
    _ = d * S₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_upper_diag_eq_dist {n : ℕ} (f : ℕ → ℕ → ℝ) :
    (∑ j : Fin n, ∑ k : Fin n, if j < k then f j.1 (k.1 - j.1) else 0) =
      ∑ d ∈ Finset.Icc 1 (n - 1), ∑ j : Fin n, if j.1 + d < n then f j.1 d else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]; symm
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun q hq ↦ (q.2, ⟨q.2.1 + q.1, (Finset.mem_filter.mp hq).2⟩))
    (fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqmem, _⟩
      rcases Finset.mem_product.mp hqmem with ⟨hd, _⟩
      rcases Finset.mem_Icc.mp hd with ⟨_, _⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Fin.lt_def,
        and_self, true_and]
      omega)
    (fun q₁ _ q₂ _ heq ↦ Prod.ext (by
      have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
      have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq
      dsimp only at h1 h2; omega) (congrArg Prod.fst heq))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Fin.lt_def,
        and_self, true_and] at hp
      have hpk := p.2.isLt
      refine ⟨(p.2.1 - p.1.1, p.1), ?_, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      exact ⟨⟨by omega, by omega⟩, by omega⟩)
    (fun q _ ↦ by dsimp only; congr 1; omega)

private lemma sum_inv_pow_five_tail_le (K : ℕ) :
    (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / ((m : ℝ) ^ 5)) ≤ 17 / 16 := by
  by_cases hK : K = 0
  · subst hK; simp; norm_num
  have hsplit : (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / ((m : ℝ) ^ 5)) =
      1 + ∑ m ∈ Finset.Icc 2 K, (1 : ℝ) / ((m : ℝ) ^ 5) := by
    have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]; norm_num
  have hterm : ∀ m ∈ Finset.Icc 2 K,
      (1 : ℝ) / ((m : ℝ) ^ 5) ≤ (1 / 16 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
    fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm2, _⟩
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hm4 : 16 * ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 4 := by
        rcases eq_or_lt_of_le hm2 with rfl | hm3
        · norm_num
        · have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
          have hm1r : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.sub_le m 1)
          have hm3pow : (16 : ℝ) ≤ (m : ℝ) ^ 3 :=
            calc (16 : ℝ) ≤ 3 ^ 3 := by norm_num
              _ ≤ (m : ℝ) ^ 3 := by gcongr
          nlinarith
      have hm5 : 16 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 5 := by nlinarith
      have hdiff : (1 / 16 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
          1 / (16 * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
        field_simp [hm_pos.ne', hm1_pos.ne']; rw [hcast]; ring
      rw [hdiff]; exact one_div_le_one_div_of_le (by positivity) hm5
  have htelesc : (∑ m ∈ Finset.Icc 2 K,
      (1 / 16 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 / 16 := by
    rw [← Finset.mul_sum]
    have hsum_le : (∑ m ∈ Finset.Icc 2 K, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 := by
      by_cases hK2 : K < 2
      · have hK1 : K = 1 := by omega
        subst hK1; simp
      · have hIcc : Finset.Icc 2 K = Finset.image (· + 2) (Finset.range (K - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h2, hK'⟩ ↦ ⟨m - 2, by omega, by omega⟩, fun ⟨a, _, h⟩ ↦ h ▸ by omega⟩
        rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
        have hcongr : (∑ m ∈ Finset.range (K - 1),
            ((1 : ℝ) / (((m + 2 - 1 : ℕ) : ℝ)) - 1 / ((m + 2 : ℕ) : ℝ))) =
            ∑ m ∈ Finset.range (K - 1),
              ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [show m + 2 - 1 = m + 1 by omega]
        rw [hcongr, Finset.sum_range_sub' (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) (K - 1)]
        norm_num; positivity
    nlinarith
  rw [hsplit]; linarith [Finset.sum_le_sum hterm, htelesc]

private lemma unitChainEnergy_noncode_ge {N : ℕ} (hN : 1 < N) {σ : QubitBasis (N - 1)}
    (hσ : σ ∉ Set.range (antiferroCode N)) :
    247 / 256 ≤ unitChainEnergy (N - 1) σ - rydbergChainUnitGroundEnergy (N - 1) := by
  let n := N - 1
  have hN_eq : n + 1 = N := Nat.sub_add_cancel (by omega)
  let τ : QubitBasis n := σ + antiferroMask N
  have hτ_not : τ ∉ Set.range (unaryCode N) := by
    rintro ⟨k, hk⟩; apply hσ; refine ⟨k, funext fun i ↦ ?_⟩
    have hmask : σ + antiferroMask N + antiferroMask N = σ := by
      ext p; simp only [Pi.add_apply, antiferroMask_apply]
      rcases Nat.mod_two_eq_zero_or_one p.1 with h0 | h1
      · simp [h0]
      · have htwo : (1 : ZMod 2) + 1 = 0 := by decide
        simp [h1, add_assoc, htwo]
    have h1 := congrArg (· + antiferroMask N) hk
    dsimp only [τ] at h1; rw [hmask, ← antiferroCode_eq_unaryCode_add_mask] at h1
    exact congrFun h1 i
  let S : ℕ → Finset (Fin n) := fun d ↦
    Finset.univ.filter fun j : Fin n ↦ ∃ hd : j.1 + d < n, τ j = 0 ∧ τ ⟨j.1 + d, hd⟩ = 1
  have hT1_pos : 1 ≤ (S 1).card := by
    by_contra h0
    have hS1_empty : S 1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hno : ∀ r : Fin n, (hr : r.1 + 1 < n) → ¬ (τ r = 0 ∧ τ ⟨r.1 + 1, hr⟩ = 1) :=
      fun r hr hpair ↦ Finset.notMem_empty r (hS1_empty ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, hr, hpair⟩)
    obtain ⟨m, hm⟩ := unary_inv_exists hno
    apply hτ_not; refine ⟨⟨m.1, by omega⟩, funext fun i ↦ ?_⟩
    simpa [unaryCode_apply] using (congrFun hm i).symm
  have hy_tau : ∀ i : Fin n,
      (if i.1 % 2 = 0 then (if σ i = 1 then (1 : ℝ) else 0)
        else 1 - (if σ i = 1 then (1 : ℝ) else 0)) = (if τ i = 1 then 1 else 0) := fun i ↦ by
    simp only [τ, Pi.add_apply, antiferroMask_apply]
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
      rcases zmod2_cases (σ i) with hs | hs <;> simp [hi, hs]
  have hdouble : unitChainEnergy n σ - rydbergChainUnitGroundEnergy n =
      ∑ d ∈ Finset.Icc 1 (n - 1), ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) * ((S d).card : ℝ) := by
    rw [unitChainEnergy_sub_ground_eq σ]; simp_rw [hy_tau]
    let b : ℕ → ℝ := fun r ↦ if hr : r < n then (if τ ⟨r, hr⟩ = 1 then 1 else 0) else 0
    have hb_eq : ∀ r : Fin n, (if τ r = 1 then (1 : ℝ) else 0) = b r.1 := fun r ↦ by
      simp [b, r.isLt]
    simp_rw [hb_eq]
    have hreidx : (∑ j : Fin n, ∑ k : Fin n,
        if j < k then ((-1 : ℝ) ^ (k.1 - j.1 + 1) / ((k.1 - j.1 : ℕ) : ℝ) ^ 6) *
          ((1 - b j.1) * b k.1) else 0) =
        ∑ j : Fin n, ∑ k : Fin n,
          if j < k then ((-1 : ℝ) ^ (k.1 - j.1 + 1) / ((k.1 - j.1 : ℕ) : ℝ) ^ 6) *
            ((1 - b j.1) * b (j.1 + (k.1 - j.1))) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        by_cases hjk : j < k
        · simp [hjk, Nat.add_sub_cancel' (Fin.le_of_lt hjk)]
        · simp [hjk]
    rw [hreidx, sum_upper_diag_eq_dist (fun j d ↦
      ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) * ((1 - b j) * b (j + d)))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hterm : ∀ j : Fin n,
        (if j.1 + d < n then
          ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) * ((1 - b j.1) * b (j.1 + d)) else 0) =
        ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) *
          (if ∃ hd : j.1 + d < n, τ j = 0 ∧ τ ⟨j.1 + d, hd⟩ = 1 then 1 else 0) := fun j ↦ by
      by_cases hd : j.1 + d < n
      · simp only [b, j.isLt, hd, ↓reduceDIte]
        rcases zmod2_cases (τ j) with hj | hj <;>
          rcases zmod2_cases (τ ⟨j.1 + d, hd⟩) with hk | hk <;> simp [hj, hk]
      · simp [hd]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_boole, S]
  have hn2 : 2 ≤ n := by
    by_contra hlt; have hn1 : n = 1 := by omega
    apply hτ_not
    refine ⟨⟨if τ ⟨0, by omega⟩ = 1 then 1 else 0, by split_ifs <;> omega⟩, funext fun i ↦ ?_⟩
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi0
    rcases zmod2_cases (τ ⟨0, by omega⟩) with h | h <;> simp [unaryCode_apply, h]
  have hsplit1 : (∑ d ∈ Finset.Icc 1 (n - 1),
        ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) * ((S d).card : ℝ)) =
      ((S 1).card : ℝ) + ∑ d ∈ Finset.Icc 2 (n - 1),
        ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) * ((S d).card : ℝ) := by
    have hIcc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]; norm_num
  have htail_ge : (∑ d ∈ Finset.Icc 2 (n - 1),
        ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) * ((S d).card : ℝ)) ≥
      -((S 1).card : ℝ) * (1 / 32 : ℝ) *
        ∑ m ∈ Finset.Icc 1 ((n - 1) / 2), (1 : ℝ) / ((m : ℝ) ^ 5) := by
    have hbd_term : ∀ d ∈ Finset.Icc 2 (n - 1),
        (if d % 2 = 0 then -((S 1).card : ℝ) / ((d : ℝ) ^ 5) else 0) ≤
          ((-1 : ℝ) ^ (d + 1) / (d : ℝ) ^ 6) * ((S d).card : ℝ) := fun d hd ↦ by
      rcases Finset.mem_Icc.mp hd with ⟨hd2, _⟩
      rcases Nat.mod_two_eq_zero_or_one d with he | ho
      · have hodd : Odd (d + 1) := ⟨d / 2, by omega⟩
        simp only [he, ↓reduceIte]; rw [hodd.neg_one_pow]
        have hcard : ((S d).card : ℝ) ≤ (d : ℝ) * ((S 1).card : ℝ) := by
          exact_mod_cast inv_count_le_mul τ d (by omega)
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hdiv : -((S 1).card : ℝ) / (d : ℝ) ^ 5 =
            -((d : ℝ) * ((S 1).card : ℝ)) / (d : ℝ) ^ 6 := by field_simp [hd_pos.ne']
        rw [hdiv, show (-1 / (d : ℝ) ^ 6) * ((S d).card : ℝ) = -((S d).card : ℝ) / (d : ℝ) ^ 6
          by ring]
        exact div_le_div_of_nonneg_right (neg_le_neg hcard) (pow_nonneg hd_pos.le 6)
      · have heven : Even (d + 1) := ⟨(d + 1) / 2, by omega⟩
        simp only [ho, one_ne_zero, ↓reduceIte]; rw [heven.neg_one_pow]; positivity
    have heven_sum : (∑ d ∈ Finset.Icc 2 (n - 1),
        if d % 2 = 0 then -((S 1).card : ℝ) / ((d : ℝ) ^ 5) else 0) =
        -((S 1).card : ℝ) * (1 / 32 : ℝ) *
          ∑ m ∈ Finset.Icc 1 ((n - 1) / 2), (1 : ℝ) / ((m : ℝ) ^ 5) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun d _ ↦ d / 2)
        (fun d hd ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun d₁ hd₁ d₂ hd₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂; omega)
        (fun m hm ↦ by
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
          refine ⟨2 * m, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        (fun d hd ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          rw [show (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) by exact_mod_cast (by omega : d = 2 * (d / 2))]
          ring)
    exact heven_sum.symm.trans_le (Finset.sum_le_sum hbd_term)
  have hS1_real : (1 : ℝ) ≤ (S 1).card := by exact_mod_cast hT1_pos
  have h5 := sum_inv_pow_five_tail_le ((n - 1) / 2)
  rw [hdouble, hsplit1]; nlinarith

/-- **Full Repaired `lem:penalty-chain` for ALL `N > 1`** (`appendix.tex:1557-1595`):
using `repairedDetuning C6 r (N - 1)` for `C6 > 0` and `r > 0`, every basis state `|σ⟩` is an
eigenstate, all `N` codewords `antiferroCode N k` share the ground energy `E₀`, every non-codeword
has energy `≥ E₀ + (247 / 256) * (C6 / r^6) > E₀`, and the `E₀`-eigenspace is `N`-dimensional
spanned by `{|antiferroCode N k⟩}`. -/
theorem penaltyChain_groundSpace_eq_antiferro {N : ℕ} (hN : 1 < N) {C6 r : ℝ}
    (hC6 : 0 < C6) (hr : 0 < r) :
    let n := N - 1
    let H := rydbergChainPenalty C6 r (repairedDetuning C6 r n)
    let E := rydbergChainEnergy C6 r (repairedDetuning C6 r n)
    let E₀ := (C6 / r ^ 6) * rydbergChainUnitGroundEnergy n
    (∀ σ : QubitBasis n, H *ᵥ (Pi.single σ (1 : ℂ) : QubitBasis n → ℂ) =
      (E σ : ℂ) • (Pi.single σ (1 : ℂ) : QubitBasis n → ℂ)) ∧
    (∀ k : Fin N, E (antiferroCode N k) = E₀) ∧
    (∀ σ : QubitBasis n, σ ∉ Set.range (antiferroCode N) →
      E₀ + (247 / 256 : ℝ) * (C6 / r ^ 6) ≤ E σ ∧ E₀ < E σ) ∧
    ({ψ : QubitBasis n → ℂ | H *ᵥ ψ = (E₀ : ℂ) • ψ} =
      (Submodule.span ℂ
        (Set.range fun k : Fin N ↦ (Pi.single (antiferroCode N k) (1 : ℂ) : QubitBasis n → ℂ)) :
          Set (QubitBasis n → ℂ))) ∧
    Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range fun k : Fin N ↦
          (Pi.single (antiferroCode N k) (1 : ℂ) : QubitBasis n → ℂ))) = N := by
  intro n H E E₀
  have hcr : 0 < C6 / r ^ 6 := div_pos hC6 (pow_pos hr 6)
  have hE_eq : ∀ σ : QubitBasis n, E σ = (C6 / r ^ 6) * unitChainEnergy n σ :=
    fun σ ↦ rydbergChainEnergy_repaired_eq C6 hr σ
  have hground : ∀ k : Fin N, E (antiferroCode N k) = E₀ := fun k ↦ by
    rw [hE_eq]
    have hdiff : unitChainEnergy n (antiferroCode N k) - rydbergChainUnitGroundEnergy n = 0 := by
      rw [unitChainEnergy_sub_ground_eq (antiferroCode N k)]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with hjm
      · dsimp only
        have hy_eq : ∀ i : Fin n,
            (if i.1 % 2 = 0 then (if antiferroCode N k i = 1 then (1 : ℝ) else 0)
              else 1 - (if antiferroCode N k i = 1 then (1 : ℝ) else 0)) =
            (if i.1 < k.1 then 1 else 0) := fun i ↦ by
          simp only [antiferroCode_apply]
          rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;> by_cases hik : i.1 < k.1 <;>
            simp [hi, hik]
        rw [hy_eq j, hy_eq m]
        by_cases hjk : j.1 < k.1
        · simp [hjk]
        · have hmk : ¬ m.1 < k.1 := by have : j.1 < m.1 := Fin.lt_def.mp hjm; omega
          simp [hjk, hmk]
      · rfl
    rw [sub_eq_zero.mp hdiff]
  have hexc : ∀ σ : QubitBasis n, σ ∉ Set.range (antiferroCode N) →
      E₀ + (247 / 256 : ℝ) * (C6 / r ^ 6) ≤ E σ ∧ E₀ < E σ := fun σ hσ ↦ by
    have hgap : (247 / 256 : ℝ) * (C6 / r ^ 6) ≤ E σ - E₀ := by
      rw [hE_eq]
      calc (247 / 256 : ℝ) * (C6 / r ^ 6)
          ≤ (unitChainEnergy n σ - rydbergChainUnitGroundEnergy n) * (C6 / r ^ 6) :=
            mul_le_mul_of_nonneg_right (unitChainEnergy_noncode_ge hN hσ) hcr.le
        _ = (C6 / r ^ 6) * unitChainEnergy n σ - E₀ := by dsimp [E₀]; ring
    exact ⟨by linarith, by linarith⟩
  have hspan : {ψ : QubitBasis n → ℂ | H *ᵥ ψ = (E₀ : ℂ) • ψ} =
      (Submodule.span ℂ
        (Set.range fun k : Fin N ↦ (Pi.single (antiferroCode N k) (1 : ℂ) : QubitBasis n → ℂ)) :
          Set (QubitBasis n → ℂ)) := by
    ext ψ; rw [Set.mem_ofPred_eq, SetLike.mem_coe]
    have hmul_eval : ∀ σ : QubitBasis n, (H *ᵥ ψ) σ = (E σ : ℂ) * ψ σ := fun σ ↦ by
      dsimp only [H, E]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single σ
        (fun τ _ hτ ↦ by simp [rydbergChainPenalty_apply, hτ.symm])
        (fun hm ↦ absurd (Finset.mem_univ σ) hm)]
      simp [rydbergChainPenalty_apply]
    constructor
    · intro hψ
      have hsupp : ∀ σ : QubitBasis n, σ ∉ Set.range (antiferroCode N) → ψ σ = 0 := fun σ hσ ↦ by
        have hcomp := congrFun hψ σ; rw [hmul_eval σ, Pi.smul_apply, smul_eq_mul] at hcomp
        have hne : (E σ : ℂ) - (E₀ : ℂ) ≠ 0 := fun h0 ↦ by
          have hre := congrArg Complex.re h0
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith [(hexc σ hσ).2]
        exact (mul_eq_zero.mp (by linear_combination hcomp : ((E σ : ℂ) - (E₀ : ℂ)) * ψ σ = 0))
          |>.resolve_left hne
      have hψ_eq : ψ = ∑ k : Fin N, ψ (antiferroCode N k) •
          (Pi.single (antiferroCode N k) (1 : ℂ) : QubitBasis n → ℂ) := by
        ext σ; rw [Finset.sum_apply]
        by_cases hmem : σ ∈ Set.range (antiferroCode N)
        · rcases hmem with ⟨k, rfl⟩
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
            simp [Pi.single_eq_of_ne (fun h ↦ hjk (antiferroCode_injective N h).symm)])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]
          simp
        · rw [hsupp σ hmem]; symm
          exact Finset.sum_eq_zero fun k _ ↦ by
            simp [Pi.single_eq_of_ne (fun h ↦ hmem ⟨k, h.symm⟩)]
      rw [hψ_eq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · intro hψ
      have hsub : Submodule.span ℂ
          (Set.range fun k : Fin N ↦ (Pi.single (antiferroCode N k) (1 : ℂ) : QubitBasis n → ℂ)) ≤
          LinearMap.ker (H.mulVecLin - (E₀ : ℂ) • LinearMap.id) := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
          LinearMap.smul_apply, LinearMap.id_apply]
        have hg := hground k; dsimp only [H, E] at hg ⊢
        rw [rydbergChainPenalty_mulVec_single, hg, sub_self]
      have hker := hsub hψ
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at hker
      exact hker
  have hli : LinearIndependent ℂ
      (fun k : Fin N ↦ (Pi.single (antiferroCode N k) (1 : ℂ) : QubitBasis n → ℂ)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
    have hpt := congrFun hg (antiferroCode N k)
    rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by
      simp [Pi.single_eq_of_ne (fun h ↦ hjk (antiferroCode_injective N h).symm)])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hpt
    simpa using hpt
  have hrank : Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range fun k : Fin N ↦
          (Pi.single (antiferroCode N k) (1 : ℂ) : QubitBasis n → ℂ))) = N := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨fun σ ↦ rydbergChainPenalty_mulVec_single C6 r _ σ, hground, hexc, hspan, hrank⟩

/-- Erratum witness for `appendix.tex:1567` at `N = 3` (`n = 2`): `paperDetuning` yields `Δ_1 = 0`
instead of `C6 / r^6`, breaking codeword degeneracy (`E(|01⟩) = 0 ≠ -C6/r^6 = E(|10⟩)`). -/
theorem paperDetuning_n3_not_degenerate {C6 r : ℝ} (hC6 : 0 < C6) (hr : 0 < r) :
    let E := rydbergChainEnergy C6 r (paperDetuning C6 r 2)
    E (antiferroCode 3 0) = 0 ∧
    E (antiferroCode 3 2) = -(C6 / r ^ 6) ∧
    E (antiferroCode 3 2) ≠ E (antiferroCode 3 0) := by
  intro E
  have hdet0 : paperDetuning C6 r 2 (0 : Fin 2) = C6 / r ^ 6 := by rw [paperDetuning_def]; norm_num
  have hdet1 : paperDetuning C6 r 2 (1 : Fin 2) = 0 := by rw [paperDetuning_def]; norm_num
  have h0 : E (antiferroCode 3 0) = 0 := by
    dsimp [E]; rw [rydbergChainEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp [hdet1]
  have h2 : E (antiferroCode 3 2) = -(C6 / r ^ 6) := by
    dsimp [E]; rw [rydbergChainEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp [hdet0]
  have hcr : 0 < C6 / r ^ 6 := div_pos hC6 (pow_pos hr 6)
  exact ⟨h0, h2, by linarith⟩

end

end Papers.arxiv_2401_08550
