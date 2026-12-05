module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v1),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.ExtendedPhaseSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Type Algebraic Curves and Finite-Dimensional Miura Maps

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
block-type $(n+N)$-parameter algebraic separation curves, $s$-shifted block Laurent curves, the
block separation matrix $S$, and the finite-dimensional Miura maps $\mathfrak{M}_s$ and their
inverses $\mathfrak{M}_s^{-1}$ on the extended phase space `Fin ((n + n) + m * α) → ℝ`.

## Main declarations

- **Block separation curves**: `blockPoly`, `blockSeparationCurve`, `shiftedBlockPoly`,
  `shiftedBlockSeparationCurve`, `miuraParamForward`, `miuraParamInverse`,
  `shiftedBlockPoly_mul_pow_eq_blockPoly`, `shiftedBlockSeparationCurve_eq_scaled`.
- **Block separation matrix**: `blockIdxEquiv`, `blockSepMatrix`, `blockSepMatrix_mulVec_apply`,
  `block_eq_of_blockSepMatrix_mulVec_eq`, `eq_of_blockSeparationCurve_eq_zero`.
- **Miura maps and inverses**: `miuraMap`, `miuraInv`,
  `hbar_comp_miuraMap_eq_miuraParamForward`, `miuraInv_left_inv`,
  `h_comp_miuraInv_eq_miuraParamInverse`, `miuraInv_right_inv`.

## Source correspondence

From `main.tex` (Section 5):
- `\label{5.1}`, `\label{5.3}`: `blockPoly`,
  `blockSeparationCurve`, `blockSepMatrix`, `eq_of_blockSeparationCurve_eq_zero`.
- `\label{5.7}`, `\label{mapinv}`:
  `shiftedBlockPoly`, `shiftedBlockSeparationCurve`, `miuraParamForward`, `miuraParamInverse`,
  `shiftedBlockPoly_mul_pow_eq_blockPoly`, `shiftedBlockSeparationCurve_eq_scaled`.
- `\label{miura}`, `\label{minv}`: `miuraMap`, `miuraInv`,
  `hbar_comp_miuraMap_eq_miuraParamForward`, `miuraInv_left_inv`,
  `h_comp_miuraInv_eq_miuraParamInverse`, `miuraInv_right_inv`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics

section BlockCurves

/-- Single Benenti-type block polynomial $\psi_k(\lambda, a^{(k)}, c^{(k)})$. -/
def blockPoly (n_k : ℕ) {α : ℕ} (lam : ℝ) (a : Fin n_k → ℝ) (c : Fin α → ℝ) : ℝ :=
  (∑ j : Fin α, c j * lam ^ (n_k + j.val)) +
    ∑ i : Fin n_k, a i * lam ^ (n_k - 1 - i.val)

theorem blockPoly_def (n_k α : ℕ) :
    blockPoly n_k (α := α) = fun lam a c ↦
      (∑ j : Fin α, c j * lam ^ (n_k + j.val)) +
        ∑ i : Fin n_k, a i * lam ^ (n_k - 1 - i.val) := by
  unfold blockPoly; rfl

@[simp, grind =] theorem blockPoly_apply (n_k : ℕ) {α : ℕ} (lam : ℝ)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    blockPoly n_k lam a c =
      (∑ j : Fin α, c j * lam ^ (n_k + j.val)) +
        ∑ i : Fin n_k, a i * lam ^ (n_k - 1 - i.val) := by
  unfold blockPoly; rfl

/-- Block-type $(n+N)$-parameter algebraic separation curve. -/
def blockSeparationCurve {m α : ℕ} (blockLen : Fin m → ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (lam mu : ℝ) (a : (k : Fin m) → Fin (blockLen k) → ℝ)
    (c : Fin m → Fin α → ℝ) : ℝ :=
  φ₀ lam mu + ∑ k : Fin m, φ k lam mu * blockPoly (blockLen k) lam (a k) (c k)

theorem blockSeparationCurve_def {m α : ℕ} (blockLen : Fin m → ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ) :
    blockSeparationCurve blockLen (α := α) φ₀ φ = fun lam mu a c ↦
      φ₀ lam mu + ∑ k : Fin m, φ k lam mu * blockPoly (blockLen k) lam (a k) (c k) := by
  unfold blockSeparationCurve; rfl

@[simp, grind =] theorem blockSeparationCurve_apply {m α : ℕ} (blockLen : Fin m → ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (lam mu : ℝ) (a : (k : Fin m) → Fin (blockLen k) → ℝ)
    (c : Fin m → Fin α → ℝ) :
    blockSeparationCurve blockLen φ₀ φ lam mu a c =
      φ₀ lam mu + ∑ k : Fin m, φ k lam mu * blockPoly (blockLen k) lam (a k) (c k) := by
  unfold blockSeparationCurve; rfl

/-- The $s$-shifted block Laurent polynomial $\bar{\psi}_k(\bar{\lambda}, \bar{a}^{(k)},
\bar{c}^{(k)})$. -/
noncomputable def shiftedBlockPoly (n_k s : ℕ) {α : ℕ} (lam : ℝ)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) : ℝ :=
  (∑ j : Fin α, if s ≤ j.val then c j * lam ^ (n_k + j.val - s)
    else c j * (lam ^ (s - j.val))⁻¹) +
    ∑ i : Fin n_k, a i * lam ^ (n_k - 1 - i.val)

theorem shiftedBlockPoly_def (n_k s α : ℕ) :
    shiftedBlockPoly n_k s (α := α) = fun lam a c ↦
      (∑ j : Fin α, if s ≤ j.val then c j * lam ^ (n_k + j.val - s)
        else c j * (lam ^ (s - j.val))⁻¹) +
        ∑ i : Fin n_k, a i * lam ^ (n_k - 1 - i.val) := by
  unfold shiftedBlockPoly; rfl

@[grind =] theorem shiftedBlockPoly_apply (n_k s : ℕ) {α : ℕ} (lam : ℝ)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    shiftedBlockPoly n_k s lam a c =
      (∑ j : Fin α, if s ≤ j.val then c j * lam ^ (n_k + j.val - s)
        else c j * (lam ^ (s - j.val))⁻¹) +
        ∑ i : Fin n_k, a i * lam ^ (n_k - 1 - i.val) := by
  unfold shiftedBlockPoly; rfl

@[simp] theorem shiftedBlockPoly_zero (n_k : ℕ) {α : ℕ} (lam : ℝ)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    shiftedBlockPoly n_k 0 lam a c = blockPoly n_k lam a c := by
  simp [shiftedBlockPoly_apply, blockPoly_apply]

/-- The $s$-shifted block separation curve. -/
noncomputable def shiftedBlockSeparationCurve {m α : ℕ} (blockLen : Fin m → ℕ) (s : ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (lamBar muBar : ℝ) (aBar : (k : Fin m) → Fin (blockLen k) → ℝ)
    (cBar : Fin m → Fin α → ℝ) : ℝ :=
  φ₀ lamBar (lamBar ^ s * muBar) * (lamBar ^ s)⁻¹ +
    ∑ k : Fin m, φ k lamBar (lamBar ^ s * muBar) *
      shiftedBlockPoly (blockLen k) s lamBar (aBar k) (cBar k)

theorem shiftedBlockSeparationCurve_def {m α : ℕ} (blockLen : Fin m → ℕ) (s : ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ) :
    shiftedBlockSeparationCurve blockLen s (α := α) φ₀ φ = fun lamBar muBar aBar cBar ↦
      φ₀ lamBar (lamBar ^ s * muBar) * (lamBar ^ s)⁻¹ +
        ∑ k : Fin m, φ k lamBar (lamBar ^ s * muBar) *
          shiftedBlockPoly (blockLen k) s lamBar (aBar k) (cBar k) := by
  unfold shiftedBlockSeparationCurve; rfl

@[simp, grind =] theorem shiftedBlockSeparationCurve_apply {m α : ℕ} (blockLen : Fin m → ℕ)
    (s : ℕ) (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (lamBar muBar : ℝ) (aBar : (k : Fin m) → Fin (blockLen k) → ℝ)
    (cBar : Fin m → Fin α → ℝ) :
    shiftedBlockSeparationCurve blockLen s φ₀ φ lamBar muBar aBar cBar =
      φ₀ lamBar (lamBar ^ s * muBar) * (lamBar ^ s)⁻¹ +
        ∑ k : Fin m, φ k lamBar (lamBar ^ s * muBar) *
          shiftedBlockPoly (blockLen k) s lamBar (aBar k) (cBar k) := by
  unfold shiftedBlockSeparationCurve; rfl

/-- Forward parameter re-indexing $(a^{(k)}, c^{(k)}) \mapsto (\bar{a}^{(k)}, \bar{c}^{(k)})$. -/
def miuraParamForward (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) : (Fin n_k → ℝ) × (Fin α → ℝ) :=
  (fun i ↦ if _ : i.val < s then c ⟨s - 1 - i.val, by omega⟩
    else a ⟨i.val - s, by omega⟩,
   fun j ↦ if _ : j.val < s then a ⟨n_k - 1 - j.val, by omega⟩ else c j)

theorem miuraParamForward_def (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α) :
    miuraParamForward n_k α s hα hs = fun a c ↦
      (fun i ↦ if _ : i.val < s then c ⟨s - 1 - i.val, by omega⟩
        else a ⟨i.val - s, by omega⟩,
       fun j ↦ if _ : j.val < s then a ⟨n_k - 1 - j.val, by omega⟩ else c j) := by
  unfold miuraParamForward; rfl

@[grind =] theorem miuraParamForward_fst (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    (miuraParamForward n_k α s hα hs a c).1 =
      fun i ↦ if _ : i.val < s then c ⟨s - 1 - i.val, by omega⟩
        else a ⟨i.val - s, by omega⟩ := by
  unfold miuraParamForward; rfl

@[grind =] theorem miuraParamForward_snd (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    (miuraParamForward n_k α s hα hs a c).2 =
      fun j ↦ if _ : j.val < s then a ⟨n_k - 1 - j.val, by omega⟩ else c j := by
  unfold miuraParamForward; rfl

/-- Inverse parameter re-indexing $(\bar{a}^{(k)}, \bar{c}^{(k)}) \mapsto (a^{(k)}, c^{(k)})$. -/
def miuraParamInverse (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (aBar : Fin n_k → ℝ) (cBar : Fin α → ℝ) : (Fin n_k → ℝ) × (Fin α → ℝ) :=
  (fun i ↦ if _ : i.val < n_k - s then aBar ⟨i.val + s, by omega⟩
    else cBar ⟨n_k - 1 - i.val, by omega⟩,
   fun j ↦ if _ : j.val < s then aBar ⟨s - 1 - j.val, by omega⟩ else cBar j)

theorem miuraParamInverse_def (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α) :
    miuraParamInverse n_k α s hα hs = fun aBar cBar ↦
      (fun i ↦ if _ : i.val < n_k - s then aBar ⟨i.val + s, by omega⟩
        else cBar ⟨n_k - 1 - i.val, by omega⟩,
       fun j ↦ if _ : j.val < s then aBar ⟨s - 1 - j.val, by omega⟩ else cBar j) := by
  unfold miuraParamInverse; rfl

@[grind =] theorem miuraParamInverse_fst (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (aBar : Fin n_k → ℝ) (cBar : Fin α → ℝ) :
    (miuraParamInverse n_k α s hα hs aBar cBar).1 =
      fun i ↦ if _ : i.val < n_k - s then aBar ⟨i.val + s, by omega⟩
        else cBar ⟨n_k - 1 - i.val, by omega⟩ := by
  unfold miuraParamInverse; rfl

@[grind =] theorem miuraParamInverse_snd (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (aBar : Fin n_k → ℝ) (cBar : Fin α → ℝ) :
    (miuraParamInverse n_k α s hα hs aBar cBar).2 =
      fun j ↦ if _ : j.val < s then aBar ⟨s - 1 - j.val, by omega⟩ else cBar j := by
  unfold miuraParamInverse; rfl

@[simp] theorem miuraParamInverse_miuraParamForward (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    miuraParamInverse n_k α s hα hs
      (miuraParamForward n_k α s hα hs a c).1
      (miuraParamForward n_k α s hα hs a c).2 = (a, c) := by
  rw [miuraParamInverse_def]; dsimp only
  rw [miuraParamForward_fst, miuraParamForward_snd]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · have := i.isLt; dsimp only
    split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega)
  · have := j.isLt; dsimp only
    split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega) | rfl

@[simp] theorem miuraParamForward_miuraParamInverse (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    (aBar : Fin n_k → ℝ) (cBar : Fin α → ℝ) :
    miuraParamForward n_k α s hα hs
      (miuraParamInverse n_k α s hα hs aBar cBar).1
      (miuraParamInverse n_k α s hα hs aBar cBar).2 = (aBar, cBar) := by
  rw [miuraParamForward_def]; dsimp only
  rw [miuraParamInverse_fst, miuraParamInverse_snd]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · have := i.isLt; dsimp only
    split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega)
  · have := j.isLt; dsimp only
    split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega) | rfl

private lemma finset_sum_fin_rev_lt {a b s : ℕ} (hsa : s ≤ a) (hsb : s ≤ b) (f : ℕ → ℝ) :
    (∑ i : Fin a, if i.val < s then f i.val else 0) =
      ∑ j : Fin b, if j.val < s then f (s - 1 - j.val) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (i : Fin a) hi ↦
      (⟨s - 1 - i.val, by simp at hi; omega⟩ : Fin b))
    (fun i hi ↦ by simp at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      simp at hi₁ hi₂
      have hv := congrArg Fin.val heq; simp only at hv
      apply Fin.ext; omega)
    (fun j hj ↦ by
      simp at hj
      exact ⟨⟨s - 1 - j.val, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
    (fun i hi ↦ by simp at hi; congr 1; dsimp only; omega)

/-- Polynomial scaling identity: for $\lambda \ne 0$, multiplying the $s$-shifted block Laurent
polynomial $\bar{\psi}_k(\lambda, \bar{a}, \bar{c})$ by $\lambda^s$ recovers
$\psi_k(\lambda, a, c)$. -/
theorem shiftedBlockPoly_mul_pow_eq_blockPoly (n_k α s : ℕ) (hα : α ≤ n_k) (hs : s ≤ α)
    {lam : ℝ} (hlam : lam ≠ 0) (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    let p := miuraParamForward n_k α s hα hs a c
    shiftedBlockPoly n_k s lam p.1 p.2 * lam ^ s = blockPoly n_k lam a c := by
  dsimp only
  rw [miuraParamForward_fst, miuraParamForward_snd, shiftedBlockPoly_apply, blockPoly_apply,
    add_mul, Finset.sum_mul, Finset.sum_mul]
  have h1 : (∑ j : Fin α,
      (if s ≤ j.val then (if _ : j.val < s then a ⟨n_k - 1 - j.val, by omega⟩ else c j) *
          lam ^ (n_k + j.val - s)
        else (if _ : j.val < s then a ⟨n_k - 1 - j.val, by omega⟩ else c j) *
          (lam ^ (s - j.val))⁻¹) * lam ^ s) =
      (∑ j : Fin α, if j.val < s then a ⟨n_k - 1 - j.val, by omega⟩ * lam ^ j.val else 0) +
      (∑ j : Fin α, if s ≤ j.val then c j * lam ^ (n_k + j.val) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < s
    · have hpow : lam ^ s = lam ^ (s - j.val) * lam ^ j.val := by
        rw [← pow_add]; congr 1; omega
      simp only [hj, ↓reduceDIte, show ¬ (s ≤ j.val) by omega, ↓reduceIte, add_zero, hpow]
      rw [mul_assoc, ← mul_assoc _ (lam ^ (s - j.val)),
        inv_mul_cancel₀ (pow_ne_zero _ hlam), one_mul]
    · have hpow : lam ^ (n_k + j.val - s) * lam ^ s = lam ^ (n_k + j.val) := by
        rw [← pow_add]; congr 1; omega
      simp only [hj, ↓reduceDIte, show s ≤ j.val by omega, ↓reduceIte, zero_add, mul_assoc, hpow]
  have h2 : (∑ i : Fin n_k,
      (if _ : i.val < s then c ⟨s - 1 - i.val, by have := i.isLt; omega⟩
        else a ⟨i.val - s, by have := i.isLt; omega⟩) *
        lam ^ (n_k - 1 - i.val) * lam ^ s) =
      (∑ i : Fin n_k, if hi : i.val < s then
        c ⟨s - 1 - i.val, by have := i.isLt; omega⟩ * lam ^ (n_k + (s - 1 - i.val)) else 0) +
      (∑ i : Fin n_k, if s ≤ i.val then
        a ⟨i.val - s, by have := i.isLt; omega⟩ * lam ^ (n_k - 1 - (i.val - s)) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; have := i.isLt
    by_cases hi : i.val < s
    · have hpow : lam ^ (n_k - 1 - i.val) * lam ^ s = lam ^ (n_k + (s - 1 - i.val)) := by
        rw [← pow_add]; congr 1; omega
      simp only [hi, ↓reduceDIte, ↓reduceIte, show ¬ (s ≤ i.val) by omega, add_zero,
        mul_assoc, hpow]
    · have hpow : lam ^ (n_k - 1 - i.val) * lam ^ s = lam ^ (n_k - 1 - (i.val - s)) := by
        rw [← pow_add]; congr 1; omega
      simp only [hi, ↓reduceDIte, ↓reduceIte, show s ≤ i.val by omega, zero_add, mul_assoc, hpow]
  have ha_rev :
      (∑ j : Fin α, if j.val < s then a ⟨n_k - 1 - j.val, by omega⟩ * lam ^ j.val else 0) =
      ∑ r : Fin n_k, if n_k - s ≤ r.val then a r * lam ^ (n_k - 1 - r.val) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (j : Fin α) _ ↦ (⟨n_k - 1 - j.val, by have := j.isLt; omega⟩ : Fin n_k))
      (fun j hj ↦ by simp at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        simp at hj₁ hj₂
        have hv := congrArg Fin.val heq; dsimp only at hv
        apply Fin.ext; omega)
      (fun r hr ↦ by
        simp at hr
        exact ⟨⟨n_k - 1 - r.val, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
      (fun j hj ↦ by simp at hj; congr 1; congr 1; dsimp only; omega)
  have ha_shift : (∑ i : Fin n_k, if s ≤ i.val then
      a ⟨i.val - s, by have := i.isLt; omega⟩ * lam ^ (n_k - 1 - (i.val - s)) else 0) =
      ∑ r : Fin n_k, if r.val < n_k - s then a r * lam ^ (n_k - 1 - r.val) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (i : Fin n_k) _ ↦ (⟨i.val - s, by have := i.isLt; omega⟩ : Fin n_k))
      (fun i hi ↦ by simp at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp at hi₁ hi₂
        have hv := congrArg Fin.val heq; dsimp only at hv
        apply Fin.ext; omega)
      (fun r hr ↦ by
        simp at hr
        exact ⟨⟨r.val + s, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  have hc_rev : (∑ i : Fin n_k, if hi : i.val < s then
      c ⟨s - 1 - i.val, by have := i.isLt; omega⟩ * lam ^ (n_k + (s - 1 - i.val)) else 0) =
      ∑ j : Fin α, if j.val < s then c j * lam ^ (n_k + j.val) else 0 := by
    let f : ℕ → ℝ := fun idx ↦ if h : idx < α then c ⟨idx, h⟩ * lam ^ (n_k + idx) else 0
    have h1' : (∑ i : Fin n_k, if hi : i.val < s then
        c ⟨s - 1 - i.val, by have := i.isLt; omega⟩ * lam ^ (n_k + (s - 1 - i.val)) else 0) =
        ∑ i : Fin n_k, if i.val < s then f (s - 1 - i.val) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i.val < s
        · simp [f, hi, show s - 1 - i.val < α by omega]
        · simp [hi]
    rw [h1', ← finset_sum_fin_rev_lt hs (by omega : s ≤ n_k) f]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.val < s
      · simp [f, hj, j.isLt]
      · simp [hj]
  have ha_tot :
      (∑ r : Fin n_k, if n_k - s ≤ r.val then a r * lam ^ (n_k - 1 - r.val) else 0) +
      (∑ r : Fin n_k, if r.val < n_k - s then a r * lam ^ (n_k - 1 - r.val) else 0) =
      ∑ r : Fin n_k, a r * lam ^ (n_k - 1 - r.val) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : n_k - s ≤ r.val <;>
      simp [hr, show ¬ (r.val < n_k - s) ↔ n_k - s ≤ r.val by omega]
  have hc_tot : (∑ j : Fin α, if j.val < s then c j * lam ^ (n_k + j.val) else 0) +
      (∑ j : Fin α, if s ≤ j.val then c j * lam ^ (n_k + j.val) else 0) =
      ∑ j : Fin α, c j * lam ^ (n_k + j.val) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < s <;> simp [hj, show ¬ (s ≤ j.val) ↔ j.val < s by omega]
  rw [h1, h2, ha_rev, ha_shift, hc_rev]; linarith

/-- Algebraic scaling law between the $s$-shifted and unshifted block separation curves. -/
theorem shiftedBlockSeparationCurve_eq_scaled {m α : ℕ} (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ)
    (a : (k : Fin m) → Fin (blockLen k) → ℝ) (c : Fin m → Fin α → ℝ) :
    shiftedBlockSeparationCurve blockLen s φ₀ φ lam ((lam ^ s)⁻¹ * mu)
      (fun k ↦ (miuraParamForward (blockLen k) α s (hα k) hs (a k) (c k)).1)
      (fun k ↦ (miuraParamForward (blockLen k) α s (hα k) hs (a k) (c k)).2) =
    blockSeparationCurve blockLen φ₀ φ lam mu a c * (lam ^ s)⁻¹ := by
  have hne : lam ^ s ≠ 0 := pow_ne_zero s hlam
  have hmu : lam ^ s * ((lam ^ s)⁻¹ * mu) = mu := by
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [shiftedBlockSeparationCurve_apply, blockSeparationCurve_apply, hmu, add_mul, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpoly :=
    shiftedBlockPoly_mul_pow_eq_blockPoly (blockLen k) α s (hα k) hs hlam (a k) (c k)
  calc φ k lam mu * shiftedBlockPoly (blockLen k) s lam
        (miuraParamForward (blockLen k) α s (hα k) hs (a k) (c k)).1
        (miuraParamForward (blockLen k) α s (hα k) hs (a k) (c k)).2
      = φ k lam mu * (shiftedBlockPoly (blockLen k) s lam
          (miuraParamForward (blockLen k) α s (hα k) hs (a k) (c k)).1
          (miuraParamForward (blockLen k) α s (hα k) hs (a k) (c k)).2 * lam ^ s) *
          (lam ^ s)⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = φ k lam mu * blockPoly (blockLen k) lam (a k) (c k) * (lam ^ s)⁻¹ := by rw [hpoly]

end BlockCurves

section MiuraMaps

variable {n m α : ℕ}

/-- Equivalence between block indices `(k, r)` (`k : Fin m`, `r : Fin (blockLen k)`) and `Fin n`
when `∑ k, blockLen k = n`. -/
noncomputable def blockIdxEquiv (blockLen : Fin m → ℕ) (hsum : ∑ k : Fin m, blockLen k = n) :
    (Σ k : Fin m, Fin (blockLen k)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hsum])

/-- The $n \times n$ block separation matrix
$S_{i, (k, r)}(\xi) = \varphi_k(\lambda_i(\xi), \mu_i(\xi)) \lambda_i(\xi)^{n_k - 1 - r}$. -/
noncomputable def blockSepMatrix (blockLen : Fin m → ℕ) (hsum : ∑ k : Fin m, blockLen k = n)
    (φ : Fin m → ℝ → ℝ → ℝ) (ξ : Fin ((n + n) + m * α) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i idx ↦
    let kr := (blockIdxEquiv blockLen hsum).symm idx
    φ kr.1 (extLamCoord i ξ) (extMuCoord i ξ) * extLamCoord i ξ ^ (blockLen kr.1 - 1 - kr.2.val)

theorem blockSepMatrix_def (blockLen : Fin m → ℕ) (hsum : ∑ k : Fin m, blockLen k = n)
    (φ : Fin m → ℝ → ℝ → ℝ) :
    blockSepMatrix (α := α) blockLen hsum φ = fun ξ ↦ Matrix.of fun i idx ↦
      let kr := (blockIdxEquiv blockLen hsum).symm idx
      φ kr.1 (extLamCoord i ξ) (extMuCoord i ξ) *
        extLamCoord i ξ ^ (blockLen kr.1 - 1 - kr.2.val) := by
  unfold blockSepMatrix; rfl

@[simp, grind =] theorem blockSepMatrix_apply (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (φ : Fin m → ℝ → ℝ → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (i idx : Fin n) :
    blockSepMatrix blockLen hsum φ ξ i idx =
      let kr := (blockIdxEquiv blockLen hsum).symm idx
      φ kr.1 (extLamCoord i ξ) (extMuCoord i ξ) *
        extLamCoord i ξ ^ (blockLen kr.1 - 1 - kr.2.val) := by
  unfold blockSepMatrix; rfl

/-- Linear system reduction: multiplying `blockSepMatrix` by a block vector `v` computes
$\sum_{k=1}^m \varphi_k(\lambda_i, \mu_i) \sum_{r=0}^{n_k-1} v_r^{(k)} \lambda_i^{n_k-1-r}$. -/
theorem blockSepMatrix_mulVec_apply (blockLen : Fin m → ℕ) (hsum : ∑ k : Fin m, blockLen k = n)
    (φ : Fin m → ℝ → ℝ → ℝ) (ξ : Fin ((n + n) + m * α) → ℝ)
    (v : (k : Fin m) → Fin (blockLen k) → ℝ) (i : Fin n) :
    (blockSepMatrix blockLen hsum φ ξ).mulVec
      (fun idx ↦ let kr := (blockIdxEquiv blockLen hsum).symm idx; v kr.1 kr.2) i =
    ∑ k : Fin m, φ k (extLamCoord i ξ) (extMuCoord i ξ) *
      ∑ r : Fin (blockLen k), v k r * extLamCoord i ξ ^ (blockLen k - 1 - r.val) := by
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_equiv (blockIdxEquiv blockLen hsum).symm _
      (fun kr : Σ k : Fin m, Fin (blockLen k) ↦ φ kr.1 (extLamCoord i ξ) (extMuCoord i ξ) *
        extLamCoord i ξ ^ (blockLen kr.1 - 1 - kr.2.val) * v kr.1 kr.2)
      (fun idx ↦ by simp [blockSepMatrix_apply]),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Non-degeneracy of `blockSepMatrix` implies uniqueness of block vectors solving the same
linear system. -/
theorem block_eq_of_blockSepMatrix_mulVec_eq (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (φ : Fin m → ℝ → ℝ → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    {v w : (k : Fin m) → Fin (blockLen k) → ℝ}
    (heq : ∀ i : Fin n,
      (∑ k : Fin m, φ k (extLamCoord i ξ) (extMuCoord i ξ) *
        ∑ r : Fin (blockLen k), v k r * extLamCoord i ξ ^ (blockLen k - 1 - r.val)) =
      (∑ k : Fin m, φ k (extLamCoord i ξ) (extMuCoord i ξ) *
        ∑ r : Fin (blockLen k), w k r * extLamCoord i ξ ^ (blockLen k - 1 - r.val))) :
    v = w := by
  have hinv := Matrix.nonsing_inv_mul (blockSepMatrix blockLen hsum φ ξ) hdet
  have hmul : (blockSepMatrix blockLen hsum φ ξ).mulVec
      (fun idx ↦ let kr := (blockIdxEquiv blockLen hsum).symm idx; v kr.1 kr.2) =
      (blockSepMatrix blockLen hsum φ ξ).mulVec
      (fun idx ↦ let kr := (blockIdxEquiv blockLen hsum).symm idx; w kr.1 kr.2) := by
    ext i; rw [blockSepMatrix_mulVec_apply, blockSepMatrix_mulVec_apply, heq i]
  have hvec : (fun idx ↦ let kr := (blockIdxEquiv blockLen hsum).symm idx; v kr.1 kr.2) =
      (fun idx ↦ let kr := (blockIdxEquiv blockLen hsum).symm idx; w kr.1 kr.2) := by
    simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using
      congrArg ((blockSepMatrix blockLen hsum φ ξ)⁻¹).mulVec hmul
  funext k r
  have hpt := congrFun hvec ((blockIdxEquiv blockLen hsum) ⟨k, r⟩)
  dsimp only at hpt; rwa [Equiv.symm_apply_apply] at hpt

/-- Uniqueness of parameters $a$ solving the block separation equations. -/
theorem eq_of_blockSeparationCurve_eq_zero (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (c : Fin m → Fin α → ℝ) {a₁ a₂ : (k : Fin m) → Fin (blockLen k) → ℝ}
    (ha₁ : ∀ i : Fin n,
      blockSeparationCurve blockLen φ₀ φ (extLamCoord i ξ) (extMuCoord i ξ) a₁ c = 0)
    (ha₂ : ∀ i : Fin n,
      blockSeparationCurve blockLen φ₀ φ (extLamCoord i ξ) (extMuCoord i ξ) a₂ c = 0) :
    a₁ = a₂ := by
  refine block_eq_of_blockSepMatrix_mulVec_eq blockLen hsum φ hdet fun i ↦ ?_
  have h1 := ha₁ i; have h2 := ha₂ i
  simp only [blockSeparationCurve_apply, blockPoly_apply, mul_add, Finset.sum_add_distrib] at h1 h2
  linarith

/-- Finite-dimensional Miura map $\mathfrak{M}_s : \mathcal{M} \to \mathcal{M}$. -/
noncomputable def miuraMap (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k)
    (s : ℕ) (_hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) : Fin ((n + n) + m * α) → ℝ :=
  extPhaseCoord (fun p ↦ extLamCoord p ξ) (fun p ↦ (extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ)
    (fun k j ↦ if j.val < s then
      h k ⟨blockLen k - 1 - j.val, by have := hα k; omega⟩ ξ else extCasimirCoord k j ξ)

theorem miuraMap_def (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ) :
    miuraMap blockLen hα s hs h = fun ξ ↦ extPhaseCoord
      (fun p ↦ extLamCoord p ξ) (fun p ↦ (extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ)
      (fun k j ↦ if j.val < s then
        h k ⟨blockLen k - 1 - j.val, by have := hα k; omega⟩ ξ else extCasimirCoord k j ξ) := by
  unfold miuraMap; rfl

@[simp, grind =] theorem extLamCoord_miuraMap (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    extLamCoord p (miuraMap blockLen hα s hs h ξ) = extLamCoord p ξ := by
  rw [miuraMap_def, extLamCoord_extPhaseCoord]

@[simp, grind =] theorem extMuCoord_miuraMap (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    extMuCoord p (miuraMap blockLen hα s hs h ξ) = (extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ := by
  rw [miuraMap_def, extMuCoord_extPhaseCoord]

@[simp, grind =] theorem extCasimirCoord_miuraMap (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (k : Fin m) (j : Fin α) :
    extCasimirCoord k j (miuraMap blockLen hα s hs h ξ) =
      if j.val < s then h k ⟨blockLen k - 1 - j.val, by have := hα k; omega⟩ ξ
      else extCasimirCoord k j ξ := by
  rw [miuraMap_def, extCasimirCoord_extPhaseCoord]

/-- Inverse finite-dimensional Miura map $\mathfrak{M}_s^{-1} : \mathcal{M} \to \mathcal{M}$. -/
noncomputable def miuraInv (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k)
    (s : ℕ) (_hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar : Fin ((n + n) + m * α) → ℝ) : Fin ((n + n) + m * α) → ℝ :=
  extPhaseCoord (fun p ↦ extLamCoord p ξBar) (fun p ↦ extLamCoord p ξBar ^ s * extMuCoord p ξBar)
    (fun k j ↦ if j.val < s then
      hbar k ⟨s - 1 - j.val, by have := hα k; omega⟩ ξBar else extCasimirCoord k j ξBar)

theorem miuraInv_def (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ) :
    miuraInv blockLen hα s hs hbar = fun ξBar ↦ extPhaseCoord
      (fun p ↦ extLamCoord p ξBar) (fun p ↦ extLamCoord p ξBar ^ s * extMuCoord p ξBar)
      (fun k j ↦ if j.val < s then
        hbar k ⟨s - 1 - j.val, by have := hα k; omega⟩ ξBar else extCasimirCoord k j ξBar) := by
  unfold miuraInv; rfl

@[simp, grind =] theorem extLamCoord_miuraInv (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    extLamCoord p (miuraInv blockLen hα s hs hbar ξBar) = extLamCoord p ξBar := by
  rw [miuraInv_def, extLamCoord_extPhaseCoord]

@[simp, grind =] theorem extMuCoord_miuraInv (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    extMuCoord p (miuraInv blockLen hα s hs hbar ξBar) =
      extLamCoord p ξBar ^ s * extMuCoord p ξBar := by
  rw [miuraInv_def, extMuCoord_extPhaseCoord]

@[simp, grind =] theorem extCasimirCoord_miuraInv (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar : Fin ((n + n) + m * α) → ℝ) (k : Fin m) (j : Fin α) :
    extCasimirCoord k j (miuraInv blockLen hα s hs hbar ξBar) =
      if j.val < s then hbar k ⟨s - 1 - j.val, by have := hα k; omega⟩ ξBar
      else extCasimirCoord k j ξBar := by
  rw [miuraInv_def, extCasimirCoord_extPhaseCoord]

/-- Hamiltonian transformation law under $\mathfrak{M}_s$. -/
theorem hbar_comp_miuraMap_eq_miuraParamForward (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hcurve : ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i ξ) (extMuCoord i ξ) (fun k r ↦ h k r ξ)
      (fun k j ↦ extCasimirCoord k j ξ) = 0)
    (hbar_curve : ∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
      (extLamCoord i (miuraMap blockLen hα s hs h ξ))
      (extMuCoord i (miuraMap blockLen hα s hs h ξ))
      (fun k r ↦ hbar k r (miuraMap blockLen hα s hs h ξ))
      (fun k j ↦ extCasimirCoord k j (miuraMap blockLen hα s hs h ξ)) = 0) :
    (fun k r ↦ hbar k r (miuraMap blockLen hα s hs h ξ)) =
      fun k ↦ (miuraParamForward (blockLen k) α s (hα k) hs
        (fun r ↦ h k r ξ) (fun j ↦ extCasimirCoord k j ξ)).1 := by
  refine block_eq_of_blockSepMatrix_mulVec_eq blockLen hsum φ hdet fun i ↦ ?_
  have h1 := hbar_curve i
  have h2 := shiftedBlockSeparationCurve_eq_scaled blockLen hα s hs φ₀ φ (hlam i)
    (extMuCoord i ξ) (fun k r ↦ h k r ξ) (fun k j ↦ extCasimirCoord k j ξ)
  rw [hcurve i, zero_mul] at h2
  have hc_eq : (fun k j ↦ extCasimirCoord k j (miuraMap blockLen hα s hs h ξ)) =
      fun k ↦ (miuraParamForward (blockLen k) α s (hα k) hs
        (fun r ↦ h k r ξ) (fun j ↦ extCasimirCoord k j ξ)).2 := by
    funext k j; rw [extCasimirCoord_miuraMap, miuraParamForward_snd]
    by_cases hj : j.val < s <;> simp [hj]
  have hmu : extLamCoord i ξ ^ s * ((extLamCoord i ξ ^ s)⁻¹ * extMuCoord i ξ) =
      extMuCoord i ξ := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero s (hlam i)), one_mul]
  rw [hc_eq] at h1
  simp only [extLamCoord_miuraMap, extMuCoord_miuraMap, hmu, shiftedBlockSeparationCurve_apply,
    shiftedBlockPoly_apply, mul_add, Finset.sum_add_distrib] at h1 h2
  linarith

/-- Left inverse identity: $\mathfrak{M}_s^{-1}(\mathfrak{M}_s(\xi)) = \xi$. -/
theorem miuraInv_left_inv (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hcurve : ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i ξ) (extMuCoord i ξ) (fun k r ↦ h k r ξ)
      (fun k j ↦ extCasimirCoord k j ξ) = 0)
    (hbar_curve : ∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
      (extLamCoord i (miuraMap blockLen hα s hs h ξ))
      (extMuCoord i (miuraMap blockLen hα s hs h ξ))
      (fun k r ↦ hbar k r (miuraMap blockLen hα s hs h ξ))
      (fun k j ↦ extCasimirCoord k j (miuraMap blockLen hα s hs h ξ)) = 0) :
    miuraInv blockLen hα s hs hbar (miuraMap blockLen hα s hs h ξ) = ξ := by
  have hbar_eq := hbar_comp_miuraMap_eq_miuraParamForward blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hcurve hbar_curve
  rw [miuraInv_def]; dsimp only
  have hmu_fn : (fun p ↦ extLamCoord p (miuraMap blockLen hα s hs h ξ) ^ s *
      extMuCoord p (miuraMap blockLen hα s hs h ξ)) = fun p ↦ extMuCoord p ξ :=
    funext fun p ↦ by
      rw [extLamCoord_miuraMap, extMuCoord_miuraMap, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero s (hlam p)), one_mul]
  have hc_fn : (fun k j ↦ if j.val < s then
        hbar k ⟨s - 1 - j.val, by have := hα k; omega⟩ (miuraMap blockLen hα s hs h ξ)
      else extCasimirCoord k j (miuraMap blockLen hα s hs h ξ)) =
      fun k j ↦ extCasimirCoord k j ξ := funext fun k ↦ funext fun j ↦ by
    by_cases hj : j.val < s
    · simp only [hj, ↓reduceIte, ↓reduceDIte, congrFun (congrFun hbar_eq k) _,
        miuraParamForward_fst, show s - 1 - j.val < s by omega]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [hj, ↓reduceIte, extCasimirCoord_miuraMap]
  rw [hmu_fn, hc_fn]
  simp only [extLamCoord_miuraMap, extPhaseCoord_extLam_extMu_extCasimir]

/-- Hamiltonian transformation law under $\mathfrak{M}_s^{-1}$. -/
theorem h_comp_miuraInv_eq_miuraParamInverse (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ} (hlamBar : ∀ p : Fin n, extLamCoord p ξBar ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ (miuraInv blockLen hα s hs hbar ξBar)).det)
    (hbar_curve : ∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
      (extLamCoord i ξBar) (extMuCoord i ξBar) (fun k r ↦ hbar k r ξBar)
      (fun k j ↦ extCasimirCoord k j ξBar) = 0)
    (hcurve : ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i (miuraInv blockLen hα s hs hbar ξBar))
      (extMuCoord i (miuraInv blockLen hα s hs hbar ξBar))
      (fun k r ↦ h k r (miuraInv blockLen hα s hs hbar ξBar))
      (fun k j ↦ extCasimirCoord k j (miuraInv blockLen hα s hs hbar ξBar)) = 0) :
    (fun k r ↦ h k r (miuraInv blockLen hα s hs hbar ξBar)) =
      fun k ↦ (miuraParamInverse (blockLen k) α s (hα k) hs
        (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)).1 := by
  refine eq_of_blockSeparationCurve_eq_zero blockLen hsum φ₀ φ hdet
    (fun k j ↦ extCasimirCoord k j (miuraInv blockLen hα s hs hbar ξBar)) hcurve fun i ↦ ?_
  have h2 := shiftedBlockSeparationCurve_eq_scaled blockLen hα s hs φ₀ φ (hlamBar i)
    (extLamCoord i ξBar ^ s * extMuCoord i ξBar)
    (fun k ↦ (miuraParamInverse (blockLen k) α s (hα k) hs
      (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)).1)
    (fun k ↦ (miuraParamInverse (blockLen k) α s (hα k) hs
      (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)).2)
  have hfwd : ∀ k, miuraParamForward (blockLen k) α s (hα k) hs
      (miuraParamInverse (blockLen k) α s (hα k) hs
        (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)).1
      (miuraParamInverse (blockLen k) α s (hα k) hs
        (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)).2 =
      (fun r ↦ hbar k r ξBar, fun j ↦ extCasimirCoord k j ξBar) :=
    fun k ↦ miuraParamForward_miuraParamInverse (blockLen k) α s (hα k) hs
      (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)
  have hmu : (extLamCoord i ξBar ^ s)⁻¹ * (extLamCoord i ξBar ^ s * extMuCoord i ξBar) =
      extMuCoord i ξBar := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero s (hlamBar i)), one_mul]
  have hc_inv : (fun k j ↦ extCasimirCoord k j (miuraInv blockLen hα s hs hbar ξBar)) =
      fun k ↦ (miuraParamInverse (blockLen k) α s (hα k) hs
        (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)).2 := by
    funext k j; rw [extCasimirCoord_miuraInv, miuraParamInverse_snd]
    by_cases hj : j.val < s <;> simp [hj]
  simp only [hfwd, hmu, hbar_curve i] at h2
  have hzero :=
    (mul_eq_zero.mp h2.symm).resolve_right (inv_ne_zero (pow_ne_zero s (hlamBar i)))
  simpa only [extLamCoord_miuraInv, extMuCoord_miuraInv, hc_inv] using hzero

/-- Right inverse identity: $\mathfrak{M}_s(\mathfrak{M}_s^{-1}(\bar{\xi})) = \bar{\xi}$. -/
theorem miuraInv_right_inv (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ} (hlamBar : ∀ p : Fin n, extLamCoord p ξBar ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ (miuraInv blockLen hα s hs hbar ξBar)).det)
    (hbar_curve : ∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
      (extLamCoord i ξBar) (extMuCoord i ξBar) (fun k r ↦ hbar k r ξBar)
      (fun k j ↦ extCasimirCoord k j ξBar) = 0)
    (hcurve : ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i (miuraInv blockLen hα s hs hbar ξBar))
      (extMuCoord i (miuraInv blockLen hα s hs hbar ξBar))
      (fun k r ↦ h k r (miuraInv blockLen hα s hs hbar ξBar))
      (fun k j ↦ extCasimirCoord k j (miuraInv blockLen hα s hs hbar ξBar)) = 0) :
    miuraMap blockLen hα s hs h (miuraInv blockLen hα s hs hbar ξBar) = ξBar := by
  have h_eq := h_comp_miuraInv_eq_miuraParamInverse blockLen hsum hα s hs φ₀ φ h hbar
    hlamBar hdet hbar_curve hcurve
  rw [miuraMap_def]; dsimp only
  have hmu_fn : (fun p ↦ (extLamCoord p (miuraInv blockLen hα s hs hbar ξBar) ^ s)⁻¹ *
      extMuCoord p (miuraInv blockLen hα s hs hbar ξBar)) = fun p ↦ extMuCoord p ξBar :=
    funext fun p ↦ by
      rw [extLamCoord_miuraInv, extMuCoord_miuraInv, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero s (hlamBar p)), one_mul]
  have hc_fn : (fun k j ↦ if j.val < s then
        h k ⟨blockLen k - 1 - j.val, by have := hα k; omega⟩
          (miuraInv blockLen hα s hs hbar ξBar)
      else extCasimirCoord k j (miuraInv blockLen hα s hs hbar ξBar)) =
      fun k j ↦ extCasimirCoord k j ξBar := funext fun k ↦ funext fun j ↦ by
    have := hα k
    by_cases hj : j.val < s
    · simp only [hj, ↓reduceIte, ↓reduceDIte, congrFun (congrFun h_eq k) _,
        miuraParamInverse_fst, show ¬ (blockLen k - 1 - j.val < blockLen k - s) by omega]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [hj, ↓reduceIte, extCasimirCoord_miuraInv]
  rw [hmu_fn, hc_fn]
  simp only [extLamCoord_miuraInv, extPhaseCoord_extLam_extMu_extCasimir]

end MiuraMaps

end Papers.arxiv_2401_04673
