module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stephan Mertens, "Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph",
arXiv:2408.08053 (v1), https://arxiv.org/abs/2408.08053. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2408_08053.TransferMatrix
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Signature Counts, Symmetries, and Explicit Domination Polynomials

Exact enumeration of row and cyclic signatures, Pell-type recurrences and closed forms, reflection
symmetry, matrix-trace derivation of cyclic signature counts, small domination polynomials, and
counterexamples to statement discrepancies in `arXiv:2408.08053v1`.

## Main declarations

- **Signature counts & Pell recurrence**: `gridSigCount`, `cylSigCount`, `gridSigCountEnding`,
  `gridSigCount_add_two`, `pell_recurrence_eq_real`, `gridSigCount_eq_real`,
  `cylSigCount_lt_gridSigCount`, `paper_pell_APlus_counterexample`.
- **Reflection symmetry**: `gridSigRevEquiv`, `gridSigRevFixedEquiv`,
  `card_fixedPoints_gridSigRevEquiv`, `gridSigReflSetoid`, `gridSigReflOrbits`,
  `two_mul_card_gridSigReflOrbits`, `two_mul_card_quotient_gridSigReflSetoid`,
  `card_quotient_gridSigReflSetoid_eq_real`.
- **Cyclic signature trace & recurrence**: `validPairMatrix`, `validPairMatrix_cube`,
  `cylSigCount_eq_trace`, `cylSigCount_recurrence`, `cyclic_recurrence_eq_real`,
  `trace_validPairMatrix_pow_eq_real`, `cylSigCount_eq_real`, `cylSigCountEnd`,
  `paper_cyclic_proof_1_counterexample_two`, `paper_cyclic_proof_1_counterexample_four`,
  `paper_cyclic_proof_2_counterexample`.
- **Domination polynomials & errata**: `dominationNumber_gridGraph_four_four`,
  `dominationCount_gridGraph_four_four_four`, `dominationCount_gridGraph_four_four_four_ne_twenty`,
  `card_dominatingFinsets_torusGraph_three_six_lt_sq`,
  `card_dominatingFinsets_cylinderGraph_six_one_lt_sq`, `dominationPolynomial_gridGraph_one_one`,
  `dominationPolynomial_gridGraph_two_two`, `dominationPolynomial_cylinderGraph_two_two`,
  `dominationPolynomial_torusGraph_two_two`, `dominationPolynomial_kingGraph_two_two`,
  `dominationNumber_kingGraph_three_three`, `dominationCount_kingGraph_three_three_one`,
  `dominationNumber_gridGraph_three_three`, `dominationCount_gridGraph_three_three_three`.

## Source correspondence

Corresponds to `grid_dominance.tex` (`arXiv:2408.08053v1`):
`\label{sec:transfermatrix}` (`\label{eq:a_signatures}`, `\label{eq:c_signatures}`, line 306),
`\label{sec:growthrate}` (`\label{eq:fekete}`–`\label{eq:def-growth-rate-m}`),
`\label{sec:n_signatures}` (`\label{eq:pell}`, `\label{eq:pell-solution}`,
`\label{eq:a_row_signatures_reflection}`, `\label{eq:cyclic-recurrence}`, `\label{eq:1}`,
`\label{eq:cyclic-base-cases}`), and `\label{sec:showcase}`
(`\label{tab:nxn-grid}`–`\label{tab:nxn-king}`).
-/

@[expose] public section

namespace Papers.arxiv_2408_08053

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. Exact Signature Counts and Pell Recurrence -/

section SignatureCounts

/-- The number `a(m)` of grid signatures of length `m`. -/
def gridSigCount (m : ℕ) : ℕ := Fintype.card (GridSignature m)

lemma gridSigCount_def (m : ℕ) : gridSigCount m = Fintype.card (GridSignature m) := rfl

/-- The number `\overline{a}(m)` of cyclic signatures of length `m`. -/
def cylSigCount (m : ℕ) : ℕ := Fintype.card (CyclicSignature m)

lemma cylSigCount_def (m : ℕ) : cylSigCount m = Fintype.card (CyclicSignature m) := rfl

/-- The number `a_s(m)` of grid signatures of length `m` ending with vertex state `s`
(zero when `m = 0`). -/
def gridSigCountEnding (s : VertexState) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (Finset.univ.filter fun σ : GridSignature (m + 1) ↦ σ.1 (Fin.last m) = s).card

lemma gridSigCountEnding_zero (s : VertexState) : gridSigCountEnding s 0 = 0 := rfl

lemma gridSigCountEnding_succ (s : VertexState) (m : ℕ) :
    gridSigCountEnding s (m + 1) =
      (Finset.univ.filter fun σ : GridSignature (m + 1) ↦ σ.1 (Fin.last m) = s).card := rfl

private lemma snoc_init_last {m : ℕ} (σ : Fin (m + 1) → VertexState) :
    Fin.snoc (Fin.init σ) (σ (Fin.last m)) = σ := by
  ext i; refine Fin.lastCases (Fin.snoc_last _ _) (fun j ↦ ?_) i; rw [Fin.snoc_castSucc]; rfl

private lemma snoc_apply_lt {m : ℕ} (τ : Fin (m + 1) → VertexState) (s : VertexState)
    (i : Fin (m + 2)) (hi : i.1 < m + 1) :
    (Fin.snoc τ s : Fin (m + 2) → VertexState) i = τ ⟨i.1, hi⟩ := by
  conv_lhs => rw [show i = (⟨i.1, hi⟩ : Fin (m + 1)).castSucc from Fin.ext rfl]
  rw [Fin.snoc_castSucc]

private lemma isGridSignature_snoc_iff {m : ℕ} (τ : Fin (m + 1) → VertexState) (s : VertexState) :
    IsGridSignature (Fin.snoc τ s) ↔ IsGridSignature τ ∧ ValidPair (τ (Fin.last m)) s := by
  rw [isGridSignature_iff, isGridSignature_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hτ, hend⟩ i hi ↦ ?_⟩
  · have hs := h i.castSucc (by simpa using Nat.lt_succ_of_lt hi)
    have h1 : (⟨i.castSucc.1 + 1, by simpa using Nat.lt_succ_of_lt hi⟩ : Fin (m + 2)) =
        (⟨i.1 + 1, hi⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
    rwa [Fin.snoc_castSucc, h1, Fin.snoc_castSucc] at hs
  · have hs := h (Fin.last m).castSucc (by simp)
    have h1 : (⟨(Fin.last m).castSucc.1 + 1, by simp⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
      Fin.ext (by simp)
    rwa [Fin.snoc_castSucc, h1, Fin.snoc_last] at hs
  · rw [snoc_apply_lt τ s i (by omega)]
    by_cases him : i.1 < m
    · rw [snoc_apply_lt τ s ⟨i.1 + 1, hi⟩ (by simp; omega)]; exact hτ ⟨i.1, by omega⟩ (by simpa)
    · have hlast : (⟨i.1 + 1, hi⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp; omega)
      rw [hlast, Fin.snoc_last]; convert hend using 2; exact Fin.ext (by simp; omega)

private def gridSigLastEquiv (m : ℕ) (s : VertexState) :
    {σ : GridSignature (m + 2) // σ.1 (Fin.last (m + 1)) = s} ≃
      {τ : GridSignature (m + 1) // ValidPair (τ.1 (Fin.last m)) s} where
  toFun σ :=
    have h := (isGridSignature_snoc_iff (Fin.init σ.1.1) (σ.1.1 (Fin.last (m + 1)))).mp
      ((snoc_init_last σ.1.1).symm ▸ σ.1.2)
    ⟨⟨Fin.init σ.1.1, h.1⟩, by simpa [Fin.init, σ.2] using h.2⟩
  invFun τ := ⟨⟨Fin.snoc τ.1.1 s, (isGridSignature_snoc_iff τ.1.1 s).mpr ⟨τ.1.2, τ.2⟩⟩, by simp⟩
  left_inv σ := Subtype.ext <| Subtype.ext <| by have hs := snoc_init_last σ.1.1; rwa [σ.2] at hs
  right_inv τ := Subtype.ext <| Subtype.ext <| by dsimp only; simp

private lemma gridSigCountEnding_add_two_eq_filter_validPair (s : VertexState) (m : ℕ) :
    gridSigCountEnding s (m + 2) =
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦
        ValidPair (τ.1 (Fin.last m)) s).card := by
  rw [gridSigCountEnding_succ, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr <| (Equiv.subtypeEquivRight fun σ ↦ Finset.mem_filter_univ σ).trans
    ((gridSigLastEquiv m s).trans (Equiv.subtypeEquivRight fun _ ↦ by simp))

private lemma card_filter_last_disj (m : ℕ) {s₁ s₂ : VertexState} (hne : s₁ ≠ s₂) :
    (Finset.univ.filter fun τ : GridSignature (m + 1) ↦
        τ.1 (Fin.last m) = s₁ ∨ τ.1 (Fin.last m) = s₂).card =
      gridSigCountEnding s₁ (m + 1) + gridSigCountEnding s₂ (m + 1) := by
  rw [gridSigCountEnding_succ, gridSigCountEnding_succ]
  have hfilt : (Finset.univ.filter fun τ : GridSignature (m + 1) ↦
        τ.1 (Fin.last m) = s₁ ∨ τ.1 (Fin.last m) = s₂) =
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦ τ.1 (Fin.last m) = s₁) ∪
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦ τ.1 (Fin.last m) = s₂) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have hdisj : Disjoint
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦ τ.1 (Fin.last m) = s₁)
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦ τ.1 (Fin.last m) = s₂) := by
    rw [Finset.disjoint_left]; intro τ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.symm.trans h2)
  rw [hfilt, Finset.card_union_of_disjoint hdisj]

/-- Splitting grid signatures of length `m + 1` by their last state. -/
theorem gridSigCount_succ_eq_sum_ending (m : ℕ) :
    gridSigCount (m + 1) =
      gridSigCountEnding .uncovered (m + 1) +
        gridSigCountEnding .covered (m + 1) +
        gridSigCountEnding .occupied (m + 1) := by
  rw [gridSigCount_def, ← card_filter_last_disj m (by decide : VertexState.uncovered ≠ .covered),
    gridSigCountEnding_succ, ← Finset.card_univ]
  have hpart : (Finset.univ : Finset (GridSignature (m + 1))) =
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦
        τ.1 (Fin.last m) = .uncovered ∨ τ.1 (Fin.last m) = .covered) ∪
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦ τ.1 (Fin.last m) = .occupied) := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases σ.1 (Fin.last m) <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦
        τ.1 (Fin.last m) = .uncovered ∨ τ.1 (Fin.last m) = .covered)
      (Finset.univ.filter fun τ : GridSignature (m + 1) ↦ τ.1 (Fin.last m) = .occupied) := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2] at h1; rcases h1 with h | h <;> cases h
  conv_lhs => rw [hpart, Finset.card_union_of_disjoint hdisj]

/-- Recurrence for grid signatures ending in `.uncovered` (`a_{\circ}(m + 2)`). -/
theorem gridSigCountEnding_uncovered_add_two (m : ℕ) :
    gridSigCountEnding .uncovered (m + 2) =
      gridSigCountEnding .uncovered (m + 1) + gridSigCountEnding .covered (m + 1) := by
  rw [gridSigCountEnding_add_two_eq_filter_validPair, ← card_filter_last_disj m (by decide)]
  congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases τ.1 (Fin.last m) <;> simp [validPair_iff]

/-- Every grid signature of length `m` extends uniquely to length `m + 1` ending in `.covered`. -/
theorem gridSigCountEnding_covered_succ (m : ℕ) :
    gridSigCountEnding .covered (m + 1) = gridSigCount m := by
  cases m with
  | zero =>
    rw [gridSigCountEnding_succ, gridSigCount_def]
    have hcard : Fintype.card (GridSignature 0) = 1 := Fintype.card_eq_one_iff.mpr
      ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    have hfilt : (Finset.univ.filter fun σ : GridSignature 1 ↦ σ.1 (Fin.last 0) = .covered) =
        {⟨fun _ ↦ .covered, fun i h ↦ absurd h (by omega)⟩} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff, funext_iff]
      exact ⟨fun h i ↦ (Fin.eq_zero i).symm ▸ h, fun h ↦ h (Fin.last 0)⟩
    rw [hcard, hfilt, Finset.card_singleton]
  | succ k =>
    rw [gridSigCountEnding_add_two_eq_filter_validPair, gridSigCount_def]
    have hfilt : (Finset.univ.filter fun τ : GridSignature (k + 1) ↦
          ValidPair (τ.1 (Fin.last k)) .covered) = Finset.univ := by ext τ; simp
    rw [hfilt, Finset.card_univ]

/-- Recurrence for grid signatures ending in `.covered` (`a_{\bullet_{gray}}(m + 2) = a(m + 1)`). -/
theorem gridSigCountEnding_covered_add_two (m : ℕ) :
    gridSigCountEnding .covered (m + 2) =
      gridSigCountEnding .uncovered (m + 1) +
        gridSigCountEnding .covered (m + 1) +
        gridSigCountEnding .occupied (m + 1) := by
  rw [gridSigCountEnding_covered_succ, gridSigCount_succ_eq_sum_ending]

/-- Recurrence for grid signatures ending in `.occupied` (`a_{\bullet}(m + 2)`). -/
theorem gridSigCountEnding_occupied_add_two (m : ℕ) :
    gridSigCountEnding .occupied (m + 2) =
      gridSigCountEnding .covered (m + 1) + gridSigCountEnding .occupied (m + 1) := by
  rw [gridSigCountEnding_add_two_eq_filter_validPair, ← card_filter_last_disj m (by decide)]
  congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases τ.1 (Fin.last m) <;> simp [validPair_iff]

/-- Intermediate identity `a(m + 2) = 2 a(m + 1) + a_{\bullet_{gray}}(m + 1)`. -/
theorem gridSigCount_add_two_eq_two_mul_add_ending (m : ℕ) :
    gridSigCount (m + 2) = 2 * gridSigCount (m + 1) + gridSigCountEnding .covered (m + 1) := by
  rw [gridSigCount_succ_eq_sum_ending (m + 1), gridSigCountEnding_uncovered_add_two,
    gridSigCountEnding_covered_add_two, gridSigCountEnding_occupied_add_two,
    gridSigCount_succ_eq_sum_ending m]
  ring

/-- The Pell-type recurrence `a(m + 2) = 2 a(m + 1) + a(m)` for grid signature counts. -/
theorem gridSigCount_add_two (m : ℕ) :
    gridSigCount (m + 2) = 2 * gridSigCount (m + 1) + gridSigCount m := by
  rw [gridSigCount_add_two_eq_two_mul_add_ending, gridSigCountEnding_covered_succ]

@[simp] theorem gridSigCount_zero : gridSigCount 0 = 1 := by
  rw [gridSigCount_def]
  exact Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩,
    fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩

@[simp] theorem gridSigCount_one : gridSigCount 1 = 3 := by
  rw [gridSigCount_def]
  have heq : Fintype.card (GridSignature 1) = Fintype.card (Fin 1 → VertexState) :=
    Fintype.card_congr ⟨fun σ ↦ σ.1, fun σ ↦ ⟨σ, fun i h ↦ absurd h (by omega)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Fintype.card_fun, Fintype.card_fin, card_vertexState, pow_one]

@[simp] theorem gridSigCount_two : gridSigCount 2 = 7 := by simpa using gridSigCount_add_two 0
@[simp] theorem gridSigCount_three : gridSigCount 3 = 17 := by simpa using gridSigCount_add_two 1

@[simp] theorem gridSigCountEnding_one (s : VertexState) : gridSigCountEnding s 1 = 1 := by
  rw [gridSigCountEnding_succ, Finset.card_eq_one]
  refine ⟨⟨fun _ ↦ s, fun i h ↦ absurd h (by omega)⟩, ?_⟩
  ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Subtype.ext_iff, funext_iff]
  exact ⟨fun h i ↦ (Fin.eq_zero i).symm ▸ h, fun h ↦ h (Fin.last 0)⟩

@[simp] theorem cylSigCount_zero : cylSigCount 0 = 1 := by
  rw [cylSigCount_def]
  exact Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun u ↦ Fin.elim0 u⟩,
    fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩

@[simp] theorem cylSigCount_one : cylSigCount 1 = 3 := by
  rw [cylSigCount_def]
  have heq : Fintype.card (CyclicSignature 1) = Fintype.card (Fin 1 → VertexState) :=
    Fintype.card_congr ⟨fun σ ↦ σ.1, fun σ ↦ ⟨σ, fun u v huv ↦ by
      have : u = v := Subsingleton.elim u v
      exact absurd (this ▸ huv) ((cycleGraph 1).loopless.irrefl v)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Fintype.card_fun, Fintype.card_fin, card_vertexState, pow_one]

@[simp] theorem cylSigCount_two : cylSigCount 2 = 7 := by
  rw [cylSigCount_def, ← gridSigCount_two, gridSigCount_def]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
  rw [isCyclicSignature_iff_of_two_le (by omega)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (isGridSignature_iff σ).mp h ⟨0, by decide⟩ (by decide)⟩⟩

private lemma sqrt_two_pm_pow_add_two (s : ℝ) (hs : s = 1 - Real.sqrt 2 ∨ s = 1 + Real.sqrt 2)
    (k : ℕ) : s ^ (k + 2) = 2 * s ^ (k + 1) + s ^ k := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : s ^ 2 = 2 * s + 1 := by rcases hs with rfl | rfl <;> nlinarith [hsq]
  calc s ^ (k + 2) = s ^ k * s ^ 2 := by ring
    _ = s ^ k * (2 * s + 1) := by rw [h2]
    _ = 2 * s ^ (k + 1) + s ^ k := by ring

/-- General closed-form solution to the Pell recurrence `u(m + 2) = 2 u(m + 1) + u(m)` over `ℝ`,
using the repaired coefficients `A_- = ((1 + √2) u(0) - u(1)) / (2√2)` and
`A_+ = (u(1) - (1 - √2) u(0)) / (2√2)`. -/
theorem pell_recurrence_eq_real (u : ℕ → ℝ) (hu : ∀ m, u (m + 2) = 2 * u (m + 1) + u m)
    (m : ℕ) :
    u m = (((1 + Real.sqrt 2) * u 0 - u 1) / (2 * Real.sqrt 2)) * (1 - Real.sqrt 2) ^ m +
      ((u 1 - (1 - Real.sqrt 2) * u 0) / (2 * Real.sqrt 2)) * (1 + Real.sqrt 2) ^ m := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hmain : ∀ k : ℕ,
      u k = (((1 + Real.sqrt 2) * u 0 - u 1) / (2 * Real.sqrt 2)) * (1 - Real.sqrt 2) ^ k +
        ((u 1 - (1 - Real.sqrt 2) * u 0) / (2 * Real.sqrt 2)) * (1 + Real.sqrt 2) ^ k ∧
      u (k + 1) =
        (((1 + Real.sqrt 2) * u 0 - u 1) / (2 * Real.sqrt 2)) * (1 - Real.sqrt 2) ^ (k + 1) +
        ((u 1 - (1 - Real.sqrt 2) * u 0) / (2 * Real.sqrt 2)) * (1 + Real.sqrt 2) ^ (k + 1) := by
    intro k; induction k with
    | zero => exact ⟨by field_simp; ring, by field_simp; ring⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hu k, ih.1, ih.2,
        sqrt_two_pm_pow_add_two _ (Or.inl rfl) k, sqrt_two_pm_pow_add_two _ (Or.inr rfl) k]
      ring
  exact (hmain m).1

/-- Closed-form Binet formula `a(m) = ((1 - √2)^(m + 1) + (1 + √2)^(m + 1)) / 2`. -/
theorem gridSigCount_eq_real (m : ℕ) :
    (gridSigCount m : ℝ) = ((1 - Real.sqrt 2) ^ (m + 1) + (1 + Real.sqrt 2) ^ (m + 1)) / 2 := by
  have hrec : ∀ k, (gridSigCount (k + 2) : ℝ) =
      2 * (gridSigCount (k + 1) : ℝ) + (gridSigCount k : ℝ) :=
    fun k ↦ by exact_mod_cast gridSigCount_add_two k
  have hsol := pell_recurrence_eq_real (fun k ↦ (gridSigCount k : ℝ)) hrec m
  rw [gridSigCount_zero, gridSigCount_one] at hsol; push_cast at hsol
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hAm : ((1 + Real.sqrt 2) * 1 - 3) / (2 * Real.sqrt 2) = (1 - Real.sqrt 2) / 2 := by
    field_simp; nlinarith [hsq]
  have hAp : (3 - (1 - Real.sqrt 2) * 1) / (2 * Real.sqrt 2) = (1 + Real.sqrt 2) / 2 := by
    field_simp; nlinarith [hsq]
  rw [hsol, hAm, hAp]; ring

/-- Counterexample to the swapped coefficient formula for $A_+$: when $a(0) = 1$ and $a(1) = 3$,
`(1 - (1 - √2) * 3) / (2√2)` neither equals `(1 + √2) / 2` nor satisfies $A_- + A_+ = 1$. -/
theorem paper_pell_APlus_counterexample :
    (1 - (1 - Real.sqrt 2) * 3) / (2 * Real.sqrt 2) ≠ (1 + Real.sqrt 2) / 2 ∧
      ((1 + Real.sqrt 2) * 1 - 3) / (2 * Real.sqrt 2) +
        (1 - (1 - Real.sqrt 2) * 3) / (2 * Real.sqrt 2) ≠ 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hval : (1 - (1 - Real.sqrt 2) * 3) / (2 * Real.sqrt 2) = (3 - Real.sqrt 2) / 2 := by
    field_simp; nlinarith [hsq]
  have hAm : ((1 + Real.sqrt 2) * 1 - 3) / (2 * Real.sqrt 2) = (1 - Real.sqrt 2) / 2 := by
    field_simp; nlinarith [hsq]
  rw [hval, hAm]
  constructor
  · intro h; have h1 : Real.sqrt 2 = 1 := by linarith
    rw [h1] at hsq; norm_num at hsq
  · intro h; have h1 : Real.sqrt 2 = 1 := by linarith
    rw [h1] at hsq; norm_num at hsq

/-- For every width `m ≥ 3`, the number of cyclic signatures `\overline{a}(m)` is strictly smaller
than the number of grid signatures `a(m)`. -/
theorem cylSigCount_lt_gridSigCount {m : ℕ} (hm : 3 ≤ m) : cylSigCount m < gridSigCount m := by
  rw [cylSigCount_def, gridSigCount_def, Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_lt_card ⟨fun σ hσ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.isGridSignature⟩, fun hsub ↦ ?_⟩
  let σ₀ : Fin m → VertexState := fun i ↦
    if i.1 = 0 then .occupied else if i.1 + 1 = m then .uncovered else .covered
  have hgrid : IsGridSignature σ₀ := by
    rw [isGridSignature_iff]; intro i hi
    dsimp only [σ₀]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte, Nat.zero_add, show (1 : ℕ) ≠ 0 by decide,
        show 1 + 1 ≠ m by omega]
      exact validPair_covered_right _
    · by_cases hlast : i.1 + 2 = m
      · simp only [h0, show i.1 + 1 ≠ m by omega, show i.1 + 1 ≠ 0 by omega, hlast, ↓reduceIte]
        exact validPair_covered_left _
      · simp only [h0, show i.1 + 1 ≠ m by omega, show i.1 + 1 ≠ 0 by omega, hlast, ↓reduceIte]
        exact validPair_covered_left _
  have hcyc : IsCyclicSignature σ₀ :=
    (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgrid⟩))).2
  obtain ⟨_, hwrap⟩ := (isCyclicSignature_iff_of_two_le (by omega) σ₀).mp hcyc
  have h0 : σ₀ ⟨0, by omega⟩ = .occupied := by simp [σ₀]
  have hm1 : σ₀ ⟨m - 1, by omega⟩ = .uncovered := by
    simp [σ₀, show m - 1 ≠ 0 by omega, show m - 1 + 1 = m by omega]
  rw [h0, hm1] at hwrap
  exact (validPair_iff _ _).mp hwrap |>.2 ⟨rfl, rfl⟩

end SignatureCounts

/-! ### 2. Reflection Symmetry of Grid Signatures -/

section ReflectionSymmetry

/-- Reversing a grid signature preserves the grid-signature condition. -/
theorem isGridSignature_rev {m : ℕ} {σ : Fin m → VertexState} (h : IsGridSignature σ) :
    IsGridSignature (fun i ↦ σ i.rev) := by
  rw [isGridSignature_iff_pathGraph] at h ⊢
  intro u v huv; refine h u.rev v.rev ?_; rw [pathGraph_adj] at huv ⊢
  have hu : u.rev.1 = m - (u.1 + 1) := Fin.val_rev u
  have hv : v.rev.1 = m - (v.1 + 1) := Fin.val_rev v; omega

/-- Reflection involution on grid signatures of length `m`. -/
def gridSigRevEquiv (m : ℕ) : GridSignature m ≃ GridSignature m where
  toFun σ := ⟨fun i ↦ σ.1 i.rev, isGridSignature_rev σ.2⟩
  invFun σ := ⟨fun i ↦ σ.1 i.rev, isGridSignature_rev σ.2⟩
  left_inv _ := Subtype.ext <| funext fun i ↦ by simp
  right_inv _ := Subtype.ext <| funext fun i ↦ by simp

@[simp, grind =]
lemma gridSigRevEquiv_apply (m : ℕ) (σ : GridSignature m) (i : Fin m) :
    (gridSigRevEquiv m σ).1 i = σ.1 i.rev := rfl

lemma gridSigRevEquiv_symm_eq (m : ℕ) : (gridSigRevEquiv m).symm = gridSigRevEquiv m := rfl

lemma gridSigRevEquiv_involutive (m : ℕ) (σ : GridSignature m) :
    gridSigRevEquiv m (gridSigRevEquiv m σ) = σ := (gridSigRevEquiv m).left_inv σ

private lemma isGridSignature_halfMirror {m : ℕ} {τ : Fin ((m + 1) / 2) → VertexState}
    (hτ : IsGridSignature τ) :
    IsGridSignature (fun i : Fin m ↦ if hi : i.1 < (m + 1) / 2 then τ ⟨i.1, hi⟩
      else τ ⟨m - (i.1 + 1), by have := i.2; omega⟩) := by
  rw [isGridSignature_iff] at hτ ⊢
  intro i hi; have hi2 := i.2
  by_cases h1 : i.1 + 1 < (m + 1) / 2
  · have h0 : i.1 < (m + 1) / 2 := by omega
    simp only [h0, h1, ↓reduceDIte]; exact hτ ⟨i.1, h0⟩ (by simpa using h1)
  · by_cases h0 : i.1 < (m + 1) / 2
    · simp only [h0, h1, ↓reduceDIte]
      by_cases heven : m - (i.1 + 2) = i.1
      · convert validPair_self (τ ⟨i.1, h0⟩) using 2; exact Fin.ext (by dsimp only; omega)
      · have hlt : m - (i.1 + 2) + 1 < (m + 1) / 2 := by omega
        convert validPair_symm (hτ ⟨m - (i.1 + 2), by omega⟩ hlt) using 2
        exact Fin.ext (by dsimp only; omega)
    · have h1' : ¬ (i.1 + 1 < (m + 1) / 2) := by omega
      simp only [h0, h1', ↓reduceDIte]
      have hlt : m - (i.1 + 2) + 1 < (m + 1) / 2 := by omega
      convert validPair_symm (hτ ⟨m - (i.1 + 2), by omega⟩ hlt) using 2
      exact Fin.ext (by dsimp only; omega)

private lemma halfMirror_rev {m : ℕ} (τ : Fin ((m + 1) / 2) → VertexState) (i : Fin m) :
    (if hi : i.rev.1 < (m + 1) / 2 then τ ⟨i.rev.1, hi⟩
      else τ ⟨m - (i.rev.1 + 1), by have := i.rev.2; omega⟩) =
    (if hi : i.1 < (m + 1) / 2 then τ ⟨i.1, hi⟩
      else τ ⟨m - (i.1 + 1), by have := i.2; omega⟩) := by
  have hrev : i.rev.1 = m - (i.1 + 1) := Fin.val_rev i; have hi2 := i.2
  by_cases h0 : i.1 < (m + 1) / 2
  · by_cases hr : i.rev.1 < (m + 1) / 2
    · simp only [h0, hr, ↓reduceDIte]
      exact congrArg τ (Fin.ext (by dsimp only; rw [hrev] at hr; omega))
    · simp only [h0, hr, ↓reduceDIte]
      exact congrArg τ (Fin.ext (by dsimp only; rw [hrev] at hr; omega))
  · have hr : i.rev.1 < (m + 1) / 2 := by rw [hrev]; omega
    simp only [h0, hr, ↓reduceDIte]
    exact congrArg τ (Fin.ext hrev)

/-- Bijection between palindromic grid signatures of length `m` and grid signatures of length
`⌊(m + 1) / 2⌋`. -/
def gridSigRevFixedEquiv (m : ℕ) :
    {σ : GridSignature m // σ = gridSigRevEquiv m σ} ≃ GridSignature ((m + 1) / 2) where
  toFun σ := ⟨fun i ↦ σ.1.1 ⟨i.1, by have := i.2; omega⟩, by
    rw [isGridSignature_iff]; intro i hi; have := i.2
    exact (isGridSignature_iff σ.1.1).mp σ.1.2 ⟨i.1, by omega⟩ (by dsimp only; omega)⟩
  invFun τ := ⟨⟨fun i ↦ if hi : i.1 < (m + 1) / 2 then τ.1 ⟨i.1, hi⟩
      else τ.1 ⟨m - (i.1 + 1), by have := i.2; omega⟩, by exact isGridSignature_halfMirror τ.2⟩,
    by exact Subtype.ext <| funext fun i ↦ (halfMirror_rev τ.1 i).symm⟩
  left_inv σ := Subtype.ext <| Subtype.ext <| funext fun i ↦ by
    dsimp only; split_ifs with hi
    · rfl
    · have hrev : σ.1.1 i.rev = σ.1.1 i := by
        simpa using congrArg (fun x : GridSignature m ↦ x.1 i) σ.2.symm
      rw [← hrev]; exact congrArg σ.1.1 (Fin.ext (Fin.val_rev i).symm)
  right_inv τ := Subtype.ext <| funext fun i ↦ by
    dsimp only; exact dite_eq_left_of_eq_true (eq_true i.2)

/-- The number of reflection-symmetric grid signatures of length `m` is `a(⌊(m + 1)/2⌋)`. -/
theorem card_fixedPoints_gridSigRevEquiv (m : ℕ) :
    (Finset.univ.filter fun σ : GridSignature m ↦ σ = gridSigRevEquiv m σ).card =
      gridSigCount ((m + 1) / 2) := by
  rw [← Fintype.card_coe, gridSigCount_def]
  exact Fintype.card_congr <|
    (Equiv.subtypeEquivRight fun σ ↦ Finset.mem_filter_univ σ).trans (gridSigRevFixedEquiv m)

/-- Equivalence relation identifying each grid signature with its mirror reflection. -/
def gridSigReflSetoid (m : ℕ) : Setoid (GridSignature m) where
  r σ τ := τ = σ ∨ τ = gridSigRevEquiv m σ
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun h ↦ Or.inl h.symm)
       (fun h ↦ Or.inr (by rw [h, gridSigRevEquiv_involutive])),
     fun {σ _ _} h1 h2 ↦ by
       rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
       · exact Or.inr rfl
       · exact Or.inl (gridSigRevEquiv_involutive m σ)⟩

instance instDecidableRelGridSigReflSetoid (m : ℕ) : DecidableRel (gridSigReflSetoid m).r :=
  fun σ τ ↦ inferInstanceAs <| Decidable (τ = σ ∨ τ = gridSigRevEquiv m σ)

/-- Finite set of reflection orbits `{σ, rev(σ)}` of grid signatures of length `m`. -/
def gridSigReflOrbits (m : ℕ) : Finset (Finset (GridSignature m)) :=
  Finset.univ.image fun σ ↦ {σ, gridSigRevEquiv m σ}

lemma gridSigReflOrbits_def (m : ℕ) :
    gridSigReflOrbits m = Finset.univ.image fun σ ↦ {σ, gridSigRevEquiv m σ} := rfl

/-- Exact count of reflection-symmetric orbit classes:
`2 * |gridSigReflOrbits m| = a(m) + a(⌊(m + 1)/2⌋)`. -/
theorem two_mul_card_gridSigReflOrbits (m : ℕ) :
    2 * (gridSigReflOrbits m).card = gridSigCount m + gridSigCount ((m + 1) / 2) := by
  rw [← card_fixedPoints_gridSigRevEquiv m, gridSigCount_def]
  let fixed := Finset.univ.filter fun σ : GridSignature m ↦ σ = gridSigRevEquiv m σ
  let orbits₁ := (gridSigReflOrbits m).filter fun O ↦ O.card = 1
  let orbits₂ := (gridSigReflOrbits m).filter fun O ↦ O.card ≠ 1
  have hsum_card : ∑ O ∈ gridSigReflOrbits m, O.card = Fintype.card (GridSignature m) := by
    have hdisj : (gridSigReflOrbits m : Set (Finset (GridSignature m))).PairwiseDisjoint id := by
      rintro O₁ hO₁ O₂ hO₂ hne
      obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp (gridSigReflOrbits_def m ▸ Finset.mem_coe.mp hO₁)
      obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp (gridSigReflOrbits_def m ▸ Finset.mem_coe.mp hO₂)
      dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]; intro τ h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; apply hne
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · rw [h2]
      · rw [h2, gridSigRevEquiv_involutive, Finset.pair_comm]
      · rw [← h2, gridSigRevEquiv_involutive, Finset.pair_comm]
      · have hσ := congrArg (gridSigRevEquiv m) h2
        simp only [gridSigRevEquiv_involutive] at hσ; rw [hσ]
    have hunion : (gridSigReflOrbits m).biUnion id = Finset.univ := by
      ext σ; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨{σ, gridSigRevEquiv m σ}, Finset.mem_image_of_mem _ (Finset.mem_univ σ),
        Finset.mem_insert_self _ _⟩
    rw [← Finset.card_univ, ← hunion, Finset.card_biUnion hdisj]; rfl
  have horb1 : orbits₁.card = fixed.card := by
    refine Finset.card_bij (fun O hO ↦ Classical.choose (Finset.card_eq_one.mp
        (Finset.mem_filter.mp hO).2)) ?_ ?_ ?_
    · intro O hO
      obtain ⟨hOorb, hcard⟩ := Finset.mem_filter.mp hO
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (gridSigReflOrbits_def m ▸ hOorb)
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
      have h1 : σ = Classical.choose (Finset.card_eq_one.mp hcard) :=
        Finset.mem_singleton.mp (hspec ▸ Finset.mem_insert_self _ _)
      have h2 : gridSigRevEquiv m σ = Classical.choose (Finset.card_eq_one.mp hcard) :=
        Finset.mem_singleton.mp (hspec ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      dsimp only [fixed]
      rw [Finset.mem_filter, ← h1]; exact ⟨Finset.mem_univ _, h1.trans h2.symm⟩
    · intro O₁ hO₁ O₂ hO₂ heq
      rw [Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hO₁).2),
        Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hO₂).2), heq]
    · intro σ hσ
      have hfix : σ = gridSigRevEquiv m σ := (Finset.mem_filter.mp hσ).2
      refine ⟨{σ, gridSigRevEquiv m σ}, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ σ), by simp [← hfix]⟩, ?_⟩
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp (by simp [← hfix] :
        ({σ, gridSigRevEquiv m σ} : Finset (GridSignature m)).card = 1))
      exact Finset.singleton_injective (hspec.symm.trans (by simp [← hfix]))
  have hsplit_sum : ∑ O ∈ gridSigReflOrbits m, O.card = orbits₁.card + 2 * orbits₂.card := by
    dsimp only [orbits₁, orbits₂]
    rw [← Finset.sum_filter_add_sum_filter_not (gridSigReflOrbits m) (fun O ↦ O.card = 1)]
    have h1 : ∑ O ∈ (gridSigReflOrbits m).filter (fun O ↦ O.card = 1), O.card =
        ((gridSigReflOrbits m).filter fun O ↦ O.card = 1).card := by
      rw [Finset.sum_congr rfl fun O hO ↦ (Finset.mem_filter.mp hO).2]; simp
    have h2 : ∑ O ∈ (gridSigReflOrbits m).filter (fun O ↦ ¬O.card = 1), O.card =
        2 * ((gridSigReflOrbits m).filter fun O ↦ ¬O.card = 1).card := by
      have hc : ∀ O ∈ (gridSigReflOrbits m).filter (fun O ↦ ¬O.card = 1), O.card = 2 :=
        fun O hO ↦ by
          obtain ⟨hOorb, hne1⟩ := Finset.mem_filter.mp hO
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (gridSigReflOrbits_def m ▸ hOorb)
          exact Finset.card_pair fun h ↦ hne1 (by simp [← h])
      rw [Finset.sum_congr rfl hc]; simp [mul_comm]
    exact congrArg₂ (· + ·) h1 h2
  have hcard_split : (gridSigReflOrbits m).card = orbits₁.card + orbits₂.card :=
    (Finset.card_filter_add_card_filter_not
      (s := gridSigReflOrbits m) (p := fun O : Finset (GridSignature m) ↦ O.card = 1)).symm
  dsimp only [fixed] at horb1
  omega

/-- Exact count of reflection orbit quotient classes `2 * \hat{a}(m) = a(m) + a(⌊(m + 1)/2⌋)`. -/
theorem two_mul_card_quotient_gridSigReflSetoid (m : ℕ) :
    2 * Fintype.card (Quotient (gridSigReflSetoid m)) =
      gridSigCount m + gridSigCount ((m + 1) / 2) := by
  rw [← two_mul_card_gridSigReflOrbits m]; congr 1; rw [← Fintype.card_coe]
  refine Fintype.card_congr <| Equiv.ofBijective (fun q ↦ Quotient.liftOn q
      (fun σ ↦ (⟨{σ, gridSigRevEquiv m σ},
        Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩ : {O // O ∈ gridSigReflOrbits m}))
      (fun σ τ h ↦ Subtype.ext <| by
        dsimp only; rcases h with rfl | rfl
        · rfl
        · rw [gridSigRevEquiv_involutive, Finset.pair_comm]))
    ⟨fun q₁ q₂ h ↦ ?_, fun ⟨O, hO⟩ ↦ ?_⟩
  · induction q₁ using Quotient.ind with | _ σ₁ =>
    induction q₂ using Quotient.ind with | _ σ₂ =>
    have heq : ({σ₁, gridSigRevEquiv m σ₁} : Finset (GridSignature m)) =
        {σ₂, gridSigRevEquiv m σ₂} := congrArg Subtype.val h
    have hmem : σ₂ ∈ ({σ₁, gridSigRevEquiv m σ₁} : Finset (GridSignature m)) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact Quotient.sound hmem
  · obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp (gridSigReflOrbits_def m ▸ hO)
    exact ⟨⟦σ⟧, Subtype.ext hσ⟩

/-- Real-valued formula `\hat{a}(m) = (a(m) + a(⌊(m + 1)/2⌋)) / 2` for the number of reflection
equivalence classes of grid signatures. -/
theorem card_quotient_gridSigReflSetoid_eq_real (m : ℕ) :
    (Fintype.card (Quotient (gridSigReflSetoid m)) : ℝ) =
      ((gridSigCount m : ℝ) + (gridSigCount ((m + 1) / 2) : ℝ)) / 2 := by
  have h : (2 : ℝ) * (Fintype.card (Quotient (gridSigReflSetoid m)) : ℝ) =
      (gridSigCount m : ℝ) + (gridSigCount ((m + 1) / 2) : ℝ) := by
    exact_mod_cast two_mul_card_quotient_gridSigReflSetoid m
  linarith

end ReflectionSymmetry

/-! ### 3. Cyclic Signature Count via Transition Matrix Trace -/

section CyclicSignatures

/-- The `3 × 3` adjacency matrix of valid adjacent vertex-state pairs `(a, b)`. -/
def validPairMatrix : Matrix VertexState VertexState ℤ :=
  Matrix.of fun a b ↦ if ValidPair a b then 1 else 0

lemma validPairMatrix_def :
    validPairMatrix = Matrix.of fun a b ↦ if ValidPair a b then 1 else 0 := rfl

@[simp, grind =]
lemma validPairMatrix_apply (a b : VertexState) :
    validPairMatrix a b = if ValidPair a b then 1 else 0 := rfl

/-- Minimal cubic identity `T^3 = 3 T^2 - T - I` for the `3 × 3` transition matrix `T`. -/
theorem validPairMatrix_cube :
    validPairMatrix ^ 3 = 3 • validPairMatrix ^ 2 - validPairMatrix - 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> decide

/-- Third-order linear recurrence for `Tr(T^m)` (`m ≥ 0`). -/
theorem trace_validPairMatrix_pow_recurrence (m : ℕ) :
    (validPairMatrix ^ (m + 3)).trace + (validPairMatrix ^ (m + 1)).trace +
        (validPairMatrix ^ m).trace =
      3 * (validPairMatrix ^ (m + 2)).trace := by
  have hmul : validPairMatrix ^ (m + 3) =
      3 • validPairMatrix ^ (m + 2) - validPairMatrix ^ (m + 1) - validPairMatrix ^ m := by
    calc validPairMatrix ^ (m + 3)
        = validPairMatrix ^ m * validPairMatrix ^ 3 := by rw [pow_add]
      _ = validPairMatrix ^ m * (3 • validPairMatrix ^ 2 - validPairMatrix - 1) := by
            rw [validPairMatrix_cube]
      _ = 3 • (validPairMatrix ^ m * validPairMatrix ^ 2) -
            validPairMatrix ^ m * validPairMatrix - validPairMatrix ^ m * 1 := by
            simp only [mul_sub, mul_smul_comm]
      _ = 3 • validPairMatrix ^ (m + 2) - validPairMatrix ^ (m + 1) - validPairMatrix ^ m := by
            rw [← pow_add, ← pow_succ, mul_one]
  have htr := congrArg Matrix.trace hmul
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat] at htr
  omega

private def gridWalks (m : ℕ) (a b : VertexState) : Finset (GridSignature (m + 1)) :=
  Finset.univ.filter fun σ ↦ σ.1 0 = a ∧ σ.1 (Fin.last m) = b

private lemma gridWalks_zero_card (a b : VertexState) :
    ((gridWalks 0 a b).card : ℤ) = (1 : Matrix VertexState VertexState ℤ) a b := by
  rw [gridWalks]
  by_cases hab : a = b
  · subst hab
    have hfilt : (Finset.univ.filter fun σ : GridSignature 1 ↦
          σ.1 0 = a ∧ σ.1 (Fin.last 0) = a) =
        {⟨fun _ ↦ a, fun i h ↦ absurd h (by omega)⟩} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff, funext_iff]
      exact ⟨fun ⟨h0, _⟩ i ↦ (Fin.eq_zero i).symm ▸ h0, fun h ↦ ⟨h 0, h (Fin.last 0)⟩⟩
    rw [hfilt, Finset.card_singleton]; simp
  · have hfilt : (Finset.univ.filter fun σ : GridSignature 1 ↦
          σ.1 0 = a ∧ σ.1 (Fin.last 0) = b) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun ⟨h0, hlast⟩ ↦ hab (h0.symm.trans hlast)
    rw [hfilt, Finset.card_empty]; simp [hab]

private def gridWalkExtendEquiv (m : ℕ) (a b : VertexState) :
    {σ : GridSignature (m + 2) // σ.1 0 = a ∧ σ.1 (Fin.last (m + 1)) = b} ≃
      {τ : GridSignature (m + 1) // τ.1 0 = a ∧ ValidPair (τ.1 (Fin.last m)) b} where
  toFun σ :=
    have h := (isGridSignature_snoc_iff (Fin.init σ.1.1) (σ.1.1 (Fin.last (m + 1)))).mp
      ((snoc_init_last σ.1.1).symm ▸ σ.1.2)
    ⟨⟨Fin.init σ.1.1, h.1⟩, by simpa [Fin.init] using σ.2.1, by simpa [σ.2.2] using h.2⟩
  invFun τ := ⟨⟨Fin.snoc τ.1.1 b, (isGridSignature_snoc_iff τ.1.1 b).mpr ⟨τ.1.2, τ.2.2⟩⟩,
    by simpa [Fin.snoc_apply_zero] using τ.2.1, by simp⟩
  left_inv σ := Subtype.ext <| Subtype.ext <| by have hs := snoc_init_last σ.1.1; rwa [σ.2.2] at hs
  right_inv τ := Subtype.ext <| Subtype.ext <| by dsimp only; simp

private lemma validPairMatrix_pow_apply (m : ℕ) (a b : VertexState) :
    (validPairMatrix ^ m) a b = ((gridWalks m a b).card : ℤ) := by
  induction m generalizing a b with
  | zero => rw [pow_zero, gridWalks_zero_card]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum : (∑ x : VertexState, (validPairMatrix ^ m) a x * validPairMatrix x b) =
        ∑ x ∈ Finset.univ.filter (fun x : VertexState ↦ ValidPair x b),
          ((gridWalks m a x).card : ℤ) := by
      simp only [ih, validPairMatrix_apply, mul_ite, mul_one, mul_zero, Finset.sum_filter]
    rw [hsum]; norm_cast
    let S := Finset.univ.filter fun τ : GridSignature (m + 1) ↦
      τ.1 0 = a ∧ ValidPair (τ.1 (Fin.last m)) b
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun τ : GridSignature (m + 1) ↦
        τ.1 (Fin.last m)) (s := S)
      (t := Finset.univ.filter fun x : VertexState ↦ ValidPair x b) fun τ hτ ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact hτ.2
    have hfib_eq : ∑ x ∈ Finset.univ.filter (fun x : VertexState ↦ ValidPair x b),
          (S.filter fun τ ↦ τ.1 (Fin.last m) = x).card =
        ∑ x ∈ Finset.univ.filter (fun x : VertexState ↦ ValidPair x b),
          (gridWalks m a x).card := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_; congr 1; ext τ
      have hx' := (Finset.mem_filter.mp hx).2
      simp only [S, gridWalks, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h0, _⟩, hlast⟩ ↦ ⟨h0, hlast⟩, fun ⟨h0, hlast⟩ ↦ ⟨⟨h0, hlast ▸ hx'⟩, hlast⟩⟩
    rw [← hfib_eq, ← hfib, gridWalks, ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr <|
      ((Equiv.subtypeEquivRight fun σ ↦ Finset.mem_filter_univ σ).trans
        (gridWalkExtendEquiv m a b)).trans (Equiv.subtypeEquivRight fun τ ↦ by simp [S]) |>.symm

private def closedWalkEquivCyclic (k : ℕ) :
    {σ : GridSignature (k + 2) // σ.1 0 = σ.1 (Fin.last (k + 1))} ≃ CyclicSignature (k + 1) where
  toFun σ := ⟨Fin.init σ.1.1, by
    have h := (isGridSignature_snoc_iff (Fin.init σ.1.1) (σ.1.1 (Fin.last (k + 1)))).mp
      ((snoc_init_last σ.1.1).symm ▸ σ.1.2)
    cases k with
    | zero =>
      intro u v huv; have : u = v := Fin.ext (by have := u.2; have := v.2; omega)
      exact absurd (this ▸ huv) ((cycleGraph 1).loopless.irrefl v)
    | succ k' =>
      rw [isCyclicSignature_iff_of_two_le (by omega)]; refine ⟨h.1, ?_⟩
      have h0 : (Fin.init σ.1.1) ⟨0, by omega⟩ = σ.1.1 (Fin.last (k' + 2)) := by
        simpa [Fin.init] using σ.2
      have hlast : (Fin.init σ.1.1) ⟨k' + 2 - 1, by omega⟩ =
          Fin.init σ.1.1 (Fin.last (k' + 1)) := congrArg _ (Fin.ext (by simp))
      rw [h0, hlast]; exact validPair_symm h.2⟩
  invFun τ := ⟨⟨Fin.snoc τ.1 (τ.1 0), (isGridSignature_snoc_iff τ.1 (τ.1 0)).mpr
    ⟨τ.2.isGridSignature, by
      cases k with
      | zero => exact validPair_self _
      | succ k' =>
        have h2 := (isCyclicSignature_iff_of_two_le (by omega) τ.1).mp τ.2
        have hlast : (⟨k' + 2 - 1, by omega⟩ : Fin (k' + 2)) = Fin.last (k' + 1) :=
          Fin.ext (by simp)
        exact validPair_symm (hlast ▸ h2.2)⟩⟩,
    by dsimp only; have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
       rw [h0, Fin.snoc_castSucc, Fin.snoc_last]⟩
  left_inv σ := Subtype.ext <| Subtype.ext <| by
    dsimp only; have h0 : Fin.init σ.1.1 0 = σ.1.1 (Fin.last (k + 1)) := by
      simpa [Fin.init] using σ.2
    rw [h0, snoc_init_last]
  right_inv τ := Subtype.ext <| by dsimp only; simp

/-- For `m ≥ 1`, the number of cyclic signatures of length `m` equals `Tr(T^m)`. -/
theorem cylSigCount_eq_trace {m : ℕ} (hm : 1 ≤ m) :
    (cylSigCount m : ℤ) = (validPairMatrix ^ m).trace := by
  cases m with
  | zero => omega
  | succ k =>
    rw [cylSigCount_def, Matrix.trace]
    have hdiag : (∑ a : VertexState, Matrix.diag (validPairMatrix ^ (k + 1)) a) =
        ∑ a : VertexState, ((gridWalks (k + 1) a a).card : ℤ) :=
      Finset.sum_congr rfl fun a _ ↦ validPairMatrix_pow_apply (k + 1) a a
    rw [hdiag]; norm_cast
    have hsum : (∑ a : VertexState, (gridWalks (k + 1) a a).card) =
        Fintype.card {σ : GridSignature (k + 2) // σ.1 0 = σ.1 (Fin.last (k + 1))} := by
      have h1 : (∑ a : VertexState, (gridWalks (k + 1) a a).card) =
          Fintype.card (Σ a : VertexState,
            {σ : GridSignature (k + 2) // σ.1 0 = a ∧ σ.1 (Fin.last (k + 1)) = a}) := by
        rw [Fintype.card_sigma]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [gridWalks, ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter_univ _)
      rw [h1]
      exact Fintype.card_congr
        { toFun := fun ⟨_, σ⟩ ↦ ⟨σ.1, σ.2.1.trans σ.2.2.symm⟩
          invFun := fun σ ↦ ⟨σ.1.1 0, ⟨σ.1, rfl, σ.2.symm⟩⟩
          left_inv := fun ⟨_, ⟨_, h1, _⟩⟩ ↦ by subst h1; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hsum]; exact Fintype.card_congr (closedWalkEquivCyclic k).symm

@[simp] theorem cylSigCount_three : cylSigCount 3 = 15 := by
  have h : (cylSigCount 3 : ℤ) = (validPairMatrix ^ 3).trace := cylSigCount_eq_trace (by omega)
  have htr : (validPairMatrix ^ 3).trace = 15 := by decide
  omega

/-- Repaired third-order recurrence for cyclic signature counts (`1 ≤ m`):
`\overline{a}(m + 3) + \overline{a}(m + 1) + \overline{a}(m) = 3 \overline{a}(m + 2)`. -/
theorem cylSigCount_recurrence (m : ℕ) (hm : 1 ≤ m) :
    cylSigCount (m + 3) + cylSigCount (m + 1) + cylSigCount m = 3 * cylSigCount (m + 2) := by
  have h := trace_validPairMatrix_pow_recurrence m
  rw [← cylSigCount_eq_trace (by omega : 1 ≤ m + 3),
    ← cylSigCount_eq_trace (by omega : 1 ≤ m + 2),
    ← cylSigCount_eq_trace (by omega : 1 ≤ m + 1), ← cylSigCount_eq_trace hm] at h
  omega

private lemma cubic_root_pow_add_three (s : ℝ)
    (hs : s = 1 - Real.sqrt 2 ∨ s = 1 + Real.sqrt 2) (k : ℕ) :
    s ^ (k + 3) = 3 * s ^ (k + 2) - s ^ (k + 1) - s ^ k := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : s ^ 3 = 3 * s ^ 2 - s - 1 := by rcases hs with rfl | rfl <;> nlinarith [hsq]
  calc s ^ (k + 3) = s ^ k * s ^ 3 := by ring
    _ = s ^ k * (3 * s ^ 2 - s - 1) := by rw [h3]
    _ = 3 * s ^ (k + 2) - s ^ (k + 1) - s ^ k := by ring

/-- General closed-form solution over `ℝ` to the third-order linear recurrence
`u (m + 3) = 3 * u (m + 2) - u (m + 1) - u m` in terms of `u 0`, `u 1`, and `u 2`. -/
theorem cyclic_recurrence_eq_real (u : ℕ → ℝ)
    (hu : ∀ m, u (m + 3) = 3 * u (m + 2) - u (m + 1) - u m) (m : ℕ) :
    u m = (u 0 / 2 + u 1 - u 2 / 2) +
      (((2 + Real.sqrt 2) / (4 * Real.sqrt 2)) * u 0 -
        ((2 + 2 * Real.sqrt 2) / (4 * Real.sqrt 2)) * u 1 + u 2 / 4) * (1 - Real.sqrt 2) ^ m +
      (-((2 - Real.sqrt 2) / (4 * Real.sqrt 2)) * u 0 +
        ((2 - 2 * Real.sqrt 2) / (4 * Real.sqrt 2)) * u 1 + u 2 / 4) * (1 + Real.sqrt 2) ^ m := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hm2 : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by nlinarith [hsq]
  have hp2 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [hsq]
  let c1 := u 0 / 2 + u 1 - u 2 / 2
  let cm := ((2 + Real.sqrt 2) / (4 * Real.sqrt 2)) * u 0 -
    ((2 + 2 * Real.sqrt 2) / (4 * Real.sqrt 2)) * u 1 + u 2 / 4
  let cp := -((2 - Real.sqrt 2) / (4 * Real.sqrt 2)) * u 0 +
    ((2 - 2 * Real.sqrt 2) / (4 * Real.sqrt 2)) * u 1 + u 2 / 4
  change u m = c1 + cm * (1 - Real.sqrt 2) ^ m + cp * (1 + Real.sqrt 2) ^ m
  have hmain : ∀ k : ℕ,
      u k = c1 + cm * (1 - Real.sqrt 2) ^ k + cp * (1 + Real.sqrt 2) ^ k ∧
      u (k + 1) = c1 + cm * (1 - Real.sqrt 2) ^ (k + 1) + cp * (1 + Real.sqrt 2) ^ (k + 1) ∧
      u (k + 2) = c1 + cm * (1 - Real.sqrt 2) ^ (k + 2) + cp * (1 + Real.sqrt 2) ^ (k + 2) := by
    intro k; induction k with
    | zero =>
      refine ⟨by dsimp only [c1, cm, cp]; field_simp; ring,
        by dsimp only [c1, cm, cp]; field_simp; ring,
        by dsimp only [c1, cm, cp]; rw [Nat.zero_add, hm2, hp2]; field_simp; ring⟩
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [hu k, ih.1, ih.2.1, ih.2.2,
        cubic_root_pow_add_three _ (Or.inl rfl) k, cubic_root_pow_add_three _ (Or.inr rfl) k]
      ring
  exact (hmain m).1

/-- Exact trace formula `Tr(T^m) = 1 + (1 - √2)^m + (1 + √2)^m` for all `m ≥ 0`. -/
theorem trace_validPairMatrix_pow_eq_real (m : ℕ) :
    ((validPairMatrix ^ m).trace : ℝ) = 1 + (1 - Real.sqrt 2) ^ m + (1 + Real.sqrt 2) ^ m := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrec : ∀ k : ℕ, ((validPairMatrix ^ (k + 3)).trace : ℝ) =
      3 * ((validPairMatrix ^ (k + 2)).trace : ℝ) -
        ((validPairMatrix ^ (k + 1)).trace : ℝ) - ((validPairMatrix ^ k).trace : ℝ) := fun k ↦ by
    have hr : ((validPairMatrix ^ (k + 3)).trace : ℝ) + ((validPairMatrix ^ (k + 1)).trace : ℝ) +
        ((validPairMatrix ^ k).trace : ℝ) = 3 * ((validPairMatrix ^ (k + 2)).trace : ℝ) := by
      exact_mod_cast trace_validPairMatrix_pow_recurrence k
    linarith
  have hmain : ∀ k : ℕ,
      ((validPairMatrix ^ k).trace : ℝ) = 1 + (1 - Real.sqrt 2) ^ k + (1 + Real.sqrt 2) ^ k ∧
      ((validPairMatrix ^ (k + 1)).trace : ℝ) =
        1 + (1 - Real.sqrt 2) ^ (k + 1) + (1 + Real.sqrt 2) ^ (k + 1) ∧
      ((validPairMatrix ^ (k + 2)).trace : ℝ) =
        1 + (1 - Real.sqrt 2) ^ (k + 2) + (1 + Real.sqrt 2) ^ (k + 2) := by
    intro k; induction k with
    | zero =>
      have ht0 : (validPairMatrix ^ 0).trace = 3 := by decide
      have ht1 : (validPairMatrix ^ 1).trace = 3 := by decide
      have ht2 : (validPairMatrix ^ 2).trace = 7 := by decide
      refine ⟨by rw [ht0]; push_cast; ring, by rw [ht1]; push_cast; ring,
        by rw [ht2]; push_cast; nlinarith [hsq]⟩
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [hrec k, ih.1, ih.2.1, ih.2.2,
        cubic_root_pow_add_three _ (Or.inl rfl) k, cubic_root_pow_add_three _ (Or.inr rfl) k]
      ring
  exact (hmain m).1

/-- Closed-form formula for the number of cyclic signatures of length `m ≥ 1`:
`\overline{a}(m) = 1 + (1 - √2)^m + (1 + √2)^m`. -/
theorem cylSigCount_eq_real {m : ℕ} (hm : 1 ≤ m) :
    (cylSigCount m : ℝ) = 1 + (1 - Real.sqrt 2) ^ m + (1 + Real.sqrt 2) ^ m := by
  have htr : (cylSigCount m : ℝ) = ((validPairMatrix ^ m).trace : ℝ) := by
    exact_mod_cast cylSigCount_eq_trace hm
  exact htr.trans (trace_validPairMatrix_pow_eq_real m)

/-- The number `\overline{a}_{a,b}(m)` of cyclic signatures of length `m` having last entry `a`
and first entry `b` (zero when `m = 0`). -/
def cylSigCountEnd (a b : VertexState) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    (Finset.univ.filter fun σ : CyclicSignature (m + 1) ↦
      σ.1 (Fin.last m) = a ∧ σ.1 0 = b).card

lemma cylSigCountEnd_add_two_eq_matrix (a b : VertexState) (k : ℕ) :
    (cylSigCountEnd a b (k + 2) : ℤ) =
      (validPairMatrix ^ (k + 1)) b a * validPairMatrix a b := by
  rw [cylSigCountEnd, validPairMatrix_pow_apply, validPairMatrix_apply]
  by_cases hab : ValidPair a b
  · simp only [hab, ↓reduceIte, mul_one]; norm_cast
    rw [gridWalks, ← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr <|
      ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter_univ _).trans ?_).trans
        (Equiv.subtypeEquivRight fun σ ↦ (Finset.mem_filter_univ (p := fun σ : GridSignature (k + 2)
          ↦ σ.1 0 = b ∧ σ.1 (Fin.last (k + 1)) = a) σ).symm)
    exact
      { toFun := fun σ ↦ ⟨⟨σ.1.1, σ.1.2.isGridSignature⟩, σ.2.2, σ.2.1⟩
        invFun := fun σ ↦ ⟨⟨σ.1.1, (isCyclicSignature_iff_of_two_le (by omega) σ.1.1).mpr
          ⟨σ.1.2, by
            have hlast : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
              Fin.ext (by simp)
            rw [show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl, hlast, σ.2.1, σ.2.2]
            exact validPair_symm hab⟩⟩, σ.2.2, σ.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · simp only [hab, ↓reduceIte, mul_zero]; norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hpair
    have hcyc := (isCyclicSignature_iff_of_two_le (by omega) σ.1).mp σ.2
    have hlast : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
    have hp := hcyc.2
    rw [show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl, hlast, hpair.1, hpair.2] at hp
    exact hab (validPair_symm hp)

/-- Counterexample to the endpoint-conditioned cyclic signature recurrence at `m = 2`: the
candidate sum for `\overline{a}_{\bullet, \bullet_{gray}}(2)` evaluates to `2`, whereas the exact
count is `1`. -/
theorem paper_cyclic_proof_1_counterexample_two :
    cylSigCountEnd .occupied .covered 2 ≠
      cylSigCountEnd .uncovered .uncovered 1 + cylSigCountEnd .covered .uncovered 1 +
        cylSigCountEnd .uncovered .covered 1 + cylSigCountEnd .covered .covered 1 +
        cylSigCountEnd .occupied .covered 1 := by
  have hl : (cylSigCountEnd .occupied .covered 2 : ℤ) = 1 := by
    rw [cylSigCountEnd_add_two_eq_matrix]; decide
  have hr : cylSigCountEnd .uncovered .uncovered 1 + cylSigCountEnd .covered .uncovered 1 +
      cylSigCountEnd .uncovered .covered 1 + cylSigCountEnd .covered .covered 1 +
      cylSigCountEnd .occupied .covered 1 = 2 := by decide
  omega

/-- Counterexample to the endpoint-conditioned cyclic signature recurrence at `m = 4`: the
candidate sum for `\overline{a}_{\bullet_{gray}, \circ}(4)` evaluates to `4`, whereas the exact
count is `5`. -/
theorem paper_cyclic_proof_1_counterexample_four :
    cylSigCountEnd .covered .uncovered 4 ≠
      cylSigCountEnd .uncovered .uncovered 3 + cylSigCountEnd .covered .uncovered 3 := by
  have h1 : (cylSigCountEnd .covered .uncovered 4 : ℤ) = 5 := by
    rw [cylSigCountEnd_add_two_eq_matrix]; decide
  have h2 : (cylSigCountEnd .uncovered .uncovered 3 : ℤ) = 2 := by
    rw [cylSigCountEnd_add_two_eq_matrix]; decide
  have h3 : (cylSigCountEnd .covered .uncovered 3 : ℤ) = 2 := by
    rw [cylSigCountEnd_add_two_eq_matrix]; decide
  omega

/-- Counterexample to the intermediate cyclic-signature identity at `m = 3`: the candidate
difference evaluates to `18`, whereas `\overline{a}(3) = 15`. -/
theorem paper_cyclic_proof_2_counterexample :
    cylSigCount 3 ≠ 3 * cylSigCount 2 -
      (cylSigCountEnd .covered .occupied 2 + cylSigCountEnd .occupied .covered 2 +
        cylSigCountEnd .occupied .occupied 2) := by
  have h1 : (cylSigCountEnd .covered .occupied 2 : ℤ) = 1 := by
    rw [cylSigCountEnd_add_two_eq_matrix]; decide
  have h2 : (cylSigCountEnd .occupied .covered 2 : ℤ) = 1 := by
    rw [cylSigCountEnd_add_two_eq_matrix]; decide
  have h3 : (cylSigCountEnd .occupied .occupied 2 : ℤ) = 1 := by
    rw [cylSigCountEnd_add_two_eq_matrix]; decide
  rw [cylSigCount_three, cylSigCount_two]; omega

end CyclicSignatures

/-! ### 4. Explicit Small Domination Polynomials and Counterexamples -/

section ShowcaseAndErrata

private lemma isDominatingSet_boolFun_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → Bool) :
    G.IsDominatingSet ((Finset.univ.filter fun v ↦ f v = true : Finset V) : Set V) ↔
      ∀ u : V, f u = true ∨ ∃ v : V, f v = true ∧ G.Adj u v := by
  rw [isDominatingSet_iff]; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun u ↦ by rw [or_iff_not_imp_left]

private lemma card_dominatingFinsets_eq_bool {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.dominatingFinsets.card =
      (Finset.univ.filter fun f : V → Bool ↦
        ∀ u : V, f u = true ∨ ∃ v : V, f v = true ∧ G.Adj u v).card := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun S ↦ ⟨fun v ↦ decide (v ∈ S.1), Finset.mem_filter_univ _ |>.mpr fun u ↦ ?_⟩
      invFun := fun f ↦ ⟨Finset.univ.filter fun v ↦ f.1 v = true,
        (G.mem_dominatingFinsets _).mpr ((isDominatingSet_boolFun_iff G f.1).mpr
          ((Finset.mem_filter_univ _).mp f.2))⟩
      left_inv := fun S ↦ Subtype.ext <| by ext v; simp
      right_inv := fun f ↦ Subtype.ext <| by ext v; simp }
  have hdom := (G.mem_dominatingFinsets S.1).mp S.2
  by_cases hu : u ∈ S.1
  · exact Or.inl (by simp [hu])
  · obtain ⟨v, hv, hadj⟩ := hdom u hu; exact Or.inr ⟨v, by simp [Finset.mem_coe.mp hv], hadj⟩

private lemma dominationCount_eq_powersetCard_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.dominationCount k =
      ((Finset.univ : Finset V).powersetCard k |>.filter fun S ↦
        ∀ u : V, u ∈ S ∨ ∃ v ∈ S, G.Adj u v).card := by
  classical
  rw [dominationCount_def]; congr 1; ext S
  simp only [mem_dominatingSetsOfCard, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, isDominatingSet_iff, Finset.mem_coe]
  exact ⟨fun ⟨hdom, hc⟩ ↦ ⟨hc, fun u ↦ by rw [or_iff_not_imp_left]; exact hdom u⟩,
    fun ⟨hc, hdom⟩ ↦ ⟨fun u ↦ (or_iff_not_imp_left).mp (hdom u), hc⟩⟩

private lemma dominationCount_one_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.dominationCount 1 =
      (Finset.univ.filter fun v : V ↦ ∀ u : V, u = v ∨ G.Adj u v).card := by
  classical
  rw [dominationCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun S ↦ by
        have h1 : S.1.card = 1 := ((G.mem_dominatingSetsOfCard 1 S.1).mp S.2).2
        let v := Classical.choose (Finset.card_eq_one.mp h1)
        have hv : S.1 = {v} := Classical.choose_spec (Finset.card_eq_one.mp h1)
        refine ⟨v, Finset.mem_filter_univ _ |>.mpr fun u ↦ ?_⟩
        by_cases huv : u = v
        · exact Or.inl huv
        · obtain ⟨w, hw, hadj⟩ := ((G.mem_dominatingSetsOfCard 1 S.1).mp S.2).1 u
            (by simp [hv, huv])
          exact Or.inr (Finset.mem_singleton.mp (hv ▸ hw) ▸ hadj)
      invFun := fun v ↦ ⟨{v.1}, (G.mem_dominatingSetsOfCard 1 {v.1}).mpr ⟨fun u hu ↦ ?_, by simp⟩⟩
      left_inv := fun S ↦ Subtype.ext <|
        (Classical.choose_spec (Finset.card_eq_one.mp
          ((G.mem_dominatingSetsOfCard 1 S.1).mp S.2).2)).symm
      right_inv := fun v ↦ Subtype.ext <|
        (Finset.singleton_injective (Classical.choose_spec
          (Finset.card_eq_one.mp (Finset.card_singleton v.1)))).symm }
  have hv := (Finset.mem_filter_univ _).mp v.2 u
  simp only [Finset.mem_coe, Finset.mem_singleton] at hu
  exact hv.elim (fun h ↦ absurd h hu) (fun hadj ↦ ⟨v.1, Finset.mem_singleton_self _, hadj⟩)

private lemma dominationPolynomial_two_two_of_counts (G : SimpleGraph (Fin 2 × Fin 2))
    [DecidableRel G.Adj] (c1 c2 c3 : ℕ)
    (h1 : (Finset.univ.filter fun v : Fin 2 × Fin 2 ↦ ∀ u, u = v ∨ G.Adj u v).card = c1)
    (h2 : ((Finset.univ : Finset (Fin 2 × Fin 2)).powersetCard 2 |>.filter fun S ↦
      ∀ u, u ∈ S ∨ ∃ v ∈ S, G.Adj u v).card = c2)
    (h3 : ((Finset.univ : Finset (Fin 2 × Fin 2)).powersetCard 3 |>.filter fun S ↦
      ∀ u, u ∈ S ∨ ∃ v ∈ S, G.Adj u v).card = c3) :
    G.dominationPolynomial =
      Polynomial.C (c1 : ℤ) * Polynomial.X + Polynomial.C (c2 : ℤ) * Polynomial.X ^ 2 +
        Polynomial.C (c3 : ℤ) * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [dominationPolynomial_eq_sum_range]
  have hcard : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : G.dominationCount 0 = 0 := G.dominationCount_zero_of_nonempty
  have hc1 : G.dominationCount 1 = c1 := by rw [dominationCount_one_eq_filter]; exact h1
  have hc2 : G.dominationCount 2 = c2 := by rw [dominationCount_eq_powersetCard_filter]; exact h2
  have hc3 : G.dominationCount 3 = c3 := by rw [dominationCount_eq_powersetCard_filter]; exact h3
  have hc4 : G.dominationCount 4 = 1 := by rw [← hcard]; exact G.dominationCount_card_univ
  rw [hc0, hc1, hc2, hc3, hc4]
  simp only [Nat.cast_zero, Polynomial.C_0, zero_mul, zero_add, pow_one, Nat.cast_one,
    Polynomial.C_1, one_mul]

/-- Explicit domination polynomial of `G_{1 × 1}`. -/
theorem dominationPolynomial_gridGraph_one_one :
    (gridGraph 1 1).dominationPolynomial = Polynomial.X := by
  let e : gridGraph 1 1 ≃g (⊥ : SimpleGraph Unit) :=
    ⟨⟨fun _ ↦ (), fun _ ↦ (0, 0), fun x ↦ Subsingleton.elim _ x, fun _ ↦ rfl⟩,
      fun {x y} ↦ by simp [Subsingleton.elim x y]⟩
  rw [e.dominationPolynomial_eq, dominationPolynomial_bot_unit]

/-- Explicit domination polynomial of `G_{2 × 2}` (`6 z^2 + 4 z^3 + z^4`). -/
theorem dominationPolynomial_gridGraph_two_two :
    (gridGraph 2 2).dominationPolynomial =
      6 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  simpa [Nat.cast_ofNat] using dominationPolynomial_two_two_of_counts (gridGraph 2 2) 0 6 4
    (by decide) (by decide) (by decide)

/-- Explicit domination polynomial of `G_{\overline{2} × 2}` (`6 z^2 + 4 z^3 + z^4`). -/
theorem dominationPolynomial_cylinderGraph_two_two :
    (cylinderGraph 2 2).dominationPolynomial =
      6 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  simpa [Nat.cast_ofNat] using dominationPolynomial_two_two_of_counts (cylinderGraph 2 2) 0 6 4
    (by decide) (by decide) (by decide)

/-- Explicit domination polynomial of `G_{\overline{2} × \overline{2}}` (`6 z^2 + 4 z^3 + z^4`). -/
theorem dominationPolynomial_torusGraph_two_two :
    (torusGraph 2 2).dominationPolynomial =
      6 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  simpa [Nat.cast_ofNat] using dominationPolynomial_two_two_of_counts (torusGraph 2 2) 0 6 4
    (by decide) (by decide) (by decide)

/-- Explicit domination polynomial of `K_{2 × 2}` (`4 z + 6 z^2 + 4 z^3 + z^4`). -/
theorem dominationPolynomial_kingGraph_two_two :
    (kingGraph 2 2).dominationPolynomial =
      4 * Polynomial.X + 6 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  simpa [Nat.cast_ofNat] using dominationPolynomial_two_two_of_counts (kingGraph 2 2) 4 6 4
    (by decide) (by decide) (by decide)

/-- The king graph `K_{3 × 3}` has domination number `1`. -/
theorem dominationNumber_kingGraph_three_three :
    (kingGraph 3 3).dominationNumber = 1 := by
  refine le_antisymm ?_ (kingGraph 3 3).one_le_dominationNumber_of_nonempty
  refine (kingGraph 3 3).dominationNumber_le_of_isDominatingSet (S := {(1, 1)}) fun u hu ↦ ?_
  have hcov : ∀ u : Fin 3 × Fin 3, u = (1, 1) ∨ (kingGraph 3 3).Adj u (1, 1) := by decide
  rcases hcov u with rfl | hadj
  · exact absurd (Finset.mem_coe.mpr (Finset.mem_singleton_self _)) hu
  · exact ⟨(1, 1), Finset.mem_singleton_self _, hadj⟩

/-- The king graph `K_{3 × 3}` has `1` minimum dominating set of cardinality `1`. -/
theorem dominationCount_kingGraph_three_three_one :
    (kingGraph 3 3).dominationCount 1 = 1 := by
  rw [dominationCount_one_eq_filter]; decide

/-- The `3 × 3` grid graph `G_{3 × 3}` has `10` dominating sets of cardinality `3`. -/
theorem dominationCount_gridGraph_three_three_three :
    (gridGraph 3 3).dominationCount 3 = 10 := by
  rw [dominationCount_eq_powersetCard_filter]; decide

private lemma isDominatingSet_of_forall_finset {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (h : ∀ u : V, u ∈ S ∨ ∃ v ∈ S, G.Adj u v) : G.IsDominatingSet (S : Set V) :=
  fun u hu ↦ (h u).elim (fun hm ↦ absurd hm (by simpa using hu)) (by simp)

/-- The `3 × 3` grid graph `G_{3 × 3}` has domination number `3`. -/
theorem dominationNumber_gridGraph_three_three :
    (gridGraph 3 3).dominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · exact (gridGraph 3 3).dominationNumber_le_of_isDominatingSet
      (isDominatingSet_of_forall_finset _ {(0, 1), (1, 2), (2, 0)} (by decide))
  · by_contra hlt
    have hle : (gridGraph 3 3).dominationNumber ≤ 2 := by omega
    obtain ⟨S, hS, hcard⟩ := (gridGraph 3 3).exists_isDominatingSet_card_eq_dominationNumber
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with hc | hc | hc
    · rw [Finset.card_eq_zero.mp hc] at hS; simp at hS
    · have hpos : 0 < (gridGraph 3 3).dominationCount 1 :=
        Finset.card_pos.mpr ⟨S, (mem_dominatingSetsOfCard _ 1 S).mpr ⟨hS, hc⟩⟩
      have hc1 : (gridGraph 3 3).dominationCount 1 = 0 := by
        rw [dominationCount_one_eq_filter]; decide
      omega
    · have hpos : 0 < (gridGraph 3 3).dominationCount 2 :=
        Finset.card_pos.mpr ⟨S, (mem_dominatingSetsOfCard _ 2 S).mpr ⟨hS, hc⟩⟩
      have hc2 : (gridGraph 3 3).dominationCount 2 = 0 := by
        rw [dominationCount_eq_powersetCard_filter]; decide
      omega

section GridFourFour

private def cornerNB0 : Finset (Fin 4 × Fin 4) := {(0, 0), (0, 1), (1, 0)}
private def cornerNB1 : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (1, 3)}
private def cornerNB2 : Finset (Fin 4 × Fin 4) := {(2, 0), (3, 0), (3, 1)}
private def cornerNB3 : Finset (Fin 4 × Fin 4) := {(2, 3), (3, 2), (3, 3)}

private lemma cornerNB_union_card_le {S : Finset (Fin 4 × Fin 4)}
    (hS : (gridGraph 4 4).IsDominatingSet (S : Set (Fin 4 × Fin 4))) :
    (S ∩ cornerNB0).Nonempty ∧ (S ∩ cornerNB1).Nonempty ∧
      (S ∩ cornerNB2).Nonempty ∧ (S ∩ cornerNB3).Nonempty ∧
      ((S ∩ cornerNB0) ∪ (S ∩ cornerNB1) ∪ (S ∩ cornerNB2) ∪ (S ∩ cornerNB3) ⊆ S) ∧
      ((S ∩ cornerNB0) ∪ (S ∩ cornerNB1) ∪ (S ∩ cornerNB2) ∪ (S ∩ cornerNB3)).card =
        (S ∩ cornerNB0).card + (S ∩ cornerNB1).card +
          (S ∩ cornerNB2).card + (S ∩ cornerNB3).card := by
  have hstep : ∀ c : Fin 4 × Fin 4, ∀ N : Finset (Fin 4 × Fin 4),
      (∀ v : Fin 4 × Fin 4, v = c ∨ (gridGraph 4 4).Adj c v → v ∈ N) →
      (S ∩ N).Nonempty := fun c N hN ↦ by
    by_cases hc : c ∈ S
    · exact ⟨c, Finset.mem_inter.mpr ⟨hc, hN c (Or.inl rfl)⟩⟩
    · obtain ⟨v, hv, hadj⟩ := hS c (by simpa using hc)
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hN v (Or.inr hadj)⟩⟩
  have hd : Disjoint cornerNB0 cornerNB1 ∧ Disjoint cornerNB0 cornerNB2 ∧
      Disjoint cornerNB0 cornerNB3 ∧ Disjoint cornerNB1 cornerNB2 ∧
      Disjoint cornerNB1 cornerNB3 ∧ Disjoint cornerNB2 cornerNB3 := by decide
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hd
  have hd01 : Disjoint (S ∩ cornerNB0) (S ∩ cornerNB1) :=
    d01.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd012 : Disjoint ((S ∩ cornerNB0) ∪ (S ∩ cornerNB1)) (S ∩ cornerNB2) :=
    Finset.disjoint_union_left.mpr
      ⟨d02.mono Finset.inter_subset_right Finset.inter_subset_right,
       d12.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hd0123 : Disjoint ((S ∩ cornerNB0) ∪ (S ∩ cornerNB1) ∪ (S ∩ cornerNB2)) (S ∩ cornerNB3) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨d03.mono Finset.inter_subset_right Finset.inter_subset_right,
       d13.mono Finset.inter_subset_right Finset.inter_subset_right⟩,
      d23.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  refine ⟨hstep (0, 0) cornerNB0 (by decide), hstep (0, 3) cornerNB1 (by decide),
    hstep (3, 0) cornerNB2 (by decide), hstep (3, 3) cornerNB3 (by decide),
    Finset.union_subset (Finset.union_subset (Finset.union_subset
      Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left)
      Finset.inter_subset_left, ?_⟩
  rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
    Finset.card_union_of_disjoint hd01]

/-- The `4 × 4` grid graph has domination number `4`. -/
theorem dominationNumber_gridGraph_four_four :
    (gridGraph 4 4).dominationNumber = 4 := by
  refine le_antisymm ?_ ?_
  · exact (gridGraph 4 4).dominationNumber_le_of_isDominatingSet
      (isDominatingSet_of_forall_finset _ {(0, 1), (1, 3), (2, 0), (3, 2)} (by decide))
  · obtain ⟨S, hS, hcard⟩ := (gridGraph 4 4).exists_isDominatingSet_card_eq_dominationNumber
    obtain ⟨h0, h1, h2, h3, hsub, huc⟩ := cornerNB_union_card_le hS
    have := Finset.card_le_card hsub
    have := Finset.card_pos.mpr h0; have := Finset.card_pos.mpr h1
    have := Finset.card_pos.mpr h2; have := Finset.card_pos.mpr h3
    omega

/-- The `4 × 4` grid graph `G_{4 × 4}` has `2` minimum dominating sets of cardinality `4`. -/
theorem dominationCount_gridGraph_four_four_four :
    (gridGraph 4 4).dominationCount 4 = 2 := by
  let S₁ : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 3), (2, 0), (3, 2)}
  let S₂ : Finset (Fin 4 × Fin 4) := {(1, 0), (0, 2), (3, 1), (2, 3)}
  have hmem1 : S₁ ∈ (gridGraph 4 4).dominatingSetsOfCard 4 :=
    (mem_dominatingSetsOfCard _ 4 S₁).mpr
      ⟨isDominatingSet_of_forall_finset _ S₁ (by decide), by decide⟩
  have hmem2 : S₂ ∈ (gridGraph 4 4).dominatingSetsOfCard 4 :=
    (mem_dominatingSetsOfCard _ 4 S₂).mpr
      ⟨isDominatingSet_of_forall_finset _ S₂ (by decide), by decide⟩
  have hset : (gridGraph 4 4).dominatingSetsOfCard 4 = {S₁, S₂} := by
    ext S; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hS ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ hmem1) (fun heq ↦ heq ▸ hmem2)⟩
    obtain ⟨hdom, hcard⟩ := (mem_dominatingSetsOfCard _ 4 S).mp hS
    obtain ⟨h0, h1, h2, h3, hsub, huc⟩ := cornerNB_union_card_le hdom
    have := Finset.card_le_card hsub
    have := Finset.card_pos.mpr h0; have := Finset.card_pos.mpr h1
    have := Finset.card_pos.mpr h2; have := Finset.card_pos.mpr h3
    obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp (by omega : (S ∩ cornerNB0).card = 1)
    obtain ⟨v1, hv1⟩ := Finset.card_eq_one.mp (by omega : (S ∩ cornerNB1).card = 1)
    obtain ⟨v2, hv2⟩ := Finset.card_eq_one.mp (by omega : (S ∩ cornerNB2).card = 1)
    obtain ⟨v3, hv3⟩ := Finset.card_eq_one.mp (by omega : (S ∩ cornerNB3).card = 1)
    have heq_union : (S ∩ cornerNB0) ∪ (S ∩ cornerNB1) ∪ (S ∩ cornerNB2) ∪
        (S ∩ cornerNB3) = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hS_eq : S = {v0, v1, v2, v3} := by rw [← heq_union, hv0, hv1, hv2, hv3]; ext x; simp
    have hvalid : ∀ u : Fin 4 × Fin 4,
        u ∈ ({v0, v1, v2, v3} : Finset (Fin 4 × Fin 4)) ∨
          ∃ v ∈ ({v0, v1, v2, v3} : Finset (Fin 4 × Fin 4)), (gridGraph 4 4).Adj u v := fun u ↦ by
      by_cases hu : u ∈ S
      · exact Or.inl (hS_eq ▸ hu)
      · obtain ⟨v, hv, hadj⟩ := hdom u (by simpa using hu); exact Or.inr ⟨v, hS_eq ▸ hv, hadj⟩
    have hcheck : ∀ p ∈ cornerNB0 ×ˢ cornerNB1 ×ˢ cornerNB2 ×ˢ cornerNB3,
        (∀ u : Fin 4 × Fin 4,
          u ∈ ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin 4 × Fin 4)) ∨
            ∃ v ∈ ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin 4 × Fin 4)),
              (gridGraph 4 4).Adj u v) →
        p = ((0, 1), (1, 3), (2, 0), (3, 2)) ∨ p = ((1, 0), (0, 2), (3, 1), (2, 3)) := by
      decide
    have hpair := hcheck (v0, v1, v2, v3)
      (Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (hv0 ▸ Finset.mem_singleton_self v0)).2,
        Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (hv1 ▸ Finset.mem_singleton_self v1)).2,
        Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (hv2 ▸ Finset.mem_singleton_self v2)).2,
          (Finset.mem_inter.mp (hv3 ▸ Finset.mem_singleton_self v3)).2⟩⟩⟩) hvalid
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl hS_eq
    · exact Or.inr hS_eq
  rw [dominationCount_def, hset, Finset.card_pair (by decide)]

/-- The leading minimum-domination coefficient `d(G_{4 × 4}, 4)` equals `2`, not `20`. -/
theorem dominationCount_gridGraph_four_four_four_ne_twenty :
    (gridGraph 4 4).dominationCount 4 ≠ 20 := by
  rw [dominationCount_gridGraph_four_four_four]; omega

end GridFourFour

/-- Total number of dominating sets of the non-degenerate torus `torusGraph 3 3` (`421`). -/
theorem card_dominatingFinsets_torusGraph_three_three :
    (torusGraph 3 3).dominatingFinsets.card = 421 := by
  have h := eval_one_dominationPolynomial_torusGraph_three_three
  rw [(torusGraph 3 3).eval_one_dominationPolynomial] at h
  exact Int.ofNat.inj h

/-- Total number of dominating sets of the non-degenerate torus `torusGraph 3 6` (`176055`). -/
theorem card_dominatingFinsets_torusGraph_three_six :
    (torusGraph 3 6).dominatingFinsets.card = 176055 := by
  have h := eval_one_dominationPolynomial_torusGraph_three_six
  rw [(torusGraph 3 6).eval_one_dominationPolynomial] at h
  exact Int.ofNat.inj h

/-- Total dominating-set counts on non-degenerate tori `torusGraph 3 n` ($m, n \ge 3$) fail
supermultiplicativity in the cyclic coordinate:
`G_{\overline{3} × \overline{6}}(1) = 176055 < 177241 = G_{\overline{3} × \overline{3}}(1)^2`. -/
theorem card_dominatingFinsets_torusGraph_three_six_lt_sq :
    (torusGraph 3 6).dominatingFinsets.card < (torusGraph 3 3).dominatingFinsets.card ^ 2 := by
  rw [card_dominatingFinsets_torusGraph_three_six, card_dominatingFinsets_torusGraph_three_three]
  omega

/-- Total number of dominating sets of `cylinderGraph 3 1` (`7`). -/
theorem card_dominatingFinsets_cylinderGraph_three_one :
    (cylinderGraph 3 1).dominatingFinsets.card = 7 := by
  rw [card_dominatingFinsets_eq_bool]; decide

/-- Total number of dominating sets of `cylinderGraph 6 1` (`39`). -/
theorem card_dominatingFinsets_cylinderGraph_six_one :
    (cylinderGraph 6 1).dominatingFinsets.card = 39 := by
  rw [card_dominatingFinsets_eq_bool]; decide

/-- Total dominating-set counts on `cylinderGraph m 1` fail supermultiplicativity in the cyclic
width: `G_{\overline{6} × 1}(1) = 39 < 49 = G_{\overline{3} × 1}(1)^2`. -/
theorem card_dominatingFinsets_cylinderGraph_six_one_lt_sq :
    (cylinderGraph 6 1).dominatingFinsets.card <
      (cylinderGraph 3 1).dominatingFinsets.card ^ 2 := by
  rw [card_dominatingFinsets_cylinderGraph_six_one, card_dominatingFinsets_cylinderGraph_three_one]
  omega

end ShowcaseAndErrata

end Papers.arxiv_2408_08053
