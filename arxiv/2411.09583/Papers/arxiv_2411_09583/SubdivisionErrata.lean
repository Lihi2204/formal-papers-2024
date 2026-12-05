module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul G. Beckman, Michael O’Neil, "A
   Nonuniform Fast Hankel Transform", arXiv:2411.09583, https://arxiv.org/abs/2411.09583, DOI:
   https://doi.org/10.1137/25m1796758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09583.BlockDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Compiled Subdivision Errata

Verified counterexamples on canonical index blocks documenting three compiled-source
discrepancies in
the adaptive subdivision formulation under standard Lean axioms:

* `erratum_subdiv_optim_argmax_corner`: Maximizing the off-diagonal area objective over feasible
  pairs selects boundary corners `(m - 1, 0)` and `(0, m - 1)`.
* `erratum_subdiv_optim_argmax_linear_depth`: Repeatedly taking an argmax split peels one row and
  one column per step, yielding a chain of length `m - 1`.
* `erratum_subdiv_optim_missing_boundary_constraint`: Without the upper-right boundary constraint,
  the interior corner `(0, 0)` is the unique minimizer while argmax hits a boundary coordinate.
* `erratum_subdiv_algo_col_count_typo`: The mismatched column-count formula disagrees with the true
  subblock entry count in both directions across direct-evaluation thresholds.

## Source correspondence

* `src/methods.tex` (`eq:subdiv-optim`) and `src/subdiv-algo.tex` (line 11) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

public section

/-! ## Subdivision Optimization Objective and Feasibility -/

/-- Off-diagonal area objective `(j - j₀) * (k₁ - k) + (j₁ - j) * (k - k₀)` for box splitting. -/
def subdivOptimObj (j₀ j₁ k₀ k₁ j k : ℤ) : ℤ :=
  (j - j₀) * (k₁ - k) + (j₁ - j) * (k - k₀)

/-- Definitional unfolding of `subdivOptimObj`. -/
@[simp] theorem subdivOptimObj_def (j₀ j₁ k₀ k₁ j k : ℤ) :
    subdivOptimObj j₀ j₁ k₀ k₁ j k = (j - j₀) * (k₁ - k) + (j₁ - j) * (k - k₀) := by rfl

/-- Feasibility predicate for a split index `(j, k)` inside `[j₀, j₁] × [k₀, k₁]` satisfying
`ω j * r k ≤ z`. -/
def subdivOptimFeasible {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (j₀ j₁ k₀ k₁ j k : ℕ) : Prop :=
  j₀ ≤ j ∧ j ≤ j₁ ∧ k₀ ≤ k ∧ k ≤ k₁ ∧
    ∃ (hj : j < m) (hk : k < n), ω ⟨j, hj⟩ * r ⟨k, hk⟩ ≤ z

/-- Definitional characterization of `subdivOptimFeasible`. -/
@[simp] theorem subdivOptimFeasible_iff {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (j₀ j₁ k₀ k₁ j k : ℕ) :
    subdivOptimFeasible ω r z j₀ j₁ k₀ k₁ j k ↔
      j₀ ≤ j ∧ j ≤ j₁ ∧ k₀ ≤ k ∧ k ≤ k₁ ∧
        ∃ (hj : j < m) (hk : k < n), ω ⟨j, hj⟩ * r ⟨k, hk⟩ ≤ z := by rfl

/-- Maximality predicate asserting `(j, k)` maximizes `subdivOptimObj` over feasible pairs. -/
def IsSubdivOptimArgmax {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (j₀ j₁ k₀ k₁ j k : ℕ) : Prop :=
  subdivOptimFeasible ω r z j₀ j₁ k₀ k₁ j k ∧
    ∀ j' k', subdivOptimFeasible ω r z j₀ j₁ k₀ k₁ j' k' →
      subdivOptimObj j₀ j₁ k₀ k₁ j' k' ≤ subdivOptimObj j₀ j₁ k₀ k₁ j k

/-- Definitional characterization of `IsSubdivOptimArgmax`. -/
theorem isSubdivOptimArgmax_iff {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (j₀ j₁ k₀ k₁ j k : ℕ) :
    IsSubdivOptimArgmax ω r z j₀ j₁ k₀ k₁ j k ↔
      subdivOptimFeasible ω r z j₀ j₁ k₀ k₁ j k ∧
        ∀ j' k', subdivOptimFeasible ω r z j₀ j₁ k₀ k₁ j' k' →
          subdivOptimObj j₀ j₁ k₀ k₁ j' k' ≤ subdivOptimObj j₀ j₁ k₀ k₁ j k := by rfl

private lemma subdivOptimObj_square_identity (H j k : ℤ) :
    H * H - subdivOptimObj 0 H 0 H j k = (H - j) * (H - k) + j * k := by
  rw [subdivOptimObj_def]; ring

/-! ## Corner-Peeling and Linear-Depth Counterexamples -/

/-- On `m × m` (`m ≥ 3`) with `ω j = 2^j`, `r k = 2^k`, and `z = 2^(m - 1)`, the argmax of the
subdivision optimization objective is attained strictly at the corners `(m - 1, 0)` and
`(0, m - 1)`. -/
theorem erratum_subdiv_optim_argmax_corner {m : ℕ} (hm : 3 ≤ m) :
    let ω : Fin m → ℝ := fun j ↦ (2 : ℝ) ^ (j : ℕ)
    let r : Fin m → ℝ := fun k ↦ (2 : ℝ) ^ (k : ℕ)
    let z : ℝ := (2 : ℝ) ^ (m - 1)
    StrictMono ω ∧ StrictMono r ∧ (∀ j, 0 ≤ ω j) ∧ (∀ k, 0 ≤ r k) ∧
      IsSubdivOptimArgmax ω r z 0 (m - 1) 0 (m - 1) (m - 1) 0 ∧
      IsSubdivOptimArgmax ω r z 0 (m - 1) 0 (m - 1) 0 (m - 1) ∧
      (∀ j k, IsSubdivOptimArgmax ω r z 0 (m - 1) 0 (m - 1) j k →
        (j = m - 1 ∧ k = 0) ∨ (j = 0 ∧ k = m - 1)) := by
  intro ω r z
  have hω_mono : StrictMono ω := fun _ _ hab ↦
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hab
  have hpos : ∀ j : Fin m, 0 ≤ ω j := fun j ↦ by positivity
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hsq : ((m : ℤ) - 1) ^ 2 = ((m : ℤ) - 1) * ((m : ℤ) - 1) := by ring
  have hbound : ∀ j k, subdivOptimFeasible ω r z 0 (m - 1) 0 (m - 1) j k →
      subdivOptimObj 0 ((m : ℤ) - 1) 0 ((m : ℤ) - 1) j k ≤ ((m : ℤ) - 1) ^ 2 := by
    intro j k ⟨_, hj, _, hk, _⟩
    have hid := subdivOptimObj_square_identity ((m : ℤ) - 1) j k
    have h1 := mul_nonneg (show 0 ≤ (m : ℤ) - 1 - j by omega) (show 0 ≤ (m : ℤ) - 1 - k by omega)
    have h2 := mul_nonneg (show (0 : ℤ) ≤ j by omega) (show (0 : ℤ) ≤ k by omega)
    linarith
  have hf1 : subdivOptimFeasible ω r z 0 (m - 1) 0 (m - 1) (m - 1) 0 :=
    ⟨Nat.zero_le _, le_rfl, Nat.zero_le _, Nat.zero_le _, by omega, by omega, by simp [ω, r, z]⟩
  have hf2 : subdivOptimFeasible ω r z 0 (m - 1) 0 (m - 1) 0 (m - 1) :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, by omega, by omega, by simp [ω, r, z]⟩
  have hval1 : subdivOptimObj 0 ((m : ℤ) - 1) 0 ((m : ℤ) - 1) ((m : ℤ) - 1) 0 =
      ((m : ℤ) - 1) ^ 2 := by rw [subdivOptimObj_def]; ring
  have hval2 : subdivOptimObj 0 ((m : ℤ) - 1) 0 ((m : ℤ) - 1) 0 ((m : ℤ) - 1) =
      ((m : ℤ) - 1) ^ 2 := by rw [subdivOptimObj_def]; ring
  refine ⟨hω_mono, hω_mono, hpos, hpos,
    (isSubdivOptimArgmax_iff ..).mpr
      ⟨hf1, fun j' k' h ↦ by simp only [Nat.cast_zero, hm1]; rw [hval1]; exact hbound j' k' h⟩,
    (isSubdivOptimArgmax_iff ..).mpr
      ⟨hf2, fun j' k' h ↦ by simp only [Nat.cast_zero, hm1]; rw [hval2]; exact hbound j' k' h⟩,
    fun j k hjk ↦ ?_⟩
  rw [isSubdivOptimArgmax_iff] at hjk
  have hge := hjk.2 (m - 1) 0 hf1; simp only [Nat.cast_zero, hm1] at hge
  have heq : subdivOptimObj 0 ((m : ℤ) - 1) 0 ((m : ℤ) - 1) j k = ((m : ℤ) - 1) ^ 2 := by
    linarith [hbound j k hjk.1]
  have hid := subdivOptimObj_square_identity ((m : ℤ) - 1) j k
  have h1 := mul_nonneg (show 0 ≤ (m : ℤ) - 1 - j by have := hjk.1.2.1; omega)
    (show 0 ≤ (m : ℤ) - 1 - k by have := hjk.1.2.2.2.1; omega)
  have h2 := mul_nonneg (show (0 : ℤ) ≤ j by omega) (show (0 : ℤ) ≤ k by omega)
  have hp1 : ((m : ℤ) - 1 - j) * ((m : ℤ) - 1 - k) = 0 := by linarith
  have hp2 : (j : ℤ) * k = 0 := by linarith
  rcases mul_eq_zero.mp hp2 with hj0 | hk0
  · have hj_eq : j = 0 := by omega
    subst hj_eq
    exact Or.inr ⟨rfl, by have := (mul_eq_zero.mp hp1).resolve_left (by omega); omega⟩
  · have hk_eq : k = 0 := by omega
    subst hk_eq
    exact Or.inl ⟨by have := (mul_eq_zero.mp hp1).resolve_right (by omega); omega, rfl⟩

/-- Single mixed-child transition under an argmax split of box `b₁` to `b₂`. -/
def ArgmaxMixedStep {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (b₁ b₂ : IndexBlock m n) : Prop :=
  ∃ j k, IsSubdivOptimArgmax ω r z b₁.rowStart (b₁.rowEnd - 1) b₁.colStart (b₁.colEnd - 1) j k ∧
    ((∃ (hjr : b₁.rowStart < j + 1) (hjm : j + 1 ≤ m) (hkc : k + 1 < b₁.colEnd),
        b₂ = ⟨b₁.rowStart, j + 1, k + 1, b₁.colEnd, hjr, hjm, hkc, b₁.hColMax⟩) ∨
     (∃ (hjr : j + 1 < b₁.rowEnd) (hkc : b₁.colStart < k + 1) (hkn : k + 1 ≤ n),
        b₂ = ⟨j + 1, b₁.rowEnd, b₁.colStart, k + 1, hjr, b₁.hRowMax, hkc, hkn⟩))

/-- Definitional characterization of `ArgmaxMixedStep`. -/
theorem argmaxMixedStep_iff {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (b₁ b₂ : IndexBlock m n) :
    ArgmaxMixedStep ω r z b₁ b₂ ↔
      ∃ j k, IsSubdivOptimArgmax ω r z b₁.rowStart (b₁.rowEnd - 1) b₁.colStart (b₁.colEnd - 1) j k ∧
        ((∃ (hjr : b₁.rowStart < j + 1) (hjm : j + 1 ≤ m) (hkc : k + 1 < b₁.colEnd),
            b₂ = ⟨b₁.rowStart, j + 1, k + 1, b₁.colEnd, hjr, hjm, hkc, b₁.hColMax⟩) ∨
         (∃ (hjr : j + 1 < b₁.rowEnd) (hkc : b₁.colStart < k + 1) (hkn : k + 1 ≤ n),
            b₂ = ⟨j + 1, b₁.rowEnd, b₁.colStart, k + 1, hjr, b₁.hRowMax, hkc, hkn⟩)) := by rfl

private lemma argmax_anti_diagonal_peel {m : ℕ} (hm : 3 ≤ m)
    (b : IndexBlock m m) (hsq : b.numRows = b.numCols) (h2 : 2 ≤ b.numRows)
    (hinv : b.rowStart + b.colStart + b.numRows = m) :
    let ω : Fin m → ℝ := fun j ↦ (2 : ℝ) ^ (j : ℕ)
    let r : Fin m → ℝ := fun k ↦ (2 : ℝ) ^ (k : ℕ)
    let z : ℝ := (2 : ℝ) ^ (m - 2)
    ∃ b', ArgmaxMixedStep ω r z b b' ∧
      b'.numRows = b.numRows - 1 ∧ b'.numCols = b.numCols - 1 ∧
      b'.rowStart + b'.colStart + b'.numRows = m := by
  intro ω r z
  have hr_len := b.hRow; have hc_len := b.hCol; have hrm := b.hRowMax; have hcm := b.hColMax
  rw [IndexBlock.numRows_def] at hsq h2 hinv; rw [IndexBlock.numCols_def] at hsq
  let H : ℕ := b.rowEnd - 1 - b.rowStart
  have hobj_eq : ∀ j k : ℕ, b.rowStart ≤ j → b.colStart ≤ k →
      subdivOptimObj b.rowStart (b.rowEnd - 1 : ℕ) b.colStart (b.colEnd - 1 : ℕ) j k =
        (H : ℤ) * ((j - b.rowStart : ℕ) + (k - b.colStart : ℕ)) -
          2 * ((j - b.rowStart : ℕ) * (k - b.colStart : ℕ)) := by
    intro j k hj hk; rw [subdivOptimObj_def]
    rw [show (j : ℤ) - b.rowStart = ((j - b.rowStart : ℕ) : ℤ) by omega,
      show (k : ℤ) - b.colStart = ((k - b.colStart : ℕ) : ℤ) by omega,
      show ((b.rowEnd - 1 : ℕ) : ℤ) - j = (H : ℤ) - ((j - b.rowStart : ℕ) : ℤ) by omega,
      show ((b.colEnd - 1 : ℕ) : ℤ) - k = (H : ℤ) - ((k - b.colStart : ℕ) : ℤ) by omega]; ring
  have hfeas_iff : ∀ j k : ℕ, subdivOptimFeasible ω r z b.rowStart (b.rowEnd - 1)
      b.colStart (b.colEnd - 1) j k ↔
      b.rowStart ≤ j ∧ j ≤ b.rowEnd - 1 ∧ b.colStart ≤ k ∧ k ≤ b.colEnd - 1 ∧
        (j - b.rowStart) + (k - b.colStart) ≤ H - 1 := by
    intro j k; rw [subdivOptimFeasible_iff]; constructor
    · rintro ⟨hj0, hj1, hk0, hk1, _, _, hle⟩
      have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        (by simpa [ω, r, z, ← pow_add] using hle : (2 : ℝ) ^ (j + k) ≤ (2 : ℝ) ^ (m - 2))
      exact ⟨hj0, hj1, hk0, hk1, by omega⟩
    · rintro ⟨hj0, hj1, hk0, hk1, hsum⟩
      refine ⟨hj0, hj1, hk0, hk1, by omega, by omega, ?_⟩
      simpa [ω, r, z, ← pow_add] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show j + k ≤ m - 2 by omega)
  have hle_max : ∀ j k, subdivOptimFeasible ω r z b.rowStart (b.rowEnd - 1)
      b.colStart (b.colEnd - 1) j k →
      subdivOptimObj b.rowStart (b.rowEnd - 1 : ℕ) b.colStart (b.colEnd - 1 : ℕ) j k ≤
        (H : ℤ) * ((H : ℤ) - 1) := by
    intro j k hjk; rw [hfeas_iff] at hjk; rw [hobj_eq j k hjk.1 hjk.2.2.1]
    have hmul : 0 ≤ ((j - b.rowStart : ℕ) : ℤ) * ((k - b.colStart : ℕ) : ℤ) := by positivity
    have hsum : ((j - b.rowStart : ℕ) : ℤ) + ((k - b.colStart : ℕ) : ℤ) ≤ (H : ℤ) - 1 := by omega
    nlinarith [show (0 : ℤ) ≤ H by omega]
  have hf1 := (hfeas_iff (b.rowEnd - 2) b.colStart).mpr
    ⟨by omega, by omega, le_rfl, by omega, by omega⟩
  have hval1 : subdivOptimObj b.rowStart (b.rowEnd - 1 : ℕ) b.colStart (b.colEnd - 1 : ℕ)
      (b.rowEnd - 2 : ℕ) b.colStart = (H : ℤ) * ((H : ℤ) - 1) := by
    rw [hobj_eq (b.rowEnd - 2) b.colStart (by omega) le_rfl,
      show ((b.rowEnd - 2 - b.rowStart : ℕ) : ℤ) = (H : ℤ) - 1 by omega, Nat.sub_self]; simp
  let b' : IndexBlock m m :=
    ⟨b.rowStart, b.rowEnd - 1, b.colStart + 1, b.colEnd, by omega, by omega, by omega, hcm⟩
  refine ⟨b', (argmaxMixedStep_iff ..).mpr
    ⟨b.rowEnd - 2, b.colStart,
      (isSubdivOptimArgmax_iff ..).mpr ⟨hf1, fun j' k' hf' ↦ hval1 ▸ hle_max j' k' hf'⟩,
      Or.inl ⟨by omega, by omega, by omega, by ext <;> simp [b']; omega⟩⟩, ?_, ?_, ?_⟩
  · simp only [b', IndexBlock.numRows_def]; omega
  · simp only [b', IndexBlock.numCols_def]; omega
  · simp only [b', IndexBlock.numRows_def]; omega

/-- For any `m ≥ 3` on `ω j = 2^j`, `r k = 2^k`, and `z = 2^(m - 2)`, a chain of `m - 1`
`ArgmaxMixedStep` transitions reduces side length by `1` per step down to a `1 × 1` block. -/
theorem erratum_subdiv_optim_argmax_linear_depth {m : ℕ} (hm : 3 ≤ m) :
    let ω : Fin m → ℝ := fun j ↦ (2 : ℝ) ^ (j : ℕ)
    let r : Fin m → ℝ := fun k ↦ (2 : ℝ) ^ (k : ℕ)
    let z : ℝ := (2 : ℝ) ^ (m - 2)
    ∃ path : Fin m → IndexBlock m m,
      path ⟨0, by omega⟩ = IndexBlock.fullBlock (by omega) (by omega) ∧
      (∀ t : ℕ, (ht : t < m - 1) →
        ArgmaxMixedStep ω r z (path ⟨t, by omega⟩) (path ⟨t + 1, by omega⟩)) ∧
      (∀ t : ℕ, (ht : t < m) →
        (path ⟨t, ht⟩).numRows = m - t ∧ (path ⟨t, ht⟩).numCols = m - t) := by
  intro ω r z
  let nextBox (b : IndexBlock m m) : IndexBlock m m :=
    if h : b.numRows = b.numCols ∧ 2 ≤ b.numRows ∧ b.rowStart + b.colStart + b.numRows = m then
      Classical.choose (argmax_anti_diagonal_peel hm b h.1 h.2.1 h.2.2) else b
  let seq (t : ℕ) : IndexBlock m m :=
    Nat.iterate nextBox t (IndexBlock.fullBlock (by omega) (by omega))
  have hnext_eq : ∀ t, (h : (seq t).numRows = (seq t).numCols ∧ 2 ≤ (seq t).numRows ∧
      (seq t).rowStart + (seq t).colStart + (seq t).numRows = m) →
      seq (t + 1) = Classical.choose (argmax_anti_diagonal_peel hm (seq t) h.1 h.2.1 h.2.2) := by
    intro t h
    rw [show seq (t + 1) = nextBox (seq t) from
      Function.iterate_succ_apply' nextBox t (IndexBlock.fullBlock (by omega) (by omega))]
    dsimp only [nextBox]; split_ifs; rfl
  have hseq_inv : ∀ t : ℕ, t < m →
      (seq t).numRows = m - t ∧ (seq t).numCols = m - t ∧
        (seq t).rowStart + (seq t).colStart + (seq t).numRows = m := by
    intro t; induction t with
    | zero => intro _; simp [seq]
    | succ t ih =>
      intro ht; have iht := ih (by omega)
      have hcond : (seq t).numRows = (seq t).numCols ∧ 2 ≤ (seq t).numRows ∧
          (seq t).rowStart + (seq t).colStart + (seq t).numRows = m :=
        ⟨by omega, by omega, iht.2.2⟩
      have hspec := Classical.choose_spec
        (argmax_anti_diagonal_peel hm (seq t) hcond.1 hcond.2.1 hcond.2.2)
      rw [hnext_eq t hcond]; exact ⟨by omega, by omega, hspec.2.2.2⟩
  refine ⟨fun t ↦ seq t.1, rfl, ?_, fun t ht ↦ ⟨(hseq_inv t ht).1, (hseq_inv t ht).2.1⟩⟩
  intro t ht; have iht := hseq_inv t (by omega)
  have hcond : (seq t).numRows = (seq t).numCols ∧ 2 ≤ (seq t).numRows ∧
      (seq t).rowStart + (seq t).colStart + (seq t).numRows = m :=
    ⟨by omega, by omega, iht.2.2⟩
  have hspec := Classical.choose_spec
    (argmax_anti_diagonal_peel hm (seq t) hcond.1 hcond.2.1 hcond.2.2)
  dsimp only; rw [hnext_eq t hcond]; exact hspec.1

/-! ## Missing Boundary Constraint and Column-Count Counterexamples -/

/-- On `ω = r = ![1, 3/2, 2]` with `z = 3`, `(0, 0)` is feasible and the unique minimizer of
`subdivOptimObj` yet `ω 1 * r 1 ≤ z`, while every argmax hits `j = 2` or `k = 2`. -/
theorem erratum_subdiv_optim_missing_boundary_constraint :
    let ω : Fin 3 → ℝ := ![1, 3 / 2, 2]
    let r : Fin 3 → ℝ := ![1, 3 / 2, 2]
    let z : ℝ := 3
    StrictMono ω ∧ StrictMono r ∧ (∀ j, 0 ≤ ω j) ∧ (∀ k, 0 ≤ r k) ∧
      (ω ⟨0, by decide⟩ * r ⟨0, by decide⟩ ≤ z ∧ z < ω ⟨2, by decide⟩ * r ⟨2, by decide⟩) ∧
      subdivOptimFeasible ω r z 0 2 0 2 0 0 ∧
      (∀ j k, subdivOptimFeasible ω r z 0 2 0 2 j k → (j ≠ 0 ∨ k ≠ 0) →
        subdivOptimObj 0 2 0 2 0 0 < subdivOptimObj 0 2 0 2 j k) ∧
      ω ⟨1, by decide⟩ * r ⟨1, by decide⟩ ≤ z ∧
      (∀ j k, IsSubdivOptimArgmax ω r z 0 2 0 2 j k → j = 2 ∨ k = 2) := by
  intro ω r z
  have hω_mono : StrictMono ω := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [ω] <;> norm_num
  have hpos : ∀ j : Fin 3, 0 ≤ ω j := fun j ↦ by fin_cases j <;> norm_num [ω]
  have hf00 : subdivOptimFeasible ω r z 0 2 0 2 0 0 :=
    ⟨le_rfl, by decide, le_rfl, by decide, by decide, by decide, by norm_num [ω, r, z]⟩
  have hf20 : subdivOptimFeasible ω r z 0 2 0 2 2 0 :=
    ⟨by decide, le_rfl, le_rfl, by decide, by decide, by decide, by norm_num [ω, r, z]⟩
  have h0f : ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have h1f : ∀ h : 1 < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have h2f : ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  refine ⟨hω_mono, hω_mono, hpos, hpos, ⟨by norm_num [ω, r, z], by norm_num [ω, r, z]⟩,
    hf00, ?_, by norm_num [ω, r, z], ?_⟩
  · intro j k ⟨_, hj, _, hk, _, _, hle⟩ hne; rw [subdivOptimObj_def, subdivOptimObj_def]
    interval_cases j <;> interval_cases k <;> simp only [h0f, h1f, h2f, ω, r, z] at hle
    all_goals norm_num at hle
    all_goals first | decide | omega
  · intro j k hjk
    rw [isSubdivOptimArgmax_iff] at hjk
    have hge := hjk.2 2 0 hf20; obtain ⟨_, hj, _, hk, _, _, hle⟩ := hjk.1
    rw [subdivOptimObj_def, subdivOptimObj_def] at hge
    interval_cases j <;> interval_cases k <;> simp only [h0f, h1f, h2f, ω, r, z] at hle
    all_goals norm_num at hle
    all_goals try exact Or.inl rfl
    all_goals try exact Or.inr rfl
    all_goals norm_num at hge

/-- True entry count `(j₁ - j) * (k - k₀ + 1)` for the lower-left mixed subblock. -/
def subBlockEntryCount (j₁ j k k₀ : ℕ) : ℕ := (j₁ - j) * (k - k₀ + 1)

/-- Column-count formula `(j₁ - j) * (k₁ - k + 1)` with `k₁ - k` instead of `k - k₀`. -/
def subdivAlgoLine11Formula (j₁ j k₁ k : ℕ) : ℕ := (j₁ - j) * (k₁ - k + 1)

/-- Definitional unfolding of `subBlockEntryCount`. -/
@[simp] theorem subBlockEntryCount_def (j₁ j k k₀ : ℕ) :
    subBlockEntryCount j₁ j k k₀ = (j₁ - j) * (k - k₀ + 1) := by rfl

/-- Definitional unfolding of `subdivAlgoLine11Formula`. -/
@[simp] theorem subdivAlgoLine11Formula_def (j₁ j k₁ k : ℕ) :
    subdivAlgoLine11Formula j₁ j k₁ k = (j₁ - j) * (k₁ - k + 1) := by rfl

/-- The formula `(j₁ - j) * (k₁ - k + 1)` disagrees with `(j₁ - j) * (k - k₀ + 1)`, misclassifying
direct versus mixed subblocks in both directions across size thresholds. -/
theorem erratum_subdiv_algo_col_count_typo :
    subBlockEntryCount 2 0 1 0 = 4 ∧ subdivAlgoLine11Formula 2 0 1 1 = 2 ∧
    (3 < subBlockEntryCount 2 0 1 0 ∧ subdivAlgoLine11Formula 2 0 1 1 ≤ 3) ∧
    subBlockEntryCount 1 0 0 0 = 1 ∧ subdivAlgoLine11Formula 1 0 3 0 = 4 ∧
    (subBlockEntryCount 1 0 0 0 ≤ 2 ∧ 2 < subdivAlgoLine11Formula 1 0 3 0) := by
  simp only [subBlockEntryCount_def, subdivAlgoLine11Formula_def]; decide

end

end Papers.arxiv_2411_09583
