module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Combinatorics.TypeBStirling.QStirling
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2404_14439.TypeBFoata
import Mathlib.Algebra.BigOperators.Fin

/-!
# Type B Reduced Row Echelon Matrices and Dual Major Index

This module formalizes the type B reduced row echelon matrices $RR(\langle n \rangle, k)$, the
bijection $h : S_B(\langle n \rangle, k) \simeq RR(\langle n \rangle, k)$, the matrix major-index
identity $\mathrm{maj}(h(\pi)) = \mathrm{maj}(\pi)$, the 9-by-17 matrix benchmark, and the type B
dual descent multiset $\widehat{\mathrm{Des}\,\pi}$, dual major index $\widehat{\mathrm{maj}_B}$,
and generating-function recurrence from Section 3 of Amrita Acharyya, *"Type B Set partitions, an
analogue of restricted growth functions"* (`arXiv:2404.14439v1`, lines 516--525 and 603--641),
under standard Lean axioms.

## Main declarations

- `ReducedRowEchelonB.IsRREB`, `ReducedRowEchelonB`: type B reduced row echelon
  $(2k + 1) \times (2n + 1)$ matrices $RR(\langle n \rangle, k)$ over $\mathbb{Z}$.
- `toReducedMatrix`, `ofReducedMatrix`, `equivReducedRowEchelonB`: canonical bijection
  $h : S_B(\langle n \rangle, k) \simeq RR(\langle n \rangle, k)$.
- `ReducedRowEchelonB.maj`, `maj_toReducedMatrix`: south-west matrix major index and
  $\mathrm{maj}(h(\rho)) = \mathrm{maj}(\rho)$.
- `examplePartition615`, `toReducedMatrix_examplePartition615_maj`: 9-by-17 benchmark.
- `StandardSignedPartition.dualDescentCount`, `dualDescentMultiset`, `dualMaj`, `dualMajGF`,
  `dualMajGF_succ_succ`, `dualMajGF_eq`: dual descent multiset, dual major index, recurrence, and
  closed-form evaluation $q^{k(k+1)} S_B[n, k]_q$.
- `StandardSignedPartition.dualMajLiteral`, `dualMajLiteral_recurrence_counterexample`: literal
  strict-inequality variant ($s > m_{i-1}$) and $(n, k, q) = (1, 1, 2)$ counterexample.

## Source correspondence and formalization notes

Source file: `main.tex` (`arXiv:2404.14439v1`):

- Definition 31 (lines 516--525, $RR(\langle n \rangle, k)$): `ReducedRowEchelonB`,
  `leading_sign_before_flipped`, `pivot_sign_parity`.
- Theorem 44 and $h$ (lines 603--627, $\mathrm{maj}(h(\pi)) = \mathrm{maj}(\pi)$, 9-by-17
  benchmark): `equivReducedRowEchelonB`, `maj_toReducedMatrix`, `examplePartition615`.
  **Formalization note (lines 606--608, 617--627)**: lines 606--607 omit the column-index mapping
  `0 ↦ 0`, `-(r + 1) ↦ 2r + 1`, `+(r + 1) ↦ 2r + 2` (using `j` both as element and column index),
  and the displayed $9 \times 17$ matrix leaves 0-indexed column `7` zero and shifts `-4` and
  `±5..±7` right by 1 so column `15` receives both `-1` (`-8 ∈ S_5`) and `+1` (`7 ∈ S_8`);
  `toReducedMatrix` places `±4, ±7, ±8` in columns `(7, 8)`, `(13, 14)`, `(15, 16)` (with
  `(1, 8) = 1` and `(2, 7) = -1`), preserving $\mathrm{maj}(h(\pi)) = 10$.
- Definition 45 and Theorem 46 (lines 631--641, $\widehat{\mathrm{Des}\,\pi}$,
  $\widehat{\mathrm{maj}_B}$, recurrence): `dualMajGF_succ_succ`, `dualMajGF_eq`.
  **Formalization note (line 633)**: strict $s > m_{i-2}$ gives `1 ≠ 4` at $(n, k, q) = (1, 1, 2)$
  (`dualMajLiteral_recurrence_counterexample`); weak $s \ge m_{i-2}$ holds.
-/

public section

namespace Papers.arxiv_2404_14439

open scoped Finset

private lemma fin_odd_cases {m : ℕ} (idx : Fin (2 * m + 1)) :
    idx = 0 ∨ (∃ p : Fin m, idx = ⟨2 * p.1 + 1, by omega⟩) ∨
      (∃ p : Fin m, idx = ⟨2 * p.1 + 2, by omega⟩) := by
  rcases idx with ⟨_ | v, hv⟩
  · exact Or.inl rfl
  · rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
    · exact Or.inr (Or.inl ⟨⟨v / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨v / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)

/-! ### 1. Type B Reduced Row Echelon Matrices $RR(\langle n \rangle, k)$ -/

namespace ReducedRowEchelonB

/-- Predicate characterizing $(2k + 1) \times (2n + 1)$ type B reduced row echelon matrices
$M \in RR(\langle n \rangle, k)$ over $\mathbb{Z}$, with column `0` for `0`, odd columns
`2r + 1` carrying `-1` for `-(r + 1)`, and even columns `2r + 2` carrying `+1` for `+(r + 1)`.
-/
def IsRREB {n k : ℕ} (M : Matrix (Fin (2 * k + 1)) (Fin (2 * n + 1)) ℤ) : Prop :=
  (∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) ∧ M 0 0 = 1 ∧
  (∀ r : Fin n, (M 0 ⟨2 * r.1 + 1, by omega⟩ = -1 ∧ M 0 ⟨2 * r.1 + 2, by omega⟩ = 1) ∨
    (M 0 ⟨2 * r.1 + 1, by omega⟩ = 0 ∧ M 0 ⟨2 * r.1 + 2, by omega⟩ = 0)) ∧
  (∀ i, ∃ j, M i j ≠ 0) ∧ (∀ j, ∃! i, M i j ≠ 0) ∧
  (∀ (p : Fin k) (r : Fin n),
    let i₁ : Fin (2 * k + 1) := ⟨2 * p.1 + 1, by omega⟩
    let i₂ : Fin (2 * k + 1) := ⟨2 * p.1 + 2, by omega⟩
    let j₁ : Fin (2 * n + 1) := ⟨2 * r.1 + 1, by omega⟩
    let j₂ : Fin (2 * n + 1) := ⟨2 * r.1 + 2, by omega⟩
    (M i₁ j₁ = -1 ∧ M i₂ j₂ = 1 ∧ M i₁ j₂ = 0 ∧ M i₂ j₁ = 0) ∨
    (M i₁ j₂ = 1 ∧ M i₂ j₁ = -1 ∧ M i₁ j₁ = 0 ∧ M i₂ j₂ = 0) ∨
    (M i₁ j₁ = 0 ∧ M i₂ j₂ = 0 ∧ M i₁ j₂ = 0 ∧ M i₂ j₁ = 0)) ∧
  (∀ p : Fin k, ∃ r : Fin n, M ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -1 ∧
    M ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1 ∧
    ∀ r' : Fin n, r' < r → M ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 1, by omega⟩ = 0 ∧
      M ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ = 0) ∧
  (∀ p q : Fin k, p < q → ∀ r : Fin n,
    M ⟨2 * q.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ ≠ 0 →
    ∃ r' : Fin n, r' < r ∧ M ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ ≠ 0)

/-- Computable decidability of `ReducedRowEchelonB.IsRREB`. -/
instance instDecidablePredIsRREB {n k : ℕ} : DecidablePred (@IsRREB n k) := fun M ↦
  let f : Fin (2 * k + 1) → Fin (2 * n + 1) → ℤ := fun i j ↦ M i j
  decidable_of_iff
    ((∀ i j, f i j = 0 ∨ f i j = 1 ∨ f i j = -1) ∧ f 0 0 = 1 ∧
      (∀ r : Fin n, (f 0 ⟨2 * r.1 + 1, by omega⟩ = -1 ∧ f 0 ⟨2 * r.1 + 2, by omega⟩ = 1) ∨
        (f 0 ⟨2 * r.1 + 1, by omega⟩ = 0 ∧ f 0 ⟨2 * r.1 + 2, by omega⟩ = 0)) ∧
      (∀ i, ∃ j, f i j ≠ 0) ∧ (∀ j, ∃ i, f i j ≠ 0 ∧ ∀ y, f y j ≠ 0 → y = i) ∧
      (∀ (p : Fin k) (r : Fin n),
        let i₁ : Fin (2 * k + 1) := ⟨2 * p.1 + 1, by omega⟩
        let i₂ : Fin (2 * k + 1) := ⟨2 * p.1 + 2, by omega⟩
        let j₁ : Fin (2 * n + 1) := ⟨2 * r.1 + 1, by omega⟩
        let j₂ : Fin (2 * n + 1) := ⟨2 * r.1 + 2, by omega⟩
        (f i₁ j₁ = -1 ∧ f i₂ j₂ = 1 ∧ f i₁ j₂ = 0 ∧ f i₂ j₁ = 0) ∨
        (f i₁ j₂ = 1 ∧ f i₂ j₁ = -1 ∧ f i₁ j₁ = 0 ∧ f i₂ j₂ = 0) ∨
        (f i₁ j₁ = 0 ∧ f i₂ j₂ = 0 ∧ f i₁ j₂ = 0 ∧ f i₂ j₁ = 0)) ∧
      (∀ p : Fin k, ∃ r : Fin n, f ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -1 ∧
        f ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1 ∧
        ∀ r' : Fin n, r' < r → f ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 1, by omega⟩ = 0 ∧
          f ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ = 0) ∧
      (∀ p q : Fin k, p < q → ∀ r : Fin n,
        f ⟨2 * q.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ ≠ 0 →
        ∃ r' : Fin n, r' < r ∧ f ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ ≠ 0))
    (by rfl)

end ReducedRowEchelonB

/-- A type B reduced row echelon matrix $M \in RR(\langle n \rangle, k)$ of size
$(2k + 1) \times (2n + 1)$ with entries in $\{-1, 0, 1\}$. -/
@[ext]
structure ReducedRowEchelonB (n k : ℕ) where
  /-- Underlying $(2k + 1) \times (2n + 1)$ integer matrix. -/
  mat : Matrix (Fin (2 * k + 1)) (Fin (2 * n + 1)) ℤ
  /-- Type B reduced row echelon form condition. -/
  isRREB : ReducedRowEchelonB.IsRREB mat
  deriving DecidableEq

namespace ReducedRowEchelonB
section BasicAPI
variable {n k : ℕ}

/-- Every entry of `M : ReducedRowEchelonB n k` lies in `{0, 1, -1}`. -/
lemma entries_mem (M : ReducedRowEchelonB n k) (i : Fin (2 * k + 1)) (j : Fin (2 * n + 1)) :
    M.mat i j = 0 ∨ M.mat i j = 1 ∨ M.mat i j = -1 := M.isRREB.1 i j

/-- The top-left entry `(0, 0)` of `M : ReducedRowEchelonB n k` equals `1`. -/
@[simp, grind =]
lemma mat_zero_zero (M : ReducedRowEchelonB n k) : M.mat 0 0 = 1 := M.isRREB.2.1

/-- Row `0` pair-symmetry condition on `M : ReducedRowEchelonB n k`. -/
lemma zero_row_pairs (M : ReducedRowEchelonB n k) (r : Fin n) :
    (M.mat 0 ⟨2 * r.1 + 1, by omega⟩ = -1 ∧ M.mat 0 ⟨2 * r.1 + 2, by omega⟩ = 1) ∨
      (M.mat 0 ⟨2 * r.1 + 1, by omega⟩ = 0 ∧ M.mat 0 ⟨2 * r.1 + 2, by omega⟩ = 0) :=
  M.isRREB.2.2.1 r

/-- Every row of `M : ReducedRowEchelonB n k` has at least one nonzero entry. -/
lemma row_nonempty (M : ReducedRowEchelonB n k) (i : Fin (2 * k + 1)) :
    ∃ j : Fin (2 * n + 1), M.mat i j ≠ 0 := M.isRREB.2.2.2.1 i

/-- Every column of `M : ReducedRowEchelonB n k` has a unique nonzero entry. -/
lemma col_unique (M : ReducedRowEchelonB n k) (j : Fin (2 * n + 1)) :
    ∃! i : Fin (2 * k + 1), M.mat i j ≠ 0 := M.isRREB.2.2.2.2.1 j

/-- $2 \times 2$ paired row-column block structure of `M : ReducedRowEchelonB n k` (either
`[-1, 0; 0, 1]`, anti-diagonal `[0, 1; -1, 0]`, or zero). -/
lemma pair_blocks (M : ReducedRowEchelonB n k) (p : Fin k) (r : Fin n) :
    (M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -1 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1 ∧
      M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 0 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = 0) ∨
    (M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -1 ∧
      M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = 0 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 0) ∨
    (M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = 0 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 0 ∧
      M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 0 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = 0) :=
  M.isRREB.2.2.2.2.2.1 p r

/-- Leftmost pivot existence and `(-1, 1)` sign condition for row pair `p`. -/
lemma pivot_sign (M : ReducedRowEchelonB n k) (p : Fin k) :
    ∃ r : Fin n, M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -1 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1 ∧
      ∀ r' : Fin n, r' < r → M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 1, by omega⟩ = 0 ∧
        M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ = 0 :=
  M.isRREB.2.2.2.2.2.2.1 p

/-- Row-echelon ordering across row pairs `p < q`. -/
lemma echelon_order (M : ReducedRowEchelonB n k) {p q : Fin k} (hpq : p < q) {r : Fin n}
    (hr : M.mat ⟨2 * q.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ ≠ 0) :
    ∃ r' : Fin n, r' < r ∧ M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ ≠ 0 :=
  M.isRREB.2.2.2.2.2.2.2 p q hpq r hr

/-- Column `0` vanishes outside row `0`. -/
@[simp, grind =]
lemma mat_col_zero_of_ne_zero (M : ReducedRowEchelonB n k) {i : Fin (2 * k + 1)} (hi : i ≠ 0) :
    M.mat i 0 = 0 :=
  by_contra fun hne ↦ let ⟨_, _, hu⟩ := M.col_unique 0; hi ((hu i hne).trans (hu 0 (by simp)).symm)

/-- Every odd column `2r + 1` has entries in `{0, -1}` (never `1`). -/
lemma mat_odd_col_ne_one (M : ReducedRowEchelonB n k) (i : Fin (2 * k + 1)) (r : Fin n) :
    M.mat i ⟨2 * r.1 + 1, by omega⟩ ≠ 1 := by
  rcases fin_odd_cases i with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rcases M.zero_row_pairs r with h | h <;> omega
  · rcases M.pair_blocks p r with h | h | h <;> omega
  · rcases M.pair_blocks p r with h | h | h <;> omega

/-- Every positive even column `2r + 2` has entries in `{0, 1}` (never `-1`). -/
lemma mat_even_col_ne_neg_one (M : ReducedRowEchelonB n k) (i : Fin (2 * k + 1)) (r : Fin n) :
    M.mat i ⟨2 * r.1 + 2, by omega⟩ ≠ -1 := by
  rcases fin_odd_cases i with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rcases M.zero_row_pairs r with h | h <;> omega
  · rcases M.pair_blocks p r with h | h | h <;> omega
  · rcases M.pair_blocks p r with h | h | h <;> omega

/-- Prior to any anti-diagonal `[0, 1; -1, 0]` block in rows `(2p + 1, 2p + 2)`, there appears a
`[-1, 0; 0, 1]` block in the same two rows at an earlier column pair. -/
theorem leading_sign_before_flipped (M : ReducedRowEchelonB n k) (p : Fin k) (r : Fin n)
    (h1 : M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1)
    (h2 : M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -1) :
    ∃ r₀ : Fin n, r₀ < r ∧ M.mat ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r₀.1 + 1, by omega⟩ = -1 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r₀.1 + 2, by omega⟩ = 1 := by
  obtain ⟨r₀, ho, he, hm⟩ := M.pivot_sign p; refine ⟨r₀, ?_, ho, he⟩
  rcases lt_trichotomy r₀ r with hlt | rfl | hgt
  · exact hlt
  · rcases M.pair_blocks p r₀ with h | h | h <;> omega
  · have := (hm r hgt).1; omega

/-- For every row `i`, its leftmost nonzero entry equals `1` when `i.1` is even (1-indexed odd row)
and `-1` when `i.1` is odd (1-indexed even row). -/
theorem pivot_sign_parity (M : ReducedRowEchelonB n k) (i : Fin (2 * k + 1)) :
    ∃ j : Fin (2 * n + 1), M.mat i j = (if i.1 % 2 = 0 then 1 else -1) ∧
      ∀ j' : Fin (2 * n + 1), j' < j → M.mat i j' = 0 := by
  rcases fin_odd_cases i with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨0, by simp, fun j' hj' ↦ absurd hj' (Fin.not_lt_zero j')⟩
  · obtain ⟨r₀, ho, _, hm⟩ := M.pivot_sign p
    refine ⟨⟨2 * r₀.1 + 1, by omega⟩, by simpa [Nat.add_mod] using ho, fun j' hj' ↦ ?_⟩
    rcases fin_odd_cases j' with rfl | ⟨r', rfl⟩ | ⟨r', rfl⟩
    · exact M.mat_col_zero_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))
    · have hz := hm r' (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hj'; dsimp at this; omega))
      rcases M.pair_blocks p r' with h | h | h <;> omega
    · have hz := hm r' (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hj'; dsimp at this; omega))
      rcases M.pair_blocks p r' with h | h | h <;> omega
  · obtain ⟨r₀, ho, he, hm⟩ := M.pivot_sign p
    refine ⟨⟨2 * r₀.1 + 2, by omega⟩, by simpa using he, fun j' hj' ↦ ?_⟩
    rcases fin_odd_cases j' with rfl | ⟨r', rfl⟩ | ⟨r', rfl⟩
    · exact M.mat_col_zero_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))
    · have hjle : r'.1 ≤ r₀.1 := by have := Fin.lt_def.mp hj'; dsimp at this; omega
      rcases eq_or_lt_of_le hjle with hreq | hrlt
      · obtain rfl : r' = r₀ := Fin.ext hreq
        rcases M.pair_blocks p r' with h | h | h <;> omega
      · exact (hm r' (Fin.mk_lt_mk.mpr hrlt)).1
    · exact (hm r' (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hj'; dsimp at this; omega))).2

/-- Encoding of `{0, 1, -1}` into `Fin 3` (`0 ↦ 0, 1 ↦ 1, -1 ↦ 2`). -/
def entryToFin3 (z : ℤ) : Fin 3 := if z = 1 then 1 else if z = -1 then 2 else 0

private lemma fin3_roundtrip {z : ℤ} (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    (![0, 1, -1] : Fin 3 → ℤ) (entryToFin3 z) = z := by rcases hz with rfl | rfl | rfl <;> decide

private lemma entryToFin3_roundtrip (x : Fin 3) :
    entryToFin3 ((![0, 1, -1] : Fin 3 → ℤ) x) = x := by fin_cases x <;> decide

/-- Equivalence of `ReducedRowEchelonB n k` with valid `Fin 3`-valued tables encoding `{0, 1, -1}`.
-/
def equivFin3Table (n k : ℕ) : ReducedRowEchelonB n k ≃
    {f : Fin (2 * k + 1) → Fin (2 * n + 1) → Fin 3 //
      IsRREB (Matrix.of fun i j ↦ ![0, 1, -1] (f i j))} where
  toFun M := ⟨fun i j ↦ entryToFin3 (M.mat i j), by
    have hm : (Matrix.of fun i j ↦ (![0, 1, -1] : Fin 3 → ℤ) (entryToFin3 (M.mat i j))) = M.mat :=
      Matrix.ext fun i j ↦ fin3_roundtrip (M.entries_mem i j)
    simpa only [hm] using M.isRREB⟩
  invFun f := ⟨Matrix.of fun i j ↦ ![0, 1, -1] (f.1 i j), f.2⟩
  left_inv M := by ext i j; exact fin3_roundtrip (M.entries_mem i j)
  right_inv f := by ext i j; exact congrArg Fin.val (entryToFin3_roundtrip (f.1 i j))

/-- Constructive `Fintype` instance on $RR(\langle n \rangle, k)$. -/
instance instFintype (n k : ℕ) : Fintype (ReducedRowEchelonB n k) :=
  Fintype.ofEquiv _ (equivFin3Table n k).symm

/-- Computable decidability for existence of a `+1` entry strictly south-west of `(i, j)`. -/
scoped instance instDecidableSouthWestOne (M : Matrix (Fin (2 * k + 1)) (Fin (2 * n + 1)) ℤ)
    (i : Fin (2 * k + 1)) (j : Fin (2 * n + 1)) :
    Decidable (∃ i' : Fin (2 * k + 1), ∃ j' : Fin (2 * n + 1),
      i < i' ∧ j' < j ∧ M i' j' = 1) :=
  decidable_of_iff
    (∃ p : Fin (2 * k + 1) × Fin (2 * n + 1), i < p.1 ∧ p.2 < j ∧ M p.1 p.2 = 1) Prod.exists

/-- South-west matrix major index $\mathrm{maj}(M)$ on $RR(\langle n \rangle, k)$: sum of
1-indexed row positions $(i + 1)$ over entries $M_{i, j} = 1$ having another $+1$ strictly to
their south-west ($i' > i$ and $j' < j$). -/
def maj (M : ReducedRowEchelonB n k) : ℕ :=
  ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * n + 1),
    if M.mat i j = 1 ∧ (∃ i' j', i < i' ∧ j' < j ∧ M.mat i' j' = 1) then i.1 + 1 else 0

/-- Definitional expansion of `ReducedRowEchelonB.maj`. -/
lemma maj_def (M : ReducedRowEchelonB n k) :
    M.maj = ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * n + 1),
      if M.mat i j = 1 ∧ (∃ i' j', i < i' ∧ j' < j ∧ M.mat i' j' = 1) then i.1 + 1 else 0 := by
  rfl

end BasicAPI
end ReducedRowEchelonB

/-! ### 2. Bijection $h : S_B(\langle n \rangle, k) \simeq RR(\langle n \rangle, k)$ and
`maj(h(ρ)) = maj(ρ)` -/

private lemma mem_blocks_iff_eq_blockOf {n k : ℕ} (π : OrderedSignedPartition n k) {x : ℤ}
    (hx : x ∈ signedRange n) (c : Fin (2 * k + 1)) : x ∈ π.blocks c ↔ c = π.blockOf x hx :=
  ⟨fun h ↦ ((π.blockOf_eq_iff hx).mpr h).symm, fun h ↦ h ▸ π.mem_blocks_blockOf x hx⟩

private lemma neg_mem_blocks_iff_eq_pairPartner {n k : ℕ} (π : OrderedSignedPartition n k) {x : ℤ}
    (hx : x ∈ signedRange n) (c : Fin (2 * k + 1)) :
    -x ∈ π.blocks c ↔ c = pairPartner (π.blockOf x hx) := by
  let b := π.blockOf x hx
  have hxb : x ∈ π.blocks b := π.mem_blocks_blockOf x hx
  have hmem : -x ∈ π.blocks (pairPartner b) := by
    rcases fin_odd_cases b with hb0 | ⟨p, hbp⟩ | ⟨p, hbp⟩
    · rw [hb0, pairPartner_zero]; exact π.neg_mem_zeroBlock (hb0 ▸ hxb)
    · rw [hbp, pairPartner_odd]; exact (π.mem_pair_odd_iff_neg_mem_even p x).mp (hbp ▸ hxb)
    · rw [hbp, pairPartner_even]; exact (π.mem_pair_even_iff_neg_mem_odd p x).mp (hbp ▸ hxb)
  have hnx : -x ∈ signedRange n := (neg_mem_signedRange_iff n x).mpr hx
  rw [mem_blocks_iff_eq_blockOf π hnx c, (π.blockOf_eq_iff hnx).mpr hmem]

/-- Underlying $(2k + 1) \times (2n + 1)$ integer matrix associated to a standard signed partition
$\rho \in S_B(\langle n \rangle, k)$: column `0` records `0 ∈ S_i`, odd column `2r + 1` records
`-(r + 1) ∈ S_i` as `-1`, and even column `2r + 2` records `+(r + 1) ∈ S_i` as `+1`. -/
def toReducedMatrixMat {n k : ℕ} (ρ : StandardSignedPartition n k) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * n + 1)) ℤ :=
  Matrix.of fun i j ↦
    if j.1 = 0 then if i = 0 then 1 else 0
    else
      let x : ℤ := (((j.1 - 1) / 2 + 1 : ℕ) : ℤ)
      if j.1 % 2 = 1 then
        if -x ∈ ρ.blocks i then -1 else 0
      else
        if x ∈ ρ.blocks i then 1 else 0

@[simp] private lemma toReducedMatrixMat_col_zero {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin (2 * k + 1)) : toReducedMatrixMat ρ i 0 = if i = 0 then 1 else 0 := rfl

@[simp] private lemma toReducedMatrixMat_odd {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin (2 * k + 1)) (r : Fin n) :
    toReducedMatrixMat ρ i ⟨2 * r.1 + 1, by omega⟩ =
      if -((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks i then -1 else 0 := by
  dsimp only [toReducedMatrixMat, Matrix.of_apply]; rw [show (2 * r.1 + 1 - 1) / 2 = r.1 by omega]
  simp only [show 2 * r.1 + 1 ≠ 0 by omega, show (2 * r.1 + 1) % 2 = 1 by omega, ↓reduceIte]

@[simp] private lemma toReducedMatrixMat_even {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin (2 * k + 1)) (r : Fin n) :
    toReducedMatrixMat ρ i ⟨2 * r.1 + 2, by omega⟩ =
      if ((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks i then 1 else 0 := by
  dsimp only [toReducedMatrixMat, Matrix.of_apply]; rw [show (2 * r.1 + 2 - 1) / 2 = r.1 by omega]
  simp only [show 2 * r.1 + 2 ≠ 0 by omega, show (2 * r.1 + 2) % 2 = 0 by omega,
    (by decide : (0 : ℕ) ≠ 1), ↓reduceIte]

private lemma odd_col_ne_zero_iff {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin (2 * k + 1)) (r : Fin n) :
    toReducedMatrixMat ρ i ⟨2 * r.1 + 1, by omega⟩ ≠ 0 ↔
      i = ρ.blockOf (-((r.1 + 1 : ℕ) : ℤ))
        ((neg_mem_signedRange_iff n _).mpr (pos_succ_mem_signedRange r)) := by
  have hnx := (neg_mem_signedRange_iff n _).mpr (pos_succ_mem_signedRange r)
  rw [toReducedMatrixMat_odd]
  by_cases hmem : -((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    exact ⟨fun _ ↦ ((ρ.blockOf_eq_iff hnx).mpr hmem).symm, fun _ ↦ by decide⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    exact ⟨fun h0 ↦ absurd rfl h0,
      fun heq _ ↦ hmem ((mem_blocks_iff_eq_blockOf ρ.toOrderedSignedPartition hnx i).mpr heq)⟩

private lemma even_col_ne_zero_iff {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin (2 * k + 1)) (r : Fin n) :
    toReducedMatrixMat ρ i ⟨2 * r.1 + 2, by omega⟩ ≠ 0 ↔
      i = ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) := by
  have hx := pos_succ_mem_signedRange r
  rw [toReducedMatrixMat_even]
  by_cases hmem : ((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    exact ⟨fun _ ↦ ((ρ.blockOf_eq_iff hx).mpr hmem).symm, fun _ ↦ by decide⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    exact ⟨fun h0 ↦ absurd rfl h0,
      fun heq _ ↦ hmem ((mem_blocks_iff_eq_blockOf ρ.toOrderedSignedPartition hx i).mpr heq)⟩

/-- For any $\rho \in S_B(\langle n \rangle, k)$, `toReducedMatrixMat ρ` satisfies `IsRREB`. -/
theorem isRREB_toReducedMatrixMat {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ReducedRowEchelonB.IsRREB (toReducedMatrixMat ρ) := by
  have hpiv : ∀ p : Fin k, ∃ r : Fin n, r.1 + 1 = ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ ∧
      toReducedMatrixMat ρ ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -1 ∧
      toReducedMatrixMat ρ ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1 ∧
      ∀ r' : Fin n, r' < r →
        toReducedMatrixMat ρ ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 1, by omega⟩ = 0 ∧
        toReducedMatrixMat ρ ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ = 0 := fun p ↦ by
    let m := ρ.minAbs ⟨2 * p.1 + 2, by omega⟩
    have hm_pos : 0 < m := ρ.minAbs_pos_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))
    have hm_le : m ≤ n := ρ.minAbs_le _
    let r : Fin n := ⟨m - 1, by omega⟩
    have hpos : ((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ := by
      rw [show ((r.1 + 1 : ℕ) : ℤ) = (m : ℤ) by dsimp [r]; omega]; exact ρ.minAbs_mem_even p
    have hneg : -((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ :=
      (ρ.mem_pair_even_iff_neg_mem_odd p _).mp hpos
    refine ⟨r, by dsimp [r]; omega,
      by simp only [toReducedMatrixMat_odd, hneg, ↓reduceIte],
      by simp only [toReducedMatrixMat_even, hpos, ↓reduceIte], fun r' hr' ↦ ?_⟩
    have hr'_lt : r'.1 + 1 < m := by have := Fin.lt_def.mp hr'; dsimp [r] at this; omega
    have hnp : ((r'.1 + 1 : ℕ) : ℤ) ∉ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ := fun h ↦ by
      have := ρ.minAbs_le_natAbs_of_mem h; omega
    have hnn : -((r'.1 + 1 : ℕ) : ℤ) ∉ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ := fun h ↦ by
      have := ρ.minAbs_le_natAbs_of_mem h; omega
    simp only [toReducedMatrixMat_odd, toReducedMatrixMat_even, hnp, hnn, ↓reduceIte, and_self]
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_, fun p ↦ let ⟨r, _, h1, h2, h3⟩ := hpiv p; ⟨r, h1, h2, h3⟩,
    ?_⟩
  · intro i j
    rcases fin_odd_cases j with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp only [toReducedMatrixMat_col_zero]; split_ifs <;> decide
    · simp only [toReducedMatrixMat_odd]; split_ifs <;> decide
    · simp only [toReducedMatrixMat_even]; split_ifs <;> decide
  · intro r; rw [toReducedMatrixMat_odd, toReducedMatrixMat_even]
    by_cases h : ((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks 0
    · have hn := ρ.neg_mem_zeroBlock h
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd hn hm, ite_eq_left_iff.mpr fun hm ↦ absurd h hm]
      exact Or.inl ⟨rfl, rfl⟩
    · have hn : -((r.1 + 1 : ℕ) : ℤ) ∉ ρ.blocks 0 := fun hm ↦ h ((ρ.neg_mem_zeroBlock_iff _).mp hm)
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hn, ite_eq_right_iff.mpr fun hm ↦ absurd hm h]
      exact Or.inr ⟨rfl, rfl⟩
  · intro i; rcases fin_odd_cases i with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨r, _, ho, _, _⟩ := hpiv p; exact ⟨_, by rw [ho]; decide⟩
    · obtain ⟨r, _, _, he, _⟩ := hpiv p; exact ⟨_, by rw [he]; decide⟩
  · intro j; rcases fin_odd_cases j with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨0, by simp, fun i hi ↦ by by_contra h; simp [h] at hi⟩
    · have hnx := (neg_mem_signedRange_iff n _).mpr (pos_succ_mem_signedRange r)
      exact ⟨ρ.blockOf (-((r.1 + 1 : ℕ) : ℤ)) hnx, (odd_col_ne_zero_iff ρ _ r).mpr rfl,
        fun i hi ↦ (odd_col_ne_zero_iff ρ i r).mp hi⟩
    · have hx := pos_succ_mem_signedRange r
      exact ⟨ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) hx, (even_col_ne_zero_iff ρ _ r).mpr rfl,
        fun i hi ↦ (even_col_ne_zero_iff ρ i r).mp hi⟩
  · intro p r; have hx := pos_succ_mem_signedRange r
    simp only [toReducedMatrixMat_odd, toReducedMatrixMat_even, mem_blocks_iff_eq_blockOf _ hx,
      neg_mem_blocks_iff_eq_pairPartner _ hx]
    rcases fin_odd_cases (ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) hx) with hb | ⟨q, hb⟩ | ⟨q, hb⟩
    · rw [hb, pairPartner_zero]
      have h1 : (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ 0 :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have h2 : (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ 0 :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp [h1, h2]
    · rw [hb, pairPartner_odd]; by_cases hpq : p = q
      · subst hpq; refine Or.inr (Or.inl ⟨by simp, by simp, ?_, ?_⟩) <;>
          [simp [Fin.ext_iff]; simp [Fin.ext_iff]]
      · have hne1 : (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 1, by omega⟩ :=
          fun h ↦ hpq (Fin.ext (by have := Fin.mk.inj h; omega))
        have hne2 : (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 2, by omega⟩ :=
          fun h ↦ hpq (Fin.ext (by have := Fin.mk.inj h; omega))
        have hne3 : (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 2, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne4 : (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp [hne1, hne2, hne3, hne4]
    · rw [hb, pairPartner_even]; by_cases hpq : p = q
      · subst hpq; refine Or.inl ⟨by simp, by simp, ?_, ?_⟩ <;>
          [simp [Fin.ext_iff]; simp [Fin.ext_iff]]
      · have hne1 : (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 1, by omega⟩ :=
          fun h ↦ hpq (Fin.ext (by have := Fin.mk.inj h; omega))
        have hne2 : (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 2, by omega⟩ :=
          fun h ↦ hpq (Fin.ext (by have := Fin.mk.inj h; omega))
        have hne3 : (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 2, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne4 : (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * q.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp [hne1, hne2, hne3, hne4]
  · intro p q hpq r hr_ne; rw [toReducedMatrixMat_even] at hr_ne
    have hp : ((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks ⟨2 * q.1 + 2, by omega⟩ := by
      by_contra h; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h] at hr_ne; exact hr_ne rfl
    have hle_mq : ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1 :=
      (ρ.minAbs_le_natAbs_of_mem hp).trans_eq (by omega)
    obtain ⟨r', hr'm, _, he, _⟩ := hpiv p
    have hlt := ρ.minAbs_pair_lt_of_lt hpq
    exact ⟨r', Fin.mk_lt_mk.mpr (by omega), by rw [he]; decide⟩

/-- Canonical map $h : S_B(\langle n \rangle, k) \to RR(\langle n \rangle, k)$ sending a standard
signed partition $\rho$ to its $(2k + 1) \times (2n + 1)$ type B reduced row echelon matrix. -/
def toReducedMatrix {n k : ℕ} (ρ : StandardSignedPartition n k) : ReducedRowEchelonB n k where
  mat := toReducedMatrixMat ρ
  isRREB := isRREB_toReducedMatrixMat ρ

/-- Definitional matrix projection of `toReducedMatrix`. -/
@[simp, grind =]
lemma toReducedMatrix_mat {n k : ℕ} (ρ : StandardSignedPartition n k) :
    (toReducedMatrix ρ).mat = toReducedMatrixMat ρ := by rfl

/-- Block `i` reconstructed from a type B reduced row echelon matrix `M`. -/
def ofReducedMatrixBlocks {n k : ℕ} (M : ReducedRowEchelonB n k)
    (i : Fin (2 * k + 1)) : Finset ℤ :=
  (signedRange n).filter fun x ↦
    if x = 0 then M.mat i 0 = 1
    else if hr : x.natAbs - 1 < n then
      if 0 < x then M.mat i ⟨2 * (x.natAbs - 1) + 2, by omega⟩ = 1
      else M.mat i ⟨2 * (x.natAbs - 1) + 1, by omega⟩ = -1
    else False

@[simp] private lemma zero_mem_ofReducedMatrixBlocks_iff {n k : ℕ} (M : ReducedRowEchelonB n k)
    (i : Fin (2 * k + 1)) : (0 : ℤ) ∈ ofReducedMatrixBlocks M i ↔ i = 0 := by
  simp only [ofReducedMatrixBlocks, Finset.mem_filter, zero_mem_signedRange, ↓reduceIte, true_and]
  exact ⟨fun h ↦ by by_contra hi; rw [M.mat_col_zero_of_ne_zero hi] at h; omega,
    fun h ↦ h ▸ M.mat_zero_zero⟩

private lemma pos_mem_ofReducedMatrixBlocks_iff {n k : ℕ} (M : ReducedRowEchelonB n k)
    (i : Fin (2 * k + 1)) (r : Fin n) : ((r.1 + 1 : ℕ) : ℤ) ∈ ofReducedMatrixBlocks M i ↔
      M.mat i ⟨2 * r.1 + 2, by omega⟩ = 1 := by
  dsimp only [ofReducedMatrixBlocks]
  rw [Finset.mem_filter, and_iff_right (pos_succ_mem_signedRange r),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  simp only [show (((r.1 + 1 : ℕ) : ℤ)).natAbs - 1 = r.1 by omega, r.2, ↓reduceDIte,
    show (0 : ℤ) < ((r.1 + 1 : ℕ) : ℤ) by omega, ↓reduceIte]

private lemma neg_mem_ofReducedMatrixBlocks_iff {n k : ℕ} (M : ReducedRowEchelonB n k)
    (i : Fin (2 * k + 1)) (r : Fin n) : -((r.1 + 1 : ℕ) : ℤ) ∈ ofReducedMatrixBlocks M i ↔
      M.mat i ⟨2 * r.1 + 1, by omega⟩ = -1 := by
  have hm := (neg_mem_signedRange_iff n _).mpr (pos_succ_mem_signedRange r)
  dsimp only [ofReducedMatrixBlocks]
  rw [Finset.mem_filter, and_iff_right hm, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  simp only [show (-((r.1 + 1 : ℕ) : ℤ)).natAbs - 1 = r.1 by omega, r.2, ↓reduceDIte,
    show ¬ (0 : ℤ) < -((r.1 + 1 : ℕ) : ℤ) by omega, ↓reduceIte]

private lemma signedRange_cases {n : ℕ} {x : ℤ} (hx : x ∈ signedRange n) :
    x = 0 ∨ (∃ r : Fin n, x = ((r.1 + 1 : ℕ) : ℤ)) ∨
      (∃ r : Fin n, x = -((r.1 + 1 : ℕ) : ℤ)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inl rfl
  · have hbd := (mem_signedRange_iff n x).mp hx
    rcases Int.natAbs_eq x with hpos | hneg <;>
      [exact Or.inr (Or.inl ⟨⟨x.natAbs - 1, by omega⟩, by dsimp; omega⟩);
       exact Or.inr (Or.inr ⟨⟨x.natAbs - 1, by omega⟩, by dsimp; omega⟩)]

private lemma even_col_eq_one_iff_ne_zero {n k : ℕ} (M : ReducedRowEchelonB n k)
    (i : Fin (2 * k + 1)) (r : Fin n) :
    M.mat i ⟨2 * r.1 + 2, by omega⟩ = 1 ↔ M.mat i ⟨2 * r.1 + 2, by omega⟩ ≠ 0 := by
  have hne := M.mat_even_col_ne_neg_one i r
  rcases M.entries_mem i ⟨2 * r.1 + 2, by omega⟩ with h | h | h <;>
    simp [h] at hne ⊢

private lemma odd_col_eq_neg_one_iff_ne_zero {n k : ℕ} (M : ReducedRowEchelonB n k)
    (i : Fin (2 * k + 1)) (r : Fin n) :
    M.mat i ⟨2 * r.1 + 1, by omega⟩ = -1 ↔ M.mat i ⟨2 * r.1 + 1, by omega⟩ ≠ 0 := by
  have hne := M.mat_odd_col_ne_one i r
  rcases M.entries_mem i ⟨2 * r.1 + 1, by omega⟩ with h | h | h <;>
    simp [h] at hne ⊢

private lemma existsUnique_mem_ofReducedMatrixBlocks {n k : ℕ} (M : ReducedRowEchelonB n k)
    {x : ℤ} (hx : x ∈ signedRange n) : ∃! i : Fin (2 * k + 1), x ∈ ofReducedMatrixBlocks M i := by
  rcases signedRange_cases hx with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨0, by simp, fun i hi ↦ by simpa using hi⟩
  · simpa only [pos_mem_ofReducedMatrixBlocks_iff, even_col_eq_one_iff_ne_zero] using
      M.col_unique ⟨2 * r.1 + 2, by omega⟩
  · simpa only [neg_mem_ofReducedMatrixBlocks_iff, odd_col_eq_neg_one_iff_ne_zero] using
      M.col_unique ⟨2 * r.1 + 1, by omega⟩

private lemma ofReducedMatrixBlocks_nonempty {n k : ℕ} (M : ReducedRowEchelonB n k)
    (i : Fin (2 * k + 1)) : (ofReducedMatrixBlocks M i).Nonempty := by
  obtain ⟨j, hj⟩ := M.row_nonempty i
  rcases fin_odd_cases j with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · by_cases hi : i = 0
    · exact ⟨0, by simp [hi]⟩
    · exact absurd (M.mat_col_zero_of_ne_zero hi) hj
  · exact ⟨_, (neg_mem_ofReducedMatrixBlocks_iff M i r).mpr
      ((odd_col_eq_neg_one_iff_ne_zero M i r).mpr hj)⟩
  · exact ⟨_, (pos_mem_ofReducedMatrixBlocks_iff M i r).mpr
      ((even_col_eq_one_iff_ne_zero M i r).mpr hj)⟩

/-- Ordered signed partition underlying `ofReducedMatrix M`. -/
def ofReducedMatrixOrdered {n k : ℕ} (M : ReducedRowEchelonB n k) :
    OrderedSignedPartition n k where
  blocks := ofReducedMatrixBlocks M
  nonempty := ofReducedMatrixBlocks_nonempty M
  pairwiseDisjoint i j hij := Finset.disjoint_left.mpr fun _ hxi hxj ↦
    hij ((existsUnique_mem_ofReducedMatrixBlocks M (Finset.mem_filter.mp hxi).1).unique hxi hxj)
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hx⟩ ↦ (Finset.mem_filter.mp hx).1,
      fun hx ↦ let ⟨i, hi, _⟩ := existsUnique_mem_ofReducedMatrixBlocks M hx; ⟨i, hi⟩⟩
  zero_mem_zeroBlock := by simp
  neg_mem_zeroBlock {x} hx := by
    rcases signedRange_cases (Finset.mem_filter.mp hx).1 with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp
    · rw [pos_mem_ofReducedMatrixBlocks_iff] at hx; rw [neg_mem_ofReducedMatrixBlocks_iff]
      rcases M.zero_row_pairs r with h | h <;> omega
    · rw [neg_mem_ofReducedMatrixBlocks_iff] at hx; rw [neg_neg, pos_mem_ofReducedMatrixBlocks_iff]
      rcases M.zero_row_pairs r with h | h <;> omega
  pair_neg_eq p := by
    ext x; simp only [Finset.mem_image]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · rcases signedRange_cases (Finset.mem_filter.mp hx).1 with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [zero_mem_ofReducedMatrixBlocks_iff] at hx
        exact absurd (congrArg Fin.val hx) (by dsimp; omega)
      · rw [pos_mem_ofReducedMatrixBlocks_iff] at hx
        refine ⟨-((r.1 + 1 : ℕ) : ℤ), (neg_mem_ofReducedMatrixBlocks_iff M _ r).mpr ?_, by simp⟩
        rcases M.pair_blocks p r with h | h | h <;> omega
      · rw [neg_mem_ofReducedMatrixBlocks_iff] at hx
        refine ⟨((r.1 + 1 : ℕ) : ℤ), (pos_mem_ofReducedMatrixBlocks_iff M _ r).mpr ?_, rfl⟩
        rcases M.pair_blocks p r with h | h | h <;> omega
    · subst hyx
      rcases signedRange_cases (Finset.mem_filter.mp hy).1 with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [zero_mem_ofReducedMatrixBlocks_iff] at hy
        exact absurd (congrArg Fin.val hy) (by dsimp; omega)
      · rw [pos_mem_ofReducedMatrixBlocks_iff] at hy; rw [neg_mem_ofReducedMatrixBlocks_iff]
        rcases M.pair_blocks p r with h | h | h <;> omega
      · rw [neg_mem_ofReducedMatrixBlocks_iff] at hy
        rw [neg_neg, pos_mem_ofReducedMatrixBlocks_iff]
        rcases M.pair_blocks p r with h | h | h <;> omega

private lemma isStandard_ofReducedMatrixOrdered {n k : ℕ} (M : ReducedRowEchelonB n k) :
    (ofReducedMatrixOrdered M).IsStandard := by
  let π := ofReducedMatrixOrdered M
  have hmin : ∀ p : Fin k, ∃ r : Fin n, π.minAbs ⟨2 * p.1 + 2, by omega⟩ = r.1 + 1 ∧
      M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r.1 + 2, by omega⟩ = 1 ∧
      ∀ r' : Fin n, r' < r → M.mat ⟨2 * p.1 + 2, by omega⟩ ⟨2 * r'.1 + 2, by omega⟩ = 0 := by
    intro p; obtain ⟨r, _, hr_even, hr_min⟩ := M.pivot_sign p
    refine ⟨r, le_antisymm ?_ ?_, hr_even, fun r' hr' ↦ (hr_min r' hr').2⟩
    · have := π.minAbs_le_natAbs_of_mem ((pos_mem_ofReducedMatrixBlocks_iff M _ r).mpr hr_even)
      omega
    · obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_minAbs ⟨2 * p.1 + 2, by omega⟩; rw [← hax]
      rcases signedRange_cases (Finset.mem_filter.mp hx).1 with rfl | ⟨r', rfl⟩ | ⟨r', rfl⟩
      · change (0 : ℤ) ∈ ofReducedMatrixBlocks M _ at hx
        rw [zero_mem_ofReducedMatrixBlocks_iff] at hx
        exact absurd (congrArg Fin.val hx) (by dsimp; omega)
      · change _ ∈ ofReducedMatrixBlocks M _ at hx; rw [pos_mem_ofReducedMatrixBlocks_iff] at hx
        have := not_lt.mp (mt Fin.mk_lt_mk.mpr fun hlt ↦ by rw [(hr_min r' hlt).2] at hx; omega)
        omega
      · change _ ∈ ofReducedMatrixBlocks M _ at hx; rw [neg_mem_ofReducedMatrixBlocks_iff] at hx
        have := not_lt.mp (mt Fin.mk_lt_mk.mpr fun hlt ↦ by rw [(hr_min r' hlt).1] at hx; omega)
        omega
  rw [OrderedSignedPartition.isStandard_def]; refine ⟨fun p ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨r, hm_eq, hr_even, _⟩ := hmin p
    change ((π.minAbs ⟨2 * p.1 + 2, by omega⟩ : ℕ) : ℤ) ∈ ofReducedMatrixBlocks M _
    rw [hm_eq]; exact (pos_mem_ofReducedMatrixBlocks_iff M _ r).mpr hr_even
  · dsimp only; rcases eq_or_ne a.1 0 with ha0 | ha_pos
    · rw [show (⟨2 * a.1, by omega⟩ : Fin (2 * k + 1)) = 0 from Fin.ext (by dsimp; omega),
        π.minAbs_zero]
      exact π.minAbs_pos_of_ne_zero (Fin.ne_of_val_ne (by have := Fin.lt_def.mp hab; dsimp; omega))
    · let p : Fin k := ⟨a.1 - 1, by omega⟩
      let q : Fin k := ⟨b.1 - 1, by have := Fin.lt_def.mp hab; omega⟩
      have hpq : p < q := Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega)
      obtain ⟨rp, hmp, _, hrp_min⟩ := hmin p; obtain ⟨rq, hmq, hrq_even, _⟩ := hmin q
      obtain ⟨r', hr'_lt, hr'_ne⟩ :=
        M.echelon_order hpq (r := rq) (by rw [hrq_even]; decide)
      have hrp_le := not_lt.mp (mt Fin.mk_lt_mk.mpr fun hlt ↦ hr'_ne (hrp_min r' hlt))
      have hr'_lt_rq := Fin.lt_def.mp hr'_lt
      rw [show (⟨2 * a.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * p.1 + 2, by omega⟩ from
          Fin.ext (by dsimp [p]; omega),
        show (⟨2 * b.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * q.1 + 2, by omega⟩ from
          Fin.ext (by have := Fin.lt_def.mp hab; dsimp [q]; omega), hmp, hmq]; omega

/-- Inverse map $h^{-1} : RR(\langle n \rangle, k) \to S_B(\langle n \rangle, k)$ reconstructing a
standard signed partition from a type B reduced row echelon matrix. -/
def ofReducedMatrix {n k : ℕ} (M : ReducedRowEchelonB n k) : StandardSignedPartition n k where
  toOrderedSignedPartition := ofReducedMatrixOrdered M
  isStandard := isStandard_ofReducedMatrixOrdered M

/-- Block-access simplification for `ofReducedMatrix`. -/
@[simp, grind =]
lemma ofReducedMatrix_blocks {n k : ℕ} (M : ReducedRowEchelonB n k) (i : Fin (2 * k + 1)) :
    (ofReducedMatrix M).blocks i = ofReducedMatrixBlocks M i := by rfl

private lemma eq_of_blocks_subset {n k : ℕ} {ρ₁ ρ₂ : StandardSignedPartition n k}
    (hsub : ∀ i, ρ₁.blocks i ⊆ ρ₂.blocks i) : ρ₁ = ρ₂ := by
  ext i x; refine ⟨fun hx ↦ hsub i hx, fun hx ↦ ?_⟩
  obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (ρ₁.biUnion_eq.symm ▸ ρ₂.subset_signedRange i hx)
  by_cases hji : j = i
  · exact hji ▸ hxj
  · exact absurd hx (Finset.disjoint_left.mp (ρ₂.pairwiseDisjoint hji) (hsub j hxj))

/-- `ofReducedMatrix` is a left inverse to `toReducedMatrix`. -/
@[simp, grind =]
theorem ofReducedMatrix_toReducedMatrix {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ofReducedMatrix (toReducedMatrix ρ) = ρ := by
  refine eq_of_blocks_subset fun i x hx ↦ ?_; rw [ofReducedMatrix_blocks] at hx
  rcases signedRange_cases (Finset.mem_filter.mp hx).1 with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [zero_mem_ofReducedMatrixBlocks_iff] at hx; subst hx; exact ρ.zero_mem_zeroBlock
  · rw [pos_mem_ofReducedMatrixBlocks_iff, toReducedMatrix_mat, toReducedMatrixMat_even] at hx
    by_contra h; simp only [h, ↓reduceIte] at hx; omega
  · rw [neg_mem_ofReducedMatrixBlocks_iff, toReducedMatrix_mat, toReducedMatrixMat_odd] at hx
    by_contra h; simp only [h, ↓reduceIte] at hx; omega

/-- `toReducedMatrix` is a right inverse to `ofReducedMatrix`. -/
@[simp, grind =]
theorem toReducedMatrix_ofReducedMatrix {n k : ℕ} (M : ReducedRowEchelonB n k) :
    toReducedMatrix (ofReducedMatrix M) = M := by
  ext i j; rw [toReducedMatrix_mat]
  rcases fin_odd_cases j with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [toReducedMatrixMat_col_zero]
    by_cases hi : i = 0 <;> [simp [hi]; simp [hi, M.mat_col_zero_of_ne_zero hi]]
  · rw [toReducedMatrixMat_odd, ofReducedMatrix_blocks]
    simp_rw [neg_mem_ofReducedMatrixBlocks_iff]
    have hne := M.mat_odd_col_ne_one i r
    rcases M.entries_mem i ⟨2 * r.1 + 1, by omega⟩ with h | h | h <;> simp [h] at hne ⊢
  · rw [toReducedMatrixMat_even, ofReducedMatrix_blocks]
    simp_rw [pos_mem_ofReducedMatrixBlocks_iff]
    have hne := M.mat_even_col_ne_neg_one i r
    rcases M.entries_mem i ⟨2 * r.1 + 2, by omega⟩ with h | h | h <;> simp [h] at hne ⊢

/-- Canonical equivalence $S_B(\langle n \rangle, k) \simeq RR(\langle n \rangle, k)$ between
standard signed set partitions and type B reduced row echelon matrices. -/
def equivReducedRowEchelonB (n k : ℕ) :
    StandardSignedPartition n k ≃ ReducedRowEchelonB n k where
  toFun := toReducedMatrix
  invFun := ofReducedMatrix
  left_inv := ofReducedMatrix_toReducedMatrix
  right_inv := toReducedMatrix_ofReducedMatrix

/-- Forward application of `equivReducedRowEchelonB`. -/
@[simp, grind =]
lemma equivReducedRowEchelonB_apply (n k : ℕ) (ρ : StandardSignedPartition n k) :
    equivReducedRowEchelonB n k ρ = toReducedMatrix ρ := by rfl

/-- Inverse application of `equivReducedRowEchelonB`. -/
@[simp, grind =]
lemma equivReducedRowEchelonB_symm_apply (n k : ℕ) (M : ReducedRowEchelonB n k) :
    (equivReducedRowEchelonB n k).symm M = ofReducedMatrix M := by rfl

private lemma toReducedMatrixMat_eq_one_iff {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin (2 * k + 1)) (j : Fin (2 * n + 1)) :
    toReducedMatrixMat ρ i j = 1 ↔ (i = 0 ∧ j = 0) ∨
      ∃ r : Fin n, i = ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) ∧
        j = ⟨2 * r.1 + 2, by omega⟩ := by
  rcases fin_odd_cases j with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp only [toReducedMatrixMat_col_zero, and_true]
    refine ⟨fun h ↦ Or.inl (by by_contra hi; simp [hi] at h), fun h ↦ ?_⟩
    rcases h with rfl | ⟨r, _, hj⟩
    · simp
    · exact absurd (congrArg Fin.val hj) (by dsimp; omega)
  · rw [toReducedMatrixMat_odd]
    refine ⟨fun h ↦ by split_ifs at h; omega, fun h ↦ ?_⟩
    rcases h with ⟨_, hj⟩ | ⟨r', _, hj⟩ <;> exact absurd (congrArg Fin.val hj) (by dsimp; omega)
  · rw [toReducedMatrixMat_even]
    have hx := pos_succ_mem_signedRange r
    by_cases hmem : ((r.1 + 1 : ℕ) : ℤ) ∈ ρ.blocks i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      exact ⟨fun _ ↦ Or.inr ⟨r, ((ρ.blockOf_eq_iff hx).mpr hmem).symm, rfl⟩, fun _ ↦ rfl⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
      refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
      rcases h with ⟨_, hj⟩ | ⟨r', hr', hj⟩
      · exact absurd (congrArg Fin.val hj) (by dsimp; omega)
      · obtain rfl : r' = r := Fin.ext (by have := Fin.mk.inj hj; omega)
        exact absurd ((mem_blocks_iff_eq_blockOf ρ.toOrderedSignedPartition hx i).mpr hr') hmem

section
open scoped ReducedRowEchelonB

/-- Under the bijection $h : S_B(\langle n \rangle, k) \to RR(\langle n \rangle, k)$, the
south-west matrix major index equals the partition major index:
$\mathrm{maj}(h(\rho)) = \mathrm{maj}(\rho)$. -/
@[simp, grind =]
theorem maj_toReducedMatrix {n k : ℕ} (ρ : StandardSignedPartition n k) :
    (toReducedMatrix ρ).maj = ρ.maj := by
  let f : Fin n → Fin (2 * k + 1) × Fin (2 * n + 1) := fun r ↦
    (ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r), ⟨2 * r.1 + 2, by omega⟩)
  have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
    have hv := congrArg (fun p ↦ p.2.1) heq; dsimp [f] at hv; exact Fin.ext (by omega)
  rw [ReducedRowEchelonB.maj_def, ← Fintype.sum_prod_type',
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
    Finset.sum_image fun r₁ _ r₂ _ h ↦ hf_inj h, OrderedSignedPartition.maj_def]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hone : (toReducedMatrix ρ).mat (f r).1 (f r).2 = 1 :=
      (toReducedMatrixMat_eq_one_iff ρ _ _).mpr (Or.inr ⟨r, rfl, rfl⟩)
    have hsw : (∃ i' j', (f r).1 < i' ∧ j' < (f r).2 ∧ (toReducedMatrix ρ).mat i' j' = 1) ↔
        (∃ r' : Fin n, r' < r ∧
          ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) <
            ρ.blockOf ((r'.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r')) := by
      refine ⟨fun ⟨i', j', hi', hj', h1⟩ ↦ ?_, fun ⟨r', hr', hlt⟩ ↦ ?_⟩
      · rw [toReducedMatrix_mat, toReducedMatrixMat_eq_one_iff] at h1
        rcases h1 with ⟨rfl, _⟩ | ⟨r', rfl, rfl⟩
        · exact absurd hi' (Fin.not_lt_zero _)
        · have hjlt := Fin.lt_def.mp hj'; dsimp [f] at hjlt
          exact ⟨r', Fin.mk_lt_mk.mpr (by omega), hi'⟩
      · refine ⟨(f r').1, (f r').2, hlt, ?_,
          (toReducedMatrixMat_eq_one_iff ρ _ _).mpr (Or.inr ⟨r', rfl, rfl⟩)⟩
        have hrlt := Fin.lt_def.mp hr'; exact Fin.lt_def.mpr (by dsimp [f]; omega)
    simp only [hone, true_and, hsw, f]
  · intro p _ hpnot
    refine ite_eq_right_iff.mpr fun ⟨hone, i', j', _, hj', _⟩ ↦ ?_
    rw [toReducedMatrix_mat, toReducedMatrixMat_eq_one_iff] at hone
    rcases hone with ⟨_, hp2⟩ | ⟨r, hp1, hp2⟩
    · rw [hp2] at hj'; exact absurd hj' (Fin.not_lt_zero j')
    · exact absurd (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Prod.ext hp1.symm hp2.symm⟩) hpnot

end

/-! ### 3. 9-by-17 Matrix Benchmark -/

/-- Benchmark standard signed partition
$\pi = 0\bar{1}13\bar{3}/\bar{2}4/2\bar{4}/\bar{5}/5/\bar{6}\bar{8}/68/\bar{7}/7 \in
S_B(\langle 8 \rangle, 4)$. -/
def examplePartition615 : StandardSignedPartition 8 4 where
  blocks := ![{0, -1, 1, 3, -3}, {-2, 4}, {2, -4}, {-5}, {5}, {-6, -8}, {6, 8}, {-7}, {7}]
  nonempty := by decide
  pairwiseDisjoint := fun i j hij ↦ by revert i j hij; decide
  biUnion_eq := by decide
  zero_mem_zeroBlock := by decide
  neg_mem_zeroBlock := by decide
  pair_neg_eq := by decide
  isStandard := by decide

/-- Benchmark verification $\mathrm{maj}(\pi) = 10$ on `examplePartition615`. -/
theorem examplePartition615_maj : examplePartition615.maj = 10 := by decide

/-- Benchmark verification $\mathrm{maj}(h(\pi)) = 10$ on the $9 \times 17$ reduced matrix of
`examplePartition615`. -/
theorem toReducedMatrix_examplePartition615_maj :
    (toReducedMatrix examplePartition615).maj = 10 := by
  rw [maj_toReducedMatrix]; exact examplePartition615_maj

/-- Verification of the column placements of $\pm 4$ in `(7, 8)` (matching `L618` `(1, 8) = 1`),
$\pm 7$ in `(13, 14)`, and $\pm 8$ in `(15, 16)` in `toReducedMatrix examplePartition615`. -/
theorem toReducedMatrix_examplePartition615_entries :
    (toReducedMatrix examplePartition615).mat 1 8 = 1 ∧
    (toReducedMatrix examplePartition615).mat 2 7 = -1 ∧
    (toReducedMatrix examplePartition615).mat 7 13 = -1 ∧
    (toReducedMatrix examplePartition615).mat 8 14 = 1 ∧
    (toReducedMatrix examplePartition615).mat 5 15 = -1 ∧
    (toReducedMatrix examplePartition615).mat 6 16 = 1 := by decide

/-! ### 4. Type B Dual Descent Multiset, Dual Major Index, and Recurrence -/

namespace StandardSignedPartition

private lemma multiset_map_sub_one_sum_replicate {α : Type*} (s : Finset α) (c w : α → ℕ) :
    (((∑ i ∈ s, Multiset.replicate (c i) (w i + 1)).map fun r ↦ r - 1).sum) =
      ∑ i ∈ s, w i * c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm, Nat.add_sub_cancel]

/-- Multiplicity $a_{i + 2}$ of $(i + 2)$ in the type B dual descent multiset
$\widehat{\mathrm{Des}\,\rho}$: number of elements $s \in S_{i + 1}$ satisfying $s \ge m_i$. -/
def dualDescentCount {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin (2 * k)) : ℕ :=
  #((ρ.blocks ⟨i.1 + 1, by omega⟩).filter fun s ↦ (ρ.minAbs ⟨i.1, by omega⟩ : ℤ) ≤ s)

/-- Definitional expansion of `StandardSignedPartition.dualDescentCount`. -/
lemma dualDescentCount_def {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin (2 * k)) :
    ρ.dualDescentCount i =
      #((ρ.blocks ⟨i.1 + 1, by omega⟩).filter fun s ↦ (ρ.minAbs ⟨i.1, by omega⟩ : ℤ) ≤ s) := by rfl

/-- Type B dual descent multiset
$\widehat{\mathrm{Des}\,\rho} = \{2^{a_2}, 3^{a_3}, \dots, (2k + 1)^{a_{2k + 1}}\}$. -/
def dualDescentMultiset {n k : ℕ} (ρ : StandardSignedPartition n k) : Multiset ℕ :=
  ∑ i : Fin (2 * k), Multiset.replicate (ρ.dualDescentCount i) (i.1 + 2)

/-- Definitional expansion of `StandardSignedPartition.dualDescentMultiset`. -/
lemma dualDescentMultiset_def {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ρ.dualDescentMultiset =
      ∑ i : Fin (2 * k), Multiset.replicate (ρ.dualDescentCount i) (i.1 + 2) := by rfl

/-- Type B dual major index
$\widehat{\mathrm{maj}_B}(\rho) = \sum_{r \in \widehat{\mathrm{Des}\,\rho}} (r - 1)$. -/
def dualMaj {n k : ℕ} (ρ : StandardSignedPartition n k) : ℕ :=
  (ρ.dualDescentMultiset.map fun r ↦ r - 1).sum

/-- Definitional expansion of `StandardSignedPartition.dualMaj`. -/
lemma dualMaj_def {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ρ.dualMaj = (ρ.dualDescentMultiset.map fun r ↦ r - 1).sum := by rfl

/-- Weighted-sum formula $\widehat{\mathrm{maj}_B}(\rho) = \sum_{i = 0}^{2k - 1} (i + 1)
\,\mathrm{dualDescentCount}(\rho, i)$. -/
theorem dualMaj_eq_sum {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ρ.dualMaj = ∑ i : Fin (2 * k), (i.1 + 1) * ρ.dualDescentCount i :=
  multiset_map_sub_one_sum_replicate Finset.univ ρ.dualDescentCount (·.1 + 1)

/-- On a 1-block standard signed partition ($k = 0$), `dualMaj` vanishes identically. -/
@[simp, grind =]
lemma dualMaj_zero_right {n : ℕ} (ρ : StandardSignedPartition n 0) : ρ.dualMaj = 0 := by
  simp [dualMaj_eq_sum]

/-- Literal strict-inequality count $\#\{s \in S_{i + 1} \mid s > m_i\}$. -/
def dualDescentCountLiteral {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin (2 * k)) : ℕ :=
  #((ρ.blocks ⟨i.1 + 1, by omega⟩).filter fun s ↦ (ρ.minAbs ⟨i.1, by omega⟩ : ℤ) < s)

/-- Literal strict-inequality dual descent multiset using $s > m_i$. -/
def dualDescentMultisetLiteral {n k : ℕ} (ρ : StandardSignedPartition n k) : Multiset ℕ :=
  ∑ i : Fin (2 * k), Multiset.replicate (ρ.dualDescentCountLiteral i) (i.1 + 2)

/-- Literal strict-inequality dual major index $\widehat{\mathrm{maj}_B}^{\mathrm{lit}}(\rho)$
using $s > m_i$. -/
def dualMajLiteral {n k : ℕ} (ρ : StandardSignedPartition n k) : ℕ :=
  (ρ.dualDescentMultisetLiteral.map fun r ↦ r - 1).sum

/-- Weighted-sum evaluation of `dualMajLiteral`. -/
theorem dualMajLiteral_eq_sum {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ρ.dualMajLiteral = ∑ i : Fin (2 * k), (i.1 + 1) * ρ.dualDescentCountLiteral i :=
  multiset_map_sub_one_sum_replicate Finset.univ ρ.dualDescentCountLiteral (·.1 + 1)

end StandardSignedPartition

open StandardSignedPartition
  (dualDescentCount dualDescentMultiset dualMaj dualMaj_eq_sum
   dualDescentCountLiteral dualDescentMultisetLiteral dualMajLiteral dualMajLiteral_eq_sum)

/-- Generating function $\widehat{S_B}[n, k] = \sum_{\rho \in S_B(\langle n \rangle, k)}
q^{\widehat{\mathrm{maj}_B}(\rho)}$ of the type B dual major index. -/
def dualMajGF {A : Type*} [Semiring A] (q : A) (n k : ℕ) : A :=
  ∑ ρ : StandardSignedPartition n k, q ^ ρ.dualMaj

/-- Definitional expansion of `dualMajGF`. -/
lemma dualMajGF_def {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    dualMajGF q n k = ∑ ρ : StandardSignedPartition n k, q ^ ρ.dualMaj := by rfl

private def uniqueZeroBlocks (n : ℕ) : StandardSignedPartition n 0 where
  blocks _ := signedRange n
  nonempty _ := ⟨0, zero_mem_signedRange n⟩
  pairwiseDisjoint i j hij := absurd (Fin.ext (by omega)) hij
  biUnion_eq := by ext x; simp
  zero_mem_zeroBlock := zero_mem_signedRange n
  neg_mem_zeroBlock hx := (neg_mem_signedRange_iff n _).mpr hx
  pair_neg_eq i := Fin.elim0 i
  isStandard := ⟨fun i ↦ Fin.elim0 i, fun a b hab ↦ absurd (Fin.lt_def.mp hab) (by omega)⟩

private lemma eq_uniqueZeroBlocks {n : ℕ} (ρ : StandardSignedPartition n 0) :
    ρ = uniqueZeroBlocks n := by
  ext i x; obtain rfl : i = 0 := Fin.ext (by omega)
  simp only [uniqueZeroBlocks]
  refine ⟨fun hx ↦ ρ.subset_signedRange 0 hx, fun hx ↦ ?_⟩
  obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp (ρ.biUnion_eq.symm ▸ hx)
  rwa [show b = 0 from Fin.ext (by omega)] at hxb

/-- At $k = 0$, $\widehat{S_B}[n, 0] = 1$. -/
@[simp, grind =]
theorem dualMajGF_zero_right {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    dualMajGF q n 0 = 1 := by
  rw [dualMajGF_def, Finset.sum_eq_single (uniqueZeroBlocks n)]
  · simp
  · intro ρ _ hne; exact absurd (eq_uniqueZeroBlocks ρ) hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For $n = 0$ and $k + 1 \ge 1$, $\widehat{S_B}[0, k + 1] = 0$. -/
@[simp, grind =]
theorem dualMajGF_zero_succ {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    dualMajGF q 0 (k + 1) = 0 := by
  rw [dualMajGF_def]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  obtain ⟨x, hx⟩ := ρ.nonempty ⟨1, by omega⟩
  have hsr := ρ.subset_signedRange ⟨1, by omega⟩ hx
  rw [signedRange_zero, Finset.mem_singleton] at hsr
  have h10 : (⟨1, by omega⟩ : Fin (2 * (k + 1) + 1)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
  exact absurd (hsr ▸ hx) (ρ.zero_notMem_of_ne_zero h10)

private def stepEquiv (n k : ℕ) :
    StandardSignedPartition n k ⊕
      (StandardSignedPartition n (k + 1) × Fin (2 * (k + 1) + 1)) ≃
    StandardSignedPartition (n + 1) (k + 1) where
  toFun
    | Sum.inl σ => insertTopSingleton σ
    | Sum.inr (σ, c) => insertPair σ c
  invFun π :=
    if h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)} then Sum.inl (eraseTopSingleton π h)
    else Sum.inr (erasePair π h, π.blockOf (n + 1 : ℤ) (top_mem_signedRange n))
  left_inv
    | Sum.inl σ => by simp [insertTopSingleton_blocks_last σ, eraseTopSingleton_insertTopSingleton]
    | Sum.inr (σ, c) => by
      simp [insertPair_ne_singleton σ c, erasePair_insertPair, insertPair_blockOf_top]
  right_inv π := by
    by_cases h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)} <;>
      simp [h, insertTopSingleton_eraseTopSingleton, insertPair_erasePair]

/-- Appending the singleton pair $\{-(n + 1)\}, \{n + 1\}$ increases `dualMaj` by $2(k + 1)$. -/
lemma dualMaj_insertTopSingleton {n k : ℕ} (σ : StandardSignedPartition n k) :
    (insertTopSingleton σ).dualMaj = σ.dualMaj + 2 * (k + 1) := by
  have hmin_lt : ∀ b : Fin (2 * k + 1),
      (insertTopSingleton σ).minAbs ⟨b.1, by omega⟩ = σ.minAbs b := fun b ↦ by
    have he := eraseTopSingleton_minAbs (insertTopSingleton σ) (insertTopSingleton_blocks_last σ) b
    rw [eraseTopSingleton_insertTopSingleton] at he; exact he.symm
  have hmin_last : (insertTopSingleton σ).minAbs ⟨2 * k + 2, by omega⟩ = n + 1 := by
    simp [OrderedSignedPartition.minAbs_def, insertTopSingleton_blocks_last]; omega
  have hmin_pen : (insertTopSingleton σ).minAbs ⟨2 * k + 1, by omega⟩ = n + 1 := by
    rw [← (insertTopSingleton σ).minAbs_pair_even ⟨k, by omega⟩]; exact hmin_last
  rw [dualMaj_eq_sum, dualMaj_eq_sum]
  change (∑ i : Fin (2 * k + 2), (i.1 + 1) * (insertTopSingleton σ).dualDescentCount i) =
    (∑ i : Fin (2 * k), (i.1 + 1) * σ.dualDescentCount i) + 2 * (k + 1)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hpref : (∑ i : Fin (2 * k),
      (i.castSucc.castSucc.1 + 1) *
        (insertTopSingleton σ).dualDescentCount i.castSucc.castSucc) =
      ∑ i : Fin (2 * k), (i.1 + 1) * σ.dualDescentCount i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_castSucc, StandardSignedPartition.dualDescentCount_def,
        insertTopSingleton_blocks_lt σ ⟨i.1 + 1, by omega⟩, hmin_lt ⟨i.1, by omega⟩]
  have hpen : (insertTopSingleton σ).dualDescentCount (Fin.last (2 * k)).castSucc = 0 := by
    rw [StandardSignedPartition.dualDescentCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; intro s hs
    have hb : (insertTopSingleton σ).blocks ⟨((Fin.last (2 * k)).castSucc).1 + 1, by omega⟩ =
        {-(n + 1 : ℤ)} := insertTopSingleton_blocks_penult σ
    rw [hb, Finset.mem_singleton] at hs; omega
  have htop : (insertTopSingleton σ).dualDescentCount (Fin.last (2 * k + 1)) = 1 := by
    rw [StandardSignedPartition.dualDescentCount_def]
    have hb : (insertTopSingleton σ).blocks ⟨(Fin.last (2 * k + 1)).1 + 1, by omega⟩ =
        {(n + 1 : ℤ)} := insertTopSingleton_blocks_last σ
    have hm : (insertTopSingleton σ).minAbs ⟨(Fin.last (2 * k + 1)).1, by omega⟩ = n + 1 :=
      hmin_pen
    rw [hb, hm]
    have hf : ({(n + 1 : ℤ)} : Finset ℤ).filter (fun s ↦ ((n + 1 : ℕ) : ℤ) ≤ s) =
        {(n + 1 : ℤ)} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; push_cast; exact le_rfl
    rw [hf, Finset.card_singleton]
  rw [hpref, hpen, htop]; simp only [Fin.val_last, mul_zero, mul_one, add_zero]; omega

/-- Inserting $n + 1$ into block $c$ (and $-(n + 1)$ into `pairPartner c`) increases `dualMaj`
by `c.1`. -/
lemma dualMaj_insertPair {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1)) : (insertPair σ c).dualMaj = σ.dualMaj + c.1 := by
  have hcnt : ∀ i : Fin (2 * (k + 1)),
      (insertPair σ c).dualDescentCount i = σ.dualDescentCount i +
        if (⟨i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = c then 1 else 0 := by
    intro i; simp only [StandardSignedPartition.dualDescentCount_def, insertPair_minAbs]
    have hmin_le : σ.minAbs ⟨i.1, by omega⟩ ≤ n := σ.minAbs_le _
    by_cases hic : (⟨i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = c
    · have hf : ((insertPair σ c).blocks ⟨i.1 + 1, by omega⟩).filter
          (fun s ↦ (σ.minAbs ⟨i.1, by omega⟩ : ℤ) ≤ s) =
          insert (n + 1 : ℤ) ((σ.blocks ⟨i.1 + 1, by omega⟩).filter
            fun s ↦ (σ.minAbs ⟨i.1, by omega⟩ : ℤ) ≤ s) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_insert, mem_insertPair_blocks_iff]
        refine ⟨fun ⟨hs, hle⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hs with hs | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inr ⟨hs, hle⟩; exact Or.inl rfl;
            omega]
        · rcases h with rfl | ⟨hs, hle⟩ <;>
            [exact ⟨Or.inr (Or.inl ⟨rfl, hic⟩), by omega⟩; exact ⟨Or.inl hs, hle⟩]
      have hnot : (n + 1 : ℤ) ∉ (σ.blocks ⟨i.1 + 1, by omega⟩).filter
          (fun s ↦ (σ.minAbs ⟨i.1, by omega⟩ : ℤ) ≤ s) := fun hm ↦ by
        have := (mem_signedRange_iff n (n + 1 : ℤ)).mp
          (σ.subset_signedRange _ (Finset.mem_filter.mp hm).1); omega
      rw [hf, Finset.card_insert_of_notMem hnot, ite_eq_left_iff.mpr fun h ↦ absurd hic h]
    · have hf : ((insertPair σ c).blocks ⟨i.1 + 1, by omega⟩).filter
          (fun s ↦ (σ.minAbs ⟨i.1, by omega⟩ : ℤ) ≤ s) =
          (σ.blocks ⟨i.1 + 1, by omega⟩).filter fun s ↦ (σ.minAbs ⟨i.1, by omega⟩ : ℤ) ≤ s := by
        ext s; simp only [Finset.mem_filter, mem_insertPair_blocks_iff]
        exact ⟨fun ⟨hs, hle⟩ ↦ by rcases hs with hs | ⟨rfl, heq⟩ | ⟨rfl, _⟩ <;>
          [exact ⟨hs, hle⟩; exact absurd heq hic; omega], fun ⟨hs, hle⟩ ↦ ⟨Or.inl hs, hle⟩⟩
      rw [hf, ite_eq_right_iff.mpr fun h ↦ absurd h hic, add_zero]
  rw [dualMaj_eq_sum, dualMaj_eq_sum]
  have hterm : ∀ i : Fin (2 * (k + 1)),
      (i.1 + 1) * (insertPair σ c).dualDescentCount i = (i.1 + 1) * σ.dualDescentCount i +
        if (⟨i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = c then i.1 + 1 else 0 := fun i ↦ by
    rw [hcnt i, mul_add]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]; congr 1
  rcases eq_or_ne c.1 0 with hc0 | hc_pos
  · rw [hc0]; refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  · let i₀ : Fin (2 * (k + 1)) := ⟨c.1 - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have heq : (⟨i₀.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = c :=
        Fin.ext (by dsimp [i₀]; omega)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]; dsimp [i₀]; omega
    · intro i _ hne
      refine ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hne
      have hv := congrArg Fin.val heq; dsimp [i₀] at hv ⊢; omega
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Recurrence relation for the generating function $\widehat{S_B}[n, k]$ of the type B dual major
index:
$\widehat{S_B}[n + 1, k + 1] = q^{2(k + 1)} \widehat{S_B}[n, k] +
[2(k + 1) + 1]_q \,\widehat{S_B}[n, k + 1]$. -/
theorem dualMajGF_succ_succ {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    dualMajGF q (n + 1) (k + 1) =
      q ^ (2 * (k + 1)) * dualMajGF q n k +
        QAnalogue.qInt q (2 * (k + 1) + 1) * dualMajGF q n (k + 1) := by
  rw [dualMajGF_def, ← Equiv.sum_comp (stepEquiv n k), Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hleft : (∑ σ : StandardSignedPartition n k, q ^ (stepEquiv n k (Sum.inl σ)).dualMaj) =
      q ^ (2 * (k + 1)) * dualMajGF q n k := by
    rw [dualMajGF_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change q ^ (insertTopSingleton σ).dualMaj = q ^ (2 * (k + 1)) * q ^ σ.dualMaj
    rw [dualMaj_insertTopSingleton, pow_add, mul_comm]
  have hright : (∑ σ : StandardSignedPartition n (k + 1),
        ∑ c : Fin (2 * (k + 1) + 1), q ^ (stepEquiv n k (Sum.inr (σ, c))).dualMaj) =
      QAnalogue.qInt q (2 * (k + 1) + 1) * dualMajGF q n (k + 1) := by
    rw [dualMajGF_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hinner : (∑ c : Fin (2 * (k + 1) + 1), q ^ (insertPair σ c).dualMaj) =
        (∑ c : Fin (2 * (k + 1) + 1), q ^ c.1) * q ^ σ.dualMaj := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [dualMaj_insertPair, pow_add, mul_comm]
    change (∑ c : Fin (2 * (k + 1) + 1), q ^ (insertPair σ c).dualMaj) =
      QAnalogue.qInt q (2 * (k + 1) + 1) * q ^ σ.dualMaj
    rw [hinner, Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
  rw [hleft, hright]

/-- Closed-form evaluation of the dual major index generating function in terms of the type B
$q$-Stirling numbers of the second kind:
$\widehat{S_B}[n, k] = q^{k(k + 1)} S_B[n, k]_q$. -/
theorem dualMajGF_eq {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    dualMajGF q n k = q ^ (k * (k + 1)) * QAnalogue.qStirlingSecondB q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [QAnalogue.qStirlingSecondB_zero_succ]
  | succ n ih =>
    cases k with
    | zero => simp [QAnalogue.qStirlingSecondB_succ_zero]
    | succ k =>
      rw [dualMajGF_succ_succ, ih k, ih (k + 1)]
      have hexp : q ^ (2 * (k + 1)) * (q ^ (k * (k + 1)) * QAnalogue.qStirlingSecondB q n k) =
          q ^ ((k + 1) * (k + 1 + 1)) * QAnalogue.qStirlingSecondB q n k := by
        rw [← mul_assoc, ← pow_add]; congr 2; ring
      rw [hexp, QAnalogue.qStirlingSecondB_succ_succ]; ring

/-- Counterexample at $(n, k, q) = (1, 1, 2)$ showing that the literal strict-inequality dual
major index ($s > m_{i-1}$) evaluates to $1$ on $S_B(\langle 1 \rangle, 1)$, whereas the right-hand
side of the recurrence evaluates to $4$. -/
theorem dualMajLiteral_recurrence_counterexample :
    (∑ ρ : StandardSignedPartition 1 1, (2 : ℕ) ^ ρ.dualMajLiteral) = 1 ∧
    2 ^ (2 * 1) * (∑ ρ : StandardSignedPartition 0 0, (2 : ℕ) ^ ρ.dualMajLiteral) +
      QAnalogue.qInt (2 : ℕ) (2 * 1 + 1) *
        (∑ ρ : StandardSignedPartition 0 1, (2 : ℕ) ^ ρ.dualMajLiteral) = 4 ∧
    (∑ ρ : StandardSignedPartition 1 1, (2 : ℕ) ^ ρ.dualMajLiteral) ≠
      2 ^ (2 * 1) * (∑ ρ : StandardSignedPartition 0 0, (2 : ℕ) ^ ρ.dualMajLiteral) +
        QAnalogue.qInt (2 : ℕ) (2 * 1 + 1) *
          (∑ ρ : StandardSignedPartition 0 1, (2 : ℕ) ^ ρ.dualMajLiteral) := by
  simp only [dualMajLiteral_eq_sum, QAnalogue.qInt_def]
  decide

end Papers.arxiv_2404_14439
