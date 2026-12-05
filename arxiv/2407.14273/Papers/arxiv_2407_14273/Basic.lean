module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Balasubramanian, Krishna Kaipa,
   Himanshi Khurana, "On the cardinality of matrices with prescribed rank and partial trace over
   a finite field", arXiv:2407.14273v2, https://arxiv.org/abs/2407.14273v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal

/-!
# Rank and Partial Trace Cardinalities over Finite Fields (`arXiv:2407.14273`)

Core definitions, trace-level-set symmetries, simultaneous row-and-column recurrence, and main
generating-function and signed-sum formulas for matrices of prescribed rank and partial trace over a
finite field (`arXiv:2407.14273`, `cardinality.tex`).

## Main declarations

- `Matrix.partialTrace`, `Matrix.traceLevelSet`, `Matrix.partialTraceRankSet`,
  `Matrix.partialTraceRankSetTransposeEquiv`, `Matrix.partialTraceRankSetEquivTraceLevelSet`,
  `Matrix.partialTraceCard`, `Matrix.traceDiff`, `Matrix.partialTracePoly`, `Matrix.traceDiffPoly`,
  `Matrix.traceDiffFormula`.
- `Matrix.traceLevelSetEquivPartialTraceRankSet`, `Matrix.natCard_traceLevelSet`,
  `Matrix.partialTraceCard_eq_one_of_ne_zero`, `Matrix.partialTraceCard_zero_add_mul_one`,
  `Matrix.partialTraceCard_one_mul_card`, `Matrix.partialTraceCard_zero_mul_card`,
  `Matrix.partialTraceCard_one_rat`, `Matrix.partialTraceCard_zero_rat`,
  `Matrix.partialTracePoly_eq_one_of_ne_zero`, `Matrix.partialTracePoly_zero_add_mul_one`,
  `Matrix.partialTracePoly_one_mul_card`, `Matrix.partialTracePoly_zero_mul_card`,
  `Matrix.partialTracePoly_one_rat`, `Matrix.partialTracePoly_zero_rat`,
  `Matrix.partialTraceCard_zero_k_zero`, `Matrix.partialTraceCard_zero_k_ne_zero`,
  `Matrix.partialTraceCard_zero_k`, `Matrix.traceDiff_zero_k`, `Matrix.traceDiffPoly_zero_k`.
- `Matrix.partialTraceCard_succ_succ_succ_rat`, `Matrix.partialTraceCard_succ_succ_succ`,
  `Matrix.traceDiff_succ_succ_succ`, `Matrix.traceDiffPoly_succ_succ_succ`,
  `Matrix.traceDiffPoly_eq`, `Matrix.traceDiff_eq_traceDiffFormula`,
  `Matrix.traceDiff_eq_sum_Icc`, `Matrix.traceDiff_eq_sum_Icc_of_le`, `Matrix.traceDiff_left_eq`,
  `Matrix.traceDiff_sq_self`, `Matrix.traceDiffPoly_sq_self`,
  `Matrix.traceDiff_two_two_one_zmod_two`, `Matrix.partialTraceCard_two_two_one_zero_zmod_two`.

## Source correspondence

- `cardinality.tex`:
  - Section 2 (`\label{cardinality of Z(A,r,alpha) is f(n,r,k,alpha)}`) and Section 4 (rectangular
    matrix setup): `Matrix.partialTrace`, `Matrix.traceLevelSet`, `Matrix.partialTraceRankSet`,
    `Matrix.partialTraceCard`, `Matrix.traceDiff`, `Matrix.partialTracePoly`,
    `Matrix.traceDiffPoly`, `Matrix.traceLevelSetEquivPartialTraceRankSet`,
    `Matrix.natCard_traceLevelSet`.
  - Section 2 (`\label{cardinality of a(n,r,q) using trace 0 and trace 1}`) and Section 4
    (`\eqref{eq:cardinality of a(mxn,r,q) using trace 0 and trace 1}`):
    `Matrix.partialTraceCard_eq_one_of_ne_zero`, `Matrix.partialTraceCard_zero_add_mul_one`,
    `Matrix.partialTraceCard_one_mul_card`, `Matrix.partialTraceCard_zero_mul_card`,
    `Matrix.partialTraceCard_one_rat`, `Matrix.partialTraceCard_zero_rat`,
    `Matrix.partialTracePoly_eq_one_of_ne_zero`, `Matrix.partialTracePoly_zero_add_mul_one`,
    `Matrix.partialTracePoly_one_mul_card`, `Matrix.partialTracePoly_zero_mul_card`,
    `Matrix.partialTracePoly_one_rat`, `Matrix.partialTracePoly_zero_rat`.
  - Section 2 (`\label{DP}`, `\label{DP_T}`, `\eqref{GF for n=k}`):
    `Matrix.traceDiff_sq_self`, `Matrix.traceDiffPoly_sq_self`.
  - Section 4 (`\label{g_(mxn,k)}`, `\eqref{eq:gmnrk}`, `\label{DP_n}`,
    `\eqref{eq:f_new_recur}`, `\eqref{eq:g_new_recur}`):
    `Matrix.traceDiffFormula`, `Matrix.partialTraceCard_succ_succ_succ_rat`,
    `Matrix.partialTraceCard_succ_succ_succ`, `Matrix.traceDiff_succ_succ_succ`,
    `Matrix.traceDiffPoly_succ_succ_succ`, `Matrix.traceDiffPoly_eq`,
    `Matrix.traceDiff_eq_traceDiffFormula`, `Matrix.traceDiff_eq_sum_Icc`,
    `Matrix.traceDiff_eq_sum_Icc_of_le`, `Matrix.traceDiff_left_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2407_14273

open Matrix

section CoreDefinitions

/-- The $k$-th partial trace of $X$: sum of the first $\min(k, m, n)$ diagonal entries. -/
def partialTrace {F : Type*} [AddCommMonoid F] {m n : ℕ} (k : ℕ)
    (X : Matrix (Fin m) (Fin n) F) : F :=
  ∑ i : Fin (min k (min m n)), X (Fin.castLE (by omega) i) (Fin.castLE (by omega) i)

/-- Definitional unfolding of `Matrix.partialTrace`. -/
theorem partialTrace_def {F : Type*} [AddCommMonoid F] {m n : ℕ} (k : ℕ)
    (X : Matrix (Fin m) (Fin n) F) : partialTrace k X =
      ∑ i : Fin (min k (min m n)), X (Fin.castLE (by omega) i) (Fin.castLE (by omega) i) := rfl

/-- The $0$-th partial trace of any matrix vanishes. -/
@[simp, grind =] theorem partialTrace_zero_k {F : Type*} [AddCommMonoid F] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) F) : partialTrace 0 X = 0 := by simp [partialTrace_def]

/-- Range-sum characterization of `Matrix.partialTrace`. -/
theorem partialTrace_eq_sum_range {F : Type*} [AddCommMonoid F] {m n : ℕ} (k : ℕ)
    (X : Matrix (Fin m) (Fin n) F) : partialTrace k X = ∑ i ∈ Finset.range (min k (min m n)),
      if h : i < m ∧ i < n then X ⟨i, h.1⟩ ⟨i, h.2⟩ else 0 := by
  rw [partialTrace_def, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have := i.2; rw [dite_eq_left ⟨by omega, by omega⟩]; rfl

/-- Transposing a matrix preserves its $k$-th partial trace. -/
theorem partialTrace_transpose {F : Type*} [AddCommMonoid F] {m n : ℕ} (k : ℕ)
    (X : Matrix (Fin m) (Fin n) F) : partialTrace k Xᵀ = partialTrace k X := by
  rw [partialTrace_eq_sum_range, partialTrace_eq_sum_range, min_comm n m]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h₁ h₂ h₂ <;>
    first | rfl | exact absurd ⟨h₁.2, h₁.1⟩ h₂ | exact absurd ⟨h₂.2, h₂.1⟩ h₁

/-- For a square $n \times n$ matrix, the $k$-th partial trace with $n \le k$ equals `X.trace`. -/
theorem partialTrace_eq_trace_of_le {F : Type*} [AddCommMonoid F] {n k : ℕ} (hk : n ≤ k)
    (X : Matrix (Fin n) (Fin n) F) : partialTrace k X = X.trace := by
  rw [partialTrace_eq_sum_range, show min k (min n n) = n by omega, Matrix.trace,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left ⟨i.2, i.2⟩]; rfl

/-- Left multiplication by `Matrix.rankNormalForm F n m k` has trace equal to `partialTrace k`. -/
theorem trace_rankNormalForm_mul {F : Type*} [Semiring F] {m n : ℕ} (k : ℕ)
    (X : Matrix (Fin m) (Fin n) F) : (rankNormalForm F n m k * X).trace = partialTrace k X := by
  rw [Matrix.trace, partialTrace_eq_sum_range]
  have hterm : ∀ i : Fin n, (rankNormalForm F n m k * X).diag i = if i.1 < min k (min m n) then
      if h : i.1 < m ∧ i.1 < n then X ⟨i.1, h.1⟩ ⟨i.1, h.2⟩ else 0 else 0 := fun i ↦ by
    by_cases hik : i.1 < min k (min m n)
    · have him : i.1 < m := by omega
      rw [ite_eq_left hik, dite_eq_left ⟨him, i.2⟩, Matrix.diag_apply, Matrix.mul_apply,
        Finset.sum_eq_single (⟨i.1, him⟩ : Fin m) (fun j _ hji ↦ by
          simp [rankNormalForm_apply, show i.1 ≠ j.1 from fun h ↦ hji (Fin.ext h.symm)])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [rankNormalForm_apply, show i.1 < k by omega]
    · rw [ite_eq_right hik, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [rankNormalForm_apply, show ¬ (i.1 = j.1 ∧ i.1 < k) from fun ⟨hij, _⟩ ↦ by
          have := hij ▸ j.2; omega]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun i _ ↦ i.1) (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i h ↦ ⟨⟨i, by have := Finset.mem_range.mp h; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp h⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Level set $Z^{\alpha}_{A, r}$ of $m \times n$ matrices $X$ with rank $r$ and
$\mathrm{Tr}(A X) = \alpha$. -/
def traceLevelSet {F : Type*} [CommSemiring F] {m n : ℕ} (A : Matrix (Fin n) (Fin m) F)
    (r : ℕ) (α : F) : Type _ :=
  { X : Matrix (Fin m) (Fin n) F // X.rank = r ∧ (A * X).trace = α }

/-- Definitional unfolding of `Matrix.traceLevelSet`. -/
theorem traceLevelSet_def {F : Type*} [CommSemiring F] {m n : ℕ} (A : Matrix (Fin n) (Fin m) F)
    (r : ℕ) (α : F) :
    traceLevelSet A r α = { X : Matrix (Fin m) (Fin n) F // X.rank = r ∧ (A * X).trace = α } := rfl

/-- Set $Y^{\alpha}_{m \times n, r, k}$ of $m \times n$ matrices of rank $r$ and $k$-th partial
trace $\alpha$. -/
def partialTraceRankSet (F : Type*) [CommSemiring F] (m n r k : ℕ) (α : F) : Type _ :=
  { X : Matrix (Fin m) (Fin n) F // X.rank = r ∧ partialTrace k X = α }

/-- Definitional unfolding of `Matrix.partialTraceRankSet`. -/
theorem partialTraceRankSet_def (F : Type*) [CommSemiring F] (m n r k : ℕ) (α : F) :
    partialTraceRankSet F m n r k α =
      { X : Matrix (Fin m) (Fin n) F // X.rank = r ∧ partialTrace k X = α } := rfl

/-- Transposition equivalence between `partialTraceRankSet F m n r k α` and
`partialTraceRankSet F n m r k α`. -/
def partialTraceRankSetTransposeEquiv (F : Type*) [Field F] (m n r k : ℕ) (α : F) :
    partialTraceRankSet F m n r k α ≃ partialTraceRankSet F n m r k α where
  toFun X := ⟨X.1ᵀ, X.1.rank_transpose.trans X.2.1, (partialTrace_transpose k X.1).trans X.2.2⟩
  invFun X := ⟨X.1ᵀ, X.1.rank_transpose.trans X.2.1, (partialTrace_transpose k X.1).trans X.2.2⟩
  left_inv X := Subtype.ext (Matrix.transpose_transpose X.1)
  right_inv X := Subtype.ext (Matrix.transpose_transpose X.1)

@[simp] theorem partialTraceRankSetTransposeEquiv_apply {F : Type*} [Field F] (m n r k : ℕ)
    (α : F) (X : partialTraceRankSet F m n r k α) :
    (partialTraceRankSetTransposeEquiv F m n r k α X).1 = X.1ᵀ := rfl

@[simp] theorem partialTraceRankSetTransposeEquiv_symm_apply {F : Type*} [Field F] (m n r k : ℕ)
    (α : F) (X : partialTraceRankSet F n m r k α) :
    ((partialTraceRankSetTransposeEquiv F m n r k α).symm X).1 = X.1ᵀ := rfl

/-- Equivalence between `partialTraceRankSet F m n r k α` and
`traceLevelSet (rankNormalForm F n m k) r α`. -/
def partialTraceRankSetEquivTraceLevelSet (F : Type*) [CommSemiring F] (m n r k : ℕ) (α : F) :
    partialTraceRankSet F m n r k α ≃ traceLevelSet (rankNormalForm F n m k) r α where
  toFun X := ⟨X.1, X.2.1, (trace_rankNormalForm_mul k X.1).trans X.2.2⟩
  invFun X := ⟨X.1, X.2.1, (trace_rankNormalForm_mul k X.1).symm.trans X.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem partialTraceRankSetEquivTraceLevelSet_apply {F : Type*} [CommSemiring F]
    (m n r k : ℕ) (α : F) (X : partialTraceRankSet F m n r k α) :
    (partialTraceRankSetEquivTraceLevelSet F m n r k α X).1 = X.1 := rfl

@[simp] theorem partialTraceRankSetEquivTraceLevelSet_symm_apply {F : Type*} [CommSemiring F]
    (m n r k : ℕ) (α : F) (X : traceLevelSet (rankNormalForm F n m k) r α) :
    ((partialTraceRankSetEquivTraceLevelSet F m n r k α).symm X).1 = X.1 := rfl

/-- Cardinality $f^{\alpha}_{m \times n, r, k} = |Y^{\alpha}_{m \times n, r, k}|$. -/
noncomputable def partialTraceCard (F : Type*) [CommSemiring F] (m n r k : ℕ) (α : F) : ℕ :=
  Nat.card (partialTraceRankSet F m n r k α)

/-- Definitional unfolding of `Matrix.partialTraceCard`. -/
theorem partialTraceCard_def (F : Type*) [CommSemiring F] (m n r k : ℕ) (α : F) :
    partialTraceCard F m n r k α = Nat.card (partialTraceRankSet F m n r k α) := rfl

/-- Symmetry of `Matrix.partialTraceCard` under transposing dimensions. -/
theorem partialTraceCard_comm (F : Type*) [Field F] (m n r k : ℕ) (α : F) :
    partialTraceCard F m n r k α = partialTraceCard F n m r k α :=
  Nat.card_congr (partialTraceRankSetTransposeEquiv F m n r k α)

/-- Vanishing of `Matrix.partialTraceCard` when $m < r$. -/
theorem partialTraceCard_eq_zero_of_lt_left {F : Type*} [CommSemiring F] [StrongRankCondition F]
    {m n r k : ℕ} (hmr : m < r) (α : F) : partialTraceCard F m n r k α = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun X ↦ absurd ((X.2.1 ▸ X.1.rank_le_height).trans_lt hmr) (lt_irrefl _)⟩

/-- Vanishing of `Matrix.partialTraceCard` when $n < r$. -/
theorem partialTraceCard_eq_zero_of_lt_right {F : Type*} [CommSemiring F] [StrongRankCondition F]
    {m n r k : ℕ} (hnr : n < r) (α : F) : partialTraceCard F m n r k α = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun X ↦ absurd ((X.2.1 ▸ X.1.rank_le_width).trans_lt hnr) (lt_irrefl _)⟩

private lemma rank_eq_zero_iff_eq_zero {F : Type*} [Field F] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) F) : X.rank = 0 ↔ X = 0 := by
  refine ⟨fun hr ↦ ?_, fun h0 ↦ h0 ▸ Matrix.rank_zero⟩
  have hrange : LinearMap.range X.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using hr)
  ext i j; have hmem : X.mulVec (Pi.single j 1) ∈ LinearMap.range X.mulVecLin := ⟨_, rfl⟩
  rw [hrange] at hmem; simpa [Matrix.mulVec_single_one] using congrFun hmem i

/-- Over any field, `Matrix.partialTraceCard F m n 0 k 0 = 1`. -/
theorem partialTraceCard_zero_rank_zero (F : Type*) [Field F] (m n k : ℕ) :
    partialTraceCard F m n 0 k 0 = 1 := by
  have : Unique (partialTraceRankSet F m n 0 k 0) :=
    { default := ⟨0, Matrix.rank_zero, by simp [partialTrace_def]⟩
      uniq := fun X ↦ Subtype.ext ((rank_eq_zero_iff_eq_zero X.1).mp X.2.1) }
  exact Nat.card_unique

/-- Over any field, `Matrix.partialTraceCard F m n 0 k α = 0` for $\alpha \ne 0$. -/
theorem partialTraceCard_zero_rank_ne_zero (F : Type*) [Field F] (m n k : ℕ) {α : F}
    (hα : α ≠ 0) : partialTraceCard F m n 0 k α = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun X ↦ hα (X.2.2.symm.trans
    (by simp [(rank_eq_zero_iff_eq_zero X.1).mp X.2.1, partialTrace_def]))⟩

/-- Summing `Matrix.partialTraceCard F m n r k α` over $\alpha \in F$ gives `rankCount`. -/
theorem sum_partialTraceCard_eq_rankCount {F : Type*} [Field F] [Fintype F] (m n r k : ℕ) :
    ∑ α : F, partialTraceCard F m n r k α = rankCount (Fintype.card F) m n r := by
  rw [← natCard_fin_rank_eq (F := F) m n r, ← Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun X : { X : Matrix (Fin m) (Fin n) F // X.rank = r } ↦ partialTrace k X.1)), Nat.card_sigma]
  refine Finset.sum_congr rfl fun α _ ↦ Nat.card_congr
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Signed trace difference $g_{m \times n, r, k} = f^0_{m \times n, r, k} - f^1_{m \times n, r, k}
\in \mathbb{Z}$. -/
noncomputable def traceDiff (F : Type*) [CommSemiring F] (m n r k : ℕ) : ℤ :=
  (partialTraceCard F m n r k 0 : ℤ) - (partialTraceCard F m n r k 1 : ℤ)

/-- Definitional unfolding of `Matrix.traceDiff`. -/
theorem traceDiff_def (F : Type*) [CommSemiring F] (m n r k : ℕ) : traceDiff F m n r k =
    (partialTraceCard F m n r k 0 : ℤ) - (partialTraceCard F m n r k 1 : ℤ) := rfl

/-- Symmetry of `Matrix.traceDiff` under transposing dimensions. -/
theorem traceDiff_comm (F : Type*) [Field F] (m n r k : ℕ) :
    traceDiff F m n r k = traceDiff F n m r k := by
  rw [traceDiff_def, traceDiff_def, partialTraceCard_comm F m n r k 0,
    partialTraceCard_comm F m n r k 1]

/-- Vanishing of `Matrix.traceDiff` when $m < r$. -/
theorem traceDiff_eq_zero_of_lt_left {F : Type*} [CommSemiring F] [StrongRankCondition F]
    {m n r k : ℕ} (hmr : m < r) : traceDiff F m n r k = 0 := by
  rw [traceDiff_def, partialTraceCard_eq_zero_of_lt_left hmr,
    partialTraceCard_eq_zero_of_lt_left hmr, sub_self]

/-- Vanishing of `Matrix.traceDiff` when $n < r$. -/
theorem traceDiff_eq_zero_of_lt_right {F : Type*} [CommSemiring F] [StrongRankCondition F]
    {m n r k : ℕ} (hnr : n < r) : traceDiff F m n r k = 0 := by
  rw [traceDiff_def, partialTraceCard_eq_zero_of_lt_right hnr,
    partialTraceCard_eq_zero_of_lt_right hnr, sub_self]

/-- At rank $0$ over any field, `Matrix.traceDiff F m n 0 k = 1`. -/
@[simp] theorem traceDiff_zero_rank (F : Type*) [Field F] (m n k : ℕ) :
    traceDiff F m n 0 k = 1 := by
  rw [traceDiff_def, partialTraceCard_zero_rank_zero,
    partialTraceCard_zero_rank_ne_zero F m n k one_ne_zero]; norm_num

/-- Generating polynomial $f^{\alpha}_{m \times n, k}(X) =
\sum_{r=0}^{\min(m, n)} f^{\alpha}_{m \times n, r, k} X^r$. -/
noncomputable def partialTracePoly (F : Type*) [CommSemiring F] (m n k : ℕ) (α : F) :
    Polynomial ℤ :=
  ∑ r ∈ Finset.range (min m n + 1), Polynomial.monomial r (partialTraceCard F m n r k α : ℤ)

/-- Definitional unfolding of `Matrix.partialTracePoly`. -/
theorem partialTracePoly_def (F : Type*) [CommSemiring F] (m n k : ℕ) (α : F) :
    partialTracePoly F m n k α = ∑ r ∈ Finset.range (min m n + 1),
      Polynomial.monomial r (partialTraceCard F m n r k α : ℤ) := rfl

/-- Coefficient extraction for `Matrix.partialTracePoly`. -/
@[simp, grind =] theorem partialTracePoly_coeff {F : Type*} [CommSemiring F]
    [StrongRankCondition F] (m n r k : ℕ) (α : F) :
    (partialTracePoly F m n k α).coeff r = (partialTraceCard F m n r k α : ℤ) := by
  rw [partialTracePoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hr
  · rfl
  · rcases lt_or_ge m r with hmr | hrm
    · rw [partialTraceCard_eq_zero_of_lt_left hmr, Nat.cast_zero]
    · rw [partialTraceCard_eq_zero_of_lt_right (by omega : n < r), Nat.cast_zero]

/-- When $m \le n$, `Matrix.partialTracePoly F m n k α` sums over $0 \le r \le m$. -/
theorem partialTracePoly_eq_sum_left {F : Type*} [CommSemiring F] {m n : ℕ} (hmn : m ≤ n)
    (k : ℕ) (α : F) : partialTracePoly F m n k α =
      ∑ r ∈ Finset.range (m + 1), Polynomial.monomial r (partialTraceCard F m n r k α : ℤ) := by
  rw [partialTracePoly_def, min_eq_left hmn]

/-- Symmetry of `Matrix.partialTracePoly` under transposing dimensions. -/
theorem partialTracePoly_comm (F : Type*) [Field F] (m n k : ℕ) (α : F) :
    partialTracePoly F m n k α = partialTracePoly F n m k α := by
  rw [partialTracePoly_def, partialTracePoly_def, min_comm m n]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [partialTraceCard_comm]

/-- Evaluating `Matrix.partialTracePoly F m n k α` at $1$ counts matrices with partial trace
$\alpha$. -/
theorem partialTracePoly_eval_one {F : Type*} [CommSemiring F] [StrongRankCondition F]
    [Finite F] (m n k : ℕ) (α : F) : (partialTracePoly F m n k α).eval 1 =
      (Nat.card { X : Matrix (Fin m) (Fin n) F // partialTrace k X = α } : ℤ) := by
  have := Fintype.ofFinite F
  rw [partialTracePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]; norm_cast
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun X : { X : Matrix (Fin m) (Fin n) F // partialTrace k X = α } ↦
      (⟨X.1.rank, Nat.lt_succ_iff.mpr (le_min X.1.rank_le_height X.1.rank_le_width)⟩ :
        Fin (min m n + 1)))), Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ Nat.card_congr
    ⟨fun x ↦ ⟨⟨x.1, x.2.2⟩, Fin.ext x.2.1⟩, fun x ↦ ⟨x.1.1, congrArg Fin.val x.2, x.1.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Signed trace-difference generating polynomial $g_{m \times n, k}(X) =
\sum_{r=0}^{\min(m, n)} g_{m \times n, r, k} X^r \in \mathbb{Z}[X]$. -/
noncomputable def traceDiffPoly (F : Type*) [CommSemiring F] (m n k : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (min m n + 1), Polynomial.monomial r (traceDiff F m n r k)

/-- Definitional unfolding of `Matrix.traceDiffPoly`. -/
theorem traceDiffPoly_def (F : Type*) [CommSemiring F] (m n k : ℕ) : traceDiffPoly F m n k =
    ∑ r ∈ Finset.range (min m n + 1), Polynomial.monomial r (traceDiff F m n r k) := rfl

/-- Coefficient extraction for `Matrix.traceDiffPoly`. -/
@[simp, grind =] theorem traceDiffPoly_coeff {F : Type*} [CommSemiring F] [StrongRankCondition F]
    (m n r k : ℕ) : (traceDiffPoly F m n k).coeff r = traceDiff F m n r k := by
  rw [traceDiffPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hr
  · rfl
  · rcases lt_or_ge m r with hmr | hrm
    · exact (traceDiff_eq_zero_of_lt_left hmr).symm
    · exact (traceDiff_eq_zero_of_lt_right (by omega : n < r)).symm

/-- `Matrix.traceDiffPoly F m n k = partialTracePoly F m n k 0 - partialTracePoly F m n k 1`. -/
theorem traceDiffPoly_eq_sub (F : Type*) [CommSemiring F] (m n k : ℕ) :
    traceDiffPoly F m n k = partialTracePoly F m n k 0 - partialTracePoly F m n k 1 := by
  rw [traceDiffPoly_def, partialTracePoly_def, partialTracePoly_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [traceDiff_def, map_sub]

/-- When $m \le n$, `Matrix.traceDiffPoly F m n k` sums over $0 \le r \le m$. -/
theorem traceDiffPoly_eq_sum_left {F : Type*} [CommSemiring F] {m n : ℕ} (hmn : m ≤ n)
    (k : ℕ) : traceDiffPoly F m n k =
      ∑ r ∈ Finset.range (m + 1), Polynomial.monomial r (traceDiff F m n r k) := by
  rw [traceDiffPoly_def, min_eq_left hmn]

/-- Symmetry of `Matrix.traceDiffPoly` under transposing dimensions. -/
theorem traceDiffPoly_comm (F : Type*) [Field F] (m n k : ℕ) :
    traceDiffPoly F m n k = traceDiffPoly F n m k := by
  rw [traceDiffPoly_def, traceDiffPoly_def, min_comm m n]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [traceDiff_comm]

/-- Closed-form alternating sum for the signed trace difference:
$\sum_{i=0}^r (-1)^i q^{\binom{i}{2} + k(r - i)} \binom{k}{i}_q \,
\mathrm{rankCount}(q, m - k, n - k, r - i)$. -/
def traceDiffFormula (q m n r k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + k * (r - i)) *
    qBinom (q : ℤ) k i * (rankCount q (m - k) (n - k) (r - i) : ℤ)

/-- Definitional unfolding of `Matrix.traceDiffFormula`. -/
theorem traceDiffFormula_def (q m n r k : ℕ) :
    traceDiffFormula q m n r k = ∑ i ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + k * (r - i)) *
        qBinom (q : ℤ) k i * (rankCount q (m - k) (n - k) (r - i) : ℤ) := rfl

/-- Symmetry of `Matrix.traceDiffFormula` under swapping $m$ and $n$. -/
theorem traceDiffFormula_comm (q m n r k : ℕ) :
    traceDiffFormula q m n r k = traceDiffFormula q n m r k :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [rankCount_comm]

/-- Restriction of `Matrix.traceDiffFormula` to $[k + r - \min(m, n), \min(r, k)]$ when
$k \le \min(m, n)$. -/
theorem traceDiffFormula_eq_sum_Icc {q m n r k : ℕ} (hk : k ≤ min m n) :
    traceDiffFormula q m n r k = ∑ i ∈ Finset.Icc (k + r - min m n) (min r k),
      (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + k * (r - i)) *
        qBinom (q : ℤ) k i * (rankCount q (m - k) (n - k) (r - i) : ℤ) := by
  refine (Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (by
      rw [Finset.mem_Icc] at hi; omega)) (fun i hi hni ↦ ?_)).symm
  rw [Finset.mem_range] at hi; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hni
  rcases hni with hlt | hgt
  · rcases lt_or_ge (m - k) (r - i) with hm' | hm'
    · rw [rankCount_eq_zero_of_lt_left hm', Nat.cast_zero, mul_zero]
    · rw [rankCount_eq_zero_of_lt_right (by omega : n - k < r - i), Nat.cast_zero, mul_zero]
  · rw [qBinom_eq_zero_of_lt (q : ℤ) (by omega : k < i), mul_zero, zero_mul]

/-- Restriction of `Matrix.traceDiffFormula` to $[k + r - m, \min(r, k)]$ when $k \le m \le n$. -/
theorem traceDiffFormula_eq_sum_Icc_of_le {q m n r k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    traceDiffFormula q m n r k = ∑ i ∈ Finset.Icc (k + r - m) (min r k),
      (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + k * (r - i)) *
        qBinom (q : ℤ) k i * (rankCount q (m - k) (n - k) (r - i) : ℤ) := by
  simpa [min_eq_left hmn] using
    traceDiffFormula_eq_sum_Icc (q := q) (r := r) (le_min hkm (hkm.trans hmn))

/-- Evaluation of `Matrix.traceDiffFormula` at $m = k$. -/
theorem traceDiffFormula_left_eq (q n r k : ℕ) :
    traceDiffFormula q k n r k = (-1 : ℤ) ^ r * (q : ℤ) ^ (r.choose 2) * qBinom (q : ℤ) k r := by
  rw [traceDiffFormula_def, Finset.sum_eq_single r (fun i hi hne ↦ by
      have hir : i < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      rw [Nat.sub_self, rankCount_eq_zero_of_lt_left (by omega : 0 < r - i), Nat.cast_zero,
        mul_zero]) (fun hr ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr)]
  simp

/-- Square evaluation of `Matrix.traceDiffFormula` at $m = n = k$. -/
theorem traceDiffFormula_sq_self (q k r : ℕ) :
    traceDiffFormula q k k r k = (-1 : ℤ) ^ r * (q : ℤ) ^ (r.choose 2) * qBinom (q : ℤ) k r :=
  traceDiffFormula_left_eq q k r k

/-- Vanishing of `Matrix.traceDiffFormula` when $m < r$ and $k \le \min(m, n)$. -/
theorem traceDiffFormula_eq_zero_of_lt_left {q m n r k : ℕ} (hk : k ≤ min m n) (hmr : m < r) :
    traceDiffFormula q m n r k = 0 := by
  rw [traceDiffFormula_eq_sum_Icc hk, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Vanishing of `Matrix.traceDiffFormula` when $n < r$ and $k \le \min(m, n)$. -/
theorem traceDiffFormula_eq_zero_of_lt_right {q m n r k : ℕ} (hk : k ≤ min m n) (hnr : n < r) :
    traceDiffFormula q m n r k = 0 := by
  rw [traceDiffFormula_eq_sum_Icc hk, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

end CoreDefinitions

section TraceLevelSetAndSymmetry

/-- Equivalence between `traceLevelSet A r α` and `partialTraceRankSet F m n r A.rank α`. -/
noncomputable def traceLevelSetEquivPartialTraceRankSet {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (r : ℕ) (α : F) :
    traceLevelSet A r α ≃ partialTraceRankSet F m n r A.rank α := by
  let h := exists_isUnit_mul_mul_eq_rankNormalForm A
  let u := h.choose_spec.choose_spec.1.unit; let v := h.choose_spec.choose_spec.2.1.unit
  let uM : Matrix (Fin n) (Fin n) F := ↑u; let uI : Matrix (Fin n) (Fin n) F := ↑(u⁻¹)
  let vM : Matrix (Fin m) (Fin m) F := ↑v; let vI : Matrix (Fin m) (Fin m) F := ↑(v⁻¹)
  have hu : uI * uM = 1 := (Units.val_mul u⁻¹ u).symm ▸ by simp
  have hu' : uM * uI = 1 := (Units.val_mul u u⁻¹).symm ▸ by simp
  have hv : vI * vM = 1 := (Units.val_mul v⁻¹ v).symm ▸ by simp
  have hv' : vM * vI = 1 := (Units.val_mul v v⁻¹).symm ▸ by simp
  have htr : ∀ X : Matrix (Fin m) (Fin n) F,
      (A * X).trace = partialTrace A.rank (vI * X * uI) := fun X ↦ by
    have hUV : uM * A * vM = rankNormalForm F n m A.rank := by
      rw [show uM = h.choose from h.choose_spec.choose_spec.1.unit_spec,
        show vM = h.choose_spec.choose from h.choose_spec.choose_spec.2.1.unit_spec]
      exact h.choose_spec.choose_spec.2.2
    have hA : A = uI * rankNormalForm F n m A.rank * vI := by
      rw [← hUV, show uI * (uM * A * vM) * vI = (uI * uM) * A * (vM * vI) by
        simp only [Matrix.mul_assoc], hu, hv', Matrix.one_mul, Matrix.mul_one]
    nth_rw 1 [hA]
    rw [show uI * rankNormalForm F n m A.rank * vI * X =
        uI * (rankNormalForm F n m A.rank * (vI * X)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show rankNormalForm F n m A.rank * (vI * X) * uI =
        rankNormalForm F n m A.rank * (vI * X * uI) by simp only [Matrix.mul_assoc],
      trace_rankNormalForm_mul]
  exact ⟨fun X ↦ ⟨vI * X.1 * uI, (rank_mul_right_of_isUnit _ u⁻¹.isUnit).trans
      ((rank_mul_left_of_isUnit v⁻¹.isUnit X.1).trans X.2.1), (htr X.1).symm.trans X.2.2⟩,
    fun Y ↦ ⟨vM * Y.1 * uM, (rank_mul_right_of_isUnit _ u.isUnit).trans
      ((rank_mul_left_of_isUnit v.isUnit Y.1).trans Y.2.1), by
      rw [htr, show vI * (vM * Y.1 * uM) * uI = (vI * vM) * Y.1 * (uM * uI) by
        simp only [Matrix.mul_assoc], hv, hu', Matrix.one_mul, Matrix.mul_one, Y.2.2]⟩,
    fun X ↦ Subtype.ext (by
      change vM * (vI * X.1 * uI) * uM = X.1; simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, hv', Matrix.one_mul]),
    fun Y ↦ Subtype.ext (by
      change vI * (vM * Y.1 * uM) * uI = Y.1; simp only [Matrix.mul_assoc, hu', Matrix.mul_one]
      simp only [← Matrix.mul_assoc, hv, Matrix.one_mul])⟩

/-- Over any field $F$, `Nat.card (traceLevelSet A r α) = partialTraceCard F m n r A.rank α`. -/
theorem natCard_traceLevelSet {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (r : ℕ) (α : F) :
    Nat.card (traceLevelSet A r α) = partialTraceCard F m n r A.rank α :=
  Nat.card_congr (traceLevelSetEquivPartialTraceRankSet A r α)

private lemma partialTrace_diag_mul {F : Type*} [CommSemiring F] {m n : ℕ} (k : ℕ) (c : F)
    (X : Matrix (Fin m) (Fin n) F) : partialTrace k
      (Matrix.diagonal (fun i : Fin m ↦ if i.1 < k then c else 1) * X) = c * partialTrace k X := by
  rw [partialTrace_def, partialTrace_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hik : (Fin.castLE (by omega : min k (min m n) ≤ m) i).1 < k :=
      lt_of_lt_of_le i.2 (min_le_left _ _)
    rw [Matrix.diagonal_mul, ite_eq_left hik]

/-- Rescaling first $k$ rows gives $f^{\alpha}_{m \times n, r, k} = f^1_{m \times n, r, k}$ for
$\alpha \ne 0$. -/
theorem partialTraceCard_eq_one_of_ne_zero {F : Type*} [Field F] (m n r k : ℕ) {α : F}
    (hα : α ≠ 0) : partialTraceCard F m n r k α = partialTraceCard F m n r k 1 := by
  classical
  let D : F → Matrix (Fin m) (Fin m) F := fun a ↦ Matrix.diagonal fun i ↦ if i.1 < k then a else 1
  have his : ∀ c : F, c ≠ 0 → IsUnit (D c) := fun c hc ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _; split_ifs <;> simp [hc]
  have hmul : ∀ a b : F, a * b = 1 → D a * D b = 1 := fun a b hab ↦ by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hik : i.1 < k <;> simp [hik, hab]
    · simp [hij]
  exact Nat.card_congr ⟨fun X ↦ ⟨D α⁻¹ * X.1, (rank_mul_left_of_isUnit (his α⁻¹ (inv_ne_zero hα))
      X.1).trans X.2.1, by rw [partialTrace_diag_mul, X.2.2, inv_mul_cancel₀ hα]⟩,
    fun Y ↦ ⟨D α * Y.1, (rank_mul_left_of_isUnit (his α hα) Y.1).trans Y.2.1,
      by rw [partialTrace_diag_mul, Y.2.2, mul_one]⟩,
    fun X ↦ Subtype.ext (by
      change D α * (D α⁻¹ * X.1) = X.1
      rw [← Matrix.mul_assoc, hmul α α⁻¹ (mul_inv_cancel₀ hα), Matrix.one_mul]),
    fun Y ↦ Subtype.ext (by
      change D α⁻¹ * (D α * Y.1) = Y.1
      rw [← Matrix.mul_assoc, hmul α⁻¹ α (inv_mul_cancel₀ hα), Matrix.one_mul])⟩

/-- Finite-field partition: $f^0_{m \times n, r, k} + (|F| - 1) f^1_{m \times n, r, k} =
\mathrm{rankCount}(|F|, m, n, r)$. -/
theorem partialTraceCard_zero_add_mul_one {F : Type*} [Field F] [Fintype F] (m n r k : ℕ) :
    partialTraceCard F m n r k 0 + (Fintype.card F - 1) * partialTraceCard F m n r k 1 =
      rankCount (Fintype.card F) m n r := by
  classical
  rw [← sum_partialTraceCard_eq_rankCount (F := F) m n r k,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
    Finset.sum_congr rfl fun α hα ↦
      partialTraceCard_eq_one_of_ne_zero m n r k (Finset.ne_of_mem_erase hα),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]

/-- Integer trace-$1$ formula: $|F| \, f^1_{m \times n, r, k} =
\mathrm{rankCount}(|F|, m, n, r) - g_{m \times n, r, k}$. -/
theorem partialTraceCard_one_mul_card {F : Type*} [Field F] [Fintype F] (m n r k : ℕ) :
    (Fintype.card F : ℤ) * (partialTraceCard F m n r k 1 : ℤ) =
      (rankCount (Fintype.card F) m n r : ℤ) - traceDiff F m n r k := by
  have hsum := congrArg (Nat.cast : ℕ → ℤ) (partialTraceCard_zero_add_mul_one (F := F) m n r k)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hsum
  have hdiff := traceDiff_def F m n r k; linarith

/-- Integer trace-$0$ formula: $|F| \, f^0_{m \times n, r, k} =
\mathrm{rankCount}(|F|, m, n, r) + (|F| - 1) g_{m \times n, r, k}$. -/
theorem partialTraceCard_zero_mul_card {F : Type*} [Field F] [Fintype F] (m n r k : ℕ) :
    (Fintype.card F : ℤ) * (partialTraceCard F m n r k 0 : ℤ) =
      (rankCount (Fintype.card F) m n r : ℤ) +
        ((Fintype.card F : ℤ) - 1) * traceDiff F m n r k := by
  have h1 := partialTraceCard_one_mul_card (F := F) m n r k
  have hdiff := traceDiff_def F m n r k
  rw [show (partialTraceCard F m n r k 0 : ℤ) = partialTraceCard F m n r k 1 + traceDiff F m n r k
    by linarith, mul_add, h1]; ring

/-- Rational formula for $f^1_{m \times n, r, k}$ over a finite field $F$. -/
theorem partialTraceCard_one_rat {F : Type*} [Field F] [Fintype F] (m n r k : ℕ) :
    (partialTraceCard F m n r k 1 : ℚ) = ((rankCount (Fintype.card F) m n r : ℤ) -
      traceDiff F m n r k : ℚ) / (Fintype.card F : ℚ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm]
  exact_mod_cast partialTraceCard_one_mul_card (F := F) m n r k

/-- Rational formula for $f^0_{m \times n, r, k}$ over a finite field $F$. -/
theorem partialTraceCard_zero_rat {F : Type*} [Field F] [Fintype F] (m n r k : ℕ) :
    (partialTraceCard F m n r k 0 : ℚ) = ((rankCount (Fintype.card F) m n r : ℤ) +
      ((Fintype.card F : ℤ) - 1) * traceDiff F m n r k : ℚ) / (Fintype.card F : ℚ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm]
  exact_mod_cast partialTraceCard_zero_mul_card (F := F) m n r k

/-- Polynomial equality $f^{\alpha}_{m \times n, k}(X) = f^1_{m \times n, k}(X)$ for
$\alpha \ne 0$. -/
theorem partialTracePoly_eq_one_of_ne_zero {F : Type*} [Field F] (m n k : ℕ) {α : F}
    (hα : α ≠ 0) : partialTracePoly F m n k α = partialTracePoly F m n k 1 := by
  ext r; simp [partialTraceCard_eq_one_of_ne_zero m n r k hα]

/-- Polynomial partition:
$f^0_{m \times n, k}(X) + (|F| - 1) f^1_{m \times n, k}(X) = A_{m \times n}(X)$. -/
theorem partialTracePoly_zero_add_mul_one {F : Type*} [Field F] [Fintype F] (m n k : ℕ) :
    partialTracePoly F m n k 0 +
        Polynomial.C ((Fintype.card F : ℤ) - 1) * partialTracePoly F m n k 1 =
      rankPoly (Fintype.card F) m n := by
  ext r; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, partialTracePoly_coeff,
    rankPoly_coeff]
  have hsum := congrArg (Nat.cast : ℕ → ℤ) (partialTraceCard_zero_add_mul_one (F := F) m n r k)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hsum; exact hsum

/-- Integer polynomial identity
$|F| \, f^1_{m \times n, k}(X) = A_{m \times n}(X) - g_{m \times n, k}(X)$. -/
theorem partialTracePoly_one_mul_card {F : Type*} [Field F] [Fintype F] (m n k : ℕ) :
    Polynomial.C (Fintype.card F : ℤ) * partialTracePoly F m n k 1 =
      rankPoly (Fintype.card F) m n - traceDiffPoly F m n k := by
  ext r; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, partialTracePoly_coeff,
    rankPoly_coeff, traceDiffPoly_coeff]; exact partialTraceCard_one_mul_card (F := F) m n r k

/-- Integer polynomial identity
$|F| \, f^0_{m \times n, k}(X) = A_{m \times n}(X) + (|F| - 1) g_{m \times n, k}(X)$. -/
theorem partialTracePoly_zero_mul_card {F : Type*} [Field F] [Fintype F] (m n k : ℕ) :
    Polynomial.C (Fintype.card F : ℤ) * partialTracePoly F m n k 0 =
      rankPoly (Fintype.card F) m n +
        Polynomial.C ((Fintype.card F : ℤ) - 1) * traceDiffPoly F m n k := by
  ext r; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, partialTracePoly_coeff,
    rankPoly_coeff, traceDiffPoly_coeff]; exact partialTraceCard_zero_mul_card (F := F) m n r k

private lemma rat_poly_div_card {F : Type*} [Fintype F] [Nonempty F] {P Q : Polynomial ℤ}
    (h : Polynomial.C (Fintype.card F : ℤ) * P = Q) : P.map (Int.castRingHom ℚ) =
      Polynomial.C ((Fintype.card F : ℚ)⁻¹) * Q.map (Int.castRingHom ℚ) := by
  have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast] at hm
  rw [← hm, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Polynomial.C_1, one_mul]

/-- Rational polynomial formula for $f^1_{m \times n, k}(X)$ over a finite field $F$. -/
theorem partialTracePoly_one_rat {F : Type*} [Field F] [Fintype F] (m n k : ℕ) :
    (partialTracePoly F m n k 1).map (Int.castRingHom ℚ) =
      Polynomial.C ((Fintype.card F : ℚ)⁻¹) *
        ((rankPoly (Fintype.card F) m n - traceDiffPoly F m n k).map (Int.castRingHom ℚ)) :=
  rat_poly_div_card (partialTracePoly_one_mul_card (F := F) m n k)

/-- Rational polynomial formula for $f^0_{m \times n, k}(X)$ over a finite field $F$. -/
theorem partialTracePoly_zero_rat {F : Type*} [Field F] [Fintype F] (m n k : ℕ) :
    (partialTracePoly F m n k 0).map (Int.castRingHom ℚ) =
      Polynomial.C ((Fintype.card F : ℚ)⁻¹) *
        ((rankPoly (Fintype.card F) m n +
            Polynomial.C ((Fintype.card F : ℤ) - 1) * traceDiffPoly F m n k).map
          (Int.castRingHom ℚ)) :=
  rat_poly_div_card (partialTracePoly_zero_mul_card (F := F) m n k)

/-- Boundary at $k = 0$, $\alpha = 0$: `partialTraceCard F m n r 0 0 = rankCount |F| m n r`. -/
theorem partialTraceCard_zero_k_zero (F : Type*) [Field F] [Fintype F] (m n r : ℕ) :
    partialTraceCard F m n r 0 0 = rankCount (Fintype.card F) m n r := by
  rw [partialTraceCard_def, ← natCard_fin_rank_eq (F := F) m n r]
  exact Nat.card_congr ⟨fun X ↦ ⟨X.1, X.2.1⟩, fun X ↦ ⟨X.1, X.2, partialTrace_zero_k X.1⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Boundary at $k = 0$, $\alpha \ne 0$: `partialTraceCard F m n r 0 α = 0`. -/
theorem partialTraceCard_zero_k_ne_zero (F : Type*) [Field F] (m n r : ℕ) {α : F} (hα : α ≠ 0) :
    partialTraceCard F m n r 0 α = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun X ↦ hα (X.2.2.symm.trans (partialTrace_zero_k X.1))⟩

/-- Boundary at $k = 0$: `partialTraceCard F m n r 0 α` equals `rankCount |F| m n r` if
$\alpha = 0$, else $0$. -/
theorem partialTraceCard_zero_k (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m n r : ℕ) (α : F) :
    partialTraceCard F m n r 0 α = if α = 0 then rankCount (Fintype.card F) m n r else 0 := by
  split_ifs with hα
  · subst hα; exact partialTraceCard_zero_k_zero F m n r
  · exact partialTraceCard_zero_k_ne_zero F m n r hα

/-- Boundary evaluation at $k = 0$: `Matrix.traceDiff F m n r 0 = Matrix.rankCount |F| m n r`. -/
theorem traceDiff_zero_k {F : Type*} [Field F] [Fintype F] (m n r : ℕ) :
    traceDiff F m n r 0 = (rankCount (Fintype.card F) m n r : ℤ) := by
  rw [traceDiff_def, partialTraceCard_zero_k_zero,
    partialTraceCard_zero_k_ne_zero F m n r one_ne_zero, Nat.cast_zero, sub_zero]

/-- Boundary polynomial at $k = 0$: `Matrix.traceDiffPoly F m n 0 = Matrix.rankPoly |F| m n`. -/
theorem traceDiffPoly_zero_k {F : Type*} [Field F] [Fintype F] (m n : ℕ) :
    traceDiffPoly F m n 0 = rankPoly (Fintype.card F) m n := by
  ext r; rw [traceDiffPoly_coeff, rankPoly_coeff, traceDiff_zero_k]

end TraceLevelSetAndSymmetry

section SimultaneousStepAndMainFormula

private lemma partialTrace_cons {F : Type*} [AddCommMonoid F] {m n k : ℕ}
    (w : Fin (n + 1) → F) (U : Matrix (Fin m) (Fin (n + 1)) F) :
    partialTrace (k + 1) (Matrix.of (Fin.cons w U)) =
      w 0 + partialTrace k (Matrix.of fun i j ↦ U i j.succ) := by
  rw [partialTrace_eq_sum_range, partialTrace_eq_sum_range,
    show min (k + 1) (min (m + 1) (n + 1)) = min k (min m n) + 1 by omega,
    Finset.sum_range_succ', add_comm,
    dite_eq_left ⟨Nat.zero_lt_succ m, Nat.zero_lt_succ n⟩]
  exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by
    have := Finset.mem_range.mp hi
    rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨by omega, by omega⟩]; rfl)

private lemma rank_cons_eq_of_mem {F : Type*} [Field F] {m n : ℕ}
    {w : Fin n → F} {U : Matrix (Fin m) (Fin n) F}
    (hw : w ∈ Submodule.span F (Set.range U.row)) :
    (Matrix.of (Fin.cons w U)).rank = U.rank := by
  have hrange : Set.range (Matrix.of (Fin.cons w U)).row = insert w (Set.range U.row) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ]
    exact ⟨by rintro (⟨rfl⟩ | ⟨i, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨i, rfl⟩],
      by rintro (rfl | ⟨i, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨i, rfl⟩]⟩
  rw [Matrix.rank_eq_finrank_span_row, hrange, Submodule.span_insert,
    sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)),
    U.rank_eq_finrank_span_row]

private lemma rank_cons_eq_of_not_mem {F : Type*} [Field F] {m n : ℕ}
    {w : Fin n → F} {U : Matrix (Fin m) (Fin n) F}
    (hw : w ∉ Submodule.span F (Set.range U.row)) :
    (Matrix.of (Fin.cons w U)).rank = U.rank + 1 := by
  let W := Submodule.span F (Set.range U.row)
  have hrange : Set.range (Matrix.of (Fin.cons w U)).row = insert w (Set.range U.row) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ]
    exact ⟨by rintro (⟨rfl⟩ | ⟨i, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨i, rfl⟩],
      by rintro (rfl | ⟨i, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨i, rfl⟩]⟩
  have hdisj : Disjoint (F ∙ w) W := Submodule.disjoint_def.mpr fun x hx hxW ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hxW) hw
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ w) W
  rw [hdisj.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (fun h0 : w = 0 ↦ hw (h0 ▸ W.zero_mem)),
    ← U.rank_eq_finrank_span_row, add_comm] at hsum
  rw [Matrix.rank_eq_finrank_span_row, hrange, Submodule.span_insert]; exact hsum

private lemma rank_tail_cols_eq_of_first_col_zero {F : Type*} [Field F] {m n : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) F) (h0 : ∀ i, U i 0 = 0) :
    U.rank = (Matrix.of fun i (j : Fin n) ↦ U i j.succ).rank := by
  let U' : Matrix (Fin m) (Fin n) F := Matrix.of fun i j ↦ U i j.succ
  have hrange : Set.range U.col = insert 0 (Set.range U'.col) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ]
    constructor
    · rintro (h | ⟨j, rfl⟩)
      · left; rw [← h]; ext i; simp [h0 i]
      · right; exact ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · left; ext i; simp [h0 i]
      · right; exact ⟨j, rfl⟩
  rw [U.rank_eq_finrank_span_cols, hrange, Submodule.span_insert_zero,
    ← U'.rank_eq_finrank_span_cols]

private lemma natCard_submodule_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (W : Submodule F V) :
    Nat.card ↥W = Fintype.card F ^ Module.finrank F ↥W := by
  rw [Nat.card_congr (Module.finBasis F W).equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma natCard_partition_sub {α : Type*} [Finite α] (q p : α → Prop) :
    Nat.card { x : α // q x ∧ p x } + Nat.card { x : α // q x ∧ ¬ p x } =
      Nat.card { x : α // q x } := by
  classical
  have := Fintype.ofFinite α; simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.card_filter_add_card_filter_not]

private noncomputable def rowMem {F : Type*} [Field F] {m n : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) F) (β : F) : ℕ :=
  Nat.card { w : Fin (n + 1) → F // w 0 = β ∧ w ∈ Submodule.span F (Set.range U.row) }

private noncomputable def rowNotMem {F : Type*} [Field F] {m n : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) F) (β : F) : ℕ :=
  Nat.card { w : Fin (n + 1) → F // w 0 = β ∧ w ∉ Submodule.span F (Set.range U.row) }

private lemma rowMem_of_col_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) F) (h0 : ∀ i, U i 0 = 0) (β : F) :
    rowMem U β = if β = 0 then Fintype.card F ^ U.rank else 0 := by
  classical
  let W := Submodule.span F (Set.range U.row)
  have hz : ∀ w ∈ W, w 0 = 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨i, rfl⟩; exact h0 i
    | zero => rfl | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h₁ => simp [h₁]
  rw [rowMem]; split_ifs with hβ
  · subst hβ
    let he : { w : Fin (n + 1) → F // w 0 = 0 ∧ w ∈ W } ≃ ↥W :=
      ⟨fun w ↦ ⟨w.1, w.2.2⟩, fun w ↦ ⟨w.1, hz w.1 w.2, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr he, natCard_submodule_eq, U.rank_eq_finrank_span_row]
  · exact @Nat.card_of_isEmpty _ ⟨fun w ↦ hβ (w.2.1.symm.trans (hz w.1 w.2.2))⟩

private lemma rowMem_of_col_ne_zero {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) F) (h0 : ∃ i, U i 0 ≠ 0) (β : F) :
    rowMem U β = Fintype.card F ^ (U.rank - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := h0; let W := Submodule.span F (Set.range U.row)
  let v₀ : Fin (n + 1) → F := (U i₀ 0)⁻¹ • U.row i₀
  have hv₀ : v₀ ∈ W := W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i₀))
  have hv₀0 : v₀ 0 = 1 := by simp [v₀, inv_mul_cancel₀ hi₀]
  let φ : W →ₗ[F] F := ⟨⟨fun v ↦ v.1 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hr : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun c _ ↦ ⟨c • ⟨v₀, hv₀⟩, by simp [φ, hv₀0]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, finrank_top, Module.finrank_self, ← U.rank_eq_finrank_span_row] at hdim
  let he : { w : Fin (n + 1) → F // w 0 = β ∧ w ∈ W } ≃ LinearMap.ker φ :=
    ⟨fun w ↦ ⟨⟨w.1 - β • v₀, W.sub_mem w.2.2 (W.smul_mem β hv₀)⟩, by simp [φ, w.2.1, hv₀0]⟩,
     fun z ↦ ⟨z.1.1 + β • v₀, by have hz : z.1.1 0 = 0 := z.2; simp [hz, hv₀0],
       W.add_mem z.1.2 (W.smul_mem β hv₀)⟩,
     fun w ↦ Subtype.ext (sub_add_cancel _ _),
     fun z ↦ Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))⟩
  rw [rowMem, Nat.card_congr he, natCard_submodule_eq,
    show Module.finrank F (LinearMap.ker φ) = U.rank - 1 by omega]

private lemma rowMem_add_rowNotMem {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) F) (β : F) :
    rowMem U β + rowNotMem U β = Fintype.card F ^ n := by
  have hp := natCard_partition_sub (fun w : Fin (n + 1) → F ↦ w 0 = β)
    (fun w ↦ w ∈ Submodule.span F (Set.range U.row))
  let e : { w : Fin (n + 1) → F // w 0 = β } ≃ (Fin n → F) :=
    ⟨fun w j ↦ w.1 j.succ, fun v ↦ ⟨Fin.cons β v, rfl⟩, fun w ↦ Subtype.ext (by
      ext i; cases i using Fin.cases with | zero => exact w.2.symm | succ _ => rfl), fun _ ↦ rfl⟩
  rw [rowMem, rowNotMem, hp, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private def colZeroEquiv (F : Type*) [Zero F] (m n : ℕ) :
    { U : Matrix (Fin m) (Fin (n + 1)) F // ∀ i, U i 0 = 0 } ≃ Matrix (Fin m) (Fin n) F where
  toFun U := Matrix.of fun i j ↦ U.1 i j.succ
  invFun U' := ⟨Matrix.of fun i ↦ Fin.cons 0 (U' i), fun _ ↦ rfl⟩
  left_inv U := Subtype.ext (by ext i j; cases j using Fin.cases with
    | zero => exact (U.2 i).symm | succ _ => rfl)
  right_inv _ := rfl

private lemma card_colZero_pred_eq {F : Type*} [Field F] {m n : ℕ}
    (P : Matrix (Fin m) (Fin (n + 1)) F → Prop) (Q : Matrix (Fin m) (Fin n) F → Prop)
    (hPQ : ∀ U : { U : Matrix (Fin m) (Fin (n + 1)) F // ∀ i, U i 0 = 0 },
      P U.1 ↔ Q (colZeroEquiv F m n U)) :
    Nat.card { U : Matrix (Fin m) (Fin (n + 1)) F // P U ∧ ∀ i, U i 0 = 0 } =
      Nat.card { U' : Matrix (Fin m) (Fin n) F // Q U' } :=
  Nat.card_congr ((⟨fun U ↦ ⟨⟨U.1, U.2.2⟩, U.2.1⟩, fun U ↦ ⟨U.1.1, U.2, U.1.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    { U : Matrix (Fin m) (Fin (n + 1)) F // P U ∧ ∀ i, U i 0 = 0 } ≃
      { U : { U : Matrix (Fin m) (Fin (n + 1)) F // ∀ i, U i 0 = 0 } // P U.1 }).trans
    (Equiv.subtypeEquiv (colZeroEquiv F m n) hPQ))

private lemma card_colNeZero_rank_eq {F : Type*} [Field F] [Fintype F] (m n s : ℕ) :
    (Nat.card { U : Matrix (Fin m) (Fin (n + 1)) F // U.rank = s ∧ ¬ ∀ i, U i 0 = 0 } : ℤ) =
      (rankCount (Fintype.card F) m (n + 1) s : ℤ) - (rankCount (Fintype.card F) m n s : ℤ) := by
  have hp := natCard_partition_sub (fun U : Matrix (Fin m) (Fin (n + 1)) F ↦ U.rank = s)
    (fun U ↦ ∀ i, U i 0 = 0)
  have hz : Nat.card { U : Matrix (Fin m) (Fin (n + 1)) F // U.rank = s ∧ ∀ i, U i 0 = 0 } =
      rankCount (Fintype.card F) m n s := by
    rw [← natCard_fin_rank_eq (F := F) m n s]
    exact card_colZero_pred_eq _ _ fun U ↦ by rw [rank_tail_cols_eq_of_first_col_zero U.1 U.2]; rfl
  rw [hz, natCard_fin_rank_eq] at hp; omega

private lemma sum_filter_const_natCard {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ℕ) (c : ℕ) (hc : ∀ x, p x → f x = c) :
    ∑ x ∈ Finset.univ.filter p, f x = Nat.card { x : α // p x } * c := by
  rw [Finset.sum_congr rfl fun x hx ↦ hc x (Finset.mem_filter.mp hx).2, Finset.sum_const,
    smul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

private lemma sum_rowMem_rank_eq {F : Type*} [Field F] [Fintype F] (m n s k : ℕ) (α : F) :
    ((∑ U ∈ Finset.univ.filter fun U : Matrix (Fin m) (Fin (n + 1)) F ↦ U.rank = s,
        rowMem U (α - partialTrace k (Matrix.of fun i j ↦ U i j.succ)) : ℕ) : ℤ) =
      (partialTraceCard F m n s k α : ℤ) * (Fintype.card F : ℤ) ^ s +
        if s = 0 then 0 else ((rankCount (Fintype.card F) m (n + 1) s : ℤ) -
          (rankCount (Fintype.card F) m n s : ℤ)) * (Fintype.card F : ℤ) ^ (s - 1) := by
  classical
  let tail : Matrix (Fin m) (Fin (n + 1)) F → Matrix (Fin m) (Fin n) F :=
    fun U ↦ Matrix.of fun i j ↦ U i j.succ
  set S := Finset.univ.filter fun U : Matrix (Fin m) (Fin (n + 1)) F ↦ U.rank = s
  rw [← Finset.sum_filter_add_sum_filter_not S (fun U ↦ ∀ i, U i 0 = 0)]
  have hb : ∑ U ∈ S.filter (fun U ↦ ∀ i, U i 0 = 0), rowMem U (α - partialTrace k (tail U)) =
      partialTraceCard F m n s k α * Fintype.card F ^ s := by
    rw [Finset.sum_congr rfl (fun U hU ↦ by
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hU
        rw [rowMem_of_col_zero U hU.2, hU.1, sub_eq_zero]), ← Finset.sum_filter,
      Finset.filter_filter, Finset.filter_filter, sum_filter_const_natCard _ _ _ (fun _ _ ↦ rfl),
      partialTraceCard_def, partialTraceRankSet_def, ← card_colZero_pred_eq
        (fun U ↦ U.rank = s ∧ partialTrace k (Matrix.of fun i j ↦ U i j.succ) = α)
        (fun U' ↦ U'.rank = s ∧ partialTrace k U' = α)
        (fun U ↦ by rw [rank_tail_cols_eq_of_first_col_zero U.1 U.2]; rfl)]
    exact congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun U ↦ by simp [tail]; tauto))
  have ha : ((∑ U ∈ S.filter (fun U ↦ ¬ ∀ i, U i 0 = 0),
      rowMem U (α - partialTrace k (tail U)) : ℕ) : ℤ) =
      if s = 0 then 0 else ((rankCount (Fintype.card F) m (n + 1) s : ℤ) -
        (rankCount (Fintype.card F) m n s : ℤ)) * (Fintype.card F : ℤ) ^ (s - 1) := by
    split_ifs with hs0
    · subst hs0; rw [Finset.filter_eq_empty_iff.mpr fun U hU ↦ by
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, not_not] at hU ⊢
        intro i; simp [(rank_eq_zero_iff_eq_zero U).mp hU], Finset.sum_empty, Nat.cast_zero]
    · rw [Finset.filter_filter, sum_filter_const_natCard _ _ (Fintype.card F ^ (s - 1))
          (fun U hU ↦ by rw [not_forall] at hU; rw [rowMem_of_col_ne_zero U hU.2, hU.1]),
        Nat.cast_mul, Nat.cast_pow, card_colNeZero_rank_eq]
  rw [Nat.cast_add, hb, ha, Nat.cast_mul, Nat.cast_pow]

private lemma partialTraceCard_succ_succ_succ_aux {F : Type*} [Field F] [Fintype F]
    (m n r k : ℕ) (α : F) :
    (partialTraceCard F (m + 1) (n + 1) (r + 1) (k + 1) α : ℤ) =
      (partialTraceCard F m n (r + 1) k α : ℤ) * (Fintype.card F : ℤ) ^ (r + 1) -
        (partialTraceCard F m n r k α : ℤ) * (Fintype.card F : ℤ) ^ r +
        ((rankCount (Fintype.card F) m (n + 1) (r + 1) : ℤ) -
          (rankCount (Fintype.card F) m n (r + 1) : ℤ)) * (Fintype.card F : ℤ) ^ r +
        if r = 0 then (rankCount (Fintype.card F) m n 0 : ℤ) * (Fintype.card F : ℤ) ^ n
        else ((rankCount (Fintype.card F) m (n + 1) r : ℤ) *
            ((Fintype.card F : ℤ) ^ n - (Fintype.card F : ℤ) ^ (r - 1)) +
          (rankCount (Fintype.card F) m n r : ℤ) * (Fintype.card F : ℤ) ^ (r - 1)) := by
  classical
  let tail : Matrix (Fin m) (Fin (n + 1)) F → Matrix (Fin m) (Fin n) F :=
    fun U ↦ Matrix.of fun i j ↦ U i j.succ
  let proj : partialTraceRankSet F (m + 1) (n + 1) (r + 1) (k + 1) α ≃
      Σ U : Matrix (Fin m) (Fin (n + 1)) F, { w : Fin (n + 1) → F //
        (Matrix.of (Fin.cons w U)).rank = r + 1 ∧ w 0 + partialTrace k (tail U) = α } :=
    ⟨fun X ↦ ⟨Matrix.of fun i ↦ X.1 i.succ, ⟨X.1 0, by
        have hx : Matrix.of (Fin.cons (X.1 0) (Matrix.of fun i ↦ X.1 i.succ)) = X.1 := by
          ext i j; cases i using Fin.cases <;> rfl
        exact ⟨hx.symm ▸ X.2.1, by rw [← partialTrace_cons, hx]; exact X.2.2⟩⟩⟩,
     fun ⟨U, ⟨w, hr, htr⟩⟩ ↦ ⟨Matrix.of (Fin.cons w U), hr, by
       rw [partialTrace_cons]; exact htr⟩,
     fun X ↦ Subtype.ext (by ext i j; cases i using Fin.cases <;> rfl),
     fun ⟨_, ⟨_, _, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))⟩
  have hfiber : ∀ U : Matrix (Fin m) (Fin (n + 1)) F, Nat.card { w : Fin (n + 1) → F //
        (Matrix.of (Fin.cons w U)).rank = r + 1 ∧ w 0 + partialTrace k (tail U) = α } =
      (if U.rank = r + 1 then rowMem U (α - partialTrace k (tail U)) else 0) +
        (if U.rank = r then rowNotMem U (α - partialTrace k (tail U)) else 0) := fun U ↦ by
    have hiff : ∀ w : Fin (n + 1) → F,
        ((Matrix.of (Fin.cons w U)).rank = r + 1 ∧ w 0 + partialTrace k (tail U) = α) ↔
          ((U.rank = r + 1 ∧ w 0 = α - partialTrace k (tail U) ∧ w ∈ Submodule.span F
              (Set.range U.row)) ∨ (U.rank = r ∧ w 0 = α - partialTrace k (tail U) ∧
              w ∉ Submodule.span F (Set.range U.row))) := fun w ↦ by
      by_cases hw : w ∈ Submodule.span F (Set.range U.row)
      · rw [rank_cons_eq_of_mem hw, eq_sub_iff_add_eq]; simp [hw]
      · rw [rank_cons_eq_of_not_mem hw, eq_sub_iff_add_eq]; simp [hw]
    by_cases hr1 : U.rank = r + 1
    · rw [ite_eq_left hr1, ite_eq_right (by omega : U.rank ≠ r), add_zero, rowMem]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by simp [hiff w, hr1])
    · by_cases hr0 : U.rank = r
      · rw [ite_eq_right hr1, ite_eq_left hr0, zero_add, rowNotMem]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by simp [hiff w, hr0])
      · rw [ite_eq_right hr1, ite_eq_right hr0, add_zero]
        exact @Nat.card_of_isEmpty _ ⟨fun w ↦ by
          rcases (hiff w.1).mp w.2 with ⟨h1, _⟩ | ⟨h0, _⟩ <;> contradiction⟩
  rw [partialTraceCard_def, Nat.card_congr proj, Nat.card_sigma]
  simp_rw [hfiber, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hS1 := sum_rowMem_rank_eq (F := F) m n (r + 1) k α
  rw [ite_eq_right (by omega : r + 1 ≠ 0), Nat.add_sub_cancel] at hS1
  have hS0 : ((∑ U ∈ Finset.univ.filter fun U : Matrix (Fin m) (Fin (n + 1)) F ↦ U.rank = r,
      rowNotMem U (α - partialTrace k (tail U)) : ℕ) : ℤ) = (rankCount (Fintype.card F) m
        (n + 1) r : ℤ) * (Fintype.card F : ℤ) ^ n - ((∑ U ∈ Finset.univ.filter fun U :
          Matrix (Fin m) (Fin (n + 1)) F ↦ U.rank = r, rowMem U (α - partialTrace k (tail U)) : ℕ) :
        ℤ) := by
    have hsub : ∀ U, (rowNotMem U (α - partialTrace k (tail U)) : ℤ) =
        (Fintype.card F : ℤ) ^ n - (rowMem U (α - partialTrace k (tail U)) : ℤ) := fun U ↦ by
      have h := congrArg (Nat.cast : ℕ → ℤ) (rowMem_add_rowNotMem U (α - partialTrace k (tail U)))
      rw [Nat.cast_add, Nat.cast_pow] at h; linarith
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun U _ ↦ hsub U), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_fin_rank_eq, Nat.cast_sum]
  have hM0 := sum_rowMem_rank_eq (F := F) m n r k α
  rw [Nat.cast_add, hS1, hS0, hM0]; split_ifs with hr0
  · subst hr0; simp only [rankCount_zero_rank, Nat.cast_one]; ring
  · ring

/-- Rational simultaneous row-and-column recurrence for `Matrix.partialTraceCard`, valid for all
$m, n, r, k \in \mathbb{N}$. -/
theorem partialTraceCard_succ_succ_succ_rat {F : Type*} [Field F] [Fintype F]
    (m n r k : ℕ) (α : F) :
    (partialTraceCard F (m + 1) (n + 1) (r + 1) (k + 1) α : ℚ) =
      (partialTraceCard F m n (r + 1) k α : ℚ) * (Fintype.card F : ℚ) ^ (r + 1) -
        (partialTraceCard F m n r k α : ℚ) * (Fintype.card F : ℚ) ^ r +
        ((rankCount (Fintype.card F) m (n + 1) (r + 1) : ℚ) -
          (rankCount (Fintype.card F) m n (r + 1) : ℚ)) * (Fintype.card F : ℚ) ^ r +
        (rankCount (Fintype.card F) m (n + 1) r : ℚ) *
          ((Fintype.card F : ℚ) ^ n - (Fintype.card F : ℚ) ^ ((r : ℤ) - 1)) +
        (rankCount (Fintype.card F) m n r : ℚ) * (Fintype.card F : ℚ) ^ ((r : ℤ) - 1) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (partialTraceCard_succ_succ_succ_aux m n r k α)
  cases r with
  | zero =>
    simp only [↓reduceIte, pow_zero, rankCount_zero_rank, Nat.cast_one, one_mul, Int.cast_add,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_one] at h ⊢
    ring_nf at h ⊢; exact h
  | succ s =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow] at h ⊢
    rw [show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega, zpow_natCast]; linarith

/-- Integer simultaneous row-and-column recurrence for `Matrix.partialTraceCard` at $1 \le r$. -/
theorem partialTraceCard_succ_succ_succ {F : Type*} [Field F] [Fintype F]
    (m n : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (α : F) :
    (partialTraceCard F (m + 1) (n + 1) (r + 1) (k + 1) α : ℤ) =
      (partialTraceCard F m n (r + 1) k α : ℤ) * (Fintype.card F : ℤ) ^ (r + 1) -
        (partialTraceCard F m n r k α : ℤ) * (Fintype.card F : ℤ) ^ r +
        ((rankCount (Fintype.card F) m (n + 1) (r + 1) : ℤ) -
          (rankCount (Fintype.card F) m n (r + 1) : ℤ)) * (Fintype.card F : ℤ) ^ r +
        (rankCount (Fintype.card F) m (n + 1) r : ℤ) *
          ((Fintype.card F : ℤ) ^ n - (Fintype.card F : ℤ) ^ (r - 1)) +
        (rankCount (Fintype.card F) m n r : ℤ) * (Fintype.card F : ℤ) ^ (r - 1) := by
  have h := partialTraceCard_succ_succ_succ_aux m n r k α
  rw [ite_eq_right (by omega : r ≠ 0)] at h; linarith

/-- Simultaneous recurrence for `Matrix.traceDiff` over all $m, n, r, k \in \mathbb{N}$. -/
theorem traceDiff_succ_succ_succ {F : Type*} [Field F] [Fintype F]
    (m n r k : ℕ) :
    traceDiff F (m + 1) (n + 1) (r + 1) (k + 1) =
      traceDiff F m n (r + 1) k * (Fintype.card F : ℤ) ^ (r + 1) -
        traceDiff F m n r k * (Fintype.card F : ℤ) ^ r := by
  have h0 := partialTraceCard_succ_succ_succ_aux m n r k (0 : F)
  have h1 := partialTraceCard_succ_succ_succ_aux m n r k (1 : F)
  rw [traceDiff_def, traceDiff_def, traceDiff_def]; linarith

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : Polynomial R) (a : R) (k : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff k = a ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul]
    simp only [Polynomial.coeff_C_mul_X_pow]; split_ifs with h <;> [subst h; rw [mul_zero]]; ring

/-- Polynomial recurrence $g_{(m+1) \times (n+1), k+1}(X) = (1 - X) \, g_{m \times n, k}(|F| X)$. -/
theorem traceDiffPoly_succ_succ_succ {F : Type*} [Field F] [Fintype F]
    (m n k : ℕ) :
    traceDiffPoly F (m + 1) (n + 1) (k + 1) = (1 - Polynomial.X) *
      (traceDiffPoly F m n k).comp (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) := by
  ext r; rw [traceDiffPoly_coeff, sub_mul, one_mul, Polynomial.coeff_sub, coeff_comp_C_mul_X]
  cases r with
  | zero => simp [traceDiffPoly_coeff, traceDiff_zero_rank]
  | succ s => rw [Polynomial.coeff_X_mul, coeff_comp_C_mul_X, traceDiffPoly_coeff,
      traceDiffPoly_coeff, traceDiff_succ_succ_succ]; ring

/-- Main generating-function theorem: $g_{m \times n, k}(X) =
(X; |F|)_k \, A_{(m - k) \times (n - k)}(|F|^k X)$ when $k \le m, n$. -/
theorem traceDiffPoly_eq {F : Type*} [Field F] [Fintype F]
    {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiffPoly F m n k = qPochhammerPoly (Fintype.card F : ℤ) k *
      (rankPoly (Fintype.card F) (m - k) (n - k)).comp
        (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X) := by
  induction k generalizing m n with
  | zero => simp [traceDiffPoly_zero_k]
  | succ k ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkm' : k ≤ m' := by omega
    have hkn' : k ≤ n' := by omega
    rw [traceDiffPoly_succ_succ_succ, ih hkm' hkn', Polynomial.mul_comp]
    have hpoch : (1 - Polynomial.X) * (qPochhammerPoly (Fintype.card F : ℤ) k).comp
          (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) =
        qPochhammerPoly (Fintype.card F : ℤ) (k + 1) := by
      rw [qPochhammerPoly_def, qPochhammerPoly_def, Polynomial.prod_comp,
        Finset.prod_range_succ' _ k, mul_comm, pow_zero, Polynomial.C_1, one_mul]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← pow_succ]
    have hcomp : ((rankPoly (Fintype.card F) (m' - k) (n' - k)).comp
            (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X)).comp
          (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) =
        (rankPoly (Fintype.card F) (m' + 1 - (k + 1)) (n' + 1 - (k + 1))).comp
          (Polynomial.C ((Fintype.card F : ℤ) ^ (k + 1)) * Polynomial.X) := by
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, Polynomial.comp_assoc,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
        ← Polynomial.C_mul, ← pow_succ]
    rw [← mul_assoc, hpoch, hcomp]

/-- Main formula: `traceDiff F m n r k = traceDiffFormula |F| m n r k` when $k \le m, n$. -/
theorem traceDiff_eq_traceDiffFormula {F : Type*} [Field F] [Fintype F]
    {m n r k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiff F m n r k = traceDiffFormula (Fintype.card F) m n r k := by
  rw [← traceDiffPoly_coeff, traceDiffPoly_eq hkm hkn, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (qPochhammerPoly (Fintype.card F : ℤ) k).coeff i *
        ((rankPoly (Fintype.card F) (m - k) (n - k)).comp
          (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X)).coeff j),
    traceDiffFormula_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [qPochhammerPoly_coeff, coeff_comp_C_mul_X, rankPoly_coeff, ← pow_mul]; ring

/-- Restricted signed-sum formula for `Matrix.traceDiff` over
$[k + r - \min(m, n), \min(r, k)]$ when $k \le m, n$. -/
theorem traceDiff_eq_sum_Icc {F : Type*} [Field F] [Fintype F]
    {m n r k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiff F m n r k = ∑ i ∈ Finset.Icc (k + r - min m n) (min r k),
      (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ (i.choose 2 + k * (r - i)) *
        qBinom (Fintype.card F : ℤ) k i *
        (rankCount (Fintype.card F) (m - k) (n - k) (r - i) : ℤ) := by
  rw [traceDiff_eq_traceDiffFormula hkm hkn, traceDiffFormula_eq_sum_Icc (le_min hkm hkn)]

/-- Restricted-range signed-sum formula for `Matrix.traceDiff` when $k \le m \le n$. -/
theorem traceDiff_eq_sum_Icc_of_le {F : Type*} [Field F] [Fintype F]
    {m n r k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    traceDiff F m n r k = ∑ i ∈ Finset.Icc (k + r - m) (min r k),
      (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ (i.choose 2 + k * (r - i)) *
        qBinom (Fintype.card F : ℤ) k i *
        (rankCount (Fintype.card F) (m - k) (n - k) (r - i) : ℤ) := by
  rw [traceDiff_eq_traceDiffFormula hkm (hkm.trans hmn), traceDiffFormula_eq_sum_Icc_of_le hkm hmn]

/-- Specialization at $m = k \le n$: `traceDiff F k n r k` equals
$(-1)^r |F|^{\binom{r}{2}} \binom{k}{r}_{|F|}$. -/
theorem traceDiff_left_eq {F : Type*} [Field F] [Fintype F] {n r k : ℕ} (hkn : k ≤ n) :
    traceDiff F k n r k =
      (-1 : ℤ) ^ r * (Fintype.card F : ℤ) ^ (r.choose 2) * qBinom (Fintype.card F : ℤ) k r := by
  rw [traceDiff_eq_traceDiffFormula le_rfl hkn, traceDiffFormula_left_eq]

/-- Square specialization ($m = n = k$): `traceDiff F k k r k` equals
$(-1)^r |F|^{\binom{r}{2}} \binom{k}{r}_{|F|}$. -/
theorem traceDiff_sq_self {F : Type*} [Field F] [Fintype F] (k r : ℕ) :
    traceDiff F k k r k =
      (-1 : ℤ) ^ r * (Fintype.card F : ℤ) ^ (r.choose 2) * qBinom (Fintype.card F : ℤ) k r :=
  traceDiff_left_eq le_rfl

/-- Square full-trace generating polynomial ($m = n = k$): $g_{k \times k, k}(X) = (X; |F|)_k$. -/
theorem traceDiffPoly_sq_self {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    traceDiffPoly F k k k = qPochhammerPoly (Fintype.card F : ℤ) k := by
  rw [traceDiffPoly_eq le_rfl le_rfl, Nat.sub_self, rankPoly_zero_left,
    Polynomial.one_comp, mul_one]

/-- Concrete witness over $\mathbb{F}_2$: $g_{2 \times 2, 1, 1} = 1$. -/
theorem traceDiff_two_two_one_zmod_two : traceDiff (ZMod 2) 2 2 1 1 = 1 := by
  rw [traceDiff_eq_traceDiffFormula (by omega) (by omega), ZMod.card]; decide

/-- Concrete witness over $\mathbb{F}_2$: $f^0_{2 \times 2, 1, 1} = 5$ and
$f^1_{2 \times 2, 1, 1} = 4$. -/
theorem partialTraceCard_two_two_one_zero_zmod_two :
    partialTraceCard (ZMod 2) 2 2 1 1 0 = 5 ∧ partialTraceCard (ZMod 2) 2 2 1 1 1 = 4 := by
  have h1 := partialTraceCard_one_mul_card (F := ZMod 2) 2 2 1 1
  have h0 := partialTraceCard_zero_mul_card (F := ZMod 2) 2 2 1 1
  rw [traceDiff_two_two_one_zmod_two, ZMod.card] at h1 h0
  have hr : rankCount 2 2 2 1 = 9 := by decide
  rw [hr] at h1 h0; omega

end SimultaneousStepAndMainFormula

end Papers.arxiv_2407_14273
