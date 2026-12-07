module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.EvolutionBound
public import Papers.arxiv_2401_08550.SparseEmbeddings.IsingChain
public import Papers.arxiv_2401_08550.SparseEmbeddings.Band
public import Papers.arxiv_2401_08550.SparseEmbeddings.Antiferro
public import Papers.arxiv_2401_08550.SparseEmbeddings.Circulant
public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantAntiferro
public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantShift
public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantBanded
public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantAntiferroBanded
public import Papers.arxiv_2401_08550.SparseEmbeddings.OneHot
public import Papers.arxiv_2401_08550.SparseEmbeddings.PenaltyShift
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Sparse Matrix Hamiltonian Embeddings (`sec:sparse-ham`, `append:sparse_matrix`)

Umbrella module and top-level synthesis for the six sparse-matrix Hamiltonian embedding schemes of
`arXiv:2401.08550v2`: defines band, banded-circulant, and `s`-sparse matrices (`main.tex:377-381`,
`appendix.tex:319`), proves `IsBandMatrix.isSparse` and `IsBandedCirculant.isSparse`, establishes
full `IsEmbeddingWith` and Pauli-locality bounds for Propositions 12-16 and `tab:sparse-embedding`,
and verifies all four rows of the 5-node chain-graph Laplacian embedding table (`eqn:5-node-chain`,
`tab:embedding_tridiagonal`).

## Main declarations

- `Papers.«arxiv-2401.08550».IsBandMatrix`, `IsBandedCirculant`, `IsSparse`,
  `IsBandMatrix.isSparse`, `IsBandedCirculant.isSparse`, `isBandedCirculant_cycleGraph`.
- `Papers.«arxiv-2401.08550».unary_isEmbeddingWith`, `unary_embedding`,
  `antiferro_isEmbeddingWith`, `antiferro_embedding`,
  `circUnary_isEmbeddingWith`, `circUnary_embedding`,
  `circUnaryBanded_isEmbeddingWith`, `circUnaryBanded_embedding(_real)`,
  `circAntiferro_isEmbeddingWith`, `circAntiferro_embedding`,
  `circAntiferroBanded_isEmbeddingWith`, `circAntiferroBanded_embedding(_real)`,
  `oneHot_isEmbeddingWith`, `oneHot_embedding`,
  `oneHotPenFree_embedding_pauliWeight`, `sparseEmbeddings_table_summary` (`tab:sparse-embedding`).
- `Papers.«arxiv-2401.08550».chain5Laplacian`, `unary_fiveNodeChain_exact`,
  `unary_fiveNodeChain_table_shifted`, `antiferro_fiveNodeChain`, `oneHot_fiveNodeChain`,
  `oneHotPenFree_fiveNodeChain`, `oneHotPenFree_fiveNodeChain_unscaled_erratum`
  (`tab:embedding_tridiagonal`).

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `main.tex:374-414` (`\label{sec:sparse-ham}`, `\label{tab:sparse-embedding}`),
  `appendix.tex:377-827`: sparse matrix classes and full six-scheme embedding theorems.
- `main.tex:415-450` (`\label{eqn:5-node-chain}`, `\label{tab:embedding_tridiagonal}`) and
  `appendix.tex:903`: 5-node chain-graph Laplacian embeddings.

## Formalization notes

1. In `main.tex:439` (`tab:embedding_tridiagonal`, Unary row), the displayed `Q` omits the `-I`
   constant term present in `appendix.tex:380, 903` and thus embeds `chain5Laplacian + 1` rather
   than `chain5Laplacian` (`unary_fiveNodeChain_table_shifted` vs. `unary_fiveNodeChain_exact`).
2. In `main.tex:445` (`tab:embedding_tridiagonal`, Penalty-free one-hot row), the `1/2` factor
   from `appendix.tex:807` is omitted before `∑ (X_{j+1} X_j + Y_{j+1} Y_j)`, yielding
   `chain5Laplacian + adjMatrix (pathGraph 5)` (`oneHotPenFree_fiveNodeChain_unscaled_erratum`);
   the repaired operator with `1/2` gives an exact `(5, 0, 0)`-embedding
   (`oneHotPenFree_fiveNodeChain`).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Band, Banded Circulant, and `s`-Sparse Matrices (`main.tex:377-381`) -/

/-- An `n × n` matrix `A` is a band matrix of bandwidth `d` (`main.tex:378`, `appendix.tex:319`)
if `A i j = 0` whenever `|i - j| > d`. -/
@[expose] def IsBandMatrix {n : ℕ} (d : ℕ) (A : TargetOp (Fin n)) : Prop :=
  ∀ i j : Fin n, d < Int.natAbs ((i : ℤ) - j) → A i j = 0

theorem isBandMatrix_def {n d : ℕ} (A : TargetOp (Fin n)) :
    IsBandMatrix d A ↔ ∀ i j : Fin n, d < Int.natAbs ((i : ℤ) - j) → A i j = 0 :=
  Iff.rfl

/-- An `n × n` matrix `A` is a banded circulant matrix of bandwidth `d` (`main.tex:379`) if row 0
vanishes on `d < j < n - d` and every row is the preceding row cyclically shifted right by 1. -/
@[expose] def IsBandedCirculant {n : ℕ} (d : ℕ) (A : TargetOp (Fin n)) : Prop :=
  (∀ j : Fin n, d < j.1 → j.1 < n - d → A ⟨0, Nat.zero_lt_of_lt j.2⟩ j = 0) ∧
    (∀ i j : Fin n,
      A i j = A ⟨0, Nat.zero_lt_of_lt i.2⟩
        ⟨(j.1 + (n - i.1)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

theorem isBandedCirculant_def {n d : ℕ} (A : TargetOp (Fin n)) :
    IsBandedCirculant d A ↔
      (∀ j : Fin n, d < j.1 → j.1 < n - d → A ⟨0, Nat.zero_lt_of_lt j.2⟩ j = 0) ∧
        (∀ i j : Fin n, A i j = A ⟨0, Nat.zero_lt_of_lt i.2⟩
          ⟨(j.1 + (n - i.1)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) :=
  Iff.rfl

/-- Cyclic shift invariance along rows of a banded circulant matrix. -/
theorem IsBandedCirculant.step {n d : ℕ} {A : TargetOp (Fin n)} (h : IsBandedCirculant d A)
    (i j : Fin n) :
    A ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
      ⟨(j.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ = A i j := by
  have hi := i.2; have hj := j.2
  rw [h.2 ⟨(i.1 + 1) % n, _⟩ ⟨(j.1 + 1) % n, _⟩, h.2 i j]
  congr 1; ext; dsimp only
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have h1 : ((j.1 + 1) % n + (n - (i.1 + 1) % n)) % n = (j.1 + (n - i.1)) % n := by
    by_cases hi1 : i.1 + 1 < n <;> by_cases hj1 : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1]
      rw [show j.1 + 1 + (n - (i.1 + 1)) = j.1 + (n - i.1) by omega]
    · rw [Nat.mod_eq_of_lt hi1, show j.1 + 1 = n by omega, Nat.mod_self, zero_add]
      rw [show n - (i.1 + 1) = n - 1 - i.1 by omega,
        Nat.mod_eq_of_lt (by omega : n - 1 - i.1 < n),
        show j.1 + (n - i.1) = n + (n - 1 - i.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : n - 1 - i.1 < n)]
    · rw [show i.1 + 1 = n by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_eq_of_lt hj1]
      rw [show n - i.1 = 1 by omega, show (j.1 + 1) + n = n + (j.1 + 1) by omega,
        Nat.add_mod_left]
    · rw [show i.1 + 1 = n by omega, show j.1 + 1 = n by omega, Nat.mod_self,
        Nat.sub_zero, zero_add, Nat.mod_self,
        show n - i.1 = 1 by omega, show j.1 = n - 1 by omega,
        show n - 1 + 1 = n by omega, Nat.mod_self]
  exact h1

/-- An `n × n` matrix `A` is `s`-sparse (`main.tex:380`) if each row and each column contains at
most `s` nonzero entries. -/
@[expose] def IsSparse {n : ℕ} (s : ℕ) (A : TargetOp (Fin n)) : Prop :=
  (∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card ≤ s) ∧
  (∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card ≤ s)

theorem isSparse_def {n s : ℕ} (A : TargetOp (Fin n)) :
    IsSparse s A ↔
      (∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card ≤ s) ∧
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card ≤ s) :=
  Iff.rfl

/-- Every band matrix of bandwidth `d` is `(2 * d + 1)`-sparse (`appendix.tex:319`). -/
theorem IsBandMatrix.isSparse {n d : ℕ} {A : TargetOp (Fin n)} (h : IsBandMatrix d A) :
    IsSparse (2 * d + 1) A := by
  have hbound : ∀ (center : Fin n) (S : Finset (Fin n)),
      (∀ x ∈ S, Int.natAbs ((center : ℤ) - x) ≤ d) → S.card ≤ 2 * d + 1 := fun center S hS ↦ by
    let φ : Fin n → ℕ := fun x ↦ Int.toNat ((x : ℤ) - center + d)
    calc S.card = (S.image φ).card := (Finset.card_image_of_injOn fun x hx y hy heq ↦ by
          have hx' := hS x hx; have hy' := hS y hy
          have hx0 : 0 ≤ (x : ℤ) - center + d := by omega
          have hy0 : 0 ≤ (y : ℤ) - center + d := by omega
          have heq' : (φ x : ℤ) = (φ y : ℤ) := congrArg Nat.cast heq
          dsimp [φ] at heq'
          rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] at heq'
          exact Fin.ext (by omega)).symm
      _ ≤ (Finset.range (2 * d + 1)).card := Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          have hx' := hS x hx
          exact Finset.mem_range.mpr (by dsimp [φ]; omega)
      _ = 2 * d + 1 := Finset.card_range _
  refine ⟨fun i ↦ hbound i _ fun j hj ↦ ?_, fun j ↦ hbound j _ fun i hi ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hgt; exact hj (h i j (by omega))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hgt
    exact hi (h i j (by rw [show (i : ℤ) - j = -((j : ℤ) - i) by ring, Int.natAbs_neg]; omega))

/-- Every banded circulant matrix of bandwidth `d` is `(2 * d + 1)`-sparse. -/
theorem IsBandedCirculant.isSparse {n d : ℕ} {A : TargetOp (Fin n)} (h : IsBandedCirculant d A) :
    IsSparse (2 * d + 1) A := by
  have hcount : ∀ (S : Finset (Fin n)) (offset : Fin n → ℕ),
      Function.Injective offset →
      (∀ x ∈ S, offset x < n ∧ (offset x ≤ d ∨ n - d ≤ offset x)) →
      S.card ≤ 2 * d + 1 := fun S offset hinj hmem ↦ by
    let φ : Fin n → ℕ := fun x ↦ if offset x ≤ d then offset x else d + (n - offset x)
    calc S.card = (S.image φ).card := (Finset.card_image_of_injOn fun x hx y hy heq ↦ by
          have hxm := hmem x hx; have hym := hmem y hy
          apply hinj
          dsimp [φ] at heq
          by_cases hx1 : offset x ≤ d <;> by_cases hy1 : offset y ≤ d <;>
            simp only [hx1, hy1, ↓reduceIte] at heq <;> omega).symm
      _ ≤ (Finset.range (2 * d + 1)).card := Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          have hxm := hmem x hx
          dsimp [φ]; split_ifs <;> exact Finset.mem_range.mpr (by omega)
      _ = 2 * d + 1 := Finset.card_range _
  refine ⟨fun i ↦ hcount _ (fun j ↦ (j.1 + (n - i.1)) % n) ?_ fun j hj ↦ ?_,
      fun j ↦ hcount _ (fun i ↦ (j.1 + (n - i.1)) % n) ?_ fun i hi ↦ ?_⟩
  · intro j₁ j₂ heq
    dsimp only at heq
    have h1 := j₁.2; have h2 := j₂.2; have hi := i.2
    by_cases hlt1 : j₁.1 + (n - i.1) < n <;> by_cases hlt2 : j₂.1 + (n - i.1) < n
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j₂.1 + (n - i.1) - n < n)] at heq
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j₁.1 + (n - i.1) - n < n),
        Nat.mod_eq_of_lt hlt2] at heq
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j₁.1 + (n - i.1) - n < n),
        Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j₂.1 + (n - i.1) - n < n)] at heq
      exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hn : 0 < n := Nat.zero_lt_of_lt i.2
    have hr := Nat.mod_lt (j.1 + (n - i.1)) hn
    refine ⟨hr, ?_⟩
    by_contra hnot; push Not at hnot
    exact hj ((h.2 i j).trans (h.1 ⟨(j.1 + (n - i.1)) % n, hr⟩ hnot.1 hnot.2))
  · intro i₁ i₂ heq
    dsimp only at heq
    have h1 := i₁.2; have h2 := i₂.2; have hj := j.2
    by_cases hlt1 : j.1 + (n - i₁.1) < n <;> by_cases hlt2 : j.1 + (n - i₂.1) < n
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j.1 + (n - i₂.1) - n < n)] at heq
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j.1 + (n - i₁.1) - n < n),
        Nat.mod_eq_of_lt hlt2] at heq
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j.1 + (n - i₁.1) - n < n),
        Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : j.1 + (n - i₂.1) - n < n)] at heq
      exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hn : 0 < n := Nat.zero_lt_of_lt i.2
    have hr := Nat.mod_lt (j.1 + (n - i.1)) hn
    refine ⟨hr, ?_⟩
    by_contra hnot; push Not at hnot
    exact hi ((h.2 i j).trans (h.1 ⟨(j.1 + (n - i.1)) % n, hr⟩ hnot.1 hnot.2))

/-- The adjacency matrix of `cycleGraph (2 * m)` (`m ≥ 2`) is banded circulant of bandwidth `1`. -/
theorem isBandedCirculant_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    IsBandedCirculant 1 ((SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ) := by
  refine ⟨fun j h1 h2 ↦ ?_, fun i j ↦ ?_⟩
  · simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.cycleGraph_adj']
    have h01 : (j - ⟨0, Nat.zero_lt_of_lt j.2⟩ : Fin (2 * m)).val = j.1 := by
      rw [Fin.val_sub, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    have h10 : (⟨0, Nat.zero_lt_of_lt j.2⟩ - j : Fin (2 * m)).val = 2 * m - j.1 := by
      rw [Fin.val_sub, add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [h01, h10]
    simp [show j.1 ≠ 1 by omega, show 2 * m - j.1 ≠ 1 by omega]
  · simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.cycleGraph_adj']
    have hi := i.2; have hj := j.2
    have hsub1 : (j - i : Fin (2 * m)).val =
        ((⟨(j.1 + (2 * m - i.1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) -
          ⟨0, by omega⟩).val := by
      rw [Fin.val_sub, Fin.val_sub, Nat.sub_zero]
      dsimp only
      rw [Nat.add_mod_left, Nat.mod_mod, add_comm (2 * m - i.1) j.1]
    have hsub2 : (i - j : Fin (2 * m)).val =
        (⟨0, by omega⟩ -
          (⟨(j.1 + (2 * m - i.1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))).val := by
      rw [Fin.val_sub, Fin.val_sub, add_zero]
      dsimp only
      by_cases hij : i.1 ≤ j.1
      · have hmod : (j.1 + (2 * m - i.1)) % (2 * m) = j.1 - i.1 := by
          rw [show j.1 + (2 * m - i.1) = 2 * m + (j.1 - i.1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        by_cases heq : i.1 = j.1
        · rw [heq, Nat.sub_self, Nat.sub_zero, Nat.mod_self,
            show 2 * m - j.1 + j.1 = 2 * m by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * m - (j.1 - i.1) < 2 * m),
            show 2 * m - j.1 + i.1 = 2 * m - (j.1 - i.1) by omega,
            Nat.mod_eq_of_lt (by omega : 2 * m - (j.1 - i.1) < 2 * m)]
      · have hmod : (j.1 + (2 * m - i.1)) % (2 * m) = j.1 + (2 * m - i.1) :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod, show 2 * m - (j.1 + (2 * m - i.1)) = i.1 - j.1 by omega,
          Nat.mod_eq_of_lt (by omega : i.1 - j.1 < 2 * m),
          show 2 * m - j.1 + i.1 = 2 * m + (i.1 - j.1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : i.1 - j.1 < 2 * m)]
    rw [hsub1, hsub2]

/-! ### 2. Locality & Compression Summary (`tab:sparse-embedding`, `main.tex:387-408`) -/

/-- Row 1 of `tab:sparse-embedding`: Unary embedding of a Hermitian band matrix of bandwidth `d`.
-/
theorem unary_embedding_pauliWeight {n d : ℕ} (g : ℝ) {A : TargetOp (Fin n)} (hA : A.IsHermitian)
    (hband : IsBandMatrix d A) :
    (unaryIsometry n)ᴴ * unaryQ A * unaryIsometry n = A ∧
    HasMaxPauliWeight (max d 1) (unaryQ A) ∧
    HasMaxPauliWeight (max d 2) ((g : ℂ) • unaryHpen n + unaryQ A) :=
  ⟨unaryQ_compress_eq hA, hasMaxPauliWeight_unaryQ_of_bound hband,
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_unaryHpen n)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_unaryQ_of_bound hband))⟩

/-- Row 2 of `tab:sparse-embedding`: Antiferromagnetic embedding of a Hermitian band matrix. -/
theorem antiferro_embedding_pauliWeight {n d : ℕ} (g : ℝ) {A : TargetOp (Fin n)}
    (hA : A.IsHermitian) (hband : IsBandMatrix d A) :
    (antiferroIsometry n)ᴴ * antiferroQ A * antiferroIsometry n = A ∧
    HasMaxPauliWeight (max d 1) (antiferroQ A) ∧
    HasMaxPauliWeight (max d 2) ((g : ℂ) • antiferroHpen n + antiferroQ A) :=
  ⟨antiferroQ_compress_eq hA, hasMaxPauliWeight_antiferroQ_of_bound hband,
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_antiferroHpen n)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_antiferroQ_of_bound hband))⟩

/-- Row 3 of `tab:sparse-embedding` (real symmetric): Circulant unary embedding of bandwidth `d`. -/
theorem circUnary_embedding_pauliWeight_real {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian) (hbc : IsBandedCirculant d A)
    (hreal : ∀ i j : Fin (2 * m), (A i j).im = 0) :
    (circUnaryIsometry m)ᴴ * circUnaryBandedQ d A * circUnaryIsometry m = A ∧
    HasMaxPauliWeight (max d 2) ((g : ℂ) • circUnaryHpen m + circUnaryBandedQ d A) :=
  ⟨circUnaryBandedQ_compress_eq hm hA hbc.1 hbc.2,
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryHpen m)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryBandedQ_real hm hreal))⟩

/-- Row 3 of `tab:sparse-embedding` (complex Hermitian): Circulant unary embedding. -/
theorem circUnary_embedding_pauliWeight {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    (circUnaryIsometry m)ᴴ * circUnaryBandedQ d A * circUnaryIsometry m = A ∧
    HasMaxPauliWeight (max (d + 1) 2) ((g : ℂ) • circUnaryHpen m + circUnaryBandedQ d A) :=
  ⟨circUnaryBandedQ_compress_eq hm hA hbc.1 hbc.2,
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryHpen m)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryBandedQ hm A))⟩

/-- Row 4 of `tab:sparse-embedding` (real symmetric): Circulant antiferromagnetic embedding. -/
theorem circAntiferro_embedding_pauliWeight_real {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian) (hbc : IsBandedCirculant d A)
    (hreal : ∀ i j : Fin (2 * m), (A i j).im = 0) :
    (circAntiferroIsometry m)ᴴ * circAntiferroBandedQ d A * circAntiferroIsometry m = A ∧
    HasMaxPauliWeight (max d 2) ((g : ℂ) • circAntiferroHpen m + circAntiferroBandedQ d A) :=
  ⟨circAntiferroBandedQ_compress_eq hm hA hbc.1 hbc.2,
    hasMaxPauliWeight_circAntiferroBanded_ham hm g hreal⟩

/-- Row 4 of `tab:sparse-embedding` (complex Hermitian): Circulant antiferromagnetic embedding. -/
theorem circAntiferro_embedding_pauliWeight {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    (circAntiferroIsometry m)ᴴ * circAntiferroBandedQ d A * circAntiferroIsometry m = A ∧
    HasMaxPauliWeight (max (d + 1) 2)
      ((g : ℂ) • circAntiferroHpen m + circAntiferroBandedQ d A) :=
  ⟨circAntiferroBandedQ_compress_eq hm hA hbc.1 hbc.2,
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circAntiferroHpen m)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circAntiferroBandedQ hm A))⟩

/-- Row 5 of `tab:sparse-embedding`: One-hot embedding with penalty (`HasMaxPauliWeight 2`). -/
theorem oneHot_embedding_pauliWeight {n : ℕ} (g : ℝ) {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    (oneHotIsometry n)ᴴ * oneHotQ A * oneHotIsometry n = A ∧
    HasMaxPauliWeight 2 ((g : ℂ) • oneHotHpenGround n + oneHotQ A) ∧
    HasMaxPauliWeight 2 ((g : ℂ) • oneHotHpenSumZ n + oneHotQ A) :=
  ⟨oneHotQ_compress_eq hA,
    hasMaxPauliWeight_add (hasMaxPauliWeight_smul g (hasMaxPauliWeight_oneHotHpenGround n))
      (hasMaxPauliWeight_oneHotQ A),
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_oneHotHpenSumZ n)))
      (hasMaxPauliWeight_oneHotQ A)⟩

/-- Row 6 of `tab:sparse-embedding`: Penalty-free one-hot embedding (`HasMaxPauliWeight 2`). -/
theorem oneHotPenFree_embedding_pauliWeight {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    IsEmbeddingWith n 0 0 (oneHotPenFreeH A) A (oneHotIsometry n) 1 ∧
    HasMaxPauliWeight 2 (oneHotPenFreeH A) :=
  ⟨oneHotPenFreeH_isEmbeddingWith hA, hasMaxPauliWeight_oneHotPenFreeH A⟩

/-- Exact `(0, 0, 0)` unary embedding at `n = 1` (`appendix.tex:377-387`). -/
theorem unary_one_isEmbeddingWith (g : ℝ) {A : TargetOp (Fin 1)} (hA : A.IsHermitian) :
    IsEmbeddingWith 0 0 0 ((g : ℂ) • unaryHpenShift 1 + unaryQ A) A (unaryIsometry 1) 1 ∧
    IsEmbeddingWith 0 0 0 ((g : ℂ) • unaryHpen 1 + unaryQ A) A (unaryIsometry 1) 1 := by
  have hQ : IsEmbeddingWith 0 0 0 (unaryQ A) A (unaryIsometry 1) 1 := by
    rw [unaryIsometry_def]
    exact isEmbeddingWith_of_basisLift_card_eq (q := 0) (unaryCode_injective 1) (by simp)
      (by simpa [unaryIsometry_def] using unaryQ_compress_eq hA)
  refine ⟨?_, ?_⟩
  · simpa [unaryHpenShift_def] using hQ
  · simpa [unaryHpen_def] using hQ

/-- Proposition 12 (`appendix.tex:377-387`): for any Hermitian `A` (`n ≥ 2`),
`g • unaryHpenShift n + unaryQ A` is an asymptotic `O(1/g)` embedding of `A`. -/
theorem unary_isEmbeddingWith {n : ℕ} (hn : 2 ≤ n) {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    let V := unaryIsometry n; let Hpen := unaryHpenShift n; let Q := unaryQ A
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ); let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / 4
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / 4; let C₂ := 10 * ‖R‖ / 4
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ η ε U, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
      IsEmbeddingWith (n - 1) η ε ((g : ℂ) • Hpen + Q) A V U := by
  obtain ⟨h1, h2, h3⟩ := unaryHpenShift_data hn
  exact perturbative_embedding_asymptotic_with (isIsometry_unaryIsometry n)
    (isHermitian_unaryQ A) h1 h2 (unaryQ_compress_eq hA) (by norm_num) h3

/-- Full Proposition 12 (`appendix.tex:377-387`): `IsEmbeddingWith` and `HasMaxPauliWeight` for
every Hermitian band matrix `A` of bandwidth `d` and all `n : ℕ`. -/
theorem unary_embedding {n d : ℕ} (g : ℝ) {A : TargetOp (Fin n)} (hA : A.IsHermitian)
    (hband : IsBandMatrix d A) :
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - unaryIsometry n * (unaryIsometry n)ᴴ) * unaryQ A *
          (unaryIsometry n * (unaryIsometry n)ᴴ)‖ / g' ∧
        IsEmbeddingWith (n - 1) η ε ((g' : ℂ) • unaryHpenShift n + unaryQ A) A
          (unaryIsometry n) U) ∧
    HasMaxPauliWeight (max d 1) (unaryQ A) ∧
    HasMaxPauliWeight (max d 2) ((g : ℂ) • unaryHpenShift n + unaryQ A) := by
  have hp : HasMaxPauliWeight (max d 2) ((g : ℂ) • unaryHpenShift n + unaryQ A) :=
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_unaryHpenShift n)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_unaryQ_of_bound hband))
  refine ⟨?_, hasMaxPauliWeight_unaryQ_of_bound hband, hp⟩
  by_cases hn2 : 2 ≤ n
  · obtain ⟨h1, h2, h3, h4⟩ := unary_isEmbeddingWith hn2 hA
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · by_cases hn1 : n = 1
    · subst hn1
      exact pert_asymp_of_exact_zero_pen (by simp [unaryHpenShift_def])
        (by simpa using (unary_one_isEmbeddingWith 0 hA).1)
    · have hn0 : n = 0 := by omega
      subst hn0
      refine pert_asymp_of_exact_zero_pen (by simp [unaryHpenShift_def]) ?_
      rw [unaryIsometry_def]
      exact isEmbeddingWith_of_basisLift_empty (unaryCode 0) (unaryQ A) A

/-- Exact `(0, 0, 0)` antiferromagnetic embedding at `n = 1` (`appendix.tex:457-471`). -/
theorem antiferro_one_isEmbeddingWith (g : ℝ) {A : TargetOp (Fin 1)} (hA : A.IsHermitian) :
    IsEmbeddingWith 0 0 0 ((g : ℂ) • antiferroHpenShift 1 + antiferroQ A) A
      (antiferroIsometry 1) 1 ∧
    IsEmbeddingWith 0 0 0 ((g : ℂ) • antiferroHpen 1 + antiferroQ A) A
      (antiferroIsometry 1) 1 := by
  have hQ : IsEmbeddingWith 0 0 0 (antiferroQ A) A (antiferroIsometry 1) 1 := by
    rw [antiferroIsometry_def]
    exact isEmbeddingWith_of_basisLift_card_eq (q := 0) (antiferroCode_injective 1) (by simp)
      (by simpa [antiferroIsometry_def] using antiferroQ_compress_eq hA)
  refine ⟨?_, ?_⟩
  · simpa [antiferroHpenShift_def] using hQ
  · simpa [antiferroHpen_def] using hQ

/-- Proposition 13 (`appendix.tex:457-471`): for any Hermitian `A` (`n ≥ 2`),
`g • antiferroHpenShift n + antiferroQ A` is an asymptotic `O(1/g)` embedding of `A`. -/
theorem antiferro_isEmbeddingWith {n : ℕ} (hn : 2 ≤ n) {A : TargetOp (Fin n)}
    (hA : A.IsHermitian) :
    let V := antiferroIsometry n; let Hpen := antiferroHpenShift n; let Q := antiferroQ A
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ); let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / 4
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / 4; let C₂ := 10 * ‖R‖ / 4
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ η ε U, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
      IsEmbeddingWith (n - 1) η ε ((g : ℂ) • Hpen + Q) A V U := by
  obtain ⟨h1, h2, h3⟩ := antiferroHpenShift_data hn
  exact perturbative_embedding_asymptotic_with (isIsometry_antiferroIsometry n)
    (isHermitian_antiferroQ A) h1 h2 (antiferroQ_compress_eq hA) (by norm_num) h3

/-- Full Proposition 13 (`appendix.tex:457-471`): `IsEmbeddingWith` and `HasMaxPauliWeight` for
every Hermitian band matrix `A` of bandwidth `d` and all `n : ℕ`. -/
theorem antiferro_embedding {n d : ℕ} (g : ℝ) {A : TargetOp (Fin n)} (hA : A.IsHermitian)
    (hband : IsBandMatrix d A) :
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - antiferroIsometry n * (antiferroIsometry n)ᴴ) * antiferroQ A *
          (antiferroIsometry n * (antiferroIsometry n)ᴴ)‖ / g' ∧
        IsEmbeddingWith (n - 1) η ε ((g' : ℂ) • antiferroHpenShift n + antiferroQ A) A
          (antiferroIsometry n) U) ∧
    HasMaxPauliWeight (max d 1) (antiferroQ A) ∧
    HasMaxPauliWeight (max d 2) ((g : ℂ) • antiferroHpenShift n + antiferroQ A) := by
  have hp : HasMaxPauliWeight (max d 2) ((g : ℂ) • antiferroHpenShift n + antiferroQ A) :=
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_antiferroHpenShift n)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_antiferroQ_of_bound hband))
  refine ⟨?_, hasMaxPauliWeight_antiferroQ_of_bound hband, hp⟩
  by_cases hn2 : 2 ≤ n
  · obtain ⟨h1, h2, h3, h4⟩ := antiferro_isEmbeddingWith hn2 hA
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · by_cases hn1 : n = 1
    · subst hn1
      exact pert_asymp_of_exact_zero_pen (by simp [antiferroHpenShift_def])
        (by simpa using (antiferro_one_isEmbeddingWith 0 hA).1)
    · have hn0 : n = 0 := by omega
      subst hn0
      refine pert_asymp_of_exact_zero_pen (by simp [antiferroHpenShift_def]) ?_
      rw [antiferroIsometry_def]
      exact isEmbeddingWith_of_basisLift_empty (antiferroCode 0) (antiferroQ A) A

/-- Exact `(2, 0, 0)` circulant unary cycle embedding at `m = 2` (`n = 4`). -/
theorem circUnary_two_isEmbeddingWith (g : ℝ) :
    let C := (SimpleGraph.cycleGraph (2 * 2)).adjMatrix ℂ
    IsEmbeddingWith 2 0 0 ((g : ℂ) • circUnaryHpenShift 2 + circUnaryQ 2) C
      (circUnaryIsometry 2) 1 ∧
    IsEmbeddingWith 2 0 0 ((g : ℂ) • circUnaryHpen 2 + circUnaryQ 2) C
      (circUnaryIsometry 2) 1 := by
  intro C
  have hQ : IsEmbeddingWith 2 0 0 (circUnaryQ 2) C (circUnaryIsometry 2) 1 := by
    rw [circUnaryIsometry_def]
    exact isEmbeddingWith_of_basisLift_card_eq (q := 2) (circUnaryCode_injective 2) (by simp)
      (by simpa [circUnaryIsometry_def, C] using circUnaryQ_compress_eq (m := 2) (by omega))
  refine ⟨?_, ?_⟩
  · simpa [circUnaryHpenShift_def] using hQ
  · simpa [circUnaryHpen_two_eq_zero] using hQ

/-- Proposition 14 (`appendix.tex:557-567`): for `m ≥ 3`,
`g • circUnaryHpenShift m + circUnaryQ m` is an asymptotic `O(1/g)` embedding of the `2m`-cycle
adjacency matrix. -/
theorem circUnary_isEmbeddingWith {m : ℕ} (hm : 3 ≤ m) :
    let C := (SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ
    let V := circUnaryIsometry m; let Hpen := circUnaryHpenShift m; let Q := circUnaryQ m
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ); let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / 4
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / 4; let C₂ := 10 * ‖R‖ / 4
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ η ε U, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
      IsEmbeddingWith m η ε ((g : ℂ) • Hpen + Q) C V U := by
  obtain ⟨h1, h2, h3⟩ := circUnaryHpenShift_data hm
  exact perturbative_embedding_asymptotic_with (isIsometry_circUnaryIsometry m)
    (isHermitian_circUnaryQ m) h1 h2 (circUnaryQ_compress_eq (by omega)) (by norm_num) h3

/-- Standalone Proposition 14 (`appendix.tex:557-567`) for all `m ≥ 2`, combining exact `m = 2`
and asymptotic `m ≥ 3` `IsEmbeddingWith` with `HasMaxPauliWeight 2`. -/
theorem circUnary_embedding {m : ℕ} (hm : 2 ≤ m) (g : ℝ) :
    let C := (SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - circUnaryIsometry m * (circUnaryIsometry m)ᴴ) * circUnaryQ m *
          (circUnaryIsometry m * (circUnaryIsometry m)ᴴ)‖ / g' ∧
        IsEmbeddingWith m η ε ((g' : ℂ) • circUnaryHpenShift m + circUnaryQ m) C
          (circUnaryIsometry m) U) ∧
    HasMaxPauliWeight 2 ((g : ℂ) • circUnaryHpenShift m + circUnaryQ m) := by
  refine ⟨?_, hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul g (hasMaxPauliWeight_circUnaryHpenShift m))
    (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryQ m))⟩
  by_cases hm3 : 3 ≤ m
  · obtain ⟨h1, h2, h3, h4⟩ := circUnary_isEmbeddingWith hm3
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · have hm2 : m = 2 := by omega
    subst hm2
    exact pert_asymp_of_exact_zero_pen (by simp [circUnaryHpenShift_def])
      (by simpa using (circUnary_two_isEmbeddingWith 0).1)

/-- Exact `(2, 0, 0)` banded circulant unary embedding at `m = 2` (`appendix.tex:498`). -/
theorem circUnaryBanded_two_isEmbeddingWith (g : ℝ) {d : ℕ} {A : TargetOp (Fin (2 * 2))}
    (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    IsEmbeddingWith 2 0 0 ((g : ℂ) • circUnaryHpenShift 2 + circUnaryBandedQ d A) A
      (circUnaryIsometry 2) 1 ∧
    IsEmbeddingWith 2 0 0 ((g : ℂ) • circUnaryHpen 2 + circUnaryBandedQ d A) A
      (circUnaryIsometry 2) 1 := by
  have hQ : IsEmbeddingWith 2 0 0 (circUnaryBandedQ d A) A (circUnaryIsometry 2) 1 := by
    rw [circUnaryIsometry_def]
    exact isEmbeddingWith_of_basisLift_card_eq (q := 2) (circUnaryCode_injective 2) (by simp)
      (by simpa [circUnaryIsometry_def] using
        circUnaryBandedQ_compress_eq (m := 2) (by omega) hA hbc.1 hbc.2)
  refine ⟨?_, ?_⟩
  · simpa [circUnaryHpenShift_def] using hQ
  · simpa [circUnaryHpen_two_eq_zero] using hQ

/-- General banded circulant unary embedding (`appendix.tex:498`) for `m ≥ 3` and any Hermitian
banded circulant `A` of bandwidth `d`. -/
theorem circUnaryBanded_isEmbeddingWith {m d : ℕ} (hm : 3 ≤ m) {A : TargetOp (Fin (2 * m))}
    (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    let V := circUnaryIsometry m; let Hpen := circUnaryHpenShift m; let Q := circUnaryBandedQ d A
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ); let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / 4
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / 4; let C₂ := 10 * ‖R‖ / 4
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ η ε U, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
      IsEmbeddingWith m η ε ((g : ℂ) • Hpen + Q) A V U := by
  obtain ⟨h1, h2, h3⟩ := circUnaryHpenShift_data hm
  exact perturbative_embedding_asymptotic_with (isIsometry_circUnaryIsometry m)
    (isHermitian_circUnaryBandedQ A) h1 h2
    (circUnaryBandedQ_compress_eq (by omega) hA hbc.1 hbc.2) (by norm_num) h3

/-- Banded circulant unary embedding (`appendix.tex:498`, `tab:sparse-embedding`) for all `m ≥ 2`
and complex Hermitian banded circulant matrices. -/
theorem circUnaryBanded_embedding {m d : ℕ} (hm : 2 ≤ m) (g : ℝ) {A : TargetOp (Fin (2 * m))}
    (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - circUnaryIsometry m * (circUnaryIsometry m)ᴴ) * circUnaryBandedQ d A *
          (circUnaryIsometry m * (circUnaryIsometry m)ᴴ)‖ / g' ∧
        IsEmbeddingWith m η ε ((g' : ℂ) • circUnaryHpenShift m + circUnaryBandedQ d A) A
          (circUnaryIsometry m) U) ∧
    HasMaxPauliWeight (max (d + 1) 2)
      ((g : ℂ) • circUnaryHpenShift m + circUnaryBandedQ d A) := by
  refine ⟨?_, hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega)
      (hasMaxPauliWeight_circUnaryHpenShift m)))
    (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryBandedQ hm A))⟩
  by_cases hm3 : 3 ≤ m
  · obtain ⟨h1, h2, h3, h4⟩ := circUnaryBanded_isEmbeddingWith hm3 hA hbc
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · have hm2 : m = 2 := by omega
    subst hm2
    exact pert_asymp_of_exact_zero_pen (by simp [circUnaryHpenShift_def])
      (by simpa using (circUnaryBanded_two_isEmbeddingWith 0 hA hbc).1)

/-- Row 3 of `tab:sparse-embedding` (`appendix.tex:498`, `main.tex:387-408`): full `IsEmbeddingWith`
and `HasMaxPauliWeight (max d 2)` for real symmetric banded circulant matrices (`m ≥ 2`). -/
theorem circUnaryBanded_embedding_real {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian) (hbc : IsBandedCirculant d A)
    (hreal : ∀ i j : Fin (2 * m), (A i j).im = 0) :
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - circUnaryIsometry m * (circUnaryIsometry m)ᴴ) * circUnaryBandedQ d A *
          (circUnaryIsometry m * (circUnaryIsometry m)ᴴ)‖ / g' ∧
        IsEmbeddingWith m η ε ((g' : ℂ) • circUnaryHpenShift m + circUnaryBandedQ d A) A
          (circUnaryIsometry m) U) ∧
    HasMaxPauliWeight (max d 2) ((g : ℂ) • circUnaryHpenShift m + circUnaryBandedQ d A) :=
  ⟨(circUnaryBanded_embedding hm g hA hbc).1,
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_circUnaryHpenShift m)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryBandedQ_real hm hreal))⟩

/-- Exact `(2, 0, 0)` circulant antiferromagnetic cycle embedding at `m = 2` (`n = 4`). -/
theorem circAntiferro_two_isEmbeddingWith (g : ℝ) :
    let C := (SimpleGraph.cycleGraph (2 * 2)).adjMatrix ℂ
    IsEmbeddingWith 2 0 0 ((g : ℂ) • circAntiferroHpenShift 2 + circAntiferroQ 2) C
      (circAntiferroIsometry 2) 1 ∧
    IsEmbeddingWith 2 0 0 ((g : ℂ) • circAntiferroHpen 2 + circAntiferroQ 2) C
      (circAntiferroIsometry 2) 1 := by
  intro C
  have hQ : IsEmbeddingWith 2 0 0 (circAntiferroQ 2) C (circAntiferroIsometry 2) 1 := by
    rw [circAntiferroIsometry_def]
    exact isEmbeddingWith_of_basisLift_card_eq (q := 2) (circAntiferroCode_injective 2) (by simp)
      (by simpa [circAntiferroIsometry_def, C] using
        circAntiferroQ_compress_eq (m := 2) (by omega))
  refine ⟨?_, ?_⟩
  · simpa [circAntiferroHpenShift_def] using hQ
  · simpa [circAntiferroHpen_two_eq_zero] using hQ

/-- Proposition 15 (`appendix.tex:628-638`): for `m ≥ 3`,
`g • circAntiferroHpenShift m + circAntiferroQ m` is an asymptotic `O(1/g)` embedding of the
`2m`-cycle adjacency matrix. -/
theorem circAntiferro_isEmbeddingWith {m : ℕ} (hm : 3 ≤ m) :
    let C := (SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ
    let V := circAntiferroIsometry m; let Hpen := circAntiferroHpenShift m
    let Q := circAntiferroQ m; let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / 4; let C₁ := 4 * Real.sqrt 2 * ‖R‖ / 4
    let C₂ := 10 * ‖R‖ / 4
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ η ε U, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
      IsEmbeddingWith m η ε ((g : ℂ) • Hpen + Q) C V U := by
  obtain ⟨h1, h2, h3⟩ := circAntiferroHpenShift_data hm
  exact perturbative_embedding_asymptotic_with (isIsometry_circAntiferroIsometry m)
    (isHermitian_circAntiferroQ m) h1 h2 (circAntiferroQ_compress_eq (by omega)) (by norm_num) h3

/-- Standalone Proposition 15 (`appendix.tex:628-638`) for all `m ≥ 2`, combining exact `m = 2`
and asymptotic `m ≥ 3` `IsEmbeddingWith` with `HasMaxPauliWeight 2`. -/
theorem circAntiferro_embedding {m : ℕ} (hm : 2 ≤ m) (g : ℝ) :
    let C := (SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ) *
          circAntiferroQ m * (circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ)‖ / g' ∧
        IsEmbeddingWith m η ε ((g' : ℂ) • circAntiferroHpenShift m + circAntiferroQ m) C
          (circAntiferroIsometry m) U) ∧
    HasMaxPauliWeight 2 ((g : ℂ) • circAntiferroHpenShift m + circAntiferroQ m) := by
  refine ⟨?_, hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul g (hasMaxPauliWeight_circAntiferroHpenShift m))
    (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circAntiferroQ m))⟩
  by_cases hm3 : 3 ≤ m
  · obtain ⟨h1, h2, h3, h4⟩ := circAntiferro_isEmbeddingWith hm3
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · have hm2 : m = 2 := by omega
    subst hm2
    exact pert_asymp_of_exact_zero_pen (by simp [circAntiferroHpenShift_def])
      (by simpa using (circAntiferro_two_isEmbeddingWith 0).1)

/-- Exact `(2, 0, 0)` banded circulant antiferromagnetic embedding at `m = 2`
(`appendix.tex:498`). -/
theorem circAntiferroBanded_two_isEmbeddingWith (g : ℝ) {d : ℕ} {A : TargetOp (Fin (2 * 2))}
    (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    IsEmbeddingWith 2 0 0
      ((g : ℂ) • circAntiferroHpenShift 2 + circAntiferroBandedQ d A) A
      (circAntiferroIsometry 2) 1 ∧
    IsEmbeddingWith 2 0 0
      ((g : ℂ) • circAntiferroHpen 2 + circAntiferroBandedQ d A) A
      (circAntiferroIsometry 2) 1 := by
  have hQ : IsEmbeddingWith 2 0 0
      (circAntiferroBandedQ d A) A (circAntiferroIsometry 2) 1 := by
    rw [circAntiferroIsometry_def]
    exact isEmbeddingWith_of_basisLift_card_eq (q := 2) (circAntiferroCode_injective 2) (by simp)
      (by simpa [circAntiferroIsometry_def] using
        circAntiferroBandedQ_compress_eq (m := 2) (by omega) hA hbc.1 hbc.2)
  refine ⟨?_, ?_⟩
  · simpa [circAntiferroHpenShift_def] using hQ
  · simpa [circAntiferroHpen_two_eq_zero] using hQ

/-- General banded circulant antiferromagnetic embedding (`appendix.tex:498`) for `m ≥ 3` and
any Hermitian banded circulant `A` of bandwidth `d`. -/
theorem circAntiferroBanded_isEmbeddingWith {m d : ℕ} (hm : 3 ≤ m) {A : TargetOp (Fin (2 * m))}
    (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    let V := circAntiferroIsometry m; let Hpen := circAntiferroHpenShift m
    let Q := circAntiferroBandedQ d A; let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / 4; let C₁ := 4 * Real.sqrt 2 * ‖R‖ / 4
    let C₂ := 10 * ‖R‖ / 4
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ η ε U, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
      IsEmbeddingWith m η ε ((g : ℂ) • Hpen + Q) A V U := by
  obtain ⟨h1, h2, h3⟩ := circAntiferroHpenShift_data hm
  exact perturbative_embedding_asymptotic_with (isIsometry_circAntiferroIsometry m)
    (isHermitian_circAntiferroBandedQ A) h1 h2
    (circAntiferroBandedQ_compress_eq (by omega) hA hbc.1 hbc.2) (by norm_num) h3

/-- Banded circulant antiferromagnetic embedding (`appendix.tex:498`) for all `m ≥ 2` and complex
Hermitian banded circulant matrices. -/
theorem circAntiferroBanded_embedding {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian) (hbc : IsBandedCirculant d A) :
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ) *
          circAntiferroBandedQ d A *
          (circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ)‖ / g' ∧
        IsEmbeddingWith m η ε
          ((g' : ℂ) • circAntiferroHpenShift m + circAntiferroBandedQ d A) A
          (circAntiferroIsometry m) U) ∧
    HasMaxPauliWeight (max (d + 1) 2)
      ((g : ℂ) • circAntiferroHpenShift m + circAntiferroBandedQ d A) := by
  refine ⟨?_, hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega)
      (hasMaxPauliWeight_circAntiferroHpenShift m)))
    (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circAntiferroBandedQ hm A))⟩
  by_cases hm3 : 3 ≤ m
  · obtain ⟨h1, h2, h3, h4⟩ := circAntiferroBanded_isEmbeddingWith hm3 hA hbc
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · have hm2 : m = 2 := by omega
    subst hm2
    exact pert_asymp_of_exact_zero_pen (by simp [circAntiferroHpenShift_def])
      (by simpa using (circAntiferroBanded_two_isEmbeddingWith 0 hA hbc).1)

/-- Row 4 of `tab:sparse-embedding` (`appendix.tex:498`, `main.tex:387-408`): full `IsEmbeddingWith`
and `HasMaxPauliWeight (max d 2)` for real symmetric banded circulant matrices (`m ≥ 2`). -/
theorem circAntiferroBanded_embedding_real {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hA : A.IsHermitian) (hbc : IsBandedCirculant d A)
    (hreal : ∀ i j : Fin (2 * m), (A i j).im = 0) :
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ) *
          circAntiferroBandedQ d A *
          (circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ)‖ / g' ∧
        IsEmbeddingWith m η ε
          ((g' : ℂ) • circAntiferroHpenShift m + circAntiferroBandedQ d A) A
          (circAntiferroIsometry m) U) ∧
    HasMaxPauliWeight (max d 2)
      ((g : ℂ) • circAntiferroHpenShift m + circAntiferroBandedQ d A) :=
  ⟨(circAntiferroBanded_embedding hm g hA hbc).1,
    hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_circAntiferroHpenShift m)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circAntiferroBandedQ_real hm hreal))⟩

/-- Proposition 16 (`appendix.tex:724-735`, repaired with zero-ground-energy `oneHotHpenGround`):
for arbitrary Hermitian `A : TargetOp (Fin n)`, `g • oneHotHpenGround n + oneHotQ A` is an
asymptotic `O(1/g)` embedding of `A`. -/
theorem oneHot_isEmbeddingWith {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    let V := oneHotIsometry n; let Hpen := oneHotHpenGround n; let Q := oneHotQ A
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ); let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / 1
    let C₁ := 4 * Real.sqrt 2 * ‖R‖ / 1; let C₂ := 10 * ‖R‖ / 1
    0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ η ε U, η ≤ C₁ / g ∧ ε ≤ C₂ * ‖R‖ / g ∧
      IsEmbeddingWith n η ε ((g : ℂ) • Hpen + Q) A V U := by
  obtain ⟨h1, h2, h3⟩ := oneHotHpenGround_data n
  exact perturbative_embedding_asymptotic_with (isIsometry_oneHotIsometry n)
    (isHermitian_oneHotQ A) h1 h2 (oneHotQ_compress_eq hA) one_pos h3

/-- Full Proposition 16 (`appendix.tex:724-735`) with 2-local `HasMaxPauliWeight 2`. -/
theorem oneHot_embedding {n : ℕ} (g : ℝ) {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    (∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧
        ε ≤ C₂ * ‖(1 - oneHotIsometry n * (oneHotIsometry n)ᴴ) * oneHotQ A *
          (oneHotIsometry n * (oneHotIsometry n)ᴴ)‖ / g' ∧
        IsEmbeddingWith n η ε ((g' : ℂ) • oneHotHpenGround n + oneHotQ A) A
          (oneHotIsometry n) U) ∧
    HasMaxPauliWeight 2 ((g : ℂ) • oneHotHpenGround n + oneHotQ A) := by
  obtain ⟨h1, h2, h3, h4⟩ := oneHot_isEmbeddingWith hA
  exact ⟨⟨_, _, _, h1, h2, h3, h4⟩, (oneHot_embedding_pauliWeight g hA).2.1⟩

/-- Combined summary of `tab:sparse-embedding` (`main.tex:387-408`): all six sparse embedding
schemes achieve full `IsEmbeddingWith` (asymptotic `O(1/g)` for schemes 1-5; exact `(n, 0, 0)` for
penalty-free one-hot) and the stated Pauli-weight locality bounds. -/
theorem sparseEmbeddings_table_summary {n m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin n)} (hA : A.IsHermitian) (hband : IsBandMatrix d A)
    {B : TargetOp (Fin (2 * m))} (hB : B.IsHermitian) (hbc : IsBandedCirculant d B)
    (hBreal : ∀ i j : Fin (2 * m), (B i j).im = 0) :
    ((∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
        ∃ η ε U, η ≤ C₁ / g' ∧
          ε ≤ C₂ * ‖(1 - unaryIsometry n * (unaryIsometry n)ᴴ) * unaryQ A *
            (unaryIsometry n * (unaryIsometry n)ᴴ)‖ / g' ∧
          IsEmbeddingWith (n - 1) η ε ((g' : ℂ) • unaryHpenShift n + unaryQ A) A
            (unaryIsometry n) U) ∧
      HasMaxPauliWeight (max d 2) ((g : ℂ) • unaryHpenShift n + unaryQ A)) ∧
    ((∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
        ∃ η ε U, η ≤ C₁ / g' ∧
          ε ≤ C₂ * ‖(1 - antiferroIsometry n * (antiferroIsometry n)ᴴ) * antiferroQ A *
            (antiferroIsometry n * (antiferroIsometry n)ᴴ)‖ / g' ∧
          IsEmbeddingWith (n - 1) η ε ((g' : ℂ) • antiferroHpenShift n + antiferroQ A) A
            (antiferroIsometry n) U) ∧
      HasMaxPauliWeight (max d 2) ((g : ℂ) • antiferroHpenShift n + antiferroQ A)) ∧
    ((∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
        ∃ η ε U, η ≤ C₁ / g' ∧
          ε ≤ C₂ * ‖(1 - circUnaryIsometry m * (circUnaryIsometry m)ᴴ) * circUnaryBandedQ d B *
            (circUnaryIsometry m * (circUnaryIsometry m)ᴴ)‖ / g' ∧
          IsEmbeddingWith m η ε ((g' : ℂ) • circUnaryHpenShift m + circUnaryBandedQ d B) B
            (circUnaryIsometry m) U) ∧
      HasMaxPauliWeight (max d 2) ((g : ℂ) • circUnaryHpenShift m + circUnaryBandedQ d B)) ∧
    ((∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
        ∃ η ε U, η ≤ C₁ / g' ∧
          ε ≤ C₂ * ‖(1 - circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ) *
            circAntiferroBandedQ d B *
            (circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ)‖ / g' ∧
          IsEmbeddingWith m η ε
            ((g' : ℂ) • circAntiferroHpenShift m + circAntiferroBandedQ d B) B
            (circAntiferroIsometry m) U) ∧
      HasMaxPauliWeight (max d 2)
        ((g : ℂ) • circAntiferroHpenShift m + circAntiferroBandedQ d B)) ∧
    ((∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
        ∃ η ε U, η ≤ C₁ / g' ∧
          ε ≤ C₂ * ‖(1 - oneHotIsometry n * (oneHotIsometry n)ᴴ) * oneHotQ A *
            (oneHotIsometry n * (oneHotIsometry n)ᴴ)‖ / g' ∧
          IsEmbeddingWith n η ε ((g' : ℂ) • oneHotHpenGround n + oneHotQ A) A
            (oneHotIsometry n) U) ∧
      HasMaxPauliWeight 2 ((g : ℂ) • oneHotHpenGround n + oneHotQ A)) ∧
    (IsEmbeddingWith n 0 0 (oneHotPenFreeH A) A (oneHotIsometry n) 1 ∧
      HasMaxPauliWeight 2 (oneHotPenFreeH A)) :=
  ⟨⟨(unary_embedding g hA hband).1, (unary_embedding g hA hband).2.2⟩,
    ⟨(antiferro_embedding g hA hband).1, (antiferro_embedding g hA hband).2.2⟩,
    circUnaryBanded_embedding_real hm g hB hbc hBreal,
    circAntiferroBanded_embedding_real hm g hB hbc hBreal,
    oneHot_embedding g hA,
    oneHotPenFree_embedding_pauliWeight hA⟩

/-! ### 3. 5-Node Chain Graph Laplacian & `tab:embedding_tridiagonal` (`main.tex:415-450`) -/

/-- Negative graph Laplacian `A = -(pathGraph 5).lapMatrix ℂ` of the 5-node chain graph
(`eqn:5-node-chain`, `main.tex:417-426`). -/
def chain5Laplacian : TargetOp (Fin 5) := -(SimpleGraph.pathGraph 5).lapMatrix ℂ

theorem chain5Laplacian_def :
    chain5Laplacian = -(SimpleGraph.pathGraph 5).lapMatrix ℂ := by
  unfold chain5Laplacian; rfl

private lemma pathGraph5_degree (i : Fin 5) :
    (SimpleGraph.pathGraph 5).degree i =
      if i = 0 ∨ i = 4 then 1 else 2 := by
  have h0 : ((SimpleGraph.pathGraph 5).degree i : ℂ) =
      if i = 0 ∨ i = 4 then 1 else 2 := by
    rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_five]
    fin_cases i <;> simp [SimpleGraph.pathGraph_adj] <;> norm_num
  exact_mod_cast h0

/-- Explicit `5 × 5` matrix entries of `chain5Laplacian` (`eqn:5-node-chain`). -/
theorem chain5Laplacian_eq :
    chain5Laplacian =
      !![-1, 1, 0, 0, 0;
         1, -2, 1, 0, 0;
         0, 1, -2, 1, 0;
         0, 0, 1, -2, 1;
         0, 0, 0, 1, -1] := by
  ext i j
  rw [chain5Laplacian_def, Matrix.neg_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, pathGraph5_degree]
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj]

private lemma chain5Laplacian_im (i j : Fin 5) : (chain5Laplacian i j).im = 0 := by
  rw [chain5Laplacian_eq]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma chain5Laplacian_diag_re (i : Fin 5) :
    (chain5Laplacian i i).re = if i = 0 ∨ i = 4 then -1 else -2 := by
  rw [chain5Laplacian_eq]
  fin_cases i <;> norm_num

private lemma chain5Laplacian_off_re {i j : Fin 5} (hij : i.1 < j.1) :
    (chain5Laplacian i j).re = if j.1 = i.1 + 1 then 1 else 0 := by
  rw [chain5Laplacian_eq]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem isHermitian_chain5Laplacian : chain5Laplacian.IsHermitian := by
  rw [chain5Laplacian_def]
  exact ((SimpleGraph.pathGraph 5).isHermitian_lapMatrix ℂ).neg

theorem isBandMatrix_chain5Laplacian : IsBandMatrix 1 chain5Laplacian := by
  intro i j hij
  rw [chain5Laplacian_eq]
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; revert hij; decide)

private lemma pauliXRange_succ_self {q : ℕ} (k : ℕ) :
    pauliXRange (q := q) k k = 1 := by
  induction k with
  | zero => exact pauliXRange_zero _
  | succ k _ =>
    have hspec : ∀ m, m ≤ k + 1 → pauliXRange (q := q) (k + 1) m = 1 := fun m hm ↦ by
      induction m with
      | zero => exact pauliXRange_zero _
      | succ m ihm =>
        rw [pauliXRange_succ]
        split_ifs with h
        · exfalso; omega
        · exact ihm (by omega)
    exact hspec (k + 1) le_rfl

private lemma chain5_sum_succ_eq {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ j : Fin 5, ∑ k : Fin 5,
      if h : j.1 < k.1 ∧ k.1 = j.1 + 1 then f ⟨j.1, by omega⟩ else 0) =
      ∑ j : Fin 4, f j := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five,
    Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_four]
  simp [add_assoc]

/-- Row 1 of `tab:embedding_tridiagonal` (repaired with `-1` per `appendix.tex:380, 903`):
`unaryQ chain5Laplacian = -1 - n̂₀ + n̂₃ + ∑_{j=0}^3 X_j` embeds `chain5Laplacian` exactly. -/
theorem unary_fiveNodeChain_exact (g : ℝ) :
    unaryQ chain5Laplacian = -1 - numberOpAt 0 + numberOpAt 3 + ∑ j : Fin 4, pauliXAt j ∧
    unaryHpen 5 = -(∑ j : Fin 3, pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
      pauliZAt 0 - pauliZAt 3 ∧
    (unaryIsometry 5)ᴴ * unaryQ chain5Laplacian * unaryIsometry 5 = chain5Laplacian ∧
    HasMaxPauliWeight 2 ((g : ℂ) • unaryHpen 5 + unaryQ chain5Laplacian) := by
  have hQ : unaryQ chain5Laplacian =
      -1 - numberOpAt 0 + numberOpAt 3 + ∑ j : Fin 4, pauliXAt j := by
    rw [unaryQ_def]
    simp only [show 1 ≤ 5 by omega, ↓reduceDIte]
    have hc0 : ((chain5Laplacian ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) • (1 : QubitOp 4) = -1 := by
      rw [show (⟨0, by omega⟩ : Fin 5) = 0 by rfl, chain5Laplacian_diag_re 0]; simp
    have hdiag : (∑ j : Fin 4,
        (((chain5Laplacian ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
          (chain5Laplacian ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) • numberOpAt j) =
        -numberOpAt 0 + numberOpAt 3 := by
      rw [Fin.sum_univ_four]
      simp only [chain5Laplacian_diag_re]
      norm_num [Fin.ext_iff, sub_eq_add_neg, add_assoc]
    have hoff : (∑ j : Fin 5, ∑ k : Fin 5, if hjk : j.1 < k.1 then
        pauliXRange (q := 4) (j.1 + 1) k.1 *
          (((chain5Laplacian j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
            ((chain5Laplacian j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
        else (0 : QubitOp 4)) = ∑ j : Fin 4, pauliXAt j := by
      rw [← chain5_sum_succ_eq fun j : Fin 4 ↦ pauliXAt j]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk h1 h1
      · simp [chain5Laplacian_im, chain5Laplacian_off_re hjk, h1.2, pauliXRange_succ_self]
      · have hk1 : k.1 ≠ j.1 + 1 := fun h ↦ h1 ⟨hjk, h⟩
        simp [chain5Laplacian_im, chain5Laplacian_off_re hjk, hk1]
      · exact absurd h1.1 hjk
      · rfl
    rw [hc0, hdiag, hoff]
    norm_num [sub_eq_add_neg, add_assoc]
  have hpen : unaryHpen 5 =
      -(∑ j : Fin 3, pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
        pauliZAt 0 - pauliZAt 3 := by
    rw [unaryHpen_def]; simp only [show 2 ≤ 5 by omega, ↓reduceDIte]; rfl
  refine ⟨hQ, hpen, unaryQ_compress_eq isHermitian_chain5Laplacian, ?_⟩
  exact (unary_embedding_pauliWeight g isHermitian_chain5Laplacian
    isBandMatrix_chain5Laplacian).2.2

/-- Erratum witness for `main.tex:439`: the printed unary `Q` without `-I` compresses to
`chain5Laplacian + 1` rather than `chain5Laplacian`. -/
theorem unary_fiveNodeChain_table_shifted :
    let Q_tab : QubitOp 4 := -numberOpAt 0 + numberOpAt 3 + ∑ j : Fin 4, pauliXAt j
    (unaryIsometry 5)ᴴ * Q_tab * unaryIsometry 5 = chain5Laplacian + 1 ∧
    (unaryIsometry 5)ᴴ * Q_tab * unaryIsometry 5 ≠ chain5Laplacian := by
  intro Q_tab
  have hQ : Q_tab = unaryQ chain5Laplacian + 1 := by
    dsimp only [Q_tab]
    rw [(unary_fiveNodeChain_exact 1).1]
    abel
  have hcomp : (unaryIsometry 5)ᴴ * Q_tab * unaryIsometry 5 = chain5Laplacian + 1 := by
    rw [hQ, Matrix.mul_add, Matrix.add_mul, unaryQ_compress_eq isHermitian_chain5Laplacian,
      Matrix.mul_one, (isIsometry_unaryIsometry 5).eq]
  refine ⟨hcomp, fun hne ↦ ?_⟩
  have h00 := congr_fun₂ (hcomp.symm.trans hne) 0 0
  simp at h00

/-- Scalar offset `antiferroGamma chain5Laplacian = 0` (`main.tex:441`). -/
theorem antiferroGamma_chain5Laplacian : antiferroGamma chain5Laplacian = 0 := by
  rw [antiferroGamma_def]
  simp only [show 1 ≤ 5 by omega, ↓reduceIte, Fin.sum_univ_five, chain5Laplacian_diag_re]
  norm_num

/-- Row 2 of `tab:embedding_tridiagonal` (`main.tex:441`): antiferromagnetic embedding of
`chain5Laplacian` is exact with `γ = 0`. -/
theorem antiferro_fiveNodeChain (g : ℝ) :
    antiferroQ chain5Laplacian = -numberOpAt 0 - numberOpAt 3 + ∑ j : Fin 4, pauliXAt j ∧
    antiferroHpen 5 = (∑ j : Fin 3, pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
      pauliZAt 0 + pauliZAt 3 ∧
    (antiferroIsometry 5)ᴴ * antiferroQ chain5Laplacian * antiferroIsometry 5 = chain5Laplacian ∧
    HasMaxPauliWeight 2 ((g : ℂ) • antiferroHpen 5 + antiferroQ chain5Laplacian) := by
  have hQ : antiferroQ chain5Laplacian =
      -numberOpAt 0 - numberOpAt 3 + ∑ j : Fin 4, pauliXAt j := by
    rw [antiferroQ_def, antiferroGamma_chain5Laplacian]
    simp only [show 1 ≤ 5 by omega, ↓reduceDIte, Complex.ofReal_zero, zero_smul, zero_add]
    have hdiag : (∑ j : Fin 4, ((-1 : ℝ) ^ j.1 *
        ((chain5Laplacian ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
          (chain5Laplacian ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℂ) • numberOpAt j) =
        -numberOpAt 0 - numberOpAt 3 := by
      rw [Fin.sum_univ_four]
      simp only [chain5Laplacian_diag_re]
      norm_num [Fin.ext_iff, sub_eq_add_neg, add_assoc]
    have hoff : (∑ j : Fin 5, ∑ k : Fin 5, if hjk : j.1 < k.1 then
        pauliXRange (q := 4) (j.1 + 1) k.1 *
          (((chain5Laplacian j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
            ((-1 : ℝ) ^ j.1 * (chain5Laplacian j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
        else 0) = ∑ j : Fin 4, pauliXAt j := by
      rw [← chain5_sum_succ_eq fun j : Fin 4 ↦ pauliXAt j]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk h1 h1
      · simp [chain5Laplacian_im, chain5Laplacian_off_re hjk, h1.2, pauliXRange_succ_self]
      · have hk1 : k.1 ≠ j.1 + 1 := fun h ↦ h1 ⟨hjk, h⟩
        simp [chain5Laplacian_im, chain5Laplacian_off_re hjk, hk1]
      · exact absurd h1.1 hjk
      · rfl
    rw [hdiag, hoff]
  have hpen : antiferroHpen 5 =
      (∑ j : Fin 3, pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
        pauliZAt 0 + pauliZAt 3 := by
    rw [antiferroHpen_def]; simp only [show 2 ≤ 5 by omega, ↓reduceDIte]
    norm_num [Fin.ext_iff]
  refine ⟨hQ, hpen, antiferroQ_compress_eq isHermitian_chain5Laplacian, ?_⟩
  exact (antiferro_embedding_pauliWeight g isHermitian_chain5Laplacian
    isBandMatrix_chain5Laplacian).2.2

/-- Row 3 of `tab:embedding_tridiagonal` (`main.tex:443`): one-hot embedding with penalty of
`chain5Laplacian`. -/
theorem oneHot_fiveNodeChain (g : ℝ) :
    oneHotQ chain5Laplacian =
      (-numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩) +
        ∑ j : Fin 4, pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ ∧
    oneHotHpenGround 5 = (∑ j : Fin 5, numberOpAt j - 1) ^ 2 ∧
    (oneHotIsometry 5)ᴴ * oneHotQ chain5Laplacian * oneHotIsometry 5 = chain5Laplacian ∧
    HasMaxPauliWeight 2 ((g : ℂ) • oneHotHpenGround 5 + oneHotQ chain5Laplacian) := by
  have hQ : oneHotQ chain5Laplacian =
      (-numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩) +
        ∑ j : Fin 4, pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ := by
    rw [oneHotQ_def]
    have hdiag : (∑ j : Fin 5, ((chain5Laplacian j j).re : ℂ) • numberOpAt j) =
        -numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩ := by
      rw [Fin.sum_univ_five, Fin.sum_univ_three]
      simp only [chain5Laplacian_diag_re]
      norm_num [smul_add, sub_eq_add_neg]; abel
    have hoff : (∑ j : Fin 5, ∑ k : Fin 5, if j < k then
        ((chain5Laplacian j k).re : ℂ) • (pauliXAt k * pauliXAt j) +
          ((chain5Laplacian j k).im : ℂ) • (pauliXAt k * pauliYAt j)
        else (0 : QubitOp 5)) =
        ∑ j : Fin 4, pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ := by
      rw [← chain5_sum_succ_eq fun j : Fin 4 ↦
        pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk h1 h1
      · have hjk' : j.1 < k.1 := Fin.lt_def.mp hjk
        have hk1 := h1.2
        have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext hk1
        have hpx : pauliXAt k = pauliXAt ⟨j.1 + 1, by omega⟩ := congrArg pauliXAt hkeq
        simp only [chain5Laplacian_im, chain5Laplacian_off_re hjk', hk1, ↓reduceIte,
          Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, hpx]
      · have hjk' : j.1 < k.1 := Fin.lt_def.mp hjk
        have hk1 : k.1 ≠ j.1 + 1 := fun h ↦ h1 ⟨hjk', h⟩
        simp [chain5Laplacian_im, chain5Laplacian_off_re hjk', hk1]
      · exact absurd (Fin.lt_def.mpr h1.1) hjk
      · rfl
    rw [hdiag, hoff]
  refine ⟨hQ, oneHotHpenGround_def 5, oneHotQ_compress_eq isHermitian_chain5Laplacian,
    (oneHot_embedding_pauliWeight g isHermitian_chain5Laplacian).2.1⟩

/-- Row 4 of `tab:embedding_tridiagonal` (repaired with `1/2` factor per `appendix.tex:807`):
`oneHotPenFreeH chain5Laplacian` is an exact `(5, 0, 0)`-embedding with `HasMaxPauliWeight 2`
and exact unitary evolution. -/
theorem oneHotPenFree_fiveNodeChain :
    oneHotPenFreeH chain5Laplacian =
      (-numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩) +
        ((2 : ℂ)⁻¹) • ∑ j : Fin 4,
          (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
            pauliYAt ⟨j.1 + 1, by omega⟩ * pauliYAt ⟨j.1, by omega⟩) ∧
    IsEmbeddingWith 5 0 0 (oneHotPenFreeH chain5Laplacian) chain5Laplacian (oneHotIsometry 5) 1 ∧
    HasMaxPauliWeight 2 (oneHotPenFreeH chain5Laplacian) ∧
    ∀ t : ℝ, 0 ≤ t →
      (oneHotIsometry 5 * (oneHotIsometry 5)ᴴ) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • oneHotPenFreeH chain5Laplacian) *
          (oneHotIsometry 5 * (oneHotIsometry 5)ᴴ) =
        oneHotIsometry 5 * NormedSpace.exp ((-Complex.I * (t : ℂ)) • chain5Laplacian) *
          (oneHotIsometry 5)ᴴ := by
  have hQ : oneHotPenFreeH chain5Laplacian =
      (-numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩) +
        ((2 : ℂ)⁻¹) • ∑ j : Fin 4,
          (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
            pauliYAt ⟨j.1 + 1, by omega⟩ * pauliYAt ⟨j.1, by omega⟩) := by
    rw [oneHotPenFreeH_def]
    have hdiag : (∑ j : Fin 5, ((chain5Laplacian j j).re : ℂ) • numberOpAt j) =
        -numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩ := by
      rw [Fin.sum_univ_five, Fin.sum_univ_three]
      simp only [chain5Laplacian_diag_re]
      norm_num [smul_add, sub_eq_add_neg]; abel
    have hoff : (∑ j : Fin 5, ∑ k : Fin 5, if j < k then
        ((chain5Laplacian j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
          ((chain5Laplacian j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
        else (0 : QubitOp 5)) =
        ∑ j : Fin 4,
          (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
            pauliYAt ⟨j.1 + 1, by omega⟩ * pauliYAt ⟨j.1, by omega⟩) := by
      rw [← chain5_sum_succ_eq fun j : Fin 4 ↦
        pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
          pauliYAt ⟨j.1 + 1, by omega⟩ * pauliYAt ⟨j.1, by omega⟩]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk h1 h1
      · have hjk' : j.1 < k.1 := Fin.lt_def.mp hjk
        have hk1 := h1.2
        have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext hk1
        have hpx : pauliXAt k = pauliXAt ⟨j.1 + 1, by omega⟩ := congrArg pauliXAt hkeq
        have hpy : pauliYAt k = pauliYAt ⟨j.1 + 1, by omega⟩ := congrArg pauliYAt hkeq
        simp only [chain5Laplacian_im, chain5Laplacian_off_re hjk', hk1, ↓reduceIte,
          Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, hpx, hpy]
      · have hjk' : j.1 < k.1 := Fin.lt_def.mp hjk
        have hk1 : k.1 ≠ j.1 + 1 := fun h ↦ h1 ⟨hjk', h⟩
        simp [chain5Laplacian_im, chain5Laplacian_off_re hjk', hk1]
      · exact absurd (Fin.lt_def.mpr h1.1) hjk
      · rfl
    rw [hdiag, hoff]
  have hEmb := oneHotPenFreeH_isEmbeddingWith isHermitian_chain5Laplacian
  refine ⟨hQ, hEmb, hasMaxPauliWeight_oneHotPenFreeH chain5Laplacian, fun t ht ↦ ?_⟩
  have hbd := hamiltonianSimulation_error_bound_with
    (isHermitian_oneHotPenFreeH chain5Laplacian) isHermitian_chain5Laplacian hEmb ht
  simp only [zero_mul, mul_zero, add_zero] at hbd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbd)

/-- Erratum witness for `main.tex:445`: omitting the `1/2` scaling factor on
`∑ (X_{j+1} X_j + Y_{j+1} Y_j)` doubles the off-diagonal hopping terms, compressing to
`chain5Laplacian + (pathGraph 5).adjMatrix ℂ ≠ chain5Laplacian`. -/
theorem oneHotPenFree_fiveNodeChain_unscaled_erratum :
    let Q_unscaled : QubitOp 5 :=
      (-numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩) +
        ∑ j : Fin 4,
          (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
            pauliYAt ⟨j.1 + 1, by omega⟩ * pauliYAt ⟨j.1, by omega⟩)
    (oneHotIsometry 5)ᴴ * Q_unscaled * oneHotIsometry 5 =
      chain5Laplacian + (SimpleGraph.pathGraph 5).adjMatrix ℂ ∧
    (oneHotIsometry 5)ᴴ * Q_unscaled * oneHotIsometry 5 ≠ chain5Laplacian := by
  intro Q_unscaled
  let D : QubitOp 5 :=
    -numberOpAt 0 - numberOpAt 4 - (2 : ℂ) • ∑ j : Fin 3, numberOpAt ⟨j.1 + 1, by omega⟩
  let S : QubitOp 5 := ∑ j : Fin 4,
    (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
      pauliYAt ⟨j.1 + 1, by omega⟩ * pauliYAt ⟨j.1, by omega⟩)
  have hH_eq : oneHotPenFreeH chain5Laplacian = D + ((2 : ℂ)⁻¹) • S :=
    (oneHotPenFree_fiveNodeChain).1
  have hQ_eq : Q_unscaled = D + S := rfl
  have hD_comp : (oneHotIsometry 5)ᴴ * D * oneHotIsometry 5 =
      -((SimpleGraph.pathGraph 5).degMatrix ℂ) := by
    ext i j
    rw [oneHotIsometry_def, basisLift_conjTranspose_mul_mul]
    simp only [D, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, numberOpAt_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      pathGraph5_degree]
    have hdiag0 : ∀ a b : Fin 5,
        (if oneHotCode 5 a = oneHotCode 5 b ∧ oneHotCode 5 b 0 = 1 then (1 : ℂ) else 0) =
          if a = b ∧ b = 0 then 1 else 0 := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; fin_cases a <;> simp [oneHotCode_apply]
      · have hne : oneHotCode 5 a ≠ oneHotCode 5 b := fun h ↦ hab (oneHotCode_injective 5 h)
        simp [hab, hne]
    have hdiag4 : ∀ a b : Fin 5,
        (if oneHotCode 5 a = oneHotCode 5 b ∧ oneHotCode 5 b 4 = 1 then (1 : ℂ) else 0) =
          if a = b ∧ b = 4 then 1 else 0 := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; fin_cases a <;> simp [oneHotCode_apply]
      · have hne : oneHotCode 5 a ≠ oneHotCode 5 b := fun h ↦ hab (oneHotCode_injective 5 h)
        simp [hab, hne]
    have hdiagk : ∀ (k : Fin 3) (a b : Fin 5),
        (if oneHotCode 5 a = oneHotCode 5 b ∧ oneHotCode 5 b ⟨k.1 + 1, by omega⟩ = 1
          then (1 : ℂ) else 0) =
          if a = b ∧ b = ⟨k.1 + 1, by omega⟩ then 1 else 0 := fun k a b ↦ by
      by_cases hab : a = b
      · subst hab; fin_cases a <;> fin_cases k <;> simp [oneHotCode_apply]
      · have hne : oneHotCode 5 a ≠ oneHotCode 5 b := fun h ↦ hab (oneHotCode_injective 5 h)
        simp [hab, hne]
    rw [hdiag0, hdiag4]
    simp_rw [hdiagk, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  have hS_comp : (oneHotIsometry 5)ᴴ * S * oneHotIsometry 5 =
      (2 : ℂ) • (SimpleGraph.pathGraph 5).adjMatrix ℂ := by
    have h2S : ((2 : ℂ)⁻¹) • S = oneHotPenFreeH chain5Laplacian - D := by
      rw [hH_eq]; abel
    have hS2 : S = (2 : ℂ) • (oneHotPenFreeH chain5Laplacian - D) := by
      rw [← h2S, smul_smul]; norm_num
    rw [hS2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      oneHotPenFreeH_compress_eq isHermitian_chain5Laplacian, hD_comp,
      chain5Laplacian_def, SimpleGraph.lapMatrix]
    ext i j; simp
  have hcomp : (oneHotIsometry 5)ᴴ * Q_unscaled * oneHotIsometry 5 =
      chain5Laplacian + (SimpleGraph.pathGraph 5).adjMatrix ℂ := by
    rw [hQ_eq, Matrix.mul_add, Matrix.add_mul, hD_comp, hS_comp, chain5Laplacian_def,
      SimpleGraph.lapMatrix]
    ext i j; simp; split_ifs <;> ring
  refine ⟨hcomp, fun hne ↦ ?_⟩
  have h01 := congr_fun₂ (hcomp.symm.trans hne) 0 1
  simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj] at h01

end

end Papers.arxiv_2401_08550
