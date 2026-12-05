module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita, Mamta Amol Wagh, Suman Kumar, Akhil
   Prakash, "On the Rank of a bicomplex matrix", arXiv:2412.05682,
   https://arxiv.org/abs/2412.05682. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05682.Preliminaries
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bicomplex Matrix Rank, Special Idempotent Matrices, and Submatrix Chains

This module formalizes the determinantal submatrix-chain rank `ρ(A)` and associated structural
results from Section 2 of Amita, Mamta Amol Wagh, Suman Kumar, and Akhil Prakash,
"On the Rank of a bicomplex matrix" (`arXiv:2412.05682`).

## Main declarations

- `IsE₁Matrix`, `IsE₂Matrix`, `IsE₁E₂Matrix`, `remark_2_5_example`: special bicomplex matrices
  with entries in `I₁`, `I₂`, and `I₁ ∪ I₂ = O₂`.
- `IsSubmatrix`, `IsSubmatrix.matProj₁`, `IsSubmatrix.matProj₂`, `remark_2_7_example`: order-
  preserving submatrices and projection compatibility.
- `HasNonsingularChainFrom`, `HasNonsingularSubmatrixChain`, `bicomplexRank`: the bicomplex
  matrix rank `ρ(A)` defined via nested chains of non-singular square submatrices.
- `bicomplexRank_eq_zero_iff_isE₁E₂Matrix`: `ρ(A) = 0` iff `A` is an `e₁e₂`-matrix.
- `bicomplexRank_le_min_proj_rank`, `isNonsingular_iff_proj_rank_eq`,
  `proj_rank_eq_of_bicomplexRank_eq_rows`, `proj_rank_eq_of_bicomplexRank_eq_cols`,
  `remark_2_17_example`: comparison between `ρ(A)` and the complex ranks of `1_A` and `2_A`.
- `bicomplexRank_eq_of_isNonsingular_entries_le_three`: full rank `ρ(A) = n` for non-singular
  `n × n` matrices (`n ≤ 3`) with all entries non-singular.

## Source correspondence

Source: `main.tex` (`arXiv:2412.05682`), Section 2.

- `\label{th12}`, Remark 2.5: `IsE₁Matrix`, `IsE₂Matrix`,
  `IsE₁E₂Matrix`, `IsE₁Matrix.isE₁E₂Matrix`, `IsE₂Matrix.isE₁E₂Matrix`, `remark_2_5_example`.
- `\label{th15}`, Remark 2.7: `IsSubmatrix`, `IsSubmatrix.matProj₁`, `IsSubmatrix.matProj₂`,
  `remark_2_7_example`.
- `\label{th17}`, Remark 2.9: `HasNonsingularChainFrom`,
  `HasNonsingularSubmatrixChain`, `bicomplexRank`, `bicomplexRank_eq_iff`,
  `bicomplexRank_le_min`, `remark_2_9_part1`, `remark_2_9_part3_fwd`,
  `remark_2_9_part3_counterexample`, `remark_2_9_part4_counterexample`.
- Theorem 2.10: `bicomplexRank_eq_zero_iff_isE₁E₂Matrix`.
- `\label{th18}`, Remark 2.14: `bicomplexRank_le_min_proj_rank`, `remark_2_14`.
- `\label{th21}`: `isNonsingular_iff_proj_rank_eq`.
- `\label{th22}`, Remark 2.17: `proj_rank_eq_of_bicomplexRank_eq_rows`,
  `proj_rank_eq_of_bicomplexRank_eq_cols`, `remark_2_17_example`.
- `\label{th37}`: `bicomplexRank_eq_of_isNonsingular_entries_le_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05682

section SpecialIdempotentMatrices

/-- A bicomplex matrix `A` is an `e₁`-matrix if every entry lies in `I₁ = ⟨e₁⟩`. -/
def IsE₁Matrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : Prop :=
  ∀ i j, A i j ∈ principalIdealE₁

/-- A bicomplex matrix `A` is an `e₂`-matrix if every entry lies in `I₂ = ⟨e₂⟩`. -/
def IsE₂Matrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : Prop :=
  ∀ i j, A i j ∈ principalIdealE₂

/-- A bicomplex matrix `A` is an `e₁e₂`-matrix if every entry lies in `I₁ ∪ I₂`. -/
def IsE₁E₂Matrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : Prop :=
  ∀ i j, A i j ∈ (principalIdealE₁ : Set Bicomplex) ∪ (principalIdealE₂ : Set Bicomplex)

/-- `A` is an `e₁`-matrix iff `matProj₂ A = 0`. -/
theorem isE₁Matrix_iff_matProj₂_eq_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    IsE₁Matrix A ↔ matProj₂ A = 0 := by
  simp only [IsE₁Matrix, mem_principalIdealE₁_iff]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ ?_⟩
  have hij := congrFun (congrFun h i) j
  simpa using hij

/-- `A` is an `e₂`-matrix iff `matProj₁ A = 0`. -/
theorem isE₂Matrix_iff_matProj₁_eq_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    IsE₂Matrix A ↔ matProj₁ A = 0 := by
  simp only [IsE₂Matrix, mem_principalIdealE₂_iff]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ ?_⟩
  have hij := congrFun (congrFun h i) j
  simpa using hij

/-- `A` is an `e₁e₂`-matrix iff every entry of `A` is singular (`∈ O₂`). -/
theorem isE₁E₂Matrix_iff_singular {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    IsE₁E₂Matrix A ↔ ∀ i j, A i j ∈ singularSet := by
  simp only [IsE₁E₂Matrix, mem_singularSet_iff_mem_union_principalIdeals]

/-- Every `e₁`-matrix is an `e₁e₂`-matrix. -/
theorem IsE₁Matrix.isE₁E₂Matrix {n m : ℕ} {A : Matrix (Fin n) (Fin m) Bicomplex}
    (hA : IsE₁Matrix A) : IsE₁E₂Matrix A :=
  fun i j ↦ Or.inl (hA i j)

/-- Every `e₂`-matrix is an `e₁e₂`-matrix. -/
theorem IsE₂Matrix.isE₁E₂Matrix {n m : ℕ} {A : Matrix (Fin n) (Fin m) Bicomplex}
    (hA : IsE₂Matrix A) : IsE₁E₂Matrix A :=
  fun i j ↦ Or.inr (hA i j)

/-- Counterexample matrix `![![e₁, e₂], ![e₂, e₁]]` from Remark 2.5. -/
noncomputable def remark_2_5_matrix : Matrix (Fin 2) (Fin 2) Bicomplex :=
  !![idemE₁, idemE₂; idemE₂, idemE₁]

/-- Remark 2.5: `![![e₁, e₂], ![e₂, e₁]]` is an `e₁e₂`-matrix, yet neither an `e₁`-matrix
nor an `e₂`-matrix. -/
theorem remark_2_5_example :
    IsE₁E₂Matrix remark_2_5_matrix ∧
      ¬IsE₁Matrix remark_2_5_matrix ∧ ¬IsE₂Matrix remark_2_5_matrix := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [remark_2_5_matrix]
  · intro h1
    have h01 := h1 0 1
    simp [remark_2_5_matrix] at h01
  · intro h2
    have h00 := h2 0 0
    simp [remark_2_5_matrix] at h00

end SpecialIdempotentMatrices

section Submatrices

/-- `B` is a submatrix of `A` (`B ≼ A`) if `B` is obtained from `A` by selecting strictly
monotone row and column index subsets. -/
def IsSubmatrix {p q n m : ℕ} {α : Type*}
    (B : Matrix (Fin p) (Fin q) α) (A : Matrix (Fin n) (Fin m) α) : Prop :=
  ∃ (r : Fin p → Fin n) (c : Fin q → Fin m),
    StrictMono r ∧ StrictMono c ∧ B = A.submatrix r c

/-- Unfolding characterization of `IsSubmatrix`. -/
theorem isSubmatrix_iff {p q n m : ℕ} {α : Type*}
    (B : Matrix (Fin p) (Fin q) α) (A : Matrix (Fin n) (Fin m) α) :
    IsSubmatrix B A ↔
      ∃ (r : Fin p → Fin n) (c : Fin q → Fin m),
        StrictMono r ∧ StrictMono c ∧ B = A.submatrix r c :=
  Iff.rfl

/-- Every matrix is a submatrix of itself. -/
theorem IsSubmatrix.refl {n m : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin m) α) :
    IsSubmatrix A A :=
  ⟨id, id, strictMono_id, strictMono_id, rfl⟩

/-- Transitivity of the submatrix relation. -/
theorem IsSubmatrix.trans {p q k l n m : ℕ} {α : Type*}
    {C : Matrix (Fin p) (Fin q) α} {B : Matrix (Fin k) (Fin l) α}
    {A : Matrix (Fin n) (Fin m) α}
    (hCB : IsSubmatrix C B) (hBA : IsSubmatrix B A) : IsSubmatrix C A := by
  rcases hCB with ⟨r₁, c₁, hr₁, hc₁, rfl⟩
  rcases hBA with ⟨r₂, c₂, hr₂, hc₂, rfl⟩
  exact ⟨r₂ ∘ r₁, c₂ ∘ c₁, hr₂.comp hr₁, hc₂.comp hc₁, by simp [Matrix.submatrix_submatrix]⟩

/-- A `p × q` submatrix of an `n × m` matrix satisfies `p ≤ n`. -/
theorem IsSubmatrix.le_rows {p q n m : ℕ} {α : Type*}
    {B : Matrix (Fin p) (Fin q) α} {A : Matrix (Fin n) (Fin m) α}
    (h : IsSubmatrix B A) : p ≤ n := by
  rcases h with ⟨r, _, hr, _, _⟩
  simpa using Fintype.card_le_of_injective r hr.injective

/-- A `p × q` submatrix of an `n × m` matrix satisfies `q ≤ m`. -/
theorem IsSubmatrix.le_cols {p q n m : ℕ} {α : Type*}
    {B : Matrix (Fin p) (Fin q) α} {A : Matrix (Fin n) (Fin m) α}
    (h : IsSubmatrix B A) : q ≤ m := by
  rcases h with ⟨_, c, _, hc, _⟩
  simpa using Fintype.card_le_of_injective c hc.injective

/-- Theorem 2.6: If `B` is a submatrix of `A`, then `1_B` is a submatrix
of `1_A`. -/
theorem IsSubmatrix.matProj₁ {p q n m : ℕ}
    {B : Matrix (Fin p) (Fin q) Bicomplex} {A : Matrix (Fin n) (Fin m) Bicomplex}
    (h : IsSubmatrix B A) : IsSubmatrix (matProj₁ B) (matProj₁ A) := by
  rcases h with ⟨r, c, hr, hc, rfl⟩
  exact ⟨r, c, hr, hc, rfl⟩

/-- Theorem 2.6: If `B` is a submatrix of `A`, then `2_B` is a submatrix
of `2_A`. -/
theorem IsSubmatrix.matProj₂ {p q n m : ℕ}
    {B : Matrix (Fin p) (Fin q) Bicomplex} {A : Matrix (Fin n) (Fin m) Bicomplex}
    (h : IsSubmatrix B A) : IsSubmatrix (matProj₂ B) (matProj₂ A) := by
  rcases h with ⟨r, c, hr, hc, rfl⟩
  exact ⟨r, c, hr, hc, rfl⟩

/-- Ambient `3 × 3` matrix `A` from Remark 2.7. -/
noncomputable def remark_2_7_A : Matrix (Fin 3) (Fin 3) Bicomplex :=
  !![1, idemE₁, 0; idemE₁, idemE₂, idemE₁; 0, 0, 1]

/-- Candidate `2 × 2` matrix `B = !![1, e₁; 0, e₂]` from Remark 2.7. -/
noncomputable def remark_2_7_B : Matrix (Fin 2) (Fin 2) Bicomplex :=
  !![1, idemE₁; 0, idemE₂]

/-- Remark 2.7: `1_B` and `2_B` are submatrices of `1_A` and `2_A`, respectively, yet `B`
is not a submatrix of `A`. -/
theorem remark_2_7_example :
    IsSubmatrix (matProj₁ remark_2_7_B) (matProj₁ remark_2_7_A) ∧
      IsSubmatrix (matProj₂ remark_2_7_B) (matProj₂ remark_2_7_A) ∧
      ¬IsSubmatrix remark_2_7_B remark_2_7_A := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨![0, 2], ![0, 1], ?_, ?_, ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_7_A, remark_2_7_B]
  · refine ⟨![0, 1], ![0, 1], ?_, ?_, ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_7_A, remark_2_7_B]
  · rintro ⟨r, c, hr, hc, hB⟩
    have hr01 : r 0 < r 1 := hr (by decide : (0 : Fin 2) < 1)
    have hc01 : c 0 < c 1 := hc (by decide : (0 : Fin 2) < 1)
    have h00 : remark_2_7_B 0 0 = remark_2_7_A (r 0) (c 0) := congrFun (congrFun hB 0) 0
    have h11 : remark_2_7_B 1 1 = remark_2_7_A (r 1) (c 1) := congrFun (congrFun hB 1) 1
    simp only [remark_2_7_B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h11
    have h1e2 : (1 : Bicomplex) ≠ idemE₂ := by
      intro h
      have hp := congrArg proj₁ h
      simp at hp
    have he1e2 : idemE₁ ≠ idemE₂ := by
      intro h
      have hp := congrArg proj₁ h
      simp at hp
    have h0e2 : (0 : Bicomplex) ≠ idemE₂ := by
      intro h
      have hp := congrArg proj₂ h
      simp at hp
    have hr1 : r 1 = 1 ∧ c 1 = 1 := by
      have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
      rcases h3 (r 1) with hr | hr | hr <;> rcases h3 (c 1) with hc' | hc' | hc'
      all_goals rw [hr, hc'] at h11
      all_goals simp only [remark_2_7_A, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h11
      all_goals first
        | exact ⟨hr, hc'⟩
        | exact absurd h11 h1e2.symm
        | exact absurd h11 he1e2.symm
        | exact absurd h11 h0e2.symm
    have h10 : remark_2_7_B 1 0 = remark_2_7_A (r 1) (c 0) := congrFun (congrFun hB 1) 0
    rw [hr1.1] at h10
    have hc0_lt : c 0 < 1 := hr1.2 ▸ hc01
    have hc0 : c 0 = 0 := Fin.ext (by omega)
    rw [hc0] at h10
    simp only [remark_2_7_B, remark_2_7_A, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    exact h0e2 (by
      have hp := congrArg proj₁ h10
      simp at hp)

end Submatrices

section BicomplexRankDefinition

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  ext i
  have hle : i.val ≤ (f i).val := hf.id_le i
  have hge : ∀ k (j : Fin n), n - j.val ≤ k → (f j).val ≤ j.val := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      by_cases htop : j.val + 1 = n
      · have := (f j).isLt; omega
      · have hj1 : j.val + 1 < n := by omega
        have hstep : f j < f ⟨j.val + 1, hj1⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
        have hih := ih ⟨j.val + 1, hj1⟩ (by simp; omega)
        simp only at hih
        change (f j).val < (f ⟨j.val + 1, hj1⟩).val at hstep
        omega
  exact Nat.le_antisymm (hge n i (by omega)) hle

/-- Recursive predicate expressing that a `k × k` bicomplex matrix `B` admits a nested chain
`B₁ ≼ B₂ ≼ ⋯ ≼ B_k = B` of non-singular square submatrices of orders `1, 2, …, k`. -/
def HasNonsingularChainFrom : {k : ℕ} → Matrix (Fin k) (Fin k) Bicomplex → Prop
  | 0, _ => True
  | 1, B => IsNonsingularBicomplexMatrix B
  | k + 2, B =>
    IsNonsingularBicomplexMatrix B ∧
      ∃ B' : Matrix (Fin (k + 1)) (Fin (k + 1)) Bicomplex,
        IsSubmatrix B' B ∧ HasNonsingularChainFrom B'

/-- `HasNonsingularSubmatrixChain A r` holds when `r ≥ 1` and `A` admits a nested chain
`B₁ ≼ B₂ ≼ ⋯ ≼ B_r ≼ A` of non-singular square submatrices of orders `1, …, r`. -/
def HasNonsingularSubmatrixChain {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) Bicomplex) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∃ B : Matrix (Fin r) (Fin r) Bicomplex, IsSubmatrix B A ∧ HasNonsingularChainFrom B

/-- Characterization of `HasNonsingularChainFrom` for `1 × 1` bicomplex matrices. -/
theorem hasNonsingularChainFrom_one_iff (B : Matrix (Fin 1) (Fin 1) Bicomplex) :
    HasNonsingularChainFrom B ↔ IsNonsingularBicomplexMatrix B :=
  Iff.rfl

/-- Characterization of `HasNonsingularChainFrom` for `2 × 2` bicomplex matrices. -/
theorem hasNonsingularChainFrom_two_iff (B : Matrix (Fin 2) (Fin 2) Bicomplex) :
    HasNonsingularChainFrom B ↔
      IsNonsingularBicomplexMatrix B ∧
        ∃ B' : Matrix (Fin 1) (Fin 1) Bicomplex,
          IsSubmatrix B' B ∧ IsNonsingularBicomplexMatrix B' :=
  Iff.rfl

/-- Unfolding characterization of `HasNonsingularSubmatrixChain`. -/
theorem hasNonsingularSubmatrixChain_iff {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) Bicomplex) (r : ℕ) :
    HasNonsingularSubmatrixChain A r ↔
      1 ≤ r ∧ ∃ B : Matrix (Fin r) (Fin r) Bicomplex, IsSubmatrix B A ∧ HasNonsingularChainFrom B :=
  Iff.rfl

/-- Any non-empty chain `HasNonsingularChainFrom B` (`k ≥ 1`) implies `B` is non-singular. -/
theorem HasNonsingularChainFrom.isNonsingular {k : ℕ} (hk : 1 ≤ k)
    {B : Matrix (Fin k) (Fin k) Bicomplex} (hB : HasNonsingularChainFrom B) :
    IsNonsingularBicomplexMatrix B := by
  rcases k with _ | _ | k
  · omega
  · exact hB
  · exact hB.1

/-- Any chain of length `r` in an `n × m` matrix satisfies `r ≤ min n m`. -/
theorem HasNonsingularSubmatrixChain.le_min {n m r : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (h : HasNonsingularSubmatrixChain A r) :
    r ≤ min n m := by
  rcases h with ⟨_, _, hBA, _⟩
  exact _root_.le_min hBA.le_rows hBA.le_cols

/-- A chain of length `r + 1` (`r ≥ 1`) restricts to a chain of length `r`. -/
theorem HasNonsingularSubmatrixChain.of_succ {n m r : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (hr : 1 ≤ r)
    (h : HasNonsingularSubmatrixChain A (r + 1)) :
    HasNonsingularSubmatrixChain A r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rcases h with ⟨_, B, hBA, _, B', hB'B, hB'⟩
  exact ⟨Nat.le_add_left 1 k, B', hB'B.trans hBA, hB'⟩

/-- Downward closure of `HasNonsingularSubmatrixChain A r` for `1 ≤ r₁ ≤ r₂`. -/
theorem HasNonsingularSubmatrixChain.of_le {n m r₁ r₂ : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (h₁ : 1 ≤ r₁) (h₁₂ : r₁ ≤ r₂)
    (h : HasNonsingularSubmatrixChain A r₂) :
    HasNonsingularSubmatrixChain A r₁ := by
  induction r₂ with
  | zero => omega
  | succ k ih =>
    rcases Nat.of_le_succ h₁₂ with hle | rfl
    · exact ih hle (h.of_succ (by omega))
    · exact h

/-- Monotonicity of `HasNonsingularSubmatrixChain` along submatrices. -/
theorem HasNonsingularSubmatrixChain.of_submatrix {p q n m r : ℕ}
    {B : Matrix (Fin p) (Fin q) Bicomplex} {A : Matrix (Fin n) (Fin m) Bicomplex}
    (hBA : IsSubmatrix B A) (hr : HasNonsingularSubmatrixChain B r) :
    HasNonsingularSubmatrixChain A r := by
  rcases hr with ⟨hr1, M, hMB, hM⟩
  exact ⟨hr1, M, hMB.trans hBA, hM⟩

/-- Definition 2.8: The bicomplex rank `ρ(A)` of `A ∈ ℂ₂^{n × m}` is the
largest order `r` of a nested chain of non-singular square submatrices `B₁ ≼ ⋯ ≼ B_r ≼ A`,
or `0` if no non-singular `1 × 1` submatrix exists. -/
noncomputable def bicomplexRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : ℕ := by
  classical
  exact ((Finset.range (min n m + 1)).filter
    (fun r ↦ r = 0 ∨ HasNonsingularSubmatrixChain A r)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Or.inl rfl⟩⟩

/-- Remark 2.9(2): `ρ(A) ≤ min n m`. -/
theorem bicomplexRank_le_min {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    bicomplexRank A ≤ min n m := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (min n m + 1)).filter
      (fun r ↦ r = 0 ∨ HasNonsingularSubmatrixChain A r))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Or.inl rfl⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  exact Nat.lt_succ_iff.mp hmem.1

/-- For `1 ≤ r`, `r ≤ ρ(A)` iff `HasNonsingularSubmatrixChain A r`. -/
theorem le_bicomplexRank_iff {n m r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin m) Bicomplex) :
    r ≤ bicomplexRank A ↔ HasNonsingularSubmatrixChain A r := by
  classical
  let S := (Finset.range (min n m + 1)).filter
    (fun k ↦ k = 0 ∨ HasNonsingularSubmatrixChain A k)
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Or.inl rfl⟩⟩
  constructor
  · intro hle
    have hmax := Finset.max'_mem S hS
    change bicomplexRank A ∈ S at hmax
    rw [Finset.mem_filter] at hmax
    rcases hmax.2 with h0 | hchain
    · omega
    · exact hchain.of_le hr hle
  · intro hchain
    have hmem : r ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hchain.le_min), Or.inr hchain⟩
    exact Finset.le_max' S r hmem

/-- `ρ(A) = 0` iff `A` has no non-singular submatrix chain of order `r ≥ 1`. -/
theorem bicomplexRank_eq_zero_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    bicomplexRank A = 0 ↔ ∀ r ≥ 1, ¬HasNonsingularSubmatrixChain A r := by
  constructor
  · intro h0 r hr hchain
    have hle := (le_bicomplexRank_iff hr A).mpr hchain
    omega
  · intro hno
    by_contra hne
    have h1 : 1 ≤ bicomplexRank A := Nat.one_le_iff_ne_zero.mpr hne
    exact hno (bicomplexRank A) h1 ((le_bicomplexRank_iff h1 A).mp le_rfl)

/-- Exact characterization of `ρ(A) = r` (`r ≥ 1`) matching Definition 2.8. -/
theorem bicomplexRank_eq_iff {n m r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin m) Bicomplex) :
    bicomplexRank A = r ↔
      HasNonsingularSubmatrixChain A r ∧ ∀ t > r, ¬HasNonsingularSubmatrixChain A t := by
  constructor
  · rintro rfl
    refine ⟨(le_bicomplexRank_iff hr A).mp le_rfl, fun t ht hchain ↦ ?_⟩
    have hle := (le_bicomplexRank_iff (by omega : 1 ≤ t) A).mpr hchain
    omega
  · rintro ⟨hchain, hmax⟩
    have hge : r ≤ bicomplexRank A := (le_bicomplexRank_iff hr A).mpr hchain
    have hle : bicomplexRank A ≤ r := by
      by_contra hgt
      push Not at hgt
      exact hmax (bicomplexRank A) hgt
        ((le_bicomplexRank_iff (by omega : 1 ≤ bicomplexRank A) A).mp le_rfl)
    omega

/-- Monotonicity of `bicomplexRank` on submatrices. -/
theorem bicomplexRank_submatrix_le {p q n m : ℕ}
    {B : Matrix (Fin p) (Fin q) Bicomplex} {A : Matrix (Fin n) (Fin m) Bicomplex}
    (hBA : IsSubmatrix B A) : bicomplexRank B ≤ bicomplexRank A := by
  rcases Nat.eq_zero_or_pos (bicomplexRank B) with h0 | hpos
  · simp [h0]
  · rw [le_bicomplexRank_iff hpos A]
    exact ((le_bicomplexRank_iff hpos B).mp le_rfl).of_submatrix hBA

/-- Remark 2.9(1): If `ρ(A) = r ≥ 1`, there exists a non-singular `r × r` submatrix `B ≼ A`
with `ρ(B) = r`, and every `t × t` submatrix `B' ≼ A` with `t > r` satisfies `ρ(B') ≤ r`. -/
theorem remark_2_9_part1 {n m r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin m) Bicomplex} (hA : bicomplexRank A = r) :
    (∃ B : Matrix (Fin r) (Fin r) Bicomplex,
        IsSubmatrix B A ∧ IsNonsingularBicomplexMatrix B ∧ bicomplexRank B = r) ∧
      (∀ (t : ℕ) (B' : Matrix (Fin t) (Fin t) Bicomplex),
        t > r → IsSubmatrix B' A → bicomplexRank B' ≤ r) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨_, B, hBA, hchain⟩, _⟩ := (bicomplexRank_eq_iff hr A).mp hA
    refine ⟨B, hBA, hchain.isNonsingular hr, ?_⟩
    have hle : bicomplexRank B ≤ r := by simpa using bicomplexRank_le_min B
    have hge : r ≤ bicomplexRank B :=
      (le_bicomplexRank_iff hr B).mpr ⟨hr, B, IsSubmatrix.refl B, hchain⟩
    omega
  · intro t B' _ hB'A
    calc
      bicomplexRank B' ≤ bicomplexRank A := bicomplexRank_submatrix_le hB'A
      _ = r := hA

/-- Remark 2.9(3), forward implication: If `A ∈ ℂ₂^{n × n}` and `ρ(A) = n` (`n ≥ 1`), then
`A` is non-singular (`det(A) ∉ O₂`). -/
theorem remark_2_9_part3_fwd {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) Bicomplex} (hA : bicomplexRank A = n) :
    IsNonsingularBicomplexMatrix A := by
  obtain ⟨B, hBA, hB, _⟩ := (remark_2_9_part1 hn hA).1
  rcases hBA with ⟨r, c, hr, hc, rfl⟩
  have hr_eq : r = id := strictMono_fin_eq_id hr
  have hc_eq : c = id := strictMono_fin_eq_id hc
  subst hr_eq hc_eq
  simpa using hB

/-- Theorem 2.10: `ρ(A) = 0` if and only if `A` is an `e₁e₂`-matrix. -/
theorem bicomplexRank_eq_zero_iff_isE₁E₂Matrix {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) Bicomplex) :
    bicomplexRank A = 0 ↔ IsE₁E₂Matrix A := by
  rw [bicomplexRank_eq_zero_iff, isE₁E₂Matrix_iff_singular]
  constructor
  · intro hno p s
    by_contra hp
    have h1 : HasNonsingularSubmatrixChain A 1 := by
      refine ⟨le_rfl, Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ A p s), ?_, ?_⟩
      · exact ⟨fun _ ↦ p, fun _ ↦ s, fun a b hab ↦ by omega, fun a b hab ↦ by omega, rfl⟩
      · rw [HasNonsingularChainFrom, isNonsingularBicomplexMatrix_iff_isUnit, Matrix.det_fin_one,
          isUnit_bicomplex_iff]
        rw [mem_singularSet_iff, not_or] at hp
        exact hp
    exact hno 1 le_rfl h1
  · intro hsing r hr ⟨_, B, hBA, hchain⟩
    have h1 : HasNonsingularSubmatrixChain A 1 :=
      (HasNonsingularSubmatrixChain.of_le le_rfl hr ⟨hr, B, hBA, hchain⟩)
    rcases h1 with ⟨_, B₁, ⟨row, col, _, _, rfl⟩, hB₁⟩
    rw [HasNonsingularChainFrom, isNonsingularBicomplexMatrix_iff_isUnit, Matrix.det_fin_one,
      isUnit_bicomplex_iff] at hB₁
    have hsing0 := hsing (row 0) (col 0)
    rw [mem_singularSet_iff] at hsing0
    rcases hsing0 with h1 | h2
    · exact hB₁.1 h1
    · exact hB₁.2 h2

/-- Remark 2.9(3), counterexample: `![![e₁, e₂], ![e₂, e₁]]` has `ρ(A) = 0` yet `det(A) ∉ O₂`. -/
theorem remark_2_9_part3_counterexample :
    bicomplexRank remark_2_5_matrix = 0 ∧
      IsNonsingularBicomplexMatrix remark_2_5_matrix := by
  refine ⟨(bicomplexRank_eq_zero_iff_isE₁E₂Matrix _).mpr remark_2_5_example.1, ?_⟩
  rw [isNonsingular_iff_det_proj_ne_zero]
  constructor
  · have h1 : matProj₁ remark_2_5_matrix = !![(1 : ℂ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_5_matrix]
    rw [h1, Matrix.det_fin_two]
    norm_num
  · have h2 : matProj₂ remark_2_5_matrix = !![(0 : ℂ), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_5_matrix]
    rw [h2, Matrix.det_fin_two]
    norm_num

/-- Remark 2.9(4), counterexample: `ρ(A) = 0` does not imply `A = 0`. -/
theorem remark_2_9_part4_counterexample :
    bicomplexRank remark_2_5_matrix = 0 ∧ remark_2_5_matrix ≠ 0 := by
  refine ⟨remark_2_9_part3_counterexample.1, ?_⟩
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp only [remark_2_5_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.zero_apply] at h00
  exact idemE₁_ne_zero h00

end BicomplexRankDefinition

section RankBoundsAndDeterminant

/-- A complex `n × n` matrix has rank `n` iff its determinant is nonzero. -/
theorem complex_mat_rank_eq_iff_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.rank = n ↔ M.det ≠ 0 := by
  constructor
  · intro hrank
    have hli : LinearIndependent ℂ M.col := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
        ← Matrix.rank_eq_finrank_span_cols, hrank, Fintype.card_fin]
    have hspan : Submodule.span ℂ (Set.range M.col) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_pi, Fintype.card_fin]
    have hsurj : Function.Surjective (Matrix.mulVecLin M) := by
      rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin, hspan]
    have hinj : Function.Injective (Matrix.mulVecLin M) :=
      LinearMap.injective_iff_surjective.mpr hsurj
    let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
      LinearEquiv.ofBijective (Matrix.mulVecLin M) ⟨hinj, hsurj⟩
    let N : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M * N = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun w ↦ e.apply_symm_apply w
    have hdet : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  · intro hdet
    simpa using Matrix.rank_of_det_ne_zero hdet

/-- Theorem 2.13: `ρ(A) ≤ min(ρ(1_A), ρ(2_A))`. -/
theorem bicomplexRank_le_min_proj_rank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    bicomplexRank A ≤ min (matProj₁ A).rank (matProj₂ A).rank := by
  rcases Nat.eq_zero_or_pos (bicomplexRank A) with h0 | hpos
  · simp [h0]
  · obtain ⟨B, hBA, hB, _⟩ := (remark_2_9_part1 hpos rfl).1
    rw [isNonsingular_iff_det_proj_ne_zero] at hB
    have hr1 : (matProj₁ B).rank = bicomplexRank A :=
      (complex_mat_rank_eq_iff_det_ne_zero _).mpr hB.1
    have hr2 : (matProj₂ B).rank = bicomplexRank A :=
      (complex_mat_rank_eq_iff_det_ne_zero _).mpr hB.2
    rcases hBA.matProj₁ with ⟨r₁, c₁, _, _, h1⟩
    rcases hBA.matProj₂ with ⟨r₂, c₂, _, _, h2⟩
    have hle1 : (matProj₁ B).rank ≤ (matProj₁ A).rank := h1 ▸ Matrix.rank_submatrix_le _ r₁ c₁
    have hle2 : (matProj₂ B).rank ≤ (matProj₂ A).rank := h2 ▸ Matrix.rank_submatrix_le _ r₂ c₂
    exact le_min (hr1 ▸ hle1) (hr2 ▸ hle2)

/-- Remark 2.14: `ρ(A) ≤ ρ(1_A)` and `ρ(A) ≤ ρ(2_A)`. -/
theorem remark_2_14 {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    bicomplexRank A ≤ (matProj₁ A).rank ∧ bicomplexRank A ≤ (matProj₂ A).rank :=
  ⟨(bicomplexRank_le_min_proj_rank A).trans (min_le_left _ _),
   (bicomplexRank_le_min_proj_rank A).trans (min_le_right _ _)⟩

/-- Theorem 2.15: A square bicomplex matrix `A ∈ ℂ₂^{n × n}` is non-singular
iff `ρ(1_A) = n` and `ρ(2_A) = n`. -/
theorem isNonsingular_iff_proj_rank_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsNonsingularBicomplexMatrix A ↔ (matProj₁ A).rank = n ∧ (matProj₂ A).rank = n := by
  rw [isNonsingular_iff_det_proj_ne_zero, complex_mat_rank_eq_iff_det_ne_zero,
    complex_mat_rank_eq_iff_det_ne_zero]

/-- Corollary 2.16, row case: If `A ∈ ℂ₂^{n × m}` and `ρ(A) = n`, then
`ρ(1_A) = n` and `ρ(2_A) = n`. -/
theorem proj_rank_eq_of_bicomplexRank_eq_rows {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (hA : bicomplexRank A = n) :
    (matProj₁ A).rank = n ∧ (matProj₂ A).rank = n := by
  obtain ⟨h1, h2⟩ := remark_2_14 A
  refine ⟨le_antisymm (Matrix.rank_le_height (matProj₁ A)) ?_,
          le_antisymm (Matrix.rank_le_height (matProj₂ A)) ?_⟩
  · calc n = bicomplexRank A := hA.symm
      _ ≤ (matProj₁ A).rank := h1
  · calc n = bicomplexRank A := hA.symm
      _ ≤ (matProj₂ A).rank := h2

/-- Corollary 2.16, column case: If `A ∈ ℂ₂^{n × m}` and `ρ(A) = m`, then
`ρ(1_A) = m` and `ρ(2_A) = m`. -/
theorem proj_rank_eq_of_bicomplexRank_eq_cols {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (hA : bicomplexRank A = m) :
    (matProj₁ A).rank = m ∧ (matProj₂ A).rank = m := by
  obtain ⟨h1, h2⟩ := remark_2_14 A
  refine ⟨le_antisymm (Matrix.rank_le_width (matProj₁ A)) ?_,
          le_antisymm (Matrix.rank_le_width (matProj₂ A)) ?_⟩
  · calc m = bicomplexRank A := hA.symm
      _ ≤ (matProj₁ A).rank := h1
  · calc m = bicomplexRank A := hA.symm
      _ ≤ (matProj₂ A).rank := h2

/-- Counterexample `2 × 3` matrix from Remark 2.17. -/
noncomputable def remark_2_17_matrix : Matrix (Fin 2) (Fin 3) Bicomplex :=
  !![idemE₁, idemE₂, 0; idemE₂, idemE₁, (6 : Bicomplex)]

/-- Remark 2.17: `remark_2_17_matrix` satisfies `ρ(1_A) = ρ(2_A) = 2`, yet `ρ(A) = 1`. -/
theorem remark_2_17_example :
    (matProj₁ remark_2_17_matrix).rank = 2 ∧
      (matProj₂ remark_2_17_matrix).rank = 2 ∧
      bicomplexRank remark_2_17_matrix = 1 := by
  have h1_sub : ((matProj₁ remark_2_17_matrix).submatrix id ![0, 1]).det ≠ 0 := by
    have hm : (matProj₁ remark_2_17_matrix).submatrix id ![0, 1] = !![(1 : ℂ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_17_matrix]
    rw [hm, Matrix.det_fin_two]
    norm_num
  have h2_sub : ((matProj₂ remark_2_17_matrix).submatrix id ![0, 1]).det ≠ 0 := by
    have hm : (matProj₂ remark_2_17_matrix).submatrix id ![0, 1] = !![(0 : ℂ), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_17_matrix]
    rw [hm, Matrix.det_fin_two]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hge : 2 ≤ (matProj₁ remark_2_17_matrix).rank := by
      calc 2 = ((matProj₁ remark_2_17_matrix).submatrix id ![0, 1]).rank :=
            ((complex_mat_rank_eq_iff_det_ne_zero _).mpr h1_sub).symm
        _ ≤ (matProj₁ remark_2_17_matrix).rank := Matrix.rank_submatrix_le _ _ _
    exact le_antisymm (Matrix.rank_le_height _) hge
  · have hge : 2 ≤ (matProj₂ remark_2_17_matrix).rank := by
      calc 2 = ((matProj₂ remark_2_17_matrix).submatrix id ![0, 1]).rank :=
            ((complex_mat_rank_eq_iff_det_ne_zero _).mpr h2_sub).symm
        _ ≤ (matProj₂ remark_2_17_matrix).rank := Matrix.rank_submatrix_le _ _ _
    exact le_antisymm (Matrix.rank_le_height _) hge
  · rw [bicomplexRank_eq_iff le_rfl]
    have hs6 : (6 : Bicomplex) = algebraMap ℂ Bicomplex 6 :=
      (map_ofNat (algebraMap ℂ Bicomplex) 6).symm
    refine ⟨?_, ?_⟩
    · refine ⟨le_rfl, Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (6 : Bicomplex)), ?_, ?_⟩
      · exact ⟨fun _ ↦ 1, fun _ ↦ 2, fun a b hab ↦ by omega, fun a b hab ↦ by omega, rfl⟩
      · rw [HasNonsingularChainFrom, isNonsingular_iff_det_proj_ne_zero]
        simp [hs6]
    · intro t ht ⟨_, B, hBA, hchain⟩
      have hle2 : t ≤ 2 := by simpa using hBA.le_rows
      have ht2 : t = 2 := by omega
      subst ht2
      rcases hBA with ⟨r, c, hr, hc, rfl⟩
      have hr_eq : r = id := strictMono_fin_eq_id hr
      subst hr_eq
      rcases hchain with ⟨hBns, B₁, ⟨r₁, c₁, _, _, rfl⟩, hB₁⟩
      rw [HasNonsingularChainFrom, isNonsingularBicomplexMatrix_iff_isUnit, Matrix.det_fin_one,
        Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq] at hB₁
      have h00 : remark_2_17_matrix (r₁ 0) (c (c₁ 0)) ∉ singularSet := by
        rw [mem_singularSet_iff, not_or, ← isUnit_bicomplex_iff]
        exact hB₁
      have hc0 : c (c₁ 0) = 2 := by
        have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
        have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
        rcases h2 (r₁ 0) with hr | hr <;> rcases h3 (c (c₁ 0)) with hc' | hc' | hc'
        all_goals rw [hr, hc'] at h00
        all_goals simp only [remark_2_17_matrix, mem_singularSet_iff, hs6, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, proj₁_idemE₁, proj₁_idemE₂, proj₂_idemE₁, proj₂_idemE₂,
          true_or, or_true, not_true_eq_false] at h00
        all_goals exact hc'
      have hc_eq : c = ![0, 2] ∨ c = ![1, 2] := by
        have hc01 : (c 0).val < (c 1).val := hc (by decide : (0 : Fin 2) < 1)
        rcases hi : c₁ 0 with ⟨_ | _ | k, hk⟩
        · have hc0' : c 0 = 2 := by simpa [hi] using hc0
          have hc1_lt := (c 1).isLt
          have h0_val : (c 0).val = 2 := congrArg Fin.val hc0'
          omega
        · have hc1' : c 1 = 2 := by simpa [hi] using hc0
          have h1_val : (c 1).val = 2 := congrArg Fin.val hc1'
          have hc0_lt : (c 0).val < 2 := by omega
          have h0_cases : c 0 = 0 ∨ c 0 = 1 := by
            by_cases h0z : (c 0).val = 0
            · exact Or.inl (Fin.ext h0z)
            · exact Or.inr (Fin.ext (by omega))
          rcases h0_cases with h0z | h0o
          · left; ext x; fin_cases x <;> simp [h0z, hc1']
          · right; ext x; fin_cases x <;> simp [h0o, hc1']
        · simp only [Nat.zero_add] at hk
          omega
      rw [isNonsingular_iff_det_proj_ne_zero] at hBns
      rcases hc_eq with rfl | rfl
      · apply hBns.2
        have hm : matProj₂ (remark_2_17_matrix.submatrix id ![0, 2]) = !![(0 : ℂ), 0; 1, 6] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_17_matrix, hs6]
        rw [hm, Matrix.det_fin_two]
        norm_num
      · apply hBns.1
        have hm : matProj₁ (remark_2_17_matrix.submatrix id ![1, 2]) = !![(0 : ℂ), 0; 1, 6] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [remark_2_17_matrix, hs6]
        rw [hm, Matrix.det_fin_two]
        norm_num

private lemma exists_two_nonZero_det_pairs_of_fin2_fin3 (M : Matrix (Fin 2) (Fin 3) ℂ)
    (hM : M.rank = 2) (hcol : ∀ j : Fin 3, M.col j ≠ 0) :
    (M.submatrix id ![0, 1]).det ≠ 0 ∧ (M.submatrix id ![0, 2]).det ≠ 0 ∨
    (M.submatrix id ![0, 1]).det ≠ 0 ∧ (M.submatrix id ![1, 2]).det ≠ 0 ∨
    (M.submatrix id ![0, 2]).det ≠ 0 ∧ (M.submatrix id ![1, 2]).det ≠ 0 := by
  have hdet_iff : ∀ a b : Fin 3, (M.submatrix id ![a, b]).det ≠ 0 ↔
      LinearIndependent ℂ (fun k : Fin 2 ↦ M.col (![a, b] k)) := by
    intro a b
    have hcol_eq : (M.submatrix id ![a, b]).col = fun k : Fin 2 ↦ M.col (![a, b] k) := rfl
    rw [← hcol_eq]
    refine ⟨Matrix.linearIndependent_cols_of_det_ne_zero, fun hli ↦ ?_⟩
    have hli' : LinearIndependent ℂ (M.submatrix id ![a, b]).col := hli
    exact (complex_mat_rank_eq_iff_det_ne_zero (M.submatrix id ![a, b])).mp (by
      rw [Matrix.rank_eq_finrank_span_cols, ← Set.finrank,
        ← linearIndependent_iff_card_eq_finrank_span.mp hli', Fintype.card_fin])
  have hspan : Submodule.span ℂ (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hM, Module.finrank_pi, Fintype.card_fin]
  have hdep2 : ∀ (u v : Fin 2 → ℂ), v ≠ 0 →
      ¬LinearIndependent ℂ (fun t : Fin 2 ↦ ![u, v] t) → ∃ c : ℂ, u = c • v := by
    intro u v hv hnd
    rw [Fintype.linearIndependent_iff] at hnd
    push Not at hnd
    obtain ⟨g, hgsum, idx, hgidx⟩ := hnd
    rw [Fin.sum_univ_two] at hgsum
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hgsum
      fin_cases idx
      · exact hgidx h0
      · exact hv ((smul_eq_zero.mp hgsum).resolve_left hgidx)
    refine ⟨-(g 0)⁻¹ * g 1, ?_⟩
    have h1 : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hgsum
    have h2 := congrArg (fun w ↦ (g 0)⁻¹ • w) h1
    simp only [smul_smul, inv_mul_cancel₀ hg0, one_smul] at h2
    rw [smul_neg, ← neg_smul, ← mul_smul] at h2
    exact h2
  have hcol_pair_eq : ∀ i j : Fin 3,
      (fun t : Fin 2 ↦ M.col (![i, j] t)) = (fun t : Fin 2 ↦ ![M.col i, M.col j] t) := by
    intro i j
    ext t
    fin_cases t <;> rfl
  have hpair_li : ∀ (i j k : Fin 3), i ≠ j → j ≠ k → k ≠ i →
      LinearIndependent ℂ (fun t : Fin 2 ↦ M.col (![i, j] t)) →
      LinearIndependent ℂ (fun t : Fin 2 ↦ M.col (![i, k] t)) ∨
        LinearIndependent ℂ (fun t : Fin 2 ↦ M.col (![j, k] t)) := by
    intro i j k hij hjk hki hlij
    by_contra hnot
    push Not at hnot
    obtain ⟨α, hα⟩ := hdep2 (M.col i) (M.col k) (hcol k) (hcol_pair_eq i k ▸ hnot.1)
    obtain ⟨β, hβ⟩ := hdep2 (M.col j) (M.col k) (hcol k) (hcol_pair_eq j k ▸ hnot.2)
    rw [Fintype.linearIndependent_iff] at hlij
    have h0 := hlij ![β, -α] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hα, hβ]
      module) 0
    simp only [Matrix.cons_val_zero] at h0
    subst h0
    simp only [zero_smul] at hβ
    exact hcol j hβ
  have hex : ∃ a b : Fin 3, a < b ∧
      LinearIndependent ℂ (fun t : Fin 2 ↦ M.col (![a, b] t)) := by
    by_contra hall
    push Not at hall
    obtain ⟨c0, hc0⟩ := hdep2 (M.col 0) (M.col 2) (hcol 2)
      (hcol_pair_eq 0 2 ▸ hall 0 2 (by decide))
    obtain ⟨c1, hc1⟩ := hdep2 (M.col 1) (M.col 2) (hcol 2)
      (hcol_pair_eq 1 2 ▸ hall 1 2 (by decide))
    have hle1 : Submodule.span ℂ (Set.range M.col) ≤ Submodule.span ℂ {M.col 2} := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · change M.col 0 ∈ _
        rw [hc0]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · change M.col 1 ∈ _
        rw [hc1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · exact Submodule.subset_span (Set.mem_singleton _)
    have hfr := Submodule.finrank_mono hle1
    rw [hspan, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr
    have hfr1 : Module.finrank ℂ (Submodule.span ℂ {M.col 2}) = 1 :=
      finrank_span_singleton (hcol 2)
    omega
  obtain ⟨a, b, hab, hliab⟩ := hex
  have hflip : ∀ i j : Fin 3, LinearIndependent ℂ (fun t : Fin 2 ↦ M.col (![i, j] t)) →
      LinearIndependent ℂ (fun t : Fin 2 ↦ M.col (![j, i] t)) := by
    intro i j hli
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hg' : ∑ t : Fin 2, ![g 1, g 0] t • M.col (![i, j] t) = 0 := by
      rw [Fin.sum_univ_two]
      simpa [add_comm] using hg
    intro t
    fin_cases t
    · simpa using hli ![g 1, g 0] hg' 1
    · simpa using hli ![g 1, g 0] hg' 0
  fin_cases a <;> fin_cases b <;> simp at hab
  · rcases hpair_li 0 1 2 (by decide) (by decide) (by decide) hliab with h02 | h12
    · exact Or.inl ⟨(hdet_iff 0 1).mpr hliab, (hdet_iff 0 2).mpr h02⟩
    · exact Or.inr (Or.inl ⟨(hdet_iff 0 1).mpr hliab, (hdet_iff 1 2).mpr h12⟩)
  · rcases hpair_li 0 2 1 (by decide) (by decide) (by decide) hliab with h01 | h21
    · exact Or.inl ⟨(hdet_iff 0 1).mpr h01, (hdet_iff 0 2).mpr hliab⟩
    · exact Or.inr (Or.inr ⟨(hdet_iff 0 2).mpr hliab, (hdet_iff 1 2).mpr (hflip 2 1 h21)⟩)
  · rcases hpair_li 1 2 0 (by decide) (by decide) (by decide) hliab with h10 | h20
    · exact Or.inr (Or.inl ⟨(hdet_iff 0 1).mpr (hflip 1 0 h10), (hdet_iff 1 2).mpr hliab⟩)
    · exact Or.inr (Or.inr ⟨(hdet_iff 0 2).mpr (hflip 2 0 h20), (hdet_iff 1 2).mpr hliab⟩)

/-- Theorem 2.38: Let `A ∈ ℂ₂^{n × n}` be non-singular with all entries
non-singular (`A i j ∉ O₂` for all `i, j`) and `n ≤ 3`. Then `ρ(A) = n`. -/
theorem bicomplexRank_eq_of_isNonsingular_entries_le_three {n : ℕ} (hn : n ≤ 3)
    {A : Matrix (Fin n) (Fin n) Bicomplex}
    (hA : IsNonsingularBicomplexMatrix A)
    (hent : ∀ i j, A i j ∉ singularSet) :
    bicomplexRank A = n := by
  rcases n with _ | _ | _ | _ | n
  · exact Nat.eq_zero_of_le_zero (by simpa using bicomplexRank_le_min A)
  · have hle : bicomplexRank A ≤ 1 := by simpa using bicomplexRank_le_min A
    have hge : 1 ≤ bicomplexRank A :=
      (le_bicomplexRank_iff le_rfl A).mpr ⟨le_rfl, A, IsSubmatrix.refl A, hA⟩
    omega
  · have hle : bicomplexRank A ≤ 2 := by simpa using bicomplexRank_le_min A
    have h1 : IsNonsingularBicomplexMatrix (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ A 0 0)) := by
      rw [isNonsingular_iff_det_proj_ne_zero]
      have h00 := (mem_singularSet_iff (A 0 0)).not.mp (hent 0 0)
      push Not at h00
      simpa using h00
    have hsub1 : IsSubmatrix (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ A 0 0)) A :=
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun a b hab ↦ by omega, fun a b hab ↦ by omega, rfl⟩
    have hge : 2 ≤ bicomplexRank A :=
      (le_bicomplexRank_iff (by decide : 1 ≤ 2) A).mpr
        ⟨by decide, A, IsSubmatrix.refl A, hA, _, hsub1, h1⟩
    omega
  · have hle : bicomplexRank A ≤ 3 := by simpa using bicomplexRank_le_min A
    let row01 : Fin 2 → Fin 3 := ![0, 1]
    have hrow01 : StrictMono row01 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [row01]
    let B : Matrix (Fin 2) (Fin 3) Bicomplex := A.submatrix row01 id
    have hdet12 := (isNonsingular_iff_det_proj_ne_zero A).mp hA
    have hB1_rank : (matProj₁ B).rank = 2 := by
      have hli_rows : LinearIndependent ℂ (matProj₁ B).row := by
        have hli3 := Matrix.linearIndependent_rows_of_det_ne_zero hdet12.1
        exact hli3.comp row01 hrow01.injective
      simpa using hli_rows.rank_matrix
    have hB2_rank : (matProj₂ B).rank = 2 := by
      have hli_rows : LinearIndependent ℂ (matProj₂ B).row := by
        have hli3 := Matrix.linearIndependent_rows_of_det_ne_zero hdet12.2
        exact hli3.comp row01 hrow01.injective
      simpa using hli_rows.rank_matrix
    have hcol1 : ∀ j : Fin 3, (matProj₁ B).col j ≠ 0 := by
      intro j h0
      have h00 := congrFun h0 0
      have hp := (mem_singularSet_iff (A 0 j)).mpr (Or.inl h00)
      exact hent 0 j hp
    have hcol2 : ∀ j : Fin 3, (matProj₂ B).col j ≠ 0 := by
      intro j h0
      have h00 := congrFun h0 0
      have hp := (mem_singularSet_iff (A 0 j)).mpr (Or.inr h00)
      exact hent 0 j hp
    have hp1 := exists_two_nonZero_det_pairs_of_fin2_fin3 (matProj₁ B) hB1_rank hcol1
    have hp2 := exists_two_nonZero_det_pairs_of_fin2_fin3 (matProj₂ B) hB2_rank hcol2
    have hex_pair : ∃ (α β : Fin 3), α < β ∧
        ((matProj₁ B).submatrix id ![α, β]).det ≠ 0 ∧
        ((matProj₂ B).submatrix id ![α, β]).det ≠ 0 := by
      rcases hp1 with ⟨h01, h02⟩ | ⟨h01, h12⟩ | ⟨h02, h12⟩ <;>
        rcases hp2 with ⟨g01, g02⟩ | ⟨g01, g12⟩ | ⟨g02, g12⟩
      · exact ⟨0, 1, by decide, h01, g01⟩
      · exact ⟨0, 1, by decide, h01, g01⟩
      · exact ⟨0, 2, by decide, h02, g02⟩
      · exact ⟨0, 1, by decide, h01, g01⟩
      · exact ⟨0, 1, by decide, h01, g01⟩
      · exact ⟨1, 2, by decide, h12, g12⟩
      · exact ⟨0, 2, by decide, h02, g02⟩
      · exact ⟨1, 2, by decide, h12, g12⟩
      · exact ⟨0, 2, by decide, h02, g02⟩
    obtain ⟨α, β, hαβ, hd1, hd2⟩ := hex_pair
    let colαβ : Fin 2 → Fin 3 := ![α, β]
    have hcolαβ : StrictMono colαβ := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [colαβ]
    let M : Matrix (Fin 2) (Fin 2) Bicomplex := A.submatrix row01 colαβ
    have hMA : IsSubmatrix M A := ⟨row01, colαβ, hrow01, hcolαβ, rfl⟩
    have hMns : IsNonsingularBicomplexMatrix M := by
      rw [isNonsingular_iff_det_proj_ne_zero]
      exact ⟨hd1, hd2⟩
    let A₁ : Matrix (Fin 1) (Fin 1) Bicomplex := Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ M 0 0)
    have hA₁M : IsSubmatrix A₁ M :=
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun a b hab ↦ by omega, fun a b hab ↦ by omega, rfl⟩
    have hA₁ns : IsNonsingularBicomplexMatrix A₁ := by
      rw [isNonsingular_iff_det_proj_ne_zero]
      have h00 := (mem_singularSet_iff (A 0 α)).not.mp (hent 0 α)
      push Not at h00
      simpa [A₁, M, row01, colαβ] using h00
    have hge : 3 ≤ bicomplexRank A :=
      (le_bicomplexRank_iff (by decide : 1 ≤ 3) A).mpr
        ⟨by decide, A, IsSubmatrix.refl A, hA, M, hMA, hMns, A₁, hA₁M, hA₁ns⟩
    omega
  · omega

end RankBoundsAndDeterminant

end Papers.arxiv_2412_05682
