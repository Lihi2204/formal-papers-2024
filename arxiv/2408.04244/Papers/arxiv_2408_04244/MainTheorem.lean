module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaliy Bondarenko, Anatoliy Petravchuk,
   Maryna Styopochkina, "Polynomial similarity of pairs of matrices", arXiv:2408.04244,
   https://arxiv.org/abs/2408.04244. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04244.BlockNormalForm

/-!
# Wildness of Polynomial Similarity of Matrix Pairs

This module completes the formalization of Vitaliy Bondarenko, Anatoliy Petravchuk, and Maryna
Styopochkina, *Polynomial similarity of pairs of matrices*
(`main.tex`), establishing the wildness definitions of Section 2,
the block commutant and intertwiner analysis of Section 3, the wildness-defining property of the
explicit $39 \times 39$ pair over `FreeAlgebra K (Fin 2)`, the main wildness theorem over an
arbitrary field `K`, and concrete non-vacuity and separation witnesses.

## Main declarations

- `Papers.arxiv_2408_04244.isSimilarPair_of_isSimilarPair_evalFreeAlgIn_unipotentWDef`:
  simultaneous similarity of evaluations of the $3 \times 3$ unipotent pair
  `(unipotentWDefP K, unipotentWDefQ K)` implies simultaneous similarity of the underlying matrix
  pairs.
- `Papers.arxiv_2408_04244.n23ParamA₀_mul_eq_mul_n23ParamA₀_iff`: explicit block characterization of
  $13 \times 13$ matrices commuting with `n23ParamA₀ R` over any semiring `R`.
- `Papers.arxiv_2408_04244.n23SubB₀`, `Papers.arxiv_2408_04244.submatrix_castLE_n23ParamB₀`,
  `Papers.arxiv_2408_04244.submatrix_castLE_n23HatForm`,
  `Papers.arxiv_2408_04244.n23SubB₀_mul_eq_mul_n23SubB₀_iff`: the upper-left $6 \times 6$
  submatrix $B'_0$ formed by stripes $1, 2, 3$, restriction of $B_0$ and $\widehat{B}_0$ to $B'_0$,
  and the explicit block commutant characterization `n23SubB₀ R * S₁₁ = S₁₁ * n23SubB₀ R`.
- `Papers.arxiv_2408_04244.exists_smul_conj_of_isSimilarPair_evalFreeAlgIn_n23HatForm`,
  `Papers.arxiv_2408_04244.isSimilarPair_of_isSimilarPair_evalFreeAlgIn_n23HatForm`,
  `Papers.arxiv_2408_04244.isSimilarPair_of_isPolynomiallySimilar_evalFreeAlgIn_n23WDefPair`:
  block-intertwiner extraction of invertible scalar conjugation from similarity with
  $\widehat{B}_0$, and the wildness-defining property of `n23WDefPair K` relative to $E_1(K)$.
- `Papers.arxiv_2408_04244.IsWDefiningPolySim`, `Papers.arxiv_2408_04244.IsWDefiningN23PolySim`,
  `Papers.arxiv_2408_04244.IsWDefiningN23QuadPolySim`, `Papers.arxiv_2408_04244.IsWildPolySim`,
  `Papers.arxiv_2408_04244.IsWildN23PolySim`, `Papers.arxiv_2408_04244.IsWildN23QuadPolySim`:
  formal definitions of $w$-defining pairs and wildness for polynomial similarity on
  $\mathcal{N}(K)$ and $\mathcal{N}_{23}(K)$ (both full and quadratic), together with
  `evalFreeAlgFin` and arbitrary `Fintype` transfer lemmas.
- `Papers.arxiv_2408_04244.n23FullWDefA₀`, `Papers.arxiv_2408_04244.n23FullWDefB₀`,
  `Papers.arxiv_2408_04244.n23FullWDefPair`, `Papers.arxiv_2408_04244.isN23Pair_n23FullWDefPair`,
  `Papers.arxiv_2408_04244.isWDefiningN23PolySim_n23FullWDefPair`,
  `Papers.arxiv_2408_04244.isWDefiningN23QuadPolySim_n23FullWDefPair`,
  `Papers.arxiv_2408_04244.isWDefiningPolySim_n23FullWDefPair`: the explicit composed
  $39 \times 39$ $w$-defining pair over `FreeAlgebra K (Fin 2)` and proofs that it belongs to
  $\mathcal{N}_{23}(F_2)$ and is $w$-defining.
- `Papers.arxiv_2408_04244.isWildN23PolySim`, `Papers.arxiv_2408_04244.isWildN23QuadPolySim`,
  `Papers.arxiv_2408_04244.isWildPolySim`: over every field `K`, classifying matrix pairs in
  $\mathcal{N}_{23}(K)$ and $\mathcal{N}(K)$ up to (quadratic or arbitrary) polynomial similarity is
  wild.
- `Papers.arxiv_2408_04244.exists_nonlinear_polySim_evalFreeAlgIn_n23WDefPair`,
  `Papers.arxiv_2408_04244.exists_noncommuting_not_polySim_evalFreeAlgIn_n23FullWDefPair`: concrete
  non-commuting unipotent witnesses demonstrating non-degenerate nonlinear polynomial similarity
  and separation by `n23FullWDefPair K` over every field `K`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (lines 162–175, `\label{T1}`): `Papers.arxiv_2408_04244.IsWDefiningPolySim`,
  `Papers.arxiv_2408_04244.IsWDefiningN23PolySim`,
  `Papers.arxiv_2408_04244.IsWDefiningN23QuadPolySim`, `Papers.arxiv_2408_04244.IsWildPolySim`,
  `Papers.arxiv_2408_04244.IsWildN23PolySim`, `Papers.arxiv_2408_04244.IsWildN23QuadPolySim`,
  `Papers.arxiv_2408_04244.isWildN23PolySim`, `Papers.arxiv_2408_04244.isWildN23QuadPolySim`,
  `Papers.arxiv_2408_04244.isWildPolySim`.
- Section 3 (lines 198–217):
  `Papers.arxiv_2408_04244.isSimilarPair_of_isSimilarPair_evalFreeAlgIn_unipotentWDef`.
- Section 3 (lines 411–443, `\label{eq-1}`, `\label{eq-2}`, steps `(a)` and `(b)`):
  `Papers.arxiv_2408_04244.n23ParamA₀_mul_eq_mul_n23ParamA₀_iff`,
  `Papers.arxiv_2408_04244.n23SubB₀`, `Papers.arxiv_2408_04244.submatrix_castLE_n23ParamB₀`,
  `Papers.arxiv_2408_04244.submatrix_castLE_n23HatForm`,
  `Papers.arxiv_2408_04244.n23SubB₀_mul_eq_mul_n23SubB₀_iff`.
- Section 3 (lines 446–528, `\label{fe-1}`, `\label{fe-2}`):
  `Papers.arxiv_2408_04244.exists_smul_conj_of_isSimilarPair_evalFreeAlgIn_n23HatForm`,
  `Papers.arxiv_2408_04244.isSimilarPair_of_isSimilarPair_evalFreeAlgIn_n23HatForm`,
  `Papers.arxiv_2408_04244.isSimilarPair_of_isPolynomiallySimilar_evalFreeAlgIn_n23WDefPair`,
  `Papers.arxiv_2408_04244.n23FullWDefPair`,
  `Papers.arxiv_2408_04244.isWDefiningN23PolySim_n23FullWDefPair`.
-/

public section

namespace Papers.arxiv_2408_04244

open Matrix

/-! ### Wildness of $E_1(K)$ -/

/-- Simultaneous similarity of block evaluations of `(unipotentWDefP K, unipotentWDefQ K)` at
`(M₁, N₁)` and `(M₂, N₂)` over a field `K` implies simultaneous similarity of `(M₁, N₁)` and
`(M₂, N₂)`. -/
theorem isSimilarPair_of_isSimilarPair_evalFreeAlgIn_unipotentWDef
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {M₁ N₁ M₂ N₂ : Matrix n n K}
    (h : IsSimilarPair
      (evalFreeAlgIn M₁ N₁ (unipotentWDefP K), evalFreeAlgIn M₁ N₁ (unipotentWDefQ K))
      (evalFreeAlgIn M₂ N₂ (unipotentWDefP K), evalFreeAlgIn M₂ N₂ (unipotentWDefQ K))) :
    IsSimilarPair (M₁, N₁) (M₂, N₂) := by
  obtain ⟨S, hP, hQ⟩ := (isSimilarPair_def _ _).mp h
  exact (isSimilarPair_def _ _).mpr (exists_conj_of_conj_evalFreeAlgIn_unipotentWDef hP hQ)

/-! ### Block Commutant Characterizations for $A_0$ and $B'_0$ -/

private lemma sum_fin6 {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ k : Fin 6, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- Explicit block characterization of the commutant of `n23ParamA₀ R` over any semiring `R`:
`n23ParamA₀ R * B = B * n23ParamA₀ R` holds if and only if `B` is block upper-triangular with
respect to the `(6 | 1 | 6)` partition and its lower-right `6 × 6` block equals its upper-left
`6 × 6` block. -/
theorem n23ParamA₀_mul_eq_mul_n23ParamA₀_iff {R : Type*} [Semiring R]
    (B : Matrix (Fin 13) (Fin 13) R) :
    n23ParamA₀ R * B = B * n23ParamA₀ R ↔
      (∀ i j : Fin 13, 6 ≤ i.val → j.val < 6 → B i j = 0) ∧
        (∀ i : Fin 13, 7 ≤ i.val → B i 6 = 0) ∧
        (∀ r c : Fin 6,
          B ⟨r.val + 7, by omega⟩ ⟨c.val + 7, by omega⟩ =
            B ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) := by
  constructor
  · intro h
    have hentry (i j : Fin 13) : (n23ParamA₀ R * B) i j = (B * n23ParamA₀ R) i j :=
      congr_fun (congr_fun h i) j
    refine ⟨fun i j hi hj ↦ ?_, fun i hi ↦ ?_, fun r c ↦ ?_⟩
    · have hij := hentry i ⟨j.val + 7, by omega⟩
      rw [n23ParamA₀_mul_apply, mul_n23ParamA₀_apply] at hij
      fin_cases i <;> dsimp at hi hij <;> try omega
      all_goals (fin_cases j <;> dsimp at hj hij <;> first | omega | exact hij.symm)
    · have hi6 := hentry ⟨i.val - 7, by omega⟩ 6
      rw [n23ParamA₀_mul_apply, mul_n23ParamA₀_apply] at hi6
      fin_cases i <;> dsimp at hi hi6 <;> first | omega | exact hi6
    · have hrc := hentry ⟨r.val, by omega⟩ ⟨c.val + 7, by omega⟩
      rw [n23ParamA₀_mul_apply, mul_n23ParamA₀_apply] at hrc
      fin_cases r <;> fin_cases c <;> exact hrc
  · rintro ⟨h1, h2, h3⟩
    ext i j
    rw [n23ParamA₀_mul_apply, mul_n23ParamA₀_apply]
    by_cases hi : i.val < 6
    · by_cases hj6 : j.val < 6
      · fin_cases i <;> dsimp at hi ⊢ <;> try omega
        all_goals (fin_cases j <;> dsimp at hj6 ⊢ <;> first | omega | exact h1 _ _ (by decide) hj6)
      · by_cases hj7 : j = 6
        · subst hj7
          fin_cases i <;> dsimp at hi ⊢ <;> first | omega | exact h2 _ (by decide)
        · have hjge : 7 ≤ j.val := by omega
          fin_cases i <;> dsimp at hi ⊢ <;> try omega
          all_goals
            fin_cases j <;> dsimp at hjge ⊢ <;> first | omega |
              exact h3 ⟨_, by decide⟩ ⟨_, by decide⟩
    · have hige : 6 ≤ i.val := Nat.le_of_not_lt hi
      fin_cases i <;> dsimp at hige ⊢ <;> try omega
      all_goals
        fin_cases j <;> dsimp <;> first | rfl | exact (h1 _ _ (by decide) (by decide)).symm

/-- Upper-left $6 \times 6$ submatrix $B'_0$ of `n23ParamB₀` and `n23HatForm` formed by the first
three $2 \times 2$ stripes, placing the $2 \times 2$ identity block at `(0, 4)` and `(1, 5)` and
`0` elsewhere. -/
def n23SubB₀ (R : Type*) [Semiring R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 4 | 1, 5 => 1
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.n23SubB₀`. -/
@[grind =]
theorem n23SubB₀_def (R : Type*) [Semiring R] :
    n23SubB₀ R =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 4 | 1, 5 => 1
        | _, _ => 0 := by rfl

section SubB₀API

variable {R : Type*} [Semiring R]

@[simp] theorem n23SubB₀_zero_apply (j : Fin 6) :
    n23SubB₀ R 0 j = if j = 4 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23SubB₀_one_apply (j : Fin 6) :
    n23SubB₀ R 1 j = if j = 5 then 1 else 0 := by fin_cases j <;> rfl
@[simp] theorem n23SubB₀_two_apply (j : Fin 6) : n23SubB₀ R 2 j = 0 := by rfl
@[simp] theorem n23SubB₀_three_apply (j : Fin 6) : n23SubB₀ R 3 j = 0 := by rfl
@[simp] theorem n23SubB₀_four_apply (j : Fin 6) : n23SubB₀ R 4 j = 0 := by rfl
@[simp] theorem n23SubB₀_five_apply (j : Fin 6) : n23SubB₀ R 5 j = 0 := by rfl

private lemma n23SubB₀_mul_apply (M : Matrix (Fin 6) (Fin 6) R) (i j : Fin 6) :
    (n23SubB₀ R * M) i j =
      match i.val with
      | 0 => M 4 j
      | 1 => M 5 j
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin6]; fin_cases i <;> simp

private lemma mul_n23SubB₀_apply (M : Matrix (Fin 6) (Fin 6) R) (i j : Fin 6) :
    (M * n23SubB₀ R) i j =
      match j.val with
      | 4 => M i 0
      | 5 => M i 1
      | _ => 0 := by
  rw [Matrix.mul_apply, sum_fin6]; fin_cases j <;> simp

/-- Restricting `n23ParamB₀ T W` to its upper-left $6 \times 6$ submatrix via `Fin.castLE` yields
`n23SubB₀ R`. -/
@[simp]
theorem submatrix_castLE_n23ParamB₀ (T : Matrix (Fin 2) (Fin 2) R) (W : Matrix (Fin 1) (Fin 2) R)
    {h₁ h₂ : 6 ≤ 13} :
    (n23ParamB₀ T W).submatrix (Fin.castLE h₁) (Fin.castLE h₂) = n23SubB₀ R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Restricting `n23HatForm` to its upper-left $6 \times 6$ submatrix via `Fin.castLE` yields
`n23SubB₀ R`. -/
@[simp]
theorem submatrix_castLE_n23HatForm (c₂₅ c₃₆ : R) (T : Matrix (Fin 2) (Fin 2) R)
    (W : Matrix (Fin 1) (Fin 2) R) (H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) R)
    {h₁ h₂ : 6 ≤ 13} :
    (n23HatForm c₂₅ c₃₆ T W H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇).submatrix
      (Fin.castLE h₁) (Fin.castLE h₂) = n23SubB₀ R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit block characterization of the commutant of `n23SubB₀ R` over any semiring `R`:
`n23SubB₀ R * S₁₁ = S₁₁ * n23SubB₀ R` holds if and only if `S₁₁` is block upper-triangular in the
`(2, 2, 2)` stripe partition and its `(3, 3)` block equals its `(1, 1)` block. -/
theorem n23SubB₀_mul_eq_mul_n23SubB₀_iff (S₁₁ : Matrix (Fin 6) (Fin 6) R) :
    n23SubB₀ R * S₁₁ = S₁₁ * n23SubB₀ R ↔
      (∀ i j : Fin 6, 2 ≤ i.val → j.val < 2 → S₁₁ i j = 0) ∧
        (∀ i j : Fin 6, 4 ≤ i.val → j.val < 4 → S₁₁ i j = 0) ∧
        (∀ r c : Fin 2,
          S₁₁ ⟨r.val + 4, by omega⟩ ⟨c.val + 4, by omega⟩ =
            S₁₁ ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) := by
  constructor
  · intro h
    have hentry (i j : Fin 6) : (n23SubB₀ R * S₁₁) i j = (S₁₁ * n23SubB₀ R) i j :=
      congr_fun (congr_fun h i) j
    refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun r c ↦ ?_⟩
    · have hij := hentry i ⟨j.val + 4, by omega⟩
      rw [n23SubB₀_mul_apply, mul_n23SubB₀_apply] at hij
      fin_cases i <;> fin_cases j <;> dsimp at hi hj hij <;> first | omega | exact hij.symm
    · have hij := hentry ⟨i.val - 4, by omega⟩ j
      rw [n23SubB₀_mul_apply, mul_n23SubB₀_apply] at hij
      fin_cases i <;> fin_cases j <;> dsimp at hi hj hij <;> first | omega | exact hij
    · have hrc := hentry ⟨r.val, by omega⟩ ⟨c.val + 4, by omega⟩
      rw [n23SubB₀_mul_apply, mul_n23SubB₀_apply] at hrc
      fin_cases r <;> fin_cases c <;> exact hrc
  · rintro ⟨h1, h2, h3⟩
    ext i j; rw [n23SubB₀_mul_apply, mul_n23SubB₀_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> first
      | rfl | exact h2 _ _ (by decide) (by decide) | exact (h1 _ _ (by decide) (by decide)).symm
      | exact h3 ⟨_, by decide⟩ ⟨_, by decide⟩

private lemma n23SubB₀_comm_submatrix_of_intertwine {c₂₅ c₃₆ : R}
    {T₁ T₂ : Matrix (Fin 2) (Fin 2) R} {W₁ W₂ : Matrix (Fin 1) (Fin 2) R}
    {H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) R} {B : Matrix (Fin 13) (Fin 13) R}
    (hA : n23ParamA₀ R * B = B * n23ParamA₀ R)
    (hB : n23HatForm c₂₅ c₃₆ T₂ W₂ H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ * B = B * n23ParamB₀ T₁ W₁) :
    let S₁₁ := B.submatrix (Fin.castLE (by decide)) (Fin.castLE (by decide))
    n23SubB₀ R * S₁₁ = S₁₁ * n23SubB₀ R := by
  obtain ⟨hA₁, _, _⟩ := (n23ParamA₀_mul_eq_mul_n23ParamA₀_iff B).mp hA
  ext i j
  rw [n23SubB₀_mul_apply, mul_n23SubB₀_apply]
  have hij := congr_fun (congr_fun hB (Fin.castLE (by decide) i)) (Fin.castLE (by decide) j)
  rw [n23HatForm_mul_apply, mul_n23ParamB₀_apply] at hij
  have hj6 : (Fin.castLE (by decide : 6 ≤ 13) j).val < 6 := j.isLt
  have hz (k : Fin 13) (hk : 6 ≤ k.val) : B k (Fin.castLE (by decide) j) = 0 := hA₁ k _ hk hj6
  fin_cases i <;>
    (dsimp at hij ⊢
     simp only [hz 7 (by decide), hz 8 (by decide), hz 9 (by decide),
       hz 10 (by decide), hz 11 (by decide), hz 12 (by decide), mul_zero, add_zero] at hij
     fin_cases j <;> exact hij)

end SubB₀API

/-! ### Block-Intertwiner Extraction and $w$-Defining Property Relative to $E_1(K)$ -/

private def fin13ProdEquiv (n : Type*) : Fin 13 × n ≃ (Fin 3 × n) ⊕ (n ⊕ (Fin 9 × n)) where
  toFun p :=
    if h : p.1.val < 3 then Sum.inl (⟨p.1.val, h⟩, p.2)
    else if p.1.val = 3 then Sum.inr (Sum.inl p.2)
    else Sum.inr (Sum.inr (⟨p.1.val - 4, by omega⟩, p.2))
  invFun
    | Sum.inl (k, s) => (⟨k.val, by omega⟩, s)
    | Sum.inr (Sum.inl s) => (3, s)
    | Sum.inr (Sum.inr (k, s)) => (⟨k.val + 4, by omega⟩, s)
  left_inv := fun ⟨i, s⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ by
    rcases x with ⟨k, s⟩ | (s | ⟨k, s⟩) <;> first | rfl | (fin_cases k <;> rfl)

private lemma isUnit_entry_three_three_of_upper_tri {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (S : (Matrix (Fin 13 × n) (Fin 13 × n) R)ˣ)
    (h_below3 : ∀ r c : Fin 13, 3 ≤ r.val → c.val < 3 →
      (Matrix.comp (Fin 13) (Fin 13) n n R).symm S.val r c = 0)
    (h_col3 : ∀ r : Fin 13, 4 ≤ r.val →
      (Matrix.comp (Fin 13) (Fin 13) n n R).symm S.val r 3 = 0) :
    IsUnit ((Matrix.comp (Fin 13) (Fin 13) n n R).symm S.val 3 3) := by
  let B := (Matrix.comp (Fin 13) (Fin 13) n n R).symm S.val
  let S' := Matrix.reindexRingEquiv R (fin13ProdEquiv n) S.val
  have hS'_unit : IsUnit S' :=
    (Matrix.reindexRingEquiv R (fin13ProdEquiv n)).toRingHom.isUnit_map S.isUnit
  let S'₁₁ : Matrix (Fin 3 × n) (Fin 3 × n) R := Matrix.of fun i j ↦ S' (Sum.inl i) (Sum.inl j)
  let S'₁₂ : Matrix (Fin 3 × n) (n ⊕ (Fin 9 × n)) R :=
    Matrix.of fun i j ↦ S' (Sum.inl i) (Sum.inr j)
  let S'₂₂ : Matrix (n ⊕ (Fin 9 × n)) (n ⊕ (Fin 9 × n)) R :=
    Matrix.of fun i j ↦ S' (Sum.inr i) (Sum.inr j)
  have hS'_blocks : S' = fromBlocks S'₁₁ S'₁₂ 0 S'₂₂ := by
    ext (⟨i, r⟩ | (r | ⟨k, r⟩)) (⟨c, t⟩ | y) <;> try rfl
    · exact congr_fun (congr_fun (h_below3 3 ⟨c.val, by omega⟩ (by decide) c.isLt) r) t
    · exact congr_fun (congr_fun
        (h_below3 ⟨k.val + 4, by omega⟩ ⟨c.val, by omega⟩ (by dsimp; omega) c.isLt) r) t
  rw [hS'_blocks, Matrix.isUnit_fromBlocks_zero₂₁] at hS'_unit
  have hS'₂₂_unit : IsUnit S'₂₂ := hS'_unit.2
  let S''₁₂ : Matrix n (Fin 9 × n) R := Matrix.of fun r j ↦ S'₂₂ (Sum.inl r) (Sum.inr j)
  let S''₂₂ : Matrix (Fin 9 × n) (Fin 9 × n) R :=
    Matrix.of fun i j ↦ S'₂₂ (Sum.inr i) (Sum.inr j)
  have hS'₂₂_blocks : S'₂₂ = fromBlocks (B 3 3) S''₁₂ 0 S''₂₂ := by
    ext (r | ⟨k, r⟩) (t | y) <;> try rfl
    exact congr_fun (congr_fun (h_col3 ⟨k.val + 4, by omega⟩ (by dsimp; omega)) r) t
  rw [hS'₂₂_blocks, Matrix.isUnit_fromBlocks_zero₂₁] at hS'₂₂_unit
  exact hS'₂₂_unit.1

/-- If the evaluation of `n23WDefPair K` at `(M₁, N₁)` is simultaneously similar to the evaluation
of `(n23WDefA₀ K, n23HatForm ...)` at `(M₂, N₂)` with nonzero scalars `α, β : K`, then there exists
an invertible matrix `Z : (Matrix n n K)ˣ` satisfying
`M₁ = (β ^ 3 / α ^ 2) ^ 2 • (Z⁻¹ * M₂ * Z)` and `N₁ = (β ^ 3 / α ^ 2) • (Z⁻¹ * N₂ * Z)`. -/
theorem exists_smul_conj_of_isSimilarPair_evalFreeAlgIn_n23HatForm
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M₁ N₁ M₂ N₂ : Matrix n n K} {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    {H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) (FreeAlgebra K (Fin 2))}
    (hsim : IsSimilarPair
      (evalFreeAlgIn M₁ N₁ (n23WDefA₀ K), evalFreeAlgIn M₁ N₁ (n23WDefB₀ K))
      (evalFreeAlgIn M₂ N₂ (n23WDefA₀ K),
       evalFreeAlgIn M₂ N₂
         (n23HatForm (algebraMap K _ (β ^ 2 / α)) (algebraMap K _ (β / α))
           (n23BlockT K) (n23BlockW K) H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇))) :
    ∃ Z : (Matrix n n K)ˣ,
      M₁ = (β ^ 3 / α ^ 2) ^ 2 • (Z⁻¹.val * M₂ * Z.val) ∧
        N₁ = (β ^ 3 / α ^ 2) • (Z⁻¹.val * N₂ * Z.val) := by
  obtain ⟨S, hS₁, hS₂⟩ := (isSimilarPair_def _ _).mp hsim.symm
  dsimp only at hS₁ hS₂
  have hmul₁ : evalFreeAlgIn M₂ N₂ (n23WDefA₀ K) * S.val =
      S.val * evalFreeAlgIn M₁ N₁ (n23WDefA₀ K) := by
    rw [hS₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hmul₂ : evalFreeAlgIn M₂ N₂
      (n23HatForm (algebraMap K _ (β ^ 2 / α)) (algebraMap K _ (β / α))
        (n23BlockT K) (n23BlockW K) H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇) * S.val =
      S.val * evalFreeAlgIn M₁ N₁ (n23WDefB₀ K) := by
    rw [hS₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  let e := Matrix.compAlgEquiv (Fin 13) n K K
  let B : Matrix (Fin 13) (Fin 13) (Matrix n n K) := e.symm S.val
  let φ₂ := FreeAlgebra.lift K ![M₂, N₂]
  have he_eval (M N : Matrix n n K) (C : Matrix (Fin 13) (Fin 13) (FreeAlgebra K (Fin 2))) :
      e.symm (evalFreeAlgIn M N C) = C.map ⇑(FreeAlgebra.lift K ![M, N]) :=
    comp_symm_evalFreeAlgIn M N C
  have hA : n23ParamA₀ (Matrix n n K) * B = B * n23ParamA₀ (Matrix n n K) := by
    have h := congr_arg e.symm hmul₁
    rwa [map_mul, map_mul, he_eval, he_eval, map_lift_n23WDefA₀, map_lift_n23WDefA₀] at h
  let T₁ := n23EvalBlockT M₁ N₁
  let T₂ := n23EvalBlockT M₂ N₂
  let W := n23EvalBlockW (Matrix n n K)
  have hB : n23HatForm (algebraMap K (Matrix n n K) (β ^ 2 / α))
      (algebraMap K (Matrix n n K) (β / α)) T₂ W (H₁₅.map ⇑φ₂) (H₁₆.map ⇑φ₂) (H₁₇.map ⇑φ₂)
      (H₂₆.map ⇑φ₂) (H₂₇.map ⇑φ₂) (H₃₇.map ⇑φ₂) * B = B * n23ParamB₀ T₁ W := by
    have h := congr_arg e.symm hmul₂
    rwa [map_mul, map_mul, he_eval, he_eval, map_lift_n23WDefB₀, map_n23HatForm,
      AlgHom.commutes φ₂, AlgHom.commutes φ₂, map_lift_n23BlockT, map_lift_n23BlockW] at h
  obtain ⟨hA₁, hA₂, hA₃⟩ := (n23ParamA₀_mul_eq_mul_n23ParamA₀_iff B).mp hA
  obtain ⟨hS₁₁_1, hS₁₁_2, hS₁₁_3⟩ :=
    (n23SubB₀_mul_eq_mul_n23SubB₀_iff
      (B.submatrix (Fin.castLE (by decide)) (Fin.castLE (by decide)))).mp
      (n23SubB₀_comm_submatrix_of_intertwine hA hB)
  have hBentry (i j : Fin 13) :=
    (n23HatForm_mul_apply _ _ _ _ _ _ _ _ _ _ B i j).symm.trans
      ((congr_fun (congr_fun hB i) j).trans (mul_n23ParamB₀_apply B T₁ W i j))
  have ⟨hB77, hB78, hB87, hB88⟩ :
      B 7 7 = B 0 0 ∧ B 7 8 = B 0 1 ∧ B 8 7 = B 1 0 ∧ B 8 8 = B 1 1 :=
    ⟨hA₃ 0 0, hA₃ 0 1, hA₃ 1 0, hA₃ 1 1⟩
  have ⟨hB99, hB9_10, hB10_9, hB10_10⟩ :
      B 9 9 = B 2 2 ∧ B 9 10 = B 2 3 ∧ B 10 9 = B 3 2 ∧ B 10 10 = B 3 3 :=
    ⟨hA₃ 2 2, hA₃ 2 3, hA₃ 3 2, hA₃ 3 3⟩
  have ⟨hB44, hB45, hB54, hB55⟩ :
      B 4 4 = B 0 0 ∧ B 4 5 = B 0 1 ∧ B 5 4 = B 1 0 ∧ B 5 5 = B 1 1 :=
    ⟨hS₁₁_3 0 0, hS₁₁_3 0 1, hS₁₁_3 1 0, hS₁₁_3 1 1⟩
  have ⟨hz97, hz10_7, hz11_7, hz12_7⟩ : B 9 7 = 0 ∧ B 10 7 = 0 ∧ B 11 7 = 0 ∧ B 12 7 = 0 :=
    ⟨(hA₃ 2 0).trans (hS₁₁_1 2 0 (by decide) (by decide)),
     (hA₃ 3 0).trans (hS₁₁_1 3 0 (by decide) (by decide)),
     (hA₃ 4 0).trans (hS₁₁_1 4 0 (by decide) (by decide)),
     (hA₃ 5 0).trans (hS₁₁_1 5 0 (by decide) (by decide))⟩
  have ⟨hz98, hz10_8, hz11_8, hz12_8⟩ : B 9 8 = 0 ∧ B 10 8 = 0 ∧ B 11 8 = 0 ∧ B 12 8 = 0 :=
    ⟨(hA₃ 2 1).trans (hS₁₁_1 2 1 (by decide) (by decide)),
     (hA₃ 3 1).trans (hS₁₁_1 3 1 (by decide) (by decide)),
     (hA₃ 4 1).trans (hS₁₁_1 4 1 (by decide) (by decide)),
     (hA₃ 5 1).trans (hS₁₁_1 5 1 (by decide) (by decide))⟩
  have ⟨hz11_9, hz12_9, hz11_10, hz12_10⟩ :
      B 11 9 = 0 ∧ B 12 9 = 0 ∧ B 11 10 = 0 ∧ B 12 10 = 0 :=
    ⟨(hA₃ 4 2).trans (hS₁₁_2 4 2 (by decide) (by decide)),
     (hA₃ 5 2).trans (hS₁₁_2 5 2 (by decide) (by decide)),
     (hA₃ 4 3).trans (hS₁₁_2 4 3 (by decide) (by decide)),
     (hA₃ 5 3).trans (hS₁₁_2 5 3 (by decide) (by decide))⟩
  have hB46 : B 4 6 = 0 := by
    simpa [hA₂ 7 (by decide), hA₂ 8 (by decide), hA₂ 9 (by decide), hA₂ 10 (by decide),
      hA₂ 11 (by decide), hA₂ 12 (by decide)] using hBentry 0 6
  have hB56 : B 5 6 = 0 := by
    simpa [hA₂ 7 (by decide), hA₂ 8 (by decide), hA₂ 9 (by decide), hA₂ 10 (by decide),
      hA₂ 11 (by decide), hA₂ 12 (by decide)] using hBentry 1 6
  have hB22 : (β ^ 2 / α) • B 0 0 = B 2 2 := by
    simpa [hz97, hz10_7, hz11_7, hz12_7, hB77, ← Algebra.smul_def] using hBentry 2 7
  have hB23 : (β ^ 2 / α) • B 0 1 = B 2 3 := by
    simpa [hz98, hz10_8, hz11_8, hz12_8, hB78, ← Algebra.smul_def] using hBentry 2 8
  have hB32_rel : (β ^ 2 / α) • B 1 0 = B 3 2 := by
    simpa [hz97, hz10_7, hz11_7, hz12_7, hB87, ← Algebra.smul_def] using hBentry 3 7
  have hB33 : (β ^ 2 / α) • B 1 1 = B 3 3 := by
    simpa [hz98, hz10_8, hz11_8, hz12_8, hB88, ← Algebra.smul_def] using hBentry 3 8
  have hB32 : B 3 2 = 0 := by
    simpa [W, hB10_9, hA₁ 6 4 (by decide) (by decide), hA₁ 6 5 (by decide) (by decide)] using
      hBentry 6 9
  have hc₂₅_ne : β ^ 2 / α ≠ 0 := div_ne_zero (pow_ne_zero 2 hβ) hα
  have hB10 : B 1 0 = 0 := (smul_eq_zero.mp (hB32_rel.trans hB32)).resolve_left hc₂₅_ne
  have hB01 : B 0 1 = 0 := by
    simpa [T₁, T₂, W, hB10_9, hB32, hB45, hB46, hz11_9, hz12_9] using (hBentry 4 9).symm
  have hB23_zero : B 2 3 = 0 := by rw [← hB23, hB01, smul_zero]
  have hB22_11 : (β / α) • B 2 2 = B 1 1 := by
    simpa [T₁, T₂, W, hB99, hB10_9, hB32, hB55, hB56, hz11_9, hz12_9, ← Algebra.smul_def] using
      hBentry 5 9
  have hM_step : (β / α) • (M₂ * B 3 3) = B 0 0 * M₁ := by
    simpa [T₁, T₂, W, hB10_10, hB44, hB45, hB01, hB46, hz11_10, hz12_10,
      ← Algebra.smul_def, Algebra.smul_mul_assoc] using hBentry 4 10
  have hN_step : (β / α) • (N₂ * B 3 3) = B 1 1 * N₁ := by
    simpa [T₁, T₂, W, hB9_10, hB23_zero, hB10_10, hB54, hB10, hB55, hB56, hz11_10, hz12_10,
      ← Algebra.smul_def, Algebra.smul_mul_assoc] using hBentry 5 10
  have hB33_eq_B00 : B 3 3 = (β ^ 5 / α ^ 3) • B 0 0 := by
    rw [← hB33, ← hB22_11, ← hB22, smul_smul, smul_smul]; congr 1; field_simp
  have hscalar_M : (β ^ 5 / α ^ 3) * (β / α) = ((β ^ 3 / α ^ 2) ^ 2 : K) := by field_simp
  have hscalar_N : (β ^ 2 / α) * (β / α) = (β ^ 3 / α ^ 2 : K) := by field_simp
  have hM_intertwine : B 3 3 * M₁ = (β ^ 3 / α ^ 2) ^ 2 • (M₂ * B 3 3) :=
    (congr_arg (· * M₁) hB33_eq_B00).trans
      (by rw [Algebra.smul_mul_assoc, ← hM_step, smul_smul, hscalar_M])
  have hN_intertwine : B 3 3 * N₁ = (β ^ 3 / α ^ 2) • (N₂ * B 3 3) :=
    (congr_arg (· * N₁) hB33.symm).trans
      (by rw [Algebra.smul_mul_assoc, ← hN_step, smul_smul, hscalar_N])
  have h_below3 (r c : Fin 13) (hr : 3 ≤ r.val) (hc : c.val < 3) : B r c = 0 := by
    by_cases hr6 : 6 ≤ r.val
    · exact hA₁ r c hr6 (by omega)
    · fin_cases r <;> dsimp at hr hr6 ⊢ <;> try omega
      · fin_cases c <;> dsimp at hc ⊢ <;> try omega
        · exact hS₁₁_1 3 0 (by decide) (by decide)
        · exact hS₁₁_1 3 1 (by decide) (by decide)
      · fin_cases c <;> dsimp at hc ⊢ <;> try omega
        · exact hS₁₁_2 4 0 (by decide) (by decide)
        · exact hS₁₁_2 4 1 (by decide) (by decide)
        · exact hS₁₁_2 4 2 (by decide) (by decide)
      · fin_cases c <;> dsimp at hc ⊢ <;> try omega
        · exact hS₁₁_2 5 0 (by decide) (by decide)
        · exact hS₁₁_2 5 1 (by decide) (by decide)
        · exact hS₁₁_2 5 2 (by decide) (by decide)
  have h_col3 (r : Fin 13) (hr : 4 ≤ r.val) : B r 3 = 0 := by
    by_cases hr6 : 6 ≤ r.val
    · exact hA₁ r 3 hr6 (by decide)
    · fin_cases r <;> dsimp at hr hr6 ⊢ <;> try omega
      · exact hS₁₁_2 4 3 (by decide) (by decide)
      · exact hS₁₁_2 5 3 (by decide) (by decide)
  have hUnit : IsUnit (B 3 3) := isUnit_entry_three_three_of_upper_tri S h_below3 h_col3
  let Z : (Matrix n n K)ˣ := hUnit.unit
  have hZ : Z.val = B 3 3 := rfl
  refine ⟨Z, ?_, ?_⟩
  · calc
      M₁ = Z⁻¹.val * (Z.val * M₁) := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = Z⁻¹.val * ((β ^ 3 / α ^ 2) ^ 2 • (M₂ * Z.val)) := by rw [hZ, hM_intertwine]
      _ = (β ^ 3 / α ^ 2) ^ 2 • (Z⁻¹.val * M₂ * Z.val) := by
        rw [Algebra.mul_smul_comm, Matrix.mul_assoc]
  · calc
      N₁ = Z⁻¹.val * (Z.val * N₁) := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = Z⁻¹.val * ((β ^ 3 / α ^ 2) • (N₂ * Z.val)) := by rw [hZ, hN_intertwine]
      _ = (β ^ 3 / α ^ 2) • (Z⁻¹.val * N₂ * Z.val) := by
        rw [Algebra.mul_smul_comm, Matrix.mul_assoc]

/-- For matrix pairs `(M₁, N₁)` and `(M₂, N₂)` in $E_1(K)$, simultaneous similarity of the
evaluation of `n23WDefPair K` at `(M₁, N₁)` and the evaluation of `(n23WDefA₀ K, n23HatForm ...)`
at `(M₂, N₂)` implies simultaneous similarity of `(M₁, N₁)` and `(M₂, N₂)`. -/
theorem isSimilarPair_of_isSimilarPair_evalFreeAlgIn_n23HatForm
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M₁ N₁ M₂ N₂ : Matrix n n K} (h₁ : IsEigenvalueOnePair (M₁, N₁))
    (h₂ : IsEigenvalueOnePair (M₂, N₂)) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    {H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇ : Matrix (Fin 2) (Fin 2) (FreeAlgebra K (Fin 2))}
    (hsim : IsSimilarPair
      (evalFreeAlgIn M₁ N₁ (n23WDefA₀ K), evalFreeAlgIn M₁ N₁ (n23WDefB₀ K))
      (evalFreeAlgIn M₂ N₂ (n23WDefA₀ K),
       evalFreeAlgIn M₂ N₂
         (n23HatForm (algebraMap K _ (β ^ 2 / α)) (algebraMap K _ (β / α))
           (n23BlockT K) (n23BlockW K) H₁₅ H₁₆ H₁₇ H₂₆ H₂₇ H₃₇))) :
    IsSimilarPair (M₁, N₁) (M₂, N₂) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim (M₁, N₁) (M₂, N₂) ▸ IsSimilarPair.refl (M₁, N₁)
  · obtain ⟨Z, hM₁, hN₁⟩ :=
      exists_smul_conj_of_isSimilarPair_evalFreeAlgIn_n23HatForm hα hβ hsim
    have hc : β ^ 3 / α ^ 2 = 1 :=
      eq_one_of_hasAllEigenvaluesOne_smul_conj
        (isEigenvalueOnePair_iff.mp h₁).2 (isEigenvalueOnePair_iff.mp h₂).2 hN₁
    rw [hc, one_pow, one_smul] at hM₁
    rw [hc, one_smul] at hN₁
    exact ((isSimilarPair_def _ _).mpr ⟨Z, hM₁, hN₁⟩).symm

/-- The $13 \times 13$ pair `n23WDefPair K` is wildness-defining relative to $E_1(K)$: for any
pairs `(M₁, N₁)` and `(M₂, N₂)` in $E_1(K)$, polynomial similarity of their block evaluations of
`n23WDefPair K` implies simultaneous similarity of `(M₁, N₁)` and `(M₂, N₂)`. -/
theorem isSimilarPair_of_isPolynomiallySimilar_evalFreeAlgIn_n23WDefPair
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {M₁ N₁ M₂ N₂ : Matrix n n K}
    (h₁ : IsEigenvalueOnePair (M₁, N₁)) (h₂ : IsEigenvalueOnePair (M₂, N₂))
    (hsim : IsPolynomiallySimilar
      (evalFreeAlgIn M₁ N₁ (n23WDefA₀ K), evalFreeAlgIn M₁ N₁ (n23WDefB₀ K))
      (evalFreeAlgIn M₂ N₂ (n23WDefA₀ K), evalFreeAlgIn M₂ N₂ (n23WDefB₀ K))) :
    IsSimilarPair (M₁, N₁) (M₂, N₂) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim (M₁, N₁) (M₂, N₂) ▸ IsSimilarPair.refl (M₁, N₁)
  · have hP₁ : IsN23Pair (evalFreeAlgIn M₁ N₁ (n23WDefA₀ K), evalFreeAlgIn M₁ N₁ (n23WDefB₀ K)) :=
      isN23Pair_evalFreeAlgIn_n23WDefPair M₁ N₁
    have hP₂ : IsN23Pair (evalFreeAlgIn M₂ N₂ (n23WDefA₀ K), evalFreeAlgIn M₂ N₂ (n23WDefB₀ K)) :=
      isN23Pair_evalFreeAlgIn_n23WDefPair M₂ N₂
    obtain ⟨α, β, α₁, α₂, γ, β₁, β₂, hα, hβ, hsim_quad⟩ :=
      (isPolynomiallySimilar_iff_exists_specialQuad hP₂ hP₁
        (evalFreeAlgIn_n23WDefB₀_sq_ne_smul M₂ N₂)).mp hsim.symm
    obtain ⟨H₁₅, H₁₆, H₁₇, H₂₆, H₂₇, H₃₇, hsim_hat⟩ :=
      exists_n23HatForm_isSimilarPair_bivarEval_evalFreeAlgIn M₂ N₂
        (α₁ := α₁) (α₂ := α₂) (γ := γ) (β₁ := β₁) (β₂ := β₂) hα hβ
    exact isSimilarPair_of_isSimilarPair_evalFreeAlgIn_n23HatForm h₁ h₂ hα hβ
      (hsim_quad.symm.trans hsim_hat)

/-! ### Wildness Definitions and Main Theorem -/

section Defs

variable {m K : Type*} [Fintype m] [DecidableEq m] [Field K]

/-- A matrix pair `P₀` over `FreeAlgebra K (Fin 2)` is *wildness-defining for polynomial
similarity* on $\mathcal{N}(K)$ if `P₀` is a commuting nilpotent pair and polynomial similarity of
its evaluations at `(M₁, N₁)` and `(M₂, N₂)` implies simultaneous similarity of `(M₁, N₁)` and
`(M₂, N₂)` for all `n : ℕ` and `n × n` matrix pairs over `K`. -/
def IsWDefiningPolySim
    (P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))) : Prop :=
  IsCommutingNilpotentPair P₀ ∧ ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
    IsPolynomiallySimilar (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
      (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2) → IsSimilarPair (M₁, N₁) (M₂, N₂)

/-- Definitional unfolding of `Matrix.IsWDefiningPolySim`. -/
theorem isWDefiningPolySim_def
    (P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))) :
    IsWDefiningPolySim P₀ ↔
      IsCommutingNilpotentPair P₀ ∧ ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
        IsPolynomiallySimilar (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
          (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2) →
          IsSimilarPair (M₁, N₁) (M₂, N₂) := by rfl

/-- A matrix pair `P₀` over `FreeAlgebra K (Fin 2)` is *wildness-defining for polynomial
similarity on $\mathcal{N}_{23}(K)$* if `P₀` belongs to $\mathcal{N}_{23}(F_2)$ and polynomial
similarity of its evaluations at `(M₁, N₁)` and `(M₂, N₂)` implies simultaneous similarity of
`(M₁, N₁)` and `(M₂, N₂)` for all `n : ℕ` and `n × n` matrix pairs over `K`. -/
def IsWDefiningN23PolySim
    (P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))) : Prop :=
  IsN23Pair P₀ ∧ ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
    IsPolynomiallySimilar (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
      (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2) → IsSimilarPair (M₁, N₁) (M₂, N₂)

/-- Definitional unfolding of `Matrix.IsWDefiningN23PolySim`. -/
theorem isWDefiningN23PolySim_def
    (P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))) :
    IsWDefiningN23PolySim P₀ ↔
      IsN23Pair P₀ ∧ ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
        IsPolynomiallySimilar (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
          (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2) →
          IsSimilarPair (M₁, N₁) (M₂, N₂) := by rfl

/-- A matrix pair `P₀` over `FreeAlgebra K (Fin 2)` is *wildness-defining for quadratic polynomial
similarity on $\mathcal{N}_{23}(K)$* if `P₀` belongs to $\mathcal{N}_{23}(F_2)$ and quadratic
polynomial similarity of its evaluations at `(M₁, N₁)` and `(M₂, N₂)` implies simultaneous
similarity of `(M₁, N₁)` and `(M₂, N₂)` for all `n : ℕ` and `n × n` matrix pairs over `K`. -/
def IsWDefiningN23QuadPolySim
    (P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))) : Prop :=
  IsN23Pair P₀ ∧ ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
    IsQuadraticallyPolynomiallySimilar (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
      (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2) → IsSimilarPair (M₁, N₁) (M₂, N₂)

/-- Definitional unfolding of `Matrix.IsWDefiningN23QuadPolySim`. -/
theorem isWDefiningN23QuadPolySim_def
    (P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))) :
    IsWDefiningN23QuadPolySim P₀ ↔
      IsN23Pair P₀ ∧ ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
        IsQuadraticallyPolynomiallySimilar (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
          (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2) →
          IsSimilarPair (M₁, N₁) (M₂, N₂) := by rfl

/-- Every wildness-defining pair in $\mathcal{N}_{23}(F_2)$ is a wildness-defining pair in
$\mathcal{N}(F_2)$. -/
theorem IsWDefiningN23PolySim.isWDefiningPolySim
    {P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))}
    (h : IsWDefiningN23PolySim P₀) : IsWDefiningPolySim P₀ :=
  ⟨h.1.isCommutingNilpotentPair, h.2⟩

private lemma isN23Pair_evalFreeAlgIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))}
    (hP₀ : IsN23Pair P₀) (M N : Matrix ι ι K) :
    IsN23Pair (evalFreeAlgIn M N P₀.1, evalFreeAlgIn M N P₀.2) := by
  obtain ⟨hcomm, hA2, hB3, hAB2⟩ := (isN23Pair_def P₀).mp hP₀
  exact (isN23Pair_iff _ _).mpr ⟨hcomm.map (evalFreeAlgIn M N),
    by rw [← map_pow, hA2, map_zero], by rw [← map_pow, hB3, map_zero],
    by rw [← map_pow, ← map_mul, hAB2, map_zero]⟩

/-- Quadratic and full wildness-defining properties on $\mathcal{N}_{23}(K)$ coincide. -/
@[simp, grind =]
theorem isWDefiningN23QuadPolySim_iff
    {P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))} :
    IsWDefiningN23QuadPolySim P₀ ↔ IsWDefiningN23PolySim P₀ := by
  rw [isWDefiningN23QuadPolySim_def, isWDefiningN23PolySim_def]
  refine ⟨fun ⟨hP₀, h⟩ ↦ ⟨hP₀, fun n M₁ N₁ M₂ N₂ hsim ↦ h n M₁ N₁ M₂ N₂ ?_⟩,
    fun ⟨hP₀, h⟩ ↦ ⟨hP₀, fun n M₁ N₁ M₂ N₂ hsim ↦ h n M₁ N₁ M₂ N₂ hsim.isPolynomiallySimilar⟩⟩
  exact (isQuadraticallyPolynomiallySimilar_iff_of_isN23Pair
    (isN23Pair_evalFreeAlgIn hP₀ M₁ N₁) (isN23Pair_evalFreeAlgIn hP₀ M₂ N₂)).mpr hsim

private lemma evalFreeAlgIn_reindex_right {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (M N : Matrix ι₁ ι₁ K)
    (C : Matrix m m (FreeAlgebra K (Fin 2))) :
    evalFreeAlgIn (Matrix.reindex e e M) (Matrix.reindex e e N) C =
      Matrix.reindex (Equiv.prodCongr (Equiv.refl m) e) (Equiv.prodCongr (Equiv.refl m) e)
        (evalFreeAlgIn M N C) := by
  let ψ : Matrix ι₁ ι₁ K ≃ₐ[K] Matrix ι₂ ι₂ K := Matrix.reindexAlgEquiv K K e
  have hlift : ψ.toAlgHom.comp (FreeAlgebra.lift K ![M, N]) =
      FreeAlgebra.lift K ![Matrix.reindex e e M, Matrix.reindex e e N] := by
    ext k; fin_cases k <;> simp [ψ]
  ext ⟨i, r⟩ ⟨j, s⟩
  simpa [ψ, evalFreeAlgIn_apply] using
    (congr_fun (congr_fun (DFunLike.congr_fun hlift (C i j)) r) s).symm

/-- A wildness-defining pair `P₀` for polynomial similarity recovers simultaneous similarity over
any arbitrary finite index type `ι`. -/
theorem IsWDefiningPolySim.isSimilarPair_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))}
    (hP₀ : IsWDefiningPolySim P₀) {M₁ N₁ M₂ N₂ : Matrix ι ι K}
    (hsim : IsPolynomiallySimilar
      (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
      (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2)) :
    IsSimilarPair (M₁, N₁) (M₂, N₂) := by
  let e := Fintype.equivFin ι
  have hsim' := (isPolynomiallySimilar_reindex_iff (Equiv.prodCongr (Equiv.refl m) e)).mpr hsim
  dsimp only [Prod.map_apply] at hsim'
  rw [← evalFreeAlgIn_reindex_right, ← evalFreeAlgIn_reindex_right,
    ← evalFreeAlgIn_reindex_right, ← evalFreeAlgIn_reindex_right] at hsim'
  exact (isSimilarPair_reindex_iff e).mp (hP₀.2 (Fintype.card ι) _ _ _ _ hsim')

/-- A wildness-defining pair `P₀` for polynomial similarity on $\mathcal{N}_{23}(K)$ recovers
simultaneous similarity over any arbitrary finite index type `ι`. -/
theorem IsWDefiningN23PolySim.isSimilarPair_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₀ : Matrix m m (FreeAlgebra K (Fin 2)) × Matrix m m (FreeAlgebra K (Fin 2))}
    (hP₀ : IsWDefiningN23PolySim P₀) {M₁ N₁ M₂ N₂ : Matrix ι ι K}
    (hsim : IsPolynomiallySimilar
      (evalFreeAlgIn M₁ N₁ P₀.1, evalFreeAlgIn M₁ N₁ P₀.2)
      (evalFreeAlgIn M₂ N₂ P₀.1, evalFreeAlgIn M₂ N₂ P₀.2)) :
    IsSimilarPair (M₁, N₁) (M₂, N₂) :=
  hP₀.isWDefiningPolySim.isSimilarPair_of_fintype hsim

end Defs

/-- Classifying commuting nilpotent matrix pairs in $\mathcal{N}(K)$ up to polynomial similarity is
*wild* if there exists a `Fin m`-indexed wildness-defining pair `P₀` over
`FreeAlgebra K (Fin 2)`. -/
def IsWildPolySim (K : Type*) [Field K] : Prop :=
  ∃ (m : ℕ) (P₀ : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2)) ×
    Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2))), IsWDefiningPolySim P₀

/-- Definitional unfolding of `Matrix.IsWildPolySim`. -/
theorem isWildPolySim_def (K : Type*) [Field K] :
    IsWildPolySim K ↔
      ∃ (m : ℕ) (P₀ : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2)) ×
        Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2))), IsWDefiningPolySim P₀ := by rfl

/-- Classifying matrix pairs in $\mathcal{N}_{23}(K)$ up to polynomial similarity is *wild* if
there exists a `Fin m`-indexed wildness-defining pair `P₀` in $\mathcal{N}_{23}(F_2)$. -/
def IsWildN23PolySim (K : Type*) [Field K] : Prop :=
  ∃ (m : ℕ) (P₀ : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2)) ×
    Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2))), IsWDefiningN23PolySim P₀

/-- Definitional unfolding of `Matrix.IsWildN23PolySim`. -/
theorem isWildN23PolySim_def (K : Type*) [Field K] :
    IsWildN23PolySim K ↔
      ∃ (m : ℕ) (P₀ : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2)) ×
        Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2))), IsWDefiningN23PolySim P₀ := by rfl

/-- Classifying matrix pairs in $\mathcal{N}_{23}(K)$ up to quadratic polynomial similarity is
*wild* if there exists a `Fin m`-indexed wildness-defining pair `P₀` in $\mathcal{N}_{23}(F_2)$
for quadratic polynomial similarity. -/
def IsWildN23QuadPolySim (K : Type*) [Field K] : Prop :=
  ∃ (m : ℕ) (P₀ : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2)) ×
    Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2))), IsWDefiningN23QuadPolySim P₀

/-- Definitional unfolding of `Matrix.IsWildN23QuadPolySim`. -/
theorem isWildN23QuadPolySim_def (K : Type*) [Field K] :
    IsWildN23QuadPolySim K ↔
      ∃ (m : ℕ) (P₀ : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2)) ×
        Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2))), IsWDefiningN23QuadPolySim P₀ := by rfl

/-- Wildness of quadratic polynomial similarity on $\mathcal{N}_{23}(K)$ coincides with wildness of
full polynomial similarity on $\mathcal{N}_{23}(K)$. -/
@[simp, grind =]
theorem isWildN23QuadPolySim_iff {K : Type*} [Field K] :
    IsWildN23QuadPolySim K ↔ IsWildN23PolySim K := by
  simp only [isWildN23QuadPolySim_def, isWildN23PolySim_def, isWDefiningN23QuadPolySim_iff]

/-- Wildness of polynomial similarity on $\mathcal{N}_{23}(K)$ implies wildness of polynomial
similarity on $\mathcal{N}(K)$. -/
theorem IsWildN23PolySim.isWildPolySim {K : Type*} [Field K] (h : IsWildN23PolySim K) :
    IsWildPolySim K :=
  let ⟨m, P₀, hP₀⟩ := h
  ⟨m, P₀, hP₀.isWDefiningPolySim⟩

/-- Equivalence of `Matrix.IsWDefiningPolySim` for `Fin k`-indexed pairs with its formulation via
`Matrix.evalFreeAlgFin` on `Fin (k * n)` matrices. -/
theorem isWDefiningPolySim_iff_evalFreeAlgFin {k : ℕ} {K : Type*} [Field K]
    {P₀ : Matrix (Fin k) (Fin k) (FreeAlgebra K (Fin 2)) ×
      Matrix (Fin k) (Fin k) (FreeAlgebra K (Fin 2))} :
    IsWDefiningPolySim P₀ ↔
      IsCommutingNilpotentPair P₀ ∧
        ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
          IsPolynomiallySimilar
            (evalFreeAlgFin M₁ N₁ P₀.1, evalFreeAlgFin M₁ N₁ P₀.2)
            (evalFreeAlgFin M₂ N₂ P₀.1, evalFreeAlgFin M₂ N₂ P₀.2) →
          IsSimilarPair (M₁, N₁) (M₂, N₂) := by
  rw [isWDefiningPolySim_def]
  simp only [evalFreeAlgFin_eq_reindex]
  exact and_congr_right' (forall_congr' fun n ↦ forall_congr' fun M₁ ↦ forall_congr' fun N₁ ↦
    forall_congr' fun M₂ ↦ forall_congr' fun N₂ ↦
      by rw [← isPolynomiallySimilar_reindex_iff finProdFinEquiv]; rfl)

/-- Equivalence of `Matrix.IsWDefiningN23PolySim` for `Fin k`-indexed pairs with its formulation
via `Matrix.evalFreeAlgFin` on `Fin (k * n)` matrices. -/
theorem isWDefiningN23PolySim_iff_evalFreeAlgFin {k : ℕ} {K : Type*} [Field K]
    {P₀ : Matrix (Fin k) (Fin k) (FreeAlgebra K (Fin 2)) ×
      Matrix (Fin k) (Fin k) (FreeAlgebra K (Fin 2))} :
    IsWDefiningN23PolySim P₀ ↔
      IsN23Pair P₀ ∧
        ∀ (n : ℕ) (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) K),
          IsPolynomiallySimilar
            (evalFreeAlgFin M₁ N₁ P₀.1, evalFreeAlgFin M₁ N₁ P₀.2)
            (evalFreeAlgFin M₂ N₂ P₀.1, evalFreeAlgFin M₂ N₂ P₀.2) →
          IsSimilarPair (M₁, N₁) (M₂, N₂) := by
  rw [isWDefiningN23PolySim_def]
  simp only [evalFreeAlgFin_eq_reindex]
  exact and_congr_right' (forall_congr' fun n ↦ forall_congr' fun M₁ ↦ forall_congr' fun N₁ ↦
    forall_congr' fun M₂ ↦ forall_congr' fun N₂ ↦
      by rw [← isPolynomiallySimilar_reindex_iff finProdFinEquiv]; rfl)

/-! ### The Explicit $39 \times 39$ Composed $w$-Defining Pair and Main Theorem -/

/-- First component of the explicit $39 \times 39$ wildness-defining pair over
`FreeAlgebra K (Fin 2)`, obtained by evaluating `n23WDefA₀ K` at the $3 \times 3$ unipotent pair
`(unipotentWDefP K, unipotentWDefQ K)`. -/
noncomputable def n23FullWDefA₀ (K : Type*) [CommSemiring K] :
    Matrix (Fin 39) (Fin 39) (FreeAlgebra K (Fin 2)) :=
  evalFreeAlgFin (unipotentWDefP K) (unipotentWDefQ K) (n23WDefA₀ K)

/-- Explicit formula defining `Matrix.n23FullWDefA₀`. -/
theorem n23FullWDefA₀_def (K : Type*) [CommSemiring K] :
    n23FullWDefA₀ K = evalFreeAlgFin (unipotentWDefP K) (unipotentWDefQ K) (n23WDefA₀ K) := by rfl

/-- Second component of the explicit $39 \times 39$ wildness-defining pair over
`FreeAlgebra K (Fin 2)`, obtained by evaluating `n23WDefB₀ K` at the $3 \times 3$ unipotent pair
`(unipotentWDefP K, unipotentWDefQ K)`. -/
noncomputable def n23FullWDefB₀ (K : Type*) [CommSemiring K] :
    Matrix (Fin 39) (Fin 39) (FreeAlgebra K (Fin 2)) :=
  evalFreeAlgFin (unipotentWDefP K) (unipotentWDefQ K) (n23WDefB₀ K)

/-- Explicit formula defining `Matrix.n23FullWDefB₀`. -/
theorem n23FullWDefB₀_def (K : Type*) [CommSemiring K] :
    n23FullWDefB₀ K = evalFreeAlgFin (unipotentWDefP K) (unipotentWDefQ K) (n23WDefB₀ K) := by rfl

/-- The explicit $39 \times 39$ wildness-defining pair `(n23FullWDefA₀ K, n23FullWDefB₀ K)` over
`FreeAlgebra K (Fin 2)`. -/
noncomputable def n23FullWDefPair (K : Type*) [CommSemiring K] :
    Matrix (Fin 39) (Fin 39) (FreeAlgebra K (Fin 2)) ×
      Matrix (Fin 39) (Fin 39) (FreeAlgebra K (Fin 2)) :=
  (n23FullWDefA₀ K, n23FullWDefB₀ K)

/-- Explicit formula defining `Matrix.n23FullWDefPair`. -/
theorem n23FullWDefPair_def (K : Type*) [CommSemiring K] :
    n23FullWDefPair K = (n23FullWDefA₀ K, n23FullWDefB₀ K) := by rfl

@[simp] theorem n23FullWDefPair_fst (K : Type*) [CommSemiring K] :
    (n23FullWDefPair K).1 = n23FullWDefA₀ K := by rfl

@[simp] theorem n23FullWDefPair_snd (K : Type*) [CommSemiring K] :
    (n23FullWDefPair K).2 = n23FullWDefB₀ K := by rfl

/-- Over every commutative semiring `K`, the $39 \times 39$ pair `n23FullWDefPair K` belongs to
$\mathcal{N}_{23}(\mathrm{FreeAlgebra}\ K\ (\mathrm{Fin}\ 2))$. -/
theorem isN23Pair_n23FullWDefPair (K : Type*) [CommSemiring K] :
    IsN23Pair (n23FullWDefPair K) := by
  rw [n23FullWDefPair_def, n23FullWDefA₀_def, n23FullWDefB₀_def,
    evalFreeAlgFin_eq_reindex, evalFreeAlgFin_eq_reindex]
  exact (isN23Pair_reindex_iff (finProdFinEquiv (m := 13) (n := 3))).mpr
    (isN23Pair_evalFreeAlgIn_n23WDefPair (K := K) (unipotentWDefP K) (unipotentWDefQ K))

private lemma evalFreeAlgIn_reindex_left {m₁ m₂ ι K A : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype ι] [DecidableEq ι] [CommSemiring K] [Semiring A]
    [Algebra K A] (e : m₁ ≃ m₂) (M N : Matrix ι ι A) (C : Matrix m₁ m₁ (FreeAlgebra K (Fin 2))) :
    evalFreeAlgIn M N (Matrix.reindex e e C) =
      Matrix.reindex (Equiv.prodCongr e (Equiv.refl ι)) (Equiv.prodCongr e (Equiv.refl ι))
        (evalFreeAlgIn M N C) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [evalFreeAlgIn_apply]

/-- Over every field `K`, the $39 \times 39$ pair `n23FullWDefPair K` is wildness-defining for
polynomial similarity on $\mathcal{N}_{23}(K)$. -/
theorem isWDefiningN23PolySim_n23FullWDefPair (K : Type*) [Field K] :
    IsWDefiningN23PolySim (n23FullWDefPair K) := by
  rw [isWDefiningN23PolySim_def]
  refine ⟨isN23Pair_n23FullWDefPair K, fun n M₁ N₁ M₂ N₂ hsim ↦ ?_⟩
  let e₁ : (Fin 13 × Fin 3) × Fin n ≃ Fin 39 × Fin n :=
    Equiv.prodCongr (finProdFinEquiv (m := 13) (n := 3)) (Equiv.refl (Fin n))
  let e₂ : Fin 13 × (Fin 3 × Fin n) ≃ (Fin 13 × Fin 3) × Fin n :=
    (Equiv.prodAssoc (Fin 13) (Fin 3) (Fin n)).symm
  have heval (M N : Matrix (Fin n) (Fin n) K)
      (C : Matrix (Fin 13) (Fin 13) (FreeAlgebra K (Fin 2))) :
      evalFreeAlgIn M N (evalFreeAlgFin (unipotentWDefP K) (unipotentWDefQ K) C) =
        Matrix.reindex e₁ e₁ (Matrix.reindex e₂ e₂
          (evalFreeAlgIn (evalFreeAlgIn M N (unipotentWDefP K))
            (evalFreeAlgIn M N (unipotentWDefQ K)) C)) := by
    rw [evalFreeAlgFin_eq_reindex, evalFreeAlgIn_reindex_left, evalFreeAlgIn_comp]; rfl
  simp only [n23FullWDefPair_fst, n23FullWDefPair_snd, n23FullWDefA₀_def, n23FullWDefB₀_def,
    heval] at hsim
  let U₁ := evalFreeAlgIn M₁ N₁ (unipotentWDefP K)
  let V₁ := evalFreeAlgIn M₁ N₁ (unipotentWDefQ K)
  let U₂ := evalFreeAlgIn M₂ N₂ (unipotentWDefP K)
  let V₂ := evalFreeAlgIn M₂ N₂ (unipotentWDefQ K)
  have hsim₁ : IsPolynomiallySimilar
      (Matrix.reindex e₂ e₂ (evalFreeAlgIn U₁ V₁ (n23WDefA₀ K)),
        Matrix.reindex e₂ e₂ (evalFreeAlgIn U₁ V₁ (n23WDefB₀ K)))
      (Matrix.reindex e₂ e₂ (evalFreeAlgIn U₂ V₂ (n23WDefA₀ K)),
        Matrix.reindex e₂ e₂ (evalFreeAlgIn U₂ V₂ (n23WDefB₀ K))) :=
    (isPolynomiallySimilar_reindex_iff e₁).mp hsim
  have hsim₂ : IsPolynomiallySimilar
      (evalFreeAlgIn U₁ V₁ (n23WDefA₀ K), evalFreeAlgIn U₁ V₁ (n23WDefB₀ K))
      (evalFreeAlgIn U₂ V₂ (n23WDefA₀ K), evalFreeAlgIn U₂ V₂ (n23WDefB₀ K)) :=
    (isPolynomiallySimilar_reindex_iff e₂).mp hsim₁
  exact isSimilarPair_of_isSimilarPair_evalFreeAlgIn_unipotentWDef
    (isSimilarPair_of_isPolynomiallySimilar_evalFreeAlgIn_n23WDefPair
      (isEigenvalueOnePair_evalFreeAlgIn_unipotentWDef M₁ N₁)
      (isEigenvalueOnePair_evalFreeAlgIn_unipotentWDef M₂ N₂) hsim₂)

/-- Over every field `K`, the $39 \times 39$ pair `n23FullWDefPair K` is wildness-defining for
quadratic polynomial similarity on $\mathcal{N}_{23}(K)$. -/
theorem isWDefiningN23QuadPolySim_n23FullWDefPair (K : Type*) [Field K] :
    IsWDefiningN23QuadPolySim (n23FullWDefPair K) :=
  isWDefiningN23QuadPolySim_iff.mpr (isWDefiningN23PolySim_n23FullWDefPair K)

/-- Over every field `K`, the $39 \times 39$ pair `n23FullWDefPair K` is wildness-defining for
polynomial similarity on $\mathcal{N}(K)$. -/
theorem isWDefiningPolySim_n23FullWDefPair (K : Type*) [Field K] :
    IsWDefiningPolySim (n23FullWDefPair K) :=
  (isWDefiningN23PolySim_n23FullWDefPair K).isWDefiningPolySim

/-- Over every field `K`, the problem of classifying pairs of matrices in $\mathcal{N}_{23}(K)$
(commuting pairs `(A, B)` satisfying `A ^ 2 = 0`, `B ^ 3 = 0`, and `A * B ^ 2 = 0`) up to
polynomial similarity is wild. -/
theorem isWildN23PolySim (K : Type*) [Field K] : IsWildN23PolySim K :=
  ⟨39, n23FullWDefPair K, isWDefiningN23PolySim_n23FullWDefPair K⟩

/-- Over every field `K`, the problem of classifying pairs of matrices in $\mathcal{N}_{23}(K)$ up
to quadratic polynomial similarity is wild. -/
theorem isWildN23QuadPolySim (K : Type*) [Field K] : IsWildN23QuadPolySim K :=
  isWildN23QuadPolySim_iff.mpr (isWildN23PolySim K)

/-- Over every field `K`, the problem of classifying pairs of commuting nilpotent matrices in
$\mathcal{N}(K)$ up to polynomial similarity is wild. -/
theorem isWildPolySim (K : Type*) [Field K] : IsWildPolySim K :=
  ⟨39, n23FullWDefPair K, isWDefiningPolySim_n23FullWDefPair K⟩

/-! ### Intended-Domain Non-Vacuity and Separation Witnesses -/

private lemma unipotentTransvection_spec (K : Type*) [Field K] :
    let M₁ : Matrix (Fin 2) (Fin 2) K := 1 + single 0 1 1
    let N₁ : Matrix (Fin 2) (Fin 2) K := 1 + single 1 0 1
    IsEigenvalueOnePair (M₁, N₁) ∧ M₁ * N₁ ≠ N₁ * M₁ := by
  refine ⟨?_, fun hcomm ↦ ?_⟩
  · rw [isEigenvalueOnePair_iff, hasAllEigenvaluesOne_iff_isNilpotent_sub_one,
      hasAllEigenvaluesOne_iff_isNilpotent_sub_one]
    refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩ <;> simp [sq]
  · have h00 := congr_arg (fun M ↦ M 0 0) hcomm
    simp [add_mul, mul_add] at h00

/-- Over every field `K`, evaluating `n23WDefPair K` at the non-commuting $2 \times 2$ unipotent
transvection pair `(1 + E₀₁, 1 + E₁₀)` in $E_1(K)$ produces a pair `(A, B)` in
$\mathcal{N}_{23}(K)$ with `A ≠ 0`, `B ^ 2 ≠ 0`, and `A * B ≠ 0` that is genuinely nonlinearly
polynomially similar (both quadratically and in full) to the distinct pair
`(A + B ^ 2 + A * B, A + B + B ^ 2 + A * B)`. -/
theorem exists_nonlinear_polySim_evalFreeAlgIn_n23WDefPair (K : Type*) [Field K] :
    ∃ M₁ N₁ : Matrix (Fin 2) (Fin 2) K,
      IsEigenvalueOnePair (M₁, N₁) ∧
      M₁ * N₁ ≠ N₁ * M₁ ∧
      let A := evalFreeAlgIn M₁ N₁ (n23WDefA₀ K)
      let B := evalFreeAlgIn M₁ N₁ (n23WDefB₀ K)
      IsN23Pair (A, B) ∧
      A ≠ 0 ∧ B ^ 2 ≠ 0 ∧ A * B ≠ 0 ∧
      (A, B) ≠ (A + B ^ 2 + A * B, A + B + B ^ 2 + A * B) ∧
      IsQuadraticallyPolynomiallySimilar (A, B)
        (A + B ^ 2 + A * B, A + B + B ^ 2 + A * B) ∧
      IsPolynomiallySimilar (A, B)
        (A + B ^ 2 + A * B, A + B + B ^ 2 + A * B) := by
  let M₁ : Matrix (Fin 2) (Fin 2) K := 1 + single 0 1 1
  let N₁ : Matrix (Fin 2) (Fin 2) K := 1 + single 1 0 1
  obtain ⟨hE₁, hnc⟩ := unipotentTransvection_spec K
  let A := evalFreeAlgIn M₁ N₁ (n23WDefA₀ K)
  let B := evalFreeAlgIn M₁ N₁ (n23WDefB₀ K)
  have hAB : IsN23Pair (A, B) := isN23Pair_evalFreeAlgIn_n23WDefPair M₁ N₁
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have hentry := congr_fun (congr_fun h0 (0, 0)) (7, 0)
    simp [A, n23WDefA₀_def] at hentry
  have hB2_ne : B ^ 2 ≠ 0 := by simpa using evalFreeAlgIn_n23WDefB₀_sq_ne_smul M₁ N₁ 0
  have hAB_ne : A * B ≠ 0 := fun h0 ↦ by
    have hmul : evalFreeAlgIn M₁ N₁ (n23WDefA₀ K * n23WDefB₀ K) = 0 := by rwa [map_mul]
    have hentry := congr_fun (congr_fun hmul (0, 0)) (11, 0)
    have h0_11 : (n23WDefA₀ K * n23WDefB₀ K) 0 11 = 1 := by
      rw [n23WDefA₀_def, n23WDefB₀_def, n23ParamA₀_mul_n23ParamB₀]; simp
    simp [h0_11] at hentry
  let Q := (A + B ^ 2 + A * B, A + B + B ^ 2 + A * B)
  have hQ_eq : Q = (bivarEval A B (specialQuadF (1 : K) 1 1),
      bivarEval A B (specialQuadG (1 : K) 1 1 1)) := by simp [Q]
  have hQ_n23 : IsN23Pair Q := hQ_eq ▸ hAB.bivarEval_specialQuad
  have hne : (A, B) ≠ Q := fun heq ↦ by
    have hsum : B ^ 2 + A * B = 0 := by
      simpa [Q, add_assoc] using sub_eq_zero.mpr (congr_arg Prod.fst heq).symm
    have hsmul : B ^ 2 = (-1 : K) • (A * B) := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left hsum
    exact evalFreeAlgIn_n23WDefB₀_sq_ne_smul M₁ N₁ (-1) hsmul
  have hPS : IsPolynomiallySimilar (A, B) Q := by
    refine (isPolynomiallySimilar_iff_exists_specialQuad hAB hQ_n23
      (evalFreeAlgIn_n23WDefB₀_sq_ne_smul M₁ N₁)).mpr
      ⟨1, 1, 1, 1, 1, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
    dsimp only; rw [← hQ_eq]
  exact ⟨M₁, N₁, hE₁, hnc, hAB, hA_ne, hB2_ne, hAB_ne, hne,
    (isQuadraticallyPolynomiallySimilar_iff_of_isN23Pair hAB hQ_n23).mpr hPS, hPS⟩

/-- Over every field `K`, the non-commuting unipotent transvection pair `(1 + E₀₁, 1 + E₁₀)` and
the identity pair `(1, 1)` are non-similar $2 \times 2$ pairs in $E_1(K)$ whose evaluations of the
composed $39 \times 39$ pair `n23FullWDefPair K` belong to $\mathcal{N}_{23}(K)$ and are not
polynomially similar. -/
theorem exists_noncommuting_not_polySim_evalFreeAlgIn_n23FullWDefPair (K : Type*) [Field K] :
    ∃ M₁ N₁ M₂ N₂ : Matrix (Fin 2) (Fin 2) K,
      M₁ * N₁ ≠ N₁ * M₁ ∧
      ¬ IsSimilarPair (M₁, N₁) (M₂, N₂) ∧
      ¬ IsPolynomiallySimilar
        (evalFreeAlgIn M₁ N₁ (n23FullWDefA₀ K), evalFreeAlgIn M₁ N₁ (n23FullWDefB₀ K))
        (evalFreeAlgIn M₂ N₂ (n23FullWDefA₀ K), evalFreeAlgIn M₂ N₂ (n23FullWDefB₀ K)) := by
  let M₁ : Matrix (Fin 2) (Fin 2) K := 1 + single 0 1 1
  let N₁ : Matrix (Fin 2) (Fin 2) K := 1 + single 1 0 1
  have hnc : M₁ * N₁ ≠ N₁ * M₁ := (unipotentTransvection_spec K).2
  have hnsim : ¬ IsSimilarPair (M₁, N₁) (1, 1) := fun hsim ↦ by
    obtain ⟨X, hM₁, _⟩ := (isSimilarPair_def _ _).mp hsim.symm
    dsimp only at hM₁
    rw [Matrix.mul_one, Units.inv_mul] at hM₁
    rw [hM₁, Matrix.one_mul, Matrix.mul_one] at hnc
    exact hnc rfl
  exact ⟨M₁, N₁, 1, 1, hnc, hnsim, fun hPS ↦ hnsim
    ((isWDefiningN23PolySim_n23FullWDefPair K).2 2 M₁ N₁ 1 1 hPS)⟩

end Papers.arxiv_2408_04244
