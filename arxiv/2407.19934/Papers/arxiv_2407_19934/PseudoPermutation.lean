module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Bagheri Bardi, Taher Yazdanpanah, Milos
   Dakovic, Ljubisa Stankovic, "Graph Fourier Transform Enhancement through Envelope
   Extensions", arXiv:2407.19934 (v1), https://arxiv.org/abs/2407.19934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19934.Defs

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dependency Lists, Pseudo-Permutations, and Non-Singularization (Step 1)

Formalization of Section II.A (`Invertibility.tex`, L308–L330 and Remark L360–L363) from
"Graph Fourier Transform Enhancement through Envelope Extensions" (`arXiv:2407.19934v1`) inside
`namespace Papers.arxiv_2407_19934`.

## Main declarations

- **Dependency lists & pseudo-permutations (L310–L311)**:
  `exists_isRowDepList`, `exists_isColDepList`, `depComplEquiv`,
  `isUnit_det_submatrix_compl_of_depLists`, `rank_pseudoPermMatrix`,
  `isPseudoPermutation_pseudoPermMatrix`, `isPseudoPermutation_iff_exists_pseudoPermMatrix`,
  `IsPseudoPermutation.rank_eq`, `card_pseudoPermEquiv`, `pseudoPermMatrix_injective`,
  `card_isPseudoPermutation`, `card_isPseudoPermutation_of_depLists`.
- **Theorem `Edge` Step 1 (L325–L330) & weighted Remark (L360–L363)**:
  `weightedPseudoPermMatrix`, `det_add_weightedPseudoPermMatrix`,
  `isUnit_add_weightedPseudoPermMatrix`, `norm_det_add_weightedPseudoPermMatrix`,
  `isUnit_add_pseudoPermMatrix`, `norm_det_add_pseudoPermMatrix`,
  `abs_det_add_pseudoPermMatrix_eq`, `supportDigraph`, `le_supportDigraph_add_pseudoPermMatrix`,
  `le_supportDigraph_add_weightedPseudoPermMatrix`,
  `adjMatrix_supportDigraph_add_pseudoPermMatrix_eq`,
  `isUnit_adjMatrix_supportDigraph_add_pseudoPermMatrix`, `det_add_of_isPseudoPermutation`,
  `isUnit_add_of_isPseudoPermutation`, `norm_det_add_of_isPseudoPermutation`,
  `abs_det_add_of_isPseudoPermutation`, `card_support_of_isPseudoPermutation`,
  `le_supportDigraph_add_of_isPseudoPermutation`,
  `isUnit_adjMatrix_supportDigraph_add_of_isPseudoPermutation`, and the Case 1 disproof
  `erratum_pseudoPerm_rank_literal_false`.

## Source correspondence

- `Invertibility.tex`:
  - L310–L311: dependency lists `(R, C)` and `g!` pseudo-permutations `Q`.
  - L325–L330: Theorem `\label{Edge}`, Step 1 (non-singularization and determinant identity).
  - L360–L363: weighted non-singularization remark.
-/

open scoped BigOperators Matrix

public section

namespace Papers.arxiv_2407_19934

/-! ### 1. Dependency Lists and Pseudo-Permutations -/

section DepLists

variable {N : ℕ} {K : Type*} [Field K]

private lemma rank_submatrix_row_equiv {m₁ m₂ n : Type*} [Fintype n]
    (A : Matrix m₂ n K) (e : m₁ ≃ m₂) : (A.submatrix e id).rank = A.rank :=
  Matrix.rank_submatrix A e (Equiv.refl n)

private lemma rank_submatrix_col_equiv {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₂ K) (e : n₁ ≃ n₂) : (A.submatrix id e).rank = A.rank :=
  Matrix.rank_submatrix A (Equiv.refl m) e

/-- Every `N × N` matrix over a field admits a row dependency list `R` of cardinality
`N - A.rank` (L310). -/
theorem exists_isRowDepList (A : Matrix (Fin N) (Fin N) K) :
    ∃ R : Finset (Fin N), IsRowDepList A R := by
  obtain ⟨S, hS⟩ := Matrix.exists_row_basis_submatrix A
  let B : Finset (Fin N) := Finset.univ.image S
  let R : Finset (Fin N) := Bᶜ
  have hBcard : B.card = A.rank := by
    rw [Finset.card_image_of_injective _ S.injective, Finset.card_univ, Fintype.card_fin]
  have hBcompl : Rᶜ = B := compl_compl B
  have hRcard : R.card = N - A.rank := by
    rw [Finset.card_compl, Fintype.card_fin, hBcard]
  have hcomplCard : Fintype.card ↥(Rᶜ : Finset (Fin N)) = A.rank := by
    rw [Fintype.card_coe, hBcompl, hBcard]
  let f : Fin A.rank → ↥(Rᶜ : Finset (Fin N)) := fun k ↦
    ⟨S k, by rw [hBcompl]; exact Finset.mem_image_of_mem S (Finset.mem_univ k)⟩
  have hfinj : Function.Injective f := fun i j h ↦ S.injective (congrArg Subtype.val h)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [Fintype.card_fin, hcomplCard]⟩
  let e : Fin A.rank ≃ ↥(Rᶜ : Finset (Fin N)) := Equiv.ofBijective f hfbij
  have hsub : (A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) id).submatrix e id =
      A.submatrix S id := by
    ext i j
    rfl
  refine ⟨R, (isRowDepList_iff).mpr ⟨hRcard, ?_⟩⟩
  rw [← rank_submatrix_row_equiv _ e, hsub, hS]

private lemma isColDepList_iff_isRowDepList_transpose (A : Matrix (Fin N) (Fin N) K)
    (C : Finset (Fin N)) : IsColDepList A C ↔ IsRowDepList Aᵀ C := by
  rw [isColDepList_iff, isRowDepList_iff, Matrix.rank_transpose]
  have htr : (Aᵀ.submatrix (fun i : ↥(Cᶜ : Finset (Fin N)) ↦ i.1) id) =
      (A.submatrix id (fun j : ↥(Cᶜ : Finset (Fin N)) ↦ j.1))ᵀ := by
    ext i j
    rfl
  rw [htr, Matrix.rank_transpose]

/-- Every `N × N` matrix over a field admits a column dependency list `C` of cardinality
`N - A.rank` (L310). -/
theorem exists_isColDepList (A : Matrix (Fin N) (Fin N) K) :
    ∃ C : Finset (Fin N), IsColDepList A C := by
  obtain ⟨C, hC⟩ := exists_isRowDepList Aᵀ
  exact ⟨C, (isColDepList_iff_isRowDepList_transpose A C).mpr hC⟩

/-- The complement `(Rᶜ : Finset (Fin N))` of a row dependency list has cardinality `A.rank`. -/
theorem card_compl_of_isRowDepList {A : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N)}
    (hR : IsRowDepList A R) : (Rᶜ : Finset (Fin N)).card = A.rank := by
  rw [isRowDepList_iff] at hR
  have hle : A.rank ≤ N := by simpa [Fintype.card_fin] using A.rank_le_height
  rw [Finset.card_compl, Fintype.card_fin, hR.1]
  omega

/-- The complement `(Cᶜ : Finset (Fin N))` of a column dependency list has cardinality `A.rank`. -/
theorem card_compl_of_isColDepList {A : Matrix (Fin N) (Fin N) K} {C : Finset (Fin N)}
    (hC : IsColDepList A C) : (Cᶜ : Finset (Fin N)).card = A.rank := by
  rw [isColDepList_iff] at hC
  have hle : A.rank ≤ N := by simpa [Fintype.card_fin] using A.rank_le_width
  rw [Finset.card_compl, Fintype.card_fin, hC.1]
  omega

/-- Canonical order-preserving bijection between the surviving rows `Rᶜ` and surviving columns `Cᶜ`
determined by row and column dependency lists `R` and `C`. -/
noncomputable def depComplEquiv {A : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C) :
    ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N)) :=
  ((Rᶜ : Finset (Fin N)).orderIsoOfFin (card_compl_of_isRowDepList hR)).symm.toEquiv.trans
    ((Cᶜ : Finset (Fin N)).orderIsoOfFin (card_compl_of_isColDepList hC)).toEquiv

/-- Removing row dependency list `R` and column dependency list `C` leaves a nonsingular
`(N - g) × (N - g)` submatrix `A₀` for any bijection `e₀ : Rᶜ ≃ Cᶜ` (L327). -/
theorem isUnit_det_submatrix_compl_of_depLists {A : Matrix (Fin N) (Fin N) K}
    {R C : Finset (Fin N)} (hR : IsRowDepList A R) (hC : IsColDepList A C)
    (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) :
    IsUnit (A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1)
      (fun j : ↥(Rᶜ : Finset (Fin N)) ↦ (e₀ j).1)).det := by
  have hcard : Fintype.card ↥(Rᶜ : Finset (Fin N)) = A.rank := by
    rw [Fintype.card_coe, card_compl_of_isRowDepList hR]
  rw [Matrix.isUnit_det_submatrix_iff_row_col_rank_eq hcard]
  refine ⟨(isRowDepList_iff.mp hR).2, ?_⟩
  have hcol : A.submatrix id (fun j : ↥(Rᶜ : Finset (Fin N)) ↦ (e₀ j).1) =
      (A.submatrix id (fun j : ↥(Cᶜ : Finset (Fin N)) ↦ j.1)).submatrix id e₀ := by
    ext i j
    rfl
  rw [hcol, rank_submatrix_col_equiv _ e₀]
  exact (isColDepList_iff.mp hC).2

/-- Every canonical pseudo-permutation matrix `pseudoPermMatrix K e` for `e : R ≃ C` has rank
`R.card`. -/
theorem rank_pseudoPermMatrix {R C : Finset (Fin N)} (e : R ≃ C) :
    (pseudoPermMatrix K e).rank = R.card := by
  let L : Matrix (Fin N) R K := Matrix.of fun i r ↦ if i = r.1 then 1 else 0
  let U : Matrix R (Fin N) K := Matrix.of fun r j ↦ if (e r).1 = j then 1 else 0
  have hfac : L * U = pseudoPermMatrix K e := by
    ext i j
    rw [Matrix.mul_apply, pseudoPermMatrix_apply]
    by_cases hi : i ∈ R
    · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
      · simp [L, U]
      · intro r _ hr
        have hne : i ≠ r.1 := fun heq ↦ hr (Subtype.ext heq.symm)
        simp [L, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hne : i ≠ r.1 := fun heq ↦ hi (heq ▸ r.2)
        simp [L, hne]
  have hle : (pseudoPermMatrix K e).rank ≤ R.card := by
    rw [← hfac]
    exact (Matrix.rank_mul_le_left L U).trans
      (by simpa [Fintype.card_coe] using L.rank_le_card_width)
  have hsub : (pseudoPermMatrix K e).submatrix (fun i : R ↦ i.1) (fun j : R ↦ (e j).1) =
      (1 : Matrix R R K) := by
    ext i j
    rw [Matrix.submatrix_apply, pseudoPermMatrix_apply, dite_eq_left i.2, Matrix.one_apply]
    have heq : ((e ⟨i.1, i.2⟩).1 = (e j).1) ↔ (i = j) :=
      ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
    simp [heq]
  have hge : R.card ≤ (pseudoPermMatrix K e).rank := by
    calc R.card = Fintype.card R := (Fintype.card_coe R).symm
      _ = (1 : Matrix R R K).rank := (Matrix.rank_one (n := R) (R := K)).symm
      _ = ((pseudoPermMatrix K e).submatrix (fun i : R ↦ i.1)
            (fun j : R ↦ (e j).1)).rank := by rw [hsub]
      _ ≤ (pseudoPermMatrix K e).rank := Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hle hge

/-- Every `pseudoPermMatrix K e` for `e : R ≃ C` satisfies `IsPseudoPermutation R C` (L311). -/
theorem isPseudoPermutation_pseudoPermMatrix {R C : Finset (Fin N)} (e : R ≃ C) :
    IsPseudoPermutation R C (pseudoPermMatrix K e) := by
  rw [isPseudoPermutation_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Fintype.card_coe] using Fintype.card_congr e
  · intro i j
    rw [pseudoPermMatrix_apply]
    split_ifs <;> simp
  · intro i j hij
    rw [pseudoPermMatrix_apply] at hij
    by_cases hi : i ∈ R
    · rw [dite_eq_left hi] at hij
      by_cases hj : (e ⟨i, hi⟩).1 = j
      · exact ⟨hi, hj ▸ (e ⟨i, hi⟩).2⟩
      · simp [hj] at hij
    · simp [hi] at hij
  · intro i hi
    refine ⟨(e ⟨i, hi⟩).1, by simp [hi], fun j hj ↦ ?_⟩
    dsimp at hj
    rw [pseudoPermMatrix_apply, dite_eq_left hi] at hj
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hj
    exact zero_ne_one hj
  · intro j hj
    refine ⟨(e.symm ⟨j, hj⟩).1, ?_, fun i hi ↦ ?_⟩
    · have hmem : (e.symm ⟨j, hj⟩).1 ∈ R := (e.symm ⟨j, hj⟩).2
      dsimp
      rw [pseudoPermMatrix_apply, dite_eq_left hmem,
        ite_eq_left (congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩))]
    · dsimp at hi
      rw [pseudoPermMatrix_apply] at hi
      by_cases hmem : i ∈ R
      · rw [dite_eq_left hmem] at hi
        by_cases hmatch : (e ⟨i, hmem⟩).1 = j
        · exact congrArg Subtype.val
            ((e.eq_symm_apply).mpr (Subtype.ext hmatch : e ⟨i, hmem⟩ = ⟨j, hj⟩))
        · rw [ite_eq_right hmatch] at hi
          exact absurd hi zero_ne_one
      · rw [dite_eq_right hmem] at hi
        exact absurd hi zero_ne_one

/-- Bidirectional characterization (`Invertibility.tex`, L311): `IsPseudoPermutation R C Q` holds
iff `Q = pseudoPermMatrix K e` for a (unique) bijection `e : R ≃ C`. -/
theorem isPseudoPermutation_iff_exists_pseudoPermMatrix {R C : Finset (Fin N)}
    {Q : Matrix (Fin N) (Fin N) K} :
    IsPseudoPermutation R C Q ↔ ∃ e : R ≃ C, Q = pseudoPermMatrix K e := by
  classical
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · obtain ⟨_, h01, hsupp, hrow, hcol⟩ := (isPseudoPermutation_iff).mp hQ
    have hr_ex : ∀ r : R, ∃ c : C, Q r.1 c.1 = 1 := fun r ↦ by
      obtain ⟨j, hj, _⟩ := hrow r.1 r.2
      exact ⟨⟨j, (hsupp r.1 j (hj ▸ one_ne_zero)).2⟩, hj⟩
    have hc_ex : ∀ c : C, ∃ r : R, Q r.1 c.1 = 1 := fun c ↦ by
      obtain ⟨i, hi, _⟩ := hcol c.1 c.2
      exact ⟨⟨i, (hsupp i c.1 (hi ▸ one_ne_zero)).1⟩, hi⟩
    let toFun : R → C := fun r ↦ Classical.choose (hr_ex r)
    let invFun : C → R := fun c ↦ Classical.choose (hc_ex c)
    have hto : ∀ r : R, Q r.1 (toFun r).1 = 1 := fun r ↦ Classical.choose_spec (hr_ex r)
    have hinv : ∀ c : C, Q (invFun c).1 c.1 = 1 := fun c ↦ Classical.choose_spec (hc_ex c)
    let e : R ≃ C :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun r ↦ Subtype.ext <| by
          obtain ⟨_, _, huniq⟩ := hcol (toFun r).1 (toFun r).2
          exact (huniq (invFun (toFun r)).1 (hinv (toFun r))).trans (huniq r.1 (hto r)).symm
        right_inv := fun c ↦ Subtype.ext <| by
          obtain ⟨_, _, huniq⟩ := hrow (invFun c).1 (invFun c).2
          exact (huniq (toFun (invFun c)).1 (hto (invFun c))).trans (huniq c.1 (hinv c)).symm }
    refine ⟨e, ?_⟩
    ext i j
    rw [pseudoPermMatrix_apply]
    by_cases hi : i ∈ R
    · rw [dite_eq_left hi]
      by_cases hj : (e ⟨i, hi⟩).1 = j
      · rw [ite_eq_left hj, ← hj]
        exact hto ⟨i, hi⟩
      · rw [ite_eq_right hj]
        by_contra hne
        rcases h01 i j with h0 | h1
        · exact hne h0
        · obtain ⟨_, _, huniq⟩ := hrow i hi
          exact hj ((huniq (e ⟨i, hi⟩).1 (hto ⟨i, hi⟩)).trans (huniq j h1).symm)
    · rw [dite_eq_right hi]
      by_contra hne
      exact hi (hsupp i j hne).1
  · rintro ⟨e, rfl⟩
    exact isPseudoPermutation_pseudoPermMatrix e

/-- Every matrix satisfying `IsPseudoPermutation R C Q` has rank `R.card` (L311). -/
theorem IsPseudoPermutation.rank_eq {R C : Finset (Fin N)} {Q : Matrix (Fin N) (Fin N) K}
    (hQ : IsPseudoPermutation R C Q) : Q.rank = R.card := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  exact rank_pseudoPermMatrix e

/-- For any subsets `R, C` of cardinality `g`, there are `g!` bijections `e : R ≃ C` (L311). -/
theorem card_pseudoPermEquiv {R C : Finset (Fin N)} {g : ℕ} (hR : R.card = g) (hC : C.card = g) :
    Fintype.card (R ≃ C) = Nat.factorial g := by
  have hR' : Fintype.card R = g := by rw [Fintype.card_coe, hR]
  have hC' : Fintype.card C = g := by rw [Fintype.card_coe, hC]
  let eR : R ≃ Fin g := Fintype.equivFinOfCardEq hR'
  let eC : C ≃ Fin g := Fintype.equivFinOfCardEq hC'
  have hbij : (R ≃ C) ≃ Equiv.Perm (Fin g) := Equiv.equivCongr eR eC
  rw [Fintype.card_congr hbij, Fintype.card_perm, Fintype.card_fin]

/-- Over any `0`/`1` type with `1 ≠ 0`, `e ↦ pseudoPermMatrix R₀ e` is injective on `R ≃ C`. -/
theorem pseudoPermMatrix_injective (R₀ : Type*) [Zero R₀] [One R₀] [NeZero (1 : R₀)]
    {R C : Finset (Fin N)} :
    Function.Injective (pseudoPermMatrix R₀ : (R ≃ C) → Matrix (Fin N) (Fin N) R₀) := by
  intro e₁ e₂ h
  ext1 i
  apply Subtype.ext
  have hmem := congrFun (congrFun h i.1) (e₁ i).1
  rw [pseudoPermMatrix_apply, pseudoPermMatrix_apply, dite_eq_left i.2, dite_eq_left i.2,
    ite_eq_left rfl] at hmem
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at hmem
  exact one_ne_zero hmem

/-- For any subsets `R, C` of cardinality `g`, there are `g!` matrices `Q` satisfying
`IsPseudoPermutation R C Q` over any field `K` (`Invertibility.tex`, L311). -/
theorem card_isPseudoPermutation {R C : Finset (Fin N)} {g : ℕ}
    (hR : R.card = g) (hC : C.card = g) :
    Nat.card {Q : Matrix (Fin N) (Fin N) K // IsPseudoPermutation R C Q} = Nat.factorial g := by
  let f : (R ≃ C) → {Q : Matrix (Fin N) (Fin N) K // IsPseudoPermutation R C Q} :=
    fun e ↦ ⟨pseudoPermMatrix K e, isPseudoPermutation_pseudoPermMatrix e⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ pseudoPermMatrix_injective K (congrArg Subtype.val h),
     fun ⟨_, hQ⟩ ↦ by
       obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
       exact ⟨e, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    card_pseudoPermEquiv hR hC]

/-- For any row and column dependency lists `(R, C)` of `A`, there are `(N - A.rank)!` matrices `Q`
satisfying `IsPseudoPermutation R C Q` (`Invertibility.tex`, L311). -/
theorem card_isPseudoPermutation_of_depLists {A : Matrix (Fin N) (Fin N) K}
    {R C : Finset (Fin N)} (hR : IsRowDepList A R) (hC : IsColDepList A C) :
    Nat.card {Q : Matrix (Fin N) (Fin N) K // IsPseudoPermutation R C Q} =
      Nat.factorial (N - A.rank) :=
  card_isPseudoPermutation (isRowDepList_iff.mp hR).1 (isColDepList_iff.mp hC).1

end DepLists

/-! ### 2. Theorem `Edge` Step 1: Non-Singularization and Weighted Variant -/

section Step1

variable {N : ℕ}

/-- Weighted pseudo-permutation matrix `Q_w` placing weight `w i` at `(i, e i)` for `i ∈ R` and
`0` elsewhere (Remark at L360–L363). -/
def weightedPseudoPermMatrix (K : Type*) [Zero K] {N : ℕ} {R C : Finset (Fin N)}
    (e : R ≃ C) (w : R → K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦ if hi : i ∈ R then if (e ⟨i, hi⟩).1 = j then w ⟨i, hi⟩ else 0 else 0

lemma weightedPseudoPermMatrix_def (K : Type*) [Zero K] {N : ℕ} {R C : Finset (Fin N)}
    (e : R ≃ C) (w : R → K) :
    weightedPseudoPermMatrix K e w =
      Matrix.of fun i j ↦
        if hi : i ∈ R then if (e ⟨i, hi⟩).1 = j then w ⟨i, hi⟩ else 0 else 0 := by
  rfl

@[simp]
theorem weightedPseudoPermMatrix_apply (K : Type*) [Zero K] {N : ℕ} {R C : Finset (Fin N)}
    (e : R ≃ C) (w : R → K) (i j : Fin N) :
    weightedPseudoPermMatrix K e w i j =
      if hi : i ∈ R then if (e ⟨i, hi⟩).1 = j then w ⟨i, hi⟩ else 0 else 0 := by
  rfl

/-- Unit weights recover `pseudoPermMatrix K e`. -/
@[simp]
theorem weightedPseudoPermMatrix_ones_eq (K : Type*) [Zero K] [One K] {N : ℕ}
    {R C : Finset (Fin N)} (e : R ≃ C) :
    weightedPseudoPermMatrix K e (fun _ ↦ (1 : K)) = pseudoPermMatrix K e := by
  ext i j
  rw [weightedPseudoPermMatrix_apply, pseudoPermMatrix_apply]

private def finsetSumEquiv {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ↥S ⊕ ↥(Sᶜ : Finset α) ≃ α where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun a := if h : a ∈ S then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, Finset.mem_compl.mpr h⟩
  left_inv x := by
    rcases x with ⟨a, ha⟩ | ⟨a, ha⟩
    · simp [ha]
    · have hnot : a ∉ S := Finset.mem_compl.mp ha
      simp [hnot]
  right_inv a := by
    by_cases h : a ∈ S <;> simp [h]

@[simp]
private lemma finsetSumEquiv_inl {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (x : ↥S) : finsetSumEquiv S (Sum.inl x) = x.1 := by
  rfl

@[simp]
private lemma finsetSumEquiv_inr {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (x : ↥(Sᶜ : Finset α)) :
    finsetSumEquiv S (Sum.inr x) = x.1 := by
  rfl

/-- Determinant identity for `A + Q_w` (Step 1, L325–L328 & Remark L360–L363): up to a permutation
sign `s ∈ {1, -1}`, `det (A + Q_w) = s * (∏ i : R, w i) * det A₀`. -/
theorem det_add_weightedPseudoPermMatrix {K : Type*} [Field K]
    {A : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C)
    (e : R ≃ C) (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) (w : R → K) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (A + weightedPseudoPermMatrix K e w).det =
        (s : K) * (∏ i : R, w i) *
          (A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)).det := by
  let τ₁ : ↥R ⊕ ↥(Rᶜ : Finset (Fin N)) ≃ Fin N := finsetSumEquiv R
  let τ₂ : ↥R ⊕ ↥(Rᶜ : Finset (Fin N)) ≃ Fin N :=
    (Equiv.sumCongr e e₀).trans (finsetSumEquiv C)
  let σ : Equiv.Perm (↥R ⊕ ↥(Rᶜ : Finset (Fin N))) := τ₂.trans τ₁.symm
  let A_RR : Matrix ↥R ↥R K :=
    A.submatrix (fun i : ↥R ↦ i.1) (fun j : ↥R ↦ (e j).1)
  let A_RRc : Matrix ↥R ↥(Rᶜ : Finset (Fin N)) K :=
    A.submatrix (fun i : ↥R ↦ i.1) (fun j ↦ (e₀ j).1)
  let A_RcR : Matrix ↥(Rᶜ : Finset (Fin N)) ↥R K :=
    A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j : ↥R ↦ (e j).1)
  let A₀ : Matrix ↥(Rᶜ : Finset (Fin N)) ↥(Rᶜ : Finset (Fin N)) K :=
    A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)
  have hblocks : (A + weightedPseudoPermMatrix K e w).submatrix τ₁ τ₂ =
      Matrix.fromBlocks (A_RR + Matrix.diagonal w) A_RRc A_RcR A₀ := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, Matrix.add_apply, τ₁, τ₂, finsetSumEquiv_inl,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, weightedPseudoPermMatrix_apply,
        Matrix.fromBlocks_apply₁₁, A_RR, Matrix.diagonal_apply]
      rw [dite_eq_left i.2]
      have heq : ((e ⟨i.1, i.2⟩).1 = (e j).1) ↔ (i = j) :=
        ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
      by_cases hij : i = j
      · simp [hij]
      · have hne : (e ⟨i.1, i.2⟩).1 ≠ (e j).1 := fun h ↦ hij (heq.mp h)
        simp [hij, hne]
    · simp only [Matrix.submatrix_apply, Matrix.add_apply, τ₁, τ₂, finsetSumEquiv_inl,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finsetSumEquiv_inr,
        weightedPseudoPermMatrix_apply, Matrix.fromBlocks_apply₁₂, A_RRc]
      rw [dite_eq_left i.2]
      have hne : (e ⟨i.1, i.2⟩).1 ≠ (e₀ j).1 := fun heq ↦
        Finset.mem_compl.mp (e₀ j).2 (heq ▸ (e ⟨i.1, i.2⟩).2)
      rw [ite_eq_right hne, add_zero]
    · have hi : i.1 ∉ R := Finset.mem_compl.mp i.2
      simp only [Matrix.submatrix_apply, Matrix.add_apply, τ₁, τ₂, finsetSumEquiv_inr,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finsetSumEquiv_inl,
        weightedPseudoPermMatrix_apply, Matrix.fromBlocks_apply₂₁, A_RcR]
      rw [dite_eq_right hi, add_zero]
    · have hi : i.1 ∉ R := Finset.mem_compl.mp i.2
      simp only [Matrix.submatrix_apply, Matrix.add_apply, τ₁, τ₂, finsetSumEquiv_inr,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, weightedPseudoPermMatrix_apply,
        Matrix.fromBlocks_apply₂₂, A₀]
      rw [dite_eq_right hi, add_zero]
  have hA₀ : IsUnit A₀.det := isUnit_det_submatrix_compl_of_depLists hR hC e₀
  have hcard : Fintype.card ↥(Rᶜ : Finset (Fin N)) = A.rank := by
    rw [Fintype.card_coe, card_compl_of_isRowDepList hR]
  have hfac := Matrix.submatrix_col_mul_inv_mul_submatrix_eq
    (A := A) (S := fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1)
    (T := fun j : ↥(Rᶜ : Finset (Fin N)) ↦ (e₀ j).1) hcard hA₀
  have hschur_eq : A_RRc * A₀⁻¹ * A_RcR = A_RR := by
    rw [Matrix.mul_assoc]
    ext i j
    have hmul : (A_RRc * (A₀⁻¹ * A_RcR)) i j =
        (A.submatrix id (fun k : ↥(Rᶜ : Finset (Fin N)) ↦ (e₀ k).1) *
          (A₀⁻¹ * A.submatrix (fun k : ↥(Rᶜ : Finset (Fin N)) ↦ k.1) id)) i.1 (e j).1 := by
      simp [Matrix.mul_apply, A_RRc, A_RcR, A₀]
    rw [hmul, hfac]
    rfl
  let _ : Invertible A₀ := Matrix.invertibleOfIsUnitDet A₀ hA₀
  have hdet_blocks : ((A + weightedPseudoPermMatrix K e w).submatrix τ₁ τ₂).det =
      A₀.det * ∏ i : R, w i := by
    rw [hblocks, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, hschur_eq,
      add_sub_cancel_left, Matrix.det_diagonal]
  have hsub_perm : (A + weightedPseudoPermMatrix K e w).submatrix τ₁ τ₂ =
      ((A + weightedPseudoPermMatrix K e w).submatrix τ₁ τ₁).submatrix id σ := by
    ext i j
    simp [σ, τ₁, τ₂]
  have hdet_perm : ((A + weightedPseudoPermMatrix K e w).submatrix τ₁ τ₂).det =
      ((Equiv.Perm.sign σ : ℤ) : K) * (A + weightedPseudoPermMatrix K e w).det := by
    rw [hsub_perm, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  have hsq : (((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hsign : (Equiv.Perm.sign σ : ℤ) = 1 ∨ (Equiv.Perm.sign σ : ℤ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine ⟨(Equiv.Perm.sign σ : ℤ), hsign, ?_⟩
  calc (A + weightedPseudoPermMatrix K e w).det
      = (((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K)) *
          (A + weightedPseudoPermMatrix K e w).det := by rw [hsq, one_mul]
    _ = ((Equiv.Perm.sign σ : ℤ) : K) *
          (((Equiv.Perm.sign σ : ℤ) : K) * (A + weightedPseudoPermMatrix K e w).det) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : K) *
          ((A + weightedPseudoPermMatrix K e w).submatrix τ₁ τ₂).det := by rw [← hdet_perm]
    _ = ((Equiv.Perm.sign σ : ℤ) : K) * (A₀.det * ∏ i : R, w i) := by rw [hdet_blocks]
    _ = ((Equiv.Perm.sign σ : ℤ) : K) * (∏ i : R, w i) * A₀.det := by ring

/-- Assigning any nonzero weights `w i ≠ 0` to the edges of a pseudo-permutation renders `A + Q_w`
nonsingular over any field `K` (Remark at L360–L363). -/
theorem isUnit_add_weightedPseudoPermMatrix {K : Type*} [Field K]
    {A : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C)
    (e : R ≃ C) (w : R → K) (hw : ∀ i : R, w i ≠ 0) :
    IsUnit (A + weightedPseudoPermMatrix K e w) := by
  let e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N)) := depComplEquiv hR hC
  obtain ⟨s, hs, hdet⟩ := det_add_weightedPseudoPermMatrix hR hC e e₀ w
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  have hs_unit : IsUnit (s : K) := by
    rcases hs with rfl | rfl <;> simp
  have hprod_unit : IsUnit (∏ i : R, w i) :=
    isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i)
  exact (hs_unit.mul hprod_unit).mul (isUnit_det_submatrix_compl_of_depLists hR hC e₀)

/-- Norm identity `‖det (A + Q_w)‖ = (∏ i, ‖w i‖) * ‖det A₀‖` over any normed field (in
particular `ℝ` and `ℂ`, Remark at L360–L363). -/
theorem norm_det_add_weightedPseudoPermMatrix {K : Type*} [NormedField K]
    {A : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C)
    (e : R ≃ C) (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) (w : R → K) :
    ‖(A + weightedPseudoPermMatrix K e w).det‖ =
      (∏ i : R, ‖w i‖) *
        ‖(A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)).det‖ := by
  obtain ⟨s, hs, hdet⟩ := det_add_weightedPseudoPermMatrix hR hC e e₀ w
  have hs_norm : ‖(s : K)‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  rw [hdet, norm_mul, norm_mul, hs_norm, one_mul, norm_prod]

/-- Step 1 of Theorem `Edge` (L325–L328): `A + Q` is invertible over any field `K` whenever
`R` and `C` are row and column dependency lists of `A` and `Q = pseudoPermMatrix K e`. -/
theorem isUnit_add_pseudoPermMatrix {K : Type*} [Field K]
    {A : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C) (e : R ≃ C) :
    IsUnit (A + pseudoPermMatrix K e) := by
  rw [← weightedPseudoPermMatrix_ones_eq]
  exact isUnit_add_weightedPseudoPermMatrix hR hC e _ fun _ ↦ one_ne_zero

/-- Step 1 determinant norm equality (L328): `‖det (A + Q)‖ = ‖det A₀‖` over any normed field
(including `ℝ` and `ℂ`). -/
theorem norm_det_add_pseudoPermMatrix {K : Type*} [NormedField K]
    {A : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C)
    (e : R ≃ C) (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) :
    ‖(A + pseudoPermMatrix K e).det‖ =
      ‖(A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)).det‖ := by
  rw [← weightedPseudoPermMatrix_ones_eq, norm_det_add_weightedPseudoPermMatrix hR hC e e₀]
  simp

/-- Real absolute-value form of Step 1 (L328): `|det (A + Q)| = |det A₀|`. -/
theorem abs_det_add_pseudoPermMatrix_eq {A : Matrix (Fin N) (Fin N) ℝ} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C)
    (e : R ≃ C) (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) :
    |(A + pseudoPermMatrix ℝ e).det| =
      |(A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)).det| := by
  simpa [Real.norm_eq_abs] using norm_det_add_pseudoPermMatrix hR hC e e₀

/-- The support digraph of a matrix `M : Matrix V V K`, having arc `(i, j)` iff `M i j ≠ 0`. -/
def supportDigraph {V K : Type*} [Zero K] (M : Matrix V V K) : Digraph V where
  Adj i j := M i j ≠ 0

lemma supportDigraph_def {V K : Type*} [Zero K] (M : Matrix V V K) :
    supportDigraph M = ⟨fun i j ↦ M i j ≠ 0⟩ := by
  rfl

@[simp]
theorem supportDigraph_adj {V K : Type*} [Zero K] (M : Matrix V V K) (i j : V) :
    (supportDigraph M).Adj i j ↔ M i j ≠ 0 :=
  Iff.rfl

/-- Adding a pseudo-permutation matrix `pseudoPermMatrix ℂ e` to `G.adjMatrix ℂ` always yields a
support digraph containing `G` as a spanning subdigraph (allowing entry `2` on repeated arcs). -/
theorem le_supportDigraph_add_pseudoPermMatrix (G : Digraph (Fin N)) {R C : Finset (Fin N)}
    (e : R ≃ C) :
    G ≤ supportDigraph (G.adjMatrix ℂ + pseudoPermMatrix ℂ e) := by
  intro i j hij
  rw [supportDigraph_adj, Matrix.add_apply, Digraph.adjMatrix_apply_of_adj hij,
    pseudoPermMatrix_apply]
  split_ifs <;> norm_num

/-- Adding a weighted pseudo-permutation matrix whose weights do not equal `-1` on existing arcs of
`G` yields a support digraph containing `G` as a spanning subdigraph (Remark at L360–L363). -/
theorem le_supportDigraph_add_weightedPseudoPermMatrix (G : Digraph (Fin N))
    {R C : Finset (Fin N)} (e : R ≃ C) (w : R → ℂ)
    (hw : ∀ i : R, G.Adj i.1 (e i).1 → w i ≠ -1) :
    G ≤ supportDigraph (G.adjMatrix ℂ + weightedPseudoPermMatrix ℂ e w) := by
  intro i j hij
  rw [supportDigraph_adj, Matrix.add_apply, Digraph.adjMatrix_apply_of_adj hij,
    weightedPseudoPermMatrix_apply]
  by_cases hi : i ∈ R
  · rw [dite_eq_left hi]
    by_cases hj : (e ⟨i, hi⟩).1 = j
    · rw [ite_eq_left hj]
      have hne : w ⟨i, hi⟩ ≠ -1 := hw ⟨i, hi⟩ (hj ▸ hij)
      intro h0
      apply hne
      calc w ⟨i, hi⟩ = (1 + w ⟨i, hi⟩) - 1 := by ring
        _ = 0 - 1 := by rw [h0]
        _ = -1 := by ring
    · rw [ite_eq_right hj, add_zero]
      exact one_ne_zero
  · rw [dite_eq_right hi, add_zero]
    exact one_ne_zero

/-- When `pseudoPermMatrix ℂ e` avoids all existing arcs of `G`, the support digraph of
`G.adjMatrix ℂ + pseudoPermMatrix ℂ e` is simple with adjacency matrix equal to
`G.adjMatrix ℂ + pseudoPermMatrix ℂ e`. -/
theorem adjMatrix_supportDigraph_add_pseudoPermMatrix_eq (G : Digraph (Fin N))
    {R C : Finset (Fin N)} (e : R ≃ C) (havoid : ∀ i : R, ¬ G.Adj i.1 (e i).1) :
    (supportDigraph (G.adjMatrix ℂ + pseudoPermMatrix ℂ e)).adjMatrix ℂ =
      G.adjMatrix ℂ + pseudoPermMatrix ℂ e := by
  classical
  ext i j
  rw [Digraph.adjMatrix_apply, supportDigraph_adj, Matrix.add_apply, pseudoPermMatrix_apply]
  by_cases hij : G.Adj i j
  · have hq0 : (if hi : i ∈ R then if (e ⟨i, hi⟩).1 = j then (1 : ℂ) else 0 else 0) = 0 := by
      by_cases hi : i ∈ R
      · rw [dite_eq_left hi]
        have hne : (e ⟨i, hi⟩).1 ≠ j := fun h ↦ havoid ⟨i, hi⟩ (h ▸ hij)
        rw [ite_eq_right hne]
      · rw [dite_eq_right hi]
    rw [hq0, Digraph.adjMatrix_apply_of_adj hij, add_zero, ite_eq_left one_ne_zero]
  · rw [Digraph.adjMatrix_apply_of_not_adj hij, zero_add]
    by_cases hi : i ∈ R
    · rw [dite_eq_left hi]
      by_cases hj : (e ⟨i, hi⟩).1 = j
      · rw [ite_eq_left hj, ite_eq_left one_ne_zero]
      · rw [ite_eq_right hj, ite_eq_right (not_not.mpr rfl)]
    · rw [dite_eq_right hi, ite_eq_right (not_not.mpr rfl)]

/-- When `pseudoPermMatrix ℂ e` comes from dependency lists `(R, C)` and avoids existing arcs of
`G`, the resulting simple digraph `supportDigraph (G.adjMatrix ℂ + pseudoPermMatrix ℂ e)` has an
invertible complex adjacency matrix. -/
theorem isUnit_adjMatrix_supportDigraph_add_pseudoPermMatrix (G : Digraph (Fin N))
    {R C : Finset (Fin N)} (hR : IsRowDepList (G.adjMatrix ℂ) R)
    (hC : IsColDepList (G.adjMatrix ℂ) C) (e : R ≃ C) (havoid : ∀ i : R, ¬ G.Adj i.1 (e i).1) :
    IsUnit ((supportDigraph (G.adjMatrix ℂ + pseudoPermMatrix ℂ e)).adjMatrix ℂ) := by
  rw [adjMatrix_supportDigraph_add_pseudoPermMatrix_eq G e havoid]
  exact isUnit_add_pseudoPermMatrix hR hC e

/-- Determinant identity for `A + Q` (`Invertibility.tex`, L328) directly in terms of
`IsPseudoPermutation R C Q`: `det (A + Q) = ± det A₀`. -/
theorem det_add_of_isPseudoPermutation {K : Type*} [Field K]
    {A Q : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C) (hQ : IsPseudoPermutation R C Q)
    (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (A + Q).det =
        (s : K) *
          (A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)).det := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  simpa using det_add_weightedPseudoPermMatrix hR hC e e₀ (fun _ ↦ (1 : K))

/-- Step 1 of Theorem `Edge` (L325–L328) directly over `IsPseudoPermutation R C Q`: `A + Q` is
invertible over any field `K`. -/
theorem isUnit_add_of_isPseudoPermutation {K : Type*} [Field K]
    {A Q : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C) (hQ : IsPseudoPermutation R C Q) :
    IsUnit (A + Q) := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  exact isUnit_add_pseudoPermMatrix hR hC e

/-- Norm identity for Step 1 (L328) over `IsPseudoPermutation R C Q`: `‖det (A + Q)‖ = ‖det A₀‖`. -/
theorem norm_det_add_of_isPseudoPermutation {K : Type*} [NormedField K]
    {A Q : Matrix (Fin N) (Fin N) K} {R C : Finset (Fin N)}
    (hR : IsRowDepList A R) (hC : IsColDepList A C) (hQ : IsPseudoPermutation R C Q)
    (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) :
    ‖(A + Q).det‖ =
      ‖(A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)).det‖ := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  exact norm_det_add_pseudoPermMatrix hR hC e e₀

/-- Real absolute-value form of Step 1 (L328) over `IsPseudoPermutation R C Q`:
`|det (A + Q)| = |det A₀|`. -/
theorem abs_det_add_of_isPseudoPermutation {A Q : Matrix (Fin N) (Fin N) ℝ}
    {R C : Finset (Fin N)} (hR : IsRowDepList A R) (hC : IsColDepList A C)
    (hQ : IsPseudoPermutation R C Q)
    (e₀ : ↥(Rᶜ : Finset (Fin N)) ≃ ↥(Cᶜ : Finset (Fin N))) :
    |(A + Q).det| =
      |(A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) (fun j ↦ (e₀ j).1)).det| := by
  simpa [Real.norm_eq_abs] using norm_det_add_of_isPseudoPermutation hR hC hQ e₀

/-- Any `IsPseudoPermutation R C Q` has exactly `R.card` nonzero entries (`g` edges, L330). -/
theorem card_support_of_isPseudoPermutation {K : Type*} [Field K] {R C : Finset (Fin N)}
    {Q : Matrix (Fin N) (Fin N) K} (hQ : IsPseudoPermutation R C Q) :
    Nat.card {p : Fin N × Fin N // Q p.1 p.2 ≠ 0} = R.card := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  let f : R → {p : Fin N × Fin N // pseudoPermMatrix K e p.1 p.2 ≠ 0} := fun r ↦
    ⟨(r.1, (e r).1), by
      rw [pseudoPermMatrix_apply, dite_eq_left r.2, ite_eq_left rfl]
      exact one_ne_zero⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h), fun ⟨⟨i, j⟩, hij⟩ ↦ ?_⟩
    rw [pseudoPermMatrix_apply] at hij
    by_cases hi : i ∈ R
    · rw [dite_eq_left hi] at hij
      by_cases hj : (e ⟨i, hi⟩).1 = j
      · exact ⟨⟨i, hi⟩, Subtype.ext (Prod.ext rfl hj)⟩
      · exact absurd (ite_eq_right hj ▸ rfl) hij
    · exact absurd (dite_eq_right hi ▸ rfl) hij
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Adding any `IsPseudoPermutation R C Q` to `G.adjMatrix ℂ` yields a support digraph
containing `G`. -/
theorem le_supportDigraph_add_of_isPseudoPermutation (G : Digraph (Fin N))
    {R C : Finset (Fin N)} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : IsPseudoPermutation R C Q) :
    G ≤ supportDigraph (G.adjMatrix ℂ + Q) := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  exact le_supportDigraph_add_pseudoPermMatrix G e

/-- When `IsPseudoPermutation R C Q` comes from dependency lists `(R, C)` and avoids existing
arcs of `G`, `supportDigraph (G.adjMatrix ℂ + Q)` has an invertible complex adjacency matrix. -/
theorem isUnit_adjMatrix_supportDigraph_add_of_isPseudoPermutation (G : Digraph (Fin N))
    {R C : Finset (Fin N)} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hR : IsRowDepList (G.adjMatrix ℂ) R) (hC : IsColDepList (G.adjMatrix ℂ) C)
    (hQ : IsPseudoPermutation R C Q) (havoid : ∀ i j : Fin N, Q i j ≠ 0 → ¬ G.Adj i j) :
    IsUnit ((supportDigraph (G.adjMatrix ℂ + Q)).adjMatrix ℂ) := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  refine isUnit_adjMatrix_supportDigraph_add_pseudoPermMatrix G hR hC e fun i hadj ↦ ?_
  exact havoid i.1 (e i).1 (by simp [i.2]) hadj

/-- **Verified Case 1 Erratum (`Invertibility.tex` L311 & L328–L330)**: requiring only `{0, 1}`
entries supported on `R × C` and `Q.rank = R.card` is strictly weaker than `IsPseudoPermutation`:
it admits `R.card ≠ C.card` on `Fin 2`, admits non-bijective matrices such as `!![1, 1; 0, 1]` on
`Fin 2` (violating `g! = 2`), and on `Fin 3` (`A = 0`) breaks Step 1 by adding `6 ≠ 3` edges and
yielding `|(A + Q).det| = 2 ≠ 1 = |det A₀|`. -/
theorem erratum_pseudoPerm_rank_literal_false :
    (∃ (R₁ C₁ : Finset (Fin 2)) (Q₁ : Matrix (Fin 2) (Fin 2) ℚ),
      (∀ i j, Q₁ i j = 0 ∨ Q₁ i j = 1) ∧ (∀ i j, Q₁ i j ≠ 0 → i ∈ R₁ ∧ j ∈ C₁) ∧
      Q₁.rank = R₁.card ∧ R₁.card ≠ C₁.card ∧ ¬ IsPseudoPermutation R₁ C₁ Q₁) ∧
    (∃ (R₂ C₂ : Finset (Fin 2)) (Q₂ : Matrix (Fin 2) (Fin 2) ℚ),
      (∀ i j, Q₂ i j = 0 ∨ Q₂ i j = 1) ∧ (∀ i j, Q₂ i j ≠ 0 → i ∈ R₂ ∧ j ∈ C₂) ∧
      Q₂.rank = R₂.card ∧ ¬ IsPseudoPermutation R₂ C₂ Q₂) ∧
    (∃ (A Q : Matrix (Fin 3) (Fin 3) ℝ) (R C : Finset (Fin 3))
      (e₀ : ↥(Rᶜ : Finset (Fin 3)) ≃ ↥(Cᶜ : Finset (Fin 3))),
      IsRowDepList A R ∧ IsColDepList A C ∧
      (∀ i j, Q i j = 0 ∨ Q i j = 1) ∧ (∀ i j, Q i j ≠ 0 → i ∈ R ∧ j ∈ C) ∧
      Q.rank = R.card ∧ ¬ IsPseudoPermutation R C Q ∧
      Nat.card {p : Fin 3 × Fin 3 // Q p.1 p.2 ≠ 0} ≠ R.card ∧
      |(A + Q).det| ≠
        |(A.submatrix (fun i : ↥(Rᶜ : Finset (Fin 3)) ↦ i.1) (fun j ↦ (e₀ j).1)).det|) := by
  classical
  let R₁ : Finset (Fin 2) := {0}
  let Q₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hQ₁_le : Q₁.rank ≤ 1 := by
    let L : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let U : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
    have hLU : L * U = Q₁ := by
      ext i j
      simp [Matrix.mul_apply, L, U, Q₁]
    rw [← hLU]
    exact (Matrix.rank_mul_le_left L U).trans (by simpa using L.rank_le_card_width)
  have hQ₁_ge : 1 ≤ Q₁.rank := by
    have hsub : Q₁.submatrix (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Q₁]
    simpa [hsub] using Matrix.rank_submatrix_le Q₁ (fun _ : Fin 1 ↦ (0 : Fin 2))
      (fun _ : Fin 1 ↦ (0 : Fin 2))
  let Q₂ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  have hQ₂_unit : IsUnit Q₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [Q₂]
  let A₃ : Matrix (Fin 3) (Fin 3) ℝ := 0
  let Q₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then 1 else 0
  have hQ₃_det : Q₃.det = 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Q₃]
    norm_num
  have hQ₃_unit : IsUnit Q₃ := by
    rw [Matrix.isUnit_iff_isUnit_det, hQ₃_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hA₃_row : IsRowDepList A₃ Finset.univ := by
    rw [isRowDepList_iff]
    refine ⟨by simp [A₃, Matrix.rank_zero], ?_⟩
    simp [A₃, Matrix.rank_zero]
  have hA₃_col : IsColDepList A₃ Finset.univ := by
    rw [isColDepList_iff]
    refine ⟨by simp [A₃, Matrix.rank_zero], ?_⟩
    simp [A₃, Matrix.rank_zero]
  refine ⟨⟨R₁, Finset.univ, Q₁,
      fun i _ ↦ by dsimp [Q₁]; split_ifs <;> simp,
      fun i j h ↦ by
        dsimp [Q₁] at h
        split_ifs at h with hi
        · exact ⟨by simp [R₁, hi], Finset.mem_univ _⟩
        · exact absurd rfl h,
      by simpa [R₁] using le_antisymm hQ₁_le hQ₁_ge, by decide,
      fun h ↦ by have := (isPseudoPermutation_iff.mp h).1; revert this; decide⟩,
    ⟨Finset.univ, Finset.univ, Q₂,
      fun i j ↦ by dsimp [Q₂]; split_ifs <;> simp,
      fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      by simpa using Matrix.rank_of_isUnit Q₂ hQ₂_unit,
      fun h ↦ by
        obtain ⟨_, _, huniq⟩ := (isPseudoPermutation_iff.mp h).2.2.2.1 0 (Finset.mem_univ 0)
        have h01 : (0 : Fin 2) = 1 :=
          (huniq 0 (by simp [Q₂])).trans (huniq 1 (by simp [Q₂])).symm
        exact absurd h01 (by decide)⟩,
    ⟨A₃, Q₃, Finset.univ, Finset.univ, Equiv.refl _, hA₃_row, hA₃_col,
      fun i j ↦ by dsimp [Q₃]; split_ifs <;> simp,
      fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      by simpa using Matrix.rank_of_isUnit Q₃ hQ₃_unit,
      fun h ↦ by
        obtain ⟨_, _, huniq⟩ := (isPseudoPermutation_iff.mp h).2.2.2.1 0 (Finset.mem_univ 0)
        have h01 : (0 : Fin 3) = 1 :=
          (huniq 0 (by simp [Q₃])).trans (huniq 1 (by simp [Q₃])).symm
        exact absurd h01 (by decide),
      ?_, ?_⟩⟩
  · have hbij : {p : Fin 3 × Fin 3 // Q₃ p.1 p.2 ≠ 0} ≃
        {p : Fin 3 × Fin 3 // p.2 = p.1 ∨ p.2 = p.1 + 1} :=
      Equiv.subtypeEquivRight fun ⟨i, j⟩ ↦ by
        simp only [Q₃, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  · have : IsEmpty ↥((Finset.univ : Finset (Fin 3))ᶜ) :=
      ⟨fun x ↦ Finset.mem_compl.mp x.2 (Finset.mem_univ _)⟩
    rw [zero_add, hQ₃_det, Matrix.det_isEmpty]
    norm_num

end Step1

end Papers.arxiv_2407_19934

end
