module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Timm Oertel, Dieter
   Weninger, "Exact Decomposition Branching exploiting Lattice Structures", arXiv:2410.22147,
   https://arxiv.org/abs/2410.22147. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22147.DeltaRegularBounds

import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $\Delta$-Regularity of Lot-Sizing Models (`arXiv:2410.22147v1`, §3.2)

This module formalizes the lot-sizing results in Section 3 (`section_misl.tex:152-282, 327-329`)
of Halbig, Oertel, and Weninger (`arXiv:2410.22147v1`), determining the exact minimal
$\Delta$-regularity of the continuous constraint matrices for single-item and multi-item
lot-sizing models:

- **Algebraic $\Delta$-regularity helpers (`Appa & Kotnyek 2004, Lemmas 6–7`)**:
  `div_row_col_int_isDeltaRegular` and `fromRows_zero_isDeltaRegular`.
- **Capacitated Single-Item Lot-Sizing `(eq:CLS)` (`section_misl.tex:159-206`)**: `CLSProblem`,
  `CLSProblem.feasibleSet`, objective `CLSProblem.objective`, flow matrix `clsFlowMatrix`
  (`H` in `eq:CFL:matrix:B`), continuous constraint matrix `clsMatrix`
  (`eq:CLS:FixedMatrixVectorForm`), MILP embedding `CLSProblem.toMixedIntegerProblem`, and
  **Theorem 3.4** (`cls_isDeltaRegular_one`, `cls_isMinimalDeltaRegular`,
  `CLSProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`: $\Delta^{CLS} = 1$).
- **Multi-Item Single-Level Lot-Sizing `(eq:MISL)` (`section_misl.tex:220-282, 327-329`)**:
  `MISLProblem`, `MISLProblem.feasibleSet`, objective `MISLProblem.objective`, continuous
  constraint matrix `mislMatrix`, submatrix `mislSubmatrix`, MILP embedding
  `MISLProblem.toMixedIntegerProblem`, **Theorem 3.5** (`misl_isDeltaRegular`,
  `MISLProblem.toMixedIntegerProblem_A_isDeltaRegular`:
  $\Delta^{MISL} = \mathrm{lcm}(a^1, \dots, a^\mu)$), **Corollary 3.7**
  (`misl_isMinimalDeltaRegular`, `MISLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`), and
  non-vacuous instances (`clsInstance`, `mislInstance`).

## Main declarations

- `Papers.arxiv_2410_22147.div_row_col_int_isDeltaRegular`,
  `Papers.arxiv_2410_22147.fromRows_zero_isDeltaRegular`: nonzero integer row/column division and
  zero-row stacking invariance for `IsDeltaRegular`.
- `Papers.arxiv_2410_22147.CLSProblem`,
  `Papers.arxiv_2410_22147.CLSProblem.toMixedIntegerProblem`,
  `Papers.arxiv_2410_22147.clsFlowMatrix`, `Papers.arxiv_2410_22147.clsMatrix`: capacitated
  single-item lot-sizing model `(eq:CLS)`.
- `Papers.arxiv_2410_22147.cls_isDeltaRegular_one`,
  `Papers.arxiv_2410_22147.cls_isMinimalDeltaRegular`,
  `Papers.arxiv_2410_22147.CLSProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`: Theorem 3.4
  (`Theorem:CLS:1-regular`).
- `Papers.arxiv_2410_22147.MISLProblem`,
  `Papers.arxiv_2410_22147.MISLProblem.toMixedIntegerProblem`,
  `Papers.arxiv_2410_22147.mislDelta`, `Papers.arxiv_2410_22147.mislMatrix`,
  `Papers.arxiv_2410_22147.mislSubmatrix`: multi-item single-level lot-sizing model `(eq:MISL)`.
- `Papers.arxiv_2410_22147.misl_isDeltaRegular`,
  `Papers.arxiv_2410_22147.MISLProblem.toMixedIntegerProblem_A_isDeltaRegular`: Theorem 3.5
  (`Theorem:MISL:Delta-regular`).
- `Papers.arxiv_2410_22147.misl_isMinimalDeltaRegular`,
  `Papers.arxiv_2410_22147.MISLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`:
  Corollary 3.7 (MISL minimality).
- `Papers.arxiv_2410_22147.clsInstance`, `Papers.arxiv_2410_22147.mislInstance`: non-vacuous
  lot-sizing instances.

## Source correspondence

Formalizes `section_misl.tex`, lines 152–282 and 327–329
(`arXiv:2410.22147v1`):

- Eq. (6) (`section_misl.tex:159-167`): `CLSProblem`, `CLSProblem.objective`,
  `CLSProblem.feasibleSet`, `CLSProblem.toMixedIntegerProblem`, `CLSProblem.objective_eq_mip`,
  `CLSProblem.mem_feasibleSet_iff_mem_mip`.
- Theorem 3.4, Eqs. (7)–(8) (`section_misl.tex:177-206`): `clsFlowMatrix`,
  `clsMatrix`, `clsFlowMatrix_fromCols_one_isTotallyUnimodular`,
  `clsFlowMatrix_isTotallyUnimodular`, `clsMatrix_isTotallyUnimodular`,
  `cls_isDeltaRegular_one`, `cls_isMinimalDeltaRegular`,
  `CLSProblem.toMixedIntegerProblem_A_isDeltaRegular`,
  `CLSProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`.
- Eq. (9) (`section_misl.tex:220-229`): `MISLProblem`, `MISLProblem.objective`,
  `MISLProblem.feasibleSet`, `MISLProblem.toMixedIntegerProblem`, `MISLProblem.objective_eq_mip`,
  `MISLProblem.mem_feasibleSet_iff_mem_mip`.
- Theorem 3.5 (`section_misl.tex:236-282`): `mislDelta`,
  `mislDelta_pos`, `mislMatrix`, `mislSubmatrix`, `mislSubmatrix_ones_isTotallyUnimodular`,
  `mislSubmatrix_isDeltaRegular`, `misl_isDeltaRegular`,
  `MISLProblem.toMixedIntegerProblem_A_isDeltaRegular`.
- `section_misl.tex:327-329` (MISL part): `misl_isMinimalDeltaRegular`,
  `MISLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`.

## Formalization Notes

- **Corollary 3.7 (`section_misl.tex:327-329`)**: `misl_isMinimalDeltaRegular` and
  `MISLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular` explicitly assume `hη : 0 < η`
  (matching the paper's convention `[η] = {1, …, η}` with at least one period), since at `η = 0`
  the constraint matrix has empty row index and is `1`-regular regardless of `a`.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### Algebraic helpers for diagonal integer division and zero-row stacking -/

/-- Dividing every row `i` by a nonzero integer `rScale i` and every column `j` by a nonzero
integer `cScale j` preserves `Δ`-regularity (`Appa & Kotnyek 2004, Lemma 6`). -/
theorem div_row_col_int_isDeltaRegular {m n : Type*} {Δ : ℕ} {B : Matrix m n ℚ}
    (hB : B.IsDeltaRegular Δ) (rScale : m → ℤ) (hr : ∀ i, rScale i ≠ 0)
    (cScale : n → ℤ) (hc : ∀ j, cScale j ≠ 0) :
    (Matrix.of fun i j ↦ B i j / ((rScale i : ℚ) * (cScale j : ℚ))).IsDeltaRegular Δ := by
  let A : Matrix m n ℚ := Matrix.of fun i j ↦ B i j / ((rScale i : ℚ) * (cScale j : ℚ))
  rw [Matrix.isDeltaRegular_iff] at hB ⊢
  refine ⟨hB.1, fun k r c hdet i j ↦ ?_⟩
  let dr : Fin k → ℚ := fun a ↦ (rScale (r a) : ℚ)
  let dc : Fin k → ℚ := fun b ↦ (cScale (c b) : ℚ)
  have hdr_ne : ∀ a : Fin k, dr a ≠ 0 := fun a ↦ Int.cast_ne_zero.mpr (hr (r a))
  have hdc_ne : ∀ b : Fin k, dc b ≠ 0 := fun b ↦ Int.cast_ne_zero.mpr (hc (c b))
  have hRB_eq : B.submatrix r c = diagonal dr * A.submatrix r c * diagonal dc := by
    ext a b
    rw [submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have ha : dr a ≠ 0 := hdr_ne a
    have hb : dc b ≠ 0 := hdc_ne b
    simp only [A, submatrix_apply, of_apply]
    change B (r a) (c b) = dr a * (B (r a) (c b) / (dr a * dc b)) * dc b
    rw [mul_comm (dr a), mul_assoc, div_mul_cancel₀ _ (mul_ne_zero ha hb)]
  have hdr_det : IsUnit (diagonal dr).det := by
    rw [det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hdr_ne a)
  have hdc_det : IsUnit (diagonal dc).det := by
    rw [det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun b _ ↦ hdc_ne b)
  have hdetB : IsUnit (B.submatrix r c).det := by
    rw [hRB_eq, det_mul, det_mul]
    exact (hdr_det.mul hdet).mul hdc_det
  have hdr_inv : diagonal dr⁻¹ * diagonal dr = (1 : Matrix (Fin k) (Fin k) ℚ) := by
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [inv_mul_cancel₀ (hdr_ne a)]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
  have hinv_eq : (A.submatrix r c)⁻¹ = diagonal dc * (B.submatrix r c)⁻¹ * diagonal dr := by
    apply inv_eq_right_inv
    calc
      A.submatrix r c * (diagonal dc * (B.submatrix r c)⁻¹ * diagonal dr)
          = (1 : Matrix (Fin k) (Fin k) ℚ) * A.submatrix r c * diagonal dc *
              (B.submatrix r c)⁻¹ * diagonal dr := by simp [Matrix.mul_assoc]
      _ = (diagonal dr⁻¹ * diagonal dr) * A.submatrix r c * diagonal dc *
            (B.submatrix r c)⁻¹ * diagonal dr := by rw [hdr_inv]
      _ = diagonal dr⁻¹ * (diagonal dr * A.submatrix r c * diagonal dc) *
            (B.submatrix r c)⁻¹ * diagonal dr := by simp only [Matrix.mul_assoc]
      _ = diagonal dr⁻¹ * (B.submatrix r c * (B.submatrix r c)⁻¹) * diagonal dr := by
          rw [← hRB_eq, Matrix.mul_assoc (diagonal dr⁻¹)]
      _ = diagonal dr⁻¹ * diagonal dr := by rw [mul_nonsing_inv _ hdetB, Matrix.mul_one]
      _ = 1 := hdr_inv
  obtain ⟨z, hz⟩ := hB.2 k r c hdetB i j
  refine ⟨cScale (c i) * z * rScale (r j), ?_⟩
  rw [hinv_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change ((cScale (c i) * z * rScale (r j) : ℤ) : ℚ) =
    (Δ : ℚ) * (dc i * (B.submatrix r c)⁻¹ i j * dr j)
  push_cast
  rw [hz]
  simp only [dr, dc]
  ring

/-- Stacking zero rows below a `Δ`-regular rational matrix preserves `Δ`-regularity. -/
theorem fromRows_zero_isDeltaRegular {m n p : Type*} {Δ : ℕ} {B : Matrix m n ℚ}
    (hB : B.IsDeltaRegular Δ) :
    (Matrix.fromRows B (0 : Matrix p n ℚ)).IsDeltaRegular Δ := by
  rw [Matrix.isDeltaRegular_iff] at hB ⊢
  refine ⟨hB.1, fun k r c hdet i j ↦ ?_⟩
  have hr_inl : ∀ a : Fin k, ∃ idx : m, r a = Sum.inl idx := by
    intro a
    cases hra : r a with
    | inl idx => exact ⟨idx, rfl⟩
    | inr idx =>
      exfalso
      apply hdet.ne_zero
      apply det_eq_zero_of_row_eq_zero a
      intro b
      simp [hra]
  choose r₀ hr₀ using hr_inl
  have hsub : (Matrix.fromRows B (0 : Matrix p n ℚ)).submatrix r c = B.submatrix r₀ c := by
    ext a b
    simp [hr₀ a]
  rw [hsub] at hdet ⊢
  exact hB.2 k r₀ c hdet i j

/-! ### Capacitated Single-Item Lot-Sizing `(eq:CLS)` and Theorem 3.4 -/

/-- Problem data for the capacitated single-item lot-sizing problem `(eq:CLS)`
(`section_misl.tex:159-167`) over `η` time periods (`t ∈ {1, …, η}`, inventory indexed by
`Fin (η + 1)`). -/
structure CLSProblem (η : ℕ) where
  /-- Unit inventory holding costs `h_0, …, h_η`. -/
  h : Fin (η + 1) → ℤ
  /-- Unit production costs `p_1, …, p_η`. -/
  p : Fin η → ℤ
  /-- Fixed production setup costs `q_1, …, q_η`. -/
  q : Fin η → ℤ
  /-- Non-negative integer demands `d_1, …, d_η`. -/
  d : Fin η → ℤ
  /-- Non-negative integer production capacities `c_1, …, c_η`. -/
  c : Fin η → ℤ
  /-- Non-negativity of demand (`d ∈ ℤ_+^η`). -/
  hd : ∀ t : Fin η, 0 ≤ d t
  /-- Non-negativity of capacity (`c ∈ ℤ_+^η`). -/
  hc : ∀ t : Fin η, 0 ≤ c t

/-- Linear objective `∑_{t=0}^η h_t s_t + ∑_{t=1}^η p_t x_t + ∑_{t=1}^η q_t y_t` of `(eq:CLS)`
(`section_misl.tex:161`). -/
def CLSProblem.objective {η : ℕ} (P : CLSProblem η)
    (sxy : (Fin (η + 1) → ℝ) × (Fin η → ℝ) × (Fin η → ℝ)) : ℝ :=
  (∑ t : Fin (η + 1), (P.h t : ℝ) * sxy.1 t) +
    (∑ t : Fin η, (P.p t : ℝ) * sxy.2.1 t) +
    (∑ t : Fin η, (P.q t : ℝ) * sxy.2.2 t)

/-- Mixed-integer feasible set of `(eq:CLS)` (`section_misl.tex:162-164`). -/
def CLSProblem.feasibleSet {η : ℕ} (P : CLSProblem η) :
    Set ((Fin (η + 1) → ℝ) × (Fin η → ℝ) × (Fin η → ℝ)) :=
  {sxy | (∀ t : Fin η, sxy.1 t.castSucc - sxy.1 t.succ + sxy.2.1 t = (P.d t : ℝ)) ∧
    (∀ t : Fin η, sxy.2.1 t ≤ (P.c t : ℝ) * sxy.2.2 t) ∧
    (∀ t : Fin (η + 1), 0 ≤ sxy.1 t) ∧
    (∀ t : Fin η, 0 ≤ sxy.2.1 t) ∧
    (∀ t : Fin η, sxy.2.2 t = 0 ∨ sxy.2.2 t = 1)}

/-- Flow conservation incidence matrix `H ∈ {-1, 0, 1}^{η × (η + 1)}` (`eq:CFL:matrix:B`,
`section_misl.tex:184-190`), with `H_{t, t} = 1` and `H_{t, t+1} = -1`. -/
@[expose] def clsFlowMatrix (η : ℕ) : Matrix (Fin η) (Fin (η + 1)) ℤ :=
  Matrix.of fun t j ↦
    if j = t.castSucc then 1
    else if j = t.succ then -1
    else 0

/-- Continuous constraint matrix `A = [H, I_η; -H, -I_η; 0, -I_η] ∈ ℤ^{(3η) × (2η + 1)}` of
`(eq:CLS)` (`eq:CLS:FixedMatrixVectorForm`, `section_misl.tex:193`). -/
@[expose] def clsMatrix (η : ℕ) :
    Matrix (Fin η ⊕ Fin η ⊕ Fin η) (Fin (η + 1) ⊕ Fin η) ℤ :=
  Matrix.fromRows
    (Matrix.fromCols (clsFlowMatrix η) (1 : Matrix (Fin η) (Fin η) ℤ))
    (Matrix.fromRows
      (Matrix.fromCols (-(clsFlowMatrix η)) (-(1 : Matrix (Fin η) (Fin η) ℤ)))
      (Matrix.fromCols (0 : Matrix (Fin η) (Fin (η + 1)) ℤ) (-(1 : Matrix (Fin η) (Fin η) ℤ))))

/-- Embedding of `(eq:CLS)` into the canonical mixed-integer problem `(eq:MIP)`
(`MixedIntegerProblem`) by appending the binary upper-bound rows `-y_t ≥ -1` with zero continuous
coefficients. -/
def CLSProblem.toMixedIntegerProblem {η : ℕ} (P : CLSProblem η) :
    MixedIntegerProblem (Fin (η + 1) ⊕ Fin η) (Fin η) ((Fin η ⊕ Fin η ⊕ Fin η) ⊕ Fin η) where
  c := Sum.elim P.h P.p
  d := P.q
  A := Matrix.fromRows (clsMatrix η) (0 : Matrix (Fin η) (Fin (η + 1) ⊕ Fin η) ℤ)
  B := Matrix.fromRows
    (Matrix.fromRows
      (0 : Matrix (Fin η) (Fin η) ℤ)
      (Matrix.fromRows
        (0 : Matrix (Fin η) (Fin η) ℤ)
        (diagonal P.c)))
    (-(1 : Matrix (Fin η) (Fin η) ℤ))
  g := Sum.elim (Sum.elim P.d (Sum.elim (-P.d) 0)) (fun _ ↦ -1)

/-- Objective equivalence between `CLSProblem.objective` and
`(CLSProblem.toMixedIntegerProblem P).objective`. -/
theorem CLSProblem.objective_eq_mip {η : ℕ} (P : CLSProblem η)
    (s : Fin (η + 1) → ℝ) (x : Fin η → ℝ) (y : Fin η → ℝ) :
    P.toMixedIntegerProblem.objective (Sum.elim s x, y) = P.objective (s, x, y) := by
  simp only [MixedIntegerProblem.objective_mk, CLSProblem.toMixedIntegerProblem,
    CLSProblem.objective, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Equivalence between `CLSProblem.feasibleSet` and
`(CLSProblem.toMixedIntegerProblem P).feasibleSet`. -/
theorem CLSProblem.mem_feasibleSet_iff_mem_mip {η : ℕ} (P : CLSProblem η)
    (s : Fin (η + 1) → ℝ) (x : Fin η → ℝ) (y : Fin η → ℝ) :
    (s, x, y) ∈ P.feasibleSet ↔ (Sum.elim s x, y) ∈ P.toMixedIntegerProblem.feasibleSet := by
  have hH_mul : ∀ t : Fin η,
      (((clsFlowMatrix η).map (Int.cast : ℤ → ℝ)) *ᵥ s) t = s t.castSucc - s t.succ := by
    intro t
    simp only [mulVec, dotProduct, Matrix.map_apply, clsFlowMatrix, of_apply]
    have hsplit : ∀ j : Fin (η + 1),
        ((if j = t.castSucc then (1 : ℤ) else if j = t.succ then -1 else 0 : ℤ) : ℝ) * s j =
          (if j = t.castSucc then s t.castSucc else 0) +
          (if j = t.succ then -s t.succ else 0) := by
      intro j
      have hne : t.castSucc ≠ t.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
      by_cases h1 : j = t.castSucc
      · subst h1
        simp [hne]
      · by_cases h2 : j = t.succ
        · subst h2
          simp [h1]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [sub_eq_add_neg]
  let A_full : Matrix ((Fin η ⊕ Fin η ⊕ Fin η) ⊕ Fin η) (Fin (η + 1) ⊕ Fin η) ℤ :=
    Matrix.fromRows (clsMatrix η) (0 : Matrix (Fin η) (Fin (η + 1) ⊕ Fin η) ℤ)
  let B_full : Matrix ((Fin η ⊕ Fin η ⊕ Fin η) ⊕ Fin η) (Fin η) ℤ :=
    Matrix.fromRows
      (Matrix.fromRows (0 : Matrix (Fin η) (Fin η) ℤ)
        (Matrix.fromRows (0 : Matrix (Fin η) (Fin η) ℤ) (diagonal P.c)))
      (-(1 : Matrix (Fin η) (Fin η) ℤ))
  rw [CLSProblem.feasibleSet, MixedIntegerProblem.mem_feasibleSet_iff,
    MixedIntegerProblem.mem_lpRelaxation_iff, mem_intPoints_iff]
  simp only [Set.mem_ofPred_eq, CLSProblem.toMixedIntegerProblem]
  change _ ↔ ((∀ i, _ ≤ ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) i +
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) i) ∧ _ ∧ _) ∧ _
  constructor
  · rintro ⟨hflow, hcap, hs0, hx0, hybin⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ((t | t | t) | t)
      · have ht := hflow t
        have hrow : ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inl (Sum.inl t)) =
            (((clsFlowMatrix η).map (Int.cast : ℤ → ℝ)) *ᵥ s) t + x t := by
          simp [A_full, clsMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
        have hBrow : ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inl t)) = 0 := by
          simp [B_full, mulVec, dotProduct]
        rw [hrow, hBrow, hH_mul t]
        simp only [Sum.elim_inl]
        linarith
      · have ht := hflow t
        have hrow :
            ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inl (Sum.inr (Sum.inl t))) =
            -(((clsFlowMatrix η).map (Int.cast : ℤ → ℝ)) *ᵥ s) t - x t := by
          simp [A_full, clsMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
            sub_eq_add_neg]
        have hBrow :
            ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inr (Sum.inl t))) = 0 := by
          simp [B_full, mulVec, dotProduct]
        rw [hrow, hBrow, hH_mul t]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg]
        linarith
      · have ht := hcap t
        have hrow :
            ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inl (Sum.inr (Sum.inr t))) =
            -x t := by
          simp [A_full, clsMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
        have hBrow :
            ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inr (Sum.inr t))) =
            (P.c t : ℝ) * y t := by
          simp [B_full, mulVec, dotProduct, diagonal_apply]
        rw [hrow, hBrow]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Int.cast_zero]
        linarith
      · have hrow : ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inr t) = 0 := by
          simp [A_full, mulVec, dotProduct]
        have hBrow : ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inr t) = -y t := by
          simp [B_full, mulVec, dotProduct, Matrix.one_apply]
        rw [hrow, hBrow]
        simp only [Sum.elim_inr, Int.cast_neg, Int.cast_one]
        rcases hybin t with hy0 | hy1 <;> linarith
    · rintro (t | t)
      · exact hs0 t
      · exact hx0 t
    · intro t
      rcases hybin t with hy0 | hy1 <;> linarith
    · intro t
      rcases hybin t with hy0 | hy1
      · exact ⟨0, by simp [hy0]⟩
      · exact ⟨1, by simp [hy1]⟩
  · rintro ⟨⟨hrows, hsx0, hy0⟩, hyint⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ hsx0 (Sum.inl t), fun t ↦ hsx0 (Sum.inr t),
      fun t ↦ ?_⟩
    · have h1 := hrows (Sum.inl (Sum.inl t))
      have h2 := hrows (Sum.inl (Sum.inr (Sum.inl t)))
      have hrow1 : ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inl (Sum.inl t)) =
          (((clsFlowMatrix η).map (Int.cast : ℤ → ℝ)) *ᵥ s) t + x t := by
        simp [A_full, clsMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      have hrow2 :
          ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inl (Sum.inr (Sum.inl t))) =
          -(((clsFlowMatrix η).map (Int.cast : ℤ → ℝ)) *ᵥ s) t - x t := by
        simp [A_full, clsMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
          sub_eq_add_neg]
      have hB1 : ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inl t)) = 0 := by
        simp [B_full, mulVec, dotProduct]
      have hB2 : ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inr (Sum.inl t))) = 0 := by
        simp [B_full, mulVec, dotProduct]
      rw [hrow1, hB1, hH_mul t] at h1
      rw [hrow2, hB2, hH_mul t] at h2
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg] at h1 h2
      linarith
    · have h3 := hrows (Sum.inl (Sum.inr (Sum.inr t)))
      have hrow3 :
          ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inl (Sum.inr (Sum.inr t))) =
          -x t := by
        simp [A_full, clsMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      have hB3 : ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inr (Sum.inr t))) =
          (P.c t : ℝ) * y t := by
        simp [B_full, mulVec, dotProduct, diagonal_apply]
      rw [hrow3, hB3] at h3
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Int.cast_zero] at h3
      linarith
    · have h4 := hrows (Sum.inr t)
      have hrow4 : ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ Sum.elim s x) (Sum.inr t) = 0 := by
        simp [A_full, mulVec, dotProduct]
      have hB4 : ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inr t) = -y t := by
        simp [B_full, mulVec, dotProduct, Matrix.one_apply]
      rw [hrow4, hB4] at h4
      simp only [Sum.elim_inr, Int.cast_neg, Int.cast_one] at h4
      obtain ⟨z, hz⟩ := hyint t
      have hz0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ hy0 t)
      have hz1 : z ≤ 1 := by exact_mod_cast (show (z : ℝ) ≤ 1 by linarith)
      have hz_cases : z = 0 ∨ z = 1 := by omega
      rcases hz_cases with rfl | rfl
      · exact Or.inl (by rw [← hz]; norm_num)
      · exact Or.inr (by rw [← hz]; norm_num)

private lemma clsFlowMatrix_col_isDifferenceOrUnitRow (η : ℕ) (j : Fin (η + 1)) :
    Matrix.IsDifferenceOrUnitRow (fun t : Fin η ↦ clsFlowMatrix η t j) := by
  by_cases hj0 : j.val = 0
  · by_cases hη : 0 < η
    · let t₀ : Fin η := ⟨0, hη⟩
      refine ⟨some t₀, none, funext fun t ↦ ?_⟩
      simp only [clsFlowMatrix, of_apply, Matrix.optionSingle_some, Matrix.optionSingle_none,
        Pi.sub_apply, Pi.zero_apply, sub_zero, Pi.single_apply]
      have hsucc : j ≠ t.succ := by
        intro heq
        have hv := congrArg Fin.val heq
        simp [hj0] at hv
      have hcast : (j = t.castSucc) ↔ t = t₀ := by
        simp only [Fin.ext_iff, Fin.val_castSucc, hj0, t₀]
        omega
      by_cases ht : t = t₀
      · have hjc : j = t.castSucc := hcast.mpr ht
        simp [ht, hjc]
      · have hjc : j ≠ t.castSucc := fun h ↦ ht (hcast.mp h)
        simp [ht, hjc, hsucc]
    · have hη0 : η = 0 := by omega
      subst hη0
      exact ⟨none, none, funext fun t ↦ Fin.elim0 t⟩
  · let t₀ : Fin η := ⟨j.val - 1, by omega⟩
    have ht₀_succ : t₀.succ = j := by
      ext
      simp only [Fin.val_succ, t₀]
      omega
    by_cases hjl : j.val < η
    · let t₁ : Fin η := ⟨j.val, hjl⟩
      have ht₁_cast : t₁.castSucc = j := by
        ext
        simp [t₁]
      refine ⟨some t₁, some t₀, funext fun t ↦ ?_⟩
      simp only [clsFlowMatrix, of_apply, Matrix.optionSingle_some, Pi.sub_apply, Pi.single_apply]
      have hc : (j = t.castSucc) ↔ t = t₁ := by
        rw [← ht₁_cast, Fin.castSucc_inj, eq_comm]
      have hs : (j = t.succ) ↔ t = t₀ := by
        rw [← ht₀_succ, Fin.succ_inj, eq_comm]
      by_cases ht1 : t = t₁
      · subst ht1
        have hne : t₁ ≠ t₀ := by
          intro heq
          have hv := congrArg Fin.val heq
          simp [t₁, t₀] at hv
          omega
        simp [ht₁_cast, hne]
      · by_cases ht0 : t = t₀
        · subst ht0
          have hjc : j ≠ t₀.castSucc := fun h ↦ ht1 (hc.mp h)
          simp [ht1, ht₀_succ, hjc]
        · have hjc : j ≠ t.castSucc := fun h ↦ ht1 (hc.mp h)
          have hjs : j ≠ t.succ := fun h ↦ ht0 (hs.mp h)
          simp [ht1, ht0, hjc, hjs]
    · refine ⟨none, some t₀, funext fun t ↦ ?_⟩
      simp only [clsFlowMatrix, of_apply, Matrix.optionSingle_none, Matrix.optionSingle_some,
        Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.single_apply]
      have hcast : j ≠ t.castSucc := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at hv
        omega
      have hs : (j = t.succ) ↔ t = t₀ := by
        rw [← ht₀_succ, Fin.succ_inj, eq_comm]
      by_cases ht0 : t = t₀
      · subst ht0
        simp [hcast, ht₀_succ]
      · have hjs : j ≠ t.succ := fun h ↦ ht0 (hs.mp h)
        simp [ht0, hcast, hjs]

/-- `[H, I_η]` is totally unimodular (`section_misl.tex:196-204`). -/
theorem clsFlowMatrix_fromCols_one_isTotallyUnimodular (η : ℕ) :
    (Matrix.fromCols (clsFlowMatrix η) (1 : Matrix (Fin η) (Fin η) ℤ)).IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff]
  apply Matrix.isTotallyUnimodular_of_differenceOrUnitRows
  rintro (j | t₀)
  · exact clsFlowMatrix_col_isDifferenceOrUnitRow η j
  · have hrow : (Matrix.fromCols (clsFlowMatrix η) (1 : Matrix (Fin η) (Fin η) ℤ))ᵀ
        (Sum.inr t₀) = Pi.single t₀ (1 : ℤ) := by
      ext t
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hrow]
    exact Matrix.isDifferenceOrUnitRow_single_one t₀

/-- The flow conservation matrix `H` (`clsFlowMatrix η`) is totally unimodular
(`section_misl.tex:204`). -/
theorem clsFlowMatrix_isTotallyUnimodular (η : ℕ) :
    (clsFlowMatrix η).IsTotallyUnimodular :=
  (clsFlowMatrix_fromCols_one_isTotallyUnimodular η).submatrix id Sum.inl

/-- The full continuous constraint matrix `clsMatrix η` of `(eq:CLS)` is totally unimodular. -/
theorem clsMatrix_isTotallyUnimodular (η : ℕ) :
    (clsMatrix η).IsTotallyUnimodular := by
  let M₀ := Matrix.fromCols (clsFlowMatrix η) (1 : Matrix (Fin η) (Fin η) ℤ)
  have hM₁ : (Matrix.fromRows (Matrix.fromRows M₀ (-M₀))
      (-(1 : Matrix (Fin (η + 1) ⊕ Fin η) (Fin (η + 1) ⊕ Fin η) ℤ))).IsTotallyUnimodular :=
    (clsFlowMatrix_fromCols_one_isTotallyUnimodular η).fromRows_neg_self.fromRows_neg_one
  let rmap : Fin η ⊕ Fin η ⊕ Fin η → (Fin η ⊕ Fin η) ⊕ (Fin (η + 1) ⊕ Fin η)
    | Sum.inl t => Sum.inl (Sum.inl t)
    | Sum.inr (Sum.inl t) => Sum.inl (Sum.inr t)
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr t)
  have heq : clsMatrix η =
      (Matrix.fromRows (Matrix.fromRows M₀ (-M₀))
        (-(1 : Matrix (Fin (η + 1) ⊕ Fin η) (Fin (η + 1) ⊕ Fin η) ℤ))).submatrix rmap id := by
    ext (t | t | t) (j | t')
    · simp [clsMatrix, M₀, rmap]
    · simp [clsMatrix, M₀, rmap]
    · simp [clsMatrix, M₀, rmap]
    · simp [clsMatrix, M₀, rmap]
    · simp [clsMatrix, M₀, rmap]
    · simp [clsMatrix, M₀, rmap, Matrix.one_apply]
  rw [heq]
  exact hM₁.submatrix rmap id

/-- **Theorem 3.4 (`Theorem:CLS:1-regular`, `section_misl.tex:177-206`).** The matrix belonging to
the continuous variables `(s, x)` in problem `(eq:CLS)` is `1`-regular (`Δ^{CLS} = 1`). -/
theorem cls_isDeltaRegular_one (η : ℕ) :
    ((clsMatrix η).map (Int.cast : ℤ → ℚ)).IsDeltaRegular 1 :=
  ((clsMatrix_isTotallyUnimodular η).map (Int.castRingHom ℚ)).isDeltaRegular_one

/-- `clsMatrix η` is minimal `1`-regular for every `η : ℕ`. -/
theorem cls_isMinimalDeltaRegular (η : ℕ) :
    ((clsMatrix η).map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 1 := by
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨cls_isDeltaRegular_one η, fun s hs hreg ↦ ?_⟩
  have hpos := hreg.pos
  omega

/-- The continuous constraint matrix `(P.toMixedIntegerProblem.A)` of `(eq:CLS)` is `1`-regular
(`Theorem:CLS:1-regular`). -/
theorem CLSProblem.toMixedIntegerProblem_A_isDeltaRegular {η : ℕ} (P : CLSProblem η) :
    (P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 1 := by
  have hmap : P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ) =
      Matrix.fromRows ((clsMatrix η).map (Int.cast : ℤ → ℚ))
        (0 : Matrix (Fin η) (Fin (η + 1) ⊕ Fin η) ℚ) := by
    ext (r | r) c <;> simp [CLSProblem.toMixedIntegerProblem]
  rw [hmap]
  exact fromRows_zero_isDeltaRegular (cls_isDeltaRegular_one η)

/-- The continuous constraint matrix `(P.toMixedIntegerProblem.A)` of `(eq:CLS)` is minimal
`1`-regular. -/
theorem CLSProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular {η : ℕ} (P : CLSProblem η) :
    (P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 1 := by
  rw [Matrix.isMinimalDeltaRegular_iff]
  exact ⟨P.toMixedIntegerProblem_A_isDeltaRegular, fun s hs hreg ↦ by have := hreg.pos; omega⟩

/-- Non-degenerate `2`-period CLS instance with positive demands and capacities. -/
def clsInstance : CLSProblem 2 where
  h := ![1, 2, 1]
  p := ![3, 4]
  q := ![10, 12]
  d := ![2, 3]
  c := ![5, 5]
  hd t := by fin_cases t <;> decide
  hc t := by fin_cases t <;> decide

/-- Minimal `1`-regularity of `clsInstance`'s MILP continuous constraint matrix. -/
theorem clsInstance_isMinimalDeltaRegular :
    (clsInstance.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 1 :=
  clsInstance.toMixedIntegerProblem_A_isMinimalDeltaRegular

/-- Non-vacuous feasible solution for `clsInstance` and its canonical MILP embedding. -/
theorem clsInstance_feasible :
    ((![(0 : ℝ), 1, 0], ![(3 : ℝ), 2], ![(1 : ℝ), 1]) ∈ clsInstance.feasibleSet) ∧
    ((Sum.elim ![(0 : ℝ), 1, 0] ![(3 : ℝ), 2], ![(1 : ℝ), 1]) ∈
      clsInstance.toMixedIntegerProblem.feasibleSet) := by
  have hfeas : (![(0 : ℝ), 1, 0], ![(3 : ℝ), 2], ![(1 : ℝ), 1]) ∈ clsInstance.feasibleSet := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · fin_cases t <;> norm_num [clsInstance]
    · fin_cases t <;> norm_num [clsInstance]
    · fin_cases t <;> norm_num
    · fin_cases t <;> norm_num
    · fin_cases t <;> exact Or.inr rfl
  exact ⟨hfeas, (clsInstance.mem_feasibleSet_iff_mem_mip _ _ _).mp hfeas⟩

/-! ### Multi-Item Single-Level Lot-Sizing `(eq:MISL)` and Theorem 3.5 -/

/-- Problem data for the multi-item single-level lot-sizing problem with joint resource
constraints `(eq:MISL)` (`section_misl.tex:220-229`) over `μ` items and `η` periods. -/
structure MISLProblem (μ η : ℕ) where
  /-- Unit inventory holding costs `h_t^i`. -/
  h : Fin μ → Fin (η + 1) → ℤ
  /-- Unit production costs `p_t^i`. -/
  p : Fin μ → Fin η → ℤ
  /-- Fixed production setup costs `q_t^i`. -/
  q : Fin μ → Fin η → ℤ
  /-- Non-negative integer demands `d_t^i`. -/
  d : Fin μ → Fin η → ℤ
  /-- Non-negative integer production capacities `c_t^i`. -/
  c : Fin μ → Fin η → ℤ
  /-- Per-unit resource consumption coefficients `a^i`. -/
  a : Fin μ → ℤ
  /-- Setup resource consumption coefficients `b^i`. -/
  b : Fin μ → ℤ
  /-- Joint resource capacities `r_t`. -/
  r : Fin η → ℤ
  /-- Non-negativity of demand (`d ∈ ℤ_+^{μη}`). -/
  hd : ∀ i t, 0 ≤ d i t
  /-- Non-negativity of production capacity (`c ∈ ℤ_+^{μη}`). -/
  hc : ∀ i t, 0 ≤ c i t
  /-- Non-negativity of per-unit resource usage (`a ∈ ℤ_+^μ`). -/
  ha : ∀ i, 0 ≤ a i
  /-- Non-negativity of setup resource usage (`b ∈ ℤ_+^μ`). -/
  hb : ∀ i, 0 ≤ b i
  /-- Non-negativity of joint resource capacity (`r ∈ ℤ_+^η`). -/
  hr : ∀ t, 0 ≤ r t

/-- Linear objective of `(eq:MISL)` (`section_misl.tex:222`). -/
def MISLProblem.objective {μ η : ℕ} (P : MISLProblem μ η)
    (sxy : (Fin μ → Fin (η + 1) → ℝ) × (Fin μ → Fin η → ℝ) × (Fin μ → Fin η → ℝ)) : ℝ :=
  (∑ i : Fin μ, ∑ t : Fin (η + 1), (P.h i t : ℝ) * sxy.1 i t) +
    (∑ i : Fin μ, ∑ t : Fin η, (P.p i t : ℝ) * sxy.2.1 i t) +
    (∑ i : Fin μ, ∑ t : Fin η, (P.q i t : ℝ) * sxy.2.2 i t)

/-- Mixed-integer feasible set of `(eq:MISL)` (`section_misl.tex:223-226`). -/
def MISLProblem.feasibleSet {μ η : ℕ} (P : MISLProblem μ η) :
    Set ((Fin μ → Fin (η + 1) → ℝ) × (Fin μ → Fin η → ℝ) × (Fin μ → Fin η → ℝ)) :=
  {sxy | (∀ i t, sxy.1 i t.castSucc - sxy.1 i t.succ + sxy.2.1 i t = (P.d i t : ℝ)) ∧
    (∀ i t, sxy.2.1 i t ≤ (P.c i t : ℝ) * sxy.2.2 i t) ∧
    (∀ t, (∑ i : Fin μ, (P.a i : ℝ) * sxy.2.1 i t) +
      (∑ i : Fin μ, (P.b i : ℝ) * sxy.2.2 i t) ≤ (P.r t : ℝ)) ∧
    (∀ i t, 0 ≤ sxy.1 i t) ∧
    (∀ i t, 0 ≤ sxy.2.1 i t) ∧
    (∀ i t, sxy.2.2 i t = 0 ∨ sxy.2.2 i t = 1)}

/-- Regularity parameter `Δ^{MISL} = lcm(|a^1|, …, |a^μ|)` (`section_misl.tex:238, 281`). -/
@[expose] def mislDelta {μ : ℕ} (a : Fin μ → ℤ) : ℕ :=
  Finset.univ.lcm fun i : Fin μ ↦ (a i).natAbs

/-- Positivity of `mislDelta a` when `a^i ≠ 0` for all `i` (`section_misl.tex:279-280`). -/
theorem mislDelta_pos {μ : ℕ} {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    0 < mislDelta a := by
  rw [mislDelta, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro i _
  exact Int.natAbs_ne_zero.mpr (ha i)

/-- Full continuous constraint matrix `A ∈ ℤ^{(3μη + η) × (2μη + μ)}` of `(eq:MISL)`
(`section_misl.tex:245-255`). -/
@[expose] def mislMatrix {μ : ℕ} (η : ℕ) (a : Fin μ → ℤ) :
    Matrix ((Fin μ × Fin η) ⊕ (Fin μ × Fin η) ⊕ (Fin μ × Fin η) ⊕ Fin η)
      ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ℤ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (i, t), Sum.inl (i', j) => if i = i' then clsFlowMatrix η t j else 0
    | Sum.inl (i, t), Sum.inr (i', t') => if i = i' ∧ t = t' then 1 else 0
    | Sum.inr (Sum.inl (i, t)), Sum.inl (i', j) => if i = i' then -(clsFlowMatrix η t j) else 0
    | Sum.inr (Sum.inl (i, t)), Sum.inr (i', t') => if i = i' ∧ t = t' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl (i, t))), Sum.inr (i', t') => if i = i' ∧ t = t' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr t)), Sum.inr (i', t') => if t = t' then -(a i') else 0

/-- Core submatrix `M` of `(eq:MISL)` (`section_misl.tex:261-267`) consisting of the positive
flow conservation rows and the positive joint resource rows `[0, a^1 I_η, …, a^μ I_η]`. -/
@[expose] def mislSubmatrix {μ : ℕ} (η : ℕ) (a : Fin μ → ℤ) :
    Matrix ((Fin μ × Fin η) ⊕ Fin η) ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ℤ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (i, t), Sum.inl (i', j) => if i = i' then clsFlowMatrix η t j else 0
    | Sum.inl (i, t), Sum.inr (i', t') => if i = i' ∧ t = t' then 1 else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr t, Sum.inr (i', t') => if t = t' then a i' else 0

/-- When `a^i = 1` for all `i`, the core submatrix `M` of `(eq:MISL)` is totally unimodular
(`section_misl.tex:272-273`). -/
theorem mislSubmatrix_ones_isTotallyUnimodular (μ η : ℕ) :
    (mislSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).IsTotallyUnimodular := by
  let M₁ := mislSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))
  let sRow : (Fin μ × Fin η) ⊕ Fin η → SignType := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let M₁' : Matrix ((Fin μ × Fin η) ⊕ Fin η) ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ℤ :=
    Matrix.of fun r c ↦ (sRow r : ℤ) * M₁ r c
  have hM₁_eq : M₁ = Matrix.of fun r c ↦ (sRow r : ℤ) * M₁' r c := by
    ext r c
    cases r with
    | inl p => simp [M₁', sRow]
    | inr t => simp [M₁', sRow]
  have hM₁'_tu : M₁'.IsTotallyUnimodular := by
    rw [← transpose_isTotallyUnimodular_iff]
    apply Matrix.isTotallyUnimodular_of_differenceOrUnitRows
    rintro (⟨i, j⟩ | ⟨i, t⟩)
    · obtain ⟨pos, neg, hcol⟩ := clsFlowMatrix_col_isDifferenceOrUnitRow η j
      refine ⟨pos.map (fun t ↦ Sum.inl (i, t)), neg.map (fun t ↦ Sum.inl (i, t)),
        funext fun r ↦ ?_⟩
      have hcol_t := fun t : Fin η ↦ congrFun hcol t
      rcases r with ⟨i', t⟩ | t
      · by_cases hii' : i = i'
        · subst hii'
          have ht := hcol_t t
          cases pos with
          | none =>
            cases neg with
            | none => simpa [M₁', M₁, mislSubmatrix, sRow] using ht
            | some b =>
              simp only [Option.map_none, Option.map_some, Matrix.optionSingle_none,
                Matrix.optionSingle_some, Pi.sub_apply, Pi.zero_apply, Pi.single_apply,
                Sum.inl.injEq, Prod.mk.injEq, true_and] at ht ⊢
              simpa [M₁', M₁, mislSubmatrix, sRow] using ht
          | some a =>
            cases neg with
            | none =>
              simp only [Option.map_none, Option.map_some, Matrix.optionSingle_none,
                Matrix.optionSingle_some, Pi.sub_apply, Pi.zero_apply, Pi.single_apply,
                Sum.inl.injEq, Prod.mk.injEq, true_and] at ht ⊢
              simpa [M₁', M₁, mislSubmatrix, sRow] using ht
            | some b =>
              simp only [Option.map_some, Matrix.optionSingle_some, Pi.sub_apply,
                Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, true_and] at ht ⊢
              simpa [M₁', M₁, mislSubmatrix, sRow] using ht
        · have hi'i : i' ≠ i := Ne.symm hii'
          have hne_pos :
              ∀ a : Fin η, Sum.inl (i', t) ≠ (Sum.inl (i, a) : (Fin μ × Fin η) ⊕ Fin η) := by
            intro a heq
            injection heq with hp
            exact hii' (congrArg Prod.fst hp).symm
          cases pos with
          | none =>
            cases neg with
            | none => simp [M₁', M₁, mislSubmatrix, sRow, hi'i]
            | some b => simp [M₁', M₁, mislSubmatrix, sRow, hi'i, hne_pos b]
          | some a =>
            cases neg with
            | none => simp [M₁', M₁, mislSubmatrix, sRow, hi'i, hne_pos a]
            | some b => simp [M₁', M₁, mislSubmatrix, sRow, hi'i, hne_pos a, hne_pos b]
      · cases pos <;> cases neg <;> simp [M₁', M₁, mislSubmatrix, sRow]
    · refine ⟨some (Sum.inl (i, t)), some (Sum.inr t), funext fun r ↦ ?_⟩
      rcases r with ⟨i', t'⟩ | t'
      · by_cases h : i' = i ∧ t' = t
        · rcases h with ⟨rfl, rfl⟩
          simp [M₁', M₁, mislSubmatrix, sRow]
        · have hne : (Sum.inl (i', t') : (Fin μ × Fin η) ⊕ Fin η) ≠ Sum.inl (i, t) := by
            intro heq
            injection heq with hp
            exact h ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
          simp [M₁', M₁, mislSubmatrix, sRow, h, hne]
      · by_cases htt : t' = t
        · subst htt
          simp [M₁', M₁, mislSubmatrix, sRow]
        · have hne : (Sum.inr t' : (Fin μ × Fin η) ⊕ Fin η) ≠ Sum.inr t := by
            intro heq
            injection heq with ht
            exact htt ht
          simp [M₁', M₁, mislSubmatrix, sRow, htt, hne]
  change M₁.IsTotallyUnimodular
  rw [hM₁_eq]
  exact hM₁'_tu.mul_row_sign sRow

/-- The core submatrix `mislSubmatrix η a` is `mislDelta a`-regular whenever `∀ i, a i ≠ 0`
(`section_misl.tex:274-281`). -/
theorem mislSubmatrix_isDeltaRegular {μ : ℕ} (η : ℕ) {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    ((mislSubmatrix η a).map (Int.cast : ℤ → ℚ)).IsDeltaRegular (mislDelta a) := by
  let Δ := mislDelta a
  have hΔ : 0 < Δ := mislDelta_pos ha
  have h1 :
      ((mislSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).map (Int.cast : ℤ → ℚ)).IsDeltaRegular 1 :=
    ((mislSubmatrix_ones_isTotallyUnimodular μ η).map (Int.castRingHom ℚ)).isDeltaRegular_one
  have hΔ_mat :
      ((Δ : ℚ) • ((mislSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).map
        (Int.cast : ℤ → ℚ))).IsDeltaRegular Δ := by
    have hs := h1.smul_nat hΔ
    rwa [mul_one] at hs
  let rScale : (Fin μ × Fin η) ⊕ Fin η → ℤ := Sum.elim (fun p ↦ a p.1) (fun _ ↦ 1)
  let cScale : (Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η) → ℤ :=
    Sum.elim (fun p ↦ (Δ : ℤ) / a p.1) (fun p ↦ (Δ : ℤ) / a p.1)
  have hdvd_a : ∀ i : Fin μ, a i ∣ (Δ : ℤ) := fun i ↦
    Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ i)))
  have hq_mul : ∀ i : Fin μ, ((Δ : ℤ) / a i) * a i = (Δ : ℤ) := fun i ↦
    Int.ediv_mul_cancel (hdvd_a i)
  have hq_ne : ∀ i : Fin μ, (Δ : ℤ) / a i ≠ 0 := by
    intro i h0
    have hmul := hq_mul i
    rw [h0, zero_mul] at hmul
    omega
  have hr_ne : ∀ r, rScale r ≠ 0 := by
    rintro (p | t)
    · exact ha p.1
    · exact one_ne_zero
  have hc_ne : ∀ c, cScale c ≠ 0 := by
    rintro (p | p)
    · exact hq_ne p.1
    · exact hq_ne p.1
  have hdiv := div_row_col_int_isDeltaRegular hΔ_mat rScale hr_ne cScale hc_ne
  have heq : (mislSubmatrix η a).map (Int.cast : ℤ → ℚ) =
      Matrix.of fun r c ↦
        ((Δ : ℚ) • ((mislSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).map (Int.cast : ℤ → ℚ))) r c /
          ((rScale r : ℚ) * (cScale c : ℚ)) := by
    ext r c
    have hq_rat : ∀ i : Fin μ, (((Δ : ℤ) / a i : ℤ) : ℚ) * (a i : ℚ) = (Δ : ℚ) := fun i ↦ by
      exact_mod_cast hq_mul i
    rcases r with ⟨i, t⟩ | t <;> rcases c with ⟨i', j⟩ | ⟨i', t'⟩
    · simp only [Matrix.map_apply, mislSubmatrix, of_apply, Matrix.smul_apply, smul_eq_mul,
        rScale, cScale, Sum.elim_inl]
      have hmul_den : (a i : ℚ) * (((Δ : ℤ) / a i' : ℤ) : ℚ) ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (ha i)) (Int.cast_ne_zero.mpr (hq_ne i'))
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte]
        rw [eq_div_iff hmul_den]
        calc
          ((clsFlowMatrix η t j : ℤ) : ℚ) * ((a i : ℚ) * (((Δ : ℤ) / a i : ℤ) : ℚ))
              = ((clsFlowMatrix η t j : ℤ) : ℚ) * ((((Δ : ℤ) / a i : ℤ) : ℚ) * (a i : ℚ)) := by
                ring
          _ = (Δ : ℚ) * ((clsFlowMatrix η t j : ℤ) : ℚ) := by rw [hq_rat i]; ring
      · simp [hii']
    · simp only [Matrix.map_apply, mislSubmatrix, of_apply, Matrix.smul_apply, smul_eq_mul,
        rScale, cScale, Sum.elim_inl, Sum.elim_inr]
      have hmul_den : (a i : ℚ) * (((Δ : ℤ) / a i' : ℤ) : ℚ) ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (ha i)) (Int.cast_ne_zero.mpr (hq_ne i'))
      by_cases h : i = i' ∧ t = t'
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Int.cast_one, mul_one]
        rw [eq_div_iff hmul_den]
        calc
          (1 : ℚ) * ((a i : ℚ) * (((Δ : ℤ) / a i : ℤ) : ℚ))
              = (((Δ : ℤ) / a i : ℤ) : ℚ) * (a i : ℚ) := by ring
          _ = (Δ : ℚ) := hq_rat i
      · simp [h]
    · simp [mislSubmatrix, rScale, cScale]
    · simp only [Matrix.map_apply, mislSubmatrix, of_apply, Matrix.smul_apply, smul_eq_mul,
        rScale, cScale, Sum.elim_inr, Int.cast_one, one_mul]
      have hden : (((Δ : ℤ) / a i' : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hq_ne i')
      by_cases htt : t = t'
      · subst htt
        simp only [↓reduceIte, Int.cast_one, mul_one]
        rw [eq_div_iff hden, mul_comm]
        exact hq_rat i'
      · simp [htt]
  rw [heq]
  exact hdiv

/-- **Theorem 3.5 (`Theorem:MISL:Delta-regular`, `section_misl.tex:236-282`).** For nonzero item
resource consumptions `a^i ≠ 0`, the continuous constraint matrix `mislMatrix η a` of `(eq:MISL)`
is `Δ^{MISL}`-regular, where `Δ^{MISL} = lcm(|a^1|, …, |a^μ|)`. -/
theorem misl_isDeltaRegular {μ : ℕ} (η : ℕ) {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    ((mislMatrix η a).map (Int.cast : ℤ → ℚ)).IsDeltaRegular (mislDelta a) := by
  let M := mislSubmatrix η a
  have hM_neg : ((Matrix.fromRows M (-M)).map (Int.cast : ℤ → ℚ)).IsDeltaRegular (mislDelta a) := by
    have hmap : (Matrix.fromRows M (-M)).map (Int.cast : ℤ → ℚ) =
        Matrix.fromRows (M.map (Int.cast : ℤ → ℚ)) (-(M.map (Int.cast : ℤ → ℚ))) := by
      ext (r | r) c <;> simp
    rw [hmap]
    exact (mislSubmatrix_isDeltaRegular η ha).fromRows_neg_self
  have hM_stack :
      ((Matrix.fromRows (Matrix.fromRows M (-M))
        (-(1 : Matrix ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η))
          ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ℤ))).map
        (Int.cast : ℤ → ℚ)).IsDeltaRegular (mislDelta a) :=
    hM_neg.fromRows_neg_one_int
  let rmap : (Fin μ × Fin η) ⊕ (Fin μ × Fin η) ⊕ (Fin μ × Fin η) ⊕ Fin η →
      (((Fin μ × Fin η) ⊕ Fin η) ⊕ ((Fin μ × Fin η) ⊕ Fin η)) ⊕
        ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η))
    | Sum.inl p => Sum.inl (Sum.inl (Sum.inl p))
    | Sum.inr (Sum.inl p) => Sum.inl (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr p)
    | Sum.inr (Sum.inr (Sum.inr t)) => Sum.inl (Sum.inr (Sum.inr t))
  have heq : (mislMatrix η a).map (Int.cast : ℤ → ℚ) =
      ((Matrix.fromRows (Matrix.fromRows M (-M))
        (-(1 : Matrix ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η))
          ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ℤ))).map
        (Int.cast : ℤ → ℚ)).submatrix rmap id := by
    ext r c
    rcases r with ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | t <;> rcases c with ⟨i', j⟩ | ⟨i', t'⟩
    · simp [mislMatrix, M, mislSubmatrix, rmap]
    · simp [mislMatrix, M, mislSubmatrix, rmap]
    · by_cases hii' : i = i' <;> simp [mislMatrix, M, mislSubmatrix, rmap, hii']
    · by_cases h : i = i' ∧ t = t' <;> simp [mislMatrix, M, mislSubmatrix, rmap, h]
    · simp [mislMatrix, M, mislSubmatrix, rmap]
    · by_cases h : i = i' ∧ t = t'
      · rcases h with ⟨rfl, rfl⟩
        simp [mislMatrix, M, mislSubmatrix, rmap]
      · have hne : (Sum.inr (i, t) : (Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ≠
            Sum.inr (i', t') := by
          intro h1
          injection h1 with hp
          exact h ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        simp [mislMatrix, M, mislSubmatrix, rmap, h, hne]
    · simp [mislMatrix, M, mislSubmatrix, rmap]
    · by_cases htt : t = t' <;> simp [mislMatrix, M, mislSubmatrix, rmap, htt]
  rw [heq]
  exact hM_stack.submatrix rmap id

/-- Embedding of `(eq:MISL)` into the canonical mixed-integer problem `(eq:MIP)`
(`MixedIntegerProblem`) by appending binary upper-bound rows `-y_t^i ≥ -1`. -/
def MISLProblem.toMixedIntegerProblem {μ η : ℕ} (P : MISLProblem μ η) :
    MixedIntegerProblem ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) (Fin μ × Fin η)
      (((Fin μ × Fin η) ⊕ (Fin μ × Fin η) ⊕ (Fin μ × Fin η) ⊕ Fin η) ⊕ (Fin μ × Fin η)) where
  c := Sum.elim (fun p : Fin μ × Fin (η + 1) ↦ P.h p.1 p.2)
    (fun p : Fin μ × Fin η ↦ P.p p.1 p.2)
  d p := P.q p.1 p.2
  A := Matrix.fromRows (mislMatrix η P.a)
    (0 : Matrix (Fin μ × Fin η) ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ℤ)
  B := Matrix.of fun row col ↦ match row with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr (Sum.inl _)) => 0
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl p))) => if p = col then P.c p.1 p.2 else 0
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr t))) => if t = col.2 then -(P.b col.1) else 0
    | Sum.inr p => if p = col then -1 else 0
  g := Sum.elim
    (Sum.elim (fun p : Fin μ × Fin η ↦ P.d p.1 p.2)
      (Sum.elim (fun p : Fin μ × Fin η ↦ -(P.d p.1 p.2))
        (Sum.elim (fun _ : Fin μ × Fin η ↦ 0) (fun t : Fin η ↦ -(P.r t)))))
    (fun _ ↦ -1)

/-- Objective equivalence between `MISLProblem.objective` and
`(MISLProblem.toMixedIntegerProblem P).objective`. -/
theorem MISLProblem.objective_eq_mip {μ η : ℕ} (P : MISLProblem μ η)
    (s : Fin μ → Fin (η + 1) → ℝ) (x y : Fin μ → Fin η → ℝ) :
    P.toMixedIntegerProblem.objective
        (Sum.elim (fun p ↦ s p.1 p.2) (fun p ↦ x p.1 p.2), fun p ↦ y p.1 p.2) =
      P.objective (s, x, y) := by
  simp only [MixedIntegerProblem.objective_mk, MISLProblem.toMixedIntegerProblem,
    MISLProblem.objective, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]

/-- Equivalence between `MISLProblem.feasibleSet` and
`(MISLProblem.toMixedIntegerProblem P).feasibleSet`. -/
theorem MISLProblem.mem_feasibleSet_iff_mem_mip {μ η : ℕ} (P : MISLProblem μ η)
    (s : Fin μ → Fin (η + 1) → ℝ) (x y : Fin μ → Fin η → ℝ) :
    (s, x, y) ∈ P.feasibleSet ↔
      (Sum.elim (fun p ↦ s p.1 p.2) (fun p ↦ x p.1 p.2), fun p ↦ y p.1 p.2) ∈
        P.toMixedIntegerProblem.feasibleSet := by
  let sx : (Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η) → ℝ :=
    Sum.elim (fun p ↦ s p.1 p.2) (fun p ↦ x p.1 p.2)
  let yv : Fin μ × Fin η → ℝ := fun p ↦ y p.1 p.2
  let A_full := P.toMixedIntegerProblem.A
  let B_full := P.toMixedIntegerProblem.B
  have hH_mul : ∀ (i : Fin μ) (t : Fin η),
      ∑ j : Fin (η + 1), ((clsFlowMatrix η t j : ℤ) : ℝ) * s i j = s i t.castSucc - s i t.succ := by
    intro i t
    simp only [clsFlowMatrix, of_apply]
    have hsplit : ∀ j : Fin (η + 1),
        ((if j = t.castSucc then (1 : ℤ) else if j = t.succ then -1 else 0 : ℤ) : ℝ) * s i j =
          (if j = t.castSucc then s i t.castSucc else 0) +
          (if j = t.succ then -s i t.succ else 0) := by
      intro j
      have hne : t.castSucc ≠ t.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
      by_cases h1 : j = t.castSucc
      · subst h1; simp [hne]
      · by_cases h2 : j = t.succ
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [sub_eq_add_neg]
  have hA1 : ∀ i t, ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ sx) (Sum.inl (Sum.inl (i, t))) =
      s i t.castSucc - s i t.succ + x i t := by
    intro i t
    simp only [A_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      fromRows_apply_inl, Fintype.sum_sum_type, sx, Sum.elim_inl, Sum.elim_inr]
    have hs1 : ∑ c : Fin μ × Fin (η + 1),
        ((mislMatrix η P.a (Sum.inl (i, t)) (Sum.inl c) : ℤ) : ℝ) * s c.1 c.2 =
        s i t.castSucc - s i t.succ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simpa [mislMatrix] using hH_mul i t
      · intro i' _ hii'; simp [mislMatrix, hii'.symm]
      · simp
    have hx1 : ∑ c : Fin μ × Fin η,
        ((mislMatrix η P.a (Sum.inl (i, t)) (Sum.inr c) : ℤ) : ℝ) * x c.1 c.2 = x i t := by
      rw [Finset.sum_eq_single (i, t)]
      · simp [mislMatrix]
      · rintro ⟨i', t'⟩ _ hne
        have hnot : ¬ (i = i' ∧ t = t') := fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
        simp [mislMatrix, hnot]
      · simp
    rw [hs1, hx1]
  have hA2 : ∀ i t,
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ sx) (Sum.inl (Sum.inr (Sum.inl (i, t)))) =
        -(s i t.castSucc - s i t.succ) - x i t := by
    intro i t
    simp only [A_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      fromRows_apply_inl, Fintype.sum_sum_type, sx, Sum.elim_inl, Sum.elim_inr]
    have hs2 : ∑ c : Fin μ × Fin (η + 1),
        ((mislMatrix η P.a (Sum.inr (Sum.inl (i, t))) (Sum.inl c) : ℤ) : ℝ) * s c.1 c.2 =
        -(s i t.castSucc - s i t.succ) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp [mislMatrix, ← hH_mul i t, Finset.sum_neg_distrib]
      · intro i' _ hii'; simp [mislMatrix, hii'.symm]
      · simp
    have hx2 : ∑ c : Fin μ × Fin η,
        ((mislMatrix η P.a (Sum.inr (Sum.inl (i, t))) (Sum.inr c) : ℤ) : ℝ) * x c.1 c.2 =
        -x i t := by
      rw [Finset.sum_eq_single (i, t)]
      · simp [mislMatrix]
      · rintro ⟨i', t'⟩ _ hne
        have hnot : ¬ (i = i' ∧ t = t') := fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
        simp [mislMatrix, hnot]
      · simp
    rw [hs2, hx2]
    ring
  have hA3 : ∀ i t,
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ sx) (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, t))))) =
        -x i t := by
    intro i t
    simp only [A_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      fromRows_apply_inl, Fintype.sum_sum_type, sx, Sum.elim_inl, Sum.elim_inr]
    have hs3 : ∑ c : Fin μ × Fin (η + 1),
        ((mislMatrix η P.a (Sum.inr (Sum.inr (Sum.inl (i, t)))) (Sum.inl c) : ℤ) : ℝ) * s c.1 c.2 =
        0 := by simp [mislMatrix]
    have hx3 : ∑ c : Fin μ × Fin η,
        ((mislMatrix η P.a (Sum.inr (Sum.inr (Sum.inl (i, t)))) (Sum.inr c) : ℤ) : ℝ) * x c.1 c.2 =
        -x i t := by
      rw [Finset.sum_eq_single (i, t)]
      · simp [mislMatrix]
      · rintro ⟨i', t'⟩ _ hne
        have hnot : ¬ (i = i' ∧ t = t') := fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
        simp [mislMatrix, hnot]
      · simp
    rw [hs3, hx3, zero_add]
  have hA4 : ∀ t,
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ sx) (Sum.inl (Sum.inr (Sum.inr (Sum.inr t)))) =
        -∑ i : Fin μ, (P.a i : ℝ) * x i t := by
    intro t
    simp only [A_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      fromRows_apply_inl, Fintype.sum_sum_type, sx, Sum.elim_inl, Sum.elim_inr]
    have hs4 : ∑ c : Fin μ × Fin (η + 1),
        ((mislMatrix η P.a (Sum.inr (Sum.inr (Sum.inr t))) (Sum.inl c) : ℤ) : ℝ) * s c.1 c.2 =
        0 := by simp [mislMatrix]
    have hx4 : ∑ c : Fin μ × Fin η,
        ((mislMatrix η P.a (Sum.inr (Sum.inr (Sum.inr t))) (Sum.inr c) : ℤ) : ℝ) * x c.1 c.2 =
        -∑ i : Fin μ, (P.a i : ℝ) * x i t := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]
      · simp [mislMatrix]
      · intro t' _ htt'; simp [mislMatrix, htt'.symm]
      · simp
    rw [hs4, hx4, zero_add]
  have hA5 : ∀ i t, ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ sx) (Sum.inr (i, t)) = 0 := by
    intro i t; simp [A_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct]
  have hB1 : ∀ i t, ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ yv) (Sum.inl (Sum.inl (i, t))) = 0 := by
    intro i t; simp [B_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct]
  have hB2 : ∀ i t,
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ yv) (Sum.inl (Sum.inr (Sum.inl (i, t)))) = 0 := by
    intro i t; simp [B_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct]
  have hB3 : ∀ i t,
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ yv) (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, t))))) =
        (P.c i t : ℝ) * y i t := by
    intro i t
    simp only [B_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      of_apply, yv]
    rw [Finset.sum_eq_single (i, t)]
    · simp
    · intro p _ hp; simp [hp.symm]
    · simp
  have hB4 : ∀ t,
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ yv) (Sum.inl (Sum.inr (Sum.inr (Sum.inr t)))) =
        -∑ i : Fin μ, (P.b i : ℝ) * y i t := by
    intro t
    simp only [B_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      of_apply, yv, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ htt'; simp [htt'.symm]
    · simp
  have hB5 : ∀ i t, ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ yv) (Sum.inr (i, t)) = -y i t := by
    intro i t
    simp only [B_full, MISLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      of_apply, yv]
    rw [Finset.sum_eq_single (i, t)]
    · simp
    · intro p _ hp; simp [hp.symm]
    · simp
  rw [MISLProblem.feasibleSet, MixedIntegerProblem.mem_feasibleSet_iff,
    MixedIntegerProblem.mem_lpRelaxation_iff, mem_intPoints_iff]
  simp only [Set.mem_ofPred_eq]
  change _ ↔ ((∀ r, (P.toMixedIntegerProblem.g r : ℝ) ≤
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ sx) r +
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ yv) r) ∧ (∀ c, 0 ≤ sx c) ∧ (∀ p, 0 ≤ yv p)) ∧
    ∀ p, ∃ z : ℤ, (z : ℝ) = yv p
  constructor
  · rintro ⟨hflow, hcap, hres, hs0, hx0, hybin⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ((⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | t) | ⟨i, t⟩)
      · rw [hA1, hB1]
        simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inl]
        linarith [hflow i t]
      · rw [hA2, hB2]
        simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_neg]
        linarith [hflow i t]
      · rw [hA3, hB3]
        simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_zero]
        linarith [hcap i t]
      · rw [hA4, hB4]
        simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_neg]
        linarith [hres t]
      · rw [hA5, hB5]
        simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inr, Int.cast_neg, Int.cast_one]
        rcases hybin i t with hy0 | hy1 <;> linarith
    · rintro (⟨i, t⟩ | ⟨i, t⟩)
      · exact hs0 i t
      · exact hx0 i t
    · intro ⟨i, t⟩
      rcases hybin i t with hy0 | hy1 <;> linarith
    · intro ⟨i, t⟩
      rcases hybin i t with hy0 | hy1
      · exact ⟨0, by simp [yv, hy0]⟩
      · exact ⟨1, by simp [yv, hy1]⟩
  · rintro ⟨⟨hrows, hsx0, hy0⟩, hyint⟩
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, fun i t ↦ hsx0 (Sum.inl (i, t)),
      fun i t ↦ hsx0 (Sum.inr (i, t)), fun i t ↦ ?_⟩
    · have h1 := hrows (Sum.inl (Sum.inl (i, t)))
      have h2 := hrows (Sum.inl (Sum.inr (Sum.inl (i, t))))
      rw [hA1, hB1] at h1
      rw [hA2, hB2] at h2
      simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr,
        Int.cast_neg] at h1 h2
      linarith
    · have h3 := hrows (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, t)))))
      rw [hA3, hB3] at h3
      simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_zero] at h3
      linarith
    · have h4 := hrows (Sum.inl (Sum.inr (Sum.inr (Sum.inr t))))
      rw [hA4, hB4] at h4
      simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_neg] at h4
      linarith
    · have h5 := hrows (Sum.inr (i, t))
      rw [hA5, hB5] at h5
      simp only [MISLProblem.toMixedIntegerProblem, Sum.elim_inr, Int.cast_neg, Int.cast_one] at h5
      obtain ⟨z, hz⟩ := hyint (i, t)
      have hz0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ hy0 (i, t))
      have hz1 : z ≤ 1 := by exact_mod_cast (show (z : ℝ) ≤ 1 by linarith)
      have hz_cases : z = 0 ∨ z = 1 := by omega
      dsimp only [yv] at hz
      rcases hz_cases with rfl | rfl
      · exact Or.inl (by simpa using hz.symm)
      · exact Or.inr (by simpa using hz.symm)

/-- The full continuous constraint matrix `(P.toMixedIntegerProblem.A)` of `(eq:MISL)` is
`Δ^{MISL}`-regular when `a^i ≠ 0` (`Theorem:MISL:Delta-regular`). -/
theorem MISLProblem.toMixedIntegerProblem_A_isDeltaRegular {μ η : ℕ} (P : MISLProblem μ η)
    (ha : ∀ i, P.a i ≠ 0) :
    (P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular (mislDelta P.a) := by
  have hmap : P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ) =
      Matrix.fromRows ((mislMatrix η P.a).map (Int.cast : ℤ → ℚ))
        (0 : Matrix (Fin μ × Fin η) ((Fin μ × Fin (η + 1)) ⊕ (Fin μ × Fin η)) ℚ) := by
    ext (r | r) c <;> simp [MISLProblem.toMixedIntegerProblem]
  rw [hmap]
  exact fromRows_zero_isDeltaRegular (misl_isDeltaRegular η ha)

/-- **Corollary 3.7 (MISL minimality, `section_misl.tex:327-329`).** For `0 < η` and nonzero
coefficients `a^i ≠ 0`, `Δ^{MISL}` is the minimal `Δ`-regularity of `mislMatrix η a`. -/
theorem misl_isMinimalDeltaRegular {μ η : ℕ} (hη : 0 < η) {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    ((mislMatrix η a).map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular (mislDelta a) := by
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨misl_isDeltaRegular η ha, fun s hs hreg ↦ ?_⟩
  let t₀ : Fin η := ⟨0, hη⟩
  have hdvd : mislDelta a ∣ s := by
    rw [mislDelta, Finset.lcm_dvd_iff]
    intro i _
    have hentry :
        mislMatrix η a (Sum.inr (Sum.inr (Sum.inr t₀))) (Sum.inr (i, t₀)) ≠ 0 := by
      change (if t₀ = t₀ then -(a i) else 0) ≠ 0
      simp only [↓reduceIte, neg_ne_zero]
      exact ha i
    have h1 := natAbs_entry_dvd_of_isDeltaRegular hreg hentry
    change (if t₀ = t₀ then -(a i) else 0).natAbs ∣ s at h1
    simpa only [↓reduceIte, Int.natAbs_neg] using h1
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd)

/-- **Corollary 3.7 (MISL MILP minimality, `section_misl.tex:327-329`).** For `0 < η` and nonzero
per-unit resource consumptions `P.a i ≠ 0`, `mislDelta P.a` is the minimal `Δ`-regularity of
`P.toMixedIntegerProblem.A`. -/
theorem MISLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular {μ η : ℕ} (P : MISLProblem μ η)
    (hη : 0 < η) (ha : ∀ i, P.a i ≠ 0) :
    (P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular
      (mislDelta P.a) := by
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨P.toMixedIntegerProblem_A_isDeltaRegular ha, fun s hs hreg ↦ ?_⟩
  let t₀ : Fin η := ⟨0, hη⟩
  have hdvd : mislDelta P.a ∣ s := by
    rw [mislDelta, Finset.lcm_dvd_iff]
    intro i _
    have hentry : P.toMixedIntegerProblem.A
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr t₀)))) (Sum.inr (i, t₀)) ≠ 0 := by
      change (if t₀ = t₀ then -(P.a i) else 0) ≠ 0
      simp only [↓reduceIte, neg_ne_zero]
      exact ha i
    have h1 := natAbs_entry_dvd_of_isDeltaRegular hreg hentry
    change (if t₀ = t₀ then -(P.a i) else 0).natAbs ∣ s at h1
    simpa only [↓reduceIte, Int.natAbs_neg] using h1
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd)

/-! ### Non-vacuous `2 × 2` Multi-Item Single-Level Lot-Sizing Instance (`Δ = 6`) -/

/-- Non-degenerate `2`-item, `2`-period MISL instance with `a = ![2, 3]` (`Δ^{MISL} = 6`) and
joint capacities `r = ![10, 10]`. -/
def mislInstance : MISLProblem 2 2 where
  h := ![![1, 2, 1], ![2, 1, 2]]
  p := ![![3, 4], ![2, 3]]
  q := ![![10, 12], ![8, 9]]
  d := ![![1, 1], ![1, 1]]
  c := ![![2, 2], ![2, 2]]
  a := ![2, 3]
  b := ![1, 1]
  r := ![10, 10]
  hd i t := by fin_cases i <;> fin_cases t <;> decide
  hc i t := by fin_cases i <;> fin_cases t <;> decide
  ha i := by fin_cases i <;> decide
  hb i := by fin_cases i <;> decide
  hr t := by fin_cases t <;> decide

/-- The minimal `Δ`-regularity parameter of `mislInstance` equals `6`. -/
theorem mislInstance_delta : mislDelta mislInstance.a = 6 := by
  decide

/-- Minimal `6`-regularity of `mislInstance` both on `mislMatrix` and on its MILP embedding. -/
theorem mislInstance_isMinimalDeltaRegular :
    ((mislMatrix 2 mislInstance.a).map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 6 ∧
    (mislInstance.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 6 := by
  have ha : ∀ i, mislInstance.a i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  rw [← mislInstance_delta]
  exact ⟨misl_isMinimalDeltaRegular (by decide) ha,
    mislInstance.toMixedIntegerProblem_A_isMinimalDeltaRegular (by decide) ha⟩

/-- Non-vacuous feasible solution for `mislInstance` and its canonical MILP embedding. -/
theorem mislInstance_feasible :
    ((fun _ : Fin 2 ↦ fun _ : Fin 3 ↦ (0 : ℝ),
      ![![(1 : ℝ), 1], ![(1 : ℝ), 1]],
      ![![(1 : ℝ), 1], ![(1 : ℝ), 1]]) ∈ mislInstance.feasibleSet) ∧
    ((Sum.elim (fun _ : Fin 2 × Fin 3 ↦ (0 : ℝ))
        (fun p : Fin 2 × Fin 2 ↦ (![![(1 : ℝ), 1], ![(1 : ℝ), 1]]) p.1 p.2),
      fun p : Fin 2 × Fin 2 ↦ (![![(1 : ℝ), 1], ![(1 : ℝ), 1]]) p.1 p.2) ∈
      mislInstance.toMixedIntegerProblem.feasibleSet) := by
  have hfeas :
      (fun _ : Fin 2 ↦ fun _ : Fin 3 ↦ (0 : ℝ),
        ![![(1 : ℝ), 1], ![(1 : ℝ), 1]],
        ![![(1 : ℝ), 1], ![(1 : ℝ), 1]]) ∈ mislInstance.feasibleSet := by
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩
    · fin_cases i <;> fin_cases t <;> norm_num [mislInstance]
    · fin_cases i <;> fin_cases t <;> norm_num [mislInstance]
    · fin_cases t <;> simp [mislInstance, Fin.sum_univ_two] <;> norm_num
    · exact le_rfl
    · fin_cases i <;> fin_cases t <;> norm_num
    · fin_cases i <;> fin_cases t <;> exact Or.inr rfl
  exact ⟨hfeas, (mislInstance.mem_feasibleSet_iff_mem_mip _ _ _).mp hfeas⟩

end Papers.arxiv_2410_22147
