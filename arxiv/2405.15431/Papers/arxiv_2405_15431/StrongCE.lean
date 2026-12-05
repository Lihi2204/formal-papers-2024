module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Ş. İlker Birbil, Dick den
   Hertog, "Counterfactual Explanations for Linear Optimization", arXiv:2405.15431 (v1),
   https://arxiv.org/abs/2405.15431. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15431.Defs
public import Papers.arxiv_2405_15431.WeakCE
import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Topology.Order.Basic

/-!
# Strong Counterfactual Explanations: Openness, Bilinear Dualization, and Feasibility Tests

Formalization of Section 3.2 (Strong Counterfactual Explanations) and the strong CE feasibility
tests from Section 3.4 (`sec:tests`) of `arXiv:2405.15431v1`.

## Main declarations

- **Openness example (Section 3.2)**: `boxIneqMatrix`, `boxIneqRhs`, `boxFavoredSet`,
  `boxMutableSpace`, `isIneqPrimalFeasible_box_iff`, `isIneqPrimalOptimal_box_unique_e0_iff`,
  `isStrongCE_box_iff`, `isNonemptyStrongCE_box_iff`, `isStrongCE_box_set_eq`,
  `isOpen_strongCE_box_set`, `exists_box_min_neg_x1_counterexample`.
- **Theorem `thm:SCEP` (bilinear dualization)**: `polyFavoredSet`,
  `scepDualFeasible_imp_isStrongCE`,
  `forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible`, `scep_sInf_eq_scepDual_sInf`,
  `exists_scepDualFeasible_fin2`, `exists_isStrongCE_not_exists_scepDualFeasible`,
  `exists_scepDualFeasible_not_isNonemptyStrongCE`.
- **Non-convexity and disconnectedness (`ex:feasible_region_non-convex_strongCE`)**:
  `IsStrongL1Max`, `interior_l1Cone3_eq`, `interior_l1Cone4_eq`,
  `l1_strongCE_set_eq_interior_union`, `l1Shifted_strongCE_set_eq_interior_union`,
  `l1Shifted_nonemptyStrongCE_set_eq_interior_union`, `not_l1_strongCE_one_one`,
  `not_convex_l1_strongCE_set`, `not_isConnected_l1_strongCE_set`.
- **Strong CE feasibility tests (`sec:tests`)**: `not_isStrongCE_of_optimal_notMem`,
  `not_isNonemptyStrongCE_of_optimal_notMem`,
  `isNonemptyStrongCE_poly_iff_exists_scepDualFeasible`,
  `isStrongCE_poly_iff_exists_scepDualFeasible`.

## Source correspondence

Compiled source `paper_main.tex` (`arXiv:2405.15431v1`):
- Section 3.2, Openness Example (lines 524–531): `isIneqPrimalOptimal_box_unique_e0_iff`,
  `isNonemptyStrongCE_box_iff`, `isStrongCE_box_set_eq`, `isOpen_strongCE_box_set`,
  `exists_box_min_neg_x1_counterexample`.
- Section 3.2, Theorem `\label{thm:SCEP}` (lines 537–566): `polyFavoredSet`,
  `scepDualFeasible_imp_isStrongCE`,
  `forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible`, `scep_sInf_eq_scepDual_sInf`,
  `exists_isStrongCE_not_exists_scepDualFeasible`,
  `exists_scepDualFeasible_not_isNonemptyStrongCE`.
- Section 3.2, Example `\label{ex:feasible_region_non-convex_strongCE}` (lines 570–572):
  `l1_strongCE_set_eq_interior_union`, `l1Shifted_strongCE_set_eq_interior_union`,
  `l1Shifted_nonemptyStrongCE_set_eq_interior_union`, `not_l1_strongCE_one_one`,
  `not_convex_l1_strongCE_set`, `not_isConnected_l1_strongCE_set`.
- Section 3.4, Strong CE feasibility tests (`\label{sec:tests}`, lines 976–988):
  `not_isStrongCE_of_optimal_notMem`, `not_isNonemptyStrongCE_of_optimal_notMem`,
  `isNonemptyStrongCE_poly_iff_exists_scepDualFeasible`,
  `isStrongCE_poly_iff_exists_scepDualFeasible`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_15431

/-! ### Section 3.2 Openness example -/

section BoxOpennessExample

/-- Constraint matrix `-I₂` encoding `x₁ ≤ 1` and `x₂ ≤ 1` in `A *ᵥ x ≥ b` form. -/
def boxIneqMatrix : Matrix (Fin 2) (Fin 2) ℝ := -1

/-- Definitional unfolding of `boxIneqMatrix`. -/
theorem boxIneqMatrix_def : boxIneqMatrix = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

@[simp, grind =]
theorem boxIneqMatrix_apply (i j : Fin 2) :
    boxIneqMatrix i j = (-1 : Matrix (Fin 2) (Fin 2) ℝ) i j := (rfl)

/-- Right-hand side `![-1, -1]` encoding `x₁ ≤ 1` and `x₂ ≤ 1` in `A *ᵥ x ≥ b` form. -/
def boxIneqRhs : Fin 2 → ℝ := ![-1, -1]

/-- Definitional unfolding of `boxIneqRhs`. -/
theorem boxIneqRhs_def : boxIneqRhs = (![-1, -1] : Fin 2 → ℝ) := (rfl)

@[simp, grind =]
theorem boxIneqRhs_apply (i : Fin 2) : boxIneqRhs i = (![-1, -1] : Fin 2 → ℝ) i := (rfl)

/-- Favored solution region `D = [0.5, 1] × [0, 0.5]` in the unit-box openness example. -/
def boxFavoredSet : Set (Fin 2 → ℝ) :=
  {x | (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ (1 / 2 : ℝ)}

/-- Definitional unfolding of `boxFavoredSet`. -/
theorem boxFavoredSet_def :
    boxFavoredSet =
      {x : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ (1 / 2 : ℝ)} := (rfl)

@[simp, grind =]
theorem mem_boxFavoredSet_iff {x : Fin 2 → ℝ} :
    x ∈ boxFavoredSet ↔ (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ (1 / 2 : ℝ) := (Iff.rfl)

/-- Mutable parameter set allowing arbitrary objective vectors `c` while keeping `A` and `b` fixed
to the unit box `[0, 1]²`. -/
def boxMutableSpace : Set ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ)) :=
  {p | p.2.1 = boxIneqMatrix ∧ p.2.2 = boxIneqRhs}

/-- Definitional unfolding of `boxMutableSpace`. -/
theorem boxMutableSpace_def :
    boxMutableSpace = {p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) |
      p.2.1 = boxIneqMatrix ∧ p.2.2 = boxIneqRhs} := (rfl)

@[simp, grind =]
theorem mem_boxMutableSpace_iff {c : Fin 2 → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Fin 2 → ℝ} :
    (c, A, b) ∈ boxMutableSpace ↔ A = boxIneqMatrix ∧ b = boxIneqRhs := (Iff.rfl)

/-- Feasibility for `(boxIneqMatrix, boxIneqRhs)` is equivalent to membership in `[0, 1]²`. -/
theorem isIneqPrimalFeasible_box_iff {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible boxIneqMatrix boxIneqRhs x ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  constructor
  · rintro ⟨hAx, hx0⟩
    have h0 := hAx 0; have h1 := hAx 1
    simp only [boxIneqMatrix_def, boxIneqRhs_def, Matrix.neg_mulVec, Matrix.one_mulVec,
      Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨hx0 0, by linarith, hx0 1, by linarith⟩
  · rintro ⟨hx00, hx01, hx10, hx11⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        simp only [boxIneqMatrix_def, boxIneqRhs_def, Matrix.neg_mulVec, Matrix.one_mulVec,
          Pi.neg_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        linarith
    · fin_cases j <;> assumption

private lemma box_vertex_feasible {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    LinearProgramming.IsIneqPrimalFeasible boxIneqMatrix boxIneqRhs ![a, b] :=
  isIneqPrimalFeasible_box_iff.mpr ⟨ha0, ha1, hb0, hb1⟩

private lemma exists_box_optimal (c : Fin 2 → ℝ) :
    ∃ x : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c x := by
  let x : Fin 2 → ℝ := ![if c 0 < 0 then 1 else 0, if c 1 < 0 then 1 else 0]
  refine ⟨x, box_vertex_feasible (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    (by split_ifs <;> linarith) (by split_ifs <;> linarith), fun z hz ↦ ?_⟩
  rcases isIneqPrimalFeasible_box_iff.mp hz with ⟨hz00, hz01, hz10, hz11⟩
  simp only [x, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  split_ifs <;> nlinarith

/-- On `[0, 1]²`, `![1, 0]` is the unique minimizer of `c ⬝ᵥ x` if and only if
`c 0 < 0 ∧ 0 < c 1`. -/
theorem isIneqPrimalOptimal_box_unique_e0_iff (c : Fin 2 → ℝ) :
    (LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c ![1, 0] ∧
      ∀ x : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c x →
        x = ![1, 0]) ↔ c 0 < 0 ∧ 0 < c 1 := by
  constructor
  · rintro ⟨hOpt, hUniq⟩
    have hc0 : c 0 < 0 := by
      by_contra hnot; push Not at hnot
      have h00 : LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c ![0, 0] :=
        ⟨box_vertex_feasible le_rfl zero_le_one le_rfl zero_le_one, fun z hz ↦ by
          have hle := hOpt.le_dotProduct hz
          simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one, mul_zero, add_zero] at hle ⊢
          linarith⟩
      have heq := congrFun (hUniq ![0, 0] h00) 0; norm_num at heq
    have hc1 : 0 < c 1 := by
      by_contra hnot; push Not at hnot
      have h11 : LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c ![1, 1] :=
        ⟨box_vertex_feasible zero_le_one le_rfl zero_le_one le_rfl, fun z hz ↦ by
          have hle := hOpt.le_dotProduct hz
          simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one, mul_zero, add_zero] at hle ⊢
          linarith⟩
      have heq := congrFun (hUniq ![1, 1] h11) 1; norm_num at heq
    exact ⟨hc0, hc1⟩
  · rintro ⟨hc0, hc1⟩
    have hOpt : LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c ![1, 0] :=
      ⟨box_vertex_feasible zero_le_one le_rfl le_rfl zero_le_one, fun z hz ↦ by
        rcases isIneqPrimalFeasible_box_iff.mp hz with ⟨hz00, hz01, hz10, hz11⟩
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero]
        nlinarith⟩
    refine ⟨hOpt, fun x hx ↦ ?_⟩
    rcases isIneqPrimalFeasible_box_iff.mp hx.isIneqPrimalFeasible with ⟨hx00, hx01, hx10, hx11⟩
    have hle := hx.le_dotProduct hOpt.isIneqPrimalFeasible
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero] at hle
    ext j; fin_cases j <;> simp <;> nlinarith

/-- An objective vector `c` yields a strong CE for the unit-box example if and only if
`c 0 < 0 ∧ 0 < c 1`. -/
theorem isStrongCE_box_iff (c : Fin 2 → ℝ) :
    IsStrongCE boxMutableSpace boxFavoredSet c boxIneqMatrix boxIneqRhs ↔
      c 0 < 0 ∧ 0 < c 1 := by
  rw [isStrongCE_iff]
  constructor
  · rintro ⟨_, hall⟩
    have hc0 : c 0 < 0 := by
      by_contra hnot; push Not at hnot
      let x : Fin 2 → ℝ := ![0, if c 1 < 0 then 1 else 0]
      have hxOpt : LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c x :=
        ⟨box_vertex_feasible le_rfl zero_le_one (by split_ifs <;> linarith)
          (by split_ifs <;> linarith), fun z hz ↦ by
            rcases isIneqPrimalFeasible_box_iff.mp hz with ⟨hz00, hz01, hz10, hz11⟩
            simp only [x, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_zero, zero_add]
            split_ifs <;> nlinarith⟩
      have hxD := mem_boxFavoredSet_iff.mp (hall x hxOpt)
      simp only [x, Matrix.cons_val_zero] at hxD; linarith
    have hc1 : 0 < c 1 := by
      by_contra hnot; push Not at hnot
      have h11Opt : LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c ![1, 1] :=
        ⟨box_vertex_feasible zero_le_one le_rfl zero_le_one le_rfl, fun z hz ↦ by
          rcases isIneqPrimalFeasible_box_iff.mp hz with ⟨hz00, hz01, hz10, hz11⟩
          simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one]
          nlinarith⟩
      have hxD := mem_boxFavoredSet_iff.mp (hall ![1, 1] h11Opt)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hxD; linarith
    exact ⟨hc0, hc1⟩
  · intro hc
    have ⟨_, hUniq⟩ := (isIneqPrimalOptimal_box_unique_e0_iff c).mpr hc
    exact ⟨⟨rfl, rfl⟩, fun x hx ↦ by rw [hUniq x hx, mem_boxFavoredSet_iff]; norm_num⟩

/-- Nonempty-optimal-set strong CE characterization for the unit-box example. -/
theorem isNonemptyStrongCE_box_iff (c : Fin 2 → ℝ) :
    IsNonemptyStrongCE boxMutableSpace boxFavoredSet c boxIneqMatrix boxIneqRhs ↔
      c 0 < 0 ∧ 0 < c 1 := by
  rw [isNonemptyStrongCE_iff, ← isStrongCE_box_iff, isStrongCE_iff]
  exact ⟨fun ⟨hm, _, hall⟩ ↦ ⟨hm, hall⟩, fun ⟨hm, hall⟩ ↦ ⟨hm, exists_box_optimal c, hall⟩⟩

/-- Set-level equality for the strong CE feasible region in the unit-box example. -/
theorem isStrongCE_box_set_eq :
    {c : Fin 2 → ℝ | IsStrongCE boxMutableSpace boxFavoredSet c boxIneqMatrix boxIneqRhs} =
      {c : Fin 2 → ℝ | c 0 < 0 ∧ 0 < c 1} :=
  Set.ext isStrongCE_box_iff

/-- The strong CE feasible region `{c | c 0 < 0 ∧ 0 < c 1}` of the unit-box example is open. -/
theorem isOpen_strongCE_box_set :
    IsOpen {c : Fin 2 → ℝ |
      IsStrongCE boxMutableSpace boxFavoredSet c boxIneqMatrix boxIneqRhs} := by
  rw [isStrongCE_box_set_eq]
  exact (isOpen_lt (continuous_apply 0) continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- Counterexample for the unit-box openness example: for `c = ![1, -1]`, which lies in
`(0, ∞) × (-∞, 0)`, the unique minimizer on `[0, 1]²` is `![0, 1] ∉ boxFavoredSet`, so `c` is not
a strong CE. -/
theorem exists_box_min_neg_x1_counterexample :
    ∃ c : Fin 2 → ℝ, 0 < c 0 ∧ c 1 < 0 ∧
      LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c ![0, 1] ∧
      (∀ x : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c x →
        x = ![0, 1]) ∧
      (![0, 1] : Fin 2 → ℝ) ∉ boxFavoredSet ∧
      ¬ IsStrongCE boxMutableSpace boxFavoredSet c boxIneqMatrix boxIneqRhs := by
  let c : Fin 2 → ℝ := ![1, -1]
  have hOpt : LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs c ![0, 1] :=
    ⟨box_vertex_feasible le_rfl zero_le_one zero_le_one le_rfl, fun z hz ↦ by
      rcases isIneqPrimalFeasible_box_iff.mp hz with ⟨hz00, hz01, hz10, hz11⟩
      simp only [c, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith⟩
  refine ⟨c, by norm_num [c], by norm_num [c], hOpt, fun x hx ↦ ?_,
    by rw [mem_boxFavoredSet_iff]; norm_num, by rw [isStrongCE_box_iff]; norm_num [c]⟩
  rcases isIneqPrimalFeasible_box_iff.mp hx.isIneqPrimalFeasible with ⟨hx00, hx01, hx10, hx11⟩
  have hle := hx.le_dotProduct hOpt.isIneqPrimalFeasible
  simp only [c, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hle
  ext j; fin_cases j <;> simp <;> linarith

end BoxOpennessExample

/-! ### Theorem `thm:SCEP`: Bilinear dualization of strong counterfactual explanations -/

section TheoremSCEP

/-- Polyhedral favored solution space `D = {x ≥ 0 | W *ᵥ x ≤ h}`. -/
def polyFavoredSet {q n : Type*} [Fintype n] (W : Matrix q n ℝ) (h : q → ℝ) : Set (n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ i, (W *ᵥ x) i ≤ h i}

/-- Definitional unfolding of `polyFavoredSet`. -/
theorem polyFavoredSet_def {q n : Type*} [Fintype n] (W : Matrix q n ℝ) (h : q → ℝ) :
    polyFavoredSet W h = {x | (∀ j, 0 ≤ x j) ∧ ∀ i, (W *ᵥ x) i ≤ h i} := (rfl)

@[simp, grind =]
theorem mem_polyFavoredSet_iff {q n : Type*} [Fintype n]
    {W : Matrix q n ℝ} {h : q → ℝ} {x : n → ℝ} :
    x ∈ polyFavoredSet W h ↔ (∀ j, 0 ≤ x j) ∧ ∀ i, (W *ᵥ x) i ≤ h i := (Iff.rfl)

variable {m n q : Type*} [Fintype m] [Fintype n]

/-- **Soundness of `SCEP'` (unconditional)**: every tuple `(c, A, b, Λ, Γ, τ)` feasible for
`scepDualFeasible` certifies `IsStrongCE H (polyFavoredSet W h) c A b`. -/
theorem scepDualFeasible_imp_isStrongCE
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {W : Matrix q n ℝ} {h : q → ℝ}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {Λ : Matrix q m ℝ} {Γ : Matrix q n ℝ} {τ : q → ℝ}
    (hdual : scepDualFeasible H W h c A b Λ Γ τ) :
    IsStrongCE H (polyFavoredSet W h) c A b := by
  rcases scepDualFeasible_iff.mp hdual with ⟨hH, hΛ0, hΓ0, _, hbound, hW, hAΓ⟩
  rw [isStrongCE_iff]
  refine ⟨hH, fun x hxOpt ↦ ⟨hxOpt.isIneqPrimalFeasible.nonneg, fun i ↦ ?_⟩⟩
  obtain ⟨y, hyFeas, hyEq⟩ :=
    LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hxOpt
  have h1 : (W *ᵥ x) i ≤ τ i * (c ⬝ᵥ x) - (Λ i) ⬝ᵥ (A *ᵥ x) := by
    have hsum : (W *ᵥ x) i ≤ ∑ j : n, (Matrix.vecMulVec c τ - Aᵀ * Λᵀ) j i * x j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hW j i) (hxOpt.isIneqPrimalFeasible.nonneg j)
    have hrhs : (∑ j : n, (Matrix.vecMulVec c τ - Aᵀ * Λᵀ) j i * x j) =
        τ i * (c ⬝ᵥ x) - (Λ i) ⬝ᵥ (A *ᵥ x) := by
      have hterm : ∀ j : n, (Matrix.vecMulVec c τ - Aᵀ * Λᵀ) j i * x j =
          τ i * (c j * x j) - ∑ k : m, Λ i k * (A k j * x j) := fun j ↦ by
        simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
          Matrix.transpose_apply, sub_mul, Finset.sum_mul]
        exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    linarith
  have h2 : (Λ i) ⬝ᵥ b ≤ (Λ i) ⬝ᵥ (A *ᵥ x) :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hxOpt.isIneqPrimalFeasible.le_mulVec k) (hΛ0 i k)
  have h3 : τ i * (b ⬝ᵥ y) ≤ (Γ i) ⬝ᵥ (Aᵀ *ᵥ y) := by
    have hnonneg : 0 ≤ (A * Γᵀ - Matrix.vecMulVec b τ)ᵀ i ⬝ᵥ y :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by
        have hk := hAΓ k i
        simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.neg_apply] at hk ⊢
        linarith) (hyFeas.nonneg k)
    have heq : (A * Γᵀ - Matrix.vecMulVec b τ)ᵀ i ⬝ᵥ y =
        (Γ i) ⬝ᵥ (Aᵀ *ᵥ y) - τ i * (b ⬝ᵥ y) := by
      have hterm : ∀ k : m, (A * Γᵀ - Matrix.vecMulVec b τ)ᵀ i k * y k =
          (∑ j : n, Γ i j * (A k j * y k)) - τ i * (b k * y k) := fun k ↦ by
        simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.vecMulVec_apply, sub_mul, Finset.sum_mul]
        exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ by ring) (by ring)
      simp_rw [dotProduct, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    linarith
  have h4 : (Γ i) ⬝ᵥ (Aᵀ *ᵥ y) ≤ (Γ i) ⬝ᵥ c :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hyFeas.le j) (hΓ0 i j)
  have hb_i : -((Λ *ᵥ b) i) + (Γ *ᵥ c) i ≤ h i := hbound i
  simp only [Matrix.mulVec] at hb_i
  have hcx_eq : τ i * (c ⬝ᵥ x) = τ i * (b ⬝ᵥ y) := by rw [hyEq]
  linarith

/-- **Exact equivalence of `SCEP` and `SCEP'` for a fixed parameter triple `(c, A, b)`**:
assuming the LP `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` admits at least one optimal solution, every
optimal solution belongs to `polyFavoredSet W h` if and only if there exist dual multipliers
`(Λ, Γ, τ)` satisfying `scepDualFeasible Set.univ W h c A b Λ Γ τ`. -/
theorem forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible
    {W : Matrix q n ℝ} {h : q → ℝ} {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    (hex : ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x) :
    (∀ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x ∈ polyFavoredSet W h) ↔
      ∃ (Λ : Matrix q m ℝ) (Γ : Matrix q n ℝ) (τ : q → ℝ),
        scepDualFeasible Set.univ W h c A b Λ Γ τ := by
  classical
  refine ⟨fun hall ↦ ?_, fun ⟨Λ, Γ, τ, hdual⟩ ↦
    (isStrongCE_iff.mp (scepDualFeasible_imp_isStrongCE hdual)).2⟩
  let M : Matrix ((n ⊕ m) ⊕ (m ⊕ (n ⊕ Unit))) (n ⊕ m) ℝ := Matrix.of fun r col ↦
    match r, col with
    | .inl (.inl j), .inl j' => if j = j' then (-1 : ℝ) else 0
    | .inl (.inr k), .inr k' => if k = k' then (-1 : ℝ) else 0
    | .inr (.inl k), .inl j' => -A k j'
    | .inr (.inr (.inl j)), .inr k' => A k' j
    | .inr (.inr (.inr ())), .inl j' => c j'
    | .inr (.inr (.inr ())), .inr k' => -b k'
    | _, _ => 0
  let rhs : (n ⊕ m) ⊕ (m ⊕ (n ⊕ Unit)) → ℝ :=
    Sum.elim (Sum.elim 0 0) (Sum.elim (-b) (Sum.elim c 0))
  have hMz : ∀ z : n ⊕ m → ℝ, M *ᵥ z ≤ rhs ↔
      LinearProgramming.IsIneqPrimalFeasible A b (fun j ↦ z (.inl j)) ∧
      LinearProgramming.IsIneqDualFeasible A c (fun k ↦ z (.inr k)) ∧
      c ⬝ᵥ (fun j ↦ z (.inl j)) ≤ b ⬝ᵥ (fun k ↦ z (.inr k)) := fun z ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, LinearProgramming.isIneqDualFeasible_iff]
    constructor
    · intro hle
      refine ⟨⟨fun k ↦ ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, fun k ↦ ?_⟩, ?_⟩
      · have hk := hle (.inr (.inl k))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, zero_mul, Finset.sum_const_zero, add_zero,
          neg_mul, Finset.sum_neg_distrib] at hk ⊢; linarith
      · have hj := hle (.inl (.inl j))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at hj; linarith
      · have hj := hle (.inr (.inr (.inl j)))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inr, Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add] at hj
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hj
      · have hk := hle (.inl (.inr k))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add] at hk
        linarith
      · have h0 := hle (.inr (.inr (.inr ())))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inr, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at h0 ⊢; linarith
    · rintro ⟨⟨hAx, hx0⟩, ⟨hAy, hy0⟩, hgap⟩ r
      rcases r with (j | k) | (k | (j | u))
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]; linarith [hx0 j]
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]
        linarith [hy0 k]
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, zero_mul, Finset.sum_const_zero, add_zero,
          neg_mul, Finset.sum_neg_distrib]
        have hk := hAx k; simp only [Matrix.mulVec, dotProduct] at hk; linarith
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inr, Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add]
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hAy j
      · cases u
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Sum.elim_inr, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib]
        simp only [dotProduct] at hgap; linarith
  have hne : ∃ z : n ⊕ m → ℝ, M *ᵥ z ≤ rhs := by
    obtain ⟨x₀, hx₀Opt⟩ := hex
    obtain ⟨y₀, hy₀Feas, hy₀Eq⟩ :=
      LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hx₀Opt
    exact ⟨Sum.elim x₀ y₀, (hMz (Sum.elim x₀ y₀)).mpr
      ⟨hx₀Opt.isIneqPrimalFeasible, hy₀Feas, hy₀Eq.symm.le⟩⟩
  have hrow : ∀ i : q,
      ∃ (lam : m → ℝ) (gam : n → ℝ) (tau : ℝ),
        (∀ k, 0 ≤ lam k) ∧ (∀ j, 0 ≤ gam j) ∧ 0 ≤ tau ∧
        -(lam ⬝ᵥ b) + gam ⬝ᵥ c ≤ h i ∧
        (∀ j, W i j ≤ c j * tau - (Aᵀ *ᵥ lam) j) ∧
        (∀ k, 0 ≤ -(b k * tau) + (A *ᵥ gam) k) := fun i ↦ by
    let wi : n ⊕ m → ℝ := Sum.elim (W i) 0
    have hvalid : ∀ z : n ⊕ m → ℝ, M *ᵥ z ≤ rhs → wi ⬝ᵥ z ≤ h i := fun z hz ↦ by
      obtain ⟨hxFeas, hyFeas, hgap⟩ := (hMz z).mp hz
      have hxOpt : LinearProgramming.IsIneqPrimalOptimal A b c (fun j ↦ z (.inl j)) :=
        LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq.mpr
          ⟨hxFeas, fun k ↦ z (.inr k), hyFeas,
            le_antisymm hgap (LinearProgramming.ineq_weak_duality hxFeas hyFeas)⟩
      have hwi : wi ⬝ᵥ z = (W *ᵥ fun j ↦ z (.inl j)) i := by
        simp [wi, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hwi]
      exact (mem_polyFavoredSet_iff.mp (hall _ hxOpt)).2 i
    obtain ⟨u, hu0, hMu, hurhs⟩ := (M.farkas_affine hne wi (h i)).mp hvalid
    let lam : m → ℝ := fun k ↦ u (.inr (.inl k))
    let gam : n → ℝ := fun j ↦ u (.inr (.inr (.inl j)))
    let tau : ℝ := u (.inr (.inr (.inr ())))
    refine ⟨lam, gam, tau, fun _ ↦ hu0 _, fun _ ↦ hu0 _, hu0 _, ?_, fun j ↦ ?_, fun k ↦ ?_⟩
    · simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        Pi.neg_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_neg,
        Finset.sum_neg_distrib] at hurhs
      simpa [lam, gam, dotProduct] using hurhs
    · have hj := congrFun hMu (.inl j)
      simp only [M, wi, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        add_zero, Finset.sum_neg_distrib] at hj
      have hAlam : (Aᵀ *ᵥ lam) j = ∑ k : m, A k j * lam k := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hsx : 0 ≤ u (.inl (.inl j)) := hu0 (.inl (.inl j))
      simp only [lam, tau] at hAlam ⊢; linarith
    · have hk := congrFun hMu (.inr k)
      simp only [M, wi, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inr, Pi.zero_apply, ite_mul, neg_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, zero_add] at hk
      have hAgam : (A *ᵥ gam) k = ∑ j : n, A k j * gam j := by simp [Matrix.mulVec, dotProduct]
      have hsy : 0 ≤ u (.inl (.inr k)) := hu0 (.inl (.inr k))
      simp only [gam, tau] at hAgam ⊢; linarith
  choose Λ Γ τ hΛ0 hΓ0 hτ0 hbound hW hAΓ using hrow
  refine ⟨Matrix.of Λ, Matrix.of Γ, τ, scepDualFeasible_iff.mpr
    ⟨Set.mem_univ _, hΛ0, hΓ0, hτ0, fun i ↦ ?_, fun j i ↦ ?_, fun k i ↦ ?_⟩⟩
  · simpa [Matrix.mulVec, dotProduct] using hbound i
  · have hmul : (Aᵀ * (Matrix.of Λ)ᵀ) j i = (Aᵀ *ᵥ Λ i) j := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, hmul]
    exact hW i j
  · have hmul : (A * (Matrix.of Γ)ᵀ) k i = (A *ᵥ Γ i) k := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, hmul]
    exact hAΓ i k

/-- **Objective-value equivalence of `SCEP` and `SCEP'`**: assuming every parameter triple
`(c, A, b) ∈ H` admits at least one optimal LP solution, the infimal objective values of `SCEP`
and its bilinear dualization `SCEP'` coincide for every objective function `δ`. -/
theorem scep_sInf_eq_scepDual_sInf
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {W : Matrix q n ℝ} {h : q → ℝ}
    (hex : ∀ c A b, (c, A, b) ∈ H →
      ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x)
    (δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ) :
    sInf {v : ℝ | ∃ c A b, IsStrongCE H (polyFavoredSet W h) c A b ∧ v = δ (c, A, b)} =
      sInf {v : ℝ | ∃ c A b Λ Γ τ,
        scepDualFeasible H W h c A b Λ Γ τ ∧ v = δ (c, A, b)} := by
  congr 1; ext v
  constructor
  · rintro ⟨c, A, b, hstrong, rfl⟩
    obtain ⟨hH, hall⟩ := isStrongCE_iff.mp hstrong
    obtain ⟨Λ, Γ, τ, hdual⟩ :=
      (forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible (hex c A b hH)).mp hall
    exact ⟨c, A, b, Λ, Γ, τ, scepDualFeasible_iff.mpr ⟨hH, (scepDualFeasible_iff.mp hdual).2⟩, rfl⟩
  · rintro ⟨c, A, b, Λ, Γ, τ, hdual, rfl⟩
    exact ⟨c, A, b, scepDualFeasible_imp_isStrongCE hdual, rfl⟩

/-- Nontrivial `Fin 2` non-vacuity witness for `scepDualFeasible` on the unit-box LP with
`c = ![-1, 1]` and polyhedral favored region `boxFavoredSet`. -/
theorem exists_scepDualFeasible_fin2 :
    ∃ (W : Matrix (Fin 3) (Fin 2) ℝ) (h : Fin 3 → ℝ)
      (Λ : Matrix (Fin 3) (Fin 2) ℝ) (Γ : Matrix (Fin 3) (Fin 2) ℝ) (τ : Fin 3 → ℝ),
      polyFavoredSet W h = boxFavoredSet ∧
        scepDualFeasible boxMutableSpace W h ![-1, 1] boxIneqMatrix boxIneqRhs Λ Γ τ := by
  let W : Matrix (Fin 3) (Fin 2) ℝ := ![![-1, 0], ![1, 0], ![0, 1]]
  let h : Fin 3 → ℝ := ![-(1 / 2 : ℝ), 1, (1 / 2 : ℝ)]
  have hpoly : polyFavoredSet W h = boxFavoredSet := by
    ext x; rw [mem_polyFavoredSet_iff, mem_boxFavoredSet_iff]
    constructor
    · rintro ⟨hx0, hWx⟩
      have h0 := hWx 0; have h1 := hWx 1; have h2 := hWx 2
      simp [W, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
      exact ⟨by linarith, by linarith, hx0 1, by linarith⟩
    · rintro ⟨hx0l, hx0u, hx1l, hx1u⟩
      refine ⟨fun j ↦ by fin_cases j <;> simp <;> linarith, fun i ↦ ?_⟩
      fin_cases i <;> simp [W, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have hstrong := (isStrongCE_box_iff ![-1, 1]).mpr (by norm_num)
  have hex := exists_box_optimal ![-1, 1]
  have hall : ∀ x, LinearProgramming.IsIneqPrimalOptimal boxIneqMatrix boxIneqRhs ![-1, 1] x →
      x ∈ polyFavoredSet W h := by
    rw [hpoly]; exact (isStrongCE_iff.mp hstrong).2
  obtain ⟨Λ, Γ, τ, hdual⟩ :=
    (forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible hex).mp hall
  exact ⟨W, h, Λ, Γ, τ, hpoly,
    scepDualFeasible_iff.mpr ⟨⟨rfl, rfl⟩, (scepDualFeasible_iff.mp hdual).2⟩⟩

/-- Counterexample showing that without optimal-solution existence, even on a compact convex
interval mutable space `H` containing a feasible optimal present problem `(cHat, AHat, bHat)`
with `xHat ∉ D` and `0 < cHat ⬝ᵥ xHat`, an infeasible `(c, A, b) ∈ H` satisfies `IsStrongCE`
vacuously while failing `scepDualFeasible`, yielding strictly different `SCEP` and `SCEP'`
infimal objective values (`1/5 ≠ 3/10`). -/
theorem exists_isStrongCE_not_exists_scepDualFeasible :
    ∃ (H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)))
      (W : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ)
      (cHat xHat : Fin 1 → ℝ) (AHat : Matrix (Fin 1) (Fin 1) ℝ) (bHat : Fin 1 → ℝ)
      (c : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ)
      (δ : ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)) → ℝ),
      Convex ℝ H ∧ IsCompact H ∧ (cHat, AHat, bHat) ∈ H ∧
        LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat ∧
        xHat ∉ polyFavoredSet W h ∧ 0 < cHat ⬝ᵥ xHat ∧
        IsStrongCE H (polyFavoredSet W h) c A b ∧
        (¬ ∃ (Λ : Matrix (Fin 2) (Fin 1) ℝ) (Γ : Matrix (Fin 2) (Fin 1) ℝ) (τ : Fin 2 → ℝ),
          scepDualFeasible H W h c A b Λ Γ τ) ∧
        sInf {v : ℝ | ∃ c' A' b', IsStrongCE H (polyFavoredSet W h) c' A' b' ∧
          v = δ (c', A', b')} ≠
        sInf {v : ℝ | ∃ c' A' b' Λ Γ τ, scepDualFeasible H W h c' A' b' Λ Γ τ ∧
          v = δ (c', A', b')} := by
  let cHat : Fin 1 → ℝ := fun _ ↦ 1
  let bHat : Fin 1 → ℝ := fun _ ↦ 1
  let mkA : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun a ↦ Matrix.of fun _ _ ↦ a
  let mkP : ℝ → (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ) :=
    fun a ↦ (cHat, mkA a, bHat)
  let AHat : Matrix (Fin 1) (Fin 1) ℝ := mkA (1 / 5)
  let xHat : Fin 1 → ℝ := fun _ ↦ 5
  let H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)) :=
    mkP '' Set.Icc (0 : ℝ) 1
  let W : Matrix (Fin 2) (Fin 1) ℝ := ![![-1], ![1]]
  let h : Fin 2 → ℝ := ![-1, 2]
  let δ : ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)) → ℝ :=
    fun p ↦ |p.2.1 0 0 - (1 / 5 : ℝ)|
  have hH_conv : Convex ℝ H := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨t₁ * a₁ + t₂ * a₂, convex_Icc (0 : ℝ) 1 ha₁ ha₂ ht₁ ht₂ hsum, ?_⟩
    ext i j
    · simp only [mkP, cHat, Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one]; linarith
    · simp [mkP, mkA]
    · simp only [mkP, bHat, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one]; linarith
  have hH_comp : IsCompact H := by
    have hcont : Continuous mkP :=
      continuous_const.prodMk
        ((continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id).prodMk continuous_const)
    exact isCompact_Icc.image hcont
  have hopt_pos : ∀ {a : ℝ}, 0 < a →
      LinearProgramming.IsIneqPrimalOptimal (mkA a) bHat cHat (fun _ ↦ a⁻¹) ∧
      ∀ x : Fin 1 → ℝ, LinearProgramming.IsIneqPrimalOptimal (mkA a) bHat cHat x →
        x 0 = a⁻¹ := fun {a} ha ↦ by
    have hfeas : LinearProgramming.IsIneqPrimalFeasible (mkA a) bHat (fun _ ↦ a⁻¹) := by
      refine ⟨fun i ↦ ?_, fun _ ↦ inv_nonneg.mpr ha.le⟩
      fin_cases i
      simp [mkA, bHat, Matrix.mulVec, dotProduct, mul_inv_cancel₀ ha.ne']
    have hopt : LinearProgramming.IsIneqPrimalOptimal (mkA a) bHat cHat (fun _ ↦ a⁻¹) :=
      ⟨hfeas, fun x hx ↦ by
        have h0 := hx.le_mulVec 0
        simp only [mkA, bHat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one] at h0
        simp only [cHat, dotProduct, Fin.sum_univ_one, one_mul]
        have hmul := mul_le_mul_of_nonneg_left h0 (inv_pos.mpr ha).le
        rw [mul_one, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hmul; exact hmul⟩
    refine ⟨hopt, fun x hx ↦ ?_⟩
    have h0 := hx.isIneqPrimalFeasible.le_mulVec 0
    simp only [mkA, bHat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one] at h0
    have hle := hx.le_dotProduct hfeas
    simp only [cHat, dotProduct, Fin.sum_univ_one, one_mul] at hle
    have hge : a⁻¹ ≤ x 0 := by
      have hmul := mul_le_mul_of_nonneg_left h0 (inv_pos.mpr ha).le
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hmul; exact hmul
    linarith
  have hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat := by
    have hEq : (fun _ : Fin 1 ↦ ((1 / 5 : ℝ)⁻¹)) = xHat := by ext; norm_num [xHat]
    have h1 := (hopt_pos (by norm_num : (0 : ℝ) < 1 / 5)).1
    rwa [hEq] at h1
  have hno0 : ∀ x : Fin 1 → ℝ, ¬ LinearProgramming.IsIneqPrimalOptimal (mkA 0) bHat cHat x :=
    fun x hx ↦ by
      have h0 := hx.isIneqPrimalFeasible.le_mulVec 0
      simp only [mkA, bHat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
        zero_mul] at h0
      linarith
  have hnot_dual0 : ¬ ∃ (Λ : Matrix (Fin 2) (Fin 1) ℝ) (Γ : Matrix (Fin 2) (Fin 1) ℝ)
      (τ : Fin 2 → ℝ), scepDualFeasible H W h cHat (mkA 0) bHat Λ Γ τ := by
    rintro ⟨Λ, Γ, τ, hdual⟩
    rcases scepDualFeasible_iff.mp hdual with ⟨_, _, _, _, _, hW, hAΓ⟩
    have h1 : (1 : ℝ) ≤ τ 1 := by
      have hW1 := hW 0 1; rw [Matrix.transpose_apply] at hW1
      simpa [W, cHat, mkA, Matrix.vecMulVec_apply, Matrix.mul_apply] using hW1
    have h2 : 0 ≤ -τ 1 := by
      simpa [bHat, mkA, Matrix.vecMulVec_apply, Matrix.mul_apply] using hAΓ 0 1
    linarith
  have hpoly_iff : ∀ x : Fin 1 → ℝ, x ∈ polyFavoredSet W h ↔ 1 ≤ x 0 ∧ x 0 ≤ 2 := fun x ↦ by
    rw [mem_polyFavoredSet_iff]; constructor
    · rintro ⟨_, hWx⟩
      have h0 := hWx 0; have h1 := hWx 1
      simp [W, h, Matrix.mulVec, dotProduct] at h0 h1; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun j ↦ by fin_cases j; simp; linarith, fun i ↦ ?_⟩
      fin_cases i <;> simp [W, h, Matrix.mulVec, dotProduct] <;> linarith
  have hscep_le : sInf {v : ℝ | ∃ c' A' b', IsStrongCE H (polyFavoredSet W h) c' A' b' ∧
      v = δ (c', A', b')} ≤ 1 / 5 := by
    refine csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact abs_nonneg _⟩ ?_
    refine ⟨cHat, mkA 0, bHat, isStrongCE_iff.mpr ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
      fun x hx ↦ absurd hx (hno0 x)⟩, ?_⟩
    norm_num [δ, mkA]
  have hdual_ge : (3 / 10 : ℝ) ≤
      sInf {v : ℝ | ∃ c' A' b' Λ Γ τ, scepDualFeasible H W h c' A' b' Λ Γ τ ∧
        v = δ (c', A', b')} := by
    have hne : {v : ℝ | ∃ c' A' b' Λ Γ τ, scepDualFeasible H W h c' A' b' Λ Γ τ ∧
        v = δ (c', A', b')}.Nonempty := by
      have hstrong_half : ∀ x, LinearProgramming.IsIneqPrimalOptimal (mkA (1 / 2)) bHat cHat x →
          x ∈ polyFavoredSet W h := fun x hx ↦ by
        rw [hpoly_iff, (hopt_pos (by norm_num : (0 : ℝ) < 1 / 2)).2 x hx]; norm_num
      obtain ⟨Λ, Γ, τ, hdual⟩ := (forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible
        ⟨_, (hopt_pos (by norm_num : (0 : ℝ) < 1 / 2)).1⟩).mp hstrong_half
      exact ⟨δ (mkP (1 / 2)), cHat, mkA (1 / 2), bHat, Λ, Γ, τ,
        scepDualFeasible_iff.mpr ⟨⟨1 / 2, by norm_num, rfl⟩, (scepDualFeasible_iff.mp hdual).2⟩,
        rfl⟩
    refine le_csInf hne ?_
    rintro v ⟨c', A', b', Λ, Γ, τ, hdual, rfl⟩
    obtain ⟨hH, hall⟩ := isStrongCE_iff.mp (scepDualFeasible_imp_isStrongCE hdual)
    rcases hH with ⟨a, ⟨ha0, ha1⟩, hpEq⟩
    rcases Prod.mk.inj hpEq with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    rcases ha0.eq_or_lt with rfl | hapos
    · exact absurd ⟨Λ, Γ, τ, hdual⟩ hnot_dual0
    · have hmem := (hpoly_iff _).mp (hall _ (hopt_pos hapos).1)
      have ha_ge : (1 / 2 : ℝ) ≤ a := by
        have hmul := mul_le_mul_of_nonneg_left hmem.2 hapos.le
        rw [mul_inv_cancel₀ hapos.ne'] at hmul; linarith
      have hsub : (3 / 10 : ℝ) ≤ a - 1 / 5 := by linarith
      change (3 / 10 : ℝ) ≤ |a - 1 / 5|
      rw [abs_of_nonneg (by linarith)]
      exact hsub
  refine ⟨H, W, h, cHat, xHat, AHat, bHat, cHat, mkA 0, bHat, δ, hH_conv, hH_comp,
    ⟨1 / 5, by norm_num, rfl⟩, hxHatOpt, by rw [hpoly_iff]; norm_num [xHat],
    by norm_num [cHat, xHat, dotProduct],
    isStrongCE_iff.mpr ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, fun x hx ↦ absurd hx (hno0 x)⟩,
    hnot_dual0, by linarith⟩

/-- Counterexample showing that without optimal-solution existence, even on a compact convex
interval mutable space `H` containing a feasible optimal present problem `(cHat, AHat, bHat)`
with `xHat ∉ D` and `0 < cHat ⬝ᵥ xHat`, an infeasible `(c, A, b) ∈ H` can still satisfy
`scepDualFeasible` while `IsNonemptyStrongCE` is empty across all of `H` (making `SCEP'`
feasible while nonempty-optimal-set `SCEP` is infeasible across `H`). -/
theorem exists_scepDualFeasible_not_isNonemptyStrongCE :
    ∃ (H : Set ((Fin 1 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ × (Fin 2 → ℝ)))
      (W : Matrix (Fin 1) (Fin 1) ℝ) (h : Fin 1 → ℝ)
      (cHat xHat : Fin 1 → ℝ) (AHat : Matrix (Fin 2) (Fin 1) ℝ) (bHat : Fin 2 → ℝ)
      (c : Fin 1 → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (Λ : Matrix (Fin 1) (Fin 2) ℝ) (Γ : Matrix (Fin 1) (Fin 1) ℝ) (τ : Fin 1 → ℝ),
      Convex ℝ H ∧ IsCompact H ∧ (cHat, AHat, bHat) ∈ H ∧
        LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat ∧
        xHat ∉ polyFavoredSet W h ∧ 0 < cHat ⬝ᵥ xHat ∧
        scepDualFeasible H W h c A b Λ Γ τ ∧
        (∀ c' A' b', ¬ IsNonemptyStrongCE H (polyFavoredSet W h) c' A' b') := by
  let cHat : Fin 1 → ℝ := fun _ ↦ 1
  let AHat : Matrix (Fin 2) (Fin 1) ℝ := ![![-1], ![1]]
  let mkB : ℝ → Fin 2 → ℝ := fun r ↦ ![-1, r]
  let mkP : ℝ → (Fin 1 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ × (Fin 2 → ℝ) :=
    fun r ↦ (cHat, AHat, mkB r)
  let bHat : Fin 2 → ℝ := mkB (1 / 2)
  let xHat : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let H : Set ((Fin 1 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ × (Fin 2 → ℝ)) :=
    mkP '' Set.Icc (1 / 2 : ℝ) 2
  let W : Matrix (Fin 1) (Fin 1) ℝ := ![![-1]]
  let h : Fin 1 → ℝ := ![-2]
  let Λ : Matrix (Fin 1) (Fin 2) ℝ := ![![0, 1]]
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let τ : Fin 1 → ℝ := 0
  have hH_conv : Convex ℝ H := by
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨t₁ * r₁ + t₂ * r₂, convex_Icc (1 / 2 : ℝ) 2 hr₁ hr₂ ht₁ ht₂ hsum, ?_⟩
    ext i j
    · simp only [mkP, cHat, Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one]; linarith
    · simp only [mkP, Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, ← add_smul, hsum,
        one_smul]
    · fin_cases i <;> simp [mkP, mkB]; linarith
  have hH_comp : IsCompact H := by
    have hcont : Continuous mkP :=
      continuous_const.prodMk (continuous_const.prodMk
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))
    exact isCompact_Icc.image hcont
  have hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat := by
    refine ⟨⟨fun i ↦ ?_, fun _ ↦ by norm_num [xHat]⟩, fun x hx ↦ ?_⟩
    · fin_cases i <;> simp [AHat, bHat, mkB, xHat, Matrix.mulVec, dotProduct]; norm_num
    · have h1 := hx.le_mulVec 1
      simp only [AHat, bHat, mkB, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_mul] at h1
      simpa [cHat, xHat, dotProduct] using h1
  refine ⟨H, W, h, cHat, xHat, AHat, bHat, cHat, AHat, mkB 2, Λ, Γ, τ, hH_conv, hH_comp,
    ⟨1 / 2, by norm_num, rfl⟩, hxHatOpt,
    by rw [mem_polyFavoredSet_iff]; rintro ⟨_, hWx⟩; have h0 := hWx 0;
       simp [W, h, xHat, Matrix.mulVec, dotProduct] at h0; linarith,
    by norm_num [cHat, xHat, dotProduct], scepDualFeasible_iff.mpr ?_, ?_⟩
  · refine ⟨⟨2, by norm_num, rfl⟩, fun i k ↦ by fin_cases i; fin_cases k <;> norm_num [Λ],
      fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun i ↦ by fin_cases i; simp [Λ, Γ, mkB, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun j i ↦ by
        fin_cases j; fin_cases i
        rw [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
        change W 0 0 ≤ cHat 0 * τ 0 - (AHat 0 0 * Λ 0 0 + AHat 1 0 * Λ 0 1)
        simp [W, AHat, Λ, τ],
      fun k i ↦ by
        rw [Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply]; simp [Γ, τ]⟩
  · intro c' A' b' hstrong
    rcases isNonemptyStrongCE_iff.mp hstrong with ⟨⟨r, _, hpEq⟩, ⟨x, hxOpt⟩, hall⟩
    rcases Prod.mk.inj hpEq with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    have h0 := hxOpt.isIneqPrimalFeasible.le_mulVec 0
    simp only [AHat, mkB, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
      neg_mul, one_mul] at h0
    have hD := (mem_polyFavoredSet_iff.mp (hall x hxOpt)).2 0
    simp only [W, h, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
      neg_mul, one_mul] at hD
    linarith

end TheoremSCEP

/-! ### Example `ex:feasible_region_non-convex_strongCE`: Non-convexity and disconnectedness -/

section L1StrongCEExample

private lemma interior_abs_le_sign_mul (s : ℝ) (hs : s = 1 ∨ s = -1) :
    interior {c : Fin 2 → ℝ | |c 0| ≤ s * c 1} = {c : Fin 2 → ℝ | |c 0| < s * c 1} := by
  apply subset_antisymm
  · intro c hc
    rw [mem_interior_iff_mem_nhds] at hc
    have hcont : Continuous fun t : ℝ ↦ (c - ![0, s * t] : Fin 2 → ℝ) :=
      continuous_const.sub (continuous_pi fun j ↦ by fin_cases j <;> fun_prop)
    have h0 : (c - ![0, s * 0] : Fin 2 → ℝ) = c := by ext j; fin_cases j <;> simp
    have hnhds : Filter.Tendsto (fun t : ℝ ↦ (c - ![0, s * t] : Fin 2 → ℝ)) (nhds 0) (nhds c) := by
      have ht : ContinuousAt (fun t : ℝ ↦ (c - ![0, s * t] : Fin 2 → ℝ)) 0 := hcont.continuousAt
      rw [ContinuousAt, h0] at ht; exact ht
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hnhds.eventually hc)
    have hmem : c - ![0, s * (ε / 2)] ∈ {c : Fin 2 → ℝ | |c 0| ≤ s * c 1} :=
      hball (by simp only [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith)
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero] at hmem
    change |c 0| < s * c 1
    rcases hs with rfl | rfl <;> linarith
  · exact interior_maximal (fun c hc ↦ show |c 0| ≤ s * c 1 from le_of_lt hc)
      (isOpen_lt (continuous_abs.comp (continuous_apply 0))
        (continuous_const.mul (continuous_apply 1)))

/-- Interior characterization of `l1Cone3`: `|c 0| < c 1`. -/
theorem interior_l1Cone3_eq : interior l1Cone3 = {c : Fin 2 → ℝ | |c 0| < c 1} := by
  have heq : l1Cone3 = {c : Fin 2 → ℝ | |c 0| ≤ 1 * c 1} := by
    ext c; rw [mem_l1Cone3_iff]; simp
  simpa [heq] using interior_abs_le_sign_mul 1 (Or.inl rfl)

/-- Interior characterization of `l1Cone4`: `|c 0| < -c 1`. -/
theorem interior_l1Cone4_eq : interior l1Cone4 = {c : Fin 2 → ℝ | |c 0| < -c 1} := by
  have heq : l1Cone4 = {c : Fin 2 → ℝ | |c 0| ≤ (-1) * c 1} := by
    ext c; rw [mem_l1Cone4_iff]; simp
  simpa [heq] using interior_abs_le_sign_mul (-1) (Or.inr rfl)

/-- Predicate stating that `x` maximizes `c ⬝ᵥ ·` over `l1Polytope`. -/
def IsStrongL1Max (c x : Fin 2 → ℝ) : Prop :=
  x ∈ l1Polytope ∧ ∀ z ∈ l1Polytope, c ⬝ᵥ z ≤ c ⬝ᵥ x

/-- Definitional unfolding of `IsStrongL1Max`. -/
theorem isStrongL1Max_def (c x : Fin 2 → ℝ) :
    IsStrongL1Max c x = (x ∈ l1Polytope ∧ ∀ z ∈ l1Polytope, c ⬝ᵥ z ≤ c ⬝ᵥ x) := (rfl)

@[simp, grind =]
theorem isStrongL1Max_iff {c x : Fin 2 → ℝ} :
    IsStrongL1Max c x ↔ x ∈ l1Polytope ∧ ∀ z ∈ l1Polytope, c ⬝ᵥ z ≤ c ⬝ᵥ x := (Iff.rfl)

private lemma l1_dotProduct_le_max_abs (c z : Fin 2 → ℝ) (hz : z ∈ l1Polytope) :
    c ⬝ᵥ z ≤ max |c 0| |c 1| := by
  rw [mem_l1Polytope_iff] at hz
  have h0 : c 0 * z 0 ≤ |c 0| * |z 0| := by rw [← abs_mul]; exact le_abs_self _
  have h1 : c 1 * z 1 ≤ |c 1| * |z 1| := by rw [← abs_mul]; exact le_abs_self _
  have hmul0 : |c 0| * |z 0| ≤ max |c 0| |c 1| * |z 0| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hmul1 : |c 1| * |z 1| ≤ max |c 0| |c 1| * |z 1| :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hmax0 : 0 ≤ max |c 0| |c 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]; nlinarith

private lemma exists_isStrongL1Max (c : Fin 2 → ℝ) : ∃ x, IsStrongL1Max c x := by
  rcases le_or_gt |c 0| |c 1| with hle | hlt
  · rcases le_total 0 (c 1) with hc1 | hc1
    · refine ⟨![0, 1], by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ ?_⟩
      have hb := l1_dotProduct_le_max_abs c z hz
      rw [max_eq_right hle, abs_of_nonneg hc1] at hb; simpa [dotProduct, Fin.sum_univ_two] using hb
    · refine ⟨![0, -1], by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ ?_⟩
      have hb := l1_dotProduct_le_max_abs c z hz
      rw [max_eq_right hle, abs_of_nonpos hc1] at hb; simpa [dotProduct, Fin.sum_univ_two] using hb
  · rcases le_total 0 (c 0) with hc0 | hc0
    · refine ⟨![1, 0], by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ ?_⟩
      have hb := l1_dotProduct_le_max_abs c z hz
      rw [max_eq_left hlt.le, abs_of_nonneg hc0] at hb
      simpa [dotProduct, Fin.sum_univ_two] using hb
    · refine ⟨![-1, 0], by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ ?_⟩
      have hb := l1_dotProduct_le_max_abs c z hz
      rw [max_eq_left hlt.le, abs_of_nonpos hc0] at hb
      simpa [dotProduct, Fin.sum_univ_two] using hb

/-- The set of objective vectors `c` whose maximizers on `l1Polytope` are nonempty and all lie in
`l1Favored` equals `interior l1Cone3 ∪ interior l1Cone4`. -/
theorem l1_strongCE_set_eq_interior_union :
    {c : Fin 2 → ℝ | (∃ x, IsStrongL1Max c x) ∧ ∀ x, IsStrongL1Max c x → x ∈ l1Favored} =
      interior l1Cone3 ∪ interior l1Cone4 := by
  rw [interior_l1Cone3_eq, interior_l1Cone4_eq]
  ext c; simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨_, hall⟩; by_contra hnot; push Not at hnot; rcases hnot with ⟨h3, h4⟩
    have hmax : max |c 0| |c 1| = |c 0| := max_eq_left (abs_le.mpr ⟨by linarith, h3⟩)
    by_cases hc0 : 0 ≤ c 0
    · have hopt : IsStrongL1Max c ![1, 0] := ⟨by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ by
        have hb := l1_dotProduct_le_max_abs c z hz
        rw [hmax, abs_of_nonneg hc0] at hb; simpa [dotProduct, Fin.sum_univ_two] using hb⟩
      have hD := mem_l1Favored_iff.mp (hall ![1, 0] hopt); norm_num at hD
    · push Not at hc0
      have hopt : IsStrongL1Max c ![-1, 0] := ⟨by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ by
        have hb := l1_dotProduct_le_max_abs c z hz
        rw [hmax, abs_of_neg hc0] at hb; simpa [dotProduct, Fin.sum_univ_two] using hb⟩
      have hD := mem_l1Favored_iff.mp (hall ![-1, 0] hopt); norm_num at hD
  · rintro (h3 | h4)
    · have hc1 : 0 < c 1 := lt_of_le_of_lt (abs_nonneg _) h3
      have hopt : IsStrongL1Max c ![0, 1] := ⟨by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ by
        have hb := l1_dotProduct_le_max_abs c z hz
        rw [show max |c 0| |c 1| = c 1 by rw [abs_of_pos hc1, max_eq_right h3.le]] at hb
        simpa [dotProduct, Fin.sum_univ_two] using hb⟩
      refine ⟨⟨![0, 1], hopt⟩, fun x hx ↦ ?_⟩
      have hx_mem := mem_l1Polytope_iff.mp hx.1
      have hle := hx.2 ![0, 1] hopt.1
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, mul_one, zero_add] at hle
      have h0 : c 0 * x 0 ≤ |c 0| * |x 0| := by rw [← abs_mul]; exact le_abs_self _
      have h1 : c 1 * x 1 ≤ c 1 * |x 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hc1.le
      have hx0 : x 0 = 0 := by
        by_contra hne
        have := mul_lt_mul_of_pos_right h3 (abs_pos.mpr hne); nlinarith
      rw [mem_l1Favored_iff, hx0]; norm_num
    · have hc1 : c 1 < 0 := by linarith [abs_nonneg (c 0)]
      have hopt : IsStrongL1Max c ![0, -1] := ⟨by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ by
        have hb := l1_dotProduct_le_max_abs c z hz
        rw [show max |c 0| |c 1| = -c 1 by rw [abs_of_neg hc1, max_eq_right h4.le]] at hb
        simpa [dotProduct, Fin.sum_univ_two] using hb⟩
      refine ⟨⟨![0, -1], hopt⟩, fun x hx ↦ ?_⟩
      have hx_mem := mem_l1Polytope_iff.mp hx.1
      have hle := hx.2 ![0, -1] hopt.1
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, mul_neg, mul_one, zero_add] at hle
      have h0 : c 0 * x 0 ≤ |c 0| * |x 0| := by rw [← abs_mul]; exact le_abs_self _
      have h1 : c 1 * x 1 ≤ (-c 1) * |x 1| := by nlinarith [neg_le_abs (x 1)]
      have hx0 : x 0 = 0 := by
        by_contra hne
        have := mul_lt_mul_of_pos_right h4 (abs_pos.mpr hne); nlinarith
      rw [mem_l1Favored_iff, hx0]; norm_num

/-- Equivalence between `IsNonemptyStrongCE` on the shifted inequality-form `ℓ₁`-ball LP (with
mutable cost space `l1ShiftedH` and minimization objective `-c`) and
`interior l1Cone3 ∪ interior l1Cone4`. -/
theorem l1Shifted_nonemptyStrongCE_set_eq_interior_union :
    {c : Fin 2 → ℝ | IsNonemptyStrongCE l1ShiftedH l1ShiftedD (-c) l1ShiftedA l1ShiftedB} =
      interior l1Cone3 ∪ interior l1Cone4 := by
  rw [← l1_strongCE_set_eq_interior_union]
  ext c; simp only [Set.mem_ofPred_eq, isNonemptyStrongCE_iff]
  constructor
  · rintro ⟨_, ⟨y, hy⟩, hall⟩
    refine ⟨⟨y - ![(1 : ℝ), 1], isStrongL1Max_iff.mpr (l1Shifted_optimal_iff.mp hy)⟩,
      fun x hx ↦ ?_⟩
    have hmem := mem_l1ShiftedD_iff.mp (hall (x + ![(1 : ℝ), 1])
      (l1Shifted_optimal_iff.mpr (by rw [add_sub_cancel_right]; exact isStrongL1Max_iff.mp hx)))
    rw [mem_l1Favored_iff]; simp only [Pi.add_apply, Matrix.cons_val_zero] at hmem
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨⟨x, hx⟩, hall⟩
    refine ⟨mem_l1ShiftedH_iff.mpr ⟨c, rfl⟩,
      ⟨x + ![(1 : ℝ), 1],
        l1Shifted_optimal_iff.mpr (by rw [add_sub_cancel_right]; exact isStrongL1Max_iff.mp hx)⟩,
      fun y hy ↦ ?_⟩
    have hmem := mem_l1Favored_iff.mp
      (hall (y - ![(1 : ℝ), 1]) (isStrongL1Max_iff.mpr (l1Shifted_optimal_iff.mp hy)))
    rw [mem_l1ShiftedD_iff]; simp only [Pi.sub_apply, Matrix.cons_val_zero] at hmem
    exact ⟨by linarith, by linarith⟩

/-- Equivalence between literal `IsStrongCE` on the shifted inequality-form `ℓ₁`-ball LP (with
mutable cost space `l1ShiftedH`) and `interior l1Cone3 ∪ interior l1Cone4`. -/
theorem l1Shifted_strongCE_set_eq_interior_union :
    {c : Fin 2 → ℝ | IsStrongCE l1ShiftedH l1ShiftedD (-c) l1ShiftedA l1ShiftedB} =
      interior l1Cone3 ∪ interior l1Cone4 := by
  rw [← l1Shifted_nonemptyStrongCE_set_eq_interior_union]
  ext c; simp only [Set.mem_ofPred_eq, isStrongCE_iff, isNonemptyStrongCE_iff]
  refine ⟨fun ⟨hH, hall⟩ ↦ ?_, fun ⟨hH, _, hall⟩ ↦ ⟨hH, hall⟩⟩
  obtain ⟨x, hx⟩ := exists_isStrongL1Max c
  exact ⟨hH, ⟨x + ![(1 : ℝ), 1],
    l1Shifted_optimal_iff.mpr (by rw [add_sub_cancel_right]; exact isStrongL1Max_iff.mp hx)⟩, hall⟩

/-- Explicit boundary refutation on the `ℓ₁` unit ball: for `c = ![1, 1]`, the vertex `![1, 0]`
is optimal and lies outside `l1Favored`, so `![1, 1]` is not a strong CE direction. -/
theorem not_l1_strongCE_one_one :
    IsStrongL1Max ![1, 1] ![1, 0] ∧ (![1, 0] : Fin 2 → ℝ) ∉ l1Favored ∧
      (![1, 1] : Fin 2 → ℝ) ∉ interior l1Cone3 ∪ interior l1Cone4 := by
  refine ⟨⟨by rw [mem_l1Polytope_iff]; norm_num, fun z hz ↦ ?_⟩,
    by rw [mem_l1Favored_iff]; norm_num,
    by rw [interior_l1Cone3_eq, interior_l1Cone4_eq]; simp⟩
  have hb := l1_dotProduct_le_max_abs ![1, 1] z hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, max_self] at hb
  simpa [dotProduct, Fin.sum_univ_two] using hb

/-- `interior l1Cone3 ∪ interior l1Cone4` is non-convex (midpoint `0` of `![0, 1]` and
`![0, -1]` lies outside the set). -/
theorem not_convex_l1_strongCE_set :
    ¬ Convex ℝ (interior l1Cone3 ∪ interior l1Cone4) := by
  rw [interior_l1Cone3_eq, interior_l1Cone4_eq]
  intro hconv
  have hp : (![0, 1] : Fin 2 → ℝ) ∈
      {c : Fin 2 → ℝ | |c 0| < c 1} ∪ {c : Fin 2 → ℝ | |c 0| < -c 1} := Or.inl (by norm_num)
  have hm : (![0, -1] : Fin 2 → ℝ) ∈
      {c : Fin 2 → ℝ | |c 0| < c 1} ∪ {c : Fin 2 → ℝ | |c 0| < -c 1} := Or.inr (by norm_num)
  rcases hconv hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) with h3 | h4
  · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h3; norm_num at h3
  · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h4; norm_num at h4

/-- `interior l1Cone3 ∪ interior l1Cone4` is disconnected, separated by the disjoint
open half-spaces `{c | 0 < c 1}` and `{c | c 1 < 0}`. -/
theorem not_isConnected_l1_strongCE_set :
    ¬ IsConnected (interior l1Cone3 ∪ interior l1Cone4) := by
  rw [interior_l1Cone3_eq, interior_l1Cone4_eq]
  intro hconn
  let U : Set (Fin 2 → ℝ) := {c | 0 < c 1}
  let V : Set (Fin 2 → ℝ) := {c | c 1 < 0}
  have hsub : {c : Fin 2 → ℝ | |c 0| < c 1} ∪ {c : Fin 2 → ℝ | |c 0| < -c 1} ⊆ U ∪ V := by
    rintro c (h3 | h4)
    · exact Or.inl (show 0 < c 1 from lt_of_le_of_lt (abs_nonneg _) h3)
    · exact Or.inr (show c 1 < 0 by have h4' : |c 0| < -c 1 := h4; linarith [abs_nonneg (c 0)])
  obtain ⟨c, _, hcU, hcV⟩ := hconn.isPreconnected U V
    (isOpen_lt continuous_const (continuous_apply 1))
    (isOpen_lt (continuous_apply 1) continuous_const) hsub
    ⟨![0, 1], Or.inl (by norm_num), by norm_num [U]⟩
    ⟨![0, -1], Or.inr (by norm_num), by norm_num [V]⟩
  exact lt_asymm (show 0 < c 1 from hcU) (show c 1 < 0 from hcV)

end L1StrongCEExample

/-! ### Feasibility tests for strong counterfactual explanations -/

section StrongCETests

variable {m n q : Type*} [Fintype n]

/-- Preliminary refutation test for strong CEs: if solving the LP yields an optimal solution
`x ∉ D`, then `(c, A, b)` is not a strong CE. -/
theorem not_isStrongCE_of_optimal_notMem
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hxOpt : LinearProgramming.IsIneqPrimalOptimal A b c x) (hxNotD : x ∉ D) :
    ¬ IsStrongCE H D c A b := by
  rw [isStrongCE_iff]
  exact fun ⟨_, hall⟩ ↦ hxNotD (hall x hxOpt)

/-- Preliminary refutation test for nonempty-optimal-set strong CEs: an optimal solution `x ∉ D`
refutes `IsNonemptyStrongCE`. -/
theorem not_isNonemptyStrongCE_of_optimal_notMem
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hxOpt : LinearProgramming.IsIneqPrimalOptimal A b c x) (hxNotD : x ∉ D) :
    ¬ IsNonemptyStrongCE H D c A b := by
  rw [isNonemptyStrongCE_iff]
  exact fun ⟨_, _, hall⟩ ↦ hxNotD (hall x hxOpt)

/-- Verification test for strong CEs: for a polyhedral favored set `polyFavoredSet W h` and a
parameter triple `(c, A, b)` whose LP admits an optimal solution,
`IsNonemptyStrongCE H (polyFavoredSet W h) c A b` holds if and only if the finite linear
dual-feasibility system `scepDualFeasible H W h c A b Λ Γ τ` is feasible. -/
theorem isNonemptyStrongCE_poly_iff_exists_scepDualFeasible [Fintype m]
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {W : Matrix q n ℝ} {h : q → ℝ}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    (hex : ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x) :
    IsNonemptyStrongCE H (polyFavoredSet W h) c A b ↔
      ∃ (Λ : Matrix q m ℝ) (Γ : Matrix q n ℝ) (τ : q → ℝ),
        scepDualFeasible H W h c A b Λ Γ τ := by
  rw [isNonemptyStrongCE_iff]
  constructor
  · rintro ⟨hH, _, hall⟩
    obtain ⟨Λ, Γ, τ, hdual⟩ :=
      (forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible hex).mp hall
    exact ⟨Λ, Γ, τ, scepDualFeasible_iff.mpr ⟨hH, (scepDualFeasible_iff.mp hdual).2⟩⟩
  · rintro ⟨Λ, Γ, τ, hdual⟩
    obtain ⟨hH, hall⟩ := isStrongCE_iff.mp (scepDualFeasible_imp_isStrongCE hdual)
    exact ⟨hH, hex, hall⟩

/-- Verification test for literal strong CEs: assuming `(c, A, b)` admits an optimal LP solution,
`IsStrongCE H (polyFavoredSet W h) c A b` is equivalent to feasibility of
`scepDualFeasible H W h c A b Λ Γ τ`. -/
theorem isStrongCE_poly_iff_exists_scepDualFeasible [Fintype m]
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {W : Matrix q n ℝ} {h : q → ℝ}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    (hex : ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x) :
    IsStrongCE H (polyFavoredSet W h) c A b ↔
      ∃ (Λ : Matrix q m ℝ) (Γ : Matrix q n ℝ) (τ : q → ℝ),
        scepDualFeasible H W h c A b Λ Γ τ := by
  rw [← isNonemptyStrongCE_poly_iff_exists_scepDualFeasible hex, isNonemptyStrongCE_iff,
    isStrongCE_iff]
  exact ⟨fun ⟨hH, hall⟩ ↦ ⟨hH, hex, hall⟩, fun ⟨hH, _, hall⟩ ↦ ⟨hH, hall⟩⟩

end StrongCETests

end Papers.arxiv_2405_15431
