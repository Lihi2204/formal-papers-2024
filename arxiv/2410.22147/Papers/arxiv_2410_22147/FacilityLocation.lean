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

public import Papers.arxiv_2410_22147.LotSizing

import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $\Delta$-Regularity of Capacitated Facility Location (`arXiv:2410.22147v1`, §3.2)

This module formalizes the capacitated facility location results in Section 3
(`section_misl.tex:285-330`) of Halbig, Oertel, and Weninger (`arXiv:2410.22147v1`):

- **Capacitated Facility Location `(eq:CFL)` (`section_misl.tex:296-305`)**: `CFLProblem`, feasible
  set `CFLProblem.feasibleSet`, objective `CFLProblem.objective`, continuous constraint matrix
  `cflMatrix`, core bipartite incidence submatrix `cflSubmatrix`, and canonical MILP embedding
  `CFLProblem.toMixedIntegerProblem`.
- **Theorem 3.6 (`section_misl.tex:312-319`)**:
  `cfl_isDeltaRegular` and `CFLProblem.toMixedIntegerProblem_A_isDeltaRegular` proving
  `Δ^{CFL} = lcm(|a^1|, …, |a^μ|)`.
- **Single-sourcing extension (`section_misl.tex:321-323`)**: `cflSingleSourceMatrix` and
  `cflSingleSource_isDeltaRegular`, showing `Δ^{CFL}` remains valid when binary single-sourcing
  variables replace continuous flows for any client subset `S`.
- **Corollary 3.7 (CFL minimality, `section_misl.tex:327-329`)**: `cfl_isMinimalDeltaRegular`
  and `CFLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`.
- **Non-vacuous instantiation**: `cflInstance` (`2` clients, `2` facilities, `Δ = 6`), with
  feasibility and minimal `6`-regularity verified.

## Main declarations

- `Papers.arxiv_2410_22147.CFLProblem`,
  `Papers.arxiv_2410_22147.CFLProblem.toMixedIntegerProblem`,
  `Papers.arxiv_2410_22147.cflDelta`, `Papers.arxiv_2410_22147.cflMatrix`,
  `Papers.arxiv_2410_22147.cflSubmatrix`: capacitated facility location model `(eq:CFL)`.
- `Papers.arxiv_2410_22147.cfl_isDeltaRegular`,
  `Papers.arxiv_2410_22147.CFLProblem.toMixedIntegerProblem_A_isDeltaRegular`: Theorem 3.6
  (`Theorem:CFL:Delta-regular`).
- `Papers.arxiv_2410_22147.cflSingleSourceMatrix`,
  `Papers.arxiv_2410_22147.cflSingleSource_isDeltaRegular`: single-sourcing extension.
- `Papers.arxiv_2410_22147.cfl_isMinimalDeltaRegular`,
  `Papers.arxiv_2410_22147.CFLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`:
  Corollary 3.7 (CFL minimality).
- `Papers.arxiv_2410_22147.cflInstance`, `Papers.arxiv_2410_22147.cflInstance_feasible`,
  `Papers.arxiv_2410_22147.cflInstance_isMinimalDeltaRegular`: non-vacuous `2 × 2` instance.

## Source correspondence

Formalizes `section_misl.tex`, lines 285–330 (`arXiv:2410.22147v1`):

- Eq. (11) (`section_misl.tex:296-305`): `CFLProblem`, `CFLProblem.objective`,
  `CFLProblem.feasibleSet`, `CFLProblem.toMixedIntegerProblem`, `CFLProblem.objective_eq_mip`,
  `CFLProblem.mem_feasibleSet_iff_mem_mip`.
- Theorem 3.6 (`section_misl.tex:312-319`): `cflDelta`, `cflDelta_pos`,
  `cflMatrix`, `cflSubmatrix`, `cflSubmatrix_ones_isTotallyUnimodular`,
  `cflSubmatrix_isDeltaRegular`, `cfl_isDeltaRegular`,
  `CFLProblem.toMixedIntegerProblem_A_isDeltaRegular`.
- `section_misl.tex:321-323`: `cflSingleSourceMatrix`, `cflSingleSource_isDeltaRegular`.
- `section_misl.tex:327-329` (CFL part): `cfl_isMinimalDeltaRegular`,
  `CFLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular`.

## Formalization Notes

- **Corollary 3.7 (`section_misl.tex:327-329`)**: `cfl_isMinimalDeltaRegular` and
  `CFLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular` explicitly assume `hη : 0 < η`
  (matching the paper's convention `[η] = {1, …, η}` with at least one facility), since at
  `η = 0` the constraint matrix has empty column index and is `1`-regular regardless of `a`.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-- Problem data for the capacitated facility location problem `(eq:CFL)`
(`section_misl.tex:296-305`) with `η` potential facilities and `μ` clients. -/
structure CFLProblem (μ η : ℕ) where
  /-- Fixed facility opening costs `c_1, …, c_η`. -/
  c : Fin η → ℤ
  /-- Transportation costs `h^i_j` from facility `j` to client `i`. -/
  h : Fin μ → Fin η → ℤ
  /-- Non-negative integer client demands `a^1, …, a^μ`. -/
  a : Fin μ → ℤ
  /-- Non-negative integer facility capacities `r_1, …, r_η`. -/
  r : Fin η → ℤ
  /-- Non-negativity of client demands (`a ∈ ℤ_+^μ`). -/
  ha : ∀ i : Fin μ, 0 ≤ a i
  /-- Non-negativity of facility capacities (`r ∈ ℤ_+^η`). -/
  hr : ∀ j : Fin η, 0 ≤ r j

/-- Linear objective `∑_{j=1}^η c_j y_j + ∑_{i=1}^μ ∑_{j=1}^η h^i_j x^i_j` of `(eq:CFL)`
(`section_misl.tex:298`). -/
def CFLProblem.objective {μ η : ℕ} (P : CFLProblem μ η)
    (xy : (Fin μ → Fin η → ℝ) × (Fin η → ℝ)) : ℝ :=
  (∑ j : Fin η, (P.c j : ℝ) * xy.2 j) +
    (∑ i : Fin μ, ∑ j : Fin η, (P.h i j : ℝ) * xy.1 i j)

/-- Mixed-integer feasible set of `(eq:CFL)` (`section_misl.tex:299-302`). -/
def CFLProblem.feasibleSet {μ η : ℕ} (P : CFLProblem μ η) :
    Set ((Fin μ → Fin η → ℝ) × (Fin η → ℝ)) :=
  {xy | (∀ i : Fin μ, ∑ j : Fin η, xy.1 i j = 1) ∧
    (∀ j : Fin η, ∑ i : Fin μ, (P.a i : ℝ) * xy.1 i j ≤ (P.r j : ℝ) * xy.2 j) ∧
    ((∑ i : Fin μ, (P.a i : ℝ)) ≤ ∑ j : Fin η, (P.r j : ℝ) * xy.2 j) ∧
    (∀ i j, 0 ≤ xy.1 i j) ∧
    (∀ j, xy.2 j = 0 ∨ xy.2 j = 1)}

/-- Regularity parameter `Δ^{CFL} = lcm(|a^1|, …, |a^μ|)` (`section_misl.tex:314`). -/
@[expose] def cflDelta {μ : ℕ} (a : Fin μ → ℤ) : ℕ :=
  Finset.univ.lcm fun i : Fin μ ↦ (a i).natAbs

/-- Positivity of `cflDelta a` when `a^i ≠ 0` for all `i`. -/
theorem cflDelta_pos {μ : ℕ} {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    0 < cflDelta a :=
  mislDelta_pos ha

/-- Full continuous constraint matrix of `(eq:CFL)` (`section_misl.tex:299-301`), consisting of
two-sided client demand equations `±∑_j x^i_j ≥ ±1`, facility capacity rows
`-∑_i a^i x^i_j ≥ -r_j y_j`, and the zero row for the aggregate capacity cut
`∑_j r_j y_j ≥ ∑_i a^i`. -/
@[expose] def cflMatrix {μ : ℕ} (η : ℕ) (a : Fin μ → ℤ) :
    Matrix (Fin μ ⊕ Fin μ ⊕ Fin η ⊕ Unit) (Fin μ × Fin η) ℤ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, (i', _) => if i = i' then 1 else 0
    | Sum.inr (Sum.inl i), (i', _) => if i = i' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl j)), (i', j') => if j = j' then -(a i') else 0
    | Sum.inr (Sum.inr (Sum.inr ())), _ => 0

/-- Core bipartite incidence submatrix `N` of `(eq:CFL)` with client rows `∑_j x^i_j` and
facility rows `∑_i a^i x^i_j`. -/
@[expose] def cflSubmatrix {μ : ℕ} (η : ℕ) (a : Fin μ → ℤ) :
    Matrix (Fin μ ⊕ Fin η) (Fin μ × Fin η) ℤ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, (i', _) => if i = i' then 1 else 0
    | Sum.inr j, (i', j') => if j = j' then a i' else 0

/-- When `a^i = 1` for all `i`, `cflSubmatrix η (fun _ ↦ 1)` is totally unimodular
(`section_misl.tex:318`). -/
theorem cflSubmatrix_ones_isTotallyUnimodular (μ η : ℕ) :
    (cflSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).IsTotallyUnimodular := by
  let N₁ := cflSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))
  let sRow : Fin μ ⊕ Fin η → SignType := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let N₁' : Matrix (Fin μ ⊕ Fin η) (Fin μ × Fin η) ℤ :=
    Matrix.of fun r c ↦ (sRow r : ℤ) * N₁ r c
  have hN₁_eq : N₁ = Matrix.of fun r c ↦ (sRow r : ℤ) * N₁' r c := by
    ext r c
    cases r with
    | inl i => simp [N₁', sRow]
    | inr j => simp [N₁', sRow]
  have hN₁'_tr :
      N₁'ᵀ = Matrix.of fun (p : Fin μ × Fin η) (r : Fin μ ⊕ Fin η) ↦
        Pi.single (M := fun _ ↦ ℤ) (Sum.inl p.1) 1 r -
          Pi.single (M := fun _ ↦ ℤ) (Sum.inr p.2) 1 r := by
    ext ⟨i, j⟩ (i' | j')
    · by_cases hii' : i = i'
      · subst hii'
        simp [N₁', N₁, cflSubmatrix, sRow]
      · have hi'i : i' ≠ i := Ne.symm hii'
        have hne : (Sum.inl i' : Fin μ ⊕ Fin η) ≠ Sum.inl i := by
          intro h
          injection h with h1
          exact hi'i h1
        simp [N₁', N₁, cflSubmatrix, sRow, hi'i, hne]
    · by_cases hjj' : j = j'
      · subst hjj'
        simp [N₁', N₁, cflSubmatrix, sRow]
      · have hj'j : j' ≠ j := Ne.symm hjj'
        have hne : (Sum.inr j' : Fin μ ⊕ Fin η) ≠ Sum.inr j := by
          intro h
          injection h with h1
          exact hj'j h1
        simp [N₁', N₁, cflSubmatrix, sRow, hj'j, hne]
  have hN₁'_tu : N₁'.IsTotallyUnimodular := by
    rw [← transpose_isTotallyUnimodular_iff, hN₁'_tr]
    exact Matrix.isTotallyUnimodular_of_single_sub_single
      (fun p : Fin μ × Fin η ↦ Sum.inl p.1) (fun p : Fin μ × Fin η ↦ Sum.inr p.2)
  change N₁.IsTotallyUnimodular
  rw [hN₁_eq]
  exact hN₁'_tu.mul_row_sign sRow

/-- The core submatrix `cflSubmatrix η a` is `cflDelta a`-regular whenever `∀ i, a i ≠ 0`
(`section_misl.tex:318`). -/
theorem cflSubmatrix_isDeltaRegular {μ : ℕ} (η : ℕ) {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    ((cflSubmatrix η a).map (Int.cast : ℤ → ℚ)).IsDeltaRegular (cflDelta a) := by
  let Δ := cflDelta a
  have hΔ : 0 < Δ := cflDelta_pos ha
  have h1 :
      ((cflSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).map (Int.cast : ℤ → ℚ)).IsDeltaRegular 1 :=
    ((cflSubmatrix_ones_isTotallyUnimodular μ η).map (Int.castRingHom ℚ)).isDeltaRegular_one
  have hΔ_mat :
      ((Δ : ℚ) • ((cflSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).map
        (Int.cast : ℤ → ℚ))).IsDeltaRegular Δ := by
    have hs := h1.smul_nat hΔ
    rwa [mul_one] at hs
  let rScale : Fin μ ⊕ Fin η → ℤ := Sum.elim a (fun _ ↦ 1)
  let cScale : Fin μ × Fin η → ℤ := fun p ↦ (Δ : ℤ) / a p.1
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
    rintro (i | j)
    · exact ha i
    · exact one_ne_zero
  have hc_ne : ∀ c, cScale c ≠ 0 := fun p ↦ hq_ne p.1
  have hdiv := div_row_col_int_isDeltaRegular hΔ_mat rScale hr_ne cScale hc_ne
  have heq : (cflSubmatrix η a).map (Int.cast : ℤ → ℚ) =
      Matrix.of fun r c ↦
        ((Δ : ℚ) • ((cflSubmatrix η (fun _ : Fin μ ↦ (1 : ℤ))).map (Int.cast : ℤ → ℚ))) r c /
          ((rScale r : ℚ) * (cScale c : ℚ)) := by
    ext r c
    have hq_rat : ∀ i : Fin μ, (((Δ : ℤ) / a i : ℤ) : ℚ) * (a i : ℚ) = (Δ : ℚ) := fun i ↦ by
      exact_mod_cast hq_mul i
    rcases r with i | j
    · rcases c with ⟨i', j'⟩
      simp only [Matrix.map_apply, cflSubmatrix, of_apply, Matrix.smul_apply, smul_eq_mul,
        rScale, cScale, Sum.elim_inl]
      have hmul_den : (a i : ℚ) * (((Δ : ℤ) / a i' : ℤ) : ℚ) ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (ha i)) (Int.cast_ne_zero.mpr (hq_ne i'))
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte, Int.cast_one, mul_one]
        rw [eq_div_iff hmul_den]
        calc
          (1 : ℚ) * ((a i : ℚ) * (((Δ : ℤ) / a i : ℤ) : ℚ))
              = (((Δ : ℤ) / a i : ℤ) : ℚ) * (a i : ℚ) := by ring
          _ = (Δ : ℚ) := hq_rat i
      · simp [hii']
    · rcases c with ⟨i', j'⟩
      simp only [Matrix.map_apply, cflSubmatrix, of_apply, Matrix.smul_apply, smul_eq_mul,
        rScale, cScale, Sum.elim_inr, Int.cast_one, one_mul]
      have hden : (((Δ : ℤ) / a i' : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hq_ne i')
      by_cases hjj' : j = j'
      · subst hjj'
        simp only [↓reduceIte, Int.cast_one, mul_one]
        rw [eq_div_iff hden, mul_comm]
        exact hq_rat i'
      · simp [hjj']
  rw [heq]
  exact hdiv

/-- **Theorem 3.6 (`Theorem:CFL:Delta-regular`, `section_misl.tex:312-319`).** For nonzero client
demands `a^i ≠ 0`, the continuous constraint matrix `cflMatrix η a` of `(eq:CFL)` is
`Δ^{CFL}`-regular, where `Δ^{CFL} = lcm(|a^1|, …, |a^μ|)`. -/
theorem cfl_isDeltaRegular {μ : ℕ} (η : ℕ) {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    ((cflMatrix η a).map (Int.cast : ℤ → ℚ)).IsDeltaRegular (cflDelta a) := by
  let N := cflSubmatrix η a
  have hN_neg : ((Matrix.fromRows N (-N)).map (Int.cast : ℤ → ℚ)).IsDeltaRegular (cflDelta a) := by
    have hmap : (Matrix.fromRows N (-N)).map (Int.cast : ℤ → ℚ) =
        Matrix.fromRows (N.map (Int.cast : ℤ → ℚ)) (-(N.map (Int.cast : ℤ → ℚ))) := by
      ext (r | r) c <;> simp
    rw [hmap]
    exact (cflSubmatrix_isDeltaRegular η ha).fromRows_neg_self
  have hN_stack :
      (Matrix.fromRows
        ((Matrix.fromRows N (-N)).map (Int.cast : ℤ → ℚ))
        (0 : Matrix Unit (Fin μ × Fin η) ℚ)).IsDeltaRegular (cflDelta a) :=
    fromRows_zero_isDeltaRegular hN_neg
  let rmap : Fin μ ⊕ Fin μ ⊕ Fin η ⊕ Unit → ((Fin μ ⊕ Fin η) ⊕ (Fin μ ⊕ Fin η)) ⊕ Unit
    | Sum.inl i => Sum.inl (Sum.inl (Sum.inl i))
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inr (Sum.inr j))
    | Sum.inr (Sum.inr (Sum.inr ())) => Sum.inr ()
  have heq : (cflMatrix η a).map (Int.cast : ℤ → ℚ) =
      (Matrix.fromRows
        ((Matrix.fromRows N (-N)).map (Int.cast : ℤ → ℚ))
        (0 : Matrix Unit (Fin μ × Fin η) ℚ)).submatrix rmap id := by
    ext r ⟨i', j'⟩
    rcases r with i | i | j | ⟨⟩
    · by_cases hii' : i = i' <;> simp [cflMatrix, N, cflSubmatrix, rmap, hii']
    · by_cases hii' : i = i' <;> simp [cflMatrix, N, cflSubmatrix, rmap, hii']
    · by_cases hjj' : j = j' <;> simp [cflMatrix, N, cflSubmatrix, rmap, hjj']
    · simp [cflMatrix, N, cflSubmatrix, rmap]
  rw [heq]
  exact hN_stack.submatrix rmap id

/-- Continuous constraint matrix for the single-sourcing extension of `(eq:CFL)`
(`section_misl.tex:321-323`), where clients in `S ⊆ Fin μ` have binary assignment variables
`x^i_j ∈ {0, 1}` and only clients `i ∉ S` remain continuous. -/
@[expose] def cflSingleSourceMatrix {μ : ℕ} (η : ℕ) (a : Fin μ → ℤ) (S : Set (Fin μ)) :
    Matrix (Fin μ ⊕ Fin μ ⊕ Fin η ⊕ Unit) ({i : Fin μ // i ∉ S} × Fin η) ℤ :=
  (cflMatrix η a).submatrix id (fun p : {i : Fin μ // i ∉ S} × Fin η ↦ (p.1.1, p.2))

/-- **Single-sourcing extension (`section_misl.tex:321-323`).** Requiring single-sourcing for any
subset `S` of clients leaves the continuous constraint matrix `cflSingleSourceMatrix η a S`
`Δ^{CFL}`-regular, since it is a column submatrix of `cflMatrix η a`. -/
theorem cflSingleSource_isDeltaRegular {μ : ℕ} (η : ℕ) {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0)
    (S : Set (Fin μ)) :
    ((cflSingleSourceMatrix η a S).map (Int.cast : ℤ → ℚ)).IsDeltaRegular (cflDelta a) := by
  have hsub : (cflSingleSourceMatrix η a S).map (Int.cast : ℤ → ℚ) =
      ((cflMatrix η a).map (Int.cast : ℤ → ℚ)).submatrix id
        (fun p : {i : Fin μ // i ∉ S} × Fin η ↦ (p.1.1, p.2)) := by
    ext r c
    rfl
  rw [hsub]
  exact (cfl_isDeltaRegular η ha).submatrix id
    (fun p : {i : Fin μ // i ∉ S} × Fin η ↦ (p.1.1, p.2))

/-- **Corollary 3.7 (CFL minimality, `section_misl.tex:327-329`).** For `0 < η` and nonzero
client demands `a^i ≠ 0`, `Δ^{CFL}` is the minimal `Δ`-regularity of `cflMatrix η a`. -/
theorem cfl_isMinimalDeltaRegular {μ η : ℕ} (hη : 0 < η) {a : Fin μ → ℤ} (ha : ∀ i, a i ≠ 0) :
    ((cflMatrix η a).map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular (cflDelta a) := by
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨cfl_isDeltaRegular η ha, fun s hs hreg ↦ ?_⟩
  let j₀ : Fin η := ⟨0, hη⟩
  have hdvd : cflDelta a ∣ s := by
    rw [cflDelta, Finset.lcm_dvd_iff]
    intro i _
    have hentry : cflMatrix η a (Sum.inr (Sum.inr (Sum.inl j₀))) (i, j₀) ≠ 0 := by
      change (if j₀ = j₀ then -(a i) else 0) ≠ 0
      simp only [↓reduceIte, neg_ne_zero]
      exact ha i
    have h1 := natAbs_entry_dvd_of_isDeltaRegular hreg hentry
    change (if j₀ = j₀ then -(a i) else 0).natAbs ∣ s at h1
    simpa only [↓reduceIte, Int.natAbs_neg] using h1
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd)

/-- Embedding of `(eq:CFL)` into the canonical mixed-integer problem `(eq:MIP)`
(`MixedIntegerProblem`) by appending binary upper-bound rows `-y_j ≥ -1`. -/
def CFLProblem.toMixedIntegerProblem {μ η : ℕ} (P : CFLProblem μ η) :
    MixedIntegerProblem (Fin μ × Fin η) (Fin η) ((Fin μ ⊕ Fin μ ⊕ Fin η ⊕ Unit) ⊕ Fin η) where
  c p := P.h p.1 p.2
  d := P.c
  A := Matrix.fromRows (cflMatrix η P.a) (0 : Matrix (Fin η) (Fin μ × Fin η) ℤ)
  B := Matrix.of fun row col ↦ match row with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr (Sum.inl _)) => 0
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl j))) => if j = col then P.r j else 0
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))) => P.r col
    | Sum.inr j => if j = col then -1 else 0
  g := Sum.elim
    (Sum.elim (fun _ : Fin μ ↦ (1 : ℤ))
      (Sum.elim (fun _ : Fin μ ↦ (-1 : ℤ))
        (Sum.elim (fun _ : Fin η ↦ (0 : ℤ)) (fun _ : Unit ↦ ∑ i : Fin μ, P.a i))))
    (fun _ : Fin η ↦ (-1 : ℤ))

/-- Objective equivalence between `CFLProblem.objective` and
`(CFLProblem.toMixedIntegerProblem P).objective`. -/
theorem CFLProblem.objective_eq_mip {μ η : ℕ} (P : CFLProblem μ η)
    (x : Fin μ → Fin η → ℝ) (y : Fin η → ℝ) :
    P.toMixedIntegerProblem.objective (fun p ↦ x p.1 p.2, y) = P.objective (x, y) := by
  simp only [MixedIntegerProblem.objective_mk, CFLProblem.toMixedIntegerProblem,
    CFLProblem.objective, dotProduct, Fintype.sum_prod_type]
  ring

/-- Equivalence between `CFLProblem.feasibleSet` and
`(CFLProblem.toMixedIntegerProblem P).feasibleSet`. -/
theorem CFLProblem.mem_feasibleSet_iff_mem_mip {μ η : ℕ} (P : CFLProblem μ η)
    (x : Fin μ → Fin η → ℝ) (y : Fin η → ℝ) :
    (x, y) ∈ P.feasibleSet ↔ (fun p ↦ x p.1 p.2, y) ∈ P.toMixedIntegerProblem.feasibleSet := by
  let xv : Fin μ × Fin η → ℝ := fun p ↦ x p.1 p.2
  let A_full := P.toMixedIntegerProblem.A
  let B_full := P.toMixedIntegerProblem.B
  have hA1 : ∀ i : Fin μ,
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ xv) (Sum.inl (Sum.inl i)) =
        ∑ j : Fin η, x i j := by
    intro i
    simp only [A_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      fromRows_apply_inl, Fintype.sum_prod_type, xv]
    rw [Finset.sum_eq_single i]
    · simp [cflMatrix]
    · intro i' _ hii'; simp [cflMatrix, hii'.symm]
    · simp
  have hA2 : ∀ i : Fin μ,
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ xv) (Sum.inl (Sum.inr (Sum.inl i))) =
        -∑ j : Fin η, x i j := by
    intro i
    simp only [A_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      fromRows_apply_inl, Fintype.sum_prod_type, xv, ← Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single i]
    · simp [cflMatrix]
    · intro i' _ hii'; simp [cflMatrix, hii'.symm]
    · simp
  have hA3 : ∀ j : Fin η,
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ xv) (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) =
        -∑ i : Fin μ, (P.a i : ℝ) * x i j := by
    intro j
    simp only [A_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      fromRows_apply_inl, Fintype.sum_prod_type, xv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [cflMatrix]
    · intro j' _ hjj'; simp [cflMatrix, hjj'.symm]
    · simp
  have hA4 :
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ xv) (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))) =
        0 := by
    simp [A_full, CFLProblem.toMixedIntegerProblem, cflMatrix, mulVec, dotProduct]
  have hA5 : ∀ j : Fin η, ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ xv) (Sum.inr j) = 0 := by
    intro j
    simp [A_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct]
  have hB1 : ∀ i : Fin μ, ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inl i)) = 0 := by
    intro i; simp [B_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct]
  have hB2 : ∀ i : Fin μ,
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inr (Sum.inl i))) = 0 := by
    intro i; simp [B_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct]
  have hB3 : ∀ j : Fin η,
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) =
        (P.r j : ℝ) * y j := by
    intro j
    simp only [B_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      of_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj'; simp [hjj'.symm]
    · simp
  have hB4 :
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))) =
        ∑ j : Fin η, (P.r j : ℝ) * y j := by
    simp [B_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct]
  have hB5 : ∀ j : Fin η, ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inr j) = -y j := by
    intro j
    simp only [B_full, CFLProblem.toMixedIntegerProblem, mulVec, dotProduct, Matrix.map_apply,
      of_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj'; simp [hjj'.symm]
    · simp
  rw [CFLProblem.feasibleSet, MixedIntegerProblem.mem_feasibleSet_iff,
    MixedIntegerProblem.mem_lpRelaxation_iff, mem_intPoints_iff]
  simp only [Set.mem_ofPred_eq]
  change _ ↔ ((∀ r, (P.toMixedIntegerProblem.g r : ℝ) ≤
      ((A_full.map (Int.cast : ℤ → ℝ)) *ᵥ xv) r +
      ((B_full.map (Int.cast : ℤ → ℝ)) *ᵥ y) r) ∧ (∀ c, 0 ≤ xv c) ∧ (∀ j, 0 ≤ y j)) ∧
    ∀ j, ∃ z : ℤ, (z : ℝ) = y j
  constructor
  · rintro ⟨hdem, hcap, hglob, hx0, hybin⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ((i | i | j | ⟨⟩) | j)
      · rw [hA1, hB1]
        simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inl, Int.cast_one]
        linarith [hdem i]
      · rw [hA2, hB2]
        simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_neg,
          Int.cast_one]
        linarith [hdem i]
      · rw [hA3, hB3]
        simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_zero]
        linarith [hcap j]
      · rw [hA4, hB4]
        simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_sum]
        linarith [hglob]
      · rw [hA5, hB5]
        simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inr, Int.cast_neg, Int.cast_one]
        rcases hybin j with hy0 | hy1 <;> linarith
    · rintro ⟨i, j⟩
      exact hx0 i j
    · intro j
      rcases hybin j with hy0 | hy1 <;> linarith
    · intro j
      rcases hybin j with hy0 | hy1
      · exact ⟨0, by simp [hy0]⟩
      · exact ⟨1, by simp [hy1]⟩
  · rintro ⟨⟨hrows, hx0, hy0⟩, hyint⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_, fun i j ↦ hx0 (i, j), fun j ↦ ?_⟩
    · have h1 := hrows (Sum.inl (Sum.inl i))
      have h2 := hrows (Sum.inl (Sum.inr (Sum.inl i)))
      rw [hA1, hB1] at h1
      rw [hA2, hB2] at h2
      simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_one,
        Int.cast_neg] at h1 h2
      linarith
    · have h3 := hrows (Sum.inl (Sum.inr (Sum.inr (Sum.inl j))))
      rw [hA3, hB3] at h3
      simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_zero] at h3
      linarith
    · have h4 := hrows (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))
      rw [hA4, hB4] at h4
      simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inl, Sum.elim_inr, Int.cast_sum] at h4
      linarith
    · have h5 := hrows (Sum.inr j)
      rw [hA5, hB5] at h5
      simp only [CFLProblem.toMixedIntegerProblem, Sum.elim_inr, Int.cast_neg, Int.cast_one] at h5
      obtain ⟨z, hz⟩ := hyint j
      have hz0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ hy0 j)
      have hz1 : z ≤ 1 := by exact_mod_cast (show (z : ℝ) ≤ 1 by linarith)
      have hz_cases : z = 0 ∨ z = 1 := by omega
      rcases hz_cases with rfl | rfl
      · exact Or.inl (by rw [← hz]; norm_num)
      · exact Or.inr (by rw [← hz]; norm_num)

/-- The full continuous constraint matrix `(P.toMixedIntegerProblem.A)` of `(eq:CFL)` is
`Δ^{CFL}`-regular when `a^i ≠ 0` (`Theorem:CFL:Delta-regular`). -/
theorem CFLProblem.toMixedIntegerProblem_A_isDeltaRegular {μ η : ℕ} (P : CFLProblem μ η)
    (ha : ∀ i, P.a i ≠ 0) :
    (P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular (cflDelta P.a) := by
  have hmap : P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ) =
      Matrix.fromRows ((cflMatrix η P.a).map (Int.cast : ℤ → ℚ))
        (0 : Matrix (Fin η) (Fin μ × Fin η) ℚ) := by
    ext (r | r) c <;> simp [CFLProblem.toMixedIntegerProblem]
  rw [hmap]
  exact fromRows_zero_isDeltaRegular (cfl_isDeltaRegular η ha)

/-- **Corollary 3.7 (CFL MILP minimality, `section_misl.tex:327-329`).** For `0 < η` and nonzero
client demands `P.a i ≠ 0`, `cflDelta P.a` is the minimal `Δ`-regularity of
`P.toMixedIntegerProblem.A`. -/
theorem CFLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular {μ η : ℕ} (P : CFLProblem μ η)
    (hη : 0 < η) (ha : ∀ i, P.a i ≠ 0) :
    (P.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular (cflDelta P.a) := by
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨P.toMixedIntegerProblem_A_isDeltaRegular ha, fun s hs hreg ↦ ?_⟩
  let j₀ : Fin η := ⟨0, hη⟩
  have hdvd : cflDelta P.a ∣ s := by
    rw [cflDelta, Finset.lcm_dvd_iff]
    intro i _
    have hentry :
        P.toMixedIntegerProblem.A (Sum.inl (Sum.inr (Sum.inr (Sum.inl j₀)))) (i, j₀) ≠ 0 := by
      change (if j₀ = j₀ then -(P.a i) else 0) ≠ 0
      simp only [↓reduceIte, neg_ne_zero]
      exact ha i
    have h1 := natAbs_entry_dvd_of_isDeltaRegular hreg hentry
    change (if j₀ = j₀ then -(P.a i) else 0).natAbs ∣ s at h1
    simpa only [↓reduceIte, Int.natAbs_neg] using h1
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd)

/-! ### Non-vacuous `2 × 2` Capacitated Facility Location Instance (`Δ = 6`) -/

/-- Non-degenerate `2`-client, `2`-facility CFL instance with demands `a = ![2, 3]`
(`Δ^{CFL} = 6`) and capacities `r = ![6, 6]`. -/
def cflInstance : CFLProblem 2 2 where
  c := ![10, 12]
  h := ![![1, 3], ![2, 1]]
  a := ![2, 3]
  r := ![6, 6]
  ha i := by fin_cases i <;> decide
  hr j := by fin_cases j <;> decide

/-- Regularity parameter `cflDelta cflInstance.a = 6` for the `2 × 2` CFL instance. -/
theorem cflInstance_delta : cflDelta cflInstance.a = 6 := by
  decide

/-- Minimal `6`-regularity of `cflInstance`'s constraint matrix and MILP embedding. -/
theorem cflInstance_isMinimalDeltaRegular :
    ((cflMatrix 2 cflInstance.a).map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 6 ∧
    (cflInstance.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 6 := by
  have ha : ∀ i, cflInstance.a i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  rw [← cflInstance_delta]
  exact ⟨cfl_isMinimalDeltaRegular (by decide) ha,
    cflInstance.toMixedIntegerProblem_A_isMinimalDeltaRegular (by decide) ha⟩

/-- Non-vacuous feasible solution for `cflInstance` and its canonical MILP embedding. -/
theorem cflInstance_feasible :
    ((![![(1 : ℝ), 0], ![(0 : ℝ), 1]], ![(1 : ℝ), 1]) ∈ cflInstance.feasibleSet) ∧
    ((fun p : Fin 2 × Fin 2 ↦ (![![(1 : ℝ), 0], ![(0 : ℝ), 1]]) p.1 p.2, ![(1 : ℝ), 1]) ∈
      cflInstance.toMixedIntegerProblem.feasibleSet) := by
  have hfeas : (![![(1 : ℝ), 0], ![(0 : ℝ), 1]], ![(1 : ℝ), 1]) ∈ cflInstance.feasibleSet := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_, fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two]
    · fin_cases j <;> simp [cflInstance, Fin.sum_univ_two] <;> norm_num
    · simp [cflInstance, Fin.sum_univ_two]; norm_num
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases j <;> exact Or.inr rfl
  exact ⟨hfeas, (cflInstance.mem_feasibleSet_iff_mem_mip _ _).mp hfeas⟩

/-- `6`-regularity of the single-sourcing extension of `cflInstance` on client `0`. -/
theorem cflSingleSourceInstance_isDeltaRegular :
    ((cflSingleSourceMatrix 2 cflInstance.a {0}).map (Int.cast : ℤ → ℚ)).IsDeltaRegular 6 := by
  have ha : ∀ i, cflInstance.a i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  rw [← cflInstance_delta]
  exact cflSingleSource_isDeltaRegular 2 ha {0}

end Papers.arxiv_2410_22147
