module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyoung Choi, Jiawang Nie, Xindong Tang,
   Suhan Zhong, "Generalized Nash equilibrium problems with quasi-linear constraints",
   arXiv:2405.03926, https://arxiv.org/abs/2405.03926. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2405_03926.PartialLME
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Examples of Partial LMEs, KKT Slices, and Convex Quartic GNEPs

This module formalizes the analytical examples in Sections 3 and 6 of `arXiv:2405.03926`, proved
under standard Lean axioms:
- the two-player convex quadratic GNEP of Example 3.1, its full-column-rank
  label sets `𝒫_1` and `𝒫_2` (`|𝒫| = 30`), and its explicit partial LMEs;
- the KKT slice system of Example 3.5, proving `𝒦_J = {(18/49, 3/49, 0, 62/49)}`, uniqueness of
  both the KKT point and the GNE, membership in the three branches `({1, 4}, {1, 2})`,
  `({2, 4}, {1, 2})`, `({3, 4}, {1, 2})` (1-based), and active-set strict inclusion `Ĵ_1 ⊂ J_1`;
- the quartic polynomial convexity criterion of Example 6.7 for
  `f(x) = cᵀ x + xᵀ G x + (x^{[2]})ᵀ H x^{[2]}` with `G ⪰ 0`, `H ⪰ 0`, and entrywise nonnegative
  `H`, together with the induced `IsConvexGNEP` criterion.

## Main declarations

- `Papers.arxiv_2405_03926.example3_1GNEP`,
  `Papers.arxiv_2405_03926.example3_1GNEP_isConvexGNEP`,
  `Papers.arxiv_2405_03926.example3_1_playerRank`,
  `Papers.arxiv_2405_03926.example3_1_playerLabelSet_zero`,
  `Papers.arxiv_2405_03926.example3_1_playerLabelSet_one`,
  `Papers.arxiv_2405_03926.example3_1_card_labelSet`,
  `Papers.arxiv_2405_03926.example3_1_pLME_zero_pair03_fst`,
  `Papers.arxiv_2405_03926.example3_1_pLME_zero_pair03_snd`,
  `Papers.arxiv_2405_03926.example3_1_pLME_one_pair01_fst`,
  `Papers.arxiv_2405_03926.example3_1_pLME_one_pair01_snd`.
- `Papers.arxiv_2405_03926.example3_5LabelTuple`,
  `Papers.arxiv_2405_03926.example3_5LabelTupleB`,
  `Papers.arxiv_2405_03926.example3_5LabelTupleC`, `Papers.arxiv_2405_03926.example3_5Profile`,
  `Papers.arxiv_2405_03926.mem_example3_5_kktSlice_iff`,
  `Papers.arxiv_2405_03926.example3_5_kktSlice_eq_singleton`,
  `Papers.arxiv_2405_03926.example3_5_kktSet_eq_singleton`,
  `Papers.arxiv_2405_03926.example3_5_gneSet_eq_singleton`,
  `Papers.arxiv_2405_03926.example3_5Profile_mem_kktSlice_B`,
  `Papers.arxiv_2405_03926.example3_5Profile_mem_kktSlice_C`,
  `Papers.arxiv_2405_03926.example3_5_activeConstraintSets`.
- `Papers.arxiv_2405_03926.quarticRandomObj`,
  `Papers.arxiv_2405_03926.convexOn_univ_quarticRandomObj`,
  `Papers.arxiv_2405_03926.isConvexGNEP_of_evalObj_eq_quarticRandomObj`.

## Source correspondence

- `main.tex`, Examples 3.1 (`ex:pLME:iri`, lines 721-767), 3.5
  (lines 935-966), and 6.7 (`ex:random`, `rand:cvxGNEP`, lines 1955-1978).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_03926

open Matrix

/-! ### Two-player quadratic quasi-linear GNEP and explicit partial LMEs -/

/-- Two-player quasi-linear GNEP on `ℝ² × ℝ²` in which each player minimizes `‖x_i‖²` subject to
four affine inequality constraints in `x_i` parameterized by the rival player's strategy. -/
noncomputable def example3_1GNEP : QuasiLinearGNEP 2 (fun _ ↦ 2) (fun _ ↦ 4) where
  obj i := (MvPolynomial.X ⟨i, 0⟩) ^ 2 + (MvPolynomial.X ⟨i, 1⟩) ^ 2
  matA
    | 0 => Matrix.of ![![-1, -1], ![1, 0], ![0, 1], ![6, 1]]
    | 1 => Matrix.of ![![-1, 1], ![1, 0], ![0, 1], ![-1, 0]]
  rhsB
    | 0 => ![MvPolynomial.C (-2), 0, 0,
        1 + MvPolynomial.X ⟨⟨1, by decide⟩, 0⟩ + MvPolynomial.X ⟨⟨1, by decide⟩, 1⟩]
    | 1 => ![MvPolynomial.C (-2) * MvPolynomial.X ⟨⟨0, by decide⟩, 0⟩ + MvPolynomial.C 2, 0, 0,
        MvPolynomial.X ⟨⟨0, by decide⟩, 0⟩ - MvPolynomial.X ⟨⟨0, by decide⟩, 1⟩ - MvPolynomial.C 2]

theorem example3_1GNEP_def :
    example3_1GNEP =
      { obj := fun i ↦ (MvPolynomial.X ⟨i, 0⟩) ^ 2 + (MvPolynomial.X ⟨i, 1⟩) ^ 2
        matA := fun
          | 0 => Matrix.of ![![-1, -1], ![1, 0], ![0, 1], ![6, 1]]
          | 1 => Matrix.of ![![-1, 1], ![1, 0], ![0, 1], ![-1, 0]]
        rhsB := fun
          | 0 => ![MvPolynomial.C (-2), 0, 0,
              1 + MvPolynomial.X ⟨⟨1, by decide⟩, 0⟩ + MvPolynomial.X ⟨⟨1, by decide⟩, 1⟩]
          | 1 => ![MvPolynomial.C (-2) * MvPolynomial.X ⟨⟨0, by decide⟩, 0⟩ + MvPolynomial.C 2, 0,
              0, MvPolynomial.X ⟨⟨0, by decide⟩, 0⟩ - MvPolynomial.X ⟨⟨0, by decide⟩, 1⟩ -
                MvPolynomial.C 2] } := by rfl

@[simp]
theorem example3_1GNEP_evalObj (i : Fin 2) (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.evalObj i x = (x i 0) ^ 2 + (x i 1) ^ 2 := by
  simp [evalObj_def, example3_1GNEP]

/-- Own-strategy partial gradient `∇_{x_i} f_i(x) = (2 x_{i, 0}, 2 x_{i, 1})` in
`example3_1GNEP`. -/
theorem example3_1GNEP_partialGrad_eq (i : Fin 2) (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.partialGrad i x = ![2 * x i 0, 2 * x i 1] := by
  ext j; rw [partialGrad_apply]
  fin_cases i <;> fin_cases j <;>
    · simp only [example3_1GNEP, sq, map_add, Derivation.leibniz, smul_eq_mul]
      have h01 : (⟨0, 0⟩ : StrategyIdx 2 (fun _ ↦ 2)) ≠ ⟨0, 1⟩ := by decide
      have h10 : (⟨0, 1⟩ : StrategyIdx 2 (fun _ ↦ 2)) ≠ ⟨0, 0⟩ := by decide
      have h21 : (⟨1, 0⟩ : StrategyIdx 2 (fun _ ↦ 2)) ≠ ⟨1, 1⟩ := by decide
      have h30 : (⟨1, 1⟩ : StrategyIdx 2 (fun _ ↦ 2)) ≠ ⟨1, 0⟩ := by decide
      simp [h01, h10, h21, h30]; ring

/-- Explicit four-component constraint slack vector `A_1 x_1 - b_1(x_2)` for player `0`. -/
theorem example3_1GNEP_constraintSlack_zero (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.constraintSlack 0 x =
      ![2 - (x 0 0 + x 0 1), x 0 0, x 0 1, 6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1] := by
  ext k; rw [constraintSlack_apply, evalRhsB_apply]
  fin_cases k <;> simp [example3_1GNEP, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Explicit four-component constraint slack vector `A_2 x_2 - b_2(x_1)` for player `1`. -/
theorem example3_1GNEP_constraintSlack_one (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.constraintSlack 1 x =
      ![2 * x 0 0 - x 1 0 + x 1 1 - 2, x 1 0, x 1 1, 2 - x 0 0 + x 0 1 - x 1 0] := by
  ext k; rw [constraintSlack_apply, evalRhsB_apply]
  fin_cases k <;> simp [example3_1GNEP, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Each player's objective `‖x_i‖²` in `example3_1GNEP` is convex on `X_i(x_{-i})`, so
`example3_1GNEP` is a convex GNEP. -/
theorem example3_1GNEP_isConvexGNEP : example3_1GNEP.IsConvexGNEP := by
  rw [isConvexGNEP_def]; intro i x _
  refine ⟨convex_playerFeasibleSet example3_1GNEP i x, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [example3_1GNEP_evalObj, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : a * ((u 0) ^ 2 + (u 1) ^ 2) + b * ((v 0) ^ 2 + (v 1) ^ 2) -
      ((a * u 0 + b * v 0) ^ 2 + (a * u 1 + b * v 1) ^ 2) =
      a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
    calc
      _ = (a + b) * (a * ((u 0) ^ 2 + (u 1) ^ 2) + b * ((v 0) ^ 2 + (v 1) ^ 2)) -
            ((a * u 0 + b * v 0) ^ 2 + (a * u 1 + b * v 1) ^ 2) := by rw [hab, one_mul]
      _ = a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by ring
  have := mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (u 0 - v 0)) (sq_nonneg (u 1 - v 1)))
  linarith

/-- Both players' constraint matrices in `example3_1GNEP` have full column rank `r_i = 2`. -/
theorem example3_1_playerRank : ∀ i : Fin 2, example3_1GNEP.playerRank i = 2 := by
  intro i; rw [playerRank_def, ← Matrix.rank_transpose]
  have hsurj : Function.Surjective (example3_1GNEP.matA i)ᵀ.mulVec := fun y ↦
    ⟨![0, y 0, y 1, 0], by
      fin_cases i <;> ext j <;> fin_cases j <;>
        simp [example3_1GNEP, mulVec, dotProduct, Fin.sum_univ_four]⟩
  rw [((example3_1GNEP.matA i)ᵀ).mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_fin]

private lemma card_eq_two_fin4_iff (Ji : Finset (Fin 4)) :
    Ji.card = 2 ↔
      Ji = {0, 1} ∨ Ji = {0, 2} ∨ Ji = {0, 3} ∨ Ji = {1, 2} ∨ Ji = {1, 3} ∨ Ji = {2, 3} := by
  revert Ji; decide

private lemma sum_coe_pair {a b : Fin 4} (hab : a ≠ b) (g : Fin 4 → ℝ) :
    (∑ k : ({a, b} : Finset (Fin 4)), g k.1) = g a + g b :=
  (Finset.sum_coe_sort ({a, b} : Finset (Fin 4)) g).trans (Finset.sum_pair hab)

private lemma pair_mem_example3_1_playerLabelSet (i : Fin 2) {a b : Fin 4} (hab : a ≠ b)
    (hdet : example3_1GNEP.matA i a 0 * example3_1GNEP.matA i b 1 -
      example3_1GNEP.matA i a 1 * example3_1GNEP.matA i b 0 ≠ 0) :
    ({a, b} : Finset (Fin 4)) ∈ example3_1GNEP.playerLabelSet i := by
  rw [mem_playerLabelSet_iff, example3_1_playerRank i, ← Matrix.rank_transpose]
  refine ⟨Finset.card_pair hab, ?_⟩
  have hsurj : Function.Surjective (example3_1GNEP.subMatA i {a, b})ᵀ.mulVec := fun y ↦ by
    let A := example3_1GNEP.matA i
    let d : ℝ := A a 0 * A b 1 - A a 1 * A b 0
    have hd : d ≠ 0 := hdet
    refine ⟨fun k ↦ if k.1 = a then (A b 1 * y 0 - A b 0 * y 1) / d
      else (-A a 1 * y 0 + A a 0 * y 1) / d, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩ <;>
      · simp only [mulVec, dotProduct, transpose_apply, subMatA_apply]
        rw [sum_coe_pair hab (fun r ↦ example3_1GNEP.matA i r _ *
          if r = a then (A b 1 * y 0 - A b 0 * y 1) / d else (-A a 1 * y 0 + A a 0 * y 1) / d)]
        simp only [hab.symm, ↓reduceIte]
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]; dsimp only [A, d]; ring
  rw [((example3_1GNEP.subMatA i {a, b})ᵀ).mulVec_surjective_iff_rank_eq_card.mp hsurj,
    Fintype.card_fin]

/-- Exact full-row-rank label set `𝒫_1` of player `0` in `example3_1GNEP`. -/
theorem example3_1_playerLabelSet_zero :
    example3_1GNEP.playerLabelSet 0 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
  ext Ji; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hJi ↦ (card_eq_two_fin4_iff Ji).mp ?_, fun h ↦ ?_⟩
  · rw [(mem_playerLabelSet_iff.mp hJi).1, example3_1_playerRank 0]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine pair_mem_example3_1_playerLabelSet 0 (by decide) ?_ <;> norm_num [example3_1GNEP]

/-- Exact full-row-rank label set `𝒫_2` of player `1` in `example3_1GNEP` (excluding `{1, 3}`). -/
theorem example3_1_playerLabelSet_one :
    example3_1GNEP.playerLabelSet 1 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}} := by
  ext Ji; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hJi
    have hcard : Ji.card = 2 := by rw [(mem_playerLabelSet_iff.mp hJi).1, example3_1_playerRank 1]
    rcases (card_eq_two_fin4_iff Ji).mp hcard with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exfalso
      have hrank : ((example3_1GNEP.subMatA 1 {1, 3})ᵀ).rank = Fintype.card (Fin 2) := by
        rw [Matrix.rank_transpose, (mem_playerLabelSet_iff.mp hJi).2, example3_1_playerRank 1,
          Fintype.card_fin]
      obtain ⟨u, hu⟩ :=
        (((example3_1GNEP.subMatA 1 {1, 3})ᵀ).mulVec_surjective_iff_rank_eq_card.mpr hrank) ![0, 1]
      have hu1 := congr_fun hu 1
      simp only [mulVec, dotProduct, transpose_apply, subMatA_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hu1
      have hzero : (∑ k : ({1, 3} : Finset (Fin 4)), example3_1GNEP.matA 1 k.1 1 * u k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rcases Finset.mem_insert.mp k.2 with hk | hk
          · rw [hk]; norm_num [example3_1GNEP]
          · rw [Finset.mem_singleton.mp hk]; norm_num [example3_1GNEP]
      linarith
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      refine pair_mem_example3_1_playerLabelSet 1 (by decide) ?_ <;> norm_num [example3_1GNEP]

/-- The product label set `𝒫 = 𝒫_1 × 𝒫_2` of `example3_1GNEP` has cardinality `30`. -/
theorem example3_1_card_labelSet : example3_1GNEP.labelSet.card = 30 := by
  rw [card_labelSet, Fin.prod_univ_two, example3_1_playerLabelSet_zero,
    example3_1_playerLabelSet_one]; decide

private lemma example3_1_pLME_zero_pair03_eq (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.pLME 0 {0, 3} x =
      fun k ↦ if k.1 = 0 then (2 / 5 : ℝ) * (x 0 0 - 6 * x 0 1)
        else (2 / 5 : ℝ) * (x 0 0 - x 0 1) := by
  have hJi : ({0, 3} : Finset (Fin 4)) ∈ example3_1GNEP.playerLabelSet 0 := by
    rw [example3_1_playerLabelSet_zero]; decide
  symm; refine eq_pLME_of_subMatA_transpose_mulVec_eq hJi ?_
  rw [example3_1GNEP_partialGrad_eq]
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · simp only [mulVec, dotProduct, transpose_apply, subMatA_apply]
      rw [sum_coe_pair (by decide) (fun r ↦ example3_1GNEP.matA 0 r _ *
        if r = 0 then (2 / 5 : ℝ) * (x 0 0 - 6 * x 0 1) else (2 / 5 : ℝ) * (x 0 0 - x 0 1))]
      norm_num [example3_1GNEP]; ring

/-- First component of player `0`'s partial LME on `J_1 = {0, 3}` in `example3_1GNEP`. -/
theorem example3_1_pLME_zero_pair03_fst (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.pLME 0 {0, 3} x ⟨0, by decide⟩ = (2 / 5 : ℝ) * (x 0 0 - 6 * x 0 1) := by
  rw [example3_1_pLME_zero_pair03_eq]; simp

/-- Second component of player `0`'s partial LME on `J_1 = {0, 3}` in `example3_1GNEP`. -/
theorem example3_1_pLME_zero_pair03_snd (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.pLME 0 {0, 3} x ⟨3, by decide⟩ = (2 / 5 : ℝ) * (x 0 0 - x 0 1) := by
  rw [example3_1_pLME_zero_pair03_eq]; simp

private lemma example3_1_pLME_one_pair01_eq (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.pLME 1 {0, 1} x =
      fun k ↦ if k.1 = 0 then 2 * x 1 1 else 2 * (x 1 0 + x 1 1) := by
  have hJi : ({0, 1} : Finset (Fin 4)) ∈ example3_1GNEP.playerLabelSet 1 := by
    rw [example3_1_playerLabelSet_one]; decide
  symm; refine eq_pLME_of_subMatA_transpose_mulVec_eq hJi ?_
  rw [example3_1GNEP_partialGrad_eq]
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [mulVec, dotProduct, transpose_apply, subMatA_apply]
    rw [sum_coe_pair (by decide) (fun r ↦ example3_1GNEP.matA 1 r _ *
      if r = 0 then 2 * x 1 1 else 2 * (x 1 0 + x 1 1))]
    norm_num [example3_1GNEP]; ring
  · simp only [mulVec, dotProduct, transpose_apply, subMatA_apply]
    rw [sum_coe_pair (by decide) (fun r ↦ example3_1GNEP.matA 1 r _ *
      if r = 0 then 2 * x 1 1 else 2 * (x 1 0 + x 1 1))]
    norm_num [example3_1GNEP]

/-- First component of player `1`'s partial LME on `J_2 = {0, 1}` in `example3_1GNEP`. -/
theorem example3_1_pLME_one_pair01_fst (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.pLME 1 {0, 1} x ⟨0, by decide⟩ = 2 * x 1 1 := by
  rw [example3_1_pLME_one_pair01_eq]; simp

/-- Second component of player `1`'s partial LME on `J_2 = {0, 1}` in `example3_1GNEP`. -/
theorem example3_1_pLME_one_pair01_snd (x : StrategyProfile 2 (fun _ ↦ 2)) :
    example3_1GNEP.pLME 1 {0, 1} x ⟨1, by decide⟩ = 2 * (x 1 0 + x 1 1) := by
  rw [example3_1_pLME_one_pair01_eq]; simp

/-! ### KKT slice system, unique KKT/GNE profile, multi-branch membership, and active sets -/

/-- Primary label tuple `J = ({0, 3}, {0, 1})` (`({1, 4}, {1, 2})` in 1-based indexing) for
`example3_1GNEP`. -/
def example3_5LabelTuple : LabelTuple 2 (fun _ ↦ 4) := ![{0, 3}, {0, 1}]
theorem example3_5LabelTuple_def : example3_5LabelTuple = ![{0, 3}, {0, 1}] := by rfl
@[simp] theorem example3_5LabelTuple_zero : example3_5LabelTuple 0 = {0, 3} := by rfl
@[simp] theorem example3_5LabelTuple_one : example3_5LabelTuple 1 = {0, 1} := by rfl

/-- Companion label tuple `({1, 3}, {0, 1})` (`({2, 4}, {1, 2})` in 1-based indexing). -/
def example3_5LabelTupleB : LabelTuple 2 (fun _ ↦ 4) := ![{1, 3}, {0, 1}]
theorem example3_5LabelTupleB_def : example3_5LabelTupleB = ![{1, 3}, {0, 1}] := by rfl
@[simp] theorem example3_5LabelTupleB_zero : example3_5LabelTupleB 0 = {1, 3} := by rfl
@[simp] theorem example3_5LabelTupleB_one : example3_5LabelTupleB 1 = {0, 1} := by rfl

/-- Companion label tuple `({2, 3}, {0, 1})` (`({3, 4}, {1, 2})` in 1-based indexing). -/
def example3_5LabelTupleC : LabelTuple 2 (fun _ ↦ 4) := ![{2, 3}, {0, 1}]
theorem example3_5LabelTupleC_def : example3_5LabelTupleC = ![{2, 3}, {0, 1}] := by rfl
@[simp] theorem example3_5LabelTupleC_zero : example3_5LabelTupleC 0 = {2, 3} := by rfl
@[simp] theorem example3_5LabelTupleC_one : example3_5LabelTupleC 1 = {0, 1} := by rfl

/-- Unique KKT and generalized Nash equilibrium strategy profile `((18/49, 3/49), (0, 62/49))` of
`example3_1GNEP`. -/
noncomputable def example3_5Profile : StrategyProfile 2 (fun _ ↦ 2)
  | 0 => ![18 / 49, 3 / 49]
  | 1 => ![0, 62 / 49]

theorem example3_5Profile_def :
    example3_5Profile = fun | (0 : Fin 2) => ![(18 / 49 : ℝ), 3 / 49] | 1 => ![0, 62 / 49] := by
  rfl

@[simp] theorem example3_5Profile_zero : example3_5Profile 0 = ![18 / 49, 3 / 49] := by rfl
@[simp] theorem example3_5Profile_one : example3_5Profile 1 = ![0, 62 / 49] := by rfl

private lemma strategyProfile_two_eq_iff (x y : StrategyProfile 2 (fun _ ↦ 2)) :
    x = y ↔ x 0 0 = y 0 0 ∧ x 0 1 = y 0 1 ∧ x 1 0 = y 1 0 ∧ x 1 1 = y 1 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h00, h01, h10, h11⟩ ↦
    funext (Fin.forall_fin_two.mpr
      ⟨funext (Fin.forall_fin_two.mpr ⟨h00, h01⟩), funext (Fin.forall_fin_two.mpr ⟨h10, h11⟩)⟩)⟩

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ k ↦ by fin_cases k; exacts [h0, h1, h2, h3]⟩

/-- Membership of `example3_5LabelTuple` in `example3_1GNEP.labelSet`. -/
theorem example3_5LabelTuple_mem_labelSet : example3_5LabelTuple ∈ example3_1GNEP.labelSet := by
  rw [mem_labelSet_iff]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [example3_5LabelTuple_zero, example3_1_playerLabelSet_zero]; decide
  · rw [example3_5LabelTuple_one, example3_1_playerLabelSet_one]; decide

/-- Membership of `example3_5LabelTupleB` in `example3_1GNEP.labelSet`. -/
theorem example3_5LabelTupleB_mem_labelSet : example3_5LabelTupleB ∈ example3_1GNEP.labelSet := by
  rw [mem_labelSet_iff]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [example3_5LabelTupleB_zero, example3_1_playerLabelSet_zero]; decide
  · rw [example3_5LabelTupleB_one, example3_1_playerLabelSet_one]; decide

/-- Membership of `example3_5LabelTupleC` in `example3_1GNEP.labelSet`. -/
theorem example3_5LabelTupleC_mem_labelSet : example3_5LabelTupleC ∈ example3_1GNEP.labelSet := by
  rw [mem_labelSet_iff]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [example3_5LabelTupleC_zero, example3_1_playerLabelSet_zero]; decide
  · rw [example3_5LabelTupleC_one, example3_1_playerLabelSet_one]; decide

private lemma mem_example3_1_feasibleSet_iff (x : StrategyProfile 2 (fun _ ↦ 2)) :
    x ∈ example3_1GNEP.feasibleSet ↔
      0 ≤ 2 - (x 0 0 + x 0 1) ∧ 0 ≤ x 0 ∧ 0 ≤ 2 * x 0 0 - x 1 0 + x 1 1 - 2 ∧
      0 ≤ 6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1 ∧ 0 ≤ x 1 ∧ 0 ≤ 2 - x 0 0 + x 0 1 - x 1 0 := by
  rw [mem_feasibleSet_iff_constraintSlack_nonneg, Fin.forall_fin_two,
    example3_1GNEP_constraintSlack_zero, example3_1GNEP_constraintSlack_one]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0 0, Fin.forall_fin_two.mpr ⟨h0 1, h0 2⟩, h1 0, h0 3,
    Fin.forall_fin_two.mpr ⟨h1 1, h1 2⟩, h1 3⟩, fun ⟨hf1, hx0, hf2, hf3, hx1, hf4⟩ ↦
    ⟨forall_fin4.mpr ⟨hf1, hx0 0, hx0 1, hf3⟩, forall_fin4.mpr ⟨hf2, hx1 0, hx1 1, hf4⟩⟩⟩

/-- Explicit polynomial inequality and complementarity system characterizing the KKT slice
`𝒦_J` of `example3_1GNEP` at `J = ({0, 3}, {0, 1})`. -/
theorem mem_example3_5_kktSlice_iff (x : StrategyProfile 2 (fun _ ↦ 2)) :
    x ∈ example3_1GNEP.kktSlice example3_5LabelTuple ↔
      0 ≤ 2 - (x 0 0 + x 0 1) ∧ 0 ≤ x 0 ∧ 0 ≤ 2 * x 0 0 - x 1 0 + x 1 1 - 2 ∧
      0 ≤ 6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1 ∧ 0 ≤ x 1 ∧ 0 ≤ 2 - x 0 0 + x 0 1 - x 1 0 ∧
      0 ≤ x 0 0 - 6 * x 0 1 ∧ 0 ≤ x 0 0 - x 0 1 ∧ 0 ≤ x 1 0 + x 1 1 ∧
      (x 0 0 - 6 * x 0 1) * (2 - (x 0 0 + x 0 1)) = 0 ∧
      x 1 1 * (2 * x 0 0 - x 1 0 + x 1 1 - 2) = 0 ∧
      (x 0 0 - x 0 1) * (6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1) = 0 ∧
      (x 1 0 + x 1 1) * x 1 0 = 0 := by
  rw [kktSlice_eq_of_forall_playerRank_eq example3_1_playerRank example3_5LabelTuple_mem_labelSet]
  simp only [Set.mem_sep_iff]
  constructor
  · rintro ⟨hfeas, hall⟩
    have h0 := hall 0; rw [example3_5LabelTuple_zero] at h0
    have h1 := hall 1; rw [example3_5LabelTuple_one] at h1
    rcases h0 with ⟨hp0, hs0, hperp0⟩; rcases h1 with ⟨hp1, hs1, hperp1⟩
    obtain ⟨hf1, hx0, hf2, hf3, hx1, hf4⟩ := (mem_example3_1_feasibleSet_iff x).mp hfeas
    have hmul0 := (isVecPerp_iff_forall_mul_eq_zero hp0 hs0).mp hperp0
    have hmul1 := (isVecPerp_iff_forall_mul_eq_zero hp1 hs1).mp hperp1
    have hp00 : 0 ≤ (2 / 5 : ℝ) * (x 0 0 - 6 * x 0 1) := by
      simpa [example3_1_pLME_zero_pair03_fst] using hp0 ⟨0, by decide⟩
    have hp03 : 0 ≤ (2 / 5 : ℝ) * (x 0 0 - x 0 1) := by
      simpa [example3_1_pLME_zero_pair03_snd] using hp0 ⟨3, by decide⟩
    have hp11 : 0 ≤ 2 * (x 1 0 + x 1 1) := by
      simpa [example3_1_pLME_one_pair01_snd] using hp1 ⟨1, by decide⟩
    have hc00 : (2 / 5 : ℝ) * (x 0 0 - 6 * x 0 1) * (2 - (x 0 0 + x 0 1)) = 0 := by
      simpa [example3_1_pLME_zero_pair03_fst, subConstraintSlack_apply,
        example3_1GNEP_constraintSlack_zero] using hmul0 ⟨0, by decide⟩
    have hc03 :
        (2 / 5 : ℝ) * (x 0 0 - x 0 1) * (6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1) = 0 := by
      simpa [example3_1_pLME_zero_pair03_snd, subConstraintSlack_apply,
        example3_1GNEP_constraintSlack_zero] using hmul0 ⟨3, by decide⟩
    have hc10 : 2 * x 1 1 * (2 * x 0 0 - x 1 0 + x 1 1 - 2) = 0 := by
      simpa [example3_1_pLME_one_pair01_fst, subConstraintSlack_apply,
        example3_1GNEP_constraintSlack_one] using hmul1 ⟨0, by decide⟩
    have hc11 : 2 * (x 1 0 + x 1 1) * x 1 0 = 0 := by
      simpa [example3_1_pLME_one_pair01_snd, subConstraintSlack_apply,
        example3_1GNEP_constraintSlack_one] using hmul1 ⟨1, by decide⟩
    refine ⟨hf1, hx0, hf2, hf3, hx1, hf4, by linarith, by linarith, by linarith,
      by linear_combination (5 / 2 : ℝ) * hc00, by linear_combination (1 / 2 : ℝ) * hc10,
      by linear_combination (5 / 2 : ℝ) * hc03, by linear_combination (1 / 2 : ℝ) * hc11⟩
  · rintro ⟨hf1, hx0, hf2, hf3, hx1, hf4, hg00, hg03, hg11, hc00, hc10, hc03, hc11⟩
    have hfeas := (mem_example3_1_feasibleSet_iff x).mpr ⟨hf1, hx0, hf2, hf3, hx1, hf4⟩
    have hs0 := subConstraintSlack_nonneg_of_mem_playerFeasibleSet (mem_feasibleSet_iff.mp hfeas 0)
      ({0, 3} : Finset (Fin 4))
    have hs1 := subConstraintSlack_nonneg_of_mem_playerFeasibleSet (mem_feasibleSet_iff.mp hfeas 1)
      ({0, 1} : Finset (Fin 4))
    have hp0 : 0 ≤ example3_1GNEP.pLME 0 {0, 3} x := fun k ↦ by
      rw [Pi.zero_apply, example3_1_pLME_zero_pair03_eq]; dsimp only; split_ifs <;> linarith
    have hp1 : 0 ≤ example3_1GNEP.pLME 1 {0, 1} x := fun k ↦ by
      rw [Pi.zero_apply, example3_1_pLME_one_pair01_eq]; dsimp only
      have hx11 : 0 ≤ x 1 1 := hx1 1; split_ifs <;> linarith
    refine ⟨hfeas, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [example3_5LabelTuple_zero]; refine ⟨hp0, hs0, ?_⟩
      rw [isVecPerp_iff, dotProduct, example3_1_pLME_zero_pair03_eq]
      simp only [subConstraintSlack_apply]
      rw [sum_coe_pair (by decide) (fun r ↦
        (if r = 0 then (2 / 5 : ℝ) * (x 0 0 - 6 * x 0 1) else (2 / 5 : ℝ) * (x 0 0 - x 0 1)) *
          example3_1GNEP.constraintSlack 0 x r)]
      have h30 : ¬ ((3 : Fin 4) = 0) := by decide
      simp only [h30, ↓reduceIte, example3_1GNEP_constraintSlack_zero]
      change (2 / 5 : ℝ) * (x 0 0 - 6 * x 0 1) * (2 - (x 0 0 + x 0 1)) +
        (2 / 5 : ℝ) * (x 0 0 - x 0 1) * (6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1) = 0
      linear_combination (2 / 5 : ℝ) * hc00 + (2 / 5 : ℝ) * hc03
    · rw [example3_5LabelTuple_one]; refine ⟨hp1, hs1, ?_⟩
      rw [isVecPerp_iff, dotProduct, example3_1_pLME_one_pair01_eq]
      simp only [subConstraintSlack_apply]
      rw [sum_coe_pair (by decide) (fun r ↦
        (if r = 0 then 2 * x 1 1 else 2 * (x 1 0 + x 1 1)) * example3_1GNEP.constraintSlack 1 x r)]
      have h10 : ¬ ((1 : Fin 4) = 0) := by decide
      simp only [h10, ↓reduceIte, example3_1GNEP_constraintSlack_one]
      change 2 * x 1 1 * (2 * x 0 0 - x 1 0 + x 1 1 - 2) + 2 * (x 1 0 + x 1 1) * x 1 0 = 0
      linear_combination 2 * hc10 + 2 * hc11

/-- The KKT slice `𝒦_J` of `example3_1GNEP` at `J = ({0, 3}, {0, 1})` is the singleton
`{((18/49, 3/49), (0, 62/49))}`. -/
theorem example3_5_kktSlice_eq_singleton :
    example3_1GNEP.kktSlice example3_5LabelTuple = {example3_5Profile} := by
  ext x; rw [Set.mem_singleton_iff, mem_example3_5_kktSlice_iff]
  constructor
  · rintro ⟨hf1, hx0, hf2, hf3, hx1, -, hg00, -, -, hc00, hc10, hc03, hc11⟩
    have hx00 : 0 ≤ x 0 0 := hx0 0; have hx01 : 0 ≤ x 0 1 := hx0 1
    have hx10 : 0 ≤ x 1 0 := hx1 0; have hx11 : 0 ≤ x 1 1 := hx1 1
    have hx10_zero : x 1 0 = 0 := by rcases mul_eq_zero.mp hc11 with hsum | h0 <;> linarith
    have hx11_pos : 0 < x 1 1 := by
      by_contra hnot
      have hx11_zero : x 1 1 = 0 := by linarith
      have heq01 : x 0 0 - x 0 1 = 0 := (mul_eq_zero.mp hc03).resolve_right (by linarith)
      linarith
    have hact10 := (mul_eq_zero.mp hc10).resolve_left (ne_of_gt hx11_pos)
    have hrel0 := (mul_eq_zero.mp hc00).resolve_right (by linarith)
    have hact03 := (mul_eq_zero.mp hc03).resolve_left (by linarith)
    rw [strategyProfile_two_eq_iff]
    simp only [example3_5Profile_zero, example3_5Profile_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro rfl
    simp only [example3_5Profile_zero, example3_5Profile_one, Pi.le_def, Pi.zero_apply,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- The full KKT set `𝒦` of `example3_1GNEP` is the singleton `{((18/49, 3/49), (0, 62/49))}`. -/
theorem example3_5_kktSet_eq_singleton :
    example3_1GNEP.kktSet = {example3_5Profile} := by
  apply Set.Subset.antisymm
  · intro x hx; rw [Set.mem_singleton_iff]
    obtain ⟨lam0, hkkt0⟩ := (isPlayerKKT_def _ _ _).mp ((mem_kktSet_iff.mp hx).2 0)
    obtain ⟨lam1, hkkt1⟩ := (isPlayerKKT_def _ _ _).mp ((mem_kktSet_iff.mp hx).2 1)
    rcases isPlayerKKTWith_iff_eq.mp hkkt0 with ⟨hgrad0, hlam0, hslack0, hperp0⟩
    rcases isPlayerKKTWith_iff_eq.mp hkkt1 with ⟨hgrad1, hlam1, hslack1, hperp1⟩
    have hcompl0 := (isVecPerp_iff_forall_mul_eq_zero hlam0 hslack0).mp (isVecPerp_iff.mpr hperp0)
    have hcompl1 := (isVecPerp_iff_forall_mul_eq_zero hlam1 hslack1).mp (isVecPerp_iff.mpr hperp1)
    rw [example3_1GNEP_partialGrad_eq] at hgrad0 hgrad1
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mulVec, dotProduct, transpose_apply, Fin.sum_univ_four] at hgrad0 hgrad1
    norm_num [example3_1GNEP] at hgrad0 hgrad1
    rcases hgrad0 with ⟨hs00, hs01⟩; rcases hgrad1 with ⟨hs10, hs11⟩
    rw [example3_1GNEP_constraintSlack_zero] at hslack0 hcompl0
    rw [example3_1GNEP_constraintSlack_one] at hslack1 hcompl1
    obtain ⟨hf00, hf01, hf02, hf03⟩ :
        0 ≤ 2 - (x 0 0 + x 0 1) ∧ 0 ≤ x 0 0 ∧ 0 ≤ x 0 1 ∧
          0 ≤ 6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1 :=
      ⟨hslack0 0, hslack0 1, hslack0 2, hslack0 3⟩
    obtain ⟨hf10, hf11, hf12⟩ : 0 ≤ 2 * x 0 0 - x 1 0 + x 1 1 - 2 ∧ 0 ≤ x 1 0 ∧ 0 ≤ x 1 1 :=
      ⟨hslack1 0, hslack1 1, hslack1 2⟩
    obtain ⟨hc00, hc01, hc02, hc03⟩ :
        lam0 0 * (2 - (x 0 0 + x 0 1)) = 0 ∧ lam0 1 * x 0 0 = 0 ∧ lam0 2 * x 0 1 = 0 ∧
          lam0 3 * (6 * x 0 0 + x 0 1 - (x 1 0 + x 1 1) - 1) = 0 :=
      ⟨hcompl0 0, hcompl0 1, hcompl0 2, hcompl0 3⟩
    obtain ⟨hc10, hc11, hc12⟩ :
        lam1 0 * (2 * x 0 0 - x 1 0 + x 1 1 - 2) = 0 ∧ lam1 1 * x 1 0 = 0 ∧
          lam1 2 * x 1 1 = 0 := ⟨hcompl1 0, hcompl1 1, hcompl1 2⟩
    obtain ⟨hl00, hl01, hl02, hl03, hl10, hl13⟩ :
        0 ≤ lam0 0 ∧ 0 ≤ lam0 1 ∧ 0 ≤ lam0 2 ∧ 0 ≤ lam0 3 ∧ 0 ≤ lam1 0 ∧ 0 ≤ lam1 3 :=
      ⟨hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam1 0, hlam1 3⟩
    have hx10_zero : x 1 0 = 0 := by
      by_contra hne
      have := (mul_eq_zero.mp hc11).resolve_right hne
      have := lt_of_le_of_ne hf11 (Ne.symm hne); linarith
    have hcone0 : 6 * x 0 1 ≤ x 0 0 := by
      by_cases hx01_zero : x 0 1 = 0
      · linarith
      · have := (mul_eq_zero.mp hc02).resolve_right hx01_zero; linarith
    have hx11_pos : 0 < x 1 1 := by
      by_contra hnot
      have hx11_zero : x 1 1 = 0 := by linarith
      have := (mul_eq_zero.mp hc01).resolve_right (by linarith)
      have := (mul_eq_zero.mp hc03).resolve_right (by linarith); linarith
    have hl12_zero := (mul_eq_zero.mp hc12).resolve_right (ne_of_gt hx11_pos)
    have hact10 := (mul_eq_zero.mp hc10).resolve_left (by linarith)
    have hl00_zero := (mul_eq_zero.mp hc00).resolve_right (by linarith)
    have hx00_ne : x 0 0 ≠ 0 := fun h ↦ by linarith
    have hl01_zero := (mul_eq_zero.mp hc01).resolve_right hx00_ne
    have hl03_pos : 0 < lam0 3 := by have := lt_of_le_of_ne hf01 (Ne.symm hx00_ne); linarith
    have hl02_zero := (mul_eq_zero.mp hc02).resolve_right (by linarith)
    have hact03 := (mul_eq_zero.mp hc03).resolve_left (ne_of_gt hl03_pos)
    rw [strategyProfile_two_eq_iff]
    simp only [example3_5Profile_zero, example3_5Profile_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [← example3_5_kktSlice_eq_singleton]
    exact kktSlice_subset_kktSet example3_1GNEP example3_5LabelTuple

/-- The generalized Nash equilibrium set `𝒮` of `example3_1GNEP` is the singleton
`{((18/49, 3/49), (0, 62/49))}`. -/
theorem example3_5_gneSet_eq_singleton : example3_1GNEP.gneSet = {example3_5Profile} := by
  rw [gneSet_eq_kktSet_of_isConvexGNEP example3_1GNEP_isConvexGNEP, example3_5_kktSet_eq_singleton]

private lemma isPlayerPLMEKKTAt_zero_pair_three {a : Fin 4} (ha3 : a ≠ 3)
    (hJi : ({a, 3} : Finset (Fin 4)) ∈ example3_1GNEP.playerLabelSet 0) :
    example3_1GNEP.IsPlayerPLMEKKTAt 0 {a, 3} example3_5Profile := by
  have hp_mem : example3_5Profile ∈ example3_1GNEP.kktSlice example3_5LabelTuple := by
    rw [example3_5_kktSlice_eq_singleton]; exact Set.mem_singleton _
  have hfeas := kktSlice_subset_feasibleSet example3_1GNEP example3_5LabelTuple hp_mem
  have hsub :
      (example3_1GNEP.subMatA 0 {a, 3})ᵀ *ᵥ
          (fun k : ({a, 3} : Finset (Fin 4)) ↦ if k.1 = 3 then (6 / 49 : ℝ) else 0) =
        example3_1GNEP.partialGrad 0 example3_5Profile := by
    rw [example3_1GNEP_partialGrad_eq]
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      · simp only [mulVec, dotProduct, transpose_apply, subMatA_apply]
        rw [sum_coe_pair ha3 (fun r ↦ example3_1GNEP.matA 0 r _ *
          if r = 3 then (6 / 49 : ℝ) else 0)]
        simp only [ha3, ↓reduceIte, mul_zero, zero_add]; norm_num [example3_1GNEP]
  have hp_eq := (eq_pLME_of_subMatA_transpose_mulVec_eq hJi hsub).symm
  rw [isPlayerPLMEKKTAt_def, hp_eq]
  refine ⟨hsub.symm, fun k ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> norm_num,
    subConstraintSlack_nonneg_of_mem_playerFeasibleSet (mem_feasibleSet_iff.mp hfeas 0)
      ({a, 3} : Finset (Fin 4)), ?_⟩
  rw [isVecPerp_iff, dotProduct]; simp only [subConstraintSlack_apply]
  rw [sum_coe_pair ha3 (fun r ↦
    (if r = 3 then (6 / 49 : ℝ) else 0) * example3_1GNEP.constraintSlack 0 example3_5Profile r)]
  simp only [ha3, ↓reduceIte, zero_mul, zero_add, example3_1GNEP_constraintSlack_zero]; norm_num

/-- The unique GNE `example3_5Profile` also belongs to the companion KKT slice `𝒦_J` for
`J = ({1, 3}, {0, 1})`. -/
theorem example3_5Profile_mem_kktSlice_B :
    example3_5Profile ∈ example3_1GNEP.kktSlice example3_5LabelTupleB := by
  have hp_mem : example3_5Profile ∈ example3_1GNEP.kktSlice example3_5LabelTuple := by
    rw [example3_5_kktSlice_eq_singleton]; exact Set.mem_singleton _
  rcases mem_kktSlice_iff.mp hp_mem with ⟨hfeas, hkkt⟩
  refine mem_kktSlice_iff.mpr ⟨hfeas, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [example3_5LabelTupleB_zero]
    exact isPlayerPLMEKKTAt_zero_pair_three (by decide)
      (mem_labelSet_iff.mp example3_5LabelTupleB_mem_labelSet 0)
  · have h1 := hkkt 1; rw [example3_5LabelTuple_one] at h1; rwa [example3_5LabelTupleB_one]

/-- The unique GNE `example3_5Profile` also belongs to the companion KKT slice `𝒦_J` for
`J = ({2, 3}, {0, 1})`. -/
theorem example3_5Profile_mem_kktSlice_C :
    example3_5Profile ∈ example3_1GNEP.kktSlice example3_5LabelTupleC := by
  have hp_mem : example3_5Profile ∈ example3_1GNEP.kktSlice example3_5LabelTuple := by
    rw [example3_5_kktSlice_eq_singleton]; exact Set.mem_singleton _
  rcases mem_kktSlice_iff.mp hp_mem with ⟨hfeas, hkkt⟩
  refine mem_kktSlice_iff.mpr ⟨hfeas, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [example3_5LabelTupleC_zero]
    exact isPlayerPLMEKKTAt_zero_pair_three (by decide)
      (mem_labelSet_iff.mp example3_5LabelTupleC_mem_labelSet 0)
  · have h1 := hkkt 1; rw [example3_5LabelTuple_one] at h1; rwa [example3_5LabelTupleC_one]

/-- Player `0`'s active constraint index set at `example3_5Profile` is `{3}`. -/
theorem example3_5_activeConstraintSet_zero :
    example3_1GNEP.activeConstraintSet 0 example3_5Profile = {3} := by
  ext k; rw [mem_activeConstraintSet_iff, example3_1GNEP_constraintSlack_zero]
  fin_cases k <;> norm_num

/-- Player `1`'s active constraint index set at `example3_5Profile` is `{0, 1}`. -/
theorem example3_5_activeConstraintSet_one :
    example3_1GNEP.activeConstraintSet 1 example3_5Profile = {0, 1} := by
  ext k; rw [mem_activeConstraintSet_iff, example3_1GNEP_constraintSlack_one]
  fin_cases k <;> norm_num

/-- Combined active constraint sets `Ĵ_1 = {3} ⊂ J_1 = {0, 3}` and `Ĵ_2 = {0, 1}` at
`example3_5Profile`. -/
theorem example3_5_activeConstraintSets :
    example3_1GNEP.activeConstraintSet 0 example3_5Profile = {3} ∧
      example3_1GNEP.activeConstraintSet 1 example3_5Profile = {0, 1} ∧
      example3_1GNEP.activeConstraintSet 0 example3_5Profile ⊂ example3_5LabelTuple 0 := by
  refine ⟨example3_5_activeConstraintSet_zero, example3_5_activeConstraintSet_one, ?_⟩
  rw [example3_5_activeConstraintSet_zero, example3_5LabelTuple_zero]; decide

/-! ### Quartic polynomial convexity criterion for structured GNEP objectives -/

/-- Quartic polynomial objective `f(x) = cᵀ x + xᵀ G x + (x^{[2]})ᵀ H x^{[2]}` where
`x^{[2]} = (x_j²)_{j ∈ ι}` denotes the entrywise square of `x`. -/
def quarticRandomObj {ι : Type*} [Fintype ι] (c : ι → ℝ) (G H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (c ⬝ᵥ x) + (x ⬝ᵥ (G *ᵥ x)) + ((fun j ↦ (x j) ^ 2) ⬝ᵥ (H *ᵥ (fun j ↦ (x j) ^ 2)))

theorem quarticRandomObj_def {ι : Type*} [Fintype ι] (c : ι → ℝ) (G H : Matrix ι ι ℝ) :
    quarticRandomObj c G H = fun x ↦
      (c ⬝ᵥ x) + (x ⬝ᵥ (G *ᵥ x)) + ((fun j ↦ (x j) ^ 2) ⬝ᵥ (H *ᵥ (fun j ↦ (x j) ^ 2))) := by
  rfl

@[simp]
theorem quarticRandomObj_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (G H : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    quarticRandomObj c G H x =
      (c ⬝ᵥ x) + (x ⬝ᵥ (G *ᵥ x)) + ((fun j ↦ (x j) ^ 2) ⬝ᵥ (H *ᵥ (fun j ↦ (x j) ^ 2))) := by
  rfl

private lemma quad_convex_ineq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (u v : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • u + b • v) ⬝ᵥ (M *ᵥ (a • u + b • v)) ≤ a * (u ⬝ᵥ (M *ᵥ u)) + b * (v ⬝ᵥ (M *ᵥ v)) := by
  have hpsd : 0 ≤ (u - v) ⬝ᵥ (M *ᵥ (u - v)) := by simpa using hM.dotProduct_mulVec_nonneg (u - v)
  have hdiff : a * (u ⬝ᵥ (M *ᵥ u)) + b * (v ⬝ᵥ (M *ᵥ v)) -
      (a • u + b • v) ⬝ᵥ (M *ᵥ (a • u + b • v)) = a * b * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
    calc
      _ = (a + b) * (a * (u ⬝ᵥ (M *ᵥ u)) + b * (v ⬝ᵥ (M *ᵥ v))) -
            (a • u + b • v) ⬝ᵥ (M *ᵥ (a • u + b • v)) := by rw [hab, one_mul]
      _ = a * b * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
            simp only [mulVec_add, mulVec_smul, mulVec_sub, add_dotProduct, dotProduct_add,
              smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul]; ring
  have := mul_nonneg (mul_nonneg ha hb) hpsd
  linarith

/-- If `G` is positive semidefinite and `H` is positive semidefinite with nonnegative entries, then
the quartic polynomial `x ↦ cᵀ x + xᵀ G x + (x^{[2]})ᵀ H x^{[2]}` is convex on `ι → ℝ`. -/
theorem convexOn_univ_quarticRandomObj {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {G H : Matrix ι ι ℝ} (hG : G.PosSemidef) (hH : H.PosSemidef)
    (hH_nonneg : ∀ i j : ι, 0 ≤ H i j) :
    ConvexOn ℝ Set.univ (quarticRandomObj c G H) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quarticRandomObj_apply, smul_eq_mul]
  have hlin : c ⬝ᵥ (a • x + b • y) = a * (c ⬝ᵥ x) + b * (c ⬝ᵥ y) := by
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hquad := quad_convex_ineq hG x y ha hb hab
  let sx : ι → ℝ := fun j ↦ (x j) ^ 2
  let sy : ι → ℝ := fun j ↦ (y j) ^ 2
  let sz : ι → ℝ := fun j ↦ ((a • x + b • y) j) ^ 2
  let w : ι → ℝ := a • sx + b • sy
  have hH_w := quad_convex_ineq hH sx sy ha hb hab
  have hsz_le_w : ∀ j : ι, sz j ≤ w j := fun j ↦ by
    dsimp only [sz, w, sx, sy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : a * (x j) ^ 2 + b * (y j) ^ 2 - (a * x j + b * y j) ^ 2 =
        a * b * (x j - y j) ^ 2 := by
      calc
        _ = (a + b) * (a * (x j) ^ 2 + b * (y j) ^ 2) - (a * x j + b * y j) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (x j - y j) ^ 2 := by ring
    have := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x j - y j)); linarith
  have hw_nonneg : ∀ j : ι, 0 ≤ w j := fun j ↦ le_trans (sq_nonneg _) (hsz_le_w j)
  have hmon : sz ⬝ᵥ (H *ᵥ sz) ≤ w ⬝ᵥ (H *ᵥ w) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hprod := mul_le_mul (hsz_le_w i) (hsz_le_w j) (sq_nonneg _) (hw_nonneg i)
    have := mul_le_mul_of_nonneg_left hprod (hH_nonneg i j); linarith
  have hquart := le_trans hmon hH_w
  dsimp only [sx, sy, sz] at hquart; linarith

/-- Any quasi-linear GNEP whose player objectives take the quartic form
`f_i(x) = c_iᵀ x + xᵀ G_i x + (x^{[2]})ᵀ H_i x^{[2]}` with `G_i ⪰ 0`, `H_i ⪰ 0`, and entrywise
nonnegative `H_i` is a convex GNEP. -/
theorem isConvexGNEP_of_evalObj_eq_quarticRandomObj {N : ℕ} {n m : Fin N → ℕ}
    {P : QuasiLinearGNEP N n m}
    (c : Fin N → StrategyIdx N n → ℝ)
    (G H : Fin N → Matrix (StrategyIdx N n) (StrategyIdx N n) ℝ)
    (hG : ∀ i, (G i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hH_nonneg : ∀ i a b, 0 ≤ H i a b)
    (hobj : ∀ i x, P.evalObj i x = quarticRandomObj (c i) (G i) (H i) (flatStrategy x)) :
    P.IsConvexGNEP := by
  rw [isConvexGNEP_def]; intro i x _
  refine ⟨convex_playerFeasibleSet P i x, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hcvx := convexOn_univ_quarticRandomObj (c i) (hG i) (hH i) (hH_nonneg i)
  have hflat :
      flatStrategy (Function.update x i (a • u + b • v)) =
        a • flatStrategy (Function.update x i u) + b • flatStrategy (Function.update x i v) := by
    ext ⟨k, j⟩
    by_cases hki : k = i
    · subst hki; simp [smul_eq_mul]
    · simp only [flatStrategy_apply, Function.update_of_ne hki, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc
        x k j = (a + b) * x k j := by rw [hab, one_mul]
        _ = a * x k j + b * x k j := by ring
  simpa only [hobj, hflat] using hcvx.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end Papers.arxiv_2405_03926
