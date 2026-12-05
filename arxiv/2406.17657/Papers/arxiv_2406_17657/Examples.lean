module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Robertson, "A Multidimensional Rado
   Theorem", arXiv:2406.17657, https://arxiv.org/abs/2406.17657v1, DOI:
   https://doi.org/10.1016/j.aam.2026.103050. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17657.OffDiagRado

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Multidimensional Rado Examples and the Exact `n = 9` Schur--AP Threshold

This module formalizes the mixed linear vector system examples and motivating question of Aaron
Robertson's *A Multidimensional Rado Theorem* (`arXiv:2406.17657`) inside
`namespace Papers.arxiv_2406_17657`:

1. **Mixed 3D Example (`mixed3DRank`, `mixed3DMatrices`, `mixed3D_example_counting`,
   `mixed3D_example_pnat`, `mixed3D_example_int`)**: Section 3.3's 3-dimensional configuration
   combining a `4`-variable generalized Schur equation, `y₁ - y₂ - y₃ + y₄ = 0`, and a `4`-term
   arithmetic progression, yielding `c * N ^ 10 * (1 + f N)` monochromatic point-sets in
   `{1, ..., N}^3` and existential solvability in `(ℕ+)^3` and `ℤ^3`.
2. **2D Schur--AP System (`schurAP2DRank`, `schurAP2DMatrices`, `schurAP2D_example_counting`,
   `exists_mono_schur_arithProg3_pnat`)**: Section 1's `2`-dimensional system combining a Schur
   triple `(a, b, a + b)` in the first coordinate with a `3`-term arithmetic progression
   `(x, x + d, x + 2d)` in the second coordinate, yielding `c * N ^ 5 * (1 + f N)` monochromatic
   point-sets in `{1, ..., N}^2`.
3. **Motivating Question and Exact `n = 9` Threshold (`HasMonoSchurAP`,
   `hasMonoSchurAP_iff_exists_pnat`, `IsSchurAPRamsey`, `not_isSchurAPRamsey_of_le_eight`,
   `isSchurAPRamsey_nine`, `schurAP_ramsey_min_eq_nine`, `exists_min_schur_arithProg3`)**:
   affirmative resolution of the motivating question and exact evaluation `n = 9` via
   `Nat.twoThreeLowerColoring` (`n ≤ 8`) and a short two-branch forcing argument (`n = 9`).

## Main declarations

- `mixed3DRank`, `mixed3DMatrices`, `mixed3D_example_counting`, `mixed3D_example_pnat`,
  `mixed3D_example_int`: Section 3.3 mixed 3D system.
- `schurAP2DRank`, `schurAP2DMatrices`, `schurAP2D_example_counting`,
  `exists_mono_schur_arithProg3_pnat`: Section 1 2D Schur-AP system.
- `HasMonoSchurAP`, `hasMonoSchurAP_iff_exists_pnat`, `IsSchurAPRamsey`,
  `not_isSchurAPRamsey_of_le_eight`, `isSchurAPRamsey_nine`, `schurAP_ramsey_min_eq_nine`,
  `exists_min_schur_arithProg3`: motivating question and exact `n = 9` threshold.

## Source correspondence

Corresponds to `MultidimRadoAIC.tex`:
- Section 1 motivating question and 2D example: `schurAP2D_example_counting`,
  `exists_mono_schur_arithProg3_pnat`, `exists_min_schur_arithProg3`.
- Section 3.3 3D example: `mixed3D_example_counting`, `mixed3D_example_pnat`,
  `mixed3D_example_int`.
- Section 3.3 final `n = 9` theorem: `HasMonoSchurAP`, `hasMonoSchurAP_iff_exists_pnat`,
  `IsSchurAPRamsey`, `not_isSchurAPRamsey_of_le_eight`, `isSchurAPRamsey_nine`,
  `schurAP_ramsey_min_eq_nine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17657

open Finset Matrix Combinatorics
open scoped BigOperators

/-! ### 1. Mixed 3D and 2D Linear Vector System Examples -/

section MixedExamples

/-- Row-count vector `(1, 1, 3)` for the Section 3.3 mixed 3D linear vector system. -/
abbrev mixed3DRank : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3

/-- The three-coordinate matrix family for Section 3.3's mixed 3D example. -/
def mixed3DMatrices : ∀ j : Fin 3, Matrix (Fin (mixed3DRank j)) (Fin 5) ℤ
  | ⟨0, _⟩ => Matrix.of fun _ j ↦ match j.1 with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | _ => 0
  | ⟨1, _⟩ => Matrix.of fun _ j ↦ match j.1 with
      | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | _ => 0
  | ⟨2, _⟩ => Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => -1 | 0, 1 => 1 | 0, 4 => -1
      | 1, 1 => -1 | 1, 2 => 1 | 1, 4 => -1
      | 2, 2 => -1 | 2, 3 => 1 | 2, 4 => -1
      | _, _ => 0

private lemma mixed3DMatrices_rank (j : Fin 3) :
    ((mixed3DMatrices j).map (Int.cast : ℤ → ℚ)).rank = mixed3DRank j := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · refine le_antisymm
        (by simpa [mixed3DRank] using
          Matrix.rank_le_card_height ((mixed3DMatrices 0).map (Int.cast : ℤ → ℚ))) ?_
    have htop : LinearMap.range ((mixed3DMatrices 0).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro y _; refine ⟨![y 0, 0, 0, 0, 0], ?_⟩
      ext r; rw [Fin.eq_zero r]
      simp [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five]
    change 1 ≤ ((mixed3DMatrices 0).map (Int.cast : ℤ → ℚ)).rank
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
  · refine le_antisymm
        (by simpa [mixed3DRank] using
          Matrix.rank_le_card_height ((mixed3DMatrices 1).map (Int.cast : ℤ → ℚ))) ?_
    have htop : LinearMap.range ((mixed3DMatrices 1).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro y _; refine ⟨![y 0, 0, 0, 0, 0], ?_⟩
      ext r; rw [Fin.eq_zero r]
      simp [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five]
    change 1 ≤ ((mixed3DMatrices 1).map (Int.cast : ℤ → ℚ)).rank
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
  · refine le_antisymm
        (by simpa [mixed3DRank] using
          Matrix.rank_le_card_height ((mixed3DMatrices 2).map (Int.cast : ℤ → ℚ))) ?_
    have htop : LinearMap.range ((mixed3DMatrices 2).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro y _
      refine ⟨![-y 0 - y 1 - y 2, -y 1 - y 2, -y 2, 0, 0], ?_⟩
      ext r
      rcases (by fin_cases r <;> simp [Fin.ext_iff] : r = 0 ∨ r = 1 ∨ r = 2) with
          rfl | rfl | rfl <;>
        simp [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five]; ring
    change 3 ≤ ((mixed3DMatrices 2).map (Int.cast : ℤ → ℚ)).rank
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]

private lemma mixed3DMatrices_columnsCond (j : Fin 3) :
    ColumnsCondRenumbered (mixed3DMatrices j) := by
  rw [columnsCondRenumbered_iff_satisfiesColumnsCondition, satisfiesColumnsCondition_iff]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · let AQ := (mixed3DMatrices 0).map (Int.cast : ℤ → ℚ)
    let B : Fin 3 → Finset (Fin 5) := ![{0, 3, 4}, {1}, {2}]
    refine ⟨3, B, ?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s <;> simp [B]
    · intro s₁ s₂ hne c hc₁ hc₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [B]
    · intro c; fin_cases c
      · exact ⟨0, by simp [B]⟩
      · exact ⟨1, by simp [B]⟩
      · exact ⟨2, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
    · intro s
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · have h0 : ∑ c ∈ B 0, AQ.col c = 0 := by
          ext r; rw [Fin.eq_zero r]
          have hset : B 0 = {0, 3, 4} := rfl
          rw [hset, sum_insert (by decide), sum_pair (by decide)]
          simp [AQ, mixed3DMatrices]
        rw [h0]; exact Submodule.zero_mem _
      · have hmem : AQ.col 0 ∈ {v | ∃ u < (1 : Fin 3), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 0, by simp [B], rfl⟩
        have hcol : ∑ c ∈ B 1, AQ.col c = AQ.col 0 := by
          ext r; rw [Fin.eq_zero r]; simp [B, AQ, mixed3DMatrices]
        rw [hcol]; exact Submodule.subset_span hmem
      · have hmem : AQ.col 0 ∈ {v | ∃ u < (2 : Fin 3), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 0, by simp [B], rfl⟩
        have hcol : ∑ c ∈ B 2, AQ.col c = AQ.col 0 := by
          ext r; rw [Fin.eq_zero r]; simp [B, AQ, mixed3DMatrices]
        rw [hcol]; exact Submodule.subset_span hmem
  · let AQ := (mixed3DMatrices 1).map (Int.cast : ℤ → ℚ)
    let B : Fin 3 → Finset (Fin 5) := ![{0, 1}, {2, 3}, {4}]
    refine ⟨3, B, ?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s <;> simp [B]
    · intro s₁ s₂ hne c hc₁ hc₂
      fin_cases s₁ <;> fin_cases s₂ <;> simp_all [B] <;> omega
    · intro c; fin_cases c
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨1, by simp [B]⟩
      · exact ⟨1, by simp [B]⟩
      · exact ⟨2, by simp [B]⟩
    · intro s
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · have h0 : ∑ c ∈ B 0, AQ.col c = 0 := by
          ext r; rw [Fin.eq_zero r]
          have hset : B 0 = {0, 1} := rfl
          rw [hset, sum_pair (by decide)]
          simp [AQ, mixed3DMatrices]
        rw [h0]; exact Submodule.zero_mem _
      · have h0 : ∑ c ∈ B 1, AQ.col c = 0 := by
          ext r; rw [Fin.eq_zero r]
          have hset : B 1 = {2, 3} := rfl
          rw [hset, sum_pair (by decide)]
          simp [AQ, mixed3DMatrices]
        rw [h0]; exact Submodule.zero_mem _
      · have h0 : ∑ c ∈ B 2, AQ.col c = 0 := by
          ext r; rw [Fin.eq_zero r]; simp [B, AQ, mixed3DMatrices]
        rw [h0]; exact Submodule.zero_mem _
  · let AQ := (mixed3DMatrices 2).map (Int.cast : ℤ → ℚ)
    let B : Fin 2 → Finset (Fin 5) := ![{0, 1, 2, 3}, {4}]
    refine ⟨2, B, ?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s <;> simp [B]
    · intro s₁ s₂ hne c hc₁ hc₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [B]
    · intro c; fin_cases c
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨1, by simp [B]⟩
    · intro s
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
      · have h0 : ∑ c ∈ B 0, AQ.col c = 0 := by
          have hset : B 0 = {0, 1, 2, 3} := rfl
          rw [hset, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
          ext r
          rcases (by fin_cases r <;> simp [Fin.ext_iff] : r = 0 ∨ r = 1 ∨ r = 2) with
              rfl | rfl | rfl <;>
            simp [AQ, mixed3DMatrices]
        rw [h0]; exact Submodule.zero_mem _
      · have hmem0 : AQ.col 0 ∈ {v | ∃ u < (1 : Fin 2), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 0, by simp [B], rfl⟩
        have hmem1 : AQ.col 1 ∈ {v | ∃ u < (1 : Fin 2), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 1, by simp [B], rfl⟩
        have hmem2 : AQ.col 2 ∈ {v | ∃ u < (1 : Fin 2), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 2, by simp [B], rfl⟩
        have hcol : ∑ c ∈ B 1, AQ.col c =
            (3 : ℚ) • AQ.col 0 + (2 : ℚ) • AQ.col 1 + (1 : ℚ) • AQ.col 2 := by
          ext r
          rcases (by fin_cases r <;> simp [Fin.ext_iff] : r = 0 ∨ r = 1 ∨ r = 2) with
              rfl | rfl | rfl <;>
            simp [B, AQ, mixed3DMatrices] <;> norm_num
        rw [hcol]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span hmem0))
          (Submodule.smul_mem _ _ (Submodule.subset_span hmem1)))
          (Submodule.smul_mem _ _ (Submodule.subset_span hmem2))

/-- Quantitative counting bound for the Section 3.3 mixed 3D example: at least
`c * N ^ 10 * (1 + f N)` monochromatic ordered `5`-tuples and point-sets in `{1, ..., N}^3`. -/
theorem mixed3D_example_counting {r : ℕ} (hr : 1 ≤ r) :
    ∃ (c : ℝ) (f : ℕ → ℝ), 0 < c ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (N : ℕ) (χ : (Fin 3 → ↥(Icc 1 N)) → Fin r),
        c * (N : ℝ) ^ 10 * (1 + f N) ≤ #(monoVectorSols mixed3DRank mixed3DMatrices N χ) ∧
        c * (N : ℝ) ^ 10 * (1 + f N) ≤ #(monoPointSets mixed3DRank mixed3DMatrices N χ) := by
  have hexp : ∑ j : Fin 3, (5 - mixed3DRank j) = 10 := by
    rw [Fin.sum_univ_three]; rfl
  simpa [hexp] using offDiag_multidim_rado_theorem hr mixed3DRank mixed3DMatrices
    mixed3DMatrices_rank mixed3DMatrices_columnsCond

/-- **Mixed 3D Example (`(ℕ+)^3` form)**: every `r`-coloring (`1 ≤ r`) of `(ℕ+)^3` admits
`a, d, x₁, x₂, x₃, y₁, y₂, y₃, y₄ ∈ ℕ+` with `y₄ = y₃ + y₂ - y₁` in `ℤ` such that
`(x₁, y₁, a)`, `(x₂, y₂, a + d)`, `(x₃, y₃, a + 2d)`, and `(x₁ + x₂ + x₃, y₄, a + 3d)` are
monochromatic. -/
theorem mixed3D_example_pnat {r : ℕ} (hr : 1 ≤ r) (χ : (Fin 3 → ℕ+) → Fin r) :
    ∃ (c : Fin r) (a d x₁ x₂ x₃ y₁ y₂ y₃ y₄ : ℕ+),
      (y₄ : ℤ) = (y₃ : ℤ) + (y₂ : ℤ) - (y₁ : ℤ) ∧
      χ ![x₁, y₁, a] = c ∧
      χ ![x₂, y₂, a + d] = c ∧
      χ ![x₃, y₃, a + 2 * d] = c ∧
      χ ![x₁ + x₂ + x₃, y₄, a + 3 * d] = c := by
  obtain ⟨c₀, f, hc₀, hf, hbound⟩ := mixed3D_example_counting hr
  rw [Metric.tendsto_atTop] at hf
  obtain ⟨N₁, hN₁⟩ := hf (1 / 2) (by norm_num)
  let N : ℕ := max 1 N₁
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hf_ge : (1 / 2 : ℝ) ≤ 1 + f N := by
    have hdist := hN₁ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  let χN : (Fin 3 → ↥(Icc 1 N)) → Fin r :=
    fun v ↦ χ fun j ↦ ⟨(v j).1, (mem_Icc.mp (v j).2).1⟩
  have h1 := (hbound N χN).1
  have hpos_card : 0 < #(monoVectorSols mixed3DRank mixed3DMatrices N χN) := by
    have hpos_real : (0 : ℝ) < c₀ * (N : ℝ) ^ 10 * (1 + f N) := by positivity
    exact_mod_cast hpos_real.trans_le h1
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos_card
  rcases mem_monoVectorSols_iff.mp hp with ⟨⟨c, hc⟩, hsol⟩
  let val (i : Fin 5) (j : Fin 3) : ℕ+ := ⟨(p i j).1, (mem_Icc.mp (p i j).2).1⟩
  have hcol_eq : ∀ i : Fin 5, χ (val i) = c := fun i ↦ by simpa [χN, val] using hc i
  have hx_eq : val 3 0 = val 0 0 + val 1 0 + val 2 0 := by
    have h0 := congrFun (hsol 0) 0
    simp only [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Pi.zero_apply] at h0
    norm_num at h0
    apply PNat.coe_injective
    simp only [PNat.add_coe]
    change (p 3 0).1 = (p 0 0).1 + (p 1 0).1 + (p 2 0).1
    omega
  have hy_eq : (val 3 1 : ℤ) = (val 2 1 : ℤ) + (val 1 1 : ℤ) - (val 0 1 : ℤ) := by
    have h1' := congrFun (hsol 1) 0
    simp only [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Pi.zero_apply] at h1'
    norm_num at h1'
    change ((p 3 1).1 : ℤ) = ((p 2 1).1 : ℤ) + ((p 1 1).1 : ℤ) - ((p 0 1).1 : ℤ)
    omega
  have ha1 : val 1 2 = val 0 2 + val 4 2 := by
    have h2 := congrFun (hsol 2) 0
    simp only [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Pi.zero_apply] at h2
    norm_num at h2
    apply PNat.coe_injective
    simp only [PNat.add_coe]
    change (p 1 2).1 = (p 0 2).1 + (p 4 2).1
    omega
  have ha2 : val 2 2 = val 0 2 + 2 * val 4 2 := by
    have h2 := congrFun (hsol 2) 1
    simp only [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Pi.zero_apply] at h2
    norm_num at h2
    have ha1_val : (p 1 2).1 = (p 0 2).1 + (p 4 2).1 := congrArg PNat.val ha1
    apply PNat.coe_injective
    simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
    change (p 2 2).1 = (p 0 2).1 + 2 * (p 4 2).1
    omega
  have ha3 : val 3 2 = val 0 2 + 3 * val 4 2 := by
    have h2 := congrFun (hsol 2) 2
    simp only [mixed3DMatrices, mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Pi.zero_apply] at h2
    norm_num at h2
    have ha2_val : (p 2 2).1 = (p 0 2).1 + 2 * (p 4 2).1 := congrArg PNat.val ha2
    apply PNat.coe_injective
    simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
    change (p 3 2).1 = (p 0 2).1 + 3 * (p 4 2).1
    omega
  have hv0 : ![val 0 0, val 0 1, val 0 2] = val 0 := by ext j; fin_cases j <;> rfl
  have hv1 : ![val 1 0, val 1 1, val 0 2 + val 4 2] = val 1 := by
    ext j; fin_cases j <;> simp [ha1]
  have hv2 : ![val 2 0, val 2 1, val 0 2 + 2 * val 4 2] = val 2 := by
    ext j; fin_cases j <;> simp [ha2]
  have hv3 : ![val 0 0 + val 1 0 + val 2 0, val 3 1, val 0 2 + 3 * val 4 2] = val 3 := by
    ext j; fin_cases j <;> simp [hx_eq, ha3]
  refine ⟨c, val 0 2, val 4 2, val 0 0, val 1 0, val 2 0, val 0 1, val 1 1, val 2 1, val 3 1,
    hy_eq, ?_, ?_, ?_, ?_⟩
  · simpa [hv0] using hcol_eq 0
  · simpa [hv1] using hcol_eq 1
  · simpa [hv2] using hcol_eq 2
  · simpa [hv3] using hcol_eq 3

/-- **Mixed 3D Example (`ℤ³` form, Section 3.3)**: every `r`-coloring (`1 ≤ r`) of `ℤ³` admits
`a, d, x₁, x₂, x₃, y₁, y₂, y₃ ∈ ℕ+` with `0 < y₃ + y₂ - y₁` such that
`(x₁, y₁, a)`, `(x₂, y₂, a + d)`, `(x₃, y₃, a + 2d)`, and `(x₁ + x₂ + x₃, y₃ + y₂ - y₁, a + 3d)`
are monochromatic. -/
theorem mixed3D_example_int {r : ℕ} (hr : 1 ≤ r) (χ : (Fin 3 → ℤ) → Fin r) :
    ∃ (c : Fin r) (a d x₁ x₂ x₃ y₁ y₂ y₃ : ℕ+),
      0 < (y₃ : ℤ) + (y₂ : ℤ) - (y₁ : ℤ) ∧
      χ ![((x₁ : ℕ) : ℤ), ((y₁ : ℕ) : ℤ), ((a : ℕ) : ℤ)] = c ∧
      χ ![((x₂ : ℕ) : ℤ), ((y₂ : ℕ) : ℤ), ((a : ℕ) : ℤ) + d] = c ∧
      χ ![((x₃ : ℕ) : ℤ), ((y₃ : ℕ) : ℤ), ((a : ℕ) : ℤ) + 2 * d] = c ∧
      χ ![((x₁ : ℕ) : ℤ) + x₂ + x₃, (y₃ : ℤ) + y₂ - y₁, ((a : ℕ) : ℤ) + 3 * d] = c := by
  obtain ⟨c, a, d, x₁, x₂, x₃, y₁, y₂, y₃, y₄, hy₄, h0, h1, h2, h3⟩ :=
    mixed3D_example_pnat hr fun v ↦ χ fun j ↦ ((v j : ℕ) : ℤ)
  have hy_pos : 0 < (y₃ : ℤ) + (y₂ : ℤ) - (y₁ : ℤ) := hy₄ ▸ Int.natCast_pos.mpr y₄.pos
  refine ⟨c, a, d, x₁, x₂, x₃, y₁, y₂, y₃, hy_pos, ?_, ?_, ?_, ?_⟩
  · convert h0 using 2; ext j; fin_cases j <;> simp
  · convert h1 using 2; ext j; fin_cases j <;> simp
  · convert h2 using 2; ext j; fin_cases j <;> simp
  · convert h3 using 2; ext j; fin_cases j <;> simp [hy₄]

/-- Row-count vector `(1, 2)` for the Section 1 2D Schur-AP linear vector system. -/
abbrev schurAP2DRank : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- The two-coordinate matrix family for Section 1's 2D Schur-triple / 3-AP example. -/
def schurAP2DMatrices : ∀ j : Fin 2, Matrix (Fin (schurAP2DRank j)) (Fin 4) ℤ
  | ⟨0, _⟩ => Matrix.of fun _ j ↦ match j.1 with
      | 0 => 1 | 1 => 1 | 2 => -1 | _ => 0
  | ⟨1, _⟩ => Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => -1 | 0, 1 => 1 | 0, 3 => -1
      | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
      | _, _ => 0

private lemma schurAP2DMatrices_rank (j : Fin 2) :
    ((schurAP2DMatrices j).map (Int.cast : ℤ → ℚ)).rank = schurAP2DRank j := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · refine le_antisymm
        (by simpa [schurAP2DRank] using
          Matrix.rank_le_card_height ((schurAP2DMatrices 0).map (Int.cast : ℤ → ℚ))) ?_
    have htop : LinearMap.range ((schurAP2DMatrices 0).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro y _; refine ⟨![y 0, 0, 0, 0], ?_⟩
      ext r; rw [Fin.eq_zero r]
      simp [schurAP2DMatrices, mulVec, dotProduct, Fin.sum_univ_four]
    change 1 ≤ ((schurAP2DMatrices 0).map (Int.cast : ℤ → ℚ)).rank
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
  · refine le_antisymm
        (by simpa [schurAP2DRank] using
          Matrix.rank_le_card_height ((schurAP2DMatrices 1).map (Int.cast : ℤ → ℚ))) ?_
    have htop : LinearMap.range ((schurAP2DMatrices 1).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro y _; refine ⟨![-y 0 - y 1, -y 1, 0, 0], ?_⟩
      ext r
      rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl <;>
        simp [schurAP2DMatrices, mulVec, dotProduct, Fin.sum_univ_four]
    change 2 ≤ ((schurAP2DMatrices 1).map (Int.cast : ℤ → ℚ)).rank
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]

private lemma schurAP2DMatrices_columnsCond (j : Fin 2) :
    ColumnsCondRenumbered (schurAP2DMatrices j) := by
  rw [columnsCondRenumbered_iff_satisfiesColumnsCondition, satisfiesColumnsCondition_iff]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · let AQ := (schurAP2DMatrices 0).map (Int.cast : ℤ → ℚ)
    let B : Fin 2 → Finset (Fin 4) := ![{0, 2, 3}, {1}]
    refine ⟨2, B, ?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s <;> simp [B]
    · intro s₁ s₂ hne c hc₁ hc₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [B]
    · intro c; fin_cases c
      · exact ⟨0, by simp [B]⟩
      · exact ⟨1, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
    · intro s
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
      · have h0 : ∑ c ∈ B 0, AQ.col c = 0 := by
          ext r; rw [Fin.eq_zero r]
          have hset : B 0 = {0, 2, 3} := rfl
          rw [hset, sum_insert (by decide), sum_pair (by decide)]
          simp [AQ, schurAP2DMatrices]
        rw [h0]; exact Submodule.zero_mem _
      · have hmem : AQ.col 0 ∈ {v | ∃ u < (1 : Fin 2), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 0, by simp [B], rfl⟩
        have hcol : ∑ c ∈ B 1, AQ.col c = AQ.col 0 := by
          ext r; rw [Fin.eq_zero r]; simp [B, AQ, schurAP2DMatrices]
        rw [hcol]; exact Submodule.subset_span hmem
  · let AQ := (schurAP2DMatrices 1).map (Int.cast : ℤ → ℚ)
    let B : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {3}]
    refine ⟨2, B, ?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s <;> simp [B]
    · intro s₁ s₂ hne c hc₁ hc₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [B]
    · intro c; fin_cases c
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
      · exact ⟨1, by simp [B]⟩
    · intro s
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
      · have h0 : ∑ c ∈ B 0, AQ.col c = 0 := by
          have hset : B 0 = {0, 1, 2} := rfl
          rw [hset, sum_insert (by decide), sum_pair (by decide)]
          ext r
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl <;>
            simp [AQ, schurAP2DMatrices]
        rw [h0]; exact Submodule.zero_mem _
      · have hmem0 : AQ.col 0 ∈ {v | ∃ u < (1 : Fin 2), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 0, by simp [B], rfl⟩
        have hmem2 : AQ.col 2 ∈ {v | ∃ u < (1 : Fin 2), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 2, by simp [B], rfl⟩
        have hcol : ∑ c ∈ B 1, AQ.col c = AQ.col 0 + (-1 : ℚ) • AQ.col 2 := by
          ext r
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl <;>
            simp [B, AQ, schurAP2DMatrices]
        rw [hcol]
        exact Submodule.add_mem _ (Submodule.subset_span hmem0)
          (Submodule.smul_mem _ _ (Submodule.subset_span hmem2))

/-- Quantitative counting bound for the Section 1 2D Schur-AP system: at least
`c * N ^ 5 * (1 + f N)` monochromatic ordered `4`-tuples and point-sets in `{1, ..., N}^2`. -/
theorem schurAP2D_example_counting {r : ℕ} (hr : 1 ≤ r) :
    ∃ (c : ℝ) (f : ℕ → ℝ), 0 < c ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (N : ℕ) (χ : (Fin 2 → ↥(Icc 1 N)) → Fin r),
        c * (N : ℝ) ^ 5 * (1 + f N) ≤ #(monoVectorSols schurAP2DRank schurAP2DMatrices N χ) ∧
        c * (N : ℝ) ^ 5 * (1 + f N) ≤ #(monoPointSets schurAP2DRank schurAP2DMatrices N χ) := by
  have hexp : ∑ j : Fin 2, (4 - schurAP2DRank j) = 5 := by
    rw [Fin.sum_univ_two]; rfl
  simpa [hexp] using offDiag_multidim_rado_theorem hr schurAP2DRank schurAP2DMatrices
    schurAP2DMatrices_rank schurAP2DMatrices_columnsCond

/-- Every `r`-coloring (`1 ≤ r`) of `(ℕ+)^2` admits `a, b, x, d ∈ ℕ+` such that `(a, x)`,
`(b, x + d)`, and `(a + b, x + 2d)` are monochromatic. -/
theorem exists_mono_schur_arithProg3_pnat {r : ℕ} (hr : 1 ≤ r) (χ : (Fin 2 → ℕ+) → Fin r) :
    ∃ (c : Fin r) (a b x d : ℕ+),
      χ ![a, x] = c ∧ χ ![b, x + d] = c ∧ χ ![a + b, x + 2 * d] = c := by
  obtain ⟨c₀, f, hc₀, hf, hbound⟩ := schurAP2D_example_counting hr
  rw [Metric.tendsto_atTop] at hf
  obtain ⟨N₁, hN₁⟩ := hf (1 / 2) (by norm_num)
  let N : ℕ := max 1 N₁
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hf_ge : (1 / 2 : ℝ) ≤ 1 + f N := by
    have hdist := hN₁ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  let χN : (Fin 2 → ↥(Icc 1 N)) → Fin r :=
    fun v ↦ χ fun j ↦ ⟨(v j).1, (mem_Icc.mp (v j).2).1⟩
  have h1 := (hbound N χN).1
  have hpos_card : 0 < #(monoVectorSols schurAP2DRank schurAP2DMatrices N χN) := by
    have hpos_real : (0 : ℝ) < c₀ * (N : ℝ) ^ 5 * (1 + f N) := by positivity
    exact_mod_cast hpos_real.trans_le h1
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos_card
  rcases mem_monoVectorSols_iff.mp hp with ⟨⟨c, hc⟩, hsol⟩
  let val (i : Fin 4) (j : Fin 2) : ℕ+ := ⟨(p i j).1, (mem_Icc.mp (p i j).2).1⟩
  have hcol_eq : ∀ i : Fin 4, χ (val i) = c := fun i ↦ by simpa [χN, val] using hc i
  have ha : val 2 0 = val 0 0 + val 1 0 := by
    have h0 := congrFun (hsol 0) 0
    simp only [schurAP2DMatrices, mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Pi.zero_apply] at h0
    norm_num at h0
    apply PNat.coe_injective
    simp only [PNat.add_coe]
    change (p 2 0).1 = (p 0 0).1 + (p 1 0).1
    omega
  have hx1 : val 1 1 = val 0 1 + val 3 1 := by
    have h1' := congrFun (hsol 1) 0
    simp only [schurAP2DMatrices, mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Pi.zero_apply] at h1'
    norm_num at h1'
    apply PNat.coe_injective
    simp only [PNat.add_coe]
    change (p 1 1).1 = (p 0 1).1 + (p 3 1).1
    omega
  have hx2 : val 2 1 = val 0 1 + 2 * val 3 1 := by
    have h1' := congrFun (hsol 1) 1
    simp only [schurAP2DMatrices, mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Pi.zero_apply] at h1'
    norm_num at h1'
    have hx1_val : (p 1 1).1 = (p 0 1).1 + (p 3 1).1 := congrArg PNat.val hx1
    apply PNat.coe_injective
    simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
    change (p 2 1).1 = (p 0 1).1 + 2 * (p 3 1).1
    omega
  have hv0 : ![val 0 0, val 0 1] = val 0 := by ext j; fin_cases j <;> rfl
  have hv1 : ![val 1 0, val 0 1 + val 3 1] = val 1 := by ext j; fin_cases j <;> simp [hx1]
  have hv2 : ![val 0 0 + val 1 0, val 0 1 + 2 * val 3 1] = val 2 := by
    ext j; fin_cases j <;> simp [ha, hx2]
  refine ⟨c, val 0 0, val 1 0, val 0 1, val 3 1, ?_, ?_, ?_⟩
  · simpa [hv0] using hcol_eq 0
  · simpa [hv1] using hcol_eq 1
  · simpa [hv2] using hcol_eq 2

end MixedExamples

/-! ### 2. Motivating Question and Exact `n = 9` Threshold -/

section SchurAPNine

/-- A `2`-coloring `χ` of `[1, n] × [1, n]` admits a monochromatic Schur--AP triple if there
exist `p₁, p₂, p₃ ∈ [1, n] × [1, n]`, `d ∈ ℕ+`, and a color `c` with `p₃.1 = p₁.1 + p₂.1`,
`p₂.2 = p₁.2 + d`, `p₃.2 = p₁.2 + 2 * d`, and `χ p₁ = χ p₂ = χ p₃ = c`. -/
def HasMonoSchurAP (n : ℕ) (χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2) : Prop :=
  ∃ (c : Fin 2) (p₁ p₂ p₃ : ↥(Icc 1 n) × ↥(Icc 1 n)) (d : ℕ+),
    (p₃.1 : ℕ) = (p₁.1 : ℕ) + (p₂.1 : ℕ) ∧
    (p₂.2 : ℕ) = (p₁.2 : ℕ) + d ∧
    (p₃.2 : ℕ) = (p₁.2 : ℕ) + 2 * d ∧
    χ p₁ = c ∧ χ p₂ = c ∧ χ p₃ = c

/-- Definitional equality for `HasMonoSchurAP`. -/
theorem hasMonoSchurAP_def (n : ℕ) (χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2) :
    HasMonoSchurAP n χ =
      (∃ (c : Fin 2) (p₁ p₂ p₃ : ↥(Icc 1 n) × ↥(Icc 1 n)) (d : ℕ+),
        (p₃.1 : ℕ) = (p₁.1 : ℕ) + (p₂.1 : ℕ) ∧
        (p₂.2 : ℕ) = (p₁.2 : ℕ) + d ∧
        (p₃.2 : ℕ) = (p₁.2 : ℕ) + 2 * d ∧
        χ p₁ = c ∧ χ p₂ = c ∧ χ p₃ = c) := by rfl

/-- Unfolding equivalence for `HasMonoSchurAP`. -/
@[grind =] theorem hasMonoSchurAP_iff {n : ℕ} {χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2} :
    HasMonoSchurAP n χ ↔
      ∃ (c : Fin 2) (p₁ p₂ p₃ : ↥(Icc 1 n) × ↥(Icc 1 n)) (d : ℕ+),
        (p₃.1 : ℕ) = (p₁.1 : ℕ) + (p₂.1 : ℕ) ∧
        (p₂.2 : ℕ) = (p₁.2 : ℕ) + d ∧
        (p₃.2 : ℕ) = (p₁.2 : ℕ) + 2 * d ∧
        χ p₁ = c ∧ χ p₂ = c ∧ χ p₃ = c := by rfl

/-- Equivalence between `HasMonoSchurAP` and explicit positive-integer parameters
`a, b, x, d : ℕ+` with `(a, x), (b, x + d), (a + b, x + 2d) ∈ [1, n] × [1, n]`. -/
theorem hasMonoSchurAP_iff_exists_pnat {n : ℕ} {χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2} :
    HasMonoSchurAP n χ ↔
      ∃ (c : Fin 2) (a b x d : ℕ+)
        (ha : (a : ℕ) ∈ Icc 1 n) (hb : (b : ℕ) ∈ Icc 1 n) (hab : (a : ℕ) + b ∈ Icc 1 n)
        (hx : (x : ℕ) ∈ Icc 1 n) (hxd : (x : ℕ) + d ∈ Icc 1 n)
        (hx2d : (x : ℕ) + 2 * d ∈ Icc 1 n),
        χ (⟨a, ha⟩, ⟨x, hx⟩) = c ∧
        χ (⟨b, hb⟩, ⟨(x : ℕ) + d, hxd⟩) = c ∧
        χ (⟨(a : ℕ) + b, hab⟩, ⟨(x : ℕ) + 2 * d, hx2d⟩) = c := by
  rw [hasMonoSchurAP_iff]
  constructor
  · rintro ⟨c, p₁, p₂, p₃, d, h1, h2, h3, hc₁, hc₂, hc₃⟩
    let a : ℕ+ := ⟨p₁.1.1, (mem_Icc.mp p₁.1.2).1⟩
    let b : ℕ+ := ⟨p₂.1.1, (mem_Icc.mp p₂.1.2).1⟩
    let x : ℕ+ := ⟨p₁.2.1, (mem_Icc.mp p₁.2.2).1⟩
    have hab_eq : (a : ℕ) + b = p₃.1.1 := h1.symm
    have hxd_eq : (x : ℕ) + d = p₂.2.1 := h2.symm
    have hx2d_eq : (x : ℕ) + 2 * d = p₃.2.1 := h3.symm
    refine ⟨c, a, b, x, d, p₁.1.2, p₂.1.2, hab_eq ▸ p₃.1.2, p₁.2.2, hxd_eq ▸ p₂.2.2,
      hx2d_eq ▸ p₃.2.2, hc₁, ?_, ?_⟩
    · convert hc₂ using 2; exact Prod.ext rfl (Subtype.ext hxd_eq)
    · convert hc₃ using 2; exact Prod.ext (Subtype.ext hab_eq) (Subtype.ext hx2d_eq)
  · rintro ⟨c, a, b, x, d, ha, hb, hab, hx, hxd, hx2d, hc₁, hc₂, hc₃⟩
    exact ⟨c, (⟨a, ha⟩, ⟨x, hx⟩), (⟨b, hb⟩, ⟨(x : ℕ) + d, hxd⟩),
      (⟨(a : ℕ) + b, hab⟩, ⟨(x : ℕ) + 2 * d, hx2d⟩), d, rfl, rfl, rfl, hc₁, hc₂, hc₃⟩

/-- `IsSchurAPRamsey n` holds if every `2`-coloring of `[1, n] × [1, n]` satisfies
`HasMonoSchurAP n χ`. -/
def IsSchurAPRamsey (n : ℕ) : Prop :=
  ∀ χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2, HasMonoSchurAP n χ

/-- Definitional equality for `IsSchurAPRamsey`. -/
theorem isSchurAPRamsey_def (n : ℕ) :
    IsSchurAPRamsey n =
      (∀ χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2, HasMonoSchurAP n χ) := by rfl

/-- Unfolding equivalence for `IsSchurAPRamsey`. -/
@[simp, grind =] theorem isSchurAPRamsey_iff {n : ℕ} :
    IsSchurAPRamsey n ↔
      ∀ χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2, HasMonoSchurAP n χ := by rfl

/-- Upward monotonicity of `IsSchurAPRamsey`. -/
theorem isSchurAPRamsey_mono {m n : ℕ} (hmn : m ≤ n) (hm : IsSchurAPRamsey m) :
    IsSchurAPRamsey n := by
  intro χ
  let χm : (↥(Icc 1 m) × ↥(Icc 1 m)) → Fin 2 := fun p ↦
    χ (⟨p.1.1, mem_Icc.mpr ⟨(mem_Icc.mp p.1.2).1, (mem_Icc.mp p.1.2).2.trans hmn⟩⟩,
      ⟨p.2.1, mem_Icc.mpr ⟨(mem_Icc.mp p.2.2).1, (mem_Icc.mp p.2.2).2.trans hmn⟩⟩)
  obtain ⟨c, p₁, p₂, p₃, d, h1, h2, h3, hc₁, hc₂, hc₃⟩ := hm χm
  let lift (p : ↥(Icc 1 m) × ↥(Icc 1 m)) : ↥(Icc 1 n) × ↥(Icc 1 n) :=
    (⟨p.1.1, mem_Icc.mpr ⟨(mem_Icc.mp p.1.2).1, (mem_Icc.mp p.1.2).2.trans hmn⟩⟩,
      ⟨p.2.1, mem_Icc.mpr ⟨(mem_Icc.mp p.2.2).1, (mem_Icc.mp p.2.2).2.trans hmn⟩⟩)
  exact ⟨c, lift p₁, lift p₂, lift p₃, d, h1, h2, h3, hc₁, hc₂, hc₃⟩

/-- Lower bound: `IsSchurAPRamsey n` fails for all `n ≤ 8` via `Nat.twoThreeLowerColoring`
applied to the second coordinate. -/
theorem not_isSchurAPRamsey_of_le_eight {n : ℕ} (hn : n ≤ 8) : ¬ IsSchurAPRamsey n := by
  intro hram
  let χ : (↥(Icc 1 n) × ↥(Icc 1 n)) → Fin 2 := fun p ↦
    Nat.twoThreeLowerColoring ⟨p.2.1 - 1, by
      have hp := mem_Icc.mp p.2.2
      omega⟩
  obtain ⟨c, p₁, p₂, p₃, d, -, h2, h3, hc₁, hc₂, hc₃⟩ := hram χ
  apply Nat.not_hasMonoArithProg_twoThreeLowerColoring
  have hp₁ := mem_Icc.mp p₁.2.2
  have hp₂ := mem_Icc.mp p₂.2.2
  have hp₃ := mem_Icc.mp p₃.2.2
  let a : ℕ := p₁.2.1 - 1
  let δ : ℕ := (d : ℕ)
  have hδ : 0 < δ := d.pos
  have ha2d : a + 2 * δ < 8 := by
    have h3' : p₃.2.1 = p₁.2.1 + 2 * δ := h3
    omega
  refine ⟨c, a, δ, hδ, fun u hu ↦ ?_⟩
  have hu3 : u < 3 := hu
  rcases u with _ | _ | _ | u
  · refine ⟨by omega, ?_⟩
    simpa [χ, a] using hc₁
  · refine ⟨by omega, ?_⟩
    have h2' : p₂.2.1 = p₁.2.1 + δ := h2
    have hidx : (⟨a + 1 * δ, by omega⟩ : Fin 8) = ⟨p₂.2.1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; simpa [χ] using hc₂
  · refine ⟨by omega, ?_⟩
    have h3' : p₃.2.1 = p₁.2.1 + 2 * δ := h3
    have hidx : (⟨a + 2 * δ, by omega⟩ : Fin 8) = ⟨p₃.2.1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; simpa [χ] using hc₃
  · omega

private def pt9 (u v : ℕ) : ↥(Icc 1 9) × ↥(Icc 1 9) :=
  (⟨min 9 (max 1 u), mem_Icc.mpr ⟨by omega, by omega⟩⟩,
   ⟨min 9 (max 1 v), mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma force₁ {χ : (↥(Icc 1 9) × ↥(Icc 1 9)) → Fin 2}
    (hno : ∀ (a b x d : ℕ), 1 ≤ a → 1 ≤ b → a + b ≤ 9 → 1 ≤ x → 1 ≤ d → x + 2 * d ≤ 9 →
      ¬ ((χ (pt9 a x)).1 = (χ (pt9 b (x + d))).1 ∧
        (χ (pt9 a x)).1 = (χ (pt9 (a + b) (x + 2 * d))).1))
    {a b x d c : ℕ}
    (h2 : (χ (pt9 b (x + d))).1 = c) (h3 : (χ (pt9 (a + b) (x + 2 * d))).1 = c)
    (ha : 1 ≤ a := by omega) (hb : 1 ≤ b := by omega) (hab : a + b ≤ 9 := by omega)
    (hx : 1 ≤ x := by omega) (hd : 1 ≤ d := by omega) (hxd : x + 2 * d ≤ 9 := by omega) :
    (χ (pt9 a x)).1 = 1 - c := by
  have h1b := (χ (pt9 a x)).2
  have h2b := (χ (pt9 b (x + d))).2
  have hcon := hno a b x d ha hb hab hx hd hxd
  omega

private lemma force₂ {χ : (↥(Icc 1 9) × ↥(Icc 1 9)) → Fin 2}
    (hno : ∀ (a b x d : ℕ), 1 ≤ a → 1 ≤ b → a + b ≤ 9 → 1 ≤ x → 1 ≤ d → x + 2 * d ≤ 9 →
      ¬ ((χ (pt9 a x)).1 = (χ (pt9 b (x + d))).1 ∧
        (χ (pt9 a x)).1 = (χ (pt9 (a + b) (x + 2 * d))).1))
    {a b x d c : ℕ}
    (h1 : (χ (pt9 a x)).1 = c) (h3 : (χ (pt9 (a + b) (x + 2 * d))).1 = c)
    (ha : 1 ≤ a := by omega) (hb : 1 ≤ b := by omega) (hab : a + b ≤ 9 := by omega)
    (hx : 1 ≤ x := by omega) (hd : 1 ≤ d := by omega) (hxd : x + 2 * d ≤ 9 := by omega) :
    (χ (pt9 b (x + d))).1 = 1 - c := by
  have h1b := (χ (pt9 a x)).2
  have h2b := (χ (pt9 b (x + d))).2
  have hcon := hno a b x d ha hb hab hx hd hxd
  omega

private lemma force₃ {χ : (↥(Icc 1 9) × ↥(Icc 1 9)) → Fin 2}
    (hno : ∀ (a b x d : ℕ), 1 ≤ a → 1 ≤ b → a + b ≤ 9 → 1 ≤ x → 1 ≤ d → x + 2 * d ≤ 9 →
      ¬ ((χ (pt9 a x)).1 = (χ (pt9 b (x + d))).1 ∧
        (χ (pt9 a x)).1 = (χ (pt9 (a + b) (x + 2 * d))).1))
    {a b x d c : ℕ}
    (h1 : (χ (pt9 a x)).1 = c) (h2 : (χ (pt9 b (x + d))).1 = c)
    (ha : 1 ≤ a := by omega) (hb : 1 ≤ b := by omega) (hab : a + b ≤ 9 := by omega)
    (hx : 1 ≤ x := by omega) (hd : 1 ≤ d := by omega) (hxd : x + 2 * d ≤ 9 := by omega) :
    (χ (pt9 (a + b) (x + 2 * d))).1 = 1 - c := by
  have h1b := (χ (pt9 a x)).2
  have h3b := (χ (pt9 (a + b) (x + 2 * d))).2
  have hcon := hno a b x d ha hb hab hx hd hxd
  omega

private lemma isSchurAPRamsey_nine_aux (χ : (↥(Icc 1 9) × ↥(Icc 1 9)) → Fin 2)
    (h25 : (χ (pt9 2 5)).1 = 0) :
    ∃ (c : Fin 2) (p₁ p₂ p₃ : ↥(Icc 1 9) × ↥(Icc 1 9)) (d : ℕ+),
      (p₃.1 : ℕ) = (p₁.1 : ℕ) + (p₂.1 : ℕ) ∧
      (p₂.2 : ℕ) = (p₁.2 : ℕ) + d ∧
      (p₃.2 : ℕ) = (p₁.2 : ℕ) + 2 * d ∧
      χ p₁ = c ∧ χ p₂ = c ∧ χ p₃ = c := by
  by_contra hnone
  have hno : ∀ (a b x d : ℕ), 1 ≤ a → 1 ≤ b → a + b ≤ 9 → 1 ≤ x → 1 ≤ d → x + 2 * d ≤ 9 →
      ¬ ((χ (pt9 a x)).1 = (χ (pt9 b (x + d))).1 ∧
        (χ (pt9 a x)).1 = (χ (pt9 (a + b) (x + 2 * d))).1) := by
    intro a b x d ha hb hab hx hd hxd ⟨hc12, hc13⟩
    apply hnone
    refine ⟨χ (pt9 a x), pt9 a x, pt9 b (x + d), pt9 (a + b) (x + 2 * d), ⟨d, hd⟩, ?_, ?_, ?_,
      rfl, Fin.ext hc12.symm, Fin.ext hc13.symm⟩
    · dsimp only [pt9]; omega
    · dsimp only [pt9]; change min 9 (max 1 (x + d)) = min 9 (max 1 x) + d; omega
    · dsimp only [pt9]; change min 9 (max 1 (x + 2 * d)) = min 9 (max 1 x) + 2 * d; omega
  have hb13 : (χ (pt9 1 3)).1 = 0 ∨ (χ (pt9 1 3)).1 = 1 := by
    have := (χ (pt9 1 3)).2; omega
  rcases hb13 with h13 | h13
  · have h11 : (χ (pt9 1 1)).1 = 1 := force₁ hno (a := 1) (b := 1) (x := 1) (d := 2) h13 h25
    have h37 : (χ (pt9 3 7)).1 = 1 := force₃ hno (a := 1) (b := 2) (x := 3) (d := 2) h13 h25
    have h24 : (χ (pt9 2 4)).1 = 0 := force₂ hno (a := 1) (b := 2) (x := 1) (d := 3) h11 h37
    have h35 : (χ (pt9 3 5)).1 = 1 := force₃ hno (a := 1) (b := 2) (x := 3) (d := 1) h13 h24
    have h14 : (χ (pt9 1 4)).1 = 1 := force₂ hno (a := 1) (b := 1) (x := 3) (d := 1) h13 h25
    have h21 : (χ (pt9 2 1)).1 = 0 := force₁ hno (a := 2) (b := 1) (x := 1) (d := 3) h14 h37
    have h49 : (χ (pt9 4 9)).1 = 1 := force₃ hno (a := 2) (b := 2) (x := 1) (d := 4) h21 h25
    exact hno 1 3 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨h11.trans h35.symm, h11.trans h49.symm⟩
  · have hb24 : (χ (pt9 2 4)).1 = 0 ∨ (χ (pt9 2 4)).1 = 1 := by
      have := (χ (pt9 2 4)).2; omega
    rcases hb24 with h24 | h24
    · have h46 : (χ (pt9 4 6)).1 = 1 := force₃ hno (a := 2) (b := 2) (x := 4) (d := 1) h24 h25
      have h59 : (χ (pt9 5 9)).1 = 0 := force₃ hno (a := 1) (b := 4) (x := 3) (d := 3) h13 h46
      have h31 : (χ (pt9 3 1)).1 = 1 := force₁ hno (a := 3) (b := 2) (x := 1) (d := 4) h25 h59
      have h45 : (χ (pt9 4 5)).1 = 0 := force₃ hno (a := 3) (b := 1) (x := 1) (d := 2) h31 h13
      have h11 : (χ (pt9 1 1)).1 = 1 := force₁ hno (a := 1) (b := 4) (x := 1) (d := 4) h45 h59
      have h23 : (χ (pt9 2 3)).1 = 1 := force₁ hno (a := 2) (b := 2) (x := 3) (d := 1) h24 h45
      have h12 : (χ (pt9 1 2)).1 = 0 := force₂ hno (a := 1) (b := 1) (x := 1) (d := 1) h11 h23
      have h37 : (χ (pt9 3 7)).1 = 1 := force₂ hno (a := 2) (b := 3) (x := 5) (d := 2) h25 h59
      have h78 : (χ (pt9 7 8)).1 = 0 := force₃ hno (a := 4) (b := 3) (x := 6) (d := 1) h46 h37
      have h32 : (χ (pt9 3 2)).1 = 1 := force₁ hno (a := 3) (b := 4) (x := 2) (d := 3) h45 h78
      have h43 : (χ (pt9 4 3)).1 = 0 := force₃ hno (a := 1) (b := 3) (x := 1) (d := 1) h11 h32
      have h54 : (χ (pt9 5 4)).1 = 0 := force₃ hno (a := 3) (b := 2) (x := 2) (d := 1) h32 h23
      exact hno 1 4 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨h12.trans h43.symm, h12.trans h54.symm⟩
    · have h12 : (χ (pt9 1 2)).1 = 0 := force₁ hno (a := 1) (b := 1) (x := 2) (d := 1) h13 h24
      have h35 : (χ (pt9 3 5)).1 = 0 := force₃ hno (a := 1) (b := 2) (x := 3) (d := 1) h13 h24
      have h48 : (χ (pt9 4 8)).1 = 1 := force₃ hno (a := 1) (b := 3) (x := 2) (d := 3) h12 h35
      have h26 : (χ (pt9 2 6)).1 = 0 := force₂ hno (a := 2) (b := 2) (x := 4) (d := 2) h24 h48
      have h14 : (χ (pt9 1 4)).1 = 1 := force₂ hno (a := 1) (b := 1) (x := 2) (d := 2) h12 h26
      have h38 : (χ (pt9 3 8)).1 = 1 := force₃ hno (a := 1) (b := 2) (x := 2) (d := 3) h12 h25
      have h16 : (χ (pt9 1 6)).1 = 0 := force₂ hno (a := 2) (b := 1) (x := 4) (d := 2) h24 h38
      have h37 : (χ (pt9 3 7)).1 = 1 := force₃ hno (a := 2) (b := 1) (x := 5) (d := 1) h25 h16
      have h21 : (χ (pt9 2 1)).1 = 0 := force₁ hno (a := 2) (b := 1) (x := 1) (d := 3) h14 h37
      have h57 : (χ (pt9 5 7)).1 = 1 := force₃ hno (a := 3) (b := 2) (x := 5) (d := 1) h35 h26
      have h45 : (χ (pt9 4 5)).1 = 0 := force₂ hno (a := 1) (b := 4) (x := 3) (d := 2) h13 h57
      have h69 : (χ (pt9 6 9)).1 = 0 := force₃ hno (a := 3) (b := 3) (x := 7) (d := 1) h37 h38
      exact hno 2 4 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨h21.trans h45.symm, h21.trans h69.symm⟩

/-- Upper bound: every `2`-coloring of `[1, 9] × [1, 9]` admits a monochromatic triple
`(a, x)`, `(b, x + d)`, `(a + b, x + 2 * d)` (`IsSchurAPRamsey 9`). -/
theorem isSchurAPRamsey_nine : IsSchurAPRamsey 9 := by
  intro χ
  by_cases h0 : (χ (pt9 2 5)).1 = 0
  · exact isSchurAPRamsey_nine_aux χ h0
  · let flip : Fin 2 → Fin 2 := fun c ↦ if c = 0 then 1 else 0
    have hflip_inj : Function.Injective flip := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [flip]
    have hflip_0 : (flip (χ (pt9 2 5))).1 = 0 := by
      have hne : χ (pt9 2 5) ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
      simp [flip, hne]
    obtain ⟨c, p₁, p₂, p₃, d, h1, h2, h3, hc₁, hc₂, hc₃⟩ :=
      isSchurAPRamsey_nine_aux (fun p ↦ flip (χ p)) hflip_0
    exact ⟨χ p₁, p₁, p₂, p₃, d, h1, h2, h3, rfl,
      hflip_inj (hc₂.trans hc₁.symm), hflip_inj (hc₃.trans hc₁.symm)⟩

/-- **Exact `n = 9` Threshold**: `9` is the minimum integer `n` such that every `2`-coloring of
`[1, n] × [1, n]` admits a monochromatic triple `(a, x)`, `(b, x + d)`, `(a + b, x + 2d)`. -/
theorem schurAP_ramsey_min_eq_nine : IsLeast {n : ℕ | IsSchurAPRamsey n} 9 :=
  ⟨isSchurAPRamsey_nine, fun n hn ↦ by
    by_contra hlt
    exact not_isSchurAPRamsey_of_le_eight (by omega) hn⟩

/-- **Motivating Question (Affirmative Resolution)**: there exists a minimum integer `n` such that
every `2`-coloring of `[1, n] × [1, n]` admits a monochromatic triple `(a, x)`, `(b, x + d)`,
`(a + b, x + 2d)` (witnessed by `n = 9`). -/
theorem exists_min_schur_arithProg3 : ∃ n : ℕ, IsLeast {m : ℕ | IsSchurAPRamsey m} n :=
  ⟨9, schurAP_ramsey_min_eq_nine⟩

end SchurAPNine

end Papers.arxiv_2406_17657
