module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Papers.arxiv_2409_00406.LaurentProperty
public import Papers.arxiv_2409_00406.ShadowsBasic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Complex.Basic

import Papers.arxiv_2409_00406.ShadowsOperators
import Papers.arxiv_2409_00406.ShadowsVop
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Classical Somos-5 Explicit Shadow Table and Basis Analysis (Example 4.5)

Formalization under standard Lean axioms of Example 4.5 and Table 1 (`0 ≤ n ≤ 10`) for the
classical Somos-5 sequence (`α = β = 1`, `x₀ = … = x₄ = 1`) from Section 4 of Harrow and Hone,
*Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `shadowY5Explicit`, `shadowY5Explicit_init`, `shadowY5Explicit_fst_eq`,
  `isLinearizedShadow_shadowY5Explicit`, `dualJ1_shadowY5Explicit`: the fifth explicit classical
  Somos-5 shadow `y_n^{(v)}` with initial values `(0, 0, 0, 0, 1)` and conserved `J^{(1)} = -1`.
* `baseSomos5Seq_table`, `shadowY1_table`, `shadowY2_table`, `shadowY3_table`, `shadowY4Bar_table`,
  `shadowY5Explicit_table`: exact values for `0 ≤ n ≤ 10` matching Table 1 (correcting the
  printed `23, 118` at `n = 9, 10` for `y_n^{(v)}` to `33, 115`).
* `exampleShadowSeqQ`, `exampleShadowSeqC`, `exampleShadowInitZ`, `exampleShadowSeqQ_init`,
  `exampleShadowSeqQ_standardBasis`, `exampleShadowSeqC_standardBasis`,
  `linearIndependent_exampleShadowSeqQ`, `linearIndependent_exampleShadowSeqC`,
  `not_mem_span_int_exampleShadowInit`: explicit standard-basis expansions over `ℚ` and `ℂ`,
  linear independence over `ℚ` and `ℂ`, and failure to span `ℤ⁵` over `ℤ`.

## Source correspondence

* `S5shadows.tex` `\label{ShadowsExplicitExample}`, `\label{ExamplesTable}`
  (`S5shadows.tex:844–888`).

## Formalization Notes

* In `S5shadows.tex:865` (Table 1), `y_9^{(v)}, y_{10}^{(v)}` are
  printed as `23, 118`; exact iteration of the recurrence gives `33, 115`
  (`shadowY5Explicit_table`).
-/

public section

namespace Papers.arxiv_2409_00406

/-! ### 5. Example 4.5, Table 1 (`0 ≤ n ≤ 10`), basis expansions over `ℚ` and `ℂ` -/

section ExplicitClassicalExample

/-- Explicit fifth shadow sequence `y_n^{(v)}` for the classical Somos-5 sequence (`α = β = 1`,
`x₀ = … = x₄ = 1`), defined via the dual Laurent sequence (`LaurentProperty.lean`) with initial
values `(0, 0, 0, 0, 1)` (`S5shadows.tex:844–853`). -/
noncomputable def shadowY5Explicit (n : ℤ) : ℤ :=
  (dualSomos5FromUnits (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] n).snd

theorem shadowY5Explicit_def (n : ℤ) :
    shadowY5Explicit n =
      (dualSomos5FromUnits (1 : DualNumber ℤ) 1
        ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] n).snd := by
  rfl

/-- Initial values `(0, 0, 0, 0, 1)` of `shadowY5Explicit` at `n = 0, 1, 2, 3, 4`. -/
@[simp]
theorem shadowY5Explicit_init (j : Fin 5) :
    shadowY5Explicit j = if j = 4 then 1 else 0 := by
  rw [shadowY5Explicit_def, dualSomos5FromUnits_init]
  fin_cases j <;> simp [DualNumber.coe_expEps]

/-- The even component of the dual Laurent orbit defining `shadowY5Explicit` is `baseSomos5Seq`.
-/
theorem shadowY5Explicit_fst_eq (n : ℤ) :
    (dualSomos5FromUnits (1 : DualNumber ℤ) 1
      ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] n).fst =
      baseSomos5Seq n := by
  let X := dualSomos5FromUnits (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))]
  have hX := isDualSomos5_iff.mp (isDualSomos5_dualSomos5FromUnits (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))])
  have hfst : IsSomos5 1 1 (fun m ↦ (X m).fst) := by simpa using hX.1
  have hinit : ∀ j : Fin 5, (X j).fst = 1 := fun j ↦ by
    dsimp [X]; rw [dualSomos5FromUnits_init]; fin_cases j <;> simp [DualNumber.coe_expEps]
  exact congrFun (eq_baseSomos5Seq_of_isSomos5 hfst hinit) n

/-- `shadowY5Explicit` satisfies the homogeneous linearized Somos-5 recurrence around
`baseSomos5Seq` on all of `ℤ` (`S5shadows.tex:852`). -/
theorem isLinearizedShadow_shadowY5Explicit :
    IsLinearizedShadow 1 1 baseSomos5Seq shadowY5Explicit := by
  let X := dualSomos5FromUnits (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))]
  have hX := isDualSomos5_iff.mp (isDualSomos5_dualSomos5FromUnits (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))])
  have hodd : IsOddDualSomos5 1 1 0 0 (fun m ↦ (X m).fst) (fun m ↦ (X m).snd) := by
    simpa using hX.2
  rw [isLinearizedShadow_def]
  simpa only [show (fun m ↦ (X m).fst) = baseSomos5Seq from funext shadowY5Explicit_fst_eq,
    show (fun m ↦ (X m).snd) = shadowY5Explicit from rfl] using hodd

/-- Conserved odd invariant `J^{(1)} = -1` for `shadowY5Explicit` over `ℚ`
(`S5shadows.tex:851–852`). -/
theorem dualJ1_shadowY5Explicit (n : ℤ) :
    dualJ1 1 1 0 0 (fun m ↦ (baseSomos5Seq m : ℚ)) (fun m ↦ (shadowY5Explicit m : ℚ)) n = -1 := by
  let xQ : ℤ → ℚ := fun m ↦ (baseSomos5Seq m : ℚ)
  let yQ : ℤ → ℚ := fun m ↦ (shadowY5Explicit m : ℚ)
  have hxQ : IsSomos5 1 1 xQ := fun m ↦ by
    have hm := isSomos5_iff.mp isSomos5_baseSomos5Seq m
    have hm' := congrArg (Int.cast (R := ℚ)) hm
    simpa [xQ] using hm'
  have hx_ne : ∀ m : ℤ, xQ m ≠ 0 := fun m ↦ Int.cast_ne_zero.mpr (ne_of_gt (baseSomos5Seq_pos m))
  have hyQ : IsOddDualSomos5 1 1 0 0 xQ yQ := fun m ↦ by
    have hm := isOddDualSomos5_iff.mp isLinearizedShadow_shadowY5Explicit m
    have hm' := congrArg (Int.cast (R := ℚ)) hm
    simpa [xQ, yQ] using hm'
  have hconst := dualJ1_eq_of_isOddDualSomos5 hxQ hx_ne hyQ n 0
  have hj0 : dualJ1 1 1 0 0 xQ yQ 0 = -1 := by
    rw [dualJ1_def, dualJ1NumD_def, fiveProd_def, Fin.sum_univ_five]
    have hx0 : xQ 0 = 1 := by
      simpa [xQ] using congrArg (Int.cast (R := ℚ)) (baseSomos5Seq_init 0)
    have hx1 : xQ 1 = 1 := by
      simpa [xQ] using congrArg (Int.cast (R := ℚ)) (baseSomos5Seq_init 1)
    have hx2 : xQ 2 = 1 := by
      simpa [xQ] using congrArg (Int.cast (R := ℚ)) (baseSomos5Seq_init 2)
    have hx3 : xQ 3 = 1 := by
      simpa [xQ] using congrArg (Int.cast (R := ℚ)) (baseSomos5Seq_init 3)
    have hx4 : xQ 4 = 1 := by
      simpa [xQ] using congrArg (Int.cast (R := ℚ)) (baseSomos5Seq_init 4)
    have hy0 : yQ 0 = 0 := by simpa [yQ] using shadowY5Explicit_init 0
    have hy1 : yQ 1 = 0 := by simpa [yQ] using shadowY5Explicit_init 1
    have hy2 : yQ 2 = 0 := by simpa [yQ] using shadowY5Explicit_init 2
    have hy3 : yQ 3 = 0 := by simpa [yQ] using shadowY5Explicit_init 3
    have hy4 : yQ 4 = 1 := by simpa [yQ] using shadowY5Explicit_init 4
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add, add_zero]
    rw [dualJ1CoeffC_zero, dualJ1CoeffC_one, dualJ1CoeffC_two, dualJ1CoeffC_three,
      dualJ1CoeffC_four]
    simp only [zero_add, hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4]
    norm_num
  exact hconst.trans hj0

/-- Classical Somos-5 values `x_n` for `0 ≤ n ≤ 10` matching row 1 of Table 1. -/
theorem baseSomos5Seq_table :
    ![baseSomos5Seq 0, baseSomos5Seq 1, baseSomos5Seq 2, baseSomos5Seq 3, baseSomos5Seq 4,
      baseSomos5Seq 5, baseSomos5Seq 6, baseSomos5Seq 7, baseSomos5Seq 8, baseSomos5Seq 9,
      baseSomos5Seq 10] = ![1, 1, 1, 1, 1, 2, 3, 5, 11, 37, 83] := by
  have hnat : ∀ k : ℕ, baseSomos5Seq k = baseSomos5Nat k := fun k ↦ by
    rw [baseSomos5Seq_def]; simp
  norm_num [hnat 0, hnat 1, hnat 2, hnat 3, hnat 4, hnat 5, hnat 6, hnat 7, hnat 8, hnat 9,
    hnat 10]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Scaling shadow values `shadowY1 baseSomos5Seq n` (`0 ≤ n ≤ 10`), matching row 2 of Table 1. -/
theorem shadowY1_table :
    ![shadowY1 baseSomos5Seq 0, shadowY1 baseSomos5Seq 1, shadowY1 baseSomos5Seq 2,
      shadowY1 baseSomos5Seq 3, shadowY1 baseSomos5Seq 4, shadowY1 baseSomos5Seq 5,
      shadowY1 baseSomos5Seq 6, shadowY1 baseSomos5Seq 7, shadowY1 baseSomos5Seq 8,
      shadowY1 baseSomos5Seq 9, shadowY1 baseSomos5Seq 10] =
      ![1, 0, 1, 0, 1, 0, 3, 0, 11, 0, 83] := by
  have ht := baseSomos5Seq_table
  ext i
  fin_cases i
  · simpa [shadowY1_apply] using congrFun ht 0
  · simp [shadowY1_apply]
  · simpa [shadowY1_apply] using congrFun ht 2
  · simp [shadowY1_apply]
  · simpa [shadowY1_apply] using congrFun ht 4
  · simp [shadowY1_apply]
  · simpa [shadowY1_apply] using congrFun ht 6
  · simp [shadowY1_apply]
  · simpa [shadowY1_apply] using congrFun ht 8
  · simp [shadowY1_apply]
  · simpa [shadowY1_apply] using congrFun ht 10

/-- Scaling shadow values `shadowY2 baseSomos5Seq n` (`0 ≤ n ≤ 10`), matching row 3 of Table 1. -/
theorem shadowY2_table :
    ![shadowY2 baseSomos5Seq 0, shadowY2 baseSomos5Seq 1, shadowY2 baseSomos5Seq 2,
      shadowY2 baseSomos5Seq 3, shadowY2 baseSomos5Seq 4, shadowY2 baseSomos5Seq 5,
      shadowY2 baseSomos5Seq 6, shadowY2 baseSomos5Seq 7, shadowY2 baseSomos5Seq 8,
      shadowY2 baseSomos5Seq 9, shadowY2 baseSomos5Seq 10] =
      ![0, 1, 0, 1, 0, 2, 0, 5, 0, 37, 0] := by
  have ht := baseSomos5Seq_table
  ext i
  fin_cases i
  · simp [shadowY2_apply]
  · simpa [shadowY2_apply] using congrFun ht 1
  · simp [shadowY2_apply]
  · simpa [shadowY2_apply] using congrFun ht 3
  · simp [shadowY2_apply]
  · simpa [shadowY2_apply] using congrFun ht 5
  · simp [shadowY2_apply]
  · simpa [shadowY2_apply] using congrFun ht 7
  · simp [shadowY2_apply]
  · simpa [shadowY2_apply] using congrFun ht 9
  · simp [shadowY2_apply]

/-- Scaling shadow values `shadowY3 baseSomos5Seq n` (`0 ≤ n ≤ 10`), matching row 4 of Table 1. -/
theorem shadowY3_table :
    ![shadowY3 baseSomos5Seq 0, shadowY3 baseSomos5Seq 1, shadowY3 baseSomos5Seq 2,
      shadowY3 baseSomos5Seq 3, shadowY3 baseSomos5Seq 4, shadowY3 baseSomos5Seq 5,
      shadowY3 baseSomos5Seq 6, shadowY3 baseSomos5Seq 7, shadowY3 baseSomos5Seq 8,
      shadowY3 baseSomos5Seq 9, shadowY3 baseSomos5Seq 10] =
      ![0, 1, 2, 3, 4, 10, 18, 35, 88, 333, 830] := by
  have ht := baseSomos5Seq_table
  ext i
  fin_cases i
  · simp [shadowY3_apply]
  · simpa [shadowY3_apply] using congrFun ht 1
  · simp [shadowY3_apply, show baseSomos5Seq 2 = 1 from congrFun ht 2]
  · simp [shadowY3_apply, show baseSomos5Seq 3 = 1 from congrFun ht 3]
  · simp [shadowY3_apply, show baseSomos5Seq 4 = 1 from congrFun ht 4]
  · simp [shadowY3_apply, show baseSomos5Seq 5 = 2 from congrFun ht 5]
  · simp [shadowY3_apply, show baseSomos5Seq 6 = 3 from congrFun ht 6]
  · simp [shadowY3_apply, show baseSomos5Seq 7 = 5 from congrFun ht 7]
  · simp [shadowY3_apply, show baseSomos5Seq 8 = 11 from congrFun ht 8]
  · simp [shadowY3_apply, show baseSomos5Seq 9 = 37 from congrFun ht 9]
  · simp [shadowY3_apply, show baseSomos5Seq 10 = 83 from congrFun ht 10]

/-- Explicit rational values of `shadowY4Bar` at `0 ≤ n ≤ 10` matching row 5 of Table 1
(`0, 2, 3, 4, 6, 15, 25, 49, 130, 475, 1147`). -/
theorem shadowY4Bar_table :
    let xQ : ℤ → ℚ := fun n ↦ (baseSomos5Seq n : ℚ)
    ![shadowY4Bar xQ 0, shadowY4Bar xQ 1, shadowY4Bar xQ 2, shadowY4Bar xQ 3, shadowY4Bar xQ 4,
      shadowY4Bar xQ 5, shadowY4Bar xQ 6, shadowY4Bar xQ 7, shadowY4Bar xQ 8, shadowY4Bar xQ 9,
      shadowY4Bar xQ 10] = ![0, 2, 3, 4, 6, 15, 25, 49, 130, 475, 1147] := by
  intro xQ
  have hx_ne : ∀ m : ℤ, IsUnit (xQ m) := fun m ↦
    (Int.cast_ne_zero.mpr (ne_of_gt (baseSomos5Seq_pos m))).isUnit
  have hstep : ∀ n : ℤ, xQ n * shadowY4Bar xQ (n + 1) =
      xQ (n + 1) * shadowY4Bar xQ n + xQ (n - 1) * xQ (n + 2) :=
    fun n ↦ shadowY4Bar_step (hx_ne n) (hx_ne (n + 1))
  have ht := baseSomos5Seq_table
  have hx_m1 : xQ (-1) = 2 := by
    have h : baseSomos5Seq (-1) = baseSomos5Nat 5 := by rw [baseSomos5Seq_def]; simp
    simp [xQ, h, baseSomos5Nat_five]
  have hx0 : xQ 0 = 1 := by simp [xQ, show baseSomos5Seq 0 = 1 from congrFun ht 0]
  have hx1 : xQ 1 = 1 := by simp [xQ, show baseSomos5Seq 1 = 1 from congrFun ht 1]
  have hx2 : xQ 2 = 1 := by simp [xQ, show baseSomos5Seq 2 = 1 from congrFun ht 2]
  have hx3 : xQ 3 = 1 := by simp [xQ, show baseSomos5Seq 3 = 1 from congrFun ht 3]
  have hx4 : xQ 4 = 1 := by simp [xQ, show baseSomos5Seq 4 = 1 from congrFun ht 4]
  have hx5 : xQ 5 = 2 := by simp [xQ, show baseSomos5Seq 5 = 2 from congrFun ht 5]
  have hx6 : xQ 6 = 3 := by simp [xQ, show baseSomos5Seq 6 = 3 from congrFun ht 6]
  have hx7 : xQ 7 = 5 := by simp [xQ, show baseSomos5Seq 7 = 5 from congrFun ht 7]
  have hx8 : xQ 8 = 11 := by simp [xQ, show baseSomos5Seq 8 = 11 from congrFun ht 8]
  have hx9 : xQ 9 = 37 := by simp [xQ, show baseSomos5Seq 9 = 37 from congrFun ht 9]
  have hx10 : xQ 10 = 83 := by simp [xQ, show baseSomos5Seq 10 = 83 from congrFun ht 10]
  have hx11 : xQ 11 = 274 := by
    have h : baseSomos5Seq 11 = baseSomos5Nat 11 := by rw [baseSomos5Seq_def]; simp
    simp [xQ, h, baseSomos5Nat_eleven]
  have hs : ∀ (n np1 nm1 np2 : ℤ), n + 1 = np1 → n - 1 = nm1 → n + 2 = np2 →
      xQ n * shadowY4Bar xQ np1 = xQ np1 * shadowY4Bar xQ n + xQ nm1 * xQ np2 := by
    intro n np1 nm1 np2 h1 h2 h3
    subst h1 h2 h3
    exact hstep n
  have hy0 : shadowY4Bar xQ 0 = 0 := shadowY4Bar_zero xQ
  have hy1 : shadowY4Bar xQ 1 = 2 := by
    have h := hs 0 1 (-1) 2 (by norm_num) (by norm_num) (by norm_num)
    rw [hx_m1, hx0, hx1, hx2, hy0] at h; linarith
  have hy2 : shadowY4Bar xQ 2 = 3 := by
    have h := hs 1 2 0 3 (by norm_num) (by norm_num) (by norm_num)
    rw [hx0, hx1, hx2, hx3, hy1] at h; linarith
  have hy3 : shadowY4Bar xQ 3 = 4 := by
    have h := hs 2 3 1 4 (by norm_num) (by norm_num) (by norm_num)
    rw [hx1, hx2, hx3, hx4, hy2] at h; linarith
  have hy4 : shadowY4Bar xQ 4 = 6 := by
    have h := hs 3 4 2 5 (by norm_num) (by norm_num) (by norm_num)
    rw [hx2, hx3, hx4, hx5, hy3] at h; linarith
  have hy5 : shadowY4Bar xQ 5 = 15 := by
    have h := hs 4 5 3 6 (by norm_num) (by norm_num) (by norm_num)
    rw [hx3, hx4, hx5, hx6, hy4] at h; linarith
  have hy6 : shadowY4Bar xQ 6 = 25 := by
    have h := hs 5 6 4 7 (by norm_num) (by norm_num) (by norm_num)
    rw [hx4, hx5, hx6, hx7, hy5] at h; linarith
  have hy7 : shadowY4Bar xQ 7 = 49 := by
    have h := hs 6 7 5 8 (by norm_num) (by norm_num) (by norm_num)
    rw [hx5, hx6, hx7, hx8, hy6] at h; linarith
  have hy8 : shadowY4Bar xQ 8 = 130 := by
    have h := hs 7 8 6 9 (by norm_num) (by norm_num) (by norm_num)
    rw [hx6, hx7, hx8, hx9, hy7] at h; linarith
  have hy9 : shadowY4Bar xQ 9 = 475 := by
    have h := hs 8 9 7 10 (by norm_num) (by norm_num) (by norm_num)
    rw [hx7, hx8, hx9, hx10, hy8] at h; linarith
  have hy10 : shadowY4Bar xQ 10 = 1147 := by
    have h := hs 9 10 8 11 (by norm_num) (by norm_num) (by norm_num)
    rw [hx8, hx9, hx10, hx11, hy9] at h; linarith
  rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10]

/-- Exact integer values of `shadowY5Explicit` for `0 ≤ n ≤ 10` (`0, 0, 0, 0, 1, 1, 2, 5, 17, 33,
115`), correcting the printed `23, 118` at `n = 9, 10` in Table 1 (`S5shadows.tex:865`). -/
theorem shadowY5Explicit_table :
    ![shadowY5Explicit 0, shadowY5Explicit 1, shadowY5Explicit 2, shadowY5Explicit 3,
      shadowY5Explicit 4, shadowY5Explicit 5, shadowY5Explicit 6, shadowY5Explicit 7,
      shadowY5Explicit 8, shadowY5Explicit 9, shadowY5Explicit 10] =
      ![0, 0, 0, 0, 1, 1, 2, 5, 17, 33, 115] := by
  have hy0 : shadowY5Explicit 0 = 0 := by simpa using shadowY5Explicit_init 0
  have hy1 : shadowY5Explicit 1 = 0 := by simpa using shadowY5Explicit_init 1
  have hy2 : shadowY5Explicit 2 = 0 := by simpa using shadowY5Explicit_init 2
  have hy3 : shadowY5Explicit 3 = 0 := by simpa using shadowY5Explicit_init 3
  have hy4 : shadowY5Explicit 4 = 1 := by simpa using shadowY5Explicit_init 4
  have hrec : ∀ k : ℤ,
      baseSomos5Seq k * shadowY5Explicit (k + 5) =
        baseSomos5Seq (k + 1) * shadowY5Explicit (k + 4) +
        shadowY5Explicit (k + 1) * baseSomos5Seq (k + 4) +
        baseSomos5Seq (k + 2) * shadowY5Explicit (k + 3) +
        shadowY5Explicit (k + 2) * baseSomos5Seq (k + 3) -
        shadowY5Explicit k * baseSomos5Seq (k + 5) := fun k ↦ by
    linear_combination isOddDualSomos5_iff.mp isLinearizedShadow_shadowY5Explicit k
  have ht := baseSomos5Seq_table
  have hx0 : baseSomos5Seq 0 = 1 := congrFun ht 0
  have hx1 : baseSomos5Seq 1 = 1 := congrFun ht 1
  have hx2 : baseSomos5Seq 2 = 1 := congrFun ht 2
  have hx3 : baseSomos5Seq 3 = 1 := congrFun ht 3
  have hx4 : baseSomos5Seq 4 = 1 := congrFun ht 4
  have hx5 : baseSomos5Seq 5 = 2 := congrFun ht 5
  have hx6 : baseSomos5Seq 6 = 3 := congrFun ht 6
  have hx7 : baseSomos5Seq 7 = 5 := congrFun ht 7
  have hx8 : baseSomos5Seq 8 = 11 := congrFun ht 8
  have hx9 : baseSomos5Seq 9 = 37 := congrFun ht 9
  have hx10 : baseSomos5Seq 10 = 83 := congrFun ht 10
  have hy5 : shadowY5Explicit 5 = 1 := by
    have h := hrec 0
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hy0, hy1, hy2, hy3, hy4] at h; linarith
  have hy6 : shadowY5Explicit 6 = 2 := by
    have h := hrec 1
    norm_num [hx1, hx2, hx3, hx4, hx5, hx6, hy1, hy2, hy3, hy4, hy5] at h; linarith
  have hy7 : shadowY5Explicit 7 = 5 := by
    have h := hrec 2
    norm_num [hx2, hx3, hx4, hx5, hx6, hx7, hy2, hy3, hy4, hy5, hy6] at h; linarith
  have hy8 : shadowY5Explicit 8 = 17 := by
    have h := hrec 3
    norm_num [hx3, hx4, hx5, hx6, hx7, hx8, hy3, hy4, hy5, hy6, hy7] at h; linarith
  have hy9 : shadowY5Explicit 9 = 33 := by
    have h := hrec 4
    norm_num [hx4, hx5, hx6, hx7, hx8, hx9, hy4, hy5, hy6, hy7, hy8] at h; linarith
  have hy10 : shadowY5Explicit 10 = 115 := by
    have h := hrec 5
    norm_num [hx5, hx6, hx7, hx8, hx9, hx10, hy5, hy6, hy7, hy8, hy9] at h; linarith
  rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10]

/-- The five explicit Example 4.5 shadow sequences over `ℚ`. -/
noncomputable def exampleShadowSeqQ : Fin 5 → ℤ → ℚ
  | 0 => shadowY1 (fun n ↦ (baseSomos5Seq n : ℚ))
  | 1 => shadowY2 (fun n ↦ (baseSomos5Seq n : ℚ))
  | 2 => shadowY3 (fun n ↦ (baseSomos5Seq n : ℚ))
  | 3 => shadowY4Bar (fun n ↦ (baseSomos5Seq n : ℚ))
  | 4 => fun n ↦ (shadowY5Explicit n : ℚ)

/-- The five explicit Example 4.5 shadow sequences over `ℂ`. -/
noncomputable def exampleShadowSeqC : Fin 5 → ℤ → ℂ :=
  fun j n ↦ (exampleShadowSeqQ j n : ℂ)

/-- Integer initial-value vectors `(y_0^{(j)}, y_1^{(j)}, y_2^{(j)}, y_3^{(j)}, y_4^{(j)})` of
the five Example 4.5 shadow sequences (`S5shadows.tex:861–865`). -/
def exampleShadowInitZ : Fin 5 → Fin 5 → ℤ
  | 0 => ![1, 0, 1, 0, 1]
  | 1 => ![0, 1, 0, 1, 0]
  | 2 => ![0, 1, 2, 3, 4]
  | 3 => ![0, 2, 3, 4, 6]
  | 4 => ![0, 0, 0, 0, 1]

/-- Evaluation of `exampleShadowSeqQ j` on `0, 1, 2, 3, 4` matches `exampleShadowInitZ j`. -/
theorem exampleShadowSeqQ_init (j k : Fin 5) :
    exampleShadowSeqQ j (k : ℤ) = (exampleShadowInitZ j k : ℚ) := by
  have ht := baseSomos5Seq_table
  have hy4 := shadowY4Bar_table
  have hy5 := shadowY5Explicit_table
  fin_cases j
  · fin_cases k
    · simpa [exampleShadowSeqQ, exampleShadowInitZ, shadowY1_apply] using
        congrArg (Int.cast (R := ℚ)) (congrFun ht 0)
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY1_apply]
    · simpa [exampleShadowSeqQ, exampleShadowInitZ, shadowY1_apply] using
        congrArg (Int.cast (R := ℚ)) (congrFun ht 2)
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY1_apply]
    · simpa [exampleShadowSeqQ, exampleShadowInitZ, shadowY1_apply] using
        congrArg (Int.cast (R := ℚ)) (congrFun ht 4)
  · fin_cases k
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY2_apply]
    · simpa [exampleShadowSeqQ, exampleShadowInitZ, shadowY2_apply] using
        congrArg (Int.cast (R := ℚ)) (congrFun ht 1)
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY2_apply]
    · simpa [exampleShadowSeqQ, exampleShadowInitZ, shadowY2_apply] using
        congrArg (Int.cast (R := ℚ)) (congrFun ht 3)
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY2_apply]
  · fin_cases k
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY3_apply]
    · simpa [exampleShadowSeqQ, exampleShadowInitZ, shadowY3_apply] using
        congrArg (Int.cast (R := ℚ)) (congrFun ht 1)
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY3_apply,
        show baseSomos5Seq 2 = 1 from congrFun ht 2]
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY3_apply,
        show baseSomos5Seq 3 = 1 from congrFun ht 3]
    · simp [exampleShadowSeqQ, exampleShadowInitZ, shadowY3_apply,
        show baseSomos5Seq 4 = 1 from congrFun ht 4]
  · fin_cases k
    · simp [exampleShadowSeqQ, exampleShadowInitZ]
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using congrFun hy4 1
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using congrFun hy4 2
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using congrFun hy4 3
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using congrFun hy4 4
  · fin_cases k
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using
        congrArg (Int.cast (R := ℚ)) (congrFun hy5 0)
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using
        congrArg (Int.cast (R := ℚ)) (congrFun hy5 1)
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using
        congrArg (Int.cast (R := ℚ)) (congrFun hy5 2)
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using
        congrArg (Int.cast (R := ℚ)) (congrFun hy5 3)
    · simpa [exampleShadowSeqQ, exampleShadowInitZ] using
        congrArg (Int.cast (R := ℚ)) (congrFun hy5 4)

/-- Explicit standard-basis expansions `e_1, …, e_5` in terms of the five Example 4.5 shadow
initial vectors over `ℚ` (`S5shadows.tex:877–881`). -/
theorem exampleShadowSeqQ_standardBasis :
    let v : Fin 5 → Fin 5 → ℚ := fun j k ↦ exampleShadowSeqQ j k
    (v 0 + v 4 - v 3 + v 1 + v 2 = ![1, 0, 0, 0, 0]) ∧
    (v 3 - (3 / 2 : ℚ) • v 2 + (1 / 2 : ℚ) • v 1 = ![0, 1, 0, 0, 0]) ∧
    (v 3 - (2 : ℚ) • v 4 - v 1 - v 2 = ![0, 0, 1, 0, 0]) ∧
    ((1 / 2 : ℚ) • v 1 - v 3 + (3 / 2 : ℚ) • v 2 = ![0, 0, 0, 1, 0]) ∧
    (v 4 = ![0, 0, 0, 0, 1]) := by
  intro v
  have hv : ∀ j k : Fin 5, v j k = (exampleShadowInitZ j k : ℚ) := exampleShadowSeqQ_init
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [hv, exampleShadowInitZ] <;> norm_num

/-- Explicit standard-basis expansions `e_1, …, e_5` over `ℂ` (`S5shadows.tex:877–881`). -/
theorem exampleShadowSeqC_standardBasis :
    let v : Fin 5 → Fin 5 → ℂ := fun j k ↦ exampleShadowSeqC j k
    (v 0 + v 4 - v 3 + v 1 + v 2 = ![1, 0, 0, 0, 0]) ∧
    (v 3 - (3 / 2 : ℂ) • v 2 + (1 / 2 : ℂ) • v 1 = ![0, 1, 0, 0, 0]) ∧
    (v 3 - (2 : ℂ) • v 4 - v 1 - v 2 = ![0, 0, 1, 0, 0]) ∧
    ((1 / 2 : ℂ) • v 1 - v 3 + (3 / 2 : ℂ) • v 2 = ![0, 0, 0, 1, 0]) ∧
    (v 4 = ![0, 0, 0, 0, 1]) := by
  intro v
  have hv : ∀ j k : Fin 5, v j k = ((exampleShadowInitZ j k : ℚ) : ℂ) :=
    fun j k ↦ by simp [v, exampleShadowSeqC, exampleShadowSeqQ_init]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [hv, exampleShadowInitZ] <;> norm_num

/-- The five explicit Example 4.5 shadow sequences are `ℚ`-linearly independent in `ℤ → ℚ`
(`S5shadows.tex:873`). -/
theorem linearIndependent_exampleShadowSeqQ : LinearIndependent ℚ exampleShadowSeqQ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hinit : ∀ k : Fin 5, ∑ i : Fin 5, c i * (exampleShadowInitZ i k : ℚ) = 0 := fun k ↦ by
    simpa [Finset.sum_apply, smul_eq_mul, exampleShadowSeqQ_init] using congrFun hc (k : ℤ)
  have h0 := hinit 0
  have h1 := hinit 1
  have h2 := hinit 2
  have h3 := hinit 3
  have h4 := hinit 4
  simp only [Fin.sum_univ_five, exampleShadowInitZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have hc0 : c 0 = 0 := h0
  have hc3 : c 3 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  fin_cases j <;> assumption

/-- The five explicit Example 4.5 shadow sequences are `ℂ`-linearly independent in `ℤ → ℂ`
(`S5shadows.tex:873`). -/
theorem linearIndependent_exampleShadowSeqC : LinearIndependent ℂ exampleShadowSeqC := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hinit : ∀ k : Fin 5, ∑ i : Fin 5, c i * ((exampleShadowInitZ i k : ℚ) : ℂ) = 0 := fun k ↦ by
    simpa [Finset.sum_apply, smul_eq_mul, exampleShadowSeqC, exampleShadowSeqQ_init] using
      congrFun hc (k : ℤ)
  have h0 := hinit 0
  have h1 := hinit 1
  have h2 := hinit 2
  have h3 := hinit 3
  have h4 := hinit 4
  simp only [Fin.sum_univ_five, exampleShadowInitZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have hc0 : c 0 = 0 := h0
  have hc3 : c 3 = 0 := by linear_combination h1 + h2 - h3 - hc0
  have hc2 : c 2 = 0 := by linear_combination (h2 - hc0 - 3 * hc3) / 2
  have hc1 : c 1 = 0 := by linear_combination h1 - hc2 - 2 * hc3
  have hc4 : c 4 = 0 := by linear_combination h4 - hc0 - 4 * hc2 - 6 * hc3
  fin_cases j <;> assumption

/-- The integer initial-value vectors of the five Example 4.5 shadows do NOT span `Fin 5 → ℤ`
over `ℤ` (`S5shadows.tex:885`): specifically `e_2 = ![0, 1, 0, 0, 0]` is not an integer linear
combination (mod 2 obstruction). -/
theorem not_mem_span_int_exampleShadowInit :
    (![0, 1, 0, 0, 0] : Fin 5 → ℤ) ∉
      Submodule.span ℤ (Set.range exampleShadowInitZ) := by
  intro hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 : (∑ i : Fin 5, c i • exampleShadowInitZ i) 1 = 1 := by rw [hc]; rfl
  have h3 : (∑ i : Fin 5, c i • exampleShadowInitZ i) 3 = 0 := by rw [hc]; rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five, exampleShadowInitZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three] at h1 h3
  norm_num at h1 h3
  omega

end ExplicitClassicalExample

end Papers.arxiv_2409_00406

end
