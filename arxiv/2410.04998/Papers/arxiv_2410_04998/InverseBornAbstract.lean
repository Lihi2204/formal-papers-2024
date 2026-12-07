module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v1,
   https://arxiv.org/abs/2410.04998v1, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Abstract Inverse Born Series in Banach Spaces (`arXiv:2410.04998` §4)

This module develops the abstract Banach-space convergence and approximation error theory for the
inverse Born series (IBS) used in Section 4 (Theorems 1 and 2) of DeFilippis–Moskow–Schotland
(`arXiv:2410.04998`), formalized under standard Lean axioms:

1. **Compositions and inverse Born operators**: defines `ibsCompositions` and the recursive
   operators `inverseBornTerm K 𝒦₁ m φ` matching equations (186)–(189).
2. **Convergence and error radii**: defines `ibsC`, `ibsRadius`, `ibsErrorRadius`, and
   `ibsExactRadius`, proving positivity and `ibsRadius < ibsExactRadius`.
3. **Majorant sequence and convergence**: defines `ibsMajorantCoeff`, proves
   `norm_inverseBornTerm_le`, bounds partial sums by the generating-function root `ibsMajorantRoot`,
   and deduces `inverseBornSeries_summable`.
4. **Approximation error estimate**: proves `ibsErrorCoeff_pos`, the Fubini/sigma-reindexing
   identity `tsum_inverseBornTerm_succ_succ`, multilinear telescoping
   `norm_continuousMultilinearMap_diag_sub_le`, and `inverseBornSeries_error_bound`.

## Main declarations

* `Papers.«arxiv-2410.04998».ibsCompositions`
* `Papers.«arxiv-2410.04998».inverseBornTerm`
* `Papers.«arxiv-2410.04998».ibsC`
* `Papers.«arxiv-2410.04998».ibsRadius`
* `Papers.«arxiv-2410.04998».ibsErrorRadius`
* `Papers.«arxiv-2410.04998».ibsExactRadius`
* `Papers.«arxiv-2410.04998».ibsMajorantCoeff`
* `Papers.«arxiv-2410.04998».inverseBornSeries_summable`
* `Papers.«arxiv-2410.04998».inverseBornSeries_error_bound`

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 4,
  equations (180)–(189) and Theorems 1–2, lines 178–228; citing Moskow–Schotland Theorems 2.2
  and 2.4).
-/

public section

namespace Papers.arxiv_2410_04998

section CompositionsAndOperators

/-- Finite set of `n`-part compositions `(i₁, ..., iₙ)` of `m` with each part `1 ≤ iⱼ ≤ m`. -/
def ibsCompositions (m n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 m).filter (fun i ↦ ∑ j, i j = m)

theorem ibsCompositions_def (m n : ℕ) :
    ibsCompositions m n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 m).filter (fun i ↦ ∑ j, i j = m) := by
  rw [ibsCompositions]

@[simp]
theorem mem_ibsCompositions {m n : ℕ} {i : Fin n → ℕ} :
    i ∈ ibsCompositions m n ↔ (∀ j, 1 ≤ i j ∧ i j ≤ m) ∧ ∑ j, i j = m := by
  rw [ibsCompositions_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp [Finset.mem_Icc]

theorem lt_of_mem_ibsCompositions {m n : ℕ} (hn : 2 ≤ n) {i : Fin n → ℕ}
    (hi : i ∈ ibsCompositions m n) (j : Fin n) : i j < m := by
  rw [mem_ibsCompositions] at hi
  let k : Fin n := if hj : j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hkj : k ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    by_cases hj : j.1 = 0
    · simp only [k, hj, ↓reduceDIte] at hval; omega
    · simp only [k, hj, ↓reduceDIte] at hval; exact hj hval.symm
  have hsum_ge : i j + i k ≤ ∑ l : Fin n, i l := by
    rw [← Finset.add_sum_erase Finset.univ i (Finset.mem_univ j)]
    exact Nat.add_le_add_left
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩))
      _
  have hk_ge : 1 ≤ i k := (hi.1 k).1
  omega

theorem ibsCompositions_two_two : ibsCompositions 2 2 = {fun _ ↦ 1} := by
  ext i
  simp only [mem_ibsCompositions, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
    Fin.sum_univ_two]
  omega

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Recursive inverse Born operators `𝒦ₘ(φ)` on Banach spaces, matching equations (186)–(189). -/
noncomputable def inverseBornTerm
    (K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂)
    (𝒦₁ : E₂ →L[ℝ] E₁) : ℕ → E₂ → E₁
  | 0 => fun _ ↦ 0
  | 1 => fun φ ↦ 𝒦₁ φ
  | m + 2 => fun φ ↦
    - ∑ n ∈ (Finset.Icc 2 (m + 2)).attach,
        ∑ i ∈ (ibsCompositions (m + 2) n.1).attach,
          𝒦₁ (K n.1 (fun j ↦ inverseBornTerm K 𝒦₁ (i.1 j) φ))
  termination_by m => m
  decreasing_by
    have hn : 2 ≤ n.1 := (Finset.mem_Icc.mp n.2).1
    exact lt_of_mem_ibsCompositions hn i.2 j

@[simp]
theorem inverseBornTerm_zero
    (K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂)
    (𝒦₁ : E₂ →L[ℝ] E₁) (φ : E₂) :
    inverseBornTerm K 𝒦₁ 0 φ = 0 := by
  rw [inverseBornTerm.eq_1]

@[simp]
theorem inverseBornTerm_one
    (K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂)
    (𝒦₁ : E₂ →L[ℝ] E₁) (φ : E₂) :
    inverseBornTerm K 𝒦₁ 1 φ = 𝒦₁ φ := by
  rw [inverseBornTerm.eq_2]

theorem inverseBornTerm_succ_succ
    (K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂)
    (𝒦₁ : E₂ →L[ℝ] E₁) (m : ℕ) (φ : E₂) :
    inverseBornTerm K 𝒦₁ (m + 2) φ =
      - ∑ n ∈ Finset.Icc 2 (m + 2), ∑ i ∈ ibsCompositions (m + 2) n,
          𝒦₁ (K n (fun j ↦ inverseBornTerm K 𝒦₁ (i j) φ)) := by
  conv_lhs =>
    rw [show m + 2 = m.succ.succ from rfl, inverseBornTerm.eq_3]
    dsimp only
  congr 1
  have h_inner : ∀ n ∈ (Finset.Icc 2 (m + 2)).attach,
      (∑ i ∈ (ibsCompositions (m + 2) n.1).attach,
        𝒦₁ (K n.1 (fun j ↦ inverseBornTerm K 𝒦₁ (i.1 j) φ))) =
      ∑ i ∈ ibsCompositions (m + 2) n.1,
        𝒦₁ (K n.1 (fun j ↦ inverseBornTerm K 𝒦₁ (i j) φ)) := fun n _ ↦
    Finset.sum_attach (ibsCompositions (m + 2) n.1)
      (fun i ↦ 𝒦₁ (K n.1 (fun j ↦ inverseBornTerm K 𝒦₁ (i j) φ)))
  rw [Finset.sum_congr rfl h_inner]
  exact Finset.sum_attach (Finset.Icc 2 (m + 2)) fun n ↦
    ∑ i ∈ ibsCompositions (m + 2) n, 𝒦₁ (K n (fun j ↦ inverseBornTerm K 𝒦₁ (i j) φ))

theorem inverseBornTerm_two
    (K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂)
    (𝒦₁ : E₂ →L[ℝ] E₁) (φ : E₂) :
    inverseBornTerm K 𝒦₁ 2 φ = - 𝒦₁ (K 2 (fun _ ↦ 𝒦₁ φ)) := by
  rw [inverseBornTerm_succ_succ, Finset.Icc_self, Finset.sum_singleton, ibsCompositions_two_two,
    Finset.sum_singleton]
  simp only [inverseBornTerm_one]

end CompositionsAndOperators

section Radii

/-- Auxiliary constant `C = max 2 (‖𝒦₁‖ * ν)` in the inverse Born convergence radius. -/
def ibsC (opNormK1 ν_abs : ℝ) : ℝ := max 2 (opNormK1 * ν_abs)

theorem ibsC_def (opNormK1 ν_abs : ℝ) : ibsC opNormK1 ν_abs = max 2 (opNormK1 * ν_abs) := by
  rw [ibsC]

/-- Convergence radius `r` for the abstract inverse Born series. -/
noncomputable def ibsRadius (opNormK1 ν_abs μ_abs : ℝ) : ℝ :=
  (1 / (2 * μ_abs)) *
    (Real.sqrt (16 * (ibsC opNormK1 ν_abs) ^ 2 + 1) - 4 * ibsC opNormK1 ν_abs)

theorem ibsRadius_def (opNormK1 ν_abs μ_abs : ℝ) :
    ibsRadius opNormK1 ν_abs μ_abs =
      (1 / (2 * μ_abs)) *
        (Real.sqrt (16 * (ibsC opNormK1 ν_abs) ^ 2 + 1) - 4 * ibsC opNormK1 ν_abs) := by
  rw [ibsRadius]

/-- Error-estimate threshold radius `(1 / μ) * (1 - √(a / (1 + a)))` for `max ‖β‖ ‖β̃‖`. -/
noncomputable def ibsErrorRadius (opNormK1 ν_abs μ_abs : ℝ) : ℝ :=
  (1 / μ_abs) * (1 - Real.sqrt ((opNormK1 * ν_abs) / (1 + opNormK1 * ν_abs)))

theorem ibsErrorRadius_def (opNormK1 ν_abs μ_abs : ℝ) :
    ibsErrorRadius opNormK1 ν_abs μ_abs =
      (1 / μ_abs) * (1 - Real.sqrt ((opNormK1 * ν_abs) / (1 + opNormK1 * ν_abs))) := by
  rw [ibsErrorRadius]

/-- Exact majorant radius `1 / (μ * (√(a + 1) + √a)^2)` of convergence for the IBS majorant. -/
noncomputable def ibsExactRadius (opNormK1 ν_abs μ_abs : ℝ) : ℝ :=
  1 / (μ_abs * (Real.sqrt (opNormK1 * ν_abs + 1) + Real.sqrt (opNormK1 * ν_abs)) ^ 2)

theorem ibsExactRadius_def (opNormK1 ν_abs μ_abs : ℝ) :
    ibsExactRadius opNormK1 ν_abs μ_abs =
      1 / (μ_abs * (Real.sqrt (opNormK1 * ν_abs + 1) + Real.sqrt (opNormK1 * ν_abs)) ^ 2) := by
  rw [ibsExactRadius]

theorem ibsExactRadius_one_mul (opNormK1 ν_abs μ_abs : ℝ) :
    ibsExactRadius 1 (opNormK1 * ν_abs) μ_abs = ibsExactRadius opNormK1 ν_abs μ_abs := by
  simp only [ibsExactRadius_def, one_mul]

theorem ibsErrorRadius_one_mul (opNormK1 ν_abs μ_abs : ℝ) :
    ibsErrorRadius 1 (opNormK1 * ν_abs) μ_abs = ibsErrorRadius opNormK1 ν_abs μ_abs := by
  simp only [ibsErrorRadius_def, one_mul]

theorem ibsRadius_pos {opNormK1 ν_abs μ_abs : ℝ}
    (_h1 : 0 ≤ opNormK1) (_hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs) :
    0 < ibsRadius opNormK1 ν_abs μ_abs := by
  rw [ibsRadius_def]
  have hC : 0 ≤ ibsC opNormK1 ν_abs := le_trans (by norm_num) (le_max_left 2 _)
  have hsqrt : 4 * ibsC opNormK1 ν_abs < Real.sqrt (16 * (ibsC opNormK1 ν_abs) ^ 2 + 1) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  exact mul_pos (div_pos one_pos (by linarith)) (sub_pos.mpr hsqrt)

theorem ibsErrorRadius_pos {opNormK1 ν_abs μ_abs : ℝ}
    (h1 : 0 ≤ opNormK1) (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs) :
    0 < ibsErrorRadius opNormK1 ν_abs μ_abs := by
  rw [ibsErrorRadius_def]
  have ha : 0 ≤ opNormK1 * ν_abs := mul_nonneg h1 hν
  have hlt : (opNormK1 * ν_abs) / (1 + opNormK1 * ν_abs) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hsqrt : Real.sqrt ((opNormK1 * ν_abs) / (1 + opNormK1 * ν_abs)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (div_nonneg ha (by linarith)) hlt
  exact mul_pos (div_pos one_pos hμ) (sub_pos.mpr hsqrt)

theorem ibsExactRadius_pos {opNormK1 ν_abs μ_abs : ℝ}
    (h1 : 0 ≤ opNormK1) (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs) :
    0 < ibsExactRadius opNormK1 ν_abs μ_abs := by
  rw [ibsExactRadius_def]
  have hsq : 0 < Real.sqrt (opNormK1 * ν_abs + 1) + Real.sqrt (opNormK1 * ν_abs) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith [mul_nonneg h1 hν]))
      (Real.sqrt_nonneg _)
  exact div_pos one_pos (mul_pos hμ (sq_pos_of_pos hsq))

theorem ibsRadius_lt_exact {opNormK1 ν_abs μ_abs : ℝ}
    (h1 : 0 ≤ opNormK1) (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs) :
    ibsRadius opNormK1 ν_abs μ_abs < ibsExactRadius opNormK1 ν_abs μ_abs := by
  rw [ibsRadius_def, ibsExactRadius_def]
  set a := opNormK1 * ν_abs
  set C := ibsC opNormK1 ν_abs
  have ha : 0 ≤ a := mul_nonneg h1 hν
  have hC2 : 2 ≤ C := le_max_left 2 a
  have hCa : a ≤ C := le_max_right 2 a
  have hC0 : 0 ≤ C := by linarith
  set S := Real.sqrt (16 * C ^ 2 + 1)
  have hS_gt : 4 * C < S := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hS_sq : S ^ 2 = 16 * C ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hS_pos : 0 < S + 4 * C := by linarith
  have h_eq : (1 / (2 * μ_abs)) * (S - 4 * C) = 1 / (μ_abs * (2 * (S + 4 * C))) := by
    have hdiff : S - 4 * C = 1 / (S + 4 * C) :=
      eq_one_div_of_mul_eq_one_left (by nlinarith)
    rw [hdiff]
    field_simp
  rw [h_eq]
  have h_sqrt_prod : Real.sqrt ((a + 1) * a) < a + 1 / 2 := by
    have hlt := Real.sqrt_lt_sqrt (mul_nonneg (by linarith) ha)
      (by nlinarith : (a + 1) * a < (a + 1 / 2) ^ 2)
    rwa [Real.sqrt_sq (by linarith)] at hlt
  have h_exact_den :
      (Real.sqrt (a + 1) + Real.sqrt a) ^ 2 = 2 * a + 1 + 2 * Real.sqrt ((a + 1) * a) := by
    have h1sq : Real.sqrt (a + 1) ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
    have h0sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hmul : Real.sqrt (a + 1) * Real.sqrt a = Real.sqrt ((a + 1) * a) :=
      (Real.sqrt_mul (by linarith) a).symm
    nlinarith
  have hD_pos : 0 < (Real.sqrt (a + 1) + Real.sqrt a) ^ 2 :=
    sq_pos_of_pos
      (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _))
  refine one_div_lt_one_div_of_lt (mul_pos hμ hD_pos) ?_
  exact mul_lt_mul_of_pos_left (by linarith) hμ

end Radii

section MajorantAndConvergence

/-- Scalar majorant sequence `cₘ` bounding `‖inverseBornTerm K 𝒦₁ m φ‖ / ‖𝒦₁ φ‖^m`. -/
noncomputable def ibsMajorantCoeff (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    a * ∑ n ∈ (Finset.Icc 2 (m + 2)).attach,
      b ^ (n.1 - 1) * ∑ i ∈ (ibsCompositions (m + 2) n.1).attach,
        ∏ j, ibsMajorantCoeff a b (i.1 j)
  termination_by m => m
  decreasing_by
    have hn : 2 ≤ n.1 := (Finset.mem_Icc.mp n.2).1
    exact lt_of_mem_ibsCompositions hn i.2 j

@[simp]
theorem ibsMajorantCoeff_zero (a b : ℝ) : ibsMajorantCoeff a b 0 = 0 := by
  rw [ibsMajorantCoeff.eq_1]

@[simp]
theorem ibsMajorantCoeff_one (a b : ℝ) : ibsMajorantCoeff a b 1 = 1 := by
  rw [ibsMajorantCoeff.eq_2]

theorem ibsMajorantCoeff_succ_succ (a b : ℝ) (m : ℕ) :
    ibsMajorantCoeff a b (m + 2) =
      a * ∑ n ∈ Finset.Icc 2 (m + 2),
        b ^ (n - 1) * ∑ i ∈ ibsCompositions (m + 2) n,
          ∏ j, ibsMajorantCoeff a b (i j) := by
  conv_lhs => rw [show m + 2 = m.succ.succ from rfl, ibsMajorantCoeff.eq_3]
  congr 1
  have h_inner : ∀ n ∈ (Finset.Icc 2 (m + 2)).attach,
      b ^ (n.1 - 1) * ∑ i ∈ (ibsCompositions (m + 2) n.1).attach,
          ∏ j, ibsMajorantCoeff a b (i.1 j) =
        b ^ (n.1 - 1) * ∑ i ∈ ibsCompositions (m + 2) n.1,
          ∏ j, ibsMajorantCoeff a b (i j) := fun n _ ↦ by
    congr 1
    exact Finset.sum_attach (ibsCompositions (m + 2) n.1)
      (fun i ↦ ∏ j, ibsMajorantCoeff a b (i j))
  rw [Finset.sum_congr rfl h_inner]
  exact Finset.sum_attach (Finset.Icc 2 (m + 2)) fun n ↦
    b ^ (n - 1) * ∑ i ∈ ibsCompositions (m + 2) n, ∏ j, ibsMajorantCoeff a b (i j)

theorem ibsMajorantCoeff_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : ℕ, 0 ≤ ibsMajorantCoeff a b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · rw [ibsMajorantCoeff_zero]
    · rw [ibsMajorantCoeff_one]; exact zero_le_one
    · rw [ibsMajorantCoeff_succ_succ]
      refine mul_nonneg ha (Finset.sum_nonneg fun n hn ↦ mul_nonneg (pow_nonneg hb _) ?_)
      refine Finset.sum_nonneg fun i hi ↦ Finset.prod_nonneg fun j _ ↦ ih (i j) ?_
      exact lt_of_mem_ibsCompositions (Finset.mem_Icc.mp hn).1 hi j

theorem norm_inverseBornTerm_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂}
    {𝒦₁ : E₂ →L[ℝ] E₁} {ν_abs μ_abs : ℝ}
    (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs)
    (hK : ∀ n ≥ 1, ‖K n‖ ≤ ν_abs * μ_abs ^ (n - 1))
    {m : ℕ} (hm : 1 ≤ m) (φ : E₂) :
    ‖inverseBornTerm K 𝒦₁ m φ‖ ≤
      ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs m * ‖𝒦₁ φ‖ ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · omega
    · simp only [zero_add, inverseBornTerm_one, ibsMajorantCoeff_one, one_mul, pow_one, le_rfl]
    · rw [inverseBornTerm_succ_succ, ibsMajorantCoeff_succ_succ, norm_neg]
      have h_outer :
          ‖∑ n ∈ Finset.Icc 2 (m + 2), ∑ i ∈ ibsCompositions (m + 2) n,
              𝒦₁ (K n (fun j ↦ inverseBornTerm K 𝒦₁ (i j) φ))‖ ≤
            ∑ n ∈ Finset.Icc 2 (m + 2), ∑ i ∈ ibsCompositions (m + 2) n,
              (‖𝒦₁‖ * ν_abs) * μ_abs ^ (n - 1) *
                (∏ j, ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (i j)) * ‖𝒦₁ φ‖ ^ (m + 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have h_prod :
            ∏ j : Fin n, ‖inverseBornTerm K 𝒦₁ (i j) φ‖ ≤
              (∏ j : Fin n, ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (i j)) * ‖𝒦₁ φ‖ ^ (m + 2) := by
          have h_each : ∀ j ∈ (Finset.univ : Finset (Fin n)),
              ‖inverseBornTerm K 𝒦₁ (i j) φ‖ ≤
                ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (i j) * ‖𝒦₁ φ‖ ^ (i j) := fun j _ ↦
            ih (i j) (lt_of_mem_ibsCompositions hn2 hi j) ((mem_ibsCompositions.mp hi).1 j).1
          calc
            ∏ j : Fin n, ‖inverseBornTerm K 𝒦₁ (i j) φ‖
              ≤ ∏ j : Fin n, (ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (i j) * ‖𝒦₁ φ‖ ^ (i j)) :=
                Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) h_each
            _ = (∏ j : Fin n, ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (i j)) *
                  ‖𝒦₁ φ‖ ^ (m + 2) := by
                rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
                  (mem_ibsCompositions.mp hi).2]
        calc
          ‖𝒦₁ (K n (fun j ↦ inverseBornTerm K 𝒦₁ (i j) φ))‖
            ≤ ‖𝒦₁‖ * (‖K n‖ * ∏ j : Fin n, ‖inverseBornTerm K 𝒦₁ (i j) φ‖) :=
              (𝒦₁.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((K n).le_opNorm _) (norm_nonneg 𝒦₁))
          _ ≤ ‖𝒦₁‖ * ((ν_abs * μ_abs ^ (n - 1)) *
                ((∏ j, ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (i j)) * ‖𝒦₁ φ‖ ^ (m + 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hK n (by omega)) h_prod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  (mul_nonneg hν (pow_nonneg hμ.le _)))
                (norm_nonneg 𝒦₁)
          _ = (‖𝒦₁‖ * ν_abs) * μ_abs ^ (n - 1) *
                (∏ j, ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (i j)) * ‖𝒦₁ φ‖ ^ (m + 2) := by
              ring
      refine h_outer.trans_eq ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Smaller positive root `Y_*` of `b * (a + 1) * Y^2 - (1 + b * z) * Y + z = 0`. -/
noncomputable def ibsMajorantRoot (a b z : ℝ) : ℝ :=
  ((1 + b * z) - Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z)) / (2 * b * (a + 1))

theorem ibsMajorantRoot_def (a b z : ℝ) :
    ibsMajorantRoot a b z =
      ((1 + b * z) - Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z)) / (2 * b * (a + 1)) := by
  rw [ibsMajorantRoot]

private lemma exactRadius_root_ident {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hz : z < ibsExactRadius 1 a b) :
    let rP := (Real.sqrt (a + 1) + Real.sqrt a) ^ 2
    let rM := (Real.sqrt (a + 1) - Real.sqrt a) ^ 2
    rP * rM = 1 ∧ rP + rM = 4 * a + 2 ∧ rM ≤ rP ∧ b * z < rM ∧ rP * (b * z) < 1 := by
  rw [ibsExactRadius_def, one_mul] at hz
  set rP := (Real.sqrt (a + 1) + Real.sqrt a) ^ 2
  set rM := (Real.sqrt (a + 1) - Real.sqrt a) ^ 2
  have h1sq : Real.sqrt (a + 1) ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
  have h0sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hrP_pos : 0 < rP :=
    sq_pos_of_pos
      (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _))
  have hrPM_mul : rP * rM = 1 := by
    have hd : (Real.sqrt (a + 1) + Real.sqrt a) * (Real.sqrt (a + 1) - Real.sqrt a) = 1 := by
      nlinarith
    calc
      rP * rM = ((Real.sqrt (a + 1) + Real.sqrt a) * (Real.sqrt (a + 1) - Real.sqrt a)) ^ 2 := by
        ring
      _ = 1 := by rw [hd, one_pow]
  have hrPM_add : rP + rM = 4 * a + 2 := by
    calc
      rP + rM = 2 * (Real.sqrt (a + 1) ^ 2 + Real.sqrt a ^ 2) := by ring
      _ = 4 * a + 2 := by rw [h1sq, h0sq]; ring
  have hrM_le_rP : rM ≤ rP := by
    have hle : |Real.sqrt (a + 1) - Real.sqrt a| ≤ Real.sqrt (a + 1) + Real.sqrt a := by
      rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg (a + 1), Real.sqrt_nonneg a]
    calc
      rM = |Real.sqrt (a + 1) - Real.sqrt a| ^ 2 := (sq_abs _).symm
      _ ≤ rP := pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hbz_lt_div : b * z < 1 / rP := by
    have : z * (b * rP) < 1 := (lt_div_iff₀ (mul_pos hb hrP_pos)).mp hz
    rw [lt_div_iff₀ hrP_pos]; linarith
  have hrP_bz : rP * (b * z) < 1 := by
    have := mul_lt_mul_of_pos_left hbz_lt_div hrP_pos
    rwa [mul_one_div_cancel hrP_pos.ne'] at this
  have hbz_lt : b * z < rM := by
    rw [eq_one_div_of_mul_eq_one_right hrPM_mul]
    exact hbz_lt_div
  exact ⟨hrPM_mul, hrPM_add, hrM_le_rP, hbz_lt, hrP_bz⟩

private lemma ibsMajorantRoot_disc_pos {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) :
    0 < (1 + b * z) ^ 2 - 4 * b * (a + 1) * z := by
  obtain ⟨hrPM_mul, hrPM_add, hrM_le_rP, _, hrP_bz⟩ := exactRadius_root_ident ha hb hz
  set rP := (Real.sqrt (a + 1) + Real.sqrt a) ^ 2
  set rM := (Real.sqrt (a + 1) - Real.sqrt a) ^ 2
  have h_fac :
      (1 + b * z) ^ 2 - 4 * b * (a + 1) * z = (1 - rP * (b * z)) * (1 - rM * (b * z)) := by
    calc
      (1 + b * z) ^ 2 - 4 * b * (a + 1) * z = 1 - (4 * a + 2) * (b * z) + (b * z) ^ 2 := by ring
      _ = 1 - (rP + rM) * (b * z) + (rP * rM) * (b * z) ^ 2 := by rw [hrPM_add, hrPM_mul, one_mul]
      _ = (1 - rP * (b * z)) * (1 - rM * (b * z)) := by ring
  rw [h_fac]
  have hrM_bz : rM * (b * z) < 1 :=
    (mul_le_mul_of_nonneg_right hrM_le_rP (mul_nonneg hb.le hz0)).trans_lt hrP_bz
  exact mul_pos (sub_pos.mpr hrP_bz) (sub_pos.mpr hrM_bz)

theorem ibsMajorantRoot_nonneg {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) :
    0 ≤ ibsMajorantRoot a b z := by
  rw [ibsMajorantRoot_def]
  have _ := ibsMajorantRoot_disc_pos ha hb hz0 hz
  have hle : (1 + b * z) ^ 2 - 4 * b * (a + 1) * z ≤ (1 + b * z) ^ 2 := by
    have : 0 ≤ 4 * b * (a + 1) * z := by positivity
    linarith
  have hsqrt_le : Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z) ≤ 1 + b * z :=
    (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  exact div_nonneg (sub_nonneg.mpr hsqrt_le) (by positivity)

theorem ibsMajorantRoot_sq_eq {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) :
    b * (a + 1) * (ibsMajorantRoot a b z) ^ 2 - (1 + b * z) * ibsMajorantRoot a b z + z = 0 := by
  rw [ibsMajorantRoot_def]
  set Δ := (1 + b * z) ^ 2 - 4 * b * (a + 1) * z
  have hS_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (ibsMajorantRoot_disc_pos ha hb hz0 hz).le
  have hden : (2 * b * (a + 1)) ≠ 0 := by positivity
  field_simp [hden]
  nlinarith

theorem mul_ibsMajorantRoot_lt {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (_hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) :
    b * ibsMajorantRoot a b z < 1 - Real.sqrt (a / (1 + a)) := by
  rw [ibsMajorantRoot_def]
  obtain ⟨_, _, _, hbz_lt, _⟩ := exactRadius_root_ident ha hb hz
  have h1sq : Real.sqrt (a + 1) ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
  have h0sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hrM_eq : (Real.sqrt (a + 1) - Real.sqrt a) ^ 2 =
      2 * a + 1 - 2 * (Real.sqrt (a + 1) * Real.sqrt a) := by
    calc
      (Real.sqrt (a + 1) - Real.sqrt a) ^ 2
        = Real.sqrt (a + 1) ^ 2 + Real.sqrt a ^ 2 -
            2 * (Real.sqrt (a + 1) * Real.sqrt a) := by ring
      _ = 2 * a + 1 - 2 * (Real.sqrt (a + 1) * Real.sqrt a) := by rw [h1sq, h0sq]; ring
  have h_rhs :
      2 * (a + 1) * (1 - Real.sqrt (a / (1 + a))) =
        2 * (a + 1) - 2 * (Real.sqrt (a + 1) * Real.sqrt a) := by
    rw [Real.sqrt_div ha, add_comm 1 a]
    have hne : Real.sqrt (a + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    calc
      2 * (a + 1) * (1 - Real.sqrt a / Real.sqrt (a + 1))
        = 2 * (a + 1) - 2 * (Real.sqrt (a + 1) ^ 2 / Real.sqrt (a + 1)) * Real.sqrt a := by
          rw [h1sq]; ring
      _ = 2 * (a + 1) - 2 * (Real.sqrt (a + 1) * Real.sqrt a) := by
          rw [sq, mul_div_cancel_right₀ _ hne]; ring
  have h_num_lt :
      (1 + b * z) - Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z) <
        2 * (a + 1) * (1 - Real.sqrt (a / (1 + a))) := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z) :=
      Real.sqrt_nonneg _
    linarith
  have h_eq :
      b * (((1 + b * z) - Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z)) /
          (2 * b * (a + 1))) =
        ((1 + b * z) - Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z)) / (2 * (a + 1)) := by
    field_simp [hb.ne']
  rw [h_eq, div_lt_iff₀ (by linarith)]
  simpa [mul_comm (1 - Real.sqrt (a / (1 + a)))] using h_num_lt

theorem mul_ibsMajorantRoot_lt_one {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) :
    b * ibsMajorantRoot a b z < 1 := by
  have h1 := mul_ibsMajorantRoot_lt ha hb hz0 hz
  linarith [Real.sqrt_nonneg (a / (1 + a))]

theorem ibsMajorantRoot_fixedPoint {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) :
    ibsMajorantRoot a b z =
      z + a * b * (ibsMajorantRoot a b z) ^ 2 / (1 - b * ibsMajorantRoot a b z) := by
  have hq : b * ibsMajorantRoot a b z < 1 := mul_ibsMajorantRoot_lt_one ha hb hz0 hz
  have hden : 1 - b * ibsMajorantRoot a b z ≠ 0 := by linarith
  have hsq := ibsMajorantRoot_sq_eq ha hb hz0 hz
  have hmul : ibsMajorantRoot a b z * (1 - b * ibsMajorantRoot a b z) =
      z * (1 - b * ibsMajorantRoot a b z) + a * b * (ibsMajorantRoot a b z) ^ 2 := by
    linarith
  calc
    ibsMajorantRoot a b z
      = (ibsMajorantRoot a b z * (1 - b * ibsMajorantRoot a b z)) /
          (1 - b * ibsMajorantRoot a b z) := (mul_div_cancel_right₀ _ hden).symm
    _ = (z * (1 - b * ibsMajorantRoot a b z) + a * b * (ibsMajorantRoot a b z) ^ 2) /
          (1 - b * ibsMajorantRoot a b z) := by rw [hmul]
    _ = z + a * b * (ibsMajorantRoot a b z) ^ 2 / (1 - b * ibsMajorantRoot a b z) := by
        rw [add_div, mul_div_cancel_right₀ _ hden]

private lemma sum_Icc_two_majorantCoeff_le {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) {M : ℕ}
    (hIH : ∑ m ∈ Finset.Icc 1 M, ibsMajorantCoeff a b m * z ^ m ≤ ibsMajorantRoot a b z) :
    ∑ k ∈ Finset.Icc 2 (M + 1), ibsMajorantCoeff a b k * z ^ k ≤
      a * b * (ibsMajorantRoot a b z) ^ 2 / (1 - b * ibsMajorantRoot a b z) := by
  set Y := ibsMajorantRoot a b z
  have hY0 : 0 ≤ Y := ibsMajorantRoot_nonneg ha hb hz0 hz
  have hq_lt : b * Y < 1 := mul_ibsMajorantRoot_lt_one ha hb hz0 hz
  have hS0 : 0 ≤ ∑ m ∈ Finset.Icc 1 M, ibsMajorantCoeff a b m * z ^ m :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (ibsMajorantCoeff_nonneg ha hb.le m) (pow_nonneg hz0 _)
  have h_step1 :
      ∑ k ∈ Finset.Icc 2 (M + 1), ibsMajorantCoeff a b k * z ^ k =
        a * ∑ n ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 2 (M + 1),
          if n ≤ k then
            b ^ (n - 1) * ∑ i ∈ ibsCompositions k n,
              ∏ j : Fin n, (ibsMajorantCoeff a b (i j) * z ^ (i j))
          else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkM : k ≤ M + 1 := (Finset.mem_Icc.mp hk).2
    have hk_eq : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk_eq, ibsMajorantCoeff_succ_succ]
    rw [← hk_eq, mul_assoc, Finset.sum_mul]
    congr 1
    have h_filter : Finset.Icc 2 k = (Finset.Icc 2 (M + 1)).filter (· ≤ k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [h_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hnk
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h_z : z ^ k = ∏ j : Fin n, z ^ (i j) := by
        rw [Finset.prod_pow_eq_pow_sum, (mem_ibsCompositions.mp hi).2]
      rw [h_z, ← Finset.prod_mul_distrib]
    · simp
  have h_each_n : ∀ n ∈ Finset.Icc 2 (M + 1),
      (∑ k ∈ Finset.Icc 2 (M + 1),
        if n ≤ k then
          b ^ (n - 1) * ∑ i ∈ ibsCompositions k n,
            ∏ j : Fin n, (ibsMajorantCoeff a b (i j) * z ^ (i j))
        else 0) ≤ b ^ (n - 1) * Y ^ n := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h_factor :
        (∑ k ∈ Finset.Icc 2 (M + 1),
          if n ≤ k then
            b ^ (n - 1) * ∑ i ∈ ibsCompositions k n,
              ∏ j : Fin n, (ibsMajorantCoeff a b (i j) * z ^ (i j))
          else 0) =
          b ^ (n - 1) * ∑ k ∈ (Finset.Icc 2 (M + 1)).filter (n ≤ ·),
            ∑ i ∈ ibsCompositions k n,
              ∏ j : Fin n, (ibsMajorantCoeff a b (i j) * z ^ (i j)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [h_factor]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb.le _)
    let s := ((Finset.Icc 2 (M + 1)).filter (n ≤ ·)).sigma (fun k ↦ ibsCompositions k n)
    let F : (Fin n → ℕ) → ℝ := fun i ↦ ∏ j : Fin n, (ibsMajorantCoeff a b (i j) * z ^ (i j))
    have hF_nonneg : ∀ i, 0 ≤ F i := fun i ↦
      Finset.prod_nonneg fun j _ ↦
        mul_nonneg (ibsMajorantCoeff_nonneg ha hb.le _) (pow_nonneg hz0 _)
    have h_inj : ∀ x ∈ s, ∀ y ∈ s, Sigma.snd x = Sigma.snd y → x = y := by
      rintro ⟨k₁, i₁⟩ hx ⟨k₂, i₂⟩ hy hxy
      dsimp only at hxy
      simp only [s, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have hk : k₁ = k₂ := by
        rw [← (mem_ibsCompositions.mp hx.2).2, ← (mem_ibsCompositions.mp hy.2).2, hxy]
      subst hk; rw [hxy]
    have h_sub : s.image Sigma.snd ⊆ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 M := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨⟨k, i'⟩, hk, rfl⟩
      dsimp only
      simp only [s, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      exact ⟨((mem_ibsCompositions.mp hk.2).1 j).1,
        by have := lt_of_mem_ibsCompositions hn2 hk.2 j; omega⟩
    calc
      ∑ k ∈ (Finset.Icc 2 (M + 1)).filter (n ≤ ·), ∑ i ∈ ibsCompositions k n, F i
        = ∑ x ∈ s, F x.2 := by
          dsimp only [s]
          exact Finset.sum_sigma' ((Finset.Icc 2 (M + 1)).filter (n ≤ ·))
            (fun k ↦ ibsCompositions k n) (fun _ i ↦ F i)
      _ = ∑ i ∈ s.image Sigma.snd, F i := (Finset.sum_image h_inj).symm
      _ ≤ ∑ i ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 M, F i :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub fun i _ _ ↦ hF_nonneg i
      _ = (∑ m ∈ Finset.Icc 1 M, ibsMajorantCoeff a b m * z ^ m) ^ n :=
          (Finset.sum_pow' (Finset.Icc 1 M) (fun m ↦ ibsMajorantCoeff a b m * z ^ m) n).symm
      _ ≤ Y ^ n := pow_le_pow_left₀ hS0 hIH n
  rw [h_step1]
  calc
    a * ∑ n ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 2 (M + 1),
        (if n ≤ k then b ^ (n - 1) * ∑ i ∈ ibsCompositions k n,
          ∏ j : Fin n, (ibsMajorantCoeff a b (i j) * z ^ (i j)) else 0)
      ≤ a * ∑ n ∈ Finset.Icc 2 (M + 1), b ^ (n - 1) * Y ^ n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_each_n) ha
    _ = a * b * Y ^ 2 * ∑ n ∈ Finset.Icc 2 (M + 1), (b * Y) ^ (n - 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hb1 : b ^ (n - 1) = b * b ^ (n - 2) := by
          calc
            b ^ (n - 1) = b ^ (1 + (n - 2)) := by congr 1; omega
            _ = b * b ^ (n - 2) := by rw [pow_add, pow_one]
        have hY2 : Y ^ n = Y ^ 2 * Y ^ (n - 2) := by
          rw [← pow_add, show 2 + (n - 2) = n from by omega]
        rw [hb1, hY2, mul_pow]; ring
    _ ≤ a * b * Y ^ 2 * (1 - b * Y)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h_geom_eq :
            ∑ n ∈ Finset.Icc 2 (M + 1), (b * Y) ^ (n - 2) = ∑ k ∈ Finset.range M, (b * Y) ^ k :=
          Finset.sum_nbij' (fun n ↦ n - 2) (fun k ↦ k + 2)
            (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
            (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
            (fun n hn ↦ by have := Finset.mem_Icc.mp hn; omega)
            (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
        rw [h_geom_eq]
        have h_mul : (∑ k ∈ Finset.range M, (b * Y) ^ k) * (1 - b * Y) ≤ 1 := by
          rw [geom_sum_mul_neg]
          linarith [pow_nonneg (mul_nonneg hb.le hY0) M]
        rw [← one_div, le_div_iff₀ (sub_pos.mpr hq_lt)]
        exact h_mul
    _ = a * b * Y ^ 2 / (1 - b * Y) := (div_eq_mul_inv _ _).symm

theorem ibsMajorantCoeff_partial_sum_le {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ibsMajorantCoeff a b m * z ^ m ≤ ibsMajorantRoot a b z := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    exact ibsMajorantRoot_nonneg ha hb hz0 hz
  | succ M ih =>
    have h_eq : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_eq, Finset.sum_insert (by simp), ibsMajorantCoeff_one, one_mul, pow_one]
    have h_tail := sum_Icc_two_majorantCoeff_le ha hb hz0 hz ih
    have hfp := ibsMajorantRoot_fixedPoint ha hb hz0 hz
    linarith

theorem ibsMajorantSeries_summable {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hz : z < ibsExactRadius 1 a b) :
    Summable (fun m ↦ ibsMajorantCoeff a b (m + 1) * z ^ (m + 1)) ∧
      ∑' m, ibsMajorantCoeff a b (m + 1) * z ^ (m + 1) ≤ ibsMajorantRoot a b z := by
  have hf_nonneg : ∀ m : ℕ, 0 ≤ ibsMajorantCoeff a b (m + 1) * z ^ (m + 1) :=
    fun m ↦ mul_nonneg (ibsMajorantCoeff_nonneg ha hb.le _) (pow_nonneg hz0 _)
  have h_range_le : ∀ M : ℕ,
      ∑ m ∈ Finset.range M,
        ibsMajorantCoeff a b (m + 1) * z ^ (m + 1) ≤ ibsMajorantRoot a b z := by
    intro M
    have h_eq :
        ∑ m ∈ Finset.range M, ibsMajorantCoeff a b (m + 1) * z ^ (m + 1) =
          ∑ m ∈ Finset.Icc 1 M, ibsMajorantCoeff a b m * z ^ m :=
      Finset.sum_nbij' (fun m ↦ m + 1) (fun m ↦ m - 1)
        (fun m hm ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun _ _ ↦ by omega)
        (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega) (fun _ _ ↦ rfl)
    rw [h_eq]
    exact ibsMajorantCoeff_partial_sum_le ha hb hz0 hz M
  exact ⟨summable_of_sum_range_le hf_nonneg h_range_le,
    Real.tsum_le_of_sum_range_le hf_nonneg h_range_le⟩

theorem inverseBornSeries_summable_of_lt_exact
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂}
    {𝒦₁ : E₂ →L[ℝ] E₁} {φ : E₂} {ν_abs μ_abs : ℝ}
    (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs)
    (hK : ∀ n ≥ 1, ‖K n‖ ≤ ν_abs * μ_abs ^ (n - 1))
    (hφ : ‖𝒦₁ φ‖ < ibsExactRadius ‖𝒦₁‖ ν_abs μ_abs) :
    Summable (fun m ↦ inverseBornTerm K 𝒦₁ (m + 1) φ) ∧
      Summable (fun m ↦ ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖) ∧
      ∑' m, ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖ < ibsErrorRadius ‖𝒦₁‖ ν_abs μ_abs := by
  have ha : 0 ≤ ‖𝒦₁‖ * ν_abs := mul_nonneg (norm_nonneg 𝒦₁) hν
  have hz_lt : ‖𝒦₁ φ‖ < ibsExactRadius 1 (‖𝒦₁‖ * ν_abs) μ_abs := by
    rwa [ibsExactRadius_one_mul]
  obtain ⟨hmaj_sum, hmaj_tsum⟩ := ibsMajorantSeries_summable ha hμ (norm_nonneg _) hz_lt
  have h_dom : ∀ m : ℕ,
      ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖ ≤
        ibsMajorantCoeff (‖𝒦₁‖ * ν_abs) μ_abs (m + 1) * ‖𝒦₁ φ‖ ^ (m + 1) :=
    fun m ↦ norm_inverseBornTerm_le hν hμ hK (Nat.succ_pos m) φ
  have h_norm_sum : Summable (fun m ↦ ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_dom hmaj_sum
  have h_tsum_le :
      ∑' m, ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖ ≤ ibsMajorantRoot (‖𝒦₁‖ * ν_abs) μ_abs ‖𝒦₁ φ‖ :=
    (h_norm_sum.tsum_le_tsum h_dom hmaj_sum).trans hmaj_tsum
  have h_err_eq : ibsErrorRadius ‖𝒦₁‖ ν_abs μ_abs =
      (1 - Real.sqrt ((‖𝒦₁‖ * ν_abs) / (1 + ‖𝒦₁‖ * ν_abs))) / μ_abs := by
    rw [ibsErrorRadius_def]; ring
  have h_root_lt :
      ibsMajorantRoot (‖𝒦₁‖ * ν_abs) μ_abs ‖𝒦₁ φ‖ < ibsErrorRadius ‖𝒦₁‖ ν_abs μ_abs := by
    rw [h_err_eq, lt_div_iff₀ hμ, mul_comm]
    exact mul_ibsMajorantRoot_lt ha hμ (norm_nonneg _) hz_lt
  exact ⟨h_norm_sum.of_norm, h_norm_sum, h_tsum_le.trans_lt h_root_lt⟩

theorem inverseBornSeries_summable
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂}
    {𝒦₁ : E₂ →L[ℝ] E₁} {φ : E₂} {ν_abs μ_abs : ℝ}
    (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs)
    (hK : ∀ n ≥ 1, ‖K n‖ ≤ ν_abs * μ_abs ^ (n - 1))
    (hφ : ‖𝒦₁ φ‖ < ibsRadius ‖𝒦₁‖ ν_abs μ_abs) :
    Summable (fun m ↦ inverseBornTerm K 𝒦₁ (m + 1) φ) ∧
      Summable (fun m ↦ ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖) ∧
      ∑' m, ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖ < ibsErrorRadius ‖𝒦₁‖ ν_abs μ_abs :=
  inverseBornSeries_summable_of_lt_exact hν hμ hK
    (hφ.trans (ibsRadius_lt_exact (norm_nonneg 𝒦₁) hν hμ))

end MajorantAndConvergence

section ErrorEstimate

theorem mul_lt_one_of_lt_ibsErrorRadius {a b M : ℝ} (_ha : 0 ≤ a) (hb : 0 < b)
    (hM : M < (1 / b) * (1 - Real.sqrt (a / (1 + a)))) : b * M < 1 := by
  have hbm : b * M < 1 - Real.sqrt (a / (1 + a)) := by
    have := mul_lt_mul_of_pos_left hM hb
    rwa [← mul_assoc, mul_one_div_cancel hb.ne', one_mul] at this
  linarith [Real.sqrt_nonneg (a / (1 + a))]

theorem ibsErrorCoeff_pos {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hM0 : 0 ≤ M)
    (hM : M < (1 / b) * (1 - Real.sqrt (a / (1 + a)))) :
    0 < 1 - a / (1 - b * M) ^ 2 + a := by
  have hbm : b * M < 1 - Real.sqrt (a / (1 + a)) := by
    have := mul_lt_mul_of_pos_left hM hb
    rwa [← mul_assoc, mul_one_div_cancel hb.ne', one_mul] at this
  have hbm1 : b * M < 1 := mul_lt_one_of_lt_ibsErrorRadius ha hb hM
  have h_sq_lt : a / (1 + a) < (1 - b * M) ^ 2 := by
    have hsq := pow_lt_pow_left₀ (by linarith : Real.sqrt (a / (1 + a)) < 1 - b * M)
      (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (div_nonneg ha (by linarith))] at hsq
  have h_mul : a < (1 - b * M) ^ 2 * (1 + a) :=
    (div_lt_iff₀ (by linarith : 0 < 1 + a)).mp h_sq_lt
  have h_div_lt : a / (1 - b * M) ^ 2 < 1 + a := by
    rw [div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - b * M))]
    linarith
  have _ := hM0
  linarith

theorem norm_continuousMultilinearMap_diag_sub_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {n : ℕ} (K : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂) (β βtilde : E₁) :
    ‖K (fun _ ↦ β) - K (fun _ ↦ βtilde)‖ ≤
      (n : ℝ) * ‖K‖ * (max ‖β‖ ‖βtilde‖) ^ (n - 1) * ‖β - βtilde‖ := by
  rcases n with _ | n
  · have h_eq : (fun _ : Fin 0 ↦ β) = (fun _ : Fin 0 ↦ βtilde) := funext fun j ↦ Fin.elim0 j
    simp [h_eq]
  · let v : ℕ → Fin (n + 1) → E₁ := fun k j ↦ if (j : ℕ) < k then β else βtilde
    have hv0 : v 0 = fun _ ↦ βtilde := by ext j; simp [v]
    have hvn : v (n + 1) = fun _ ↦ β := by ext j; simp [v, j.isLt]
    have h_tel : K (fun _ ↦ β) - K (fun _ ↦ βtilde) =
        ∑ k ∈ Finset.range (n + 1), (K (v (k + 1)) - K (v k)) := by
      rw [← hvn, ← hv0, Finset.sum_range_sub (fun k ↦ K (v k)) (n + 1)]
    rw [h_tel]
    refine (norm_sum_le _ _).trans ?_
    have h_each : ∀ k ∈ Finset.range (n + 1),
        ‖K (v (k + 1)) - K (v k)‖ ≤
          ‖K‖ * (max ‖β‖ ‖βtilde‖) ^ ((n + 1) - 1) * ‖β - βtilde‖ := by
      intro k hk
      let k' : Fin (n + 1) := ⟨k, Finset.mem_range.mp hk⟩
      have hv_succ : v (k + 1) = Function.update (v k) k' β := by
        ext j
        by_cases hj : j = k'
        · subst hj; simp [v, k']
        · have hj_val : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          simp only [v, show ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) from by omega]
      have hv_curr : v k = Function.update (v k) k' βtilde := by
        ext j
        by_cases hj : j = k'
        · subst hj; simp [v, k']
        · rw [Function.update_of_ne hj]
      have h_sub : K (v (k + 1)) - K (v k) = K (Function.update (v k) k' (β - βtilde)) := by
        rw [K.map_update_sub (v k) k' β βtilde, ← hv_succ, ← hv_curr]
      rw [h_sub]
      refine (K.le_opNorm _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg K)
      have h_prod_split :
          ∏ j : Fin (n + 1), ‖Function.update (v k) k' (β - βtilde) j‖ =
            ‖β - βtilde‖ * ∏ j ∈ Finset.univ.erase k', ‖v k j‖ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k'), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [h_prod_split, mul_comm ‖β - βtilde‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc
        ∏ j ∈ Finset.univ.erase k', ‖v k j‖
          ≤ ∏ _j ∈ Finset.univ.erase k', max ‖β‖ ‖βtilde‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
              dsimp only [v]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = (max ‖β‖ ‖βtilde‖) ^ ((n + 1) - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k'), Finset.card_fin]
    calc
      ∑ k ∈ Finset.range (n + 1), ‖K (v (k + 1)) - K (v k)‖
        ≤ ∑ _k ∈ Finset.range (n + 1),
            (‖K‖ * (max ‖β‖ ‖βtilde‖) ^ ((n + 1) - 1) * ‖β - βtilde‖) :=
          Finset.sum_le_sum h_each
      _ = ((n + 1 : ℕ) : ℝ) * ‖K‖ * (max ‖β‖ ‖βtilde‖) ^ ((n + 1) - 1) * ‖β - βtilde‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private def finSuccEquiv (k : ℕ) : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) where
  toFun r := (r 0, Fin.tail r)
  invFun p := Fin.cons (α := fun _ ↦ ℕ) p.1 p.2
  left_inv r := Fin.cons_self_tail r
  right_inv p := Prod.ext rfl (Fin.tail_cons (α := fun _ ↦ ℕ) p.1 p.2)

private lemma hasSum_fin_prod_norm {E₁ : Type*} [NormedAddCommGroup E₁]
    {T : ℕ → E₁} (hT : Summable (fun m ↦ ‖T m‖)) :
    ∀ k : ℕ, HasSum (fun r : Fin k → ℕ ↦ ∏ j, ‖T (r j)‖) ((∑' m, ‖T m‖) ^ k) := by
  intro k
  induction k with
  | zero =>
    have h_eq : (fun r : Fin 0 → ℕ ↦ ∏ j : Fin 0, ‖T (r j)‖) = fun _ ↦ (1 : ℝ) := by ext; simp
    rw [h_eq, pow_zero]
    exact hasSum_unique _
  | succ k ih =>
    rw [← (finSuccEquiv k).symm.hasSum_iff, pow_succ']
    have h_eq :
        (fun p : ℕ × (Fin k → ℕ) ↦
            ∏ j : Fin (k + 1), ‖T (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 j)‖) =
          fun p : ℕ × (Fin k → ℕ) ↦ ‖T p.1‖ * ∏ j : Fin k, ‖T (p.2 j)‖ := by
      ext ⟨a, b⟩; rw [Fin.prod_univ_succ]; rfl
    change HasSum
      (fun p : ℕ × (Fin k → ℕ) ↦ ∏ j : Fin (k + 1), ‖T (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 j)‖) _
    rw [h_eq]
    have h_prod_sum :
        Summable (fun p : ℕ × (Fin k → ℕ) ↦ ‖T p.1‖ * ∏ j : Fin k, ‖T (p.2 j)‖) :=
      hT.mul_of_nonneg ih.summable (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact hT.hasSum.mul ih h_prod_sum

private lemma hasSum_continuousMultilinearMap_pi
    {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℕ → E₁} {βtilde : E₁} (hT : HasSum T βtilde)
    (hT_norm : Summable (fun m ↦ ‖T m‖)) :
    ∀ (k : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E₁) F),
      HasSum (fun r : Fin k → ℕ ↦ M (fun j ↦ T (r j))) (M (fun _ ↦ βtilde)) := by
  intro k
  induction k with
  | zero =>
    intro M
    have h_eq : (fun r : Fin 0 → ℕ ↦ M (fun j ↦ T (r j))) = fun _ ↦ M (fun _ ↦ βtilde) := by
      ext r; congr 1; exact funext fun j ↦ Fin.elim0 j
    rw [h_eq]
    exact hasSum_unique _
  | succ k ih =>
    intro M
    rw [← (finSuccEquiv k).symm.hasSum_iff]
    change HasSum
      (fun p : ℕ × (Fin k → ℕ) ↦ M (fun j ↦ T (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 j)))
      (M (fun _ ↦ βtilde))
    have h_summable :
        Summable (fun p : ℕ × (Fin k → ℕ) ↦
          M (fun j ↦ T (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 j))) := by
      have h_maj : Summable (fun r : Fin (k + 1) → ℕ ↦ ‖M‖ * ∏ j, ‖T (r j)‖) :=
        (hasSum_fin_prod_norm hT_norm (k + 1)).summable.mul_left ‖M‖
      have h_maj_prod : Summable (fun p : ℕ × (Fin k → ℕ) ↦
          ‖M‖ * ∏ j, ‖T (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 j)‖) :=
        (finSuccEquiv k).symm.summable_iff.mpr h_maj
      exact Summable.of_norm_bounded h_maj_prod fun p ↦ (M.le_opNorm _).trans_eq rfl
    have h_sigma_sum :
        Summable (fun p : Σ _ : ℕ, (Fin k → ℕ) ↦
          M (fun j ↦ T (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 j))) :=
      (Equiv.sigmaEquivProd ℕ (Fin k → ℕ)).summable_iff.mpr h_summable
    have h_inner : ∀ a : ℕ,
        HasSum (fun b : Fin k → ℕ ↦ M (fun j ↦ T (Fin.cons (α := fun _ ↦ ℕ) a b j)))
          (M (Fin.cons (T a) (fun _ ↦ βtilde))) := by
      intro a
      have h_eq_curry :
          (fun b : Fin k → ℕ ↦ M (fun j ↦ T (Fin.cons (α := fun _ ↦ ℕ) a b j))) =
            fun b : Fin k → ℕ ↦ (M.curryLeft (T a)) (fun j ↦ T (b j)) := by
        ext b; rw [ContinuousMultilinearMap.curryLeft_apply]; congr 1
        exact funext (Fin.cases rfl fun _ ↦ rfl)
      rw [h_eq_curry]
      have h_res := ih (M.curryLeft (T a))
      rwa [ContinuousMultilinearMap.curryLeft_apply] at h_res
    have h_outer :
        HasSum (fun a : ℕ ↦ M (Fin.cons (T a) (fun _ ↦ βtilde))) (M (fun _ ↦ βtilde)) := by
      let L : E₁ →L[ℝ] F := M.toContinuousLinearMap (fun _ ↦ βtilde) 0
      have hL := hT.mapL L
      have hL_eq : (fun a : ℕ ↦ L (T a)) = fun a : ℕ ↦ M (Fin.cons (T a) (fun _ ↦ βtilde)) := by
        ext a; simp only [L, ContinuousMultilinearMap.toContinuousLinearMap_apply]
        congr 1; exact funext (Fin.cases (by simp) (fun j' ↦ by simp))
      have hL_lim : L βtilde = M (fun _ ↦ βtilde) := by
        simp only [L, ContinuousMultilinearMap.toContinuousLinearMap_apply]
        congr 1; exact funext (Fin.cases (by simp) (fun j' ↦ by simp))
      rwa [hL_eq, hL_lim] at hL
    exact (Equiv.sigmaEquivProd ℕ (Fin k → ℕ)).hasSum_iff.mp
      (HasSum.sigma_of_hasSum h_outer h_inner h_sigma_sum)

private def ibsDeg (p : Σ (n : ℕ), Fin (n + 2) → ℕ) : ℕ :=
  p.1 + ∑ j, p.2 j

private def ibsLayer (m : ℕ) : Finset (Σ (n : ℕ), Fin (n + 2) → ℕ) :=
  (Finset.range (m + 1)).sigma fun n ↦
    (ibsCompositions (m + 2) (n + 2)).image (fun i j ↦ i j - 1)

private lemma mem_ibsLayer {m : ℕ} {p : Σ (n : ℕ), Fin (n + 2) → ℕ} :
    p ∈ ibsLayer m ↔ ibsDeg p = m := by
  rcases p with ⟨n, r⟩
  rw [ibsLayer, Finset.mem_sigma, Finset.mem_range, Finset.mem_image]
  change (n < m + 1 ∧ ∃ a ∈ ibsCompositions (m + 2) (n + 2), (fun j ↦ a j - 1) = r) ↔
    n + ∑ j, r j = m
  constructor
  · rintro ⟨_, i, hi, hir⟩
    rw [mem_ibsCompositions] at hi
    have h_plus : ∑ j : Fin (n + 2), i j = (∑ j : Fin (n + 2), r j) + (n + 2) := by
      calc
        ∑ j : Fin (n + 2), i j = ∑ j : Fin (n + 2), (r j + 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : i j - 1 = r j := congrFun hir j
          have := (hi.1 j).1
          omega
        _ = (∑ j : Fin (n + 2), r j) + (n + 2) := by simp [Finset.sum_add_distrib]
    omega
  · intro hdeg
    refine ⟨by omega, fun j ↦ r j + 1, ?_, funext fun _ ↦ Nat.add_sub_cancel _ 1⟩
    rw [mem_ibsCompositions]
    have hsum : ∑ j : Fin (n + 2), (r j + 1) = m + 2 := by
      simp [Finset.sum_add_distrib]; omega
    refine ⟨fun j ↦ ⟨Nat.succ_pos _, ?_⟩, hsum⟩
    have hle := Finset.single_le_sum (f := fun j : Fin (n + 2) ↦ r j + 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma summable_sigma_multilinear
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂}
    {𝒦₁ : E₂ →L[ℝ] E₁} {ν_abs μ_abs : ℝ}
    (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs)
    (hK : ∀ n ≥ 1, ‖K n‖ ≤ ν_abs * μ_abs ^ (n - 1))
    {T : ℕ → E₁} (hT_norm : Summable (fun m ↦ ‖T m‖))
    (hq_lt : μ_abs * (∑' m, ‖T m‖) < 1) :
    Summable (fun p : Σ (n : ℕ), Fin (n + 2) → ℕ ↦ 𝒦₁ (K (p.1 + 2) (fun j ↦ T (p.2 j)))) := by
  set S := ∑' m, ‖T m‖
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hmaj_sigma :
      Summable (fun p : Σ (n : ℕ), Fin (n + 2) → ℕ ↦
        (‖𝒦₁‖ * ν_abs * μ_abs ^ (p.1 + 1)) * ∏ j : Fin (p.1 + 2), ‖T (p.2 j)‖) := by
    have h_nonneg : ∀ p : Σ (n : ℕ), Fin (n + 2) → ℕ,
        0 ≤ (‖𝒦₁‖ * ν_abs * μ_abs ^ (p.1 + 1)) * ∏ j : Fin (p.1 + 2), ‖T (p.2 j)‖ := fun p ↦
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg 𝒦₁) hν) (pow_nonneg hμ.le _))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    rw [summable_sigma_of_nonneg h_nonneg]
    dsimp only
    refine ⟨fun n ↦ (hasSum_fin_prod_norm hT_norm (n + 2)).summable.mul_left _, ?_⟩
    have h_tsum_n : ∀ n : ℕ,
        (∑' r : Fin (n + 2) → ℕ,
          (‖𝒦₁‖ * ν_abs * μ_abs ^ (n + 1)) * ∏ j : Fin (n + 2), ‖T (r j)‖) =
          (‖𝒦₁‖ * ν_abs * μ_abs * S ^ 2) * (μ_abs * S) ^ n := by
      intro n
      rw [tsum_mul_left, (hasSum_fin_prod_norm hT_norm (n + 2)).tsum_eq,
        pow_succ, pow_add, mul_pow]
      ring
    simp_rw [h_tsum_n]
    exact (hasSum_geometric_of_lt_one (mul_nonneg hμ.le hS0) hq_lt).summable.mul_left _
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ hmaj_sigma)
  rintro ⟨n, r⟩
  have hK_le : ‖K (n + 2)‖ ≤ ν_abs * μ_abs ^ (n + 1) := by
    simpa [Nat.add_sub_cancel] using hK (n + 2) (by omega)
  calc
    ‖𝒦₁ (K (n + 2) (fun j ↦ T (r j)))‖
      ≤ ‖𝒦₁‖ * (‖K (n + 2)‖ * ∏ j : Fin (n + 2), ‖T (r j)‖) :=
        (𝒦₁.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((K (n + 2)).le_opNorm _) (norm_nonneg 𝒦₁))
    _ ≤ ‖𝒦₁‖ * ((ν_abs * μ_abs ^ (n + 1)) * ∏ j : Fin (n + 2), ‖T (r j)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hK_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          (norm_nonneg 𝒦₁)
    _ = (‖𝒦₁‖ * ν_abs * μ_abs ^ (n + 1)) * ∏ j : Fin (n + 2), ‖T (r j)‖ := by ring

theorem tsum_inverseBornTerm_succ_succ
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂}
    {𝒦₁ : E₂ →L[ℝ] E₁} {φ : E₂} {ν_abs μ_abs : ℝ}
    (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs)
    (hK : ∀ n ≥ 1, ‖K n‖ ≤ ν_abs * μ_abs ^ (n - 1))
    (hφ : ‖𝒦₁ φ‖ < ibsRadius ‖𝒦₁‖ ν_abs μ_abs) :
    ∑' m, inverseBornTerm K 𝒦₁ (m + 2) φ =
      - ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ ∑' m, inverseBornTerm K 𝒦₁ (m + 1) φ)) := by
  obtain ⟨hT_sum, hT_norm, hT_lt⟩ := inverseBornSeries_summable hν hμ hK hφ
  have hq_lt : μ_abs * (∑' m, ‖inverseBornTerm K 𝒦₁ (m + 1) φ‖) < 1 := by
    refine mul_lt_one_of_lt_ibsErrorRadius (mul_nonneg (norm_nonneg 𝒦₁) hν) hμ ?_
    rwa [← ibsErrorRadius_def]
  have hf_sum : Summable (fun p : Σ (n : ℕ), Fin (n + 2) → ℕ ↦
      𝒦₁ (K (p.1 + 2) (fun j ↦ inverseBornTerm K 𝒦₁ (p.2 j + 1) φ))) :=
    summable_sigma_multilinear hν hμ hK hT_norm hq_lt
  let f : (Σ (n : ℕ), Fin (n + 2) → ℕ) → E₁ :=
    fun p ↦ 𝒦₁ (K (p.1 + 2) (fun j ↦ inverseBornTerm K 𝒦₁ (p.2 j + 1) φ))
  have h_way1 : ∑' p, f p =
      ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ ∑' m, inverseBornTerm K 𝒦₁ (m + 1) φ)) := by
    rw [hf_sum.tsum_sigma]
    refine tsum_congr fun n ↦ ?_
    let M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) ↦ E₁) E₁ :=
      𝒦₁.compContinuousMultilinearMap (K (n + 2))
    exact (hasSum_continuousMultilinearMap_pi hT_sum.hasSum hT_norm (n + 2) M).tsum_eq
  have h_way2 : ∑' p, f p = - ∑' m, inverseBornTerm K 𝒦₁ (m + 2) φ := by
    rw [← (Equiv.sigmaFiberEquiv ibsDeg).tsum_eq f]
    have hf_fib : Summable (f ∘ Equiv.sigmaFiberEquiv ibsDeg) :=
      (Equiv.sigmaFiberEquiv ibsDeg).summable_iff.mpr hf_sum
    have h_fib_tsum :
        (∑' c : Σ m : ℕ, { p : Σ n : ℕ, Fin (n + 2) → ℕ // ibsDeg p = m },
            f (Equiv.sigmaFiberEquiv ibsDeg c)) =
          ∑' m : ℕ, ∑' x : { p : Σ n : ℕ, Fin (n + 2) → ℕ // ibsDeg p = m }, f x.1 := by
      simpa only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply] using hf_fib.tsum_sigma
    rw [h_fib_tsum]
    have h_inner_eq : ∀ m : ℕ,
        (∑' x : { p : Σ (n : ℕ), Fin (n + 2) → ℕ // ibsDeg p = m }, f x.1) =
          - inverseBornTerm K 𝒦₁ (m + 2) φ := by
      intro m
      let e : { p : Σ (n : ℕ), Fin (n + 2) → ℕ // ibsDeg p = m } ≃ ibsLayer m :=
        Equiv.subtypeEquivRight fun _ ↦ mem_ibsLayer.symm
      have h_tsum_layer :
          (∑' x : { p : Σ (n : ℕ), Fin (n + 2) → ℕ // ibsDeg p = m }, f x.1) =
            ∑' x : ↥(ibsLayer m), f x.1 :=
        e.tsum_eq (fun x : ↥(ibsLayer m) ↦ f x.1)
      rw [h_tsum_layer, tsum_fintype]
      rw [Finset.univ_eq_attach, Finset.sum_attach (ibsLayer m) f]
      rw [ibsLayer, Finset.sum_sigma, inverseBornTerm_succ_succ, neg_neg]
      have h_each_n : ∀ n ∈ Finset.range (m + 1),
          (∑ r ∈ (ibsCompositions (m + 2) (n + 2)).image (fun i j ↦ i j - 1), f ⟨n, r⟩) =
            ∑ i ∈ ibsCompositions (m + 2) (n + 2),
              𝒦₁ (K (n + 2) (fun j ↦ inverseBornTerm K 𝒦₁ (i j) φ)) := by
        intro n _
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp only [f]
          congr 2; ext j
          rw [Nat.sub_add_cancel ((mem_ibsCompositions.mp hi).1 j).1]
        · intro i₁ hi₁ i₂ hi₂ heq
          ext j
          have h1 := ((mem_ibsCompositions.mp hi₁).1 j).1
          have h2 := ((mem_ibsCompositions.mp hi₂).1 j).1
          have hj : i₁ j - 1 = i₂ j - 1 := congrFun heq j
          omega
      rw [Finset.sum_congr rfl h_each_n]
      exact Finset.sum_nbij' (fun n ↦ n + 2) (fun k ↦ k - 2)
        (fun n hn ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hn; omega))
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun _ _ ↦ by omega)
        (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega) (fun _ _ ↦ rfl)
    simp_rw [h_inner_eq, tsum_neg]
  rw [← h_way1, h_way2, neg_neg]

private lemma hasSum_nat_add_two_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) (((1 - q) ^ 2)⁻¹ - 1) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h12 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ n) (((1 - q) ^ 2)⁻¹) := by
    have hsum :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add (hasSum_geometric_of_lt_one hq0 hq1)
    have h_fn :
        (fun n : ℕ ↦ (n : ℝ) * q ^ n + q ^ n) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ n := by
      ext n; push_cast; ring
    have h_val : q / (1 - q) ^ 2 + (1 - q)⁻¹ = ((1 - q) ^ 2)⁻¹ := by
      have hne : 1 - q ≠ 0 := by linarith
      field_simp [hne]; ring
    rwa [h_fn, h_val] at hsum
  have hshift := (hasSum_nat_add_iff' 1).mpr h12
  convert hshift using 2; norm_num

theorem inverseBornSeries_error_bound
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E₁) E₂}
    {𝒦₁ : E₂ →L[ℝ] E₁} {φ : E₂} {ν_abs μ_abs : ℝ}
    (hν : 0 ≤ ν_abs) (hμ : 0 < μ_abs)
    (hK : ∀ n ≥ 1, ‖K n‖ ≤ ν_abs * μ_abs ^ (n - 1))
    (hφ : ‖𝒦₁ φ‖ < ibsRadius ‖𝒦₁‖ ν_abs μ_abs)
    {β βtilde : E₁}
    (hβ : HasSum (fun n ↦ K (n + 1) (fun _ ↦ β)) φ)
    (hβtilde : βtilde = ∑' m, inverseBornTerm K 𝒦₁ (m + 1) φ)
    (hM : max ‖β‖ ‖βtilde‖ < ibsErrorRadius ‖𝒦₁‖ ν_abs μ_abs) :
    ‖β - βtilde‖ ≤
      (1 - (‖𝒦₁‖ * ν_abs) / (1 - μ_abs * max ‖β‖ ‖βtilde‖) ^ 2 + ‖𝒦₁‖ * ν_abs)⁻¹ *
        ‖β - 𝒦₁ (K 1 (fun _ ↦ β))‖ := by
  obtain ⟨hT_sum, _hT_norm, _hT_lt⟩ := inverseBornSeries_summable hν hμ hK hφ
  set M := max ‖β‖ ‖βtilde‖
  set a := ‖𝒦₁‖ * ν_abs
  set q := μ_abs * M
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg 𝒦₁) hν
  have hM0 : 0 ≤ M := le_trans (norm_nonneg β) (le_max_left _ _)
  have hM' : M < (1 / μ_abs) * (1 - Real.sqrt (a / (1 + a))) := by
    simpa [ibsErrorRadius_def] using hM
  have hq0 : 0 ≤ q := mul_nonneg hμ.le hM0
  have hq1 : q < 1 := mul_lt_one_of_lt_ibsErrorRadius ha hμ hM'
  have hcoeff_pos : 0 < 1 - a / (1 - q) ^ 2 + a := ibsErrorCoeff_pos ha hμ hM0 hM'
  have h_βtilde_split : βtilde = 𝒦₁ φ + ∑' m, inverseBornTerm K 𝒦₁ (m + 2) φ := by
    have h0 := hT_sum.tsum_eq_zero_add
    rw [← hβtilde] at h0
    simpa only [zero_add, inverseBornTerm_one] using h0
  have h_fubini :
      ∑' m, inverseBornTerm K 𝒦₁ (m + 2) φ = - ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ βtilde)) := by
    rw [hβtilde]; exact tsum_inverseBornTerm_succ_succ hν hμ hK hφ
  have hKβ_hasSum : HasSum (fun n ↦ 𝒦₁ (K (n + 1) (fun _ ↦ β))) (𝒦₁ φ) := hβ.mapL 𝒦₁
  have hKβ_sum : Summable (fun n ↦ 𝒦₁ (K (n + 2) (fun _ ↦ β))) :=
    (summable_nat_add_iff 1).mpr hKβ_hasSum.summable
  have hKφ_eq : 𝒦₁ φ = 𝒦₁ (K 1 (fun _ ↦ β)) + ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ β)) := by
    have h0 := hKβ_hasSum.summable.tsum_eq_zero_add
    rw [hKβ_hasSum.tsum_eq] at h0
    simpa only [zero_add] using h0
  have h_tail_maj : ∀ n : ℕ,
      ‖𝒦₁ (K (n + 2) (fun _ ↦ βtilde))‖ ≤ (a * ‖βtilde‖ ^ 2 * μ_abs) * q ^ n := by
    intro n
    have hK_le : ‖K (n + 2)‖ ≤ ν_abs * μ_abs ^ (n + 1) := by
      simpa [Nat.add_sub_cancel] using hK (n + 2) (by omega)
    calc
      ‖𝒦₁ (K (n + 2) (fun _ ↦ βtilde))‖
        ≤ ‖𝒦₁‖ * (‖K (n + 2)‖ * ∏ _j : Fin (n + 2), ‖βtilde‖) :=
          (𝒦₁.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((K (n + 2)).le_opNorm _) (norm_nonneg 𝒦₁))
      _ ≤ ‖𝒦₁‖ * ((ν_abs * μ_abs ^ (n + 1)) * ‖βtilde‖ ^ (n + 2)) := by
          rw [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hK_le (pow_nonneg (norm_nonneg _) _)) (norm_nonneg 𝒦₁)
      _ ≤ ‖𝒦₁‖ * ((ν_abs * μ_abs ^ (n + 1)) * (‖βtilde‖ ^ 2 * M ^ n)) := by
          rw [show ‖βtilde‖ ^ (n + 2) = ‖βtilde‖ ^ 2 * ‖βtilde‖ ^ n from by
            rw [add_comm, pow_add]]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) n)
              (sq_nonneg _))
            (mul_nonneg hν (pow_nonneg hμ.le _))) (norm_nonneg 𝒦₁)
      _ = (a * ‖βtilde‖ ^ 2 * μ_abs) * q ^ n := by rw [pow_succ, mul_pow]; ring
  have hKβtilde_sum : Summable (fun n ↦ 𝒦₁ (K (n + 2) (fun _ ↦ βtilde))) :=
    Summable.of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq1).summable.mul_left _) h_tail_maj
  have h_diff_eq :
      β - βtilde = (β - 𝒦₁ (K 1 (fun _ ↦ β))) -
        ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ β) - K (n + 2) (fun _ ↦ βtilde)) := by
    have h_sub :
        ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ β) - K (n + 2) (fun _ ↦ βtilde)) =
          (∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ β))) - ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ βtilde)) := by
      simp_rw [map_sub]; exact hKβ_sum.tsum_sub hKβtilde_sum
    rw [h_sub]
    conv_lhs => rw [h_βtilde_split, h_fubini, hKφ_eq]
    abel
  have h_diff_bound : ∀ n : ℕ,
      ‖𝒦₁ (K (n + 2) (fun _ ↦ β) - K (n + 2) (fun _ ↦ βtilde))‖ ≤
        (a * ‖β - βtilde‖) * (((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) := by
    intro n
    have h_tel := norm_continuousMultilinearMap_diag_sub_le (K (n + 2)) β βtilde
    have hK_le : ‖K (n + 2)‖ ≤ ν_abs * μ_abs ^ (n + 1) := by
      simpa [Nat.add_sub_cancel] using hK (n + 2) (by omega)
    calc
      ‖𝒦₁ (K (n + 2) (fun _ ↦ β) - K (n + 2) (fun _ ↦ βtilde))‖
        ≤ ‖𝒦₁‖ * (((n + 2 : ℕ) : ℝ) * ‖K (n + 2)‖ * M ^ (n + 1) * ‖β - βtilde‖) :=
          (𝒦₁.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              (by simpa [Nat.add_sub_cancel] using h_tel) (norm_nonneg 𝒦₁))
      _ ≤ ‖𝒦₁‖ * (((n + 2 : ℕ) : ℝ) * (ν_abs * μ_abs ^ (n + 1)) * M ^ (n + 1) * ‖β - βtilde‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg _)) (pow_nonneg hM0 _))
            (norm_nonneg _)) (norm_nonneg 𝒦₁)
      _ = (a * ‖β - βtilde‖) * (((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) := by rw [mul_pow]; ring
  have h_tsum_bound :
      ‖∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ β) - K (n + 2) (fun _ ↦ βtilde))‖ ≤
        (a / (1 - q) ^ 2 - a) * ‖β - βtilde‖ := by
    refine (tsum_of_norm_bounded
      ((hasSum_nat_add_two_mul_pow hq0 hq1).mul_left (a * ‖β - βtilde‖)) h_diff_bound).trans_eq ?_
    rw [div_eq_mul_inv]; ring
  have h_tri :
      ‖β - βtilde‖ ≤ ‖β - 𝒦₁ (K 1 (fun _ ↦ β))‖ + (a / (1 - q) ^ 2 - a) * ‖β - βtilde‖ := by
    calc
      ‖β - βtilde‖
        = ‖(β - 𝒦₁ (K 1 (fun _ ↦ β))) -
            ∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ β) - K (n + 2) (fun _ ↦ βtilde))‖ := by rw [h_diff_eq]
      _ ≤ ‖β - 𝒦₁ (K 1 (fun _ ↦ β))‖ +
            ‖∑' n, 𝒦₁ (K (n + 2) (fun _ ↦ β) - K (n + 2) (fun _ ↦ βtilde))‖ := norm_sub_le _ _
      _ ≤ ‖β - 𝒦₁ (K 1 (fun _ ↦ β))‖ + (a / (1 - q) ^ 2 - a) * ‖β - βtilde‖ :=
          add_le_add_right h_tsum_bound _
  exact (le_inv_mul_iff₀ hcoeff_pos).mpr (by linarith)

end ErrorEstimate

end Papers.arxiv_2410_04998
