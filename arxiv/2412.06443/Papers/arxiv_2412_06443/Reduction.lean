module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olimov Umrbek, "Description of fixed points of an infinite dimensional operator",
arXiv:2412.06443 (v1), https://arxiv.org/abs/2412.06443. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Infinite-Dimensional Operator and Two-Dimensional Reduction (`arXiv:2412.06443`)

Formalization of Sections 1–2 of Olimov Umrbek, *Description of fixed points of an infinite
dimensional operator* (`arXiv:2412.06443`).

We define the positive cone `l¹₊` inside the canonical Banach space `lp (fun _ : ℕ ↦ ℝ) 1`
(indexing positive integers `n = 1, 2, ...` via `k : ℕ` corresponding to `k + 1`, so odd indices
`2j - 1` correspond to `2 * j` and even indices `2j` correspond to `2 * j + 1`), the
infinite-dimensional nonlinear operator `F` (`infOperator`), its odd/even partial-sum projection
`evenOddSums : l¹₊ → ℝ × ℝ`, and the reduced two-dimensional operator `W` (`twoDimOperator`).
We prove Lemma 1 (self-mapping of `l¹₊`) and Lemma 2 (semiconjugacy of trajectories, explicit
coordinate reconstruction, fixed-point bijection, and convergence of trajectories).

## Main declarations

- `PosL1`: the positive cone `l¹₊ = {x ∈ ℓ¹(ℕ, ℝ) | ∀ k, 0 < x k}` of strictly positive
  summable sequences.
- `PosL1.oddSum`, `PosL1.evenSum`: the odd-indexed sum `M₁ = ∑' j, x (2 * j)` and even-indexed
  sum `M₂ = ∑' j, x (2 * j + 1)`.
- `PosL1.oddSum_add_evenSum`: `M₁ + M₂ = ‖x‖`.
- `infOperator`: the infinite-dimensional nonlinear operator `F : PosL1 → PosL1` (Equation `(1)`).
- `twoDimOperator`: the reduced two-dimensional operator `W : ℝ × ℝ → ℝ × ℝ` (Equation `(2)`).
- `twoDimOperator_mem_posQuad`: `W` maps the positive quadrant `ℝ²₊ = {(x, y) | 0 < x ∧ 0 < y}`
  into itself.
- `infOperator_coord_lt`: Lemma 1 coordinate bound `(F x) k < λ k` and self-mapping of `PosL1`.
- `evenOddSums_infOperator`: semiconjugacy `evenOddSums (F x) = W (evenOddSums x)`.
- `evenOddSums_iterate_infOperator`: trajectory semiconjugacy
  `evenOddSums (F^[m] x) = W^[m] (evenOddSums x)`.
- `iterate_infOperator_succ_odd`, `iterate_infOperator_succ_even`: explicit trajectory formulas
  for `m + 1` in terms of `W^[m + 1] (evenOddSums x)`.
- `fixedPointEquiv`: canonical bijection between fixed points of `F` in `PosL1` and fixed points
  of `W` in the positive quadrant `ℝ²₊`.
- `tendsto_iterate_infOperator_of_tendsto_twoDim`: if `W^[m] (evenOddSums x⁰) → (a, b)`, then
  `F^[m] x⁰` converges in `ℓ¹` (and coordinatewise) to the reconstructed sequence.

## Source correspondence

- Equation `(1)`: `infOperator`
- Lemma 1: `infOperator_coord_lt`, `infOperator`
- Equation `(2)`: `twoDimOperator`
- Lemma 2 (Equations `(3)`–`(8)`, `\label{e4}`–`\label{xab}`): `evenOddSums_infOperator`,
  `evenOddSums_iterate_infOperator`, `iterate_infOperator_succ_odd`,
  `iterate_infOperator_succ_even`, `fixedPointEquiv`,
  `tendsto_iterate_infOperator_of_tendsto_twoDim`

## Formalization Notes

None for Sections 1–2.
-/

open Filter Topology

namespace Papers.arxiv_2412_06443

/-- The positive cone `l¹₊` of strictly positive sequences inside the canonical Banach space
`lp (fun _ : ℕ ↦ ℝ) 1`. Zero-based index `k : ℕ` corresponds to 1-based index `k + 1` in the
paper, so `2 * j` corresponds to odd index `2j + 1` (1-based `2(j+1) - 1`) and `2 * j + 1`
corresponds to even index `2(j+1)`. -/
public abbrev PosL1 : Type :=
  { x : lp (fun _ : ℕ ↦ ℝ) 1 // ∀ k : ℕ, 0 < x k }

/-- The open positive quadrant `ℝ²₊ = {(x, y) ∈ ℝ × ℝ | 0 < x ∧ 0 < y}`. -/
public def PosQuad : Set (ℝ × ℝ) :=
  { z | 0 < z.1 ∧ 0 < z.2 }

public section

@[simp, grind =]
theorem mem_posQuad_iff {z : ℝ × ℝ} : z ∈ PosQuad ↔ 0 < z.1 ∧ 0 < z.2 := by
  rfl

/-- Construct a `PosL1` element from a strictly positive summable real sequence. -/
noncomputable def PosL1.mkOfSummable (f : ℕ → ℝ) (hpos : ∀ k, 0 < f k) (hsum : Summable f) :
    PosL1 :=
  ⟨⟨f, by
      change Memℓp f 1
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      simpa [Real.norm_eq_abs, abs_of_pos (hpos _)] using hsum⟩,
    hpos⟩

@[simp, grind =]
theorem PosL1.mkOfSummable_apply (f : ℕ → ℝ) (hpos : ∀ k, 0 < f k) (hsum : Summable f) (k : ℕ) :
    (PosL1.mkOfSummable f hpos hsum).1 k = f k := by
  rfl

/-- Every element of `PosL1` has strictly positive coordinates. -/
theorem PosL1.pos (x : PosL1) (k : ℕ) : 0 < x.1 k :=
  x.2 k

/-- Every element of `PosL1` is summable as a sequence of real numbers. -/
theorem PosL1.summable (x : PosL1) : Summable (fun k ↦ x.1 k) := by
  have h := (lp.memℓp x.1).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  simpa [Real.norm_eq_abs, abs_of_pos (x.pos _)] using h

/-- The `ℓ¹` norm of `x ∈ PosL1` equals the infinite sum `∑' k, x k`. -/
theorem PosL1.norm_eq_tsum (x : PosL1) : ‖x.1‖ = ∑' k : ℕ, x.1 k := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp [Real.norm_eq_abs, abs_of_pos (x.pos _)]

/-- The odd-indexed subseries (corresponding to `x_{2j-1}` in 1-based indexing) is summable. -/
theorem PosL1.summable_odd (x : PosL1) : Summable (fun j : ℕ ↦ x.1 (2 * j)) :=
  x.summable.comp_injective (fun _ _ h ↦ by omega)

/-- The even-indexed subseries (corresponding to `x_{2j}` in 1-based indexing) is summable. -/
theorem PosL1.summable_even (x : PosL1) : Summable (fun j : ℕ ↦ x.1 (2 * j + 1)) :=
  x.summable.comp_injective (fun _ _ h ↦ by omega)

/-- Sum of odd-indexed coordinates `M₁ = ∑' j, x_{2j-1}` (0-based `∑' j, x (2 * j)`). -/
noncomputable def PosL1.oddSum (x : PosL1) : ℝ :=
  ∑' j : ℕ, x.1 (2 * j)

/-- Sum of even-indexed coordinates `M₂ = ∑' j, x_{2j}` (0-based `∑' j, x (2 * j + 1)`). -/
noncomputable def PosL1.evenSum (x : PosL1) : ℝ :=
  ∑' j : ℕ, x.1 (2 * j + 1)

theorem PosL1.oddSum_def (x : PosL1) : x.oddSum = ∑' j : ℕ, x.1 (2 * j) := by
  rfl

theorem PosL1.evenSum_def (x : PosL1) : x.evenSum = ∑' j : ℕ, x.1 (2 * j + 1) := by
  rfl

/-- `M₁ > 0` for every `x ∈ PosL1`. -/
theorem PosL1.oddSum_pos (x : PosL1) : 0 < x.oddSum := by
  have hle : x.1 (2 * 0) ≤ x.oddSum :=
    x.summable_odd.le_tsum 0 (fun j _ ↦ le_of_lt (x.pos _))
  exact lt_of_lt_of_le (x.pos 0) hle

/-- `M₂ > 0` for every `x ∈ PosL1`. -/
theorem PosL1.evenSum_pos (x : PosL1) : 0 < x.evenSum := by
  have hle : x.1 (2 * 0 + 1) ≤ x.evenSum :=
    x.summable_even.le_tsum 0 (fun j _ ↦ le_of_lt (x.pos _))
  exact lt_of_lt_of_le (x.pos 1) hle

/-- The sum of odd and even subseries equals the `ℓ¹` norm: `M₁ + M₂ = ‖x‖`. -/
theorem PosL1.oddSum_add_evenSum (x : PosL1) : x.oddSum + x.evenSum = ‖x.1‖ := by
  rw [PosL1.norm_eq_tsum, PosL1.oddSum_def, PosL1.evenSum_def]
  exact tsum_even_add_odd x.summable_odd x.summable_even

/-- Projection `x ↦ (M₁(x), M₂(x))` mapping `PosL1` into `ℝ × ℝ`. -/
noncomputable def evenOddSums (x : PosL1) : ℝ × ℝ :=
  (x.oddSum, x.evenSum)

theorem evenOddSums_def (x : PosL1) : evenOddSums x = (x.oddSum, x.evenSum) := by
  rfl

@[simp, grind =]
theorem evenOddSums_fst (x : PosL1) : (evenOddSums x).1 = x.oddSum := by
  rfl

@[simp, grind =]
theorem evenOddSums_snd (x : PosL1) : (evenOddSums x).2 = x.evenSum := by
  rfl

/-- `evenOddSums` maps `PosL1` into the positive quadrant `PosQuad`. -/
theorem evenOddSums_mem_posQuad (x : PosL1) : evenOddSums x ∈ PosQuad :=
  ⟨x.oddSum_pos, x.evenSum_pos⟩

/-- The `ℓ¹` norm of `x ∈ PosL1` is strictly positive. -/
theorem PosL1.norm_pos (x : PosL1) : 0 < ‖x.1‖ := by
  rw [← x.oddSum_add_evenSum]
  linarith [x.oddSum_pos, x.evenSum_pos]

/-- The two-dimensional reduced operator `W : ℝ × ℝ → ℝ × ℝ`, given by
`W (x, y) = (L₁ * ((1 + x) / (1 + θ + x + y))², L₂ * ((1 + y) / (1 + θ + x + y))²)`. -/
noncomputable def twoDimOperator (θ L₁ L₂ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (L₁ * ((1 + z.1) / (1 + θ + z.1 + z.2)) ^ 2,
   L₂ * ((1 + z.2) / (1 + θ + z.1 + z.2)) ^ 2)

theorem twoDimOperator_def (θ L₁ L₂ : ℝ) (z : ℝ × ℝ) :
    twoDimOperator θ L₁ L₂ z =
      (L₁ * ((1 + z.1) / (1 + θ + z.1 + z.2)) ^ 2,
       L₂ * ((1 + z.2) / (1 + θ + z.1 + z.2)) ^ 2) := by
  rfl

@[simp, grind =]
theorem twoDimOperator_fst (θ L₁ L₂ : ℝ) (z : ℝ × ℝ) :
    (twoDimOperator θ L₁ L₂ z).1 = L₁ * ((1 + z.1) / (1 + θ + z.1 + z.2)) ^ 2 := by
  rfl

@[simp, grind =]
theorem twoDimOperator_snd (θ L₁ L₂ : ℝ) (z : ℝ × ℝ) :
    (twoDimOperator θ L₁ L₂ z).2 = L₂ * ((1 + z.2) / (1 + θ + z.1 + z.2)) ^ 2 := by
  rfl

/-- `twoDimOperator θ L₁ L₂` maps the positive quadrant `PosQuad` into itself when
`θ > 0`, `L₁ > 0`, `L₂ > 0`. -/
theorem twoDimOperator_mem_posQuad {θ L₁ L₂ : ℝ} (hθ : 0 < θ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {z : ℝ × ℝ} (hz : z ∈ PosQuad) : twoDimOperator θ L₁ L₂ z ∈ PosQuad := by
  rcases hz with ⟨hx, hy⟩
  have hden : 0 < 1 + θ + z.1 + z.2 := by linarith
  constructor
  · exact mul_pos hL₁ (sq_pos_of_pos (div_pos (by linarith) hden))
  · exact mul_pos hL₂ (sq_pos_of_pos (div_pos (by linarith) hden))

/-- Raw coordinate formula for the infinite-dimensional operator `F`:
for even 0-based index `2j` (1-based odd `2j + 1`), uses `oddSum x`; for odd 0-based index
`2j + 1` (1-based even `2j + 2`), uses `evenSum x`. -/
noncomputable def infOperatorCoord (θ : ℝ) (lam : PosL1) (x : PosL1) (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    lam.1 k * ((1 + x.oddSum) / (1 + θ + ‖x.1‖)) ^ 2
  else
    lam.1 k * ((1 + x.evenSum) / (1 + θ + ‖x.1‖)) ^ 2

theorem infOperatorCoord_def (θ : ℝ) (lam x : PosL1) (k : ℕ) :
    infOperatorCoord θ lam x k =
      if k % 2 = 0 then
        lam.1 k * ((1 + x.oddSum) / (1 + θ + ‖x.1‖)) ^ 2
      else
        lam.1 k * ((1 + x.evenSum) / (1 + θ + ‖x.1‖)) ^ 2 := by
  rfl

@[simp, grind =]
theorem infOperatorCoord_two_mul (θ : ℝ) (lam x : PosL1) (j : ℕ) :
    infOperatorCoord θ lam x (2 * j) =
      lam.1 (2 * j) * ((1 + x.oddSum) / (1 + θ + ‖x.1‖)) ^ 2 := by
  simp [infOperatorCoord]

@[simp, grind =]
theorem infOperatorCoord_two_mul_add_one (θ : ℝ) (lam x : PosL1) (j : ℕ) :
    infOperatorCoord θ lam x (2 * j + 1) =
      lam.1 (2 * j + 1) * ((1 + x.evenSum) / (1 + θ + ‖x.1‖)) ^ 2 := by
  simp [infOperatorCoord]

/-- Every coordinate of `F(x)` is strictly positive when `θ > 0`. -/
theorem infOperatorCoord_pos {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (k : ℕ) :
    0 < infOperatorCoord θ lam x k := by
  have hden : 0 < 1 + θ + ‖x.1‖ := by linarith [x.norm_pos]
  unfold infOperatorCoord
  split_ifs
  · exact mul_pos (lam.pos k) (sq_pos_of_pos (div_pos (by linarith [x.oddSum_pos]) hden))
  · exact mul_pos (lam.pos k) (sq_pos_of_pos (div_pos (by linarith [x.evenSum_pos]) hden))

/-- Coordinatewise domination estimate: for `θ > 0`, every output coordinate satisfies
`infOperatorCoord θ lam x k < lam.1 k`. -/
theorem infOperatorCoord_lt_param {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (k : ℕ) :
    infOperatorCoord θ lam x k < lam.1 k := by
  have hnorm : ‖x.1‖ = x.oddSum + x.evenSum := x.oddSum_add_evenSum.symm
  have hden : 0 < 1 + θ + ‖x.1‖ := by linarith [x.norm_pos]
  unfold infOperatorCoord
  split_ifs
  · have hlt : (1 + x.oddSum) / (1 + θ + ‖x.1‖) < 1 := by
      rw [div_lt_one hden, hnorm]
      linarith [x.evenSum_pos]
    have hpos : 0 < (1 + x.oddSum) / (1 + θ + ‖x.1‖) :=
      div_pos (by linarith [x.oddSum_pos]) hden
    have hsq : ((1 + x.oddSum) / (1 + θ + ‖x.1‖)) ^ 2 < 1 := by
      nlinarith
    nlinarith [lam.pos k]
  · have hlt : (1 + x.evenSum) / (1 + θ + ‖x.1‖) < 1 := by
      rw [div_lt_one hden, hnorm]
      linarith [x.oddSum_pos]
    have hpos : 0 < (1 + x.evenSum) / (1 + θ + ‖x.1‖) :=
      div_pos (by linarith [x.evenSum_pos]) hden
    have hsq : ((1 + x.evenSum) / (1 + θ + ‖x.1‖)) ^ 2 < 1 := by
      nlinarith
    nlinarith [lam.pos k]

/-- For `θ > 0` and `λ ∈ l¹₊`, the output sequence `infOperatorCoord θ lam x` is summable. -/
theorem summable_infOperatorCoord {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) :
    Summable (infOperatorCoord θ lam x) :=
  Summable.of_nonneg_of_le
    (fun k ↦ le_of_lt (infOperatorCoord_pos hθ lam x k))
    (fun k ↦ le_of_lt (infOperatorCoord_lt_param hθ lam x k))
    lam.summable

/-- The infinite-dimensional operator `F : PosL1 → PosL1`.
For `θ > 0` and `λ ∈ l¹₊`, `infOperator hθ lam` maps `PosL1` into itself. -/
noncomputable def infOperator {θ : ℝ} (hθ : 0 < θ) (lam : PosL1) (x : PosL1) : PosL1 :=
  PosL1.mkOfSummable (infOperatorCoord θ lam x)
    (infOperatorCoord_pos hθ lam x)
    (summable_infOperatorCoord hθ lam x)

@[simp, grind =]
theorem infOperator_apply {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (k : ℕ) :
    (infOperator hθ lam x).1 k = infOperatorCoord θ lam x k := by
  rfl

/-- Coordinatewise strict bound: `(infOperator hθ lam x).1 k < lam.1 k` for all `k`. -/
theorem infOperator_coord_lt {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (k : ℕ) :
    (infOperator hθ lam x).1 k < lam.1 k :=
  infOperatorCoord_lt_param hθ lam x k

/-- Strict `ℓ¹` norm bound: `‖(infOperator hθ lam x).1‖ < ‖lam.1‖`. -/
theorem infOperator_norm_lt {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) :
    ‖(infOperator hθ lam x).1‖ < ‖lam.1‖ := by
  rw [PosL1.norm_eq_tsum, PosL1.norm_eq_tsum]
  exact Summable.tsum_lt_tsum (i := 0)
    (fun k ↦ le_of_lt (infOperator_coord_lt hθ lam x k))
    (infOperator_coord_lt hθ lam x 0)
    (infOperator hθ lam x).summable
    lam.summable

/-- Reconstruct a sequence in `PosL1` from positive odd/even sums `(a, b) ∈ PosQuad`:
even 0-based coordinates scale by `a / lam.oddSum` and odd 0-based coordinates scale by
`b / lam.evenSum`. -/
noncomputable def liftFromTwoDim (lam : PosL1) (z : ℝ × ℝ) (hz : z ∈ PosQuad) : PosL1 :=
  PosL1.mkOfSummable
    (fun k ↦ if k % 2 = 0 then lam.1 k * (z.1 / lam.oddSum) else lam.1 k * (z.2 / lam.evenSum))
    (fun k ↦ by
      split_ifs
      · exact mul_pos (lam.pos k) (div_pos hz.1 lam.oddSum_pos)
      · exact mul_pos (lam.pos k) (div_pos hz.2 lam.evenSum_pos))
    (by
      let C : ℝ := max (z.1 / lam.oddSum) (z.2 / lam.evenSum)
      refine Summable.of_nonneg_of_le (f := fun k ↦ lam.1 k * C) (fun k ↦ ?_) (fun k ↦ ?_)
        (lam.summable.mul_right C)
      · split_ifs
        · exact le_of_lt (mul_pos (lam.pos k) (div_pos hz.1 lam.oddSum_pos))
        · exact le_of_lt (mul_pos (lam.pos k) (div_pos hz.2 lam.evenSum_pos))
      · split_ifs
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt (lam.pos k))
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt (lam.pos k)))

@[simp, grind =]
theorem liftFromTwoDim_two_mul (lam : PosL1) (z : ℝ × ℝ) (hz : z ∈ PosQuad) (j : ℕ) :
    (liftFromTwoDim lam z hz).1 (2 * j) = lam.1 (2 * j) * (z.1 / lam.oddSum) := by
  simp [liftFromTwoDim]

@[simp, grind =]
theorem liftFromTwoDim_two_mul_add_one (lam : PosL1) (z : ℝ × ℝ) (hz : z ∈ PosQuad) (j : ℕ) :
    (liftFromTwoDim lam z hz).1 (2 * j + 1) = lam.1 (2 * j + 1) * (z.2 / lam.evenSum) := by
  simp [liftFromTwoDim]

/-- Projecting a lifted sequence recovers the pair `(a, b)`. -/
@[simp, grind =]
theorem evenOddSums_liftFromTwoDim (lam : PosL1) (z : ℝ × ℝ) (hz : z ∈ PosQuad) :
    evenOddSums (liftFromTwoDim lam z hz) = z := by
  ext
  · simp only [evenOddSums_fst, PosL1.oddSum_def, liftFromTwoDim_two_mul]
    rw [tsum_mul_right, ← PosL1.oddSum_def]
    exact mul_div_cancel₀ z.1 (ne_of_gt lam.oddSum_pos)
  · simp only [evenOddSums_snd, PosL1.evenSum_def, liftFromTwoDim_two_mul_add_one]
    rw [tsum_mul_right, ← PosL1.evenSum_def]
    exact mul_div_cancel₀ z.2 (ne_of_gt lam.evenSum_pos)

/-- One-step semiconjugacy: `evenOddSums (infOperator hθ lam x) = W (evenOddSums x)`. -/
theorem evenOddSums_infOperator {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) :
    evenOddSums (infOperator hθ lam x) =
      twoDimOperator θ lam.oddSum lam.evenSum (evenOddSums x) := by
  have hnorm : ‖x.1‖ = x.oddSum + x.evenSum := x.oddSum_add_evenSum.symm
  ext
  · simp only [evenOddSums_fst, evenOddSums_snd, twoDimOperator_fst]
    rw [PosL1.oddSum_def]
    simp_rw [infOperator_apply, infOperatorCoord_two_mul]
    rw [tsum_mul_right, ← PosL1.oddSum_def, hnorm]
    congr 2
    ring
  · simp only [evenOddSums_fst, evenOddSums_snd, twoDimOperator_snd]
    rw [PosL1.evenSum_def]
    simp_rw [infOperator_apply, infOperatorCoord_two_mul_add_one]
    rw [tsum_mul_right, ← PosL1.evenSum_def, hnorm]
    congr 2
    ring

/-- One-step lifting: `infOperator hθ lam x` is determined by `W (evenOddSums x)` via
`liftFromTwoDim`. -/
theorem infOperator_eq_liftFromTwoDim {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) :
    infOperator hθ lam x =
      liftFromTwoDim lam (twoDimOperator θ lam.oddSum lam.evenSum (evenOddSums x))
        (twoDimOperator_mem_posQuad hθ lam.oddSum_pos lam.evenSum_pos (evenOddSums_mem_posQuad x))
        := by
  apply Subtype.ext
  ext k
  have hnorm : ‖x.1‖ = x.oddSum + x.evenSum := x.oddSum_add_evenSum.symm
  have hL₁ : lam.oddSum ≠ 0 := ne_of_gt lam.oddSum_pos
  have hL₂ : lam.evenSum ≠ 0 := ne_of_gt lam.evenSum_pos
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [infOperator_apply, infOperatorCoord_two_mul, liftFromTwoDim_two_mul,
      twoDimOperator_fst, evenOddSums_fst, evenOddSums_snd, hnorm]
    rw [mul_div_cancel_left₀ _ hL₁]
    congr 2
    ring
  · simp only [infOperator_apply, infOperatorCoord_two_mul_add_one, liftFromTwoDim_two_mul_add_one,
      twoDimOperator_snd, evenOddSums_fst, evenOddSums_snd, hnorm]
    rw [mul_div_cancel_left₀ _ hL₂]
    congr 2
    ring

/-- Trajectory semiconjugacy: for every `m : ℕ`,
`evenOddSums (F^[m] x) = W^[m] (evenOddSums x)`. -/
theorem evenOddSums_iterate_infOperator {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (m : ℕ) :
    evenOddSums ((infOperator hθ lam)^[m] x) =
      (twoDimOperator θ lam.oddSum lam.evenSum)^[m] (evenOddSums x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      evenOddSums_infOperator, ih]

/-- Iterates of `twoDimOperator` remain in the positive quadrant `PosQuad`. -/
theorem iterate_twoDimOperator_mem_posQuad {θ L₁ L₂ : ℝ} (hθ : 0 < θ) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {z : ℝ × ℝ} (hz : z ∈ PosQuad) (m : ℕ) :
    (twoDimOperator θ L₁ L₂)^[m] z ∈ PosQuad := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact twoDimOperator_mem_posQuad hθ hL₁ hL₂ ih

/-- Explicit trajectory reconstruction: for every `m : ℕ`,
`F^[m + 1] x = liftFromTwoDim lam (W^[m + 1] (evenOddSums x)) _`. -/
theorem iterate_infOperator_succ_eq_lift {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (m : ℕ) :
    (infOperator hθ lam)^[m + 1] x =
      liftFromTwoDim lam ((twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x))
        (iterate_twoDimOperator_mem_posQuad hθ lam.oddSum_pos lam.evenSum_pos
          (evenOddSums_mem_posQuad x) (m + 1)) := by
  rw [Function.iterate_succ_apply', infOperator_eq_liftFromTwoDim]
  apply Subtype.ext
  ext k
  have hstep :
      twoDimOperator θ lam.oddSum lam.evenSum (evenOddSums ((infOperator hθ lam)^[m] x)) =
        (twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x) := by
    rw [evenOddSums_iterate_infOperator, Function.iterate_succ_apply']
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [liftFromTwoDim_two_mul, hstep]
  · simp only [liftFromTwoDim_two_mul_add_one, hstep]

/-- Explicit odd-indexed coordinate formula for iterates:
`(F^[m+1] x)_{2j} = λ_{2j} * (W^[m+1] (evenOddSums x)).1 / L₁`. -/
theorem iterate_infOperator_succ_odd {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (m j : ℕ) :
    ((infOperator hθ lam)^[m + 1] x).1 (2 * j) =
      lam.1 (2 * j) *
        (((twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x)).1 / lam.oddSum) := by
  rw [iterate_infOperator_succ_eq_lift, liftFromTwoDim_two_mul]

/-- Explicit even-indexed coordinate formula for iterates:
`(F^[m+1] x)_{2j+1} = λ_{2j+1} * (W^[m+1] (evenOddSums x)).2 / L₂`. -/
theorem iterate_infOperator_succ_even {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) (m j : ℕ) :
    ((infOperator hθ lam)^[m + 1] x).1 (2 * j + 1) =
      lam.1 (2 * j + 1) *
        (((twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x)).2 / lam.evenSum) := by
  rw [iterate_infOperator_succ_eq_lift, liftFromTwoDim_two_mul_add_one]

/-- Canonical bijection between fixed points of `F` in `PosL1` and fixed points of `W` in
`PosQuad`. -/
noncomputable def fixedPointEquiv {θ : ℝ} (hθ : 0 < θ) (lam : PosL1) :
    { x : PosL1 // infOperator hθ lam x = x } ≃
      { z : ℝ × ℝ // z ∈ PosQuad ∧ twoDimOperator θ lam.oddSum lam.evenSum z = z } where
  toFun x :=
    ⟨evenOddSums x.1, evenOddSums_mem_posQuad x.1, by
      rw [← evenOddSums_infOperator hθ lam x.1, x.2]⟩
  invFun z :=
    ⟨liftFromTwoDim lam z.1 z.2.1, by
      rw [infOperator_eq_liftFromTwoDim]
      apply Subtype.ext
      ext k
      have hfix :
          twoDimOperator θ lam.oddSum lam.evenSum (evenOddSums (liftFromTwoDim lam z.1 z.2.1)) =
            z.1 := by
        rw [evenOddSums_liftFromTwoDim, z.2.2]
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · simp only [liftFromTwoDim_two_mul, hfix]
      · simp only [liftFromTwoDim_two_mul_add_one, hfix]⟩
  left_inv x := by
    apply Subtype.ext
    have hfix : infOperator hθ lam x.1 = x.1 := x.2
    have h1 := infOperator_eq_liftFromTwoDim hθ lam x.1
    rw [hfix] at h1
    apply Subtype.ext
    ext k
    have h2 : twoDimOperator θ lam.oddSum lam.evenSum (evenOddSums x.1) = evenOddSums x.1 := by
      rw [← evenOddSums_infOperator hθ lam x.1, hfix]
    have hk := congrArg (fun y : PosL1 ↦ y.1 k) h1
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · simpa [liftFromTwoDim_two_mul, h2] using hk.symm
    · simpa [liftFromTwoDim_two_mul_add_one, h2] using hk.symm
  right_inv z := by
    apply Subtype.ext
    exact evenOddSums_liftFromTwoDim lam z.1 z.2.1

@[simp, grind =]
theorem fixedPointEquiv_apply {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (x : { x : PosL1 // infOperator hθ lam x = x }) :
    (fixedPointEquiv hθ lam x).1 = evenOddSums x.1 := by
  rfl

@[simp, grind =]
theorem fixedPointEquiv_symm_apply {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (z : { z : ℝ × ℝ // z ∈ PosQuad ∧ twoDimOperator θ lam.oddSum lam.evenSum z = z }) :
    (fixedPointEquiv hθ lam |>.symm z).1 = liftFromTwoDim lam z.1 z.2.1 := by
  rfl

/-- Fixed points of `F` in `PosL1` are precisely the lifts of fixed points of `W` in `PosQuad`. -/
theorem mem_fixedPoints_infOperator_iff {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) :
    infOperator hθ lam x = x ↔
      ∃ (z : ℝ × ℝ) (hz : z ∈ PosQuad),
        twoDimOperator θ lam.oddSum lam.evenSum z = z ∧ x = liftFromTwoDim lam z hz := by
  constructor
  · intro hx
    refine ⟨evenOddSums x, evenOddSums_mem_posQuad x, ?_, ?_⟩
    · rw [← evenOddSums_infOperator hθ lam x, hx]
    · exact (congrArg Subtype.val ((fixedPointEquiv hθ lam).left_inv ⟨x, hx⟩)).symm
  · rintro ⟨z, hz, hfix, rfl⟩
    exact ((fixedPointEquiv hθ lam).symm ⟨z, hz, hfix⟩).2

private theorem lp_one_norm_eq_tsum_odd_add_even (d : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖d‖ = (∑' j : ℕ, |d (2 * j)|) + (∑' j : ℕ, |d (2 * j + 1)|) := by
  have hnorm_d : ‖d‖ = ∑' k : ℕ, |d k| := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [Real.norm_eq_abs]
  have hsum : Summable (fun k : ℕ ↦ |d k|) := by
    have h := (lp.memℓp d).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
    simpa [Real.norm_eq_abs] using h
  have hodd : Summable (fun j : ℕ ↦ |d (2 * j)|) :=
    hsum.comp_injective (fun _ _ h ↦ by omega)
  have heven : Summable (fun j : ℕ ↦ |d (2 * j + 1)|) :=
    hsum.comp_injective (fun _ _ h ↦ by omega)
  rw [hnorm_d, ← tsum_even_add_odd hodd heven]

/-- The `ℓ¹` distance between two lifted sequences equals `|a₁ - a₂| + |b₁ - b₂|`. -/
theorem norm_sub_liftFromTwoDim (lam : PosL1) (z₁ z₂ : ℝ × ℝ) (hz₁ : z₁ ∈ PosQuad)
    (hz₂ : z₂ ∈ PosQuad) :
    ‖(liftFromTwoDim lam z₁ hz₁).1 - (liftFromTwoDim lam z₂ hz₂).1‖ =
      |z₁.1 - z₂.1| + |z₁.2 - z₂.2| := by
  rw [lp_one_norm_eq_tsum_odd_add_even]
  have h1 :
      (∑' j : ℕ, |((liftFromTwoDim lam z₁ hz₁).1 - (liftFromTwoDim lam z₂ hz₂).1) (2 * j)|) =
        |z₁.1 - z₂.1| := by
    have hterm : ∀ j : ℕ,
        |((liftFromTwoDim lam z₁ hz₁).1 - (liftFromTwoDim lam z₂ hz₂).1) (2 * j)| =
          lam.1 (2 * j) * (|z₁.1 - z₂.1| / lam.oddSum) := by
      intro j
      rw [lp.coeFn_sub, Pi.sub_apply, liftFromTwoDim_two_mul, liftFromTwoDim_two_mul,
        ← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos (lam.pos _),
        abs_of_pos lam.oddSum_pos]
    simp_rw [hterm]
    rw [tsum_mul_right, ← PosL1.oddSum_def, mul_div_cancel₀ _ (ne_of_gt lam.oddSum_pos)]
  have h2 :
      (∑' j : ℕ, |((liftFromTwoDim lam z₁ hz₁).1 - (liftFromTwoDim lam z₂ hz₂).1) (2 * j + 1)|) =
        |z₁.2 - z₂.2| := by
    have hterm : ∀ j : ℕ,
        |((liftFromTwoDim lam z₁ hz₁).1 - (liftFromTwoDim lam z₂ hz₂).1) (2 * j + 1)| =
          lam.1 (2 * j + 1) * (|z₁.2 - z₂.2| / lam.evenSum) := by
      intro j
      rw [lp.coeFn_sub, Pi.sub_apply, liftFromTwoDim_two_mul_add_one,
        liftFromTwoDim_two_mul_add_one, ← mul_sub, ← sub_div, abs_mul, abs_div,
        abs_of_pos (lam.pos _), abs_of_pos lam.evenSum_pos]
    simp_rw [hterm]
    rw [tsum_mul_right, ← PosL1.evenSum_def, mul_div_cancel₀ _ (ne_of_gt lam.evenSum_pos)]
  rw [h1, h2]

/-- Every iterate limit of `twoDimOperator θ L₁ L₂` starting in `PosQuad` automatically lies in
`PosQuad`, because iterates satisfy `w.1 < L₁`, `w.2 < L₂` from step 1 and hence remain uniformly
bounded away from `0` from step 2 onward. -/
theorem mem_posQuad_of_tendsto_iterate_twoDim {θ L₁ L₂ : ℝ} (hθ : 0 < θ) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {z₀ z : ℝ × ℝ} (hz₀ : z₀ ∈ PosQuad)
    (ht : Tendsto (fun m ↦ (twoDimOperator θ L₁ L₂)^[m] z₀) atTop (𝓝 z)) :
    z ∈ PosQuad := by
  have hlt : ∀ w ∈ PosQuad,
      (twoDimOperator θ L₁ L₂ w).1 < L₁ ∧ (twoDimOperator θ L₁ L₂ w).2 < L₂ := by
    intro w hw
    have hden : 0 < 1 + θ + w.1 + w.2 := by linarith [hw.1, hw.2]
    have h1 : (1 + w.1) / (1 + θ + w.1 + w.2) < 1 := by
      rw [div_lt_one hden]; linarith [hw.2]
    have h2 : (1 + w.2) / (1 + θ + w.1 + w.2) < 1 := by
      rw [div_lt_one hden]; linarith [hw.1]
    have h1p : 0 < (1 + w.1) / (1 + θ + w.1 + w.2) := div_pos (by linarith [hw.1]) hden
    have h2p : 0 < (1 + w.2) / (1 + θ + w.1 + w.2) := div_pos (by linarith [hw.2]) hden
    have h1sq : ((1 + w.1) / (1 + θ + w.1 + w.2)) ^ 2 < 1 := by nlinarith
    have h2sq : ((1 + w.2) / (1 + θ + w.1 + w.2)) ^ 2 < 1 := by nlinarith
    exact ⟨by rw [twoDimOperator_fst]; nlinarith, by rw [twoDimOperator_snd]; nlinarith⟩
  have hdenL : 0 < 1 + θ + L₁ + L₂ := by linarith
  have hlo : ∀ m : ℕ,
      L₁ / (1 + θ + L₁ + L₂) ^ 2 ≤ ((twoDimOperator θ L₁ L₂)^[m + 2] z₀).1 ∧
      L₂ / (1 + θ + L₁ + L₂) ^ 2 ≤ ((twoDimOperator θ L₁ L₂)^[m + 2] z₀).2 := by
    intro m
    set w := (twoDimOperator θ L₁ L₂)^[m + 1] z₀
    have hw_pos : w ∈ PosQuad := iterate_twoDimOperator_mem_posQuad hθ hL₁ hL₂ hz₀ (m + 1)
    have hw_prev : (twoDimOperator θ L₁ L₂)^[m] z₀ ∈ PosQuad :=
      iterate_twoDimOperator_mem_posQuad hθ hL₁ hL₂ hz₀ m
    have hw_lt : w.1 < L₁ ∧ w.2 < L₂ := by
      have : w = twoDimOperator θ L₁ L₂ ((twoDimOperator θ L₁ L₂)^[m] z₀) :=
        Function.iterate_succ_apply' _ m z₀
      rw [this]
      exact hlt _ hw_prev
    have hw_den : 0 < 1 + θ + w.1 + w.2 := by linarith [hw_pos.1, hw_pos.2]
    have hfrac1 : 1 / (1 + θ + L₁ + L₂) ≤ (1 + w.1) / (1 + θ + w.1 + w.2) := by
      rw [div_le_div_iff₀ hdenL hw_den]
      nlinarith [hw_pos.1, hw_lt.1, hw_lt.2]
    have hfrac2 : 1 / (1 + θ + L₁ + L₂) ≤ (1 + w.2) / (1 + θ + w.1 + w.2) := by
      rw [div_le_div_iff₀ hdenL hw_den]
      nlinarith [hw_pos.2, hw_lt.1, hw_lt.2]
    have hsq1 : (1 / (1 + θ + L₁ + L₂)) ^ 2 ≤ ((1 + w.1) / (1 + θ + w.1 + w.2)) ^ 2 := by
      have h0 : 0 ≤ 1 / (1 + θ + L₁ + L₂) := by positivity
      nlinarith
    have hsq2 : (1 / (1 + θ + L₁ + L₂)) ^ 2 ≤ ((1 + w.2) / (1 + θ + w.1 + w.2)) ^ 2 := by
      have h0 : 0 ≤ 1 / (1 + θ + L₁ + L₂) := by positivity
      nlinarith
    have hstep : (twoDimOperator θ L₁ L₂)^[m + 2] z₀ = twoDimOperator θ L₁ L₂ w :=
      Function.iterate_succ_apply' _ (m + 1) z₀
    rw [hstep, twoDimOperator_fst, twoDimOperator_snd]
    have h1eq : L₁ / (1 + θ + L₁ + L₂) ^ 2 = L₁ * (1 / (1 + θ + L₁ + L₂)) ^ 2 := by
      rw [div_pow, one_pow, mul_one_div]
    have h2eq : L₂ / (1 + θ + L₁ + L₂) ^ 2 = L₂ * (1 / (1 + θ + L₁ + L₂)) ^ 2 := by
      rw [div_pow, one_pow, mul_one_div]
    exact ⟨by rw [h1eq]; exact mul_le_mul_of_nonneg_left hsq1 (le_of_lt hL₁),
      by rw [h2eq]; exact mul_le_mul_of_nonneg_left hsq2 (le_of_lt hL₂)⟩
  have ht1 := (continuous_fst.continuousAt.tendsto.comp ht).comp (tendsto_add_atTop_nat 2)
  have ht2 := (continuous_snd.continuousAt.tendsto.comp ht).comp (tendsto_add_atTop_nat 2)
  have hz1 : L₁ / (1 + θ + L₁ + L₂) ^ 2 ≤ z.1 :=
    ge_of_tendsto ht1 (Eventually.of_forall (fun m ↦ (hlo m).1))
  have hz2 : L₂ / (1 + θ + L₁ + L₂) ^ 2 ≤ z.2 :=
    ge_of_tendsto ht2 (Eventually.of_forall (fun m ↦ (hlo m).2))
  exact ⟨lt_of_lt_of_le (div_pos hL₁ (sq_pos_of_pos hdenL)) hz1,
    lt_of_lt_of_le (div_pos hL₂ (sq_pos_of_pos hdenL)) hz2⟩

/-- Trajectory convergence lifting: if `W^[m] (evenOddSums x)` converges to `z = (a, b)`, then
`z ∈ PosQuad` and `F^[m] x` converges in `ℓ¹` to `liftFromTwoDim lam z hz`. -/
theorem tendsto_iterate_infOperator_of_tendsto_twoDim {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1)
    {z : ℝ × ℝ}
    (ht : Tendsto (fun m ↦ (twoDimOperator θ lam.oddSum lam.evenSum)^[m] (evenOddSums x))
      atTop (𝓝 z)) :
    ∃ hz : z ∈ PosQuad,
      Tendsto (fun m ↦ ((infOperator hθ lam)^[m] x).1) atTop (𝓝 (liftFromTwoDim lam z hz).1) := by
  have hz : z ∈ PosQuad :=
    mem_posQuad_of_tendsto_iterate_twoDim hθ lam.oddSum_pos lam.evenSum_pos
      (evenOddSums_mem_posQuad x) ht
  refine ⟨hz, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto
      (fun m ↦ |((twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x)).1 - z.1|)
      atTop (𝓝 0) := by
    have hfst := (continuous_fst.continuousAt.tendsto.comp ht).comp (tendsto_add_atTop_nat 1)
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hfst
  have h2 : Tendsto
      (fun m ↦ |((twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x)).2 - z.2|)
      atTop (𝓝 0) := by
    have hsnd := (continuous_snd.continuousAt.tendsto.comp ht).comp (tendsto_add_atTop_nat 1)
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hsnd
  have hsum : Tendsto
      (fun m ↦ |((twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x)).1 - z.1| +
        |((twoDimOperator θ lam.oddSum lam.evenSum)^[m + 1] (evenOddSums x)).2 - z.2|)
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine hsum.congr (fun m ↦ ?_)
  rw [iterate_infOperator_succ_eq_lift, norm_sub_liftFromTwoDim]

end

end Papers.arxiv_2412_06443
