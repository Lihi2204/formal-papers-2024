module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04146.PathMatrices

/-!
# Path Weights `μ(d)`, `ν(d)`, Fundamental Pairing, Truncations, and Splitting Inequality

This module formalizes the weight vectors `μ(d)`, `ν(d)`, unit vectors `x(d)`, `y(d)`, the
fundamental pairing `μ^T T(z) ν = d_0 ∑ z_i`, truncated and prefix weight slices, shift-scaling
identities, and the subadditivity splitting inequality from Clare--Li--Poon--Swartz
(`arXiv:2409.04146v1`, Section 3).

## Main declarations

- `Papers.arxiv_2409_04146.pathMuAux`, `Papers.arxiv_2409_04146.pathNuAux`,
  `Papers.arxiv_2409_04146.pathMu`, `Papers.arxiv_2409_04146.pathNu`,
  `Papers.arxiv_2409_04146.pathUnitX`, `Papers.arxiv_2409_04146.pathUnitY`
- `Papers.arxiv_2409_04146.pathMu_dotProduct_pathTMatrix_mulVec_pathNu`,
  `Papers.arxiv_2409_04146.sum_le_norm_pathMu_mul_norm_pathNu_div_of_l2_opNorm_le_one`
- `Papers.arxiv_2409_04146.truncPathMu`, `Papers.arxiv_2409_04146.truncPathNu`,
  `Papers.arxiv_2409_04146.prefixPathMu`, `Papers.arxiv_2409_04146.prefixPathNu`
- `Papers.arxiv_2409_04146.sliceEdgeWeights`,
  `Papers.arxiv_2409_04146.pathMuAux_shift_even`,
  `Papers.arxiv_2409_04146.pathNuAux_shift_even`,
  `Papers.arxiv_2409_04146.pathNuAux_shift_odd`,
  `Papers.arxiv_2409_04146.pathMuAux_shift_odd`,
  `Papers.arxiv_2409_04146.sum_norm_pathMu_mul_norm_pathNu_div_slice_le`

## Source correspondence

Corresponds to `NC_distance_arxiv_v1.tex` (`arXiv:2409.04146v1`),
Section `\label{sect:path}`:
- `\label{def:munu}`: `pathMuAux`, `pathNuAux`, `pathMu`, `pathNu`.
- `\label{lem:muTnu}`: `pathMu_dotProduct_pathTMatrix_mulVec_pathNu`,
  `sum_le_norm_pathMu_mul_norm_pathNu_div_of_l2_opNorm_le_one`.
- `\label{lem:prerefine}`: `sliceEdgeWeights`, `sum_norm_pathMu_mul_norm_pathNu_div_slice_le`.
- `\label{def:truncmunu}`: `truncPathMu`, `truncPathNu`.
- `\label{def:xy}`: `pathUnitX`, `pathUnitY`.
- `\label{def:partialmunu}`: `prefixPathMu`, `prefixPathNu`, `sum_sq_prefixPathMu`,
  `sum_sq_prefixPathNu`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_04146

/-! ### 1. Weight Vectors `μ(d)`, `ν(d)` and Unit Vectors `x(d)`, `y(d)` -/

section PathWeights

/-- Auxiliary recursive sequence defining the left path weights `μ(d)`. -/
noncomputable def pathMuAux {n : ℕ} (d : Fin (n - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if h : 2 * k + 1 < n - 1 then
      pathMuAux d k * (d ⟨2 * k, by omega⟩ / d ⟨2 * k + 1, h⟩)
    else pathMuAux d k

/-- Auxiliary recursive sequence defining the right path weights `ν(d)`. -/
noncomputable def pathNuAux {n : ℕ} (d : Fin (n - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if h : 2 * k + 2 < n - 1 then
      pathNuAux d k * (d ⟨2 * k + 1, by omega⟩ / d ⟨2 * k + 2, h⟩)
    else pathNuAux d k

@[simp, grind =]
theorem pathMuAux_zero {n : ℕ} (d : Fin (n - 1) → ℝ) : pathMuAux d 0 = 1 := by rfl

@[simp, grind =]
theorem pathNuAux_zero {n : ℕ} (d : Fin (n - 1) → ℝ) : pathNuAux d 0 = 1 := by rfl

/-- Recurrence for `pathMuAux` in range. -/
theorem pathMuAux_succ {n : ℕ} (d : Fin (n - 1) → ℝ) {k : ℕ} (hk : 2 * k + 1 < n - 1) :
    pathMuAux d (k + 1) = pathMuAux d k * (d ⟨2 * k, by omega⟩ / d ⟨2 * k + 1, hk⟩) := by
  simp only [pathMuAux, hk, ↓reduceDIte]

/-- Recurrence for `pathNuAux` in range. -/
theorem pathNuAux_succ {n : ℕ} (d : Fin (n - 1) → ℝ) {k : ℕ} (hk : 2 * k + 2 < n - 1) :
    pathNuAux d (k + 1) = pathNuAux d k * (d ⟨2 * k + 1, by omega⟩ / d ⟨2 * k + 2, hk⟩) := by
  simp only [pathNuAux, hk, ↓reduceDIte]

/-- Positivity of `pathMuAux` when all edge weights are positive. -/
theorem pathMuAux_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (k : ℕ) :
    0 < pathMuAux d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : 2 * k + 1 < n - 1
    · rw [pathMuAux_succ d hk]
      exact mul_pos ih (div_pos (hd _) (hd _))
    · simp only [pathMuAux, hk, ↓reduceDIte]
      exact ih

/-- Positivity of `pathNuAux` when all edge weights are positive. -/
theorem pathNuAux_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (k : ℕ) :
    0 < pathNuAux d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : 2 * k + 2 < n - 1
    · rw [pathNuAux_succ d hk]
      exact mul_pos ih (div_pos (hd _) (hd _))
    · simp only [pathNuAux, hk, ↓reduceDIte]
      exact ih

/-- Left weight vector `μ(d) : Fin ((n + 1) / 2) → ℝ` associated with edge weights `d`. -/
noncomputable def pathMu (n : ℕ) (d : Fin (n - 1) → ℝ) : Fin ((n + 1) / 2) → ℝ :=
  fun k ↦ pathMuAux d k.1

/-- Right weight vector `ν(d) : Fin (n / 2) → ℝ` associated with edge weights `d`. -/
noncomputable def pathNu (n : ℕ) (d : Fin (n - 1) → ℝ) : Fin (n / 2) → ℝ :=
  fun k ↦ pathNuAux d k.1

/-- Definitional evaluation of `pathMu`. -/
theorem pathMu_def (n : ℕ) (d : Fin (n - 1) → ℝ) (k : Fin ((n + 1) / 2)) :
    pathMu n d k = pathMuAux d k.1 := by rfl

/-- Definitional evaluation of `pathNu`. -/
theorem pathNu_def (n : ℕ) (d : Fin (n - 1) → ℝ) (k : Fin (n / 2)) :
    pathNu n d k = pathNuAux d k.1 := by rfl

@[simp, grind =]
theorem pathMu_zero {n : ℕ} (hn : 1 ≤ n) (d : Fin (n - 1) → ℝ) :
    pathMu n d ⟨0, by omega⟩ = 1 := by rfl

@[simp, grind =]
theorem pathNu_zero {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℝ) :
    pathNu n d ⟨0, by omega⟩ = 1 := by rfl

/-- Step recurrence for `pathMu`. -/
theorem pathMu_succ {n : ℕ} (d : Fin (n - 1) → ℝ) {k : ℕ} (hk : k + 1 < (n + 1) / 2) :
    pathMu n d ⟨k + 1, hk⟩ =
      pathMu n d ⟨k, by omega⟩ * (d ⟨2 * k, by omega⟩ / d ⟨2 * k + 1, by omega⟩) :=
  pathMuAux_succ d (by omega)

/-- Step recurrence for `pathNu`. -/
theorem pathNu_succ {n : ℕ} (d : Fin (n - 1) → ℝ) {k : ℕ} (hk : k + 1 < n / 2) :
    pathNu n d ⟨k + 1, hk⟩ =
      pathNu n d ⟨k, by omega⟩ * (d ⟨2 * k + 1, by omega⟩ / d ⟨2 * k + 2, by omega⟩) :=
  pathNuAux_succ d (by omega)

/-- Strict positivity of every entry of `pathMu` when `∀ i, 0 < d i`. -/
theorem pathMu_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (k : Fin ((n + 1) / 2)) : 0 < pathMu n d k :=
  pathMuAux_pos hd k.1

/-- Strict positivity of every entry of `pathNu` when `∀ i, 0 < d i`. -/
theorem pathNu_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (k : Fin (n / 2)) : 0 < pathNu n d k :=
  pathNuAux_pos hd k.1

private lemma pathMuAux_mul_pathNuAux_mul_d_even {n : ℕ} {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    ∀ k : ℕ, (hk : 2 * k < n - 1) →
      pathMuAux d k * pathNuAux d k * d ⟨2 * k, hk⟩ = d ⟨0, by omega⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := pathMuAux_mul_pathNuAux_mul_d_even hd k (by omega)
    rw [pathMuAux_succ d (by omega), pathNuAux_succ d (by omega)]
    have h1 : d ⟨2 * k + 1, by omega⟩ ≠ 0 := hd _
    have h2 : d ⟨2 * k + 2, by omega⟩ ≠ 0 := hd _
    have hmul :
        pathMuAux d k * (d ⟨2 * k, by omega⟩ / d ⟨2 * k + 1, by omega⟩) *
            (pathNuAux d k * (d ⟨2 * k + 1, by omega⟩ / d ⟨2 * k + 2, by omega⟩)) *
            d ⟨2 * (k + 1), hk⟩ =
          pathMuAux d k * pathNuAux d k * d ⟨2 * k, by omega⟩ := by
      have heq : (⟨2 * (k + 1), hk⟩ : Fin (n - 1)) = ⟨2 * k + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]
      field_simp [h1, h2]
    exact hmul.trans ih

/-- Fundamental cancellation at even-indexed edges: `μ_c * ν_c * d_{2c} = d_0`. -/
theorem pathMu_mul_pathNu_mul_d_even {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, d i ≠ 0)
    (c : Fin (n / 2)) :
    pathMu n d ⟨c.1, by have := c.2; omega⟩ * pathNu n d c *
        d ⟨2 * c.1, by have := c.2; omega⟩ =
      d ⟨0, by have := c.2; omega⟩ :=
  pathMuAux_mul_pathNuAux_mul_d_even hd c.1 (by have := c.2; omega)

/-- Fundamental cancellation at odd-indexed edges: `μ_{c+1} * ν_c * d_{2c+1} = d_0`. -/
theorem pathMu_succ_mul_pathNu_mul_d_odd {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, d i ≠ 0)
    (c : Fin (n / 2)) (hc : 2 * c.1 + 1 < n - 1) :
    pathMu n d ⟨c.1 + 1, by omega⟩ * pathNu n d c * d ⟨2 * c.1 + 1, hc⟩ = d ⟨0, by omega⟩ := by
  rw [pathMu_succ d (by omega)]
  have hne : d ⟨2 * c.1 + 1, by omega⟩ ≠ 0 := hd _
  have heq : (⟨2 * c.1 + 1, by omega⟩ : Fin (n - 1)) = ⟨2 * c.1 + 1, hc⟩ := rfl
  calc pathMu n d ⟨c.1, by omega⟩ * (d ⟨2 * c.1, by omega⟩ / d ⟨2 * c.1 + 1, by omega⟩) *
        pathNu n d c * d ⟨2 * c.1 + 1, hc⟩
      = pathMu n d ⟨c.1, by omega⟩ * pathNu n d c * d ⟨2 * c.1, by omega⟩ := by
        rw [heq]; field_simp [hne]
    _ = d ⟨0, by omega⟩ := pathMu_mul_pathNu_mul_d_even hd c

/-- For `1 ≤ n`, `1 ≤ ‖WithLp.toLp 2 (pathMu n d)‖`. -/
theorem one_le_norm_pathMu {n : ℕ} (hn : 1 ≤ n) (d : Fin (n - 1) → ℝ) :
    1 ≤ ‖WithLp.toLp 2 (pathMu n d)‖ := by
  have hle := PiLp.norm_apply_le (WithLp.toLp 2 (pathMu n d)) ⟨0, by omega⟩
  simpa only [pathMu_zero hn, Real.norm_eq_abs, abs_one] using hle

/-- For `2 ≤ n`, `1 ≤ ‖WithLp.toLp 2 (pathNu n d)‖`. -/
theorem one_le_norm_pathNu {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℝ) :
    1 ≤ ‖WithLp.toLp 2 (pathNu n d)‖ := by
  have hle := PiLp.norm_apply_le (WithLp.toLp 2 (pathNu n d)) ⟨0, by omega⟩
  simpa only [pathNu_zero hn, Real.norm_eq_abs, abs_one] using hle

/-- For `1 ≤ n`, the Euclidean norm of `pathMu n d` is strictly positive. -/
theorem pathMu_norm_pos {n : ℕ} (hn : 1 ≤ n) (d : Fin (n - 1) → ℝ) :
    0 < ‖WithLp.toLp 2 (pathMu n d)‖ :=
  zero_lt_one.trans_le (one_le_norm_pathMu hn d)

/-- For `2 ≤ n`, the Euclidean norm of `pathNu n d` is strictly positive. -/
theorem pathNu_norm_pos {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℝ) :
    0 < ‖WithLp.toLp 2 (pathNu n d)‖ :=
  zero_lt_one.trans_le (one_le_norm_pathNu hn d)

/-- Normalized left weight vector `x(d) = μ(d) / ‖μ(d)‖`. -/
noncomputable def pathUnitX (n : ℕ) (d : Fin (n - 1) → ℝ) : Fin ((n + 1) / 2) → ℝ :=
  (‖WithLp.toLp 2 (pathMu n d)‖)⁻¹ • pathMu n d

/-- Normalized right weight vector `y(d) = ν(d) / ‖ν(d)‖`. -/
noncomputable def pathUnitY (n : ℕ) (d : Fin (n - 1) → ℝ) : Fin (n / 2) → ℝ :=
  (‖WithLp.toLp 2 (pathNu n d)‖)⁻¹ • pathNu n d

/-- Definitional expansion of `pathUnitX`. -/
theorem pathUnitX_def (n : ℕ) (d : Fin (n - 1) → ℝ) :
    pathUnitX n d = (‖WithLp.toLp 2 (pathMu n d)‖)⁻¹ • pathMu n d := by rfl

/-- Definitional expansion of `pathUnitY`. -/
theorem pathUnitY_def (n : ℕ) (d : Fin (n - 1) → ℝ) :
    pathUnitY n d = (‖WithLp.toLp 2 (pathNu n d)‖)⁻¹ • pathNu n d := by rfl

@[simp, grind =]
theorem pathUnitX_apply (n : ℕ) (d : Fin (n - 1) → ℝ) (k : Fin ((n + 1) / 2)) :
    pathUnitX n d k = pathMu n d k / ‖WithLp.toLp 2 (pathMu n d)‖ := by
  simp [pathUnitX, div_eq_inv_mul]

@[simp, grind =]
theorem pathUnitY_apply (n : ℕ) (d : Fin (n - 1) → ℝ) (k : Fin (n / 2)) :
    pathUnitY n d k = pathNu n d k / ‖WithLp.toLp 2 (pathNu n d)‖ := by
  simp [pathUnitY, div_eq_inv_mul]

/-- Strict positivity of every entry of `pathUnitX` for `1 ≤ n` and positive `d`. -/
theorem pathUnitX_pos {n : ℕ} (hn : 1 ≤ n) {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (k : Fin ((n + 1) / 2)) : 0 < pathUnitX n d k := by
  rw [pathUnitX_apply]
  exact div_pos (pathMu_pos hd k) (pathMu_norm_pos hn d)

/-- Strict positivity of every entry of `pathUnitY` for `2 ≤ n` and positive `d`. -/
theorem pathUnitY_pos {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (k : Fin (n / 2)) : 0 < pathUnitY n d k := by
  rw [pathUnitY_apply]
  exact div_pos (pathNu_pos hd k) (pathNu_norm_pos hn d)

/-- For `1 ≤ n`, `pathUnitX n d` has unit Euclidean norm. -/
theorem norm_pathUnitX {n : ℕ} (hn : 1 ≤ n) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (pathUnitX n d)‖ = 1 := by
  have hpos := pathMu_norm_pos hn d
  change ‖(‖WithLp.toLp 2 (pathMu n d)‖)⁻¹ • WithLp.toLp 2 (pathMu n d)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- For `2 ≤ n`, `pathUnitY n d` has unit Euclidean norm. -/
theorem norm_pathUnitY {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (pathUnitY n d)‖ = 1 := by
  have hpos := pathNu_norm_pos hn d
  change ‖(‖WithLp.toLp 2 (pathNu n d)‖)⁻¹ • WithLp.toLp 2 (pathNu n d)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- For `1 ≤ n`, `pathUnitX n d ⬝ᵥ pathUnitX n d = 1`. -/
theorem pathUnitX_dotProduct_self {n : ℕ} (hn : 1 ≤ n) (d : Fin (n - 1) → ℝ) :
    pathUnitX n d ⬝ᵥ pathUnitX n d = 1 := by
  have h := norm_pathUnitX hn d
  have hsq : ‖WithLp.toLp 2 (pathUnitX n d)‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  simpa only [dotProduct, sq] using hsq

/-- For `2 ≤ n`, `pathUnitY n d ⬝ᵥ pathUnitY n d = 1`. -/
theorem pathUnitY_dotProduct_self {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℝ) :
    pathUnitY n d ⬝ᵥ pathUnitY n d = 1 := by
  have h := norm_pathUnitY hn d
  have hsq : ‖WithLp.toLp 2 (pathUnitY n d)‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  simpa only [dotProduct, sq] using hsq

/-! ### 2. Fundamental Pairing Identity, Truncated Slices, and Prefix Weights -/

/-- **Fundamental pairing identity**: for `2 ≤ n` and nonzero edge weights `d`,
`μ(d) ⬝ᵥ (T(d, z) *ᵥ ν(d)) = d_0 * ∑ i, z i`. -/
theorem pathMu_dotProduct_pathTMatrix_mulVec_pathNu {n : ℕ} (hn : 2 ≤ n)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, d i ≠ 0) (z : Fin (n - 1) → ℝ) :
    pathMu n d ⬝ᵥ (pathTMatrix n d z *ᵥ pathNu n d) =
      d ⟨0, by omega⟩ * ∑ i : Fin (n - 1), z i := by
  have hcol : ∀ c : Fin (n / 2),
      ∑ r : Fin ((n + 1) / 2), pathMu n d r * (pathTMatrix n d z r c * pathNu n d c) =
        d ⟨0, by omega⟩ *
          (z ⟨2 * c.1, by have := c.2; omega⟩ +
            if h : 2 * c.1 + 1 < n - 1 then z ⟨2 * c.1 + 1, h⟩ else 0) := by
    intro c
    by_cases hodd : 2 * c.1 + 1 < n - 1
    · let r0 : Fin ((n + 1) / 2) := ⟨c.1, by omega⟩
      let r1 : Fin ((n + 1) / 2) := ⟨c.1 + 1, by omega⟩
      have hne : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
      have hsplit :
          ∑ r : Fin ((n + 1) / 2), pathMu n d r * (pathTMatrix n d z r c * pathNu n d c) =
            pathMu n d r0 * (pathTMatrix n d z r0 c * pathNu n d c) +
              pathMu n d r1 * (pathTMatrix n d z r1 c * pathNu n d c) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
        congr 1
        have hr1_mem : r1 ∈ Finset.univ.erase r0 :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hr1_mem]
        have hzero :
            ∑ r ∈ (Finset.univ.erase r0).erase r1,
                pathMu n d r * (pathTMatrix n d z r c * pathNu n d c) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr1 : r ≠ r1 := (Finset.mem_erase.mp hr).1
          have hr0 : r ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          rw [pathTMatrix_apply_eq_zero d z
              (fun h ↦ hr0 (Fin.ext h)) (fun h ↦ hr1 (Fin.ext h)), zero_mul, mul_zero]
        rw [hzero, add_zero]
      rw [hsplit]
      simp only [hodd, ↓reduceDIte]
      dsimp only [r0, r1]
      rw [pathTMatrix_apply_diag, pathTMatrix_apply_subdiag d z c hodd]
      have h0 := pathMu_mul_pathNu_mul_d_even hd c
      have h1 := pathMu_succ_mul_pathNu_mul_d_odd hd c hodd
      linear_combination (z ⟨2 * c.1, by have := c.2; omega⟩) * h0 +
        (z ⟨2 * c.1 + 1, hodd⟩) * h1
    · let r0 : Fin ((n + 1) / 2) := ⟨c.1, by omega⟩
      have hsplit :
          ∑ r : Fin ((n + 1) / 2), pathMu n d r * (pathTMatrix n d z r c * pathNu n d c) =
            pathMu n d r0 * (pathTMatrix n d z r0 c * pathNu n d c) := by
        refine Finset.sum_eq_single r0 (fun r _ hr0 ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ r0) h)
        rw [pathTMatrix_apply_eq_zero d z (fun h ↦ hr0 (Fin.ext h)) (by dsimp; omega),
          zero_mul, mul_zero]
      rw [hsplit]
      simp only [hodd, ↓reduceDIte, add_zero]
      dsimp only [r0]
      rw [pathTMatrix_apply_diag]
      have h0 := pathMu_mul_pathNu_mul_d_even hd c
      linear_combination (z ⟨2 * c.1, by have := c.2; omega⟩) * h0
  have hsum :
      ∑ c : Fin (n / 2),
          (z ⟨2 * c.1, by have := c.2; omega⟩ +
            if h : 2 * c.1 + 1 < n - 1 then z ⟨2 * c.1 + 1, h⟩ else 0) =
        ∑ i : Fin (n - 1), z i := by
    let f : Fin (n - 1) → ℝ := fun i ↦ if i.1 % 2 = 0 then z i else 0
    let g : Fin (n - 1) → ℝ := fun i ↦ if i.1 % 2 = 1 then z i else 0
    have hfg : ∑ i : Fin (n - 1), z i =
        (∑ i : Fin (n - 1), f i) + (∑ i : Fin (n - 1), g i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f, g]
      rcases Nat.mod_two_eq_zero_or_one i.1 with h | h <;> simp [h]
    have hf : ∑ c : Fin (n / 2), z ⟨2 * c.1, by have := c.2; omega⟩ =
        ∑ i : Fin (n - 1), f i := by
      rw [← Finset.sum_filter_of_ne (p := fun i : Fin (n - 1) ↦ i.1 % 2 = 0)
          (fun i _ hi ↦ by by_contra hne; exact hi (by simp [f, hne]))]
      refine Finset.sum_bij (fun c _ ↦ ⟨2 * c.1, by have := c.2; omega⟩)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ by
          have hm := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun c _ ↦ by simp [f, show (2 * c.1) % 2 = 0 by omega])
    have hg :
        ∑ c : Fin (n / 2), (if h : 2 * c.1 + 1 < n - 1 then z ⟨2 * c.1 + 1, h⟩ else 0) =
          ∑ i : Fin (n - 1), g i := by
      rw [← Finset.sum_filter_of_ne (p := fun i : Fin (n - 1) ↦ i.1 % 2 = 1)
          (fun i _ hi ↦ by by_contra hne; exact hi (by simp [g, hne]))]
      rw [← Finset.sum_filter_of_ne (p := fun c : Fin (n / 2) ↦ 2 * c.1 + 1 < n - 1)
          (fun c _ hc ↦ by
            by_contra hnot
            exact hc (by simp only [hnot, ↓reduceDIte]))]
      refine Finset.sum_bij (fun c hc ↦ ⟨2 * c.1 + 1, (Finset.mem_filter.mp hc).2⟩)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ by
          have hm := (Finset.mem_filter.mp hi).2
          refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
        (fun c hc ↦ by
          have hlt : 2 * c.1 + 1 < n - 1 := (Finset.mem_filter.mp hc).2
          simp only [hlt, ↓reduceDIte, g, show (2 * c.1 + 1) % 2 = 1 by omega, ↓reduceIte])
    rw [Finset.sum_add_distrib, hf, hg, ← hfg]
  calc pathMu n d ⬝ᵥ (pathTMatrix n d z *ᵥ pathNu n d)
      = ∑ r : Fin ((n + 1) / 2), pathMu n d r * ∑ c : Fin (n / 2),
          pathTMatrix n d z r c * pathNu n d c := rfl
    _ = ∑ r : Fin ((n + 1) / 2), ∑ c : Fin (n / 2),
          pathMu n d r * (pathTMatrix n d z r c * pathNu n d c) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    _ = ∑ c : Fin (n / 2), ∑ r : Fin ((n + 1) / 2),
          pathMu n d r * (pathTMatrix n d z r c * pathNu n d c) := Finset.sum_comm
    _ = ∑ c : Fin (n / 2), d ⟨0, by omega⟩ *
          (z ⟨2 * c.1, by have := c.2; omega⟩ +
            if h : 2 * c.1 + 1 < n - 1 then z ⟨2 * c.1 + 1, h⟩ else 0) :=
        Finset.sum_congr rfl fun c _ ↦ hcol c
    _ = d ⟨0, by omega⟩ * ∑ i : Fin (n - 1), z i := by
        rw [← Finset.mul_sum, hsum]

/-- Normalized pairing identity `x(d) ⬝ᵥ (T(d, z) *ᵥ y(d)) = (d_0 / (‖μ(d)‖ * ‖ν(d)‖)) * ∑ z_i`. -/
theorem pathUnitX_dotProduct_pathTMatrix_mulVec_pathUnitY {n : ℕ} (hn : 2 ≤ n)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, d i ≠ 0) (z : Fin (n - 1) → ℝ) :
    pathUnitX n d ⬝ᵥ (pathTMatrix n d z *ᵥ pathUnitY n d) =
      d ⟨0, by omega⟩ * (∑ i : Fin (n - 1), z i) /
        (‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖) := by
  rw [pathUnitX_def, pathUnitY_def, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, pathMu_dotProduct_pathTMatrix_mulVec_pathNu hn hd z]
  ring

/-- Norm-inequality upper bound: for `2 ≤ n` and positive `d`, if `‖pathTMatrix n d z‖ ≤ 1`,
then `∑ i, z i ≤ ‖μ(d)‖ * ‖ν(d)‖ / d_0`. -/
theorem sum_le_norm_pathMu_mul_norm_pathNu_div_of_l2_opNorm_le_one {n : ℕ} (hn : 2 ≤ n)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) {z : Fin (n - 1) → ℝ}
    (hT : ‖pathTMatrix n d z‖ ≤ 1) :
    ∑ i : Fin (n - 1), z i ≤
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ := by
  let x : EuclideanSpace ℝ (Fin ((n + 1) / 2)) := WithLp.toLp 2 (pathMu n d)
  let y : EuclideanSpace ℝ (Fin (n / 2)) := WithLp.toLp 2 (pathNu n d)
  have hinner : ⟪x, (pathTMatrix n d z).toEuclideanLin y⟫_ℝ =
      pathMu n d ⬝ᵥ (pathTMatrix n d z *ᵥ pathNu n d) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ((pathTMatrix n d z *ᵥ pathNu n d) r) * pathMu n d r =
      pathMu n d r * ((pathTMatrix n d z *ᵥ pathNu n d) r)
    exact mul_comm _ _
  have hcs : ⟪x, (pathTMatrix n d z).toEuclideanLin y⟫_ℝ ≤
      ‖x‖ * ‖(pathTMatrix n d z).toEuclideanLin y‖ :=
    real_inner_le_norm x _
  have hop : ‖(pathTMatrix n d z).toEuclideanLin y‖ ≤ ‖pathTMatrix n d z‖ * ‖y‖ := by
    rw [Matrix.l2_opNorm_def]
    exact (LinearMap.toContinuousLinearMap (pathTMatrix n d z).toEuclideanLin).le_opNorm y
  have hprod : d ⟨0, by omega⟩ * ∑ i : Fin (n - 1), z i ≤ ‖x‖ * ‖y‖ := by
    rw [← pathMu_dotProduct_pathTMatrix_mulVec_pathNu hn (fun i ↦ (hd i).ne') z, ← hinner]
    calc ⟪x, (pathTMatrix n d z).toEuclideanLin y⟫_ℝ
        ≤ ‖x‖ * ‖(pathTMatrix n d z).toEuclideanLin y‖ := hcs
      _ ≤ ‖x‖ * (‖pathTMatrix n d z‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg x)
      _ ≤ ‖x‖ * (1 * ‖y‖) := by gcongr
      _ = ‖x‖ * ‖y‖ := by rw [one_mul]
  exact (le_div_iff₀' (hd ⟨0, by omega⟩)).mpr hprod

/-- Truncated slice `μ[a, b]` of `pathMu n d` spanning the rows of `pathTMatrix` from edge `a`
through edge `b` (0-indexed). -/
noncomputable def truncPathMu {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hbn : b < n - 1) : Fin ((b + 1) / 2 - (a + 1) / 2 + 1) → ℝ :=
  fun i ↦ pathMu n d ⟨(a + 1) / 2 + i.1, by omega⟩

/-- Truncated slice `ν[a, b]` of `pathNu n d` spanning the columns of `pathTMatrix` from edge `a`
through edge `b` (0-indexed). -/
noncomputable def truncPathNu {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hbn : b < n - 1) : Fin (b / 2 - a / 2 + 1) → ℝ :=
  fun i ↦ pathNu n d ⟨a / 2 + i.1, by omega⟩

/-- Definitional expansion of `truncPathMu`. -/
theorem truncPathMu_def {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    truncPathMu d a b hab hbn = fun i ↦ pathMu n d ⟨(a + 1) / 2 + i.1, by omega⟩ := by rfl

/-- Definitional expansion of `truncPathNu`. -/
theorem truncPathNu_def {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    truncPathNu d a b hab hbn = fun i ↦ pathNu n d ⟨a / 2 + i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem truncPathMu_apply {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1)
    (i : Fin ((b + 1) / 2 - (a + 1) / 2 + 1)) :
    truncPathMu d a b hab hbn i = pathMu n d ⟨(a + 1) / 2 + i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem truncPathNu_apply {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1)
    (i : Fin (b / 2 - a / 2 + 1)) :
    truncPathNu d a b hab hbn i = pathNu n d ⟨a / 2 + i.1, by omega⟩ := by rfl

/-- Strict positivity of every entry of `truncPathMu` when `∀ i, 0 < d i`. -/
theorem truncPathMu_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1)
    (i : Fin ((b + 1) / 2 - (a + 1) / 2 + 1)) : 0 < truncPathMu d a b hab hbn i :=
  pathMu_pos hd _

/-- Strict positivity of every entry of `truncPathNu` when `∀ i, 0 < d i`. -/
theorem truncPathNu_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1)
    (i : Fin (b / 2 - a / 2 + 1)) : 0 < truncPathNu d a b hab hbn i :=
  pathNu_pos hd _

/-- Length-`k` prefix vector `μ^{(k)}` of `pathMu n d`. -/
noncomputable def prefixPathMu (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ (n + 1) / 2) :
    Fin k → ℝ :=
  fun i ↦ pathMu n d ⟨i.1, by omega⟩

/-- Length-`k` prefix vector `ν^{(k)}` of `pathNu n d`. -/
noncomputable def prefixPathNu (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ n / 2) :
    Fin k → ℝ :=
  fun i ↦ pathNu n d ⟨i.1, by omega⟩

/-- Definitional expansion of `prefixPathMu`. -/
theorem prefixPathMu_def (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ (n + 1) / 2) :
    prefixPathMu n d k hk = fun i ↦ pathMu n d ⟨i.1, by omega⟩ := by rfl

/-- Definitional expansion of `prefixPathNu`. -/
theorem prefixPathNu_def (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ n / 2) :
    prefixPathNu n d k hk = fun i ↦ pathNu n d ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem prefixPathMu_apply (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ (n + 1) / 2)
    (i : Fin k) :
    prefixPathMu n d k hk i = pathMu n d ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem prefixPathNu_apply (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ n / 2)
    (i : Fin k) :
    prefixPathNu n d k hk i = pathNu n d ⟨i.1, by omega⟩ := by rfl

/-- Strict positivity of every entry of `prefixPathMu` when `∀ i, 0 < d i`. -/
theorem prefixPathMu_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk : k ≤ (n + 1) / 2) (i : Fin k) : 0 < prefixPathMu n d k hk i :=
  pathMu_pos hd _

/-- Strict positivity of every entry of `prefixPathNu` when `∀ i, 0 < d i`. -/
theorem prefixPathNu_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk : k ≤ n / 2) (i : Fin k) : 0 < prefixPathNu n d k hk i :=
  pathNu_pos hd _

private lemma norm_sq_toLp_fin {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

/-- Squared Euclidean norm of `prefixPathMu n d k hk` expressed via `Finset.range k`. -/
theorem sum_sq_prefixPathMu (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ (n + 1) / 2) :
    ‖WithLp.toLp 2 (prefixPathMu n d k hk)‖ ^ 2 = ∑ i ∈ Finset.range k, (pathMuAux d i) ^ 2 := by
  rw [norm_sq_toLp_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ pathMuAux d i ^ 2) k

/-- Squared Euclidean norm of `prefixPathNu n d k hk` expressed via `Finset.range k`. -/
theorem sum_sq_prefixPathNu (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ) (hk : k ≤ n / 2) :
    ‖WithLp.toLp 2 (prefixPathNu n d k hk)‖ ^ 2 = ∑ i ∈ Finset.range k, (pathNuAux d i) ^ 2 := by
  rw [norm_sq_toLp_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ pathNuAux d i ^ 2) k

/-- Successor recurrence for the squared norm of `prefixPathMu`. -/
theorem sum_sq_prefixPathMu_succ (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ)
    (hk : k + 1 ≤ (n + 1) / 2) :
    ‖WithLp.toLp 2 (prefixPathMu n d (k + 1) hk)‖ ^ 2 =
      ‖WithLp.toLp 2 (prefixPathMu n d k (by omega))‖ ^ 2 + (pathMu n d ⟨k, by omega⟩) ^ 2 := by
  rw [sum_sq_prefixPathMu, sum_sq_prefixPathMu, Finset.sum_range_succ, pathMu_def]

/-- Successor recurrence for the squared norm of `prefixPathNu`. -/
theorem sum_sq_prefixPathNu_succ (n : ℕ) (d : Fin (n - 1) → ℝ) (k : ℕ)
    (hk : k + 1 ≤ n / 2) :
    ‖WithLp.toLp 2 (prefixPathNu n d (k + 1) hk)‖ ^ 2 =
      ‖WithLp.toLp 2 (prefixPathNu n d k (by omega))‖ ^ 2 + (pathNu n d ⟨k, by omega⟩) ^ 2 := by
  rw [sum_sq_prefixPathNu, sum_sq_prefixPathNu, Finset.sum_range_succ, pathNu_def]

/-- Full-length prefix `prefixPathMu` has the same squared norm as `pathMu`. -/
theorem sum_sq_prefixPathMu_full (n : ℕ) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathMu n d ((n + 1) / 2) le_rfl)‖ ^ 2 =
      ‖WithLp.toLp 2 (pathMu n d)‖ ^ 2 := by
  rw [sum_sq_prefixPathMu, norm_sq_toLp_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ pathMuAux d i ^ 2) _).symm

/-- Full-length prefix `prefixPathNu` has the same squared norm as `pathNu`. -/
theorem sum_sq_prefixPathNu_full (n : ℕ) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathNu n d (n / 2) le_rfl)‖ ^ 2 =
      ‖WithLp.toLp 2 (pathNu n d)‖ ^ 2 := by
  rw [sum_sq_prefixPathNu, norm_sq_toLp_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ pathNuAux d i ^ 2) _).symm

end PathWeights

/-! ### 3. Edge-Weight Slices, Shift Scaling, and Splitting Inequality -/

section SplittingInequality

/-- Contiguous slice `(d_a, ..., d_{a + len - 1})` of edge weights `d : Fin (n - 1) → ℝ`. -/
def sliceEdgeWeights {n : ℕ} (d : Fin (n - 1) → ℝ) (a len : ℕ) (hlen : a + len ≤ n - 1) :
    Fin len → ℝ :=
  fun i ↦ d ⟨a + i.1, by omega⟩

/-- Definitional expansion of `sliceEdgeWeights`. -/
theorem sliceEdgeWeights_def {n : ℕ} (d : Fin (n - 1) → ℝ) (a len : ℕ) (hlen : a + len ≤ n - 1) :
    sliceEdgeWeights d a len hlen = fun i ↦ d ⟨a + i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem sliceEdgeWeights_apply {n : ℕ} (d : Fin (n - 1) → ℝ) (a len : ℕ) (hlen : a + len ≤ n - 1)
    (i : Fin len) : sliceEdgeWeights d a len hlen i = d ⟨a + i.1, by omega⟩ := by rfl

/-- Positivity of `sliceEdgeWeights` when all weights in `d` are positive. -/
theorem sliceEdgeWeights_pos {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (a len : ℕ) (hlen : a + len ≤ n - 1) (i : Fin len) :
    0 < sliceEdgeWeights d a len hlen i :=
  hd _

/-- Even-offset shift scaling for `pathMuAux` on a contiguous slice starting at `2 * t`. -/
theorem pathMuAux_shift_even {n : ℕ} (d : Fin (n - 1) → ℝ) (t q : ℕ)
    (hbound : 2 * t + q ≤ n - 1) :
    ∀ j : ℕ, (hj : j < (q + 2) / 2) →
      pathMuAux d (t + j) =
        pathMuAux d t * pathMuAux (n := q + 1) (sliceEdgeWeights d (2 * t) q hbound) j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := pathMuAux_shift_even d t q hbound j (by omega)
    rw [show t + (j + 1) = (t + j) + 1 by omega,
      pathMuAux_succ d (by omega), pathMuAux_succ (n := q + 1) _ (by omega), ih]
    simp only [sliceEdgeWeights_apply]
    have h1 : (⟨2 * (t + j), by omega⟩ : Fin (n - 1)) = ⟨2 * t + 2 * j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨2 * (t + j) + 1, by omega⟩ : Fin (n - 1)) = ⟨2 * t + (2 * j + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, mul_assoc]

/-- Even-offset shift scaling for `pathNuAux` on a contiguous slice starting at `2 * t`. -/
theorem pathNuAux_shift_even {n : ℕ} (d : Fin (n - 1) → ℝ) (t q : ℕ)
    (hbound : 2 * t + q ≤ n - 1) :
    ∀ j : ℕ, (hj : j < (q + 1) / 2) →
      pathNuAux d (t + j) =
        pathNuAux d t * pathNuAux (n := q + 1) (sliceEdgeWeights d (2 * t) q hbound) j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := pathNuAux_shift_even d t q hbound j (by omega)
    rw [show t + (j + 1) = (t + j) + 1 by omega,
      pathNuAux_succ d (by omega), pathNuAux_succ (n := q + 1) _ (by omega), ih]
    simp only [sliceEdgeWeights_apply]
    have h1 : (⟨2 * (t + j) + 1, by omega⟩ : Fin (n - 1)) = ⟨2 * t + (2 * j + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨2 * (t + j) + 2, by omega⟩ : Fin (n - 1)) = ⟨2 * t + (2 * j + 2), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, mul_assoc]

/-- Odd-offset shift scaling relating `pathNuAux` to `pathMuAux` of the slice starting at
`2 * t + 1`. -/
theorem pathNuAux_shift_odd {n : ℕ} (d : Fin (n - 1) → ℝ) (t q : ℕ)
    (hbound : 2 * t + 1 + q ≤ n - 1) :
    ∀ j : ℕ, (hj : j < (q + 2) / 2) →
      pathNuAux d (t + j) =
        pathNuAux d t * pathMuAux (n := q + 1) (sliceEdgeWeights d (2 * t + 1) q hbound) j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := pathNuAux_shift_odd d t q hbound j (by omega)
    rw [show t + (j + 1) = (t + j) + 1 by omega,
      pathNuAux_succ d (by omega), pathMuAux_succ (n := q + 1) _ (by omega), ih]
    simp only [sliceEdgeWeights_apply]
    have h1 : (⟨2 * (t + j) + 1, by omega⟩ : Fin (n - 1)) = ⟨2 * t + 1 + 2 * j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨2 * (t + j) + 2, by omega⟩ : Fin (n - 1)) =
        ⟨2 * t + 1 + (2 * j + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, mul_assoc]

/-- Odd-offset shift scaling relating `pathMuAux` to `pathNuAux` of the slice starting at
`2 * t + 1`. -/
theorem pathMuAux_shift_odd {n : ℕ} (d : Fin (n - 1) → ℝ) (t q : ℕ)
    (hbound : 2 * t + 1 + q ≤ n - 1) :
    ∀ j : ℕ, (hj : j < (q + 1) / 2) →
      pathMuAux d (t + 1 + j) =
        pathMuAux d (t + 1) * pathNuAux (n := q + 1) (sliceEdgeWeights d (2 * t + 1) q hbound) j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := pathMuAux_shift_odd d t q hbound j (by omega)
    rw [show t + 1 + (j + 1) = (t + 1 + j) + 1 by omega,
      pathMuAux_succ d (by omega), pathNuAux_succ (n := q + 1) _ (by omega), ih]
    simp only [sliceEdgeWeights_apply]
    have h1 : (⟨2 * (t + 1 + j), by omega⟩ : Fin (n - 1)) =
        ⟨2 * t + 1 + (2 * j + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨2 * (t + 1 + j) + 1, by omega⟩ : Fin (n - 1)) =
        ⟨2 * t + 1 + (2 * j + 2), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, mul_assoc]

private lemma norm_pathMu_eq_sqrt_range {n : ℕ} (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (pathMu n d)‖ =
      Real.sqrt (∑ k ∈ Finset.range ((n + 1) / 2), (pathMuAux d k) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_fin]
  exact congrArg Real.sqrt (Fin.sum_univ_eq_sum_range (fun k ↦ pathMuAux d k ^ 2) _)

private lemma norm_pathNu_eq_sqrt_range {n : ℕ} (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (pathNu n d)‖ =
      Real.sqrt (∑ k ∈ Finset.range (n / 2), (pathNuAux d k) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_fin]
  exact congrArg Real.sqrt (Fin.sum_univ_eq_sum_range (fun k ↦ pathNuAux d k ^ 2) _)

private lemma sqrt_mul_add_sqrt_mul_le {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    Real.sqrt u₁ * Real.sqrt v₁ + Real.sqrt u₂ * Real.sqrt v₂ ≤
      Real.sqrt (u₁ + u₂) * Real.sqrt (v₁ + v₂) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have hsq :
      (Real.sqrt (u₁ + u₂) * Real.sqrt (v₁ + v₂)) ^ 2 -
          (Real.sqrt u₁ * Real.sqrt v₁ + Real.sqrt u₂ * Real.sqrt v₂) ^ 2 =
        (Real.sqrt u₁ * Real.sqrt v₂ - Real.sqrt u₂ * Real.sqrt v₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), add_sq, mul_pow, mul_pow,
      Real.sq_sqrt hu₁, Real.sq_sqrt hu₂, Real.sq_sqrt hv₁, Real.sq_sqrt hv₂, sub_sq, mul_pow,
      mul_pow, Real.sq_sqrt hu₁, Real.sq_sqrt hu₂, Real.sq_sqrt hv₁, Real.sq_sqrt hv₂]
    ring
  linarith [sq_nonneg (Real.sqrt u₁ * Real.sqrt v₂ - Real.sqrt u₂ * Real.sqrt v₁)]

private lemma sum_norm_slice_le_of_even {n t : ℕ} (ht0 : 0 < 2 * t) (htn : 2 * t + 1 < n - 1)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    let f₁ := sliceEdgeWeights d 0 (2 * t) (by omega)
    let f₂ := sliceEdgeWeights d (2 * t + 1) (n - 2 - 2 * t) (by omega)
    ‖WithLp.toLp 2 (pathMu (2 * t + 1) f₁)‖ *
          ‖WithLp.toLp 2 (pathNu (2 * t + 1) f₁)‖ / f₁ ⟨0, ht0⟩ +
        ‖WithLp.toLp 2 (pathMu (n - 2 - 2 * t + 1) f₂)‖ *
          ‖WithLp.toLp 2 (pathNu (n - 2 - 2 * t + 1) f₂)‖ / f₂ ⟨0, by omega⟩ ≤
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ := by
  dsimp only
  set q : ℕ := n - 2 - 2 * t
  set f₁ := sliceEdgeWeights d 0 (2 * t) (by omega)
  set f₂ := sliceEdgeWeights d (2 * t + 1) q (by omega)
  have hd0 : 0 < d ⟨0, by omega⟩ := hd _
  have hf1_0 : f₁ ⟨0, ht0⟩ = d ⟨0, by omega⟩ := by simp [f₁]
  have hf2_0 : f₂ ⟨0, by omega⟩ = d ⟨2 * t + 1, by omega⟩ := by simp [f₂]
  have hf2_pos : 0 < f₂ ⟨0, by omega⟩ := by rw [hf2_0]; exact hd _
  have hsplit_len1 : (n + 1) / 2 = (t + 1) + (q + 1) / 2 := by omega
  have hsplit_len2 : n / 2 = t + (q + 2) / 2 := by omega
  let u₁ : ℝ := ∑ k ∈ Finset.range (t + 1), (pathMuAux d k) ^ 2
  let u₂ : ℝ := ∑ j ∈ Finset.range ((q + 1) / 2), (pathMuAux d (t + 1 + j)) ^ 2
  let v₁ : ℝ := ∑ k ∈ Finset.range t, (pathNuAux d k) ^ 2
  let v₂ : ℝ := ∑ j ∈ Finset.range ((q + 2) / 2), (pathNuAux d (t + j)) ^ 2
  have hu₁_nonneg : 0 ≤ u₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu₂_nonneg : 0 ≤ u₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv₁_nonneg : 0 ≤ v₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv₂_nonneg : 0 ≤ v₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hμ_sum : ∑ k ∈ Finset.range ((n + 1) / 2), (pathMuAux d k) ^ 2 = u₁ + u₂ := by
    rw [hsplit_len1, Finset.sum_range_add]
  have hν_sum : ∑ k ∈ Finset.range (n / 2), (pathNuAux d k) ^ 2 = v₁ + v₂ := by
    rw [hsplit_len2, Finset.sum_range_add]
  have hmu1 : ‖WithLp.toLp 2 (pathMu (2 * t + 1) f₁)‖ = Real.sqrt u₁ := by
    rw [norm_pathMu_eq_sqrt_range, show (2 * t + 1 + 1) / 2 = t + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h0 := (pathMuAux_shift_even d 0 (2 * t) (by omega) k (by
      have := Finset.mem_range.mp hk; omega)).symm
    change pathMuAux (n := 2 * t + 1) f₁ k ^ 2 = pathMuAux d k ^ 2
    have hfeq : sliceEdgeWeights d (2 * 0) (2 * t) (by omega) = f₁ := rfl
    rw [hfeq, zero_add, pathMuAux_zero, one_mul] at h0
    rw [h0]
  have hnu1 : ‖WithLp.toLp 2 (pathNu (2 * t + 1) f₁)‖ = Real.sqrt v₁ := by
    rw [norm_pathNu_eq_sqrt_range, show (2 * t + 1) / 2 = t by omega]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h0 := (pathNuAux_shift_even d 0 (2 * t) (by omega) k (by
      have := Finset.mem_range.mp hk; omega)).symm
    change pathNuAux (n := 2 * t + 1) f₁ k ^ 2 = pathNuAux d k ^ 2
    have hfeq : sliceEdgeWeights d (2 * 0) (2 * t) (by omega) = f₁ := rfl
    rw [hfeq, zero_add, pathNuAux_zero, one_mul] at h0
    rw [h0]
  have hμ_t1_pos : 0 < pathMuAux d (t + 1) := pathMuAux_pos hd _
  have hν_t_pos : 0 < pathNuAux d t := pathNuAux_pos hd _
  have hu2_eq : Real.sqrt u₂ =
      pathMuAux d (t + 1) * ‖WithLp.toLp 2 (pathNu (q + 1) f₂)‖ := by
    rw [norm_pathNu_eq_sqrt_range,
      ← Real.sqrt_sq hμ_t1_pos.le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsh := pathMuAux_shift_odd d t q (by omega) j (Finset.mem_range.mp hj)
    have hf2_eq : sliceEdgeWeights d (2 * t + 1) q (by omega) = f₂ := rfl
    rw [hf2_eq] at hsh
    rw [hsh, mul_pow]
  have hv2_eq : Real.sqrt v₂ =
      pathNuAux d t * ‖WithLp.toLp 2 (pathMu (q + 1) f₂)‖ := by
    rw [norm_pathMu_eq_sqrt_range,
      ← Real.sqrt_sq hν_t_pos.le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsh := pathNuAux_shift_odd d t q (by omega) j (Finset.mem_range.mp hj)
    have hf2_eq : sliceEdgeWeights d (2 * t + 1) q (by omega) = f₂ := rfl
    rw [hf2_eq] at hsh
    rw [hsh, mul_pow]
  have hcancel : pathMuAux d (t + 1) * pathNuAux d t * f₂ ⟨0, by omega⟩ = d ⟨0, by omega⟩ := by
    rw [hf2_0]
    exact pathMu_succ_mul_pathNu_mul_d_odd (fun i ↦ (hd i).ne') ⟨t, by omega⟩ (by omega)
  have hterm2 :
      ‖WithLp.toLp 2 (pathMu (q + 1) f₂)‖ * ‖WithLp.toLp 2 (pathNu (q + 1) f₂)‖ /
          f₂ ⟨0, by omega⟩ =
        Real.sqrt u₂ * Real.sqrt v₂ / d ⟨0, by omega⟩ := by
    rw [hu2_eq, hv2_eq, ← hcancel]
    field_simp [hμ_t1_pos.ne', hν_t_pos.ne', hf2_pos.ne']
  rw [hf1_0, hmu1, hnu1, hterm2, norm_pathMu_eq_sqrt_range, norm_pathNu_eq_sqrt_range,
    hμ_sum, hν_sum, ← add_div]
  exact div_le_div_of_nonneg_right
    (sqrt_mul_add_sqrt_mul_le hu₁_nonneg hu₂_nonneg hv₁_nonneg hv₂_nonneg) hd0.le

private lemma sum_norm_slice_le_of_odd {n t : ℕ} (htn : 2 * t + 1 + 1 < n - 1)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    let f₁ := sliceEdgeWeights d 0 (2 * t + 1) (by omega)
    let f₂ := sliceEdgeWeights d (2 * t + 1 + 1) (n - 2 - (2 * t + 1)) (by omega)
    ‖WithLp.toLp 2 (pathMu (2 * t + 1 + 1) f₁)‖ *
          ‖WithLp.toLp 2 (pathNu (2 * t + 1 + 1) f₁)‖ / f₁ ⟨0, by omega⟩ +
        ‖WithLp.toLp 2 (pathMu (n - 2 - (2 * t + 1) + 1) f₂)‖ *
          ‖WithLp.toLp 2 (pathNu (n - 2 - (2 * t + 1) + 1) f₂)‖ / f₂ ⟨0, by omega⟩ ≤
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ := by
  dsimp only
  set q : ℕ := n - 2 - (2 * t + 1)
  set f₁ := sliceEdgeWeights d 0 (2 * t + 1) (by omega)
  set f₂ := sliceEdgeWeights d (2 * t + 1 + 1) q (by omega)
  have hd0 : 0 < d ⟨0, by omega⟩ := hd _
  have hf1_0 : f₁ ⟨0, by omega⟩ = d ⟨0, by omega⟩ := by simp [f₁]
  have hf2_0 : f₂ ⟨0, by omega⟩ = d ⟨2 * t + 1 + 1, by omega⟩ := by simp [f₂]
  have hf2_pos : 0 < f₂ ⟨0, by omega⟩ := by rw [hf2_0]; exact hd _
  have hsplit_len1 : (n + 1) / 2 = (t + 1) + (q + 2) / 2 := by omega
  have hsplit_len2 : n / 2 = (t + 1) + (q + 1) / 2 := by omega
  let u₁ : ℝ := ∑ k ∈ Finset.range (t + 1), (pathMuAux d k) ^ 2
  let u₂ : ℝ := ∑ j ∈ Finset.range ((q + 2) / 2), (pathMuAux d (t + 1 + j)) ^ 2
  let v₁ : ℝ := ∑ k ∈ Finset.range (t + 1), (pathNuAux d k) ^ 2
  let v₂ : ℝ := ∑ j ∈ Finset.range ((q + 1) / 2), (pathNuAux d (t + 1 + j)) ^ 2
  have hu₁_nonneg : 0 ≤ u₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu₂_nonneg : 0 ≤ u₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv₁_nonneg : 0 ≤ v₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv₂_nonneg : 0 ≤ v₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hμ_sum : ∑ k ∈ Finset.range ((n + 1) / 2), (pathMuAux d k) ^ 2 = u₁ + u₂ := by
    rw [hsplit_len1, Finset.sum_range_add]
  have hν_sum : ∑ k ∈ Finset.range (n / 2), (pathNuAux d k) ^ 2 = v₁ + v₂ := by
    rw [hsplit_len2, Finset.sum_range_add]
  have hmu1 : ‖WithLp.toLp 2 (pathMu (2 * t + 1 + 1) f₁)‖ = Real.sqrt u₁ := by
    rw [norm_pathMu_eq_sqrt_range, show (2 * t + 1 + 1 + 1) / 2 = t + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h0 := (pathMuAux_shift_even d 0 (2 * t + 1) (by omega) k (by
      have := Finset.mem_range.mp hk; omega)).symm
    change pathMuAux (n := 2 * t + 1 + 1) f₁ k ^ 2 = pathMuAux d k ^ 2
    have hfeq : sliceEdgeWeights d (2 * 0) (2 * t + 1) (by omega) = f₁ := rfl
    rw [hfeq, zero_add, pathMuAux_zero, one_mul] at h0
    rw [h0]
  have hnu1 : ‖WithLp.toLp 2 (pathNu (2 * t + 1 + 1) f₁)‖ = Real.sqrt v₁ := by
    rw [norm_pathNu_eq_sqrt_range, show (2 * t + 1 + 1) / 2 = t + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h0 := (pathNuAux_shift_even d 0 (2 * t + 1) (by omega) k (by
      have := Finset.mem_range.mp hk; omega)).symm
    change pathNuAux (n := 2 * t + 1 + 1) f₁ k ^ 2 = pathNuAux d k ^ 2
    have hfeq : sliceEdgeWeights d (2 * 0) (2 * t + 1) (by omega) = f₁ := rfl
    rw [hfeq, zero_add, pathNuAux_zero, one_mul] at h0
    rw [h0]
  have hμ_t1_pos : 0 < pathMuAux d (t + 1) := pathMuAux_pos hd _
  have hν_t1_pos : 0 < pathNuAux d (t + 1) := pathNuAux_pos hd _
  have hu2_eq : Real.sqrt u₂ =
      pathMuAux d (t + 1) * ‖WithLp.toLp 2 (pathMu (q + 1) f₂)‖ := by
    rw [norm_pathMu_eq_sqrt_range,
      ← Real.sqrt_sq hμ_t1_pos.le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsh := pathMuAux_shift_even d (t + 1) q (by omega) j (Finset.mem_range.mp hj)
    have hf2_eq : sliceEdgeWeights d (2 * (t + 1)) q (by omega) = f₂ := by
      ext i; simp only [sliceEdgeWeights_apply]; congr 1
    rw [hf2_eq] at hsh
    rw [hsh, mul_pow]
  have hv2_eq : Real.sqrt v₂ =
      pathNuAux d (t + 1) * ‖WithLp.toLp 2 (pathNu (q + 1) f₂)‖ := by
    rw [norm_pathNu_eq_sqrt_range,
      ← Real.sqrt_sq hν_t1_pos.le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsh := pathNuAux_shift_even d (t + 1) q (by omega) j (Finset.mem_range.mp hj)
    have hf2_eq : sliceEdgeWeights d (2 * (t + 1)) q (by omega) = f₂ := by
      ext i; simp only [sliceEdgeWeights_apply]; congr 1
    rw [hf2_eq] at hsh
    rw [hsh, mul_pow]
  have hcancel :
      pathMuAux d (t + 1) * pathNuAux d (t + 1) * f₂ ⟨0, by omega⟩ = d ⟨0, by omega⟩ := by
    rw [hf2_0]
    have h2 := pathMu_mul_pathNu_mul_d_even (fun i ↦ (hd i).ne') (⟨t + 1, by omega⟩ : Fin (n / 2))
    simpa only [pathMu_def, pathNu_def, show 2 * (t + 1) = 2 * t + 1 + 1 by omega] using h2
  have hterm2 :
      ‖WithLp.toLp 2 (pathMu (q + 1) f₂)‖ * ‖WithLp.toLp 2 (pathNu (q + 1) f₂)‖ /
          f₂ ⟨0, by omega⟩ =
        Real.sqrt u₂ * Real.sqrt v₂ / d ⟨0, by omega⟩ := by
    rw [hu2_eq, hv2_eq, ← hcancel]
    field_simp [hμ_t1_pos.ne', hν_t1_pos.ne', hf2_pos.ne']
  rw [hf1_0, hmu1, hnu1, hterm2, norm_pathMu_eq_sqrt_range, norm_pathNu_eq_sqrt_range,
    hμ_sum, hν_sum, ← add_div]
  exact div_le_div_of_nonneg_right
    (sqrt_mul_add_sqrt_mul_le hu₁_nonneg hu₂_nonneg hv₁_nonneg hv₂_nonneg) hd0.le

/-- **Splitting inequality** across an omitted interior edge `p` (`0 < p` and `p + 1 < n - 1`):
splitting the path into `f₁ = sliceEdgeWeights d 0 p _` (`p + 1` vertices) and
`f₂ = sliceEdgeWeights d (p + 1) (n - 2 - p) _` (`n - 1 - p` vertices) never increases the
`‖μ‖ * ‖ν‖ / d₀` functional. -/
theorem sum_norm_pathMu_mul_norm_pathNu_div_slice_le {n p : ℕ} (hp0 : 0 < p) (hpn : p + 1 < n - 1)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    let f₁ := sliceEdgeWeights d 0 p (by omega)
    let f₂ := sliceEdgeWeights d (p + 1) (n - 2 - p) (by omega)
    ‖WithLp.toLp 2 (pathMu (p + 1) f₁)‖ * ‖WithLp.toLp 2 (pathNu (p + 1) f₁)‖ / f₁ ⟨0, hp0⟩ +
      ‖WithLp.toLp 2 (pathMu (n - 2 - p + 1) f₂)‖ *
        ‖WithLp.toLp 2 (pathNu (n - 2 - p + 1) f₂)‖ / f₂ ⟨0, by omega⟩ ≤
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ := by
  rcases Nat.even_or_odd p with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hp_eq : p = 2 * t := by omega
    subst hp_eq
    exact sum_norm_slice_le_of_even hp0 hpn hd
  · have hp_eq : p = 2 * t + 1 := by omega
    subst hp_eq
    exact sum_norm_slice_le_of_odd hpn hd

end SplittingInequality

end Papers.arxiv_2409_04146
