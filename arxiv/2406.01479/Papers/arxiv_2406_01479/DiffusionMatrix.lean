module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Papers.arxiv_2406_01479.DiffusionStencil

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Fourth-Order Differential Matrix $\mathbf{D}$, Mass Matrix $\mathbf{M}$, and Solvability

Formalization of polynomial exactness and sharpness for the 5-point fourth-order Laplacian stencil,
together with the global 1D/2D periodic differential matrix $\mathbf{D}$ and diagonal cell-area
mass matrix $\mathbf{M}$, establishing symmetry, negative semidefiniteness, zero column sums,
constant kernel, unconditional symmetric positive definiteness of
$\mathbf{I} - \theta\Delta t\,\epsilon\,\mathbf{D}$, and unique mass-preserving solvability
(`arXiv:2406.01479v1`, Section 2.1 Eq. `(2.11)`--`(2.12)`, Section 2.2.2 Step 1, Section 2.2.3).

## Main declarations

* `Papers.arxiv_2406_01479.fvLaplacian5Pt_poly_eq`,
  `Papers.arxiv_2406_01479.fvLaplacian5Pt_pow_six_sharp_witness`.
* `Papers.arxiv_2406_01479.periodicNegSecondDeriv4`,
  `Papers.arxiv_2406_01479.periodicDiffMatrix2D`,
  `Papers.arxiv_2406_01479.cellMassMatrix`,
  `Papers.arxiv_2406_01479.posDef_one_sub_smul_periodicDiffMatrix2D`,
  `Papers.arxiv_2406_01479.sum_uniform_mul_eq_of_solve`.

## Source correspondence

* `method.tex` (lines 97--118, 317--345, 511--519):
  * Eq. `\label{eq:scheme_IMEX111}`, Section 2.2.2 Step 1,
    Eq. `\label{eq:scheme_IMEX122_1}`: global differential matrix $\mathbf{D}$, mass matrix
    $\mathbf{M}$, unconditional SPD property, and discrete mass conservation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01479

open Matrix
open scoped BigOperators Kronecker Matrix

section LocalStencilPoly

/-! #### 1.2 Exact Degree-≤5 Polynomial Reproduction & Sharpness Witness -/

/-- **Exact polynomial cell-average Laplacian reproduction**: for `0 < dx`, `0 < dy`, and every
bivariate polynomial `P(x, y) = ∑_{a < 6} ∑_{b < 6} c a b * x ^ a * y ^ b` of coordinate degree
at most 5, `fvLaplacian5Pt dx dy (exactCellAvg dx dy P) i j` recovers the exact cell average
`exactCellAvg dx dy (exactLaplacian2D P) i j` on every cell `(i, j)`. -/
theorem fvLaplacian5Pt_poly_eq {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (c : ℕ → ℕ → ℝ) (i j : ℤ) :
    let P : ℝ × ℝ → ℝ := fun p ↦
      ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6, c a b * p.1 ^ a * p.2 ^ b
    fvLaplacian5Pt dx dy (exactCellAvg dx dy P) i j =
      exactCellAvg dx dy (exactLaplacian2D P) i j := by
  intro P
  have hP_cd : ContDiff ℝ 6 P := ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    (contDiff_const.mul (contDiff_fst.pow a)).mul (contDiff_snd.pow b)
  have hMx : ∀ p : ℝ × ℝ, |iteratedDeriv 6 (fun x ↦ P (x, p.2)) p.1| ≤ 0 := fun p ↦ by
    have hcd1 : ∀ a ∈ Finset.range 6, ContDiff ℝ 6 fun x : ℝ ↦
        ∑ b ∈ Finset.range 6, c a b * x ^ a * p.2 ^ b := fun a _ ↦
      ContDiff.sum fun b _ ↦ (contDiff_const.mul (contDiff_id.pow a)).mul contDiff_const
    have hid : iteratedDeriv 6 (fun x ↦ P (x, p.2)) p.1 = 0 := by
      simp only [P]
      rw [show (fun x : ℝ ↦ ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6, c a b * x ^ a * p.2 ^ b) =
          ∑ a ∈ Finset.range 6, fun x : ℝ ↦ ∑ b ∈ Finset.range 6, c a b * x ^ a * p.2 ^ b by
        ext x; simp, iteratedDeriv_sum (fun a ha ↦ (hcd1 a ha).contDiffAt)]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [show (fun x : ℝ ↦ ∑ b ∈ Finset.range 6, c a b * x ^ a * p.2 ^ b) =
          ∑ b ∈ Finset.range 6, fun x : ℝ ↦ c a b * x ^ a * p.2 ^ b by ext x; simp,
        iteratedDeriv_sum (fun b _ ↦
          ((contDiff_const.mul (contDiff_id.pow a)).mul contDiff_const).contDiffAt)]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [show (fun x : ℝ ↦ c a b * x ^ a * p.2 ^ b) =
          fun x : ℝ ↦ (c a b * p.2 ^ b) * x ^ a by ext x; ring,
        iteratedDeriv_const_mul_field, iteratedDeriv_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp ha)]; simp
    rw [hid, abs_zero]
  have hMy : ∀ p : ℝ × ℝ, |iteratedDeriv 6 (fun y ↦ P (p.1, y)) p.2| ≤ 0 := fun p ↦ by
    have hcd2 : ∀ a ∈ Finset.range 6, ContDiff ℝ 6 fun y : ℝ ↦
        ∑ b ∈ Finset.range 6, c a b * p.1 ^ a * y ^ b := fun a _ ↦
      ContDiff.sum fun b _ ↦ contDiff_const.mul (contDiff_id.pow b)
    have hid : iteratedDeriv 6 (fun y ↦ P (p.1, y)) p.2 = 0 := by
      simp only [P]
      rw [show (fun y : ℝ ↦ ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6, c a b * p.1 ^ a * y ^ b) =
          ∑ a ∈ Finset.range 6, fun y : ℝ ↦ ∑ b ∈ Finset.range 6, c a b * p.1 ^ a * y ^ b by
        ext y; simp, iteratedDeriv_sum (fun a ha ↦ (hcd2 a ha).contDiffAt)]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [show (fun y : ℝ ↦ ∑ b ∈ Finset.range 6, c a b * p.1 ^ a * y ^ b) =
          ∑ b ∈ Finset.range 6, fun y : ℝ ↦ c a b * p.1 ^ a * y ^ b by ext y; simp,
        iteratedDeriv_sum (fun b _ ↦ (contDiff_const.mul (contDiff_id.pow b)).contDiffAt)]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hb)]; simp
    rw [hid, abs_zero]
  have hle := abs_fvLaplacian5Pt_sub_exactCellAvg_le hP_cd hdx hdy hMx hMy i j
  norm_num at hle
  exact sub_eq_zero.mp hle

/-- Sharpness witness for `abs_fvLaplacian5Pt_sub_exactCellAvg_le`: on $u(x, y) = x^6 / 720$,
the error at $(0, 0)$ attains the exact constant $(1 / 90)\,\Delta x^4$. -/
theorem fvLaplacian5Pt_pow_six_sharp_witness {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 6 / 720
    |fvLaplacian5Pt dx dy (exactCellAvg dx dy u) 0 0 -
        exactCellAvg dx dy (exactLaplacian2D u) 0 0| = (1 / 90 : ℝ) * dx ^ 4 := by
  intro u
  have hcell : ∀ p q : ℤ,
      exactCellAvg dx dy u p q = (((p : ℝ) + 1) ^ 7 - (p : ℝ) ^ 7) / 5040 * dx ^ 6 := fun p q ↦ by
    rw [exactCellAvg_def]
    have hinner : ∀ x : ℝ, (∫ _y in ((q : ℝ) * dy)..(((q : ℝ) + 1) * dy), u (x, _y)) =
        dy * (x ^ 6 / 720) := fun x ↦ by
      simp only [u, intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hinner, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (((hasDerivAt_pow 7 x).div_const 7).congr_deriv (by ring)))
        ((continuous_pow 6).intervalIntegrable _ _)]
    norm_num; field_simp [hdx.ne', hdy.ne']; ring
  have hlap : exactCellAvg dx dy (exactLaplacian2D u) 0 0 = (1 / 120 : ℝ) * dx ^ 4 := by
    have hex : ∀ p : ℝ × ℝ, exactLaplacian2D u p = p.1 ^ 4 / 24 := fun p ↦ by
      rw [exactLaplacian2D_def]
      have hx : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 6 / 720) p.1 = p.1 ^ 4 / 24 := by
        rw [show (fun x : ℝ ↦ x ^ 6 / 720) = fun x ↦ (720 : ℝ)⁻¹ * x ^ 6 by ext x; ring,
          iteratedDeriv_const_mul_field, iteratedDeriv_pow]
        norm_num [Nat.descFactorial]; ring
      have hy : iteratedDeriv 2 (fun _y : ℝ ↦ p.1 ^ 6 / 720) p.2 = 0 := by
        rw [iteratedDeriv_const]; simp
      rw [hx, hy, add_zero]
    rw [exactCellAvg_def]
    simp_rw [hex, intervalIntegral.integral_const, smul_eq_mul, Int.cast_zero, zero_mul, zero_add,
      one_mul, sub_zero, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (((hasDerivAt_pow 5 x).div_const 5).congr_deriv (by ring)))
        ((continuous_pow 4).intervalIntegrable _ _)]
    norm_num; field_simp [hdx.ne', hdy.ne']; ring
  rw [fvLaplacian5Pt_def]
  simp only [hcell, fivePointSecondDeriv_def, Int.cast_sub, Int.cast_add, Int.cast_zero,
    Int.cast_ofNat, Int.cast_one]
  rw [hlap]
  have heq :
      ((-(1 / 12) * (((0 - 2 + 1 : ℝ) ^ 7 - (0 - 2 : ℝ) ^ 7) / 5040 * dx ^ 6) +
          4 / 3 * (((0 - 1 + 1 : ℝ) ^ 7 - (0 - 1 : ℝ) ^ 7) / 5040 * dx ^ 6) -
          5 / 2 * (((0 + 1 : ℝ) ^ 7 - (0 : ℝ) ^ 7) / 5040 * dx ^ 6) +
          4 / 3 * (((0 + 1 + 1 : ℝ) ^ 7 - (0 + 1 : ℝ) ^ 7) / 5040 * dx ^ 6) -
          1 / 12 * (((0 + 2 + 1 : ℝ) ^ 7 - (0 + 2 : ℝ) ^ 7) / 5040 * dx ^ 6)) / dx ^ 2 +
        (-(1 / 12) * (((0 + 1 : ℝ) ^ 7 - (0 : ℝ) ^ 7) / 5040 * dx ^ 6) +
          4 / 3 * (((0 + 1 : ℝ) ^ 7 - (0 : ℝ) ^ 7) / 5040 * dx ^ 6) -
          5 / 2 * (((0 + 1 : ℝ) ^ 7 - (0 : ℝ) ^ 7) / 5040 * dx ^ 6) +
          4 / 3 * (((0 + 1 : ℝ) ^ 7 - (0 : ℝ) ^ 7) / 5040 * dx ^ 6) -
          1 / 12 * (((0 + 1 : ℝ) ^ 7 - (0 : ℝ) ^ 7) / 5040 * dx ^ 6)) / dy ^ 2) -
        1 / 120 * dx ^ 4 = -(1 / 90 : ℝ) * dx ^ 4 := by
    field_simp [hdx.ne']; ring
  rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 90),
    abs_of_pos (pow_pos hdx 4)]

end LocalStencilPoly

section GlobalPeriodicDiff

/-- One-dimensional fourth-order periodic negative second-derivative matrix on `ZMod N`:
`periodicNegSecondDeriv4 N = L_N + (1 / 12) • (L_N * L_N)` for `L_N = periodicLaplacian N`. -/
noncomputable def periodicNegSecondDeriv4 (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  periodicLaplacian N + (1 / 12 : ℝ) • (periodicLaplacian N * periodicLaplacian N)

theorem periodicNegSecondDeriv4_def (N : ℕ) [NeZero N] :
    periodicNegSecondDeriv4 N =
      periodicLaplacian N + (1 / 12 : ℝ) • (periodicLaplacian N * periodicLaplacian N) := rfl

/-- Exact 5-point fourth-order stencil action of `-periodicNegSecondDeriv4 N`. -/
theorem neg_periodicNegSecondDeriv4_mulVec (N : ℕ) [NeZero N] (v : ZMod N → ℝ) (i : ZMod N) :
    -((periodicNegSecondDeriv4 N *ᵥ v) i) =
      -(1 / 12 : ℝ) * v (i - 2) + (4 / 3 : ℝ) * v (i - 1) - (5 / 2 : ℝ) * v i +
        (4 / 3 : ℝ) * v (i + 1) - (1 / 12 : ℝ) * v (i + 2) := by
  rw [periodicNegSecondDeriv4_def, add_mulVec, smul_mulVec, ← mulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicLaplacian_mulVec]
  rw [show i + 1 + 1 = i + 2 by ring, show i - 1 - 1 = i - 2 by ring, add_sub_cancel_right,
    sub_add_cancel]; ring

theorem isSymm_periodicNegSecondDeriv4 (N : ℕ) [NeZero N] :
    (periodicNegSecondDeriv4 N).IsSymm := by
  rw [IsSymm, periodicNegSecondDeriv4_def, transpose_add, transpose_smul, transpose_mul,
    (isSymm_periodicLaplacian N).eq]

theorem posSemidef_periodicNegSecondDeriv4 (N : ℕ) [NeZero N] :
    (periodicNegSecondDeriv4 N).PosSemidef := by
  rw [periodicNegSecondDeriv4_def]
  have hL2 : (periodicLaplacian N * periodicLaplacian N).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (periodicLaplacian N)
    simpa only [conjTranspose_eq_transpose_of_trivial, (isSymm_periodicLaplacian N).eq] using h
  exact (posSemidef_periodicLaplacian N).add (hL2.smul (by norm_num))

theorem dotProduct_periodicNegSecondDeriv4_mulVec (N : ℕ) [NeZero N] (v : ZMod N → ℝ) :
    dotProduct v (periodicNegSecondDeriv4 N *ᵥ v) =
      dotProduct v (periodicLaplacian N *ᵥ v) +
        (1 / 12 : ℝ) * dotProduct (periodicLaplacian N *ᵥ v) (periodicLaplacian N *ᵥ v) := by
  rw [periodicNegSecondDeriv4_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec]
  congr 2
  calc dotProduct v (periodicLaplacian N *ᵥ (periodicLaplacian N *ᵥ v))
      = dotProduct (periodicLaplacian N *ᵥ v) (periodicLaplacian N *ᵥ v) := by
        rw [dotProduct_mulVec]
        nth_rw 1 [← (isSymm_periodicLaplacian N).eq]
        rw [vecMul_transpose]

private lemma eq_const_of_dotProduct_periodicNegSecondDeriv4_eq_zero (N : ℕ) [NeZero N]
    {v : ZMod N → ℝ} (hq : dotProduct v (periodicNegSecondDeriv4 N *ᵥ v) = 0) :
    ∀ i j : ZMod N, v i = v j := by
  rw [dotProduct_periodicNegSecondDeriv4_mulVec] at hq
  have h1 : 0 ≤ dotProduct v (periodicLaplacian N *ᵥ v) := by
    simpa only [star_trivial] using (posSemidef_periodicLaplacian N).dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ dotProduct (periodicLaplacian N *ᵥ v) (periodicLaplacian N *ᵥ v) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hL0 : dotProduct v (periodicLaplacian N *ᵥ v) = 0 := by linarith
  have henergy : ∑ i : ZMod N, (v (i + 1) - v i) ^ 2 = 0 := by
    rw [← dotProduct_periodicLaplacian_mulVec, hL0]
  have hstep : ∀ i : ZMod N, v (i + 1) = v i := fun i ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
      henergy i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact (periodicLaplacian_mulVec_eq_zero_iff N v).mp (by
    ext i; rw [periodicLaplacian_mulVec, Pi.zero_apply, hstep i,
      show v (i - 1) = v i from (hstep (i - 1)).symm.trans (by simp)]; ring)

theorem sum_periodicNegSecondDeriv4_mulVec (N : ℕ) [NeZero N] (v : ZMod N → ℝ) :
    ∑ i : ZMod N, (periodicNegSecondDeriv4 N *ᵥ v) i = 0 := by
  rw [periodicNegSecondDeriv4_def, add_mulVec, smul_mulVec, ← mulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_periodicLaplacian_mulVec, mul_zero, add_zero]

@[simp]
theorem periodicNegSecondDeriv4_mulVec_const (N : ℕ) [NeZero N] (c : ℝ) :
    periodicNegSecondDeriv4 N *ᵥ (fun _ ↦ c) = 0 := by
  rw [periodicNegSecondDeriv4_def, add_mulVec, smul_mulVec, ← mulVec_mulVec,
    periodicLaplacian_mulVec_const, mulVec_zero, smul_zero, add_zero]

theorem periodicNegSecondDeriv4_mulVec_eq_zero_iff (N : ℕ) [NeZero N] (v : ZMod N → ℝ) :
    periodicNegSecondDeriv4 N *ᵥ v = 0 ↔ ∀ i j : ZMod N, v i = v j := by
  constructor
  · intro h0
    exact eq_const_of_dotProduct_periodicNegSecondDeriv4_eq_zero N (by rw [h0, dotProduct_zero])
  · intro hconst
    have hL : periodicLaplacian N *ᵥ v = 0 := (periodicLaplacian_mulVec_eq_zero_iff N v).mpr hconst
    rw [periodicNegSecondDeriv4_def, add_mulVec, smul_mulVec, ← mulVec_mulVec, hL, mulVec_zero,
      smul_zero, add_zero]

/-- Two-dimensional fourth-order periodic finite-volume differential matrix `D` on
`ZMod Nx × ZMod Ny` with uniform mesh spacings `dx, dy`. -/
noncomputable def periodicDiffMatrix2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  -((dx ^ 2)⁻¹ • (periodicNegSecondDeriv4 Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) +
    (dy ^ 2)⁻¹ • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicNegSecondDeriv4 Ny))

theorem periodicDiffMatrix2D_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) :
    periodicDiffMatrix2D Nx Ny dx dy =
      -((dx ^ 2)⁻¹ • (periodicNegSecondDeriv4 Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) +
        (dy ^ 2)⁻¹ • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicNegSecondDeriv4 Ny)) := rfl

private lemma kronecker_one_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℝ) (u : α × β → ℝ) (i : α) (j : β) :
    ((A ⊗ₖ (1 : Matrix β β ℝ)) *ᵥ u) (i, j) = (A *ᵥ (fun i' ↦ u (i', j))) i := by
  change ∑ p : α × β, (A ⊗ₖ (1 : Matrix β β ℝ)) (i, j) p * u p = ∑ i' : α, A i i' * u (i', j)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.one_apply]

private lemma one_kronecker_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : Matrix β β ℝ) (u : α × β → ℝ) (i : α) (j : β) :
    (((1 : Matrix α α ℝ) ⊗ₖ B) *ᵥ u) (i, j) = (B *ᵥ (fun j' ↦ u (i, j'))) j := by
  change ∑ p : α × β, ((1 : Matrix α α ℝ) ⊗ₖ B) (i, j) p * u p = ∑ j' : β, B j j' * u (i, j')
  rw [Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-- Exact 5-point fourth-order finite-volume stencil action of `periodicDiffMatrix2D`. -/
theorem periodicDiffMatrix2D_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ)
    (U : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (periodicDiffMatrix2D Nx Ny dx dy *ᵥ U) (i, j) =
      fivePointSecondDeriv dx
          (U (i - 2, j)) (U (i - 1, j)) (U (i, j)) (U (i + 1, j)) (U (i + 2, j)) +
        fivePointSecondDeriv dy
          (U (i, j - 2)) (U (i, j - 1)) (U (i, j)) (U (i, j + 1)) (U (i, j + 2)) := by
  rw [periodicDiffMatrix2D_def, neg_mulVec, add_mulVec, smul_mulVec, smul_mulVec]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kronecker_one_mulVec,
    one_kronecker_mulVec, neg_add, ← mul_neg, neg_periodicNegSecondDeriv4_mulVec,
    fivePointSecondDeriv_def]; ring

theorem isSymm_periodicDiffMatrix2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) :
    (periodicDiffMatrix2D Nx Ny dx dy).IsSymm := by
  rw [IsSymm, periodicDiffMatrix2D_def, transpose_neg, transpose_add, transpose_smul,
    transpose_smul]
  simp only [← kroneckerMap_transpose, transpose_one,
    (isSymm_periodicNegSecondDeriv4 Nx).eq, (isSymm_periodicNegSecondDeriv4 Ny).eq]

private lemma posSemidef_kronecker_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) : ((A ⊗ₖ B)ᵀ * (A ⊗ₖ B)).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (A ⊗ₖ B)

theorem posSemidef_neg_periodicDiffMatrix2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) :
    (-periodicDiffMatrix2D Nx Ny dx dy).PosSemidef := by
  have h1x : (periodicLaplacian Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)).PosSemidef := by
    have heq : (periodicDiffMatrix Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ))ᵀ *
          (periodicDiffMatrix Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) =
        periodicLaplacian Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) := by
      rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, mul_one,
        ← periodicLaplacian_def]
    rw [← heq]; exact posSemidef_kronecker_self _ _
  have h2x : ((periodicLaplacian Nx * periodicLaplacian Nx) ⊗ₖ
      (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)).PosSemidef := by
    have heq : (periodicLaplacian Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ))ᵀ *
          (periodicLaplacian Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) =
        (periodicLaplacian Nx * periodicLaplacian Nx) ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) := by
      rw [← kroneckerMap_transpose, transpose_one, (isSymm_periodicLaplacian Nx).eq,
        ← mul_kronecker_mul, mul_one]
    rw [← heq]; exact posSemidef_kronecker_self _ _
  have h1y : ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicLaplacian Ny).PosSemidef := by
    have heq : ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicDiffMatrix Ny)ᵀ *
          ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicDiffMatrix Ny) =
        (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicLaplacian Ny := by
      rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, mul_one,
        ← periodicLaplacian_def]
    rw [← heq]; exact posSemidef_kronecker_self _ _
  have h2y : ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
      (periodicLaplacian Ny * periodicLaplacian Ny)).PosSemidef := by
    have heq : ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicLaplacian Ny)ᵀ *
          ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicLaplacian Ny) =
        (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ (periodicLaplacian Ny * periodicLaplacian Ny) := by
      rw [← kroneckerMap_transpose, transpose_one, (isSymm_periodicLaplacian Ny).eq,
        ← mul_kronecker_mul, mul_one]
    rw [← heq]; exact posSemidef_kronecker_self _ _
  rw [periodicDiffMatrix2D_def, neg_neg, periodicNegSecondDeriv4_def, periodicNegSecondDeriv4_def,
    add_kronecker, smul_kronecker, kronecker_add, kronecker_smul]
  exact ((h1x.add (h2x.smul (by norm_num))).smul (by positivity)).add
    ((h1y.add (h2y.smul (by norm_num))).smul (by positivity))

theorem sum_periodicDiffMatrix2D_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ)
    (U : ZMod Nx × ZMod Ny → ℝ) :
    ∑ p : ZMod Nx × ZMod Ny, (periodicDiffMatrix2D Nx Ny dx dy *ᵥ U) p = 0 := by
  rw [periodicDiffMatrix2D_def, neg_mulVec, add_mulVec, smul_mulVec, smul_mulVec]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hx : ∑ i : ZMod Nx, ∑ j : ZMod Ny,
      ((periodicNegSecondDeriv4 Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) *ᵥ U) (i, j) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [kronecker_one_mulVec, sum_periodicNegSecondDeriv4_mulVec]
  have hy : ∑ i : ZMod Nx, ∑ j : ZMod Ny,
      (((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ periodicNegSecondDeriv4 Ny) *ᵥ U) (i, j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [one_kronecker_mulVec, sum_periodicNegSecondDeriv4_mulVec]
  rw [hx, hy]; ring

@[simp]
theorem periodicDiffMatrix2D_mulVec_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy c : ℝ) :
    periodicDiffMatrix2D Nx Ny dx dy *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩; rw [periodicDiffMatrix2D_mulVec, Pi.zero_apply]; simp

theorem periodicDiffMatrix2D_mulVec_eq_zero_iff (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (U : ZMod Nx × ZMod Ny → ℝ) :
    periodicDiffMatrix2D Nx Ny dx dy *ᵥ U = 0 ↔ ∀ p q : ZMod Nx × ZMod Ny, U p = U q := by
  constructor
  · intro h0
    have hneg : dotProduct U ((-periodicDiffMatrix2D Nx Ny dx dy) *ᵥ U) = 0 := by
      rw [neg_mulVec, h0, neg_zero, dotProduct_zero]
    rw [periodicDiffMatrix2D_def, neg_neg, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hneg
    have hpx : dotProduct U ((periodicNegSecondDeriv4 Nx ⊗ₖ
        (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) *ᵥ U) =
        ∑ j : ZMod Ny, dotProduct (fun i ↦ U (i, j))
          (periodicNegSecondDeriv4 Nx *ᵥ fun i ↦ U (i, j)) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [kronecker_one_mulVec]
    have hpy : dotProduct U (((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
        periodicNegSecondDeriv4 Ny) *ᵥ U) =
        ∑ i : ZMod Nx, dotProduct (fun j ↦ U (i, j))
          (periodicNegSecondDeriv4 Ny *ᵥ fun j ↦ U (i, j)) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_kronecker_mulVec]
    have hx_nn : 0 ≤ dotProduct U ((periodicNegSecondDeriv4 Nx ⊗ₖ
        (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) *ᵥ U) := by
      rw [hpx]; exact Finset.sum_nonneg fun j _ ↦ by
        simpa only [star_trivial] using
          (posSemidef_periodicNegSecondDeriv4 Nx).dotProduct_mulVec_nonneg (fun i ↦ U (i, j))
    have hy_nn : 0 ≤ dotProduct U (((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
        periodicNegSecondDeriv4 Ny) *ᵥ U) := by
      rw [hpy]; exact Finset.sum_nonneg fun i _ ↦ by
        simpa only [star_trivial] using
          (posSemidef_periodicNegSecondDeriv4 Ny).dotProduct_mulVec_nonneg (fun j ↦ U (i, j))
    have hdx_pos : (0 : ℝ) < (dx ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hdx)
    have hdy_pos : (0 : ℝ) < (dy ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hdy)
    have hx0 : dotProduct U ((periodicNegSecondDeriv4 Nx ⊗ₖ
        (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) *ᵥ U) = 0 := by nlinarith
    have hy0 : dotProduct U (((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
        periodicNegSecondDeriv4 Ny) *ᵥ U) = 0 := by nlinarith
    rw [hpx] at hx0; rw [hpy] at hy0
    have hconstX : ∀ j : ZMod Ny, ∀ i₁ i₂ : ZMod Nx, U (i₁, j) = U (i₂, j) := fun j ↦
      eq_const_of_dotProduct_periodicNegSecondDeriv4_eq_zero Nx <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
          simpa only [star_trivial] using
            (posSemidef_periodicNegSecondDeriv4 Nx).dotProduct_mulVec_nonneg (fun i ↦ U (i, k))).mp
          hx0 j (Finset.mem_univ j)
    have hconstY : ∀ i : ZMod Nx, ∀ j₁ j₂ : ZMod Ny, U (i, j₁) = U (i, j₂) := fun i ↦
      eq_const_of_dotProduct_periodicNegSecondDeriv4_eq_zero Ny <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
          simpa only [star_trivial] using
            (posSemidef_periodicNegSecondDeriv4 Ny).dotProduct_mulVec_nonneg (fun j ↦ U (k, j))).mp
          hy0 i (Finset.mem_univ i)
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    exact (hconstX j₁ i₁ i₂).trans (hconstY i₂ j₁ j₂)
  · intro hconst
    ext ⟨i, j⟩
    rw [periodicDiffMatrix2D_mulVec, Pi.zero_apply, fivePointSecondDeriv_def,
      fivePointSecondDeriv_def,
      hconst (i - 2, j) (i, j), hconst (i - 1, j) (i, j), hconst (i + 1, j) (i, j),
      hconst (i + 2, j) (i, j), hconst (i, j - 2) (i, j), hconst (i, j - 1) (i, j),
      hconst (i, j + 1) (i, j), hconst (i, j + 2) (i, j)]
    ring

/-- Diagonal finite-volume cell-area mass matrix `M = diag(area)`. -/
def cellMassMatrix {α : Type*} [DecidableEq α] (area : α → ℝ) : Matrix α α ℝ :=
  diagonal area

theorem cellMassMatrix_def {α : Type*} [DecidableEq α] (area : α → ℝ) :
    cellMassMatrix area = diagonal area := rfl

@[simp, grind =]
theorem cellMassMatrix_apply {α : Type*} [DecidableEq α] (area : α → ℝ) (p q : α) :
    cellMassMatrix area p q = if p = q then area p else 0 :=
  diagonal_apply area p q

@[simp, grind =]
theorem cellMassMatrix_mulVec {α : Type*} [Fintype α] [DecidableEq α] (area u : α → ℝ) (p : α) :
    (cellMassMatrix area *ᵥ u) p = area p * u p :=
  mulVec_diagonal area u p

/-- **Unconditional SPD property** of the implicit Euler/IMEX diffusion matrix
`I - (θ * dt * ε) • D`: for ANY `0 ≤ θ`, `0 ≤ dt`, `0 ≤ ε`, and all mesh sizes `dx, dy`,
`(1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy).PosDef`. -/
theorem posDef_one_sub_smul_periodicDiffMatrix2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) {θ dt ε : ℝ} (hθ : 0 ≤ θ) (hdt : 0 ≤ dt) (hε : 0 ≤ ε) :
    (1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy).PosDef := by
  have heq : (1 : Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ) -
        (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy =
      1 + (θ * dt * ε) • (-periodicDiffMatrix2D Nx Ny dx dy) := by
    rw [smul_neg, sub_eq_add_neg]
  rw [heq]
  exact PosDef.one.add_posSemidef
    ((posSemidef_neg_periodicDiffMatrix2D Nx Ny dx dy).smul (by positivity))

theorem isUnit_cellMassMatrix_mul_one_sub_smul_periodicDiffMatrix2D
    (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) {θ dt ε : ℝ}
    (hθ : 0 ≤ θ) (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    {area : ZMod Nx × ZMod Ny → ℝ} (harea : ∀ p, 0 < area p) :
    IsUnit (cellMassMatrix area *
      (1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) := by
  have hM : (cellMassMatrix area).PosDef := posDef_diagonal_iff.mpr harea
  exact hM.isUnit.mul (posDef_one_sub_smul_periodicDiffMatrix2D Nx Ny dx dy hθ hdt hε).isUnit

/-- **Unique solvability** for the implicit diffusion step `M * (I - (θ * dt * ε) • D) *ᵥ U = rhs`.
-/
theorem existsUnique_cellMassMatrix_mul_one_sub_smul_periodicDiffMatrix2D_mulVec
    (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) {θ dt ε : ℝ}
    (hθ : 0 ≤ θ) (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    {area : ZMod Nx × ZMod Ny → ℝ} (harea : ∀ p, 0 < area p)
    (rhs : ZMod Nx × ZMod Ny → ℝ) :
    ∃! U : ZMod Nx × ZMod Ny → ℝ,
      (cellMassMatrix area *
        (1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U = rhs := by
  have hU := isUnit_cellMassMatrix_mul_one_sub_smul_periodicDiffMatrix2D Nx Ny dx dy hθ hdt hε harea
  let u := hU.unit
  have hu : (u : Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ) =
      cellMassMatrix area * (1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy) := hU.unit_spec
  refine ⟨(u⁻¹ : (Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ)ˣ).val *ᵥ rhs,
      ?_, fun V hV ↦ ?_⟩
  · dsimp only
    rw [mulVec_mulVec, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mulVec]
  · calc V = 1 *ᵥ V := (one_mulVec V).symm
      _ = ((u⁻¹ : (Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ)ˣ).val *
          (u : Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ)) *ᵥ V := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (u⁻¹ : (Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ)ˣ).val *ᵥ
          ((cellMassMatrix area *
            (1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ V) := by
          rw [mulVec_mulVec, hu]
      _ = (u⁻¹ : (Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ)ˣ).val *ᵥ rhs := by rw [hV]

/-- Discrete total mass conservation for any solution `U` on uniform grids `area = fun _ ↦ dx * dy`:
`(M * (1 - (θ * dt * ε) • D)) *ᵥ U = rhs` implies `∑ p, (dx * dy) * U p = ∑ p, rhs p`. -/
theorem sum_uniform_mul_eq_of_solve (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy θ dt ε : ℝ)
    {U rhs : ZMod Nx × ZMod Ny → ℝ}
    (hsolve : (cellMassMatrix (fun _ : ZMod Nx × ZMod Ny ↦ dx * dy) *
        (1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U = rhs) :
    ∑ p : ZMod Nx × ZMod Ny, (dx * dy) * U p = ∑ p : ZMod Nx × ZMod Ny, rhs p := by
  have hsum : ∑ p, ((cellMassMatrix (fun _ ↦ dx * dy) *
      (1 - (θ * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U) p = ∑ p, rhs p := by
    rw [hsolve]
  rw [← mulVec_mulVec] at hsum
  simp only [cellMassMatrix_mulVec, ← Finset.mul_sum, sub_mulVec, one_mulVec, smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    sum_periodicDiffMatrix2D_mulVec, mul_zero, sub_zero] at hsum
  simpa only [← Finset.mul_sum] using hsum

end GlobalPeriodicDiff

end Papers.arxiv_2406_01479
