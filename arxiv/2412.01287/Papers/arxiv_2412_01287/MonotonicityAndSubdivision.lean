module

/- Source paper attribution (adapted work):
Title: Linear minimum-variance approximants for noisy data
Authors: Sergio López-Ureña and Dionisio F. Yáñez
Copyright © 2024–2025 Sergio López-Ureña and Dionisio F. Yáñez (retained under CC BY 4.0)
Source: arXiv:2412.01287 (https://arxiv.org/abs/2412.01287); DOI 10.1016/j.apnum.2025.12.002
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Modifications: AI-generated Lean 4 formalization adapted from the source TeX manuscript.
Disclaimer: Provided without warranties (CC BY 4.0 Section 5); no endorsement is implied. -/

public import Papers.arxiv_2412_01287.Annihilation

/-!
# Order and Subgrid Monotonicity, Constant-Reproduction Lower Bound, and Binary Subdivision

This module formalizes zero-padding and order/subgrid monotonicity of minimum-variance approximants,
the repaired lower bound for constant-reproducing approximants together with a concrete
counterexample to the literal squared-norm exponent in the manuscript, binary subdivision operators
with polynomial reproduction on dyadic and strictly monotone bi-infinite grids, and minimum-variance
optimality of diagonal weighted regression rules from `millorLPR.tex`
(lines 339–387).

## Main declarations

* Zero-padding & monotonicity: `Papers.arxiv_2412_01287.zeroPad`,
  `Papers.arxiv_2412_01287.zeroPad_def`, `Papers.arxiv_2412_01287.zeroPad_apply`,
  `Papers.arxiv_2412_01287.zeroPad_apply_embed`,
  `Papers.arxiv_2412_01287.zeroPad_apply_not_mem_range`,
  `Papers.arxiv_2412_01287.zeroPad_dotProduct`,
  `Papers.arxiv_2412_01287.zeroPad_dotProduct_mulVec`,
  `Papers.arxiv_2412_01287.norm_sq_mulVec_zeroPad`,
  `Papers.arxiv_2412_01287.norm_mulVec_zeroPad`,
  `Papers.arxiv_2412_01287.ReproducesPolyOrder.zeroPad`,
  `Papers.arxiv_2412_01287.ReproducesPoly.zeroPad`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVar_le_of_reproducesPolyOrder`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVar_le_of_reproducesPoly`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVar_le_subgrid`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVarCoeffs_le_subgrid`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVar_le_subgrid_deg`.
* Constant-reproduction lower bound:
  `Papers.arxiv_2412_01287.reproducesPoly_zero_iff_sum_eq_one`,
  `Papers.arxiv_2412_01287.dotProduct_inv_mulVec_ones_pos`,
  `Papers.arxiv_2412_01287.norm_sq_mulVec_ge_of_reproducesPoly_zero`,
  `Papers.arxiv_2412_01287.norm_mulVec_ge_rpow_of_reproducesPoly_zero`,
  `Papers.arxiv_2412_01287.minVarCoeffs_one_eq_smul_inv_mulVec_ones`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_minVarCoeffs_one`,
  `Papers.arxiv_2412_01287.norm_sq_mulVec_minVarCoeffs_one`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVarCoeffs_one`,
  `Papers.arxiv_2412_01287.not_cor_repro_const_literal_exponent`.
* Binary subdivision & diagonal-weight optimality:
  `Papers.arxiv_2412_01287.subdivisionStencil`,
  `Papers.arxiv_2412_01287.subdivisionStencil_def`,
  `Papers.arxiv_2412_01287.subdivisionStencil_apply`,
  `Papers.arxiv_2412_01287.strictMono_subdivisionStencil`,
  `Papers.arxiv_2412_01287.subdivisionOp`, `Papers.arxiv_2412_01287.subdivisionOp_def`,
  `Papers.arxiv_2412_01287.subdivisionOp_apply`,
  `Papers.arxiv_2412_01287.subdivisionOp_apply_two_mul`,
  `Papers.arxiv_2412_01287.subdivisionOp_apply_two_mul_add_one`,
  `Papers.arxiv_2412_01287.subdivisionOp_reproducesPolyOrder`,
  `Papers.arxiv_2412_01287.dyadicGrid`, `Papers.arxiv_2412_01287.dyadicGrid_def`,
  `Papers.arxiv_2412_01287.dyadicGrid_apply`,
  `Papers.arxiv_2412_01287.strictMono_dyadicGrid`,
  `Papers.arxiv_2412_01287.subdivisionOp_dyadicGrid_reproducesPolyOrder`,
  `Papers.arxiv_2412_01287.inv_diagonal_real`, `Papers.arxiv_2412_01287.posDef_inv_diagonal`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_diagonal_inv_of_diagonal_mul_poly`,
  `Papers.arxiv_2412_01287.eq_minVarCoeffs_diagonal_inv_of_diagonal_mul_poly`.

## Source correspondence

`millorLPR.tex` (lines 339–387):
* Theorem 15 (Equation (9), `millorLPR.tex:340-349`):
  `Papers.arxiv_2412_01287.zeroPad`, `Papers.arxiv_2412_01287.ReproducesPolyOrder.zeroPad`,
  `Papers.arxiv_2412_01287.ReproducesPoly.zeroPad`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVar_le_subgrid`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVarCoeffs_le_subgrid`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVar_le_subgrid_deg`.
* Corollary 16 (`millorLPR.tex:351-357`):
  `Papers.arxiv_2412_01287.norm_sq_mulVec_ge_of_reproducesPoly_zero`,
  `Papers.arxiv_2412_01287.norm_mulVec_ge_rpow_of_reproducesPoly_zero`,
  `Papers.arxiv_2412_01287.minVarCoeffs_one_eq_smul_inv_mulVec_ones`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_minVarCoeffs_one`,
  `Papers.arxiv_2412_01287.norm_sq_mulVec_minVarCoeffs_one`,
  `Papers.arxiv_2412_01287.norm_mulVec_minVarCoeffs_one`,
  `Papers.arxiv_2412_01287.not_cor_repro_const_literal_exponent`.
* Binary subdivision schemes (Equation (10), `millorLPR.tex:360-368, 374`):
  `Papers.arxiv_2412_01287.subdivisionStencil`, `Papers.arxiv_2412_01287.subdivisionOp`,
  `Papers.arxiv_2412_01287.subdivisionOp_reproducesPolyOrder`,
  `Papers.arxiv_2412_01287.dyadicGrid`,
  `Papers.arxiv_2412_01287.subdivisionOp_dyadicGrid_reproducesPolyOrder`.
* Optimality of diagonal weighted regression rules (`millorLPR.tex:370-375`):
  `Papers.arxiv_2412_01287.inv_diagonal_real`, `Papers.arxiv_2412_01287.posDef_inv_diagonal`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_diagonal_inv_of_diagonal_mul_poly`,
  `Papers.arxiv_2412_01287.eq_minVarCoeffs_diagonal_inv_of_diagonal_mul_poly`.

## Formalization notes

* In `millorLPR.tex:351-357` (Corollary 16), the variance lower
  bound for `Π_0`-reproducing approximants is stated as
  `‖Ω a‖₂² ≥ (1ᵀ Ωhat⁻¹ 1)^(-1/2)`, whereas the computation in the proof yields
  `‖Ω a‖₂² ≥ (1ᵀ Ωhat⁻¹ 1)⁻¹` (equivalently, `‖Ω a‖₂ ≥ (1ᵀ Ωhat⁻¹ 1)^(-1/2)`). The repaired
  bounds are `Papers.arxiv_2412_01287.norm_sq_mulVec_ge_of_reproducesPoly_zero` and
  `Papers.arxiv_2412_01287.norm_mulVec_ge_rpow_of_reproducesPoly_zero`, and
  `Papers.arxiv_2412_01287.not_cor_repro_const_literal_exponent` exhibits a 4-node witness
  refuting the literal squared-norm exponent `-1/2`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2412_01287

/-! ### Zero-Padding and Order / Subgrid Monotonicity -/

section SubgridAndOrderMonotonicity

/-- Zero-padding of a coefficient vector `a' : Fin N' → ℝ` along an index map
`ι : Fin N' → Fin N` into `Fin N → ℝ`. -/
def zeroPad {N' N : ℕ} (ι : Fin N' → Fin N) (a' : Fin N' → ℝ) : Fin N → ℝ :=
  fun i ↦ ∑ j : Fin N', if ι j = i then a' j else 0

/-- Definitional equation for `Papers.arxiv_2412_01287.zeroPad`. -/
theorem zeroPad_def {N' N : ℕ} (ι : Fin N' → Fin N) (a' : Fin N' → ℝ) :
    zeroPad ι a' = fun i ↦ ∑ j : Fin N', if ι j = i then a' j else 0 := rfl

/-- Entrywise formula for `Papers.arxiv_2412_01287.zeroPad`. -/
@[simp, grind =]
theorem zeroPad_apply {N' N : ℕ} (ι : Fin N' → Fin N) (a' : Fin N' → ℝ) (i : Fin N) :
    zeroPad ι a' i = ∑ j : Fin N', if ι j = i then a' j else 0 := rfl

/-- On an embedded index `ι j` of an injective map `ι`, `zeroPad ι a'` recovers `a' j`. -/
theorem zeroPad_apply_embed {N' N : ℕ} {ι : Fin N' → Fin N} (hι : Function.Injective ι)
    (a' : Fin N' → ℝ) (j : Fin N') :
    zeroPad ι a' (ι j) = a' j := by
  rw [zeroPad_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hι.ne hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Outside the range of `ι`, `zeroPad ι a'` vanishes. -/
theorem zeroPad_apply_not_mem_range {N' N : ℕ} {ι : Fin N' → Fin N} (a' : Fin N' → ℝ)
    {i : Fin N} (hi : i ∉ Set.range ι) :
    zeroPad ι a' i = 0 := by
  rw [zeroPad_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : ι j ≠ i := fun h ↦ hi ⟨j, h⟩
  simp [hne]

/-- Dot product of a zero-padded vector `zeroPad ι a'` with `v : Fin N → ℝ` equals `a' ⬝ᵥ (v ∘ ι)`.
-/
theorem zeroPad_dotProduct {N' N : ℕ} (ι : Fin N' → Fin N) (a' : Fin N' → ℝ) (v : Fin N → ℝ) :
    zeroPad ι a' ⬝ᵥ v = a' ⬝ᵥ (v ∘ ι) := by
  simp only [dotProduct, zeroPad_apply, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin N, (if ι j = i then a' j else 0) * v i =
      if i = ι j then a' j * v (ι j) else 0 := fun i ↦ by
    by_cases hij : ι j = i
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  simp_rw [hterm]
  simp

/-- Quadratic form of `Ωhat` on zero-padded vectors reduces to the principal submatrix
`Ωhat.submatrix ι ι`. -/
theorem zeroPad_dotProduct_mulVec {N' N : ℕ} (ι : Fin N' → Fin N)
    (Ωhat : Matrix (Fin N) (Fin N) ℝ) (a' b' : Fin N' → ℝ) :
    zeroPad ι a' ⬝ᵥ (Ωhat *ᵥ zeroPad ι b') = a' ⬝ᵥ ((Ωhat.submatrix ι ι) *ᵥ b') := by
  rw [zeroPad_dotProduct]
  congr 1
  ext j
  calc ((Ωhat *ᵥ zeroPad ι b') ∘ ι) j
      = (fun k ↦ Ωhat (ι j) k) ⬝ᵥ zeroPad ι b' := rfl
    _ = zeroPad ι b' ⬝ᵥ fun k ↦ Ωhat (ι j) k := dotProduct_comm _ _
    _ = b' ⬝ᵥ fun l ↦ Ωhat (ι j) (ι l) := zeroPad_dotProduct ι b' _
    _ = ((Ωhat.submatrix ι ι) *ᵥ b') j := by
        simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Squared Euclidean Cholesky norm of `Ω *ᵥ zeroPad ι a'` equals that of `Ω' *ᵥ a'` when
`Ωᵀ * Ω = Ωhat` and `Ω'ᵀ * Ω' = Ωhat.submatrix ι ι`. -/
theorem norm_sq_mulVec_zeroPad {N' N : ℕ} {ι : Fin N' → Fin N}
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {Ω' : Matrix (Fin N') (Fin N') ℝ}
    (hΩ : Ωᵀ * Ω = Ωhat) (hΩ' : Ω'ᵀ * Ω' = Ωhat.submatrix ι ι) (a' : Fin N' → ℝ) :
    ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι a')‖ ^ 2 = ‖WithLp.toLp 2 (Ω' *ᵥ a')‖ ^ 2 := by
  rw [← dotProduct_mulVec_eq_norm_sq hΩ, zeroPad_dotProduct_mulVec,
    dotProduct_mulVec_eq_norm_sq hΩ']

/-- Euclidean Cholesky norm of `Ω *ᵥ zeroPad ι a'` equals that of `Ω' *ᵥ a'` when `Ωᵀ * Ω = Ωhat`
and `Ω'ᵀ * Ω' = Ωhat.submatrix ι ι`. -/
theorem norm_mulVec_zeroPad {N' N : ℕ} {ι : Fin N' → Fin N}
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {Ω' : Matrix (Fin N') (Fin N') ℝ}
    (hΩ : Ωᵀ * Ω = Ωhat) (hΩ' : Ω'ᵀ * Ω' = Ωhat.submatrix ι ι) (a' : Fin N' → ℝ) :
    ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι a')‖ = ‖WithLp.toLp 2 (Ω' *ᵥ a')‖ := by
  have hsq := norm_sq_mulVec_zeroPad hΩ hΩ' a'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Zero-padding preserves polynomial reproduction of order `d ≤ d'` from a subgrid `x ∘ ι` to
the ambient grid `x`. -/
theorem ReproducesPolyOrder.zeroPad {N' N d d' : ℕ} {a' : Fin N' → ℝ} {x : Fin N → ℝ}
    {t₀ : ℝ} {ι : Fin N' → Fin N} (ha' : ReproducesPolyOrder (dotProductLin a') d' (x ∘ ι) t₀)
    (hd : d ≤ d') :
    ReproducesPolyOrder (dotProductLin (Papers.arxiv_2412_01287.zeroPad ι a')) d x t₀ := by
  intro P hP
  have hP' : P ∈ Polynomial.degreeLT ℝ d' :=
    Polynomial.mem_degreeLT.mpr
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hP) (WithBot.coe_le_coe.mpr hd))
  rw [dotProductLin_apply, zeroPad_dotProduct]
  have hsub : polyEvalVec x P ∘ ι = polyEvalVec (x ∘ ι) P := by
    ext j
    simp only [Function.comp_apply, polyEvalVec_apply]
  rw [hsub, ← dotProductLin_apply a']
  exact ha' P hP'

/-- Zero-padding preserves polynomial reproduction of degree `d ≤ d'` from a subgrid `x ∘ ι` to
the ambient grid `x`. -/
theorem ReproducesPoly.zeroPad {N' N d d' : ℕ} {a' : Fin N' → ℝ} {x : Fin N → ℝ} {t₀ : ℝ}
    {ι : Fin N' → Fin N} (ha' : ReproducesPoly (dotProductLin a') d' (x ∘ ι) t₀)
    (hd : d ≤ d') :
    ReproducesPoly (dotProductLin (Papers.arxiv_2412_01287.zeroPad ι a')) d x t₀ := by
  rw [reproducesPoly_iff_reproducesPolyOrder_succ] at ha' ⊢
  exact ha'.zeroPad (Nat.succ_le_succ hd)

/-- Order and subgrid monotonicity of Cholesky variance norm against any reproducing subgrid rule
`a'` of order `d' ≥ d`. -/
theorem norm_mulVec_minVar_le_of_reproducesPolyOrder {N' N d d' : ℕ}
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {t₀ : ℝ} {ι : Fin N' → Fin N}
    {a : Fin N → ℝ} {a' : Fin N' → ℝ} (hd : d ≤ d') (hΩ : Ωᵀ * Ω = Ωhat)
    (ha : IsMinVarCoeffs Ωhat x t₀ d a)
    (ha' : ReproducesPolyOrder (dotProductLin a') d' (x ∘ ι) t₀) :
    ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ≤ ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι a')‖ := by
  have hpad : ReproducesPolyOrder (dotProductLin (zeroPad ι a')) d x t₀ := ha'.zeroPad hd
  have hmin := (isMinVarCoeffs_iff_norm_sq_le hΩ x t₀ d a).mp ha
  have hsq : ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 ≤ ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι a')‖ ^ 2 :=
    hmin.2 (zeroPad ι a') hpad
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Degree-indexed order and subgrid monotonicity of Cholesky variance norm against any subgrid rule
reproducing `Π_{d'}` with `d ≤ d'`. -/
theorem norm_mulVec_minVar_le_of_reproducesPoly {N' N d d' : ℕ}
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {t₀ : ℝ} {ι : Fin N' → Fin N}
    {a : Fin N → ℝ} {a' : Fin N' → ℝ} (hd : d ≤ d') (hΩ : Ωᵀ * Ω = Ωhat)
    (ha : IsMinVarCoeffs Ωhat x t₀ (d + 1) a)
    (ha' : ReproducesPoly (dotProductLin a') d' (x ∘ ι) t₀) :
    ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ≤ ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι a')‖ :=
  norm_mulVec_minVar_le_of_reproducesPolyOrder (Nat.succ_le_succ hd) hΩ ha
    ((reproducesPoly_iff_reproducesPolyOrder_succ (dotProductLin a') d' (x ∘ ι) t₀).mp ha')

/-- Monotonicity of minimum-variance denoising norm across orders `d ≤ d'` and subgrids `x ∘ ι`:
a minimum-variance approximant of order `d` on `x` has Cholesky variance norm at most that of the
zero-padded minimum-variance approximant of order `d'` on `x ∘ ι`. -/
theorem norm_mulVec_minVar_le_subgrid {N' N d d' : ℕ} {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {t₀ : ℝ} {ι : Fin N' → Fin N} {a : Fin N → ℝ} {a' : Fin N' → ℝ}
    (hd : d ≤ d') (hΩ : Ωᵀ * Ω = Ωhat) (ha : IsMinVarCoeffs Ωhat x t₀ d a)
    (ha' : IsMinVarCoeffs (Ωhat.submatrix ι ι) (x ∘ ι) t₀ d' a') :
    ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ≤ ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι a')‖ :=
  norm_mulVec_minVar_le_of_reproducesPolyOrder hd hΩ ha
    ((isMinVarCoeffs_iff (Ωhat.submatrix ι ι) (x ∘ ι) t₀ d' a').mp ha').1

/-- Monotonicity for canonical `minVarCoeffs` across orders `d ≤ d' ≤ N'` and injective subgrids
`ι : Fin N' → Fin N` of an injective grid `x`. -/
theorem norm_mulVec_minVarCoeffs_le_subgrid {N' N d d' : ℕ}
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {ι : Fin N' → Fin N}
    (hΩ : Ωᵀ * Ω = Ωhat) (hΩhat : Ωhat.PosDef) (hx : Function.Injective x)
    (hι : Function.Injective ι) (hd : d ≤ d') (hd' : d' ≤ N') (t₀ : ℝ) :
    ‖WithLp.toLp 2 (Ω *ᵥ minVarCoeffs Ωhat x t₀ d)‖ ≤
      ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι (minVarCoeffs (Ωhat.submatrix ι ι) (x ∘ ι) t₀ d'))‖ := by
  have hN : N' ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ι hι
  have hdN : d ≤ N := hd.trans (hd'.trans hN)
  have ha := isMinVarCoeffs_minVarCoeffs hΩhat hdN hx t₀
  have ha' := isMinVarCoeffs_minVarCoeffs (hΩhat.submatrix hι) hd' (hx.comp hι) t₀
  exact norm_mulVec_minVar_le_subgrid hd hΩ ha ha'

/-- Degree-indexed monotonicity for canonical `minVarCoeffs` reproducing `Π_d` and `Π_{d'}` with
`0 ≤ d ≤ d' < N'` on an injective subgrid `ι : Fin N' → Fin N` (so `1 ≤ N' ≤ N`). -/
theorem norm_mulVec_minVar_le_subgrid_deg {N' N d d' : ℕ}
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {ι : Fin N' → Fin N}
    (hΩ : Ωᵀ * Ω = Ωhat) (hΩhat : Ωhat.PosDef) (hx : Function.Injective x)
    (hι : Function.Injective ι) (hd : d ≤ d') (hd' : d' < N') (t₀ : ℝ) :
    ‖WithLp.toLp 2 (Ω *ᵥ minVarCoeffs Ωhat x t₀ (d + 1))‖ ≤
      ‖WithLp.toLp 2 (Ω *ᵥ zeroPad ι (minVarCoeffs (Ωhat.submatrix ι ι) (x ∘ ι) t₀ (d' + 1)))‖ :=
  norm_mulVec_minVarCoeffs_le_subgrid hΩ hΩhat hx hι (Nat.succ_le_succ hd) hd' t₀

end SubgridAndOrderMonotonicity

/-! ### Constant-Reproduction Variance Lower Bound and Counterexample Witness -/

section ConstantReproductionLowerBound

/-- Reproducing constant polynomials `Π_0` is equivalent to the coefficient sum equaling `1`. -/
theorem reproducesPoly_zero_iff_sum_eq_one {N : ℕ} {a x : Fin N → ℝ} {t₀ : ℝ} :
    ReproducesPoly (dotProductLin a) 0 x t₀ ↔ ∑ i : Fin N, a i = 1 := by
  rw [reproducesPoly_iff_reproducesPolyOrder_succ, reproducesPolyOrder_iff_vandermonde]
  constructor
  · intro h
    have h0 := congrFun h 0
    simpa [Matrix.mulVec, dotProduct, vandermondeRect_apply] using h0
  · intro h
    ext s
    fin_cases s
    simpa [Matrix.mulVec, dotProduct, vandermondeRect_apply] using h

/-- For `0 < N` and positive-definite `Ωhat`, the quadratic form `1ᵀ Ωhat⁻¹ 1` is strictly positive.
-/
theorem dotProduct_inv_mulVec_ones_pos {N : ℕ} (hN : 0 < N)
    {Ωhat : Matrix (Fin N) (Fin N) ℝ} (hΩhat : Ωhat.PosDef) :
    0 < (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Ωhat⁻¹ *ᵥ fun _ : Fin N ↦ (1 : ℝ)) := by
  have hones_ne : (fun _ : Fin N ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hN⟩
    norm_num at h0
  simpa using hΩhat.inv.dotProduct_mulVec_pos hones_ne

/-- Repaired squared-norm lower bound for `Π_0`-reproducing approximants: when `0 < N`,
`Ωhat.PosDef`, `Ωᵀ * Ω = Ωhat`, and `dotProductLin a` reproduces `Π_0`, we have
`(1ᵀ Ωhat⁻¹ 1)⁻¹ ≤ ‖Ω a‖₂²`. -/
theorem norm_sq_mulVec_ge_of_reproducesPoly_zero {N : ℕ} (hN : 0 < N)
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {x a : Fin N → ℝ} {t₀ : ℝ}
    (hΩhat : Ωhat.PosDef) (hΩ : Ωᵀ * Ω = Ωhat)
    (ha : ReproducesPoly (dotProductLin a) 0 x t₀) :
    ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Ωhat⁻¹ *ᵥ fun _ : Fin N ↦ (1 : ℝ)))⁻¹ ≤
      ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  have hpos : 0 < ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones) := dotProduct_inv_mulVec_ones_pos hN hΩhat
  have hdet : IsUnit Ωhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩhat.isUnit
  have hcs := hΩhat.inv.star_dotProduct_mulVec_mul_le ones (Ωhat *ᵥ a)
  have hinv_y : Ωhat⁻¹ *ᵥ (Ωhat *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hones_a : ones ⬝ᵥ a = 1 := by
    simpa [ones, dotProduct] using reproducesPoly_zero_iff_sum_eq_one.mp ha
  have hquad : (Ωhat *ᵥ a) ⬝ᵥ a = ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_norm_sq hΩ]
  simp only [star_trivial, hinv_y, hones_a, mul_one, hquad] at hcs
  let s : ℝ := ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)
  calc s⁻¹ = s⁻¹ * 1 := (mul_one _).symm
    _ ≤ s⁻¹ * (s * ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos.le)
    _ = ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Repaired unsquared-norm lower bound for `Π_0`-reproducing approximants: when `0 < N`,
`Ωhat.PosDef`, `Ωᵀ * Ω = Ωhat`, and `dotProductLin a` reproduces `Π_0`, we have
`(1ᵀ Ωhat⁻¹ 1) ^ (-(1 / 2 : ℝ)) ≤ ‖Ω a‖₂`. -/
theorem norm_mulVec_ge_rpow_of_reproducesPoly_zero {N : ℕ} (hN : 0 < N)
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {x a : Fin N → ℝ} {t₀ : ℝ}
    (hΩhat : Ωhat.PosDef) (hΩ : Ωᵀ * Ω = Ωhat)
    (ha : ReproducesPoly (dotProductLin a) 0 x t₀) :
    ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Ωhat⁻¹ *ᵥ fun _ : Fin N ↦ (1 : ℝ))) ^ (-(1 / 2 : ℝ)) ≤
      ‖WithLp.toLp 2 (Ω *ᵥ a)‖ := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  let s : ℝ := ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)
  have hs : 0 < s := dotProduct_inv_mulVec_ones_pos hN hΩhat
  have hsq : s⁻¹ ≤ ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 :=
    norm_sq_mulVec_ge_of_reproducesPoly_zero hN hΩhat hΩ ha
  have hrpow_sq : (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹ := by
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hs.le]
  exact le_of_sq_le_sq (hrpow_sq.symm ▸ hsq) (norm_nonneg _)

/-- Closed-form formula for the minimum-variance constant-reproducing coefficient vector:
`minVarCoeffs Ωhat x t₀ 1 = (1ᵀ Ωhat⁻¹ 1)⁻¹ • (Ωhat⁻¹ *ᵥ 1)` whenever `0 < N` and `Ωhat.PosDef`. -/
theorem minVarCoeffs_one_eq_smul_inv_mulVec_ones {N : ℕ} (hN : 0 < N)
    {Ωhat : Matrix (Fin N) (Fin N) ℝ} (hΩhat : Ωhat.PosDef) (x : Fin N → ℝ) (t₀ : ℝ) :
    minVarCoeffs Ωhat x t₀ 1 =
      (((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Ωhat⁻¹ *ᵥ fun _ : Fin N ↦ (1 : ℝ)))⁻¹) •
        (Ωhat⁻¹ *ᵥ fun _ : Fin N ↦ (1 : ℝ)) := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  let s : ℝ := ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)
  have hs : 0 < s := dotProduct_inv_mulVec_ones_pos hN hΩhat
  let C : Matrix (Fin 1) (Fin N) ℝ := vandermondeRect 1 x
  have hC : C = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext k i
    fin_cases k
    simp [C, vandermondeRect_apply]
  have hG : C * Ωhat⁻¹ * Cᵀ = Matrix.of (fun _ _ ↦ s) := by
    ext k l
    fin_cases k; fin_cases l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hC, Matrix.of_apply, mul_one, one_mul]
    rw [Finset.sum_comm]
    simp [s, ones, Matrix.mulVec, dotProduct]
  have hG_inv : (C * Ωhat⁻¹ * Cᵀ)⁻¹ = Matrix.of (fun _ _ ↦ s⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    ext k l
    fin_cases k; fin_cases l
    simp [Matrix.mul_apply, hs.ne']
  rw [minVarCoeffs_def, Matrix.weightedMinNormSol_def]
  change (Ωhat⁻¹ * Cᵀ * (C * Ωhat⁻¹ * Cᵀ)⁻¹) *ᵥ (fun k : Fin 1 ↦ t₀ ^ (k : ℕ)) =
    s⁻¹ • (Ωhat⁻¹ *ᵥ ones)
  have hrhs : (fun k : Fin 1 ↦ t₀ ^ (k : ℕ)) = fun _ ↦ 1 := by
    ext k
    fin_cases k
    simp
  rw [hrhs, hG_inv, Matrix.mul_assoc Ωhat⁻¹ Cᵀ, ← Matrix.mulVec_mulVec]
  have hCt_inv : (Cᵀ * Matrix.of (fun (_ _ : Fin 1) ↦ s⁻¹)) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) =
      s⁻¹ • ones := by
    ext i
    simp [hC, Matrix.mul_apply, Matrix.mulVec, dotProduct, ones]
  rw [hCt_inv, Matrix.mulVec_smul]

/-- Exact squared-norm attainment of the constant-reproduction lower bound at
`minVarCoeffs Ωhat x t₀ 1`. -/
theorem norm_sq_mulVec_minVarCoeffs_one {N : ℕ} (hN : 0 < N)
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} (hΩhat : Ωhat.PosDef) (hΩ : Ωᵀ * Ω = Ωhat)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    ‖WithLp.toLp 2 (Ω *ᵥ minVarCoeffs Ωhat x t₀ 1)‖ ^ 2 =
      ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Ωhat⁻¹ *ᵥ fun _ : Fin N ↦ (1 : ℝ)))⁻¹ := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  let s : ℝ := ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)
  have hs : 0 < s := dotProduct_inv_mulVec_ones_pos hN hΩhat
  have hdet : IsUnit Ωhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩhat.isUnit
  have hcomm : (Ωhat⁻¹ *ᵥ ones) ⬝ᵥ ones = s := dotProduct_comm _ _
  rw [← dotProduct_mulVec_eq_norm_sq hΩ, minVarCoeffs_one_eq_smul_inv_mulVec_ones hN hΩhat x t₀,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  change s⁻¹ * (s⁻¹ * ((Ωhat⁻¹ *ᵥ ones) ⬝ᵥ ones)) = s⁻¹
  rw [hcomm, inv_mul_cancel₀ hs.ne', mul_one]

/-- Closed-form attainment of minimum variance at `minVarCoeffs Ωhat x t₀ 1` for `0 < N` and
positive-definite `Ωhat` (without requiring grid injectivity). -/
theorem isMinVarCoeffs_minVarCoeffs_one {N : ℕ} (hN : 0 < N)
    {Ωhat : Matrix (Fin N) (Fin N) ℝ} (hΩhat : Ωhat.PosDef) (x : Fin N → ℝ) (t₀ : ℝ) :
    IsMinVarCoeffs Ωhat x t₀ 1 (minVarCoeffs Ωhat x t₀ 1) := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  let s : ℝ := ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)
  have hs : 0 < s := dotProduct_inv_mulVec_ones_pos hN hΩhat
  have hrepro : ReproducesPolyOrder (dotProductLin (minVarCoeffs Ωhat x t₀ 1)) 1 x t₀ := by
    rw [← reproducesPoly_iff_reproducesPolyOrder_succ, reproducesPoly_zero_iff_sum_eq_one]
    have hdot : ones ⬝ᵥ minVarCoeffs Ωhat x t₀ 1 = 1 := by
      rw [minVarCoeffs_one_eq_smul_inv_mulVec_ones hN hΩhat x t₀, dotProduct_smul, smul_eq_mul]
      change s⁻¹ * s = 1
      exact inv_mul_cancel₀ hs.ne'
    simpa [ones, dotProduct] using hdot
  refine (isMinVarCoeffs_iff Ωhat x t₀ 1 (minVarCoeffs Ωhat x t₀ 1)).mpr ⟨hrepro, fun b hb ↦ ?_⟩
  obtain ⟨Ω, _, _, _, hΩ⟩ := exists_upperTriangular_posDiag_of_posDef hΩhat
  have hb0 : ReproducesPoly (dotProductLin b) 0 x t₀ :=
    (reproducesPoly_iff_reproducesPolyOrder_succ (dotProductLin b) 0 x t₀).mpr hb
  have hmin := norm_sq_mulVec_ge_of_reproducesPoly_zero hN hΩhat hΩ hb0
  have hatt := norm_sq_mulVec_minVarCoeffs_one hN hΩhat hΩ x t₀
  rw [dotProduct_mulVec_eq_norm_sq hΩ, dotProduct_mulVec_eq_norm_sq hΩ, hatt]
  exact hmin

/-- Exact unsquared-norm attainment of the constant-reproduction lower bound at
`minVarCoeffs Ωhat x t₀ 1`. -/
theorem norm_mulVec_minVarCoeffs_one {N : ℕ} (hN : 0 < N)
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} (hΩhat : Ωhat.PosDef) (hΩ : Ωᵀ * Ω = Ωhat)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    ‖WithLp.toLp 2 (Ω *ᵥ minVarCoeffs Ωhat x t₀ 1)‖ =
      ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Ωhat⁻¹ *ᵥ fun _ : Fin N ↦ (1 : ℝ))) ^ (-(1 / 2 : ℝ)) := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  let s : ℝ := ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)
  have hs : 0 < s := dotProduct_inv_mulVec_ones_pos hN hΩhat
  have hsq := norm_sq_mulVec_minVarCoeffs_one hN hΩhat hΩ x t₀
  have hrpow_sq : (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹ := by
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hs.le]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hs.le _)).mp (hsq.trans hrpow_sq.symm)

/-- Counterexample witnessing that the squared-norm bound `‖Ω *ᵥ a‖₂² ≥ (1ᵀ Ωhat⁻¹ 1)^(-1/2)`
fails on `N = 4` with `Ωhat = 1`, `Ω = 1`, `x i = i`, `t₀ = 0`, and `a = fun _ ↦ 1 / 4`. -/
theorem not_cor_repro_const_literal_exponent :
    let Ωhat : Matrix (Fin 4) (Fin 4) ℝ := 1
    let Ω : Matrix (Fin 4) (Fin 4) ℝ := 1
    let x : Fin 4 → ℝ := fun i ↦ (i : ℝ)
    let a : Fin 4 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let ones : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
    Ωhat.PosDef ∧ Ωᵀ * Ω = Ωhat ∧ ReproducesPoly (dotProductLin a) 0 x 0 ∧
      ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 < (ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)) ^ (-(1 / 2 : ℝ)) := by
  intro Ωhat Ω x a ones
  refine ⟨Matrix.PosDef.one, ?_, ?_, ?_⟩
  · simp [Ω, Ωhat]
  · rw [reproducesPoly_zero_iff_sum_eq_one]
    simp [a]
  · have hnorm_sq : ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [← dotProduct_mulVec_eq_norm_sq (Ωhat := Ωhat) (by simp [Ω, Ωhat])]
      simp [Ωhat, a, dotProduct, Matrix.one_mulVec]
    have hrhs : (ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones)) ^ (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
      have hdot : ones ⬝ᵥ (Ωhat⁻¹ *ᵥ ones) = (4 : ℝ) := by
        simp [Ωhat, ones, dotProduct]
      rw [hdot, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt]
      norm_num
    rw [hnorm_sq, hrhs]
    norm_num

end ConstantReproductionLowerBound

/-! ### Binary Subdivision Schemes and Diagonal-Weight Optimality -/

section SubdivisionAndDiagonalWeights

/-- Local `2n`-point stencil `(x (i - n + 1), ..., x (i + n))` extracted from a bi-infinite grid
`x : ℤ → ℝ` around index `i : ℤ`. -/
def subdivisionStencil (x : ℤ → ℝ) (n : ℕ) (i : ℤ) : Fin (2 * n) → ℝ :=
  fun j ↦ x (i - (n : ℤ) + 1 + (j : ℤ))

/-- Definitional equation for `Papers.arxiv_2412_01287.subdivisionStencil`. -/
theorem subdivisionStencil_def (x : ℤ → ℝ) (n : ℕ) (i : ℤ) :
    subdivisionStencil x n i = fun j : Fin (2 * n) ↦ x (i - (n : ℤ) + 1 + (j : ℤ)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.subdivisionStencil`. -/
@[simp, grind =]
theorem subdivisionStencil_apply (x : ℤ → ℝ) (n : ℕ) (i : ℤ) (j : Fin (2 * n)) :
    subdivisionStencil x n i j = x (i - (n : ℤ) + 1 + (j : ℤ)) := rfl

/-- If `x : ℤ → ℝ` is strictly monotone, then every finite stencil `subdivisionStencil x n i` is
strictly monotone. -/
theorem strictMono_subdivisionStencil {x : ℤ → ℝ} (hx : StrictMono x) (n : ℕ) (i : ℤ) :
    StrictMono (subdivisionStencil x n i) := by
  intro j₁ j₂ hj
  apply hx
  have hjz : (j₁ : ℤ) < (j₂ : ℤ) := Int.ofNat_lt.mpr hj
  omega

/-- Linear binary subdivision operator `S^k : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ)` mapping grid values on `xk`
to refined grid values on `xk1` via local `2n`-point minimum-variance approximants of order `d`
with covariance matrices `Ωhat i`. -/
noncomputable def subdivisionOp (n d : ℕ) (xk xk1 : ℤ → ℝ)
    (Ωhat : ℤ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) where
  toFun f k :=
    let i : ℤ := k / 2
    minVarCoeffs (Ωhat i) (subdivisionStencil xk n i) (xk1 k) d ⬝ᵥ
      fun j : Fin (2 * n) ↦ f (i - (n : ℤ) + 1 + (j : ℤ))
  map_add' f g := by
    ext k
    exact dotProduct_add _ (fun j : Fin (2 * n) ↦ f (k / 2 - (n : ℤ) + 1 + (j : ℤ)))
      (fun j : Fin (2 * n) ↦ g (k / 2 - (n : ℤ) + 1 + (j : ℤ)))
  map_smul' c f := by
    ext k
    exact dotProduct_smul c _ (fun j : Fin (2 * n) ↦ f (k / 2 - (n : ℤ) + 1 + (j : ℤ)))

/-- Definitional characterization of `Papers.arxiv_2412_01287.subdivisionOp`. -/
theorem subdivisionOp_def (n d : ℕ) (xk xk1 : ℤ → ℝ)
    (Ωhat : ℤ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    subdivisionOp n d xk xk1 Ωhat =
      { toFun := fun f k ↦
          let i : ℤ := k / 2
          minVarCoeffs (Ωhat i) (subdivisionStencil xk n i) (xk1 k) d ⬝ᵥ
            fun j : Fin (2 * n) ↦ f (i - (n : ℤ) + 1 + (j : ℤ))
        map_add' := fun f g ↦ by
          ext k
          exact dotProduct_add _ (fun j : Fin (2 * n) ↦ f (k / 2 - (n : ℤ) + 1 + (j : ℤ)))
            (fun j : Fin (2 * n) ↦ g (k / 2 - (n : ℤ) + 1 + (j : ℤ)))
        map_smul' := fun c f ↦ by
          ext k
          exact dotProduct_smul c _
            (fun j : Fin (2 * n) ↦ f (k / 2 - (n : ℤ) + 1 + (j : ℤ))) } := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2412_01287.subdivisionOp` at index `k : ℤ`. -/
theorem subdivisionOp_apply (n d : ℕ) (xk xk1 : ℤ → ℝ)
    (Ωhat : ℤ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (f : ℤ → ℝ) (k : ℤ) :
    subdivisionOp n d xk xk1 Ωhat f k =
      minVarCoeffs (Ωhat (k / 2)) (subdivisionStencil xk n (k / 2)) (xk1 k) d ⬝ᵥ
        fun j : Fin (2 * n) ↦ f (k / 2 - (n : ℤ) + 1 + (j : ℤ)) := rfl

/-- Even-index evaluation formula for `Papers.arxiv_2412_01287.subdivisionOp` at `2 * i`. -/
@[simp, grind =]
theorem subdivisionOp_apply_two_mul (n d : ℕ) (xk xk1 : ℤ → ℝ)
    (Ωhat : ℤ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (f : ℤ → ℝ) (i : ℤ) :
    subdivisionOp n d xk xk1 Ωhat f (2 * i) =
      minVarCoeffs (Ωhat i) (subdivisionStencil xk n i) (xk1 (2 * i)) d ⬝ᵥ
        fun j : Fin (2 * n) ↦ f (i - (n : ℤ) + 1 + (j : ℤ)) := by
  have hdiv : (2 * i) / 2 = i := by omega
  rw [subdivisionOp_apply, hdiv]

/-- Odd-index evaluation formula for `Papers.arxiv_2412_01287.subdivisionOp` at `2 * i + 1`. -/
@[simp, grind =]
theorem subdivisionOp_apply_two_mul_add_one (n d : ℕ) (xk xk1 : ℤ → ℝ)
    (Ωhat : ℤ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (f : ℤ → ℝ) (i : ℤ) :
    subdivisionOp n d xk xk1 Ωhat f (2 * i + 1) =
      minVarCoeffs (Ωhat i) (subdivisionStencil xk n i) (xk1 (2 * i + 1)) d ⬝ᵥ
        fun j : Fin (2 * n) ↦ f (i - (n : ℤ) + 1 + (j : ℤ)) := by
  have hdiv : (2 * i + 1) / 2 = i := by omega
  rw [subdivisionOp_apply, hdiv]

/-- When `d ≤ 2 * n`, `xk` is strictly monotone, and every local covariance matrix `Ωhat i` is
positive definite, `subdivisionOp n d xk xk1 Ωhat` reproduces polynomials of degree `< d` from
grid `xk` to grid `xk1`. -/
theorem subdivisionOp_reproducesPolyOrder {n d : ℕ} {xk xk1 : ℤ → ℝ}
    {Ωhat : ℤ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hd : d ≤ 2 * n) (hxk : StrictMono xk)
    (hΩhat : ∀ i : ℤ, (Ωhat i).PosDef) {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLT ℝ d) :
    subdivisionOp n d xk xk1 Ωhat (fun j ↦ P.eval (xk j)) = fun j ↦ P.eval (xk1 j) := by
  ext k
  rw [subdivisionOp_apply]
  let i : ℤ := k / 2
  have hmin : IsMinVarCoeffs (Ωhat i) (subdivisionStencil xk n i) (xk1 k) d
      (minVarCoeffs (Ωhat i) (subdivisionStencil xk n i) (xk1 k) d) :=
    isMinVarCoeffs_minVarCoeffs (hΩhat i) hd (strictMono_subdivisionStencil hxk n i).injective
      (xk1 k)
  have hrepro := (isMinVarCoeffs_iff _ _ _ _ _).mp hmin |>.1
  have hvec : (fun j : Fin (2 * n) ↦ P.eval (xk (i - (n : ℤ) + 1 + (j : ℤ)))) =
      polyEvalVec (subdivisionStencil xk n i) P := by
    ext j
    simp [subdivisionStencil_apply, polyEvalVec_apply]
  change minVarCoeffs (Ωhat i) (subdivisionStencil xk n i) (xk1 k) d ⬝ᵥ
      (fun j : Fin (2 * n) ↦ P.eval (xk (i - (n : ℤ) + 1 + (j : ℤ)))) = P.eval (xk1 k)
  rw [hvec, ← dotProductLin_apply]
  exact hrepro P hP

/-- Dyadic bi-infinite grid `x^k_i = 2^{-k} i` at refinement level `k : ℕ`. -/
noncomputable def dyadicGrid (k : ℕ) (i : ℤ) : ℝ := (2 : ℝ)⁻¹ ^ k * (i : ℝ)

/-- Definitional equation for `Papers.arxiv_2412_01287.dyadicGrid`. -/
theorem dyadicGrid_def (k : ℕ) (i : ℤ) :
    dyadicGrid k i = (2 : ℝ)⁻¹ ^ k * (i : ℝ) := rfl

/-- Evaluation formula for `Papers.arxiv_2412_01287.dyadicGrid`. -/
@[simp, grind =]
theorem dyadicGrid_apply (k : ℕ) (i : ℤ) :
    dyadicGrid k i = (2 : ℝ)⁻¹ ^ k * (i : ℝ) := rfl

/-- At every refinement level `k : ℕ`, `dyadicGrid k` is strictly monotone. -/
theorem strictMono_dyadicGrid (k : ℕ) : StrictMono (dyadicGrid k) := by
  intro i j hij
  rw [dyadicGrid_apply, dyadicGrid_apply]
  exact mul_lt_mul_of_pos_left (Int.cast_lt.mpr hij) (by positivity)

/-- Polynomial reproduction of `subdivisionOp` on consecutive dyadic grids `dyadicGrid k` and
`dyadicGrid (k + 1)`. -/
theorem subdivisionOp_dyadicGrid_reproducesPolyOrder {n d : ℕ} (k : ℕ)
    {Ωhat : ℤ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hd : d ≤ 2 * n)
    (hΩhat : ∀ i : ℤ, (Ωhat i).PosDef) {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLT ℝ d) :
    subdivisionOp n d (dyadicGrid k) (dyadicGrid (k + 1)) Ωhat
        (fun j ↦ P.eval (dyadicGrid k j)) =
      fun j ↦ P.eval (dyadicGrid (k + 1) j) :=
  subdivisionOp_reproducesPolyOrder hd (strictMono_dyadicGrid k) hΩhat hP

/-- Over `ℝ`, if every diagonal entry `w i` is nonzero, the matrix inverse of `Matrix.diagonal w`
is `Matrix.diagonal (fun i ↦ (w i)⁻¹)`. -/
theorem inv_diagonal_real {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i : Fin N, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun i ↦ (w i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, hw i]

/-- If `∀ i, 0 < w i`, then `(Matrix.diagonal w)⁻¹` is positive definite. -/
theorem posDef_inv_diagonal {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i : Fin N, 0 < w i) :
    (Matrix.diagonal w)⁻¹.PosDef := by
  rw [inv_diagonal_real (fun i ↦ (hw i).ne'), Matrix.posDef_diagonal_iff]
  intro i
  exact inv_pos.mpr (hw i)

/-- **Diagonal-weight optimality**: if `w : Fin N → ℝ` has strictly positive entries, `x` is
injective, `Q ∈ Polynomial.degreeLT ℝ d`, and `a = Matrix.diagonal w *ᵥ polyEvalVec x Q`
reproduces `Π_{d-1}` at `(x, t₀)`, then `(Matrix.diagonal w)⁻¹` is positive definite and `a` is
minimum-variance for covariance matrix `(Matrix.diagonal w)⁻¹` at `(x, t₀, d)`. -/
theorem isMinVarCoeffs_diagonal_inv_of_diagonal_mul_poly {N d : ℕ} {w x a : Fin N → ℝ}
    {t₀ : ℝ} {Q : ℝ[X]} (hw : ∀ i : Fin N, 0 < w i) (hx : Function.Injective x)
    (hQ : Q ∈ Polynomial.degreeLT ℝ d) (ha_eq : a = Matrix.diagonal w *ᵥ polyEvalVec x Q)
    (ha : ReproducesPolyOrder (dotProductLin a) d x t₀) :
    (Matrix.diagonal w)⁻¹.PosDef ∧ IsMinVarCoeffs (Matrix.diagonal w)⁻¹ x t₀ d a := by
  have hpos : (Matrix.diagonal w)⁻¹.PosDef := posDef_inv_diagonal hw
  have hinv_inv : ((Matrix.diagonal w)⁻¹)⁻¹ = Matrix.diagonal w := by
    rw [inv_diagonal_real (fun i ↦ (hw i).ne'), inv_diagonal_real (fun i ↦ inv_ne_zero (hw i).ne')]
    simp
  refine ⟨hpos, (isMinVarCoeffs_iff_exists_degreeLT hpos hx ha).mpr ⟨Q, hQ, ?_⟩⟩
  rw [hinv_inv]
  exact ha_eq

/-- Under the hypotheses of `isMinVarCoeffs_diagonal_inv_of_diagonal_mul_poly` and `d ≤ N`,
`a` coincides with the canonical vector `minVarCoeffs (Matrix.diagonal w)⁻¹ x t₀ d`. -/
theorem eq_minVarCoeffs_diagonal_inv_of_diagonal_mul_poly {N d : ℕ} {w x a : Fin N → ℝ}
    {t₀ : ℝ} {Q : ℝ[X]} (hw : ∀ i : Fin N, 0 < w i) (hd : d ≤ N) (hx : Function.Injective x)
    (hQ : Q ∈ Polynomial.degreeLT ℝ d) (ha_eq : a = Matrix.diagonal w *ᵥ polyEvalVec x Q)
    (ha : ReproducesPolyOrder (dotProductLin a) d x t₀) :
    a = minVarCoeffs (Matrix.diagonal w)⁻¹ x t₀ d := by
  have h := isMinVarCoeffs_diagonal_inv_of_diagonal_mul_poly hw hx hQ ha_eq ha
  exact eq_of_isMinVarCoeffs h.1 h.2 (isMinVarCoeffs_minVarCoeffs h.1 hd hx t₀)

end SubdivisionAndDiagonalWeights

end Papers.arxiv_2412_01287
