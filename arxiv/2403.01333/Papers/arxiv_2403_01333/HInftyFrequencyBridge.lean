module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishav Das, Eliot Nychka, Raktim
   Bhattacharya, "Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$
   Performance with Full-State Feedback Control", arXiv:2403.01333 (v1),
   https://arxiv.org/abs/2403.01333. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.RobustControl.BoundedReal
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import Papers.arxiv_2403_01333.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded Real Lemma Bridge: Time-Domain $\mathcal{L}_2$ Gain and $\mathcal{H}_\infty$ Norm

This module connects the $3 \times 3$ Bounded Real Lemma LMI matrix `brlMatrix` of Eq. (6)
(`\label{eqn:mi}`) in `arXiv:2403.01333v1` to:

1. The canonical three-block Bounded Real Lemma matrix `Matrix.brlThreeBlockMatrix` from
   `PaperLib.Optimization.RobustControl.BoundedReal` via diagonal congruence scaling
   (`posDef_neg_brlMatrix_iff_brlThreeBlockMatrix`).
2. Pointwise algebraic quadratic dissipation (`brlMatrix_quadratic_dissipation`), finite-horizon
   time-domain storage dissipation (`brlMatrix_trajectory_dissipation`), and zero-initial-state
   finite-horizon $\mathcal{L}_2$-gain boundedness (`brlMatrix_trajectory_l2_gain`).
3. Complex right-half-plane frequency-domain transfer bounds (`brlMatrix_complex_frequency_bound`),
   non-strict $\mathcal{H}_\infty$ norm bounds
   (`hInftyNorm_freqResponse_le_of_posSemidef_brlMatrix`),
   and strict Hurwitz stability plus strict $\mathcal{H}_\infty$ bounds
   (`isHurwitzStable_and_hInftyNorm_lt_of_posDef_brlMatrix`).
-/

public section

namespace Papers.arxiv_2403_01333

open Matrix
open scoped MatrixOrder

variable {n_x n_u n_d n_z : Type*}

/-- The Bounded Real Lemma block matrix from Eq. (6) (`\label{eqn:mi}`), nested as a $2 \times 2$
block matrix over $((n_x \oplus n_u) \oplus (n_d \oplus n_u)) \oplus n_z$ with
$\boldsymbol{M}_{22} = \boldsymbol{0}$. -/
@[expose] def brlMatrix [Fintype n_x] [Fintype n_u] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (γ : ℝ) :
    Matrix (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
      (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) ℝ :=
  let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
  let M12 := weightedClosedLoopB sys W_d W_a
  let M21 := closedLoopC sys
  fromBlocks
    (fromBlocks (M11ᵀ * X + X * M11) (X * M12) (X * M12)ᵀ (-γ • 1))
    (fromRows M21ᵀ 0) (fromCols M21 0) (-γ • 1)

/-- Definitional expansion of `brlMatrix`. -/
theorem brlMatrix_def [Fintype n_x] [Fintype n_u] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (γ : ℝ) :
    brlMatrix sys X ω_c K W_d W_a γ =
      let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
      let M12 := weightedClosedLoopB sys W_d W_a
      let M21 := closedLoopC sys
      fromBlocks
        (fromBlocks (M11ᵀ * X + X * M11) (X * M12) (X * M12)ᵀ (-γ • 1))
        (fromRows M21ᵀ 0) (fromCols M21 0) (-γ • 1) :=
  rfl

private lemma posDef_transpose_mul_mul_iff {q : Type*} [Fintype q] [DecidableEq q]
    {A T : Matrix q q ℝ} (hT : IsUnit T) : (Tᵀ * A * T).PosDef ↔ A.PosDef := by
  have hT_inj : Function.Injective T.mulVec := mulVec_injective_iff_isUnit.mpr hT
  have hT_det : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT
  have hTinv : IsUnit T⁻¹ := (isUnit_iff_isUnit_det T⁻¹).mpr (by
    rw [det_nonsing_inv]; exact hT_det.ringInverse)
  have hTinv_inj : Function.Injective T⁻¹.mulVec := mulVec_injective_iff_isUnit.mpr hTinv
  constructor
  · intro h
    have hback : (T⁻¹)ᴴ * (Tᵀ * A * T) * T⁻¹ = A := by
      rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← transpose_mul, mul_nonsing_inv _ hT_det, transpose_one, Matrix.one_mul,
        Matrix.mul_assoc, mul_nonsing_inv _ hT_det, Matrix.mul_one]
    rw [← hback]; exact h.conjTranspose_mul_mul_same hTinv_inj
  · intro h
    simpa [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same hT_inj

/-- Diagonal scaling congruence mapping `(-brlMatrix ...).PosDef` to
`(-Matrix.brlThreeBlockMatrix M11 M12 M21 γ (γ • X)).PosDef`. -/
theorem posDef_neg_brlMatrix_iff_brlThreeBlockMatrix
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Finite n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hX : X.IsSymm)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (-brlMatrix sys X ω_c K W_d W_a γ).PosDef ↔
      (-Matrix.brlThreeBlockMatrix (closedLoopA sys ω_c (auxGainMatrix ω_c K))
        (weightedClosedLoopB sys W_d W_a) (closedLoopC sys) γ (γ • X)).PosDef := by
  classical
  cases nonempty_fintype n_z
  let s : ℝ := Real.sqrt γ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hγ
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s * s = γ := Real.mul_self_sqrt hγ.le
  have hs_inv_sq : s⁻¹ * s⁻¹ = γ⁻¹ := by rw [← mul_inv, hs_sq]
  let D : Matrix (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
      (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) ℝ :=
    fromBlocks (fromBlocks (s • 1) 0 0 (s • 1)) 0 0 (s⁻¹ • 1)
  let Dinv : Matrix (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
      (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) ℝ :=
    fromBlocks (fromBlocks (s⁻¹ • 1) 0 0 (s⁻¹ • 1)) 0 0 (s • 1)
  have hD_unit : IsUnit D := by
    refine ⟨⟨D, Dinv, ?_, ?_⟩, rfl⟩ <;>
      simp [D, Dinv, fromBlocks_multiply, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hs_ne, inv_mul_cancel₀ hs_ne, fromBlocks_one]
  have hD_symm : Dᵀ = D := by simp [D, fromBlocks_transpose]
  let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
  let M12 := weightedClosedLoopB sys W_d W_a
  let M21 := closedLoopC sys
  have hcong :
      Dᵀ * brlMatrix sys X ω_c K W_d W_a γ * D =
        Matrix.brlThreeBlockMatrix M11 M12 M21 γ (γ • X) := by
    rw [hD_symm]
    have hsγs : s * (γ * s) = γ * γ := by
      calc s * (γ * s) = (s * s) * γ := by ring
        _ = γ * γ := by rw [hs_sq]
    have h12 :
        fromBlocks (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ)) 0 0
            (s • (1 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ)) *
          fromRows M21ᵀ 0 * (s⁻¹ • (1 : Matrix n_z n_z ℝ)) = fromRows M21ᵀ 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, fromBlocks_mul_fromRows]
      ext (i | j) k <;> simp [← mul_assoc, inv_mul_cancel₀ hs_ne]
    have h21 :
        (s⁻¹ • (1 : Matrix n_z n_z ℝ)) * fromCols M21 0 *
          fromBlocks (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ)) 0 0
            (s • (1 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ)) = fromCols M21 0 := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, fromCols_mul_fromBlocks]
      ext i (j | k) <;> simp [← mul_assoc, inv_mul_cancel₀ hs_ne]
    have h22 :
        (s⁻¹ • (1 : Matrix n_z n_z ℝ)) * (-γ • 1) * (s⁻¹ • 1) = (-1 : Matrix n_z n_z ℝ) := by
      have hcoef : s⁻¹ * (γ * s⁻¹) = 1 := by
        calc s⁻¹ * (γ * s⁻¹) = (s⁻¹ * s⁻¹) * γ := by ring
          _ = γ⁻¹ * γ := by rw [hs_inv_sq]
          _ = 1 := inv_mul_cancel₀ hγ.ne'
      simp [smul_smul, hcoef]
    simp only [D, brlMatrix, Matrix.brlThreeBlockMatrix_def, M11, M12, M21, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h12, h21, h22]
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      hs_sq, transpose_mul, hX.eq, smul_add, sq]
    simp [neg_mul, hsγs, add_comm]
  have hneg :
      Dᵀ * (-brlMatrix sys X ω_c K W_d W_a γ) * D =
        -Matrix.brlThreeBlockMatrix M11 M12 M21 γ (γ • X) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hcong]
  rw [← hneg, posDef_transpose_mul_mul_iff hD_unit]

/-- **Algebraic Bounded Real Lemma Dissipation Inequality**:
If `(-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef` holds for a symmetric matrix $\boldsymbol{X}$
and $\gamma > 0$, then for every state vector $\boldsymbol{\xi} \in \mathbb{R}^{n_x \oplus n_u}$
and every normalized input vector $\bar{\boldsymbol{w}} \in \mathbb{R}^{n_d \oplus n_u}$,
$\|\boldsymbol{M}_{21}\boldsymbol{\xi}\|_2^2 +
  2\gamma\,\boldsymbol{\xi} \mathbin{\cdot_{\mathrm{v}}}
    (\boldsymbol{X} *_{\mathrm{v}}
      (\boldsymbol{M}_{11} *_{\mathrm{v}} \boldsymbol{\xi} +
       \boldsymbol{M}_{12} *_{\mathrm{v}} \bar{\boldsymbol{w}}))
  \le \gamma^2 \|\bar{\boldsymbol{w}}\|_2^2$. -/
theorem brlMatrix_quadratic_dissipation
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hX : X.IsSymm)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef)
    (ξ : (n_x ⊕ n_u) → ℝ) (w_bar : (n_d ⊕ n_u) → ℝ) :
    let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
    let M12 := weightedClosedLoopB sys W_d W_a
    let M21 := closedLoopC sys
    (M21 *ᵥ ξ) ⬝ᵥ (M21 *ᵥ ξ) +
      2 * γ * (ξ ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ + M12 *ᵥ w_bar))) ≤
      γ ^ 2 * (w_bar ⬝ᵥ w_bar) := by
  intro M11 M12 M21
  let v : (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) → ℝ :=
    Sum.elim (Sum.elim ξ w_bar) (γ⁻¹ • (M21 *ᵥ ξ))
  have hv := (posSemidef_iff_dotProduct_mulVec.mp hBRL).2 v
  rw [star_trivial, dotProduct_mulVec, vecMul_neg, neg_dotProduct, neg_nonneg] at hv
  have houter (a₁ a₂ : ((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) → ℝ) (b₁ b₂ : n_z → ℝ) :
      Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by simp [dotProduct]
  have hinner (a₁ a₂ c₂ : (n_x ⊕ n_u) → ℝ) (b₁ b₂ d₂ : (n_d ⊕ n_u) → ℝ) :
      Sum.elim a₁ b₁ ⬝ᵥ (Sum.elim a₂ b₂ + Sum.elim c₂ d₂) =
        a₁ ⬝ᵥ (a₂ + c₂) + b₁ ⬝ᵥ (b₂ + d₂) := by simp [dotProduct]
  have hform :
      v ᵥ* brlMatrix sys X ω_c K W_d W_a γ ⬝ᵥ v =
        ξ ⬝ᵥ ((M11ᵀ * X + X * M11) *ᵥ ξ) + ξ ⬝ᵥ ((X * M12) *ᵥ w_bar) +
          w_bar ⬝ᵥ ((X * M12)ᵀ *ᵥ ξ) - γ * (w_bar ⬝ᵥ w_bar) +
          γ⁻¹ * ((M21 *ᵥ ξ) ⬝ᵥ (M21 *ᵥ ξ)) := by
    have hrow :
        fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ) *ᵥ (γ⁻¹ • (M21 *ᵥ ξ)) =
          Sum.elim (γ⁻¹ • (M21ᵀ *ᵥ (M21 *ᵥ ξ))) 0 := by
      ext (i | j)
      · change (M21ᵀ *ᵥ (γ⁻¹ • (M21 *ᵥ ξ))) i = (γ⁻¹ • (M21ᵀ *ᵥ (M21 *ᵥ ξ))) i; rw [mulVec_smul]
      · change ((0 : Matrix (n_d ⊕ n_u) n_z ℝ) *ᵥ (γ⁻¹ • (M21 *ᵥ ξ))) j = 0; rw [zero_mulVec]; rfl
    have hcol :
        fromCols M21 (0 : Matrix n_z (n_d ⊕ n_u) ℝ) *ᵥ Sum.elim ξ w_bar = M21 *ᵥ ξ := by
      ext k; simp [fromCols, mulVec, dotProduct]
    rw [← dotProduct_mulVec]
    change Sum.elim (Sum.elim ξ w_bar) (γ⁻¹ • (M21 *ᵥ ξ)) ⬝ᵥ
      (fromBlocks (fromBlocks (M11ᵀ * X + X * M11) (X * M12) (X * M12)ᵀ (-γ • 1))
        (fromRows M21ᵀ 0) (fromCols M21 0) (-γ • 1) *ᵥ
        Sum.elim (Sum.elim ξ w_bar) (γ⁻¹ • (M21 *ᵥ ξ))) = _
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      hrow, hcol, mulVec_smul, smul_mulVec, one_mulVec]
    rw [houter, hinner]
    simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, add_zero]
    have hM21T : ξ ⬝ᵥ (M21ᵀ *ᵥ (M21 *ᵥ ξ)) = (M21 *ᵥ ξ) ⬝ᵥ (M21 *ᵥ ξ) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    have hγinv : γ⁻¹ * (-γ * (γ⁻¹ * (M21 *ᵥ ξ ⬝ᵥ M21 *ᵥ ξ))) =
        -γ⁻¹ * (M21 *ᵥ ξ ⬝ᵥ M21 *ᵥ ξ) := by
      calc γ⁻¹ * (-γ * (γ⁻¹ * (M21 *ᵥ ξ ⬝ᵥ M21 *ᵥ ξ)))
        _ = -((γ * γ⁻¹) * γ⁻¹) * (M21 *ᵥ ξ ⬝ᵥ M21 *ᵥ ξ) := by ring
        _ = -γ⁻¹ * (M21 *ᵥ ξ ⬝ᵥ M21 *ᵥ ξ) := by rw [mul_inv_cancel₀ hγ.ne', one_mul]
    rw [hM21T]; linarith
  have hsym1 : ξ ⬝ᵥ ((M11ᵀ * X + X * M11) *ᵥ ξ) = 2 * (ξ ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ))) := by
    have h1 : ξ ⬝ᵥ ((M11ᵀ * X) *ᵥ ξ) = ξ ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ)) := by
      calc ξ ⬝ᵥ ((M11ᵀ * X) *ᵥ ξ)
        _ = (ξ ᵥ* M11ᵀ) ⬝ᵥ (X *ᵥ ξ) := by rw [← mulVec_mulVec, dotProduct_mulVec]
        _ = (M11 *ᵥ ξ) ⬝ᵥ (X *ᵥ ξ) := by rw [vecMul_transpose]
        _ = ((M11 *ᵥ ξ) ᵥ* X) ⬝ᵥ ξ := by rw [dotProduct_mulVec]
        _ = (Xᵀ *ᵥ (M11 *ᵥ ξ)) ⬝ᵥ ξ := by rw [← mulVec_transpose]
        _ = (X *ᵥ (M11 *ᵥ ξ)) ⬝ᵥ ξ := by rw [hX.eq]
        _ = ξ ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ)) := dotProduct_comm _ _
    rw [add_mulVec, dotProduct_add, h1, ← mulVec_mulVec, two_mul]
  have hsym2 : w_bar ⬝ᵥ ((X * M12)ᵀ *ᵥ ξ) = ξ ⬝ᵥ (X *ᵥ (M12 *ᵥ w_bar)) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, ← mulVec_mulVec]
  have hsym3 : ξ ⬝ᵥ ((X * M12) *ᵥ w_bar) = ξ ⬝ᵥ (X *ᵥ (M12 *ᵥ w_bar)) := by rw [← mulVec_mulVec]
  rw [hform, hsym1, hsym2, hsym3] at hv
  have hmul := mul_le_mul_of_nonneg_left hv hγ.le
  have hγ_cancel : γ * (γ⁻¹ * (M21 *ᵥ ξ ⬝ᵥ M21 *ᵥ ξ)) = M21 *ᵥ ξ ⬝ᵥ M21 *ᵥ ξ := by
    rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
  rw [mul_zero, mul_add, mul_sub, mul_add, mul_add, hγ_cancel] at hmul
  have hlin : ξ ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ + M12 *ᵥ w_bar)) =
      ξ ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ)) + ξ ⬝ᵥ (X *ᵥ (M12 *ᵥ w_bar)) := by rw [mulVec_add, dotProduct_add]
  rw [hlin]; nlinarith

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun _ hi ↦ hf _ (Finset.mem_insert_of_mem hi))

private lemma continuousOn_mulVec {p q : Type*} [Fintype q]
    (M : Matrix p q ℝ) {u : ℝ → q → ℝ} {s : Set ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ M *ᵥ u t) s :=
  continuousOn_pi.mpr fun _ ↦
    continuousOn_sum Finset.univ fun j _ ↦ continuousOn_const.mul (continuousOn_pi.mp hu j)

private lemma continuousOn_dotProduct {q : Type*} [Fintype q]
    {u v : ℝ → q → ℝ} {s : Set ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ u t ⬝ᵥ v t) s :=
  continuousOn_sum Finset.univ fun _ _ ↦ (continuousOn_pi.mp hu _).mul (continuousOn_pi.mp hv _)

/-- **Finite-Horizon Time-Domain Storage Dissipation Inequality**:
Along any differentiable closed-loop trajectory $(\boldsymbol{\xi}, \bar{\boldsymbol{w}},
\boldsymbol{z})$ on $[0, T]$ ($T \ge 0$) with continuous $\bar{\boldsymbol{w}}$ and
$\boldsymbol{z}$, a semidefinite Bounded Real Lemma certificate `(-brlMatrix ...).PosSemidef` with
$\boldsymbol{X} \ge 0$ and $\gamma > 0$ implies the integrated dissipation bound
$\int_0^T \|\boldsymbol{z}(t)\|_2^2\,\mathrm{d}t + \gamma V(\boldsymbol{\xi}(T)) \le
 \gamma V(\boldsymbol{\xi}(0)) + \gamma^2 \int_0^T \|\bar{\boldsymbol{w}}(t)\|_2^2\,\mathrm{d}t$,
where $V(\boldsymbol{\xi}) := \boldsymbol{\xi}^{\mathrm{T}}\boldsymbol{X}\boldsymbol{\xi}$. -/
theorem brlMatrix_trajectory_dissipation
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hX : X.PosSemidef)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef)
    {T : ℝ} (hT : 0 ≤ T)
    (ξ : ℝ → (n_x ⊕ n_u) → ℝ) (w_bar : ℝ → (n_d ⊕ n_u) → ℝ) (z : ℝ → n_z → ℝ)
    (ht : ∀ t ∈ Set.Icc 0 T,
      (∀ idx : n_x ⊕ n_u,
        HasDerivAt (fun τ ↦ ξ τ idx)
          ((closedLoopA sys ω_c (auxGainMatrix ω_c K) *ᵥ ξ t +
            weightedClosedLoopB sys W_d W_a *ᵥ w_bar t) idx) t) ∧
      z t = closedLoopC sys *ᵥ ξ t)
    (hz : ContinuousOn z (Set.Icc 0 T)) (hw : ContinuousOn w_bar (Set.Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, z t ⬝ᵥ z t) + γ * (ξ T ⬝ᵥ (X *ᵥ ξ T)) ≤
      γ * (ξ 0 ⬝ᵥ (X *ᵥ ξ 0)) + γ ^ 2 * (∫ t in (0 : ℝ)..T, w_bar t ⬝ᵥ w_bar t) := by
  let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
  let M12 := weightedClosedLoopB sys W_d W_a
  have hX_symm : X.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hX.isHermitian.eq]
  have hξ_cont : ContinuousOn ξ (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun idx t ht_mem ↦ ((ht t ht_mem).1 idx).continuousAt.continuousWithinAt
  let V : ℝ → ℝ := fun t ↦ ξ t ⬝ᵥ (X *ᵥ ξ t)
  let V' : ℝ → ℝ := fun t ↦ 2 * (ξ t ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ t + M12 *ᵥ w_bar t)))
  have hV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (V' t) t := by
    intro t ht_mem
    let f : (n_x ⊕ n_u) → ℝ := M11 *ᵥ ξ t + M12 *ᵥ w_bar t
    have hsum :=
      HasDerivAt.sum (u := (Finset.univ : Finset (n_x ⊕ n_u))) fun i _ ↦
        HasDerivAt.sum (u := (Finset.univ : Finset (n_x ⊕ n_u))) fun j _ ↦
          ((ht t ht_mem).1 i).mul (((ht t ht_mem).1 j).const_mul (X i j))
    have hV'_eq :
        (∑ i : n_x ⊕ n_u, ∑ j : n_x ⊕ n_u, (f i * (X i j * ξ t j) + ξ t i * (X i j * f j))) =
          V' t := by
      have h1 : (∑ i : n_x ⊕ n_u, ∑ j : n_x ⊕ n_u, f i * (X i j * ξ t j)) = f ⬝ᵥ (X *ᵥ ξ t) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
      have h2 : (∑ i : n_x ⊕ n_u, ∑ j : n_x ⊕ n_u, ξ t i * (X i j * f j)) = ξ t ⬝ᵥ (X *ᵥ f) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
      have hsym : f ⬝ᵥ (X *ᵥ ξ t) = ξ t ⬝ᵥ (X *ᵥ f) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hX_symm.eq, dotProduct_comm]
      simp only [Finset.sum_add_distrib, h1, h2, hsym, V', f, two_mul]
    rw [hV'_eq] at hsum
    convert hsum using 1
    ext τ
    simp only [V, dotProduct, mulVec, Finset.mul_sum, Finset.sum_apply, Pi.mul_apply]
  have hV'_cont : ContinuousOn V' (Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_dotProduct hξ_cont
      (continuousOn_mulVec X ((continuousOn_mulVec M11 hξ_cont).add (continuousOn_mulVec M12 hw))))
  have hInt_V' : IntervalIntegrable V' MeasureTheory.volume 0 T :=
    hV'_cont.intervalIntegrable_of_Icc hT
  have hInt_z : IntervalIntegrable (fun t ↦ z t ⬝ᵥ z t) MeasureTheory.volume 0 T :=
    (continuousOn_dotProduct hz hz).intervalIntegrable_of_Icc hT
  have hInt_γV' : IntervalIntegrable (fun t ↦ γ * V' t) MeasureTheory.volume 0 T :=
    (continuousOn_const.mul hV'_cont).intervalIntegrable_of_Icc hT
  have hInt_rhs : IntervalIntegrable (fun t ↦ γ ^ 2 * (w_bar t ⬝ᵥ w_bar t))
      MeasureTheory.volume 0 T :=
    (continuousOn_const.mul (continuousOn_dotProduct hw hw)).intervalIntegrable_of_Icc hT
  have hpt : ∀ t ∈ Set.Icc 0 T, z t ⬝ᵥ z t + γ * V' t ≤ γ ^ 2 * (w_bar t ⬝ᵥ w_bar t) := by
    intro t ht_mem
    have hquad := brlMatrix_quadratic_dissipation sys hX_symm ω_c K W_d W_a hγ hBRL (ξ t) (w_bar t)
    dsimp only at hquad
    rw [(ht t ht_mem).2]
    have hγV' : γ * V' t = 2 * γ * (ξ t ⬝ᵥ (X *ᵥ (M11 *ᵥ ξ t + M12 *ᵥ w_bar t))) := by
      simp only [V', M11, M12]; ring
    linarith
  have hmono := intervalIntegral.integral_mono_on hT (hInt_z.add hInt_γV') hInt_rhs hpt
  have hftc : (∫ t in (0 : ℝ)..T, V' t) = V T - V 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht_mem ↦ hV_deriv t (Set.uIcc_of_le hT ▸ ht_mem)) hInt_V'
  rw [intervalIntegral.integral_add hInt_z hInt_γV', intervalIntegral.integral_const_mul γ V',
    hftc, intervalIntegral.integral_const_mul (γ ^ 2) (fun t ↦ w_bar t ⬝ᵥ w_bar t)] at hmono
  dsimp only [V] at hmono
  linarith

/-- **Finite-Horizon $\mathcal{L}_2$-Gain Bound from Zero Initial State**:
Under the hypotheses of `brlMatrix_trajectory_dissipation` and zero initial augmented state
$\boldsymbol{\xi}(0) = \boldsymbol{0}$, the output energy on $[0, T]$ satisfies
$\int_0^T \|\boldsymbol{z}(t)\|_2^2\,\mathrm{d}t \le
 \gamma^2 \int_0^T \|\bar{\boldsymbol{w}}(t)\|_2^2\,\mathrm{d}t$. -/
theorem brlMatrix_trajectory_l2_gain
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hX : X.PosSemidef)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef)
    {T : ℝ} (hT : 0 ≤ T)
    (ξ : ℝ → (n_x ⊕ n_u) → ℝ) (w_bar : ℝ → (n_d ⊕ n_u) → ℝ) (z : ℝ → n_z → ℝ)
    (hξ0 : ξ 0 = 0)
    (ht : ∀ t ∈ Set.Icc 0 T,
      (∀ idx : n_x ⊕ n_u,
        HasDerivAt (fun τ ↦ ξ τ idx)
          ((closedLoopA sys ω_c (auxGainMatrix ω_c K) *ᵥ ξ t +
            weightedClosedLoopB sys W_d W_a *ᵥ w_bar t) idx) t) ∧
      z t = closedLoopC sys *ᵥ ξ t)
    (hz : ContinuousOn z (Set.Icc 0 T)) (hw : ContinuousOn w_bar (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, z t ⬝ᵥ z t ≤ γ ^ 2 * ∫ t in (0 : ℝ)..T, w_bar t ⬝ᵥ w_bar t := by
  have hdiss := brlMatrix_trajectory_dissipation sys hX ω_c K W_d W_a hγ hBRL hT ξ w_bar z ht hz hw
  have h0 : ξ 0 ⬝ᵥ (X *ᵥ ξ 0) = 0 := by simp [hξ0]
  rw [h0, mul_zero, zero_add] at hdiss
  have hγT_nonneg : 0 ≤ γ * (ξ T ⬝ᵥ (X *ᵥ ξ T)) :=
    mul_nonneg hγ.le (by simpa using hX.dotProduct_mulVec_nonneg (ξ T))
  linarith

/-- **Complex Frequency-Domain Bounded Real Lemma Transfer Inequality**:
If `(-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef` holds for $\boldsymbol{X} \ge 0$ and
$\gamma > 0$, then for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) \ge 0$ and every complex
state/input pair satisfying $(s\boldsymbol{I} - \boldsymbol{M}_{11})\boldsymbol{\xi} =
\boldsymbol{M}_{12}\bar{\boldsymbol{w}}$, the output $\boldsymbol{z} =
\boldsymbol{M}_{21}\boldsymbol{\xi}$ satisfies $\|\boldsymbol{z}\|_2^2 \le
\gamma^2 \|\bar{\boldsymbol{w}}\|_2^2$. -/
theorem brlMatrix_complex_frequency_bound
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hX : X.PosSemidef)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef)
    {s : ℂ} (hs : 0 ≤ s.re)
    (ξ_re ξ_im : (n_x ⊕ n_u) → ℝ) (w_re w_im : (n_d ⊕ n_u) → ℝ)
    (hstate_re :
      closedLoopA sys ω_c (auxGainMatrix ω_c K) *ᵥ ξ_re +
        weightedClosedLoopB sys W_d W_a *ᵥ w_re = s.re • ξ_re - s.im • ξ_im)
    (hstate_im :
      closedLoopA sys ω_c (auxGainMatrix ω_c K) *ᵥ ξ_im +
        weightedClosedLoopB sys W_d W_a *ᵥ w_im = s.im • ξ_re + s.re • ξ_im) :
    let M21 := closedLoopC sys
    (M21 *ᵥ ξ_re) ⬝ᵥ (M21 *ᵥ ξ_re) + (M21 *ᵥ ξ_im) ⬝ᵥ (M21 *ᵥ ξ_im) ≤
      γ ^ 2 * (w_re ⬝ᵥ w_re + w_im ⬝ᵥ w_im) := by
  intro M21
  have hX_symm : X.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hX.isHermitian.eq]
  have hd_re := brlMatrix_quadratic_dissipation sys hX_symm ω_c K W_d W_a hγ hBRL ξ_re w_re
  have hd_im := brlMatrix_quadratic_dissipation sys hX_symm ω_c K W_d W_a hγ hBRL ξ_im w_im
  dsimp only [M21] at hd_re hd_im ⊢
  rw [hstate_re] at hd_re
  rw [hstate_im] at hd_im
  have hcross :
      2 * γ * (ξ_re ⬝ᵥ (X *ᵥ (s.re • ξ_re - s.im • ξ_im))) +
        2 * γ * (ξ_im ⬝ᵥ (X *ᵥ (s.im • ξ_re + s.re • ξ_im))) =
        2 * γ * (s.re * (ξ_re ⬝ᵥ (X *ᵥ ξ_re) + ξ_im ⬝ᵥ (X *ᵥ ξ_im))) := by
    have hsym : ξ_re ⬝ᵥ (X *ᵥ ξ_im) = ξ_im ⬝ᵥ (X *ᵥ ξ_re) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hX_symm.eq]
    simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hsym]
    ring
  have hX_re : 0 ≤ ξ_re ⬝ᵥ (X *ᵥ ξ_re) := by simpa using hX.dotProduct_mulVec_nonneg ξ_re
  have hX_im : 0 ≤ ξ_im ⬝ᵥ (X *ᵥ ξ_im) := by simpa using hX.dotProduct_mulVec_nonneg ξ_im
  have hquad_nonneg :
      0 ≤ 2 * γ * (s.re * (ξ_re ⬝ᵥ (X *ᵥ ξ_re) + ξ_im ⬝ᵥ (X *ᵥ ξ_im))) :=
    mul_nonneg (mul_nonneg (by norm_num) hγ.le) (mul_nonneg hs (add_nonneg hX_re hX_im))
  linarith

private lemma isUnit_sub_map_of_isHurwitzStable {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix q q ℂ) - A.map (algebraMap ℝ ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hv : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h0 : (s • (1 : Matrix q q ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hA s (x - y) hv h0.symm
  linarith

private lemma re_map_mulVec {p q : Type*} [Fintype q] (M : Matrix p q ℝ) (v : q → ℂ) :
    (fun i ↦ (M.map (algebraMap ℝ ℂ) *ᵥ v) i |>.re) = M *ᵥ (fun j ↦ (v j).re) := by
  ext i; simp [mulVec, dotProduct, Complex.re_sum]

private lemma im_map_mulVec {p q : Type*} [Fintype q] (M : Matrix p q ℝ) (v : q → ℂ) :
    (fun i ↦ (M.map (algebraMap ℝ ℂ) *ᵥ v) i |>.im) = M *ᵥ (fun j ↦ (v j).im) := by
  ext i; simp [mulVec, dotProduct, Complex.im_sum]

private lemma norm_sq_euclideanSpace_eq_re_im_dotProduct {q : Type*} [Fintype q]
    (v : EuclideanSpace ℂ q) :
    ‖v‖ ^ 2 = (fun i ↦ (v.ofLp i).re) ⬝ᵥ (fun i ↦ (v.ofLp i).re) +
      (fun i ↦ (v.ofLp i).im) ⬝ᵥ (fun i ↦ (v.ofLp i).im) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator

/-- **Non-Strict Frequency-Domain $\mathcal{H}_\infty$ Norm Bound from Semidefinite BRL LMI**:
If the closed-loop state matrix $\boldsymbol{M}_{11}$ is Hurwitz stable, $\boldsymbol{X} \ge 0$,
$\gamma > 0$, and `(-brlMatrix ...).PosSemidef`, then the frequency-response matrix satisfies
$\|\boldsymbol{G}(i\omega)\|_2 \le \gamma$ for all $\omega \in \mathbb{R}$, and consequently
`RobustControl.hInftyNorm (closedLoopFreqResponse ...) ≤ γ`. -/
theorem hInftyNorm_freqResponse_le_of_posSemidef_brlMatrix
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hX : X.PosSemidef)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (hHurw : (closedLoopA sys ω_c (auxGainMatrix ω_c K)).IsHurwitzStable)
    (hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef) :
    (∀ ω : ℝ, ‖closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a ω‖ ≤ γ) ∧
      RobustControl.hInftyNorm
        (closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a) ≤ γ := by
  let M11 := closedLoopA sys ω_c (auxGainMatrix ω_c K)
  let M12 := weightedClosedLoopB sys W_d W_a
  let M21 := closedLoopC sys
  have hpt :
      ∀ ω : ℝ, ‖closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a ω‖ ≤ γ := by
    intro ω
    let s : ℂ := Complex.I * (ω : ℂ)
    have hunit : IsUnit (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℂ) -
        M11.map (algebraMap ℝ ℂ)) :=
      isUnit_sub_map_of_isHurwitzStable hHurw (by simp [s])
    have hinv :
        (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℂ) - M11.map (algebraMap ℝ ℂ)) *
          (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℂ) - M11.map (algebraMap ℝ ℂ))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hγ.le fun w ↦ ?_
    let ξ : (n_x ⊕ n_u) → ℂ :=
      (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℂ) - M11.map (algebraMap ℝ ℂ))⁻¹ *ᵥ
        (M12.map (algebraMap ℝ ℂ) *ᵥ w.ofLp)
    have hstate_c :
        M11.map (algebraMap ℝ ℂ) *ᵥ ξ + M12.map (algebraMap ℝ ℂ) *ᵥ w.ofLp = s • ξ := by
      have hmul :
          (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℂ) - M11.map (algebraMap ℝ ℂ)) *ᵥ ξ =
            M12.map (algebraMap ℝ ℂ) *ᵥ w.ofLp := by
        dsimp only [ξ]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      linear_combination -hmul
    have hstate_re :
        M11 *ᵥ (fun i ↦ (ξ i).re) + M12 *ᵥ (fun j ↦ (w.ofLp j).re) =
          s.re • (fun i ↦ (ξ i).re) - s.im • (fun i ↦ (ξ i).im) := by
      rw [← re_map_mulVec, ← re_map_mulVec]
      ext i
      simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (congrFun hstate_c i)
    have hstate_im :
        M11 *ᵥ (fun i ↦ (ξ i).im) + M12 *ᵥ (fun j ↦ (w.ofLp j).im) =
          s.im • (fun i ↦ (ξ i).re) + s.re • (fun i ↦ (ξ i).im) := by
      rw [← im_map_mulVec, ← im_map_mulVec]
      ext i
      simpa [Complex.add_im, Complex.mul_im, add_comm] using
        congrArg Complex.im (congrFun hstate_c i)
    have hfreq := brlMatrix_complex_frequency_bound sys hX ω_c K W_d W_a hγ hBRL
      (by simp [s]) (fun i ↦ (ξ i).re) (fun i ↦ (ξ i).im)
      (fun j ↦ (w.ofLp j).re) (fun j ↦ (w.ofLp j).im) hstate_re hstate_im
    let z : EuclideanSpace ℂ n_z :=
      (closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a ω).toEuclideanLin w
    have hz_eq : z.ofLp = M21.map (algebraMap ℝ ℂ) *ᵥ ξ := by
      simp [z, closedLoopFreqResponse_def, Matrix.freqResponseMatrix_def,
        Matrix.transferMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, ξ, s, M11, M12, M21]
    have hz_norm :
        ‖z‖ ^ 2 = (M21 *ᵥ fun i ↦ (ξ i).re) ⬝ᵥ (M21 *ᵥ fun i ↦ (ξ i).re) +
          (M21 *ᵥ fun i ↦ (ξ i).im) ⬝ᵥ (M21 *ᵥ fun i ↦ (ξ i).im) := by
      rw [norm_sq_euclideanSpace_eq_re_im_dotProduct, hz_eq, re_map_mulVec, im_map_mulVec]
    have hw_norm :
        ‖w‖ ^ 2 = (fun j ↦ (w.ofLp j).re) ⬝ᵥ (fun j ↦ (w.ofLp j).re) +
          (fun j ↦ (w.ofLp j).im) ⬝ᵥ (fun j ↦ (w.ofLp j).im) :=
      norm_sq_euclideanSpace_eq_re_im_dotProduct w
    have hsq : ‖z‖ ^ 2 ≤ (γ * ‖w‖) ^ 2 := by rw [mul_pow, hz_norm, hw_norm]; exact hfreq
    have hle : ‖z‖ ≤ γ * ‖w‖ := by nlinarith [norm_nonneg z, mul_nonneg hγ.le (norm_nonneg w)]
    simpa [z] using hle
  refine ⟨hpt, ?_⟩
  have hbd : BddAbove (Set.range fun ω ↦
      ‖closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a ω‖) :=
    ⟨γ, by rintro _ ⟨ω, rfl⟩; exact hpt ω⟩
  exact (RobustControl.hInftyNorm_le_iff hbd hγ.le).mpr hpt

/-- **Strict Bounded Real Lemma Guarantee (Closed-Loop Hurwitz Stability and Strict
$\mathcal{H}_\infty$ Bound)**:
If $\boldsymbol{X} > 0$, $\gamma > 0$, and `(-brlMatrix ...).PosDef`, then via the diagonal
congruence `posDef_neg_brlMatrix_iff_brlThreeBlockMatrix` and the canonical Bounded Real Lemma
`Matrix.boundedReal_iff_exists_posDef_brlThreeBlockMatrix`, the closed-loop state matrix is
Hurwitz stable, the frequency response is uniformly bounded strictly below $\gamma$, and
`RobustControl.hInftyNorm (closedLoopFreqResponse ...) < γ`. -/
theorem isHurwitzStable_and_hInftyNorm_lt_of_posDef_brlMatrix
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {X : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hX : X.PosDef)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosDef) :
    (closedLoopA sys ω_c (auxGainMatrix ω_c K)).IsHurwitzStable ∧
      (∃ δ ∈ Set.Ioo 0 γ, ∀ ω : ℝ,
        ‖closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a ω‖ ≤ γ - δ) ∧
      RobustControl.hInftyNorm
        (closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a) < γ := by
  have hX_symm : X.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hX.isHermitian.eq]
  have h3 :
      (-Matrix.brlThreeBlockMatrix (closedLoopA sys ω_c (auxGainMatrix ω_c K))
        (weightedClosedLoopB sys W_d W_a) (closedLoopC sys) γ (γ • X)).PosDef :=
    (posDef_neg_brlMatrix_iff_brlThreeBlockMatrix sys hX_symm ω_c K W_d W_a hγ).mp hBRL
  obtain ⟨hHurw, δ, hδ, hbound⟩ :=
    (Matrix.boundedReal_iff_exists_posDef_brlThreeBlockMatrix hγ).mpr ⟨γ • X, hX.smul hγ, h3⟩
  have hbound' :
      ∀ ω : ℝ, ‖closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a ω‖ ≤ γ - δ := by
    intro ω; simpa [closedLoopFreqResponse_def] using hbound ω
  have hle :
      RobustControl.hInftyNorm (closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a) ≤
        γ - δ :=
    (RobustControl.hInftyNorm_le_iff
      ⟨γ - δ, by rintro _ ⟨ω, rfl⟩; exact hbound' ω⟩ (by linarith [hδ.2])).mpr hbound'
  exact ⟨hHurw, ⟨δ, hδ, hbound'⟩, by linarith [hδ.1]⟩
end L2OperatorBounds

end Papers.arxiv_2403_01333
