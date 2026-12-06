module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Engin Danis, Duc P. Truong, Derek
   DeSantis, Mark Petersen, Kim O. Rasmussen, Boian S. Alexandrov, "High-order Tensor-Train
   Finite Volume Method for Shallow Water Equations", arXiv:2408.03483 (v1),
   https://arxiv.org/abs/2408.03483v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03483.ShallowWater
public import Papers.arxiv_2408_03483.FiniteVolumeNondim
public import Papers.arxiv_2408_03483.Reconstruction
public import Papers.arxiv_2408_03483.TensorTrainCore
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tensorized Finite Volume Method and Time Integration in Tensor-Train Format

Formalization under standard Lean axioms of the tensor-train (TT) finite-volume spatial and
temporal discretization for the 2D Shallow Water Equations from Section 4 of `arXiv:2408.03483v1`:

1. **Periodic shift operators & loop-free TT flux divergence (Section 4.1)**: circulant periodic
   shift matrices `periodicShiftMat`, mode-wise TT shift operators `ttShiftX` and `ttShiftY`, group
   and commutation laws, and exact equivalence between loop-indexed finite-volume divergence
   `fvPeriodicFluxDiv2D` and the loop-free TT shift operator form `ttFVFluxDiv2D`.
2. **Linear and nonlinear TT Local Lax–Friedrichs fluxes (Section 4.2)**: linear TT LLF fluxes
   `ttLinearLLFFluxX`/`ttLinearLLFFluxY` with constant wave speed `linearSWEMaxWaveSpeed` and
   exact periodic conservation, plus nonlinear TT LLF fluxes `ttNonlinearLLFFluxXApprox` and
   `ttNonlinearLLFFluxXRounded` using `taylorRecipApprox` / `taylorRecipApproxRounded` with
   quantitative truncation and rounding error bounds.
3. **Core-only TT linear reconstruction (Section 4.3.1)**: periodic circulant stencil matrices
   for `Upwind3` and `Upwind5`, core-only two-step TT reconstructions `ttUpwind3ReconXMinus`,
   `ttUpwind3ReconXPlus`, `ttUpwind5ReconXMinus`, `ttUpwind5ReconXPlus`, core-level commutation,
   rank preservation, and exact entrywise equivalence with 2D dimension-by-dimension
   reconstruction (`upwind3DimByDimXMinus`, `upwind5DimByDimXMinus`, etc.).
4. **TT-WENO cross-interpolation stencils & reshaping (Section 4.3.2)**: 5-cell shift stencil
   extraction `ttStencilX5` and `ttStencilY5`, multi-index reshaping equivalences
   `reshapeRightEquiv` and `reshapeLeftEquiv`, and rank-preserving 3-mode to 2-mode TT reshape
   maps `ttReshapeRight` and `ttReshapeLeft`.
5. **Dynamic $\varepsilon_{TT}$ tolerance & TT-SSP-RK3 time integration (Section 4.4)**:
   `standardEpsTT` and clipped `dynamicEpsTT` (clipping to $10^{-3}$ at $\|u\|_F = 0$ and in the
   $\|u\|_F \to 0^+$ limit), upper-bound, nonnegativity, norm-monotonicity properties, and 3-stage
   `ttSSPRK3Step` matching `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta` when `roundOp = id`
   together with an explicit Lipschitz one-step rounding perturbation bound.

## Main declarations

- **Section 4.1**: `finOfInt`, `periodicShiftMat`, `periodicShiftMat_mulVec`,
  `periodicShiftMat_zero`, `periodicShiftMat_add`, `ttShiftX`, `ttShiftY`, `eval_ttShiftX`,
  `eval_ttShiftY`, `ttShiftX_zero`, `ttShiftY_zero`, `ttShiftX_add`, `ttShiftY_add`,
  `ttShiftX_ttShiftY_comm`, `ttFVFluxDiv2D`, `ttFVFluxDiv2D_eq_fvPeriodicFluxDiv2D`,
  `ttFVFluxDiv2D_eq_forwardShift_of_leftFace`, `sum_periodic_ttFVFluxDiv2D`.
- **Section 4.2**: `ttLinearLLFFluxX`, `ttLinearLLFFluxY`,
  `ttLinearLLFFluxX_eq_laxFriedrichsFlux`, `ttLinearLLFFluxY_eq_laxFriedrichsFlux`,
  `sum_periodic_fvPeriodicFluxDiv2D_ttLinearLLFFlux`, `nonlinearSWEFluxXWithInv`,
  `nonlinearSWEFluxYWithInv`, `ttNonlinearLLFFluxXRounded`, `ttNonlinearLLFFluxXApprox`,
  `abs_ttNonlinearLLFFluxXRounded_sub_laxFriedrichsFlux_le`,
  `abs_ttNonlinearLLFFluxXApprox_sub_laxFriedrichsFlux_le`.
- **Section 4.3.1**: `periodicExtend`, `periodicExtend2D`, `periodicStencil3Mat`,
  `periodicStencil5Mat`, `upwind3Step1MinusMat`, `upwind3Step1PlusMat`, `upwind3Step2Mat`,
  `upwind5Step1MinusMat`, `upwind5Step1PlusMat`, `upwind5Step2Mat`, `ttUpwind3Step1Y`,
  `ttUpwind3ReconXMinus`, `ttUpwind3ReconXPlus`, `ttUpwind5Step1Y`, `ttUpwind5ReconXMinus`,
  `ttUpwind5ReconXPlus`, `ttUpwind3ReconXMinus_comm`, `ttUpwind5ReconXMinus_comm`,
  `eval_ttUpwind3ReconXMinus`, `eval_ttUpwind3ReconXPlus`, `eval_ttUpwind5ReconXMinus`,
  `eval_ttUpwind5ReconXPlus`.
- **Section 4.3.2**: `ttStencilX5`, `ttStencilY5`, `eval_ttStencilX5`, `eval_ttStencilY5`,
  `eval_ttStencilX5_tuple`, `eval_ttStencilY5_tuple`, `idx3D`, `reshapeRightEquiv`,
  `reshapeLeftEquiv`, `ttReshapeRight`, `ttReshapeLeft`, `eval_ttReshapeRight`,
  `eval_ttReshapeLeft`.
- **Section 4.4**: `standardEpsTT`, `dynamicEpsTT`, `dynamicEpsTT_eq_min_standardEpsTT`,
  `dynamicEpsTT_le_thousandth`, `dynamicEpsTT_nonneg`, `dynamicEpsTT_zero_norm`,
  `tendsto_dynamicEpsTT_zero`, `standardEpsTT_anti_norm`, `ttForwardEuler`, `ttSSPRK3Step`,
  `ttSSPRK3Step_id_eq_shuOsherStages`, `norm_ttSSPRK3Step_sub_shuOsherStages_le`.

## Source correspondence

- `text.tex` (`arXiv:2408.03483v1`), Section 4 (lines 451–589):
  - Section 4.1.
  - Section 4.2.
  - Section 4.3.1.
  - Section 4.3.2.
  - Section 4.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_03483

open NumericalAnalysis.FiniteVolume

/-! ### 1. Periodic Shift Operators & Full-Tensor / TT Finite Volume Equivalence (Section 4.1) -/

section PeriodicShiftAndFV

/-- Canonical periodic modular wrap-around map `ℤ → Fin N` for `[NeZero N]`. -/
def finOfInt {N : ℕ} [NeZero N] (k : ℤ) : Fin N :=
  ⟨(k % (N : ℤ)).toNat, by
    have hN : 0 < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hnn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hN.ne'
    have hlt : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k hN
    omega⟩

@[simp, grind =] theorem finOfInt_zero {N : ℕ} [NeZero N] : finOfInt (N := N) 0 = 0 := by
  ext; simp [finOfInt]

@[simp, grind =] theorem finOfInt_natCast {N : ℕ} [NeZero N] (i : Fin N) :
    finOfInt (N := N) (i : ℤ) = i := by
  ext; dsimp [finOfInt]; rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt i.isLt]

theorem finOfInt_add {N : ℕ} [NeZero N] (a b : ℤ) :
    finOfInt (N := N) (a + b) = finOfInt a + finOfInt b := by
  ext
  have hN : 0 < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ha : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a hN.ne'
  have hb : 0 ≤ b % (N : ℤ) := Int.emod_nonneg b hN.ne'
  have hab : 0 ≤ (a + b) % (N : ℤ) := Int.emod_nonneg (a + b) hN.ne'
  simp only [finOfInt, Fin.val_add]
  zify; rw [Int.toNat_of_nonneg hab, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  exact Int.add_emod a b (N : ℤ)

@[simp, grind =] theorem finOfInt_one {N : ℕ} [NeZero N] : finOfInt (N := N) 1 = 1 := by
  ext; dsimp [finOfInt, Fin.val_one]
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, ← Int.natCast_emod, Int.toNat_natCast]

@[simp, grind =] theorem finOfInt_neg_one {N : ℕ} [NeZero N] : finOfInt (N := N) (-1) = -1 := by
  apply add_left_cancel (a := (1 : Fin N))
  rw [← finOfInt_one, ← finOfInt_add, add_neg_cancel, finOfInt_zero, add_neg_cancel]

/-- Periodic circulant shift matrix $T^k$ on `Fin N` mapping $u_i \mapsto u_{i+k}$. -/
def periodicShiftMat {N : ℕ} [NeZero N] (k : ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = i + finOfInt k then 1 else 0

theorem periodicShiftMat_def {N : ℕ} [NeZero N] (k : ℤ) :
    periodicShiftMat (N := N) k =
      Matrix.of fun i j ↦ if j = i + finOfInt k then 1 else 0 := by rfl

@[simp, grind =] theorem periodicShiftMat_apply {N : ℕ} [NeZero N] (k : ℤ) (i j : Fin N) :
    periodicShiftMat k i j = if j = i + finOfInt k then 1 else 0 := by rfl

/-- Applying `periodicShiftMat k` to a grid vector `u` shifts the index forward by `k mod N`. -/
@[simp, grind =] theorem periodicShiftMat_mulVec {N : ℕ} [NeZero N] (k : ℤ)
    (u : Fin N → ℝ) (i : Fin N) : (periodicShiftMat k).mulVec u i = u (i + finOfInt k) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [periodicShiftMat_apply, ite_mul, one_mul, zero_mul]
  simp

/-- Zero shift equals the identity matrix. -/
@[simp, grind =] theorem periodicShiftMat_zero {N : ℕ} [NeZero N] :
    periodicShiftMat (N := N) 0 = 1 := by
  ext i j; simp [periodicShiftMat_apply, Matrix.one_apply, eq_comm]

/-- Periodic shift matrices form an additive-to-multiplicative homomorphism on `ℤ`. -/
theorem periodicShiftMat_add {N : ℕ} [NeZero N] (a b : ℤ) :
    periodicShiftMat (N := N) (a + b) = periodicShiftMat a * periodicShiftMat b := by
  ext i j; rw [Matrix.mul_apply]
  simp only [periodicShiftMat_apply, finOfInt_add, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (i + finOfInt a)]
  simp only [Finset.mem_univ, ↓reduceIte, add_assoc]

/-- Inverse law `periodicShiftMat k * periodicShiftMat (-k) = 1`. -/
theorem periodicShiftMat_mul_neg {N : ℕ} [NeZero N] (k : ℤ) :
    periodicShiftMat (N := N) k * periodicShiftMat (-k) = 1 := by
  rw [← periodicShiftMat_add, add_neg_cancel, periodicShiftMat_zero]

/-- Entrywise evaluation of `T.mapCore 0 A` on a 2-mode tensor train. -/
theorem eval_mapCore_zero {Nx Ny : ℕ} {r : Fin 3 → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (A : Matrix (Fin Nx) (Fin Nx) ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    (T.mapCore (0 : Fin 2) A).eval (idx2D i j) = ∑ s : Fin Nx, A i s * T.eval (idx2D s j) := by
  rw [TensorTrain.TTDecomposition.eval_mapCore T (0 : Fin 2)
    (A : Matrix (Fin (![Nx, Ny] 0)) (Fin (![Nx, Ny] 0)) ℝ)]
  refine (Matrix.modeEndo_apply (0 : Fin 2)
    (A : Matrix (Fin (![Nx, Ny] 0)) (Fin (![Nx, Ny] 0)) ℝ) T.eval (idx2D i j)).trans
    (Finset.sum_congr rfl fun s _ ↦ ?_)
  simp only [idx2D_zero]
  congr 2; ext p; fin_cases p
  · simp only [Fin.zero_eta, Function.update_self]
    exact congr_arg Fin.val (idx2D_zero (s : Fin Nx) j).symm
  · simp only [Fin.mk_one, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), idx2D_one i j]
    exact congr_arg Fin.val (idx2D_one (s : Fin Nx) j).symm

/-- Entrywise evaluation of `T.mapCore 1 B` on a 2-mode tensor train. -/
theorem eval_mapCore_one {Nx Ny : ℕ} {r : Fin 3 → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (B : Matrix (Fin Ny) (Fin Ny) ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    (T.mapCore (1 : Fin 2) B).eval (idx2D i j) = ∑ t : Fin Ny, B j t * T.eval (idx2D i t) := by
  rw [TensorTrain.TTDecomposition.eval_mapCore T (1 : Fin 2)
    (B : Matrix (Fin (![Nx, Ny] 1)) (Fin (![Nx, Ny] 1)) ℝ)]
  refine (Matrix.modeEndo_apply (1 : Fin 2)
    (B : Matrix (Fin (![Nx, Ny] 1)) (Fin (![Nx, Ny] 1)) ℝ) T.eval (idx2D i j)).trans
    (Finset.sum_congr rfl fun t _ ↦ ?_)
  simp only [idx2D_one]
  congr 2; ext p; fin_cases p
  · simp only [Fin.zero_eta, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), idx2D_zero i j]
    exact congr_arg Fin.val (idx2D_zero i (t : Fin Ny)).symm
  · simp only [Fin.mk_one, Function.update_self]
    exact congr_arg Fin.val (idx2D_one i (t : Fin Ny)).symm

/-- Core-level commutation of mode-`0` and mode-`1` linear actions on a 2-mode TT. -/
theorem mapCore_comm {Nx Ny : ℕ} {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ)
    (A : Matrix (Fin (![Nx, Ny] 0)) (Fin (![Nx, Ny] 0)) ℝ)
    (B : Matrix (Fin (![Nx, Ny] 1)) (Fin (![Nx, Ny] 1)) ℝ) :
    (T.mapCore (1 : Fin 2) B).mapCore (0 : Fin 2) A =
      (T.mapCore (0 : Fin 2) A).mapCore (1 : Fin 2) B := by
  ext p α s β; fin_cases p <;> dsimp only <;>
    rw [← TensorTrain.TTDecomposition.slice_apply, ← TensorTrain.TTDecomposition.slice_apply] <;>
    simp only [Fin.zero_eta, Fin.mk_one]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_same,
      TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (0 : Fin 2) ≠ 1),
      TensorTrain.TTDecomposition.slice_mapCore_same]
    simp_rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (0 : Fin 2) ≠ 1)]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (1 : Fin 2) ≠ 0),
      TensorTrain.TTDecomposition.slice_mapCore_same,
      TensorTrain.TTDecomposition.slice_mapCore_same]
    simp_rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (1 : Fin 2) ≠ 0)]

/-- Mode-`0` ($x$-direction) periodic TT shift operator $T_x^k$ preserving TT bond ranks. -/
def ttShiftX {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (k : ℤ) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  T.mapCore (0 : Fin 2) (periodicShiftMat (N := Nx) k)

/-- Mode-`1` ($y$-direction) periodic TT shift operator $T_y^k$ preserving TT bond ranks. -/
def ttShiftY {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (k : ℤ) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  T.mapCore (1 : Fin 2) (periodicShiftMat (N := Ny) k)

theorem ttShiftX_def {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (k : ℤ) :
    ttShiftX T k = T.mapCore (0 : Fin 2) (periodicShiftMat (N := Nx) k) := by rfl

theorem ttShiftY_def {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (k : ℤ) :
    ttShiftY T k = T.mapCore (1 : Fin 2) (periodicShiftMat (N := Ny) k) := by rfl

@[simp, grind =] theorem eval_ttShiftX {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (k : ℤ) (i : Fin Nx) (j : Fin Ny) :
    (ttShiftX T k).eval (idx2D i j) = T.eval (idx2D (i + finOfInt k) j) := by
  rw [ttShiftX_def, eval_mapCore_zero]
  simp only [periodicShiftMat_apply, ite_mul, one_mul, zero_mul]
  simp

@[simp, grind =] theorem eval_ttShiftY {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (k : ℤ) (i : Fin Nx) (j : Fin Ny) :
    (ttShiftY T k).eval (idx2D i j) = T.eval (idx2D i (j + finOfInt k)) := by
  rw [ttShiftY_def, eval_mapCore_one]
  simp only [periodicShiftMat_apply, ite_mul, one_mul, zero_mul]
  simp

private lemma mapCore_zero_one {Nx Ny : ℕ} {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) :
    T.mapCore (0 : Fin 2) (1 : Matrix (Fin (![Nx, Ny] 0)) (Fin (![Nx, Ny] 0)) ℝ) = T := by
  ext p α s β; fin_cases p <;> dsimp only <;>
    simp only [← TensorTrain.TTDecomposition.slice_apply, Fin.zero_eta, Fin.mk_one]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_same]
    simp_rw [Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (1 : Fin 2) ≠ 0)]

private lemma mapCore_one_one {Nx Ny : ℕ} {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) :
    T.mapCore (1 : Fin 2) (1 : Matrix (Fin (![Nx, Ny] 1)) (Fin (![Nx, Ny] 1)) ℝ) = T := by
  ext p α s β; fin_cases p <;> dsimp only <;>
    simp only [← TensorTrain.TTDecomposition.slice_apply, Fin.zero_eta, Fin.mk_one]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (0 : Fin 2) ≠ 1)]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_same]
    simp_rw [Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma mapCore_zero_mul {Nx Ny : ℕ} {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ)
    (A B : Matrix (Fin (![Nx, Ny] 0)) (Fin (![Nx, Ny] 0)) ℝ) :
    (T.mapCore (0 : Fin 2) B).mapCore (0 : Fin 2) A = T.mapCore (0 : Fin 2) (A * B) := by
  ext p α s β; fin_cases p <;> dsimp only <;>
    simp only [← TensorTrain.TTDecomposition.slice_apply, Fin.zero_eta, Fin.mk_one]
  · simp only [TensorTrain.TTDecomposition.slice_mapCore_same, Matrix.mul_apply,
      Finset.smul_sum, Finset.sum_smul, smul_smul, Matrix.sum_apply]
    rw [Finset.sum_comm]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (1 : Fin 2) ≠ 0),
      TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (1 : Fin 2) ≠ 0),
      TensorTrain.TTDecomposition.slice_mapCore_ne T (by decide : (1 : Fin 2) ≠ 0)]

private lemma mapCore_one_mul {Nx Ny : ℕ} {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ)
    (A B : Matrix (Fin (![Nx, Ny] 1)) (Fin (![Nx, Ny] 1)) ℝ) :
    (T.mapCore (1 : Fin 2) B).mapCore (1 : Fin 2) A = T.mapCore (1 : Fin 2) (A * B) := by
  ext p α s β; fin_cases p <;> dsimp only <;>
    simp only [← TensorTrain.TTDecomposition.slice_apply, Fin.zero_eta, Fin.mk_one]
  · rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (0 : Fin 2) ≠ 1),
      TensorTrain.TTDecomposition.slice_mapCore_ne _ (by decide : (0 : Fin 2) ≠ 1),
      TensorTrain.TTDecomposition.slice_mapCore_ne T (by decide : (0 : Fin 2) ≠ 1)]
  · simp only [TensorTrain.TTDecomposition.slice_mapCore_same, Matrix.mul_apply,
      Finset.smul_sum, Finset.sum_smul, smul_smul, Matrix.sum_apply]
    rw [Finset.sum_comm]

@[simp, grind =] theorem ttShiftX_zero {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) : ttShiftX T 0 = T := by
  rw [ttShiftX_def, periodicShiftMat_zero]; exact mapCore_zero_one T

@[simp, grind =] theorem ttShiftY_zero {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) : ttShiftY T 0 = T := by
  rw [ttShiftY_def, periodicShiftMat_zero]; exact mapCore_one_one T

/-- Composition law `ttShiftX (ttShiftX T a) b = ttShiftX T (a + b)` at the TT core level. -/
theorem ttShiftX_add {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (a b : ℤ) :
    ttShiftX (ttShiftX T a) b = ttShiftX T (a + b) := by
  rw [ttShiftX_def, ttShiftX_def, ttShiftX_def,
    mapCore_zero_mul T (periodicShiftMat (N := Nx) b) (periodicShiftMat (N := Nx) a)]
  congr 1; exact (periodicShiftMat_add (N := Nx) b a).symm.trans (by rw [add_comm])

/-- Composition law `ttShiftY (ttShiftY T a) b = ttShiftY T (a + b)` at the TT core level. -/
theorem ttShiftY_add {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (a b : ℤ) :
    ttShiftY (ttShiftY T a) b = ttShiftY T (a + b) := by
  rw [ttShiftY_def, ttShiftY_def, ttShiftY_def,
    mapCore_one_mul T (periodicShiftMat (N := Ny) b) (periodicShiftMat (N := Ny) a)]
  congr 1; exact (periodicShiftMat_add (N := Ny) b a).symm.trans (by rw [add_comm])

/-- $x$- and $y$-direction TT shift operators commute at the core level. -/
theorem ttShiftX_ttShiftY_comm {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (kx ky : ℤ) :
    ttShiftX (ttShiftY T ky) kx = ttShiftY (ttShiftX T kx) ky := by
  rw [ttShiftX_def, ttShiftY_def, ttShiftX_def, ttShiftY_def]
  exact mapCore_comm T _ _

/-- Loop-free TT finite-volume flux divergence
$\frac{1}{\Delta x}(1 - T_x^{-1})\widehat{\mathbf{F}}_{TT} +
\frac{1}{\Delta y}(1 - T_y^{-1})\widehat{\mathbf{G}}_{TT}$
matching `fvPeriodicFluxDiv2D`. -/
noncomputable def ttFVFluxDiv2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {rF rG : Fin 3 → Fin 3 → ℕ}
    [∀ q, NeZero (rF q 0)] [∀ q, NeZero (rF q (Fin.last 2))]
    [∀ q, NeZero (rG q 0)] [∀ q, NeZero (rG q (Fin.last 2))]
    (dx dy : ℝ)
    (FhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rF q) ℝ)
    (GhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rG q) ℝ)
    (i : Fin Nx) (j : Fin Ny) : Fin 3 → ℝ :=
  fun q ↦
    dx⁻¹ * ((FhatTT q).eval (idx2D i j) - (ttShiftX (FhatTT q) (-1)).eval (idx2D i j)) +
      dy⁻¹ * ((GhatTT q).eval (idx2D i j) - (ttShiftY (GhatTT q) (-1)).eval (idx2D i j))

theorem ttFVFluxDiv2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {rF rG : Fin 3 → Fin 3 → ℕ}
    [∀ q, NeZero (rF q 0)] [∀ q, NeZero (rF q (Fin.last 2))]
    [∀ q, NeZero (rG q 0)] [∀ q, NeZero (rG q (Fin.last 2))]
    (dx dy : ℝ)
    (FhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rF q) ℝ)
    (GhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rG q) ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    ttFVFluxDiv2D dx dy FhatTT GhatTT i j = fun q ↦
      dx⁻¹ * ((FhatTT q).eval (idx2D i j) - (ttShiftX (FhatTT q) (-1)).eval (idx2D i j)) +
        dy⁻¹ * ((GhatTT q).eval (idx2D i j) - (ttShiftY (GhatTT q) (-1)).eval (idx2D i j)) := by rfl

/-- **Exact Equivalence of Loop-Indexed and TT Flux Divergence**:
when `FhatTT` and `GhatTT` evaluate to `Fhat` and `Ghat`, `ttFVFluxDiv2D` coincides entrywise
with `fvPeriodicFluxDiv2D`. -/
theorem ttFVFluxDiv2D_eq_fvPeriodicFluxDiv2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {rF rG : Fin 3 → Fin 3 → ℕ}
    [∀ q, NeZero (rF q 0)] [∀ q, NeZero (rF q (Fin.last 2))]
    [∀ q, NeZero (rG q 0)] [∀ q, NeZero (rG q (Fin.last 2))]
    (dx dy : ℝ)
    (FhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rF q) ℝ)
    (GhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rG q) ℝ)
    (Fhat Ghat : Fin Nx → Fin Ny → Fin 3 → ℝ)
    (hF : ∀ i j q, (FhatTT q).eval (idx2D i j) = Fhat i j q)
    (hG : ∀ i j q, (GhatTT q).eval (idx2D i j) = Ghat i j q)
    (i : Fin Nx) (j : Fin Ny) :
    ttFVFluxDiv2D dx dy FhatTT GhatTT i j = fvPeriodicFluxDiv2D dx dy Fhat Ghat i j := by
  ext q
  simp only [ttFVFluxDiv2D_def, eval_ttShiftX, eval_ttShiftY, finOfInt_neg_one, ← sub_eq_add_neg,
    hF, hG, fvPeriodicFluxDiv2D_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- **Left-Face Forward-Shift Form**: when `FhatLeftTT` and
`GhatLeftTT` store the left/bottom interface fluxes $\widehat{F}_{i-1/2,j}$ and
$\widehat{G}_{i,j-1/2}$, applying $(T_x^1 - 1)/\Delta x + (T_y^1 - 1)/\Delta y$ recovers
`fvPeriodicFluxDiv2D`. -/
theorem ttFVFluxDiv2D_eq_forwardShift_of_leftFace {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {rF rG : Fin 3 → Fin 3 → ℕ}
    [∀ q, NeZero (rF q 0)] [∀ q, NeZero (rF q (Fin.last 2))]
    [∀ q, NeZero (rG q 0)] [∀ q, NeZero (rG q (Fin.last 2))]
    (dx dy : ℝ)
    (FhatLeftTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rF q) ℝ)
    (GhatLeftTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rG q) ℝ)
    (Fhat Ghat : Fin Nx → Fin Ny → Fin 3 → ℝ)
    (hF : ∀ i j q, (FhatLeftTT q).eval (idx2D i j) = Fhat (i - 1) j q)
    (hG : ∀ i j q, (GhatLeftTT q).eval (idx2D i j) = Ghat i (j - 1) q)
    (i : Fin Nx) (j : Fin Ny) (q : Fin 3) :
    dx⁻¹ * ((ttShiftX (FhatLeftTT q) 1).eval (idx2D i j) - (FhatLeftTT q).eval (idx2D i j)) +
      dy⁻¹ * ((ttShiftY (GhatLeftTT q) 1).eval (idx2D i j) - (GhatLeftTT q).eval (idx2D i j)) =
      fvPeriodicFluxDiv2D dx dy Fhat Ghat i j q := by
  simp only [eval_ttShiftX, eval_ttShiftY, finOfInt_one, hF, hG, add_sub_cancel_right,
    fvPeriodicFluxDiv2D_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- Exact discrete conservation of `ttFVFluxDiv2D` over any doubly periodic mesh. -/
theorem sum_periodic_ttFVFluxDiv2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {rF rG : Fin 3 → Fin 3 → ℕ}
    [∀ q, NeZero (rF q 0)] [∀ q, NeZero (rF q (Fin.last 2))]
    [∀ q, NeZero (rG q 0)] [∀ q, NeZero (rG q (Fin.last 2))]
    (dx dy : ℝ)
    (FhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rF q) ℝ)
    (GhatTT : (q : Fin 3) → TensorTrain.TTDecomposition 2 ![Nx, Ny] (rG q) ℝ) :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ttFVFluxDiv2D dx dy FhatTT GhatTT i j) = 0 := by
  let Fhat : Fin Nx → Fin Ny → Fin 3 → ℝ := fun i j q ↦ (FhatTT q).eval (idx2D i j)
  let Ghat : Fin Nx → Fin Ny → Fin 3 → ℝ := fun i j q ↦ (GhatTT q).eval (idx2D i j)
  have heq : ∀ i j, ttFVFluxDiv2D dx dy FhatTT GhatTT i j =
      fvPeriodicFluxDiv2D dx dy Fhat Ghat i j := fun i j ↦
    ttFVFluxDiv2D_eq_fvPeriodicFluxDiv2D dx dy FhatTT GhatTT Fhat Ghat
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) i j
  simp_rw [heq]; exact sum_periodic_fvPeriodicFluxDiv2D dx dy Fhat Ghat

end PeriodicShiftAndFV

/-! ### 2. Linear and Nonlinear TT Local Lax–Friedrichs Fluxes (Section 4.2) -/

section TensorTrainLLF

/-- Linear SWE TT Local Lax–Friedrichs $x$-flux using constant wave speed $\lambda_F = \sqrt{gH}$
and direct physical flux evaluation without cross interpolation. -/
noncomputable def ttLinearLLFFluxX {Nx Ny : ℕ} (H g : ℝ)
    (UMinus UPlus : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) •
    (linearSWEFluxX H g (fun q ↦ UMinus q i j) + linearSWEFluxX H g (fun q ↦ UPlus q i j) -
      linearSWEMaxWaveSpeed g H • ((fun q ↦ UPlus q i j) - (fun q ↦ UMinus q i j)))

/-- Linear SWE TT Local Lax–Friedrichs $y$-flux using constant wave speed $\lambda_G = \sqrt{gH}$.
-/
noncomputable def ttLinearLLFFluxY {Nx Ny : ℕ} (H g : ℝ)
    (UMinus UPlus : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) •
    (linearSWEFluxY H g (fun q ↦ UMinus q i j) + linearSWEFluxY H g (fun q ↦ UPlus q i j) -
      linearSWEMaxWaveSpeed g H • ((fun q ↦ UPlus q i j) - (fun q ↦ UMinus q i j)))

theorem ttLinearLLFFluxX_def {Nx Ny : ℕ} (H g : ℝ)
    (UMinus UPlus : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) :
    ttLinearLLFFluxX H g UMinus UPlus i j =
      (1 / 2 : ℝ) •
        (linearSWEFluxX H g (fun q ↦ UMinus q i j) + linearSWEFluxX H g (fun q ↦ UPlus q i j) -
          linearSWEMaxWaveSpeed g H • ((fun q ↦ UPlus q i j) - (fun q ↦ UMinus q i j))) := by rfl

theorem ttLinearLLFFluxY_def {Nx Ny : ℕ} (H g : ℝ)
    (UMinus UPlus : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) :
    ttLinearLLFFluxY H g UMinus UPlus i j =
      (1 / 2 : ℝ) •
        (linearSWEFluxY H g (fun q ↦ UMinus q i j) + linearSWEFluxY H g (fun q ↦ UPlus q i j) -
          linearSWEMaxWaveSpeed g H • ((fun q ↦ UPlus q i j) - (fun q ↦ UMinus q i j))) := by rfl

/-- Exact match between `ttLinearLLFFluxX` and `laxFriedrichsFlux` with speed `√(g H)`. -/
theorem ttLinearLLFFluxX_eq_laxFriedrichsFlux {Nx Ny : ℕ} (H g : ℝ)
    (UMinus UPlus : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) :
    ttLinearLLFFluxX H g UMinus UPlus i j =
      laxFriedrichsFlux (linearSWEFluxX H g) (linearSWEMaxWaveSpeed g H)
        (fun q ↦ UMinus q i j) (fun q ↦ UPlus q i j) := by rfl

/-- Exact match between `ttLinearLLFFluxY` and `laxFriedrichsFlux` with speed `√(g H)`. -/
theorem ttLinearLLFFluxY_eq_laxFriedrichsFlux {Nx Ny : ℕ} (H g : ℝ)
    (UMinus UPlus : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) :
    ttLinearLLFFluxY H g UMinus UPlus i j =
      laxFriedrichsFlux (linearSWEFluxY H g) (linearSWEMaxWaveSpeed g H)
        (fun q ↦ UMinus q i j) (fun q ↦ UPlus q i j) := by rfl

@[simp, grind =] theorem ttLinearLLFFluxX_self {Nx Ny : ℕ} (H g : ℝ)
    (U : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) :
    ttLinearLLFFluxX H g U U i j = linearSWEFluxX H g (fun q ↦ U q i j) :=
  laxFriedrichsFlux_self _ _ _

@[simp, grind =] theorem ttLinearLLFFluxY_self {Nx Ny : ℕ} (H g : ℝ)
    (U : Fin 3 → (Fin Nx → Fin Ny → ℝ)) (i : Fin Nx) (j : Fin Ny) :
    ttLinearLLFFluxY H g U U i j = linearSWEFluxY H g (fun q ↦ U q i j) :=
  laxFriedrichsFlux_self _ _ _

/-- Exact discrete conservation of mass and momentum on a periodic grid for linear TT LLF fluxes.
-/
theorem sum_periodic_fvPeriodicFluxDiv2D_ttLinearLLFFlux {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy H g : ℝ) (UXMinus UXPlus UYMinus UYPlus : Fin 3 → (Fin Nx → Fin Ny → ℝ)) :
    (∑ i : Fin Nx, ∑ j : Fin Ny,
      fvPeriodicFluxDiv2D dx dy (ttLinearLLFFluxX H g UXMinus UXPlus)
        (ttLinearLLFFluxY H g UYMinus UYPlus) i j) = 0 :=
  sum_periodic_fvPeriodicFluxDiv2D dx dy _ _

/-- Nonlinear SWE physical $x$-flux evaluated with a supplied reciprocal depth `invH ≈ 1 / U 0`. -/
noncomputable def nonlinearSWEFluxXWithInv (g invH : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sweVec (U 1) (U 1 ^ 2 * invH + (1 / 2) * g * U 0 ^ 2) (U 1 * U 2 * invH)

/-- Nonlinear SWE physical $y$-flux evaluated with a supplied reciprocal depth `invH ≈ 1 / U 0`. -/
noncomputable def nonlinearSWEFluxYWithInv (g invH : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sweVec (U 2) (U 1 * U 2 * invH) (U 2 ^ 2 * invH + (1 / 2) * g * U 0 ^ 2)

theorem nonlinearSWEFluxXWithInv_def (g invH : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxXWithInv g invH U =
      sweVec (U 1) (U 1 ^ 2 * invH + (1 / 2) * g * U 0 ^ 2) (U 1 * U 2 * invH) := by rfl

theorem nonlinearSWEFluxYWithInv_def (g invH : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxYWithInv g invH U =
      sweVec (U 2) (U 1 * U 2 * invH) (U 2 ^ 2 * invH + (1 / 2) * g * U 0 ^ 2) := by rfl

/-- When `invH = (U 0)⁻¹`, `nonlinearSWEFluxXWithInv` equals exact `nonlinearSWEFluxX`. -/
@[simp, grind =] theorem nonlinearSWEFluxXWithInv_inv_eq (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxXWithInv g (U 0)⁻¹ U = nonlinearSWEFluxX g U := by
  rw [nonlinearSWEFluxXWithInv_def, nonlinearSWEFluxX_def, sweVec_ext_iff]; simp [div_eq_mul_inv]

/-- When `invH = (U 0)⁻¹`, `nonlinearSWEFluxYWithInv` equals exact `nonlinearSWEFluxY`. -/
@[simp, grind =] theorem nonlinearSWEFluxYWithInv_inv_eq (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxYWithInv g (U 0)⁻¹ U = nonlinearSWEFluxY g U := by
  rw [nonlinearSWEFluxYWithInv_def, nonlinearSWEFluxY_def, sweVec_ext_iff]; simp [div_eq_mul_inv]

/-- Nonlinear TT LLF $x$-flux computed with `K`-step rounded Taylor reciprocal
`taylorRecipApproxRounded`. -/
noncomputable def ttNonlinearLLFFluxXRounded {ι : Type*} [Fintype ι]
    (roundOp : (ι → ℝ) → (ι → ℝ)) (g : ℝ) (K : ℕ) (lam : ι → ℝ)
    (UMinus UPlus : Fin 3 → (ι → ℝ)) (idx : ι) : Fin 3 → ℝ :=
  let invHMinus := taylorRecipApproxRounded roundOp (UMinus 0) K idx
  let invHPlus := taylorRecipApproxRounded roundOp (UPlus 0) K idx
  (1 / 2 : ℝ) •
    (nonlinearSWEFluxXWithInv g invHMinus (fun q ↦ UMinus q idx) +
      nonlinearSWEFluxXWithInv g invHPlus (fun q ↦ UPlus q idx) -
      lam idx • ((fun q ↦ UPlus q idx) - (fun q ↦ UMinus q idx)))

/-- Nonlinear TT LLF $x$-flux computed with exact `K`-step Taylor reciprocal `taylorRecipApprox`.
-/
noncomputable def ttNonlinearLLFFluxXApprox {ι : Type*} [Fintype ι]
    (g : ℝ) (K : ℕ) (lam : ι → ℝ)
    (UMinus UPlus : Fin 3 → (ι → ℝ)) (idx : ι) : Fin 3 → ℝ :=
  ttNonlinearLLFFluxXRounded id g K lam UMinus UPlus idx

theorem ttNonlinearLLFFluxXRounded_def {ι : Type*} [Fintype ι]
    (roundOp : (ι → ℝ) → (ι → ℝ)) (g : ℝ) (K : ℕ) (lam : ι → ℝ)
    (UMinus UPlus : Fin 3 → (ι → ℝ)) (idx : ι) :
    ttNonlinearLLFFluxXRounded roundOp g K lam UMinus UPlus idx =
      (1 / 2 : ℝ) •
        (nonlinearSWEFluxXWithInv g (taylorRecipApproxRounded roundOp (UMinus 0) K idx)
            (fun q ↦ UMinus q idx) +
          nonlinearSWEFluxXWithInv g (taylorRecipApproxRounded roundOp (UPlus 0) K idx)
            (fun q ↦ UPlus q idx) -
          lam idx • ((fun q ↦ UPlus q idx) - (fun q ↦ UMinus q idx))) := by rfl

@[simp, grind =] theorem ttNonlinearLLFFluxXApprox_eq_rounded_id {ι : Type*} [Fintype ι]
    (g : ℝ) (K : ℕ) (lam : ι → ℝ) (UMinus UPlus : Fin 3 → (ι → ℝ)) (idx : ι) :
    ttNonlinearLLFFluxXApprox g K lam UMinus UPlus idx =
      ttNonlinearLLFFluxXRounded id g K lam UMinus UPlus idx := by rfl

/-- **Quantitative Truncation and Rounding Error Bound for Nonlinear TT LLF Flux**: when both
left and right layer thicknesses satisfy $h^\pm = H + \eta^\pm$ with mean $H > 0$, zero-sum
perturbations $|\eta^\pm| \le \rho H$, and rounding error $\le \delta$ ($\rho + \delta < 1$), the
mass component is exact (`0` error) and momentum components obey an explicit Taylor + rounding
error bound relative to exact `laxFriedrichsFlux (nonlinearSWEFluxX g)`. -/
theorem abs_ttNonlinearLLFFluxXRounded_sub_laxFriedrichsFlux_le {ι : Type*} [Fintype ι]
    [Nonempty ι] {roundOp : (ι → ℝ) → (ι → ℝ)} {g H ρ δ : ℝ}
    {ηMinus ηPlus : ι → ℝ} (hH : 0 < H) (hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ) (hρδ : ρ + δ < 1)
    (hηM_sum : ∑ j : ι, ηMinus j = 0) (hηP_sum : ∑ j : ι, ηPlus j = 0)
    (hηM_amp : ∀ j : ι, |ηMinus j| ≤ ρ * H) (hηP_amp : ∀ j : ι, |ηPlus j| ≤ ρ * H)
    (hround : ∀ (z : ι → ℝ) (j : ι), |roundOp z j - z j| ≤ δ)
    (lam : ι → ℝ) (UMinus UPlus : Fin 3 → (ι → ℝ))
    (hUM0 : UMinus 0 = fun j ↦ H + ηMinus j) (hUP0 : UPlus 0 = fun j ↦ H + ηPlus j)
    (K : ℕ) (idx : ι) :
    let errBound := ((1 - ρ) * H)⁻¹ * ρ ^ (K + 1) +
      ((K : ℝ) + (K : ℝ) / (1 - (ρ + δ)) + 1 / (1 - (ρ + δ)) ^ 2) * δ / H
    let Fapprox := ttNonlinearLLFFluxXRounded roundOp g K lam UMinus UPlus idx
    let Fexact := laxFriedrichsFlux (nonlinearSWEFluxX g) (lam idx)
      (fun q ↦ UMinus q idx) (fun q ↦ UPlus q idx)
    |Fapprox 0 - Fexact 0| = 0 ∧
      |Fapprox 1 - Fexact 1| ≤
        (1 / 2) * (UMinus 1 idx ^ 2 + UPlus 1 idx ^ 2) * errBound ∧
      |Fapprox 2 - Fexact 2| ≤
        (1 / 2) * (|UMinus 1 idx * UMinus 2 idx| + |UPlus 1 idx * UPlus 2 idx|) * errBound := by
  intro errBound Fapprox Fexact
  have hmeanM : tensorMean (UMinus 0) = H := by
    rw [hUM0]; exact tensorMean_shallowWaterDepth hηM_sum
  have hmeanP : tensorMean (UPlus 0) = H := by
    rw [hUP0]; exact tensorMean_shallowWaterDepth hηP_sum
  have herrM : |taylorRecipApproxRounded roundOp (UMinus 0) K idx - (UMinus 0 idx)⁻¹| ≤
      errBound := by
    have hb := abs_taylorRecipApproxRounded_sub_inv_le_of_add_lt_one (roundOp := roundOp)
      (x := UMinus 0) (by rwa [hmeanM]) hρ0 hδ hρδ
      (fun j ↦ by rw [hmeanM, hUM0]; dsimp only; rw [add_sub_cancel_left]; exact hηM_amp j)
      hround K idx
    simpa [errBound, hmeanM] using hb
  have herrP : |taylorRecipApproxRounded roundOp (UPlus 0) K idx - (UPlus 0 idx)⁻¹| ≤
      errBound := by
    have hb := abs_taylorRecipApproxRounded_sub_inv_le_of_add_lt_one (roundOp := roundOp)
      (x := UPlus 0) (by rwa [hmeanP]) hρ0 hδ hρδ
      (fun j ↦ by rw [hmeanP, hUP0]; dsimp only; rw [add_sub_cancel_left]; exact hηP_amp j)
      hround K idx
    simpa [errBound, hmeanP] using hb
  refine ⟨?_, ?_, ?_⟩
  · simp [Fapprox, Fexact, ttNonlinearLLFFluxXRounded, laxFriedrichsFlux_def,
      nonlinearSWEFluxXWithInv]
  · have hdiff1 : Fapprox 1 - Fexact 1 = (1 / 2) *
        (UMinus 1 idx ^ 2 *
            (taylorRecipApproxRounded roundOp (UMinus 0) K idx - (UMinus 0 idx)⁻¹) +
          UPlus 1 idx ^ 2 *
            (taylorRecipApproxRounded roundOp (UPlus 0) K idx - (UPlus 0 idx)⁻¹)) := by
      simp only [Fapprox, Fexact, ttNonlinearLLFFluxXRounded, laxFriedrichsFlux_def,
        nonlinearSWEFluxXWithInv, nonlinearSWEFluxX_one_idx, Pi.smul_apply, Pi.sub_apply,
        Pi.add_apply, smul_eq_mul, sweVec_one, div_eq_mul_inv]
      ring
    rw [hdiff1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |UMinus 1 idx ^ 2 * _ + UPlus 1 idx ^ 2 * _|
        ≤ (1 / 2) * (|UMinus 1 idx ^ 2 * _| + |UPlus 1 idx ^ 2 * _|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ = (1 / 2) * (UMinus 1 idx ^ 2 * |_| + UPlus 1 idx ^ 2 * |_|) := by
          simp only [abs_mul, abs_sq]
      _ ≤ (1 / 2) * (UMinus 1 idx ^ 2 * errBound + UPlus 1 idx ^ 2 * errBound) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left herrM (sq_nonneg _))
            (mul_le_mul_of_nonneg_left herrP (sq_nonneg _))) (by norm_num)
      _ = (1 / 2) * (UMinus 1 idx ^ 2 + UPlus 1 idx ^ 2) * errBound := by ring
  · have hdiff2 : Fapprox 2 - Fexact 2 = (1 / 2) *
        (UMinus 1 idx * UMinus 2 idx *
            (taylorRecipApproxRounded roundOp (UMinus 0) K idx - (UMinus 0 idx)⁻¹) +
          UPlus 1 idx * UPlus 2 idx *
            (taylorRecipApproxRounded roundOp (UPlus 0) K idx - (UPlus 0 idx)⁻¹)) := by
      simp only [Fapprox, Fexact, ttNonlinearLLFFluxXRounded, laxFriedrichsFlux_def,
        nonlinearSWEFluxXWithInv, nonlinearSWEFluxX_two_idx, Pi.smul_apply, Pi.sub_apply,
        Pi.add_apply, smul_eq_mul, sweVec_two, div_eq_mul_inv]
      ring
    rw [hdiff2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |UMinus 1 idx * UMinus 2 idx * _ + UPlus 1 idx * UPlus 2 idx * _|
        ≤ (1 / 2) * (|UMinus 1 idx * UMinus 2 idx * _| + |UPlus 1 idx * UPlus 2 idx * _|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ = (1 / 2) * (|UMinus 1 idx * UMinus 2 idx| * |_| +
            |UPlus 1 idx * UPlus 2 idx| * |_|) := by
          simp only [abs_mul]
      _ ≤ (1 / 2) * (|UMinus 1 idx * UMinus 2 idx| * errBound +
            |UPlus 1 idx * UPlus 2 idx| * errBound) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left herrM (abs_nonneg _))
            (mul_le_mul_of_nonneg_left herrP (abs_nonneg _))) (by norm_num)
      _ = (1 / 2) * (|UMinus 1 idx * UMinus 2 idx| + |UPlus 1 idx * UPlus 2 idx|) * errBound := by
          ring

/-- Pure geometric truncation error bound for `ttNonlinearLLFFluxXApprox` (`roundOp = id`,
`δ = 0`). -/
theorem abs_ttNonlinearLLFFluxXApprox_sub_laxFriedrichsFlux_le {ι : Type*} [Fintype ι]
    [Nonempty ι] {g H ρ : ℝ} {ηMinus ηPlus : ι → ℝ} (hH : 0 < H) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hηM_sum : ∑ j : ι, ηMinus j = 0) (hηP_sum : ∑ j : ι, ηPlus j = 0)
    (hηM_amp : ∀ j : ι, |ηMinus j| ≤ ρ * H) (hηP_amp : ∀ j : ι, |ηPlus j| ≤ ρ * H)
    (lam : ι → ℝ) (UMinus UPlus : Fin 3 → (ι → ℝ))
    (hUM0 : UMinus 0 = fun j ↦ H + ηMinus j) (hUP0 : UPlus 0 = fun j ↦ H + ηPlus j)
    (K : ℕ) (idx : ι) :
    let errBound := ((1 - ρ) * H)⁻¹ * ρ ^ (K + 1)
    let Fapprox := ttNonlinearLLFFluxXApprox g K lam UMinus UPlus idx
    let Fexact := laxFriedrichsFlux (nonlinearSWEFluxX g) (lam idx)
      (fun q ↦ UMinus q idx) (fun q ↦ UPlus q idx)
    |Fapprox 0 - Fexact 0| = 0 ∧
      |Fapprox 1 - Fexact 1| ≤
        (1 / 2) * (UMinus 1 idx ^ 2 + UPlus 1 idx ^ 2) * errBound ∧
      |Fapprox 2 - Fexact 2| ≤
        (1 / 2) * (|UMinus 1 idx * UMinus 2 idx| + |UPlus 1 idx * UPlus 2 idx|) * errBound := by
  have hb : let errBound := ((1 - ρ) * H)⁻¹ * ρ ^ (K + 1) +
        ((K : ℝ) + (K : ℝ) / (1 - (ρ + 0)) + 1 / (1 - (ρ + 0)) ^ 2) * 0 / H
      let Fapprox := ttNonlinearLLFFluxXRounded id g K lam UMinus UPlus idx
      let Fexact := laxFriedrichsFlux (nonlinearSWEFluxX g) (lam idx)
        (fun q ↦ UMinus q idx) (fun q ↦ UPlus q idx)
      |Fapprox 0 - Fexact 0| = 0 ∧
        |Fapprox 1 - Fexact 1| ≤ (1 / 2) * (UMinus 1 idx ^ 2 + UPlus 1 idx ^ 2) * errBound ∧
        |Fapprox 2 - Fexact 2| ≤
          (1 / 2) * (|UMinus 1 idx * UMinus 2 idx| + |UPlus 1 idx * UPlus 2 idx|) * errBound :=
    abs_ttNonlinearLLFFluxXRounded_sub_laxFriedrichsFlux_le (roundOp := id)
      hH hρ0 le_rfl (by linarith) hηM_sum hηP_sum hηM_amp hηP_amp
      (fun _ _ ↦ by simp) lam UMinus UPlus hUM0 hUP0 K idx
  simpa [ttNonlinearLLFFluxXApprox] using hb

end TensorTrainLLF

/-! ### 3. Core-Only TT Linear Reconstruction: Upwind3 & Upwind5 (Section 4.3.1) -/

section CoreOnlyLinearRecon

/-- Periodic extension of a 1D vector `u : Fin N → ℝ` (`[NeZero N]`) to `ℤ → ℝ` via `finOfInt`. -/
def periodicExtend {N : ℕ} [NeZero N] (u : Fin N → ℝ) (k : ℤ) : ℝ := u (finOfInt k)

/-- Periodic extension of a 2D array `u : Fin Nx → Fin Ny → ℝ` to `ℤ → ℤ → ℝ`. -/
def periodicExtend2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (u : Fin Nx → Fin Ny → ℝ) (a b : ℤ) : ℝ := u (finOfInt a) (finOfInt b)

theorem periodicExtend_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) (k : ℤ) :
    periodicExtend u k = u (finOfInt k) := by rfl

theorem periodicExtend2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (u : Fin Nx → Fin Ny → ℝ) (a b : ℤ) :
    periodicExtend2D u a b = u (finOfInt a) (finOfInt b) := by rfl

/-- Three-point periodic circulant matrix $w_0 T^{-1} + w_1 I + w_2 T^1$ on `Fin N`. -/
noncomputable def periodicStencil3Mat {N : ℕ} [NeZero N] (w : Fin 3 → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  w 0 • periodicShiftMat (-1) + w 1 • (1 : Matrix (Fin N) (Fin N) ℝ) + w 2 • periodicShiftMat 1

/-- Five-point periodic circulant matrix $\sum_{s=0}^4 w_s T^{s-2}$ on `Fin N`. -/
noncomputable def periodicStencil5Mat {N : ℕ} [NeZero N] (w : Fin 5 → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  w 0 • periodicShiftMat (-2) + w 1 • periodicShiftMat (-1) +
    w 2 • (1 : Matrix (Fin N) (Fin N) ℝ) + w 3 • periodicShiftMat 1 + w 4 • periodicShiftMat 2

private lemma periodicStencil3Mat_mulVec {N : ℕ} [NeZero N] (w : Fin 3 → ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    (periodicStencil3Mat w).mulVec u i =
      ∑ s : Fin 3, w s * periodicExtend u ((i : ℤ) - 1 + s) := by
  have e0 : finOfInt (N := N) ((i : ℤ) - 1 + ((0 : Fin 3) : ℤ)) = i + finOfInt (-1) := by
    rw [show (i : ℤ) - 1 + ((0 : Fin 3) : ℤ) = (i : ℤ) + (-1) by omega,
      finOfInt_add, finOfInt_natCast]
  have e1 : finOfInt (N := N) ((i : ℤ) - 1 + ((1 : Fin 3) : ℤ)) = i := by
    rw [show (i : ℤ) - 1 + ((1 : Fin 3) : ℤ) = (i : ℤ) by omega, finOfInt_natCast]
  have e2 : finOfInt (N := N) ((i : ℤ) - 1 + ((2 : Fin 3) : ℤ)) = i + finOfInt 1 := by
    rw [show (i : ℤ) - 1 + ((2 : Fin 3) : ℤ) = (i : ℤ) + 1 by omega,
      finOfInt_add, finOfInt_natCast]
  simp only [periodicStencil3Mat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, periodicShiftMat_mulVec, Matrix.one_mulVec, smul_eq_mul, Fin.sum_univ_three,
    periodicExtend_def, e0, e1, e2]

private lemma periodicStencil5Mat_mulVec {N : ℕ} [NeZero N] (w : Fin 5 → ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    (periodicStencil5Mat w).mulVec u i =
      ∑ s : Fin 5, w s * periodicExtend u ((i : ℤ) - 2 + s) := by
  have e0 : finOfInt (N := N) ((i : ℤ) - 2 + ((0 : Fin 5) : ℤ)) = i + finOfInt (-2) := by
    rw [show (i : ℤ) - 2 + ((0 : Fin 5) : ℤ) = (i : ℤ) + (-2) by omega,
      finOfInt_add, finOfInt_natCast]
  have e1 : finOfInt (N := N) ((i : ℤ) - 2 + ((1 : Fin 5) : ℤ)) = i + finOfInt (-1) := by
    rw [show (i : ℤ) - 2 + ((1 : Fin 5) : ℤ) = (i : ℤ) + (-1) by omega,
      finOfInt_add, finOfInt_natCast]
  have e2 : finOfInt (N := N) ((i : ℤ) - 2 + ((2 : Fin 5) : ℤ)) = i := by
    rw [show (i : ℤ) - 2 + ((2 : Fin 5) : ℤ) = (i : ℤ) by omega, finOfInt_natCast]
  have e3 : finOfInt (N := N) ((i : ℤ) - 2 + ((3 : Fin 5) : ℤ)) = i + finOfInt 1 := by
    rw [show (i : ℤ) - 2 + ((3 : Fin 5) : ℤ) = (i : ℤ) + 1 by omega,
      finOfInt_add, finOfInt_natCast]
  have e4 : finOfInt (N := N) ((i : ℤ) - 2 + ((4 : Fin 5) : ℤ)) = i + finOfInt 2 := by
    rw [show (i : ℤ) - 2 + ((4 : Fin 5) : ℤ) = (i : ℤ) + 2 by omega,
      finOfInt_add, finOfInt_natCast]
  simp only [periodicStencil5Mat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, periodicShiftMat_mulVec, Matrix.one_mulVec, smul_eq_mul, Fin.sum_univ_five,
    periodicExtend_def, e0, e1, e2, e3, e4]

/-- Periodic circulant matrix for `Upwind3` Step 1 ($x_{i+1/2}^-$), weights `(-1/6, 5/6, 1/3)`. -/
noncomputable def upwind3Step1MinusMat {N : ℕ} [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  periodicStencil3Mat upwind3Step1Stencil

/-- Periodic circulant matrix for `Upwind3` Step 1 ($x_{i-1/2}^+$), weights `(1/3, 5/6, -1/6)`. -/
noncomputable def upwind3Step1PlusMat {N : ℕ} [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  periodicStencil3Mat upwind3Step1PlusStencil

/-- Periodic circulant matrix for `Upwind3` Step 2 at Gauss–Legendre node `m : Fin 2`. -/
noncomputable def upwind3Step2Mat {N : ℕ} [NeZero N] (m : Fin 2) : Matrix (Fin N) (Fin N) ℝ :=
  periodicStencil3Mat (upwind3Step2Stencil m)

/-- Periodic circulant matrix for `Upwind5` Step 1 ($x_{i+1/2}^-$), weights
`(1/30, -13/60, 47/60, 9/20, -1/20)`. -/
noncomputable def upwind5Step1MinusMat {N : ℕ} [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  periodicStencil5Mat upwind5Step1Stencil

/-- Periodic circulant matrix for `Upwind5` Step 1 ($x_{i-1/2}^+$), weights
`(-1/20, 9/20, 47/60, -13/60, 1/30)`. -/
noncomputable def upwind5Step1PlusMat {N : ℕ} [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  periodicStencil5Mat upwind5Step1PlusStencil

/-- Periodic circulant matrix for `Upwind5` Step 2 at Gauss–Legendre node `m : Fin 3`. -/
noncomputable def upwind5Step2Mat {N : ℕ} [NeZero N] (m : Fin 3) : Matrix (Fin N) (Fin N) ℝ :=
  periodicStencil5Mat (upwind5Step2Stencil m)

@[simp, grind =] theorem upwind3Step1MinusMat_mulVec {N : ℕ} [NeZero N] (u : Fin N → ℝ)
    (i : Fin N) :
    (upwind3Step1MinusMat (N := N)).mulVec u i = upwind3Step1Minus (periodicExtend u) i := by
  rw [upwind3Step1MinusMat, periodicStencil3Mat_mulVec, upwind3Step1Minus_eq_stencil]

@[simp, grind =] theorem upwind3Step1PlusMat_mulVec {N : ℕ} [NeZero N] (u : Fin N → ℝ)
    (i : Fin N) :
    (upwind3Step1PlusMat (N := N)).mulVec u i = upwind3Step1Plus (periodicExtend u) i := by
  rw [upwind3Step1PlusMat, periodicStencil3Mat_mulVec, upwind3Step1Plus_eq_stencil]

@[simp, grind =] theorem upwind3Step2Mat_mulVec {N : ℕ} [NeZero N] (m : Fin 2)
    (u : Fin N → ℝ) (j : Fin N) :
    (upwind3Step2Mat (N := N) m).mulVec u j = upwind3Step2 m (periodicExtend u) j := by
  rw [upwind3Step2Mat, periodicStencil3Mat_mulVec, upwind3Step2_eq_stencil]

@[simp, grind =] theorem upwind5Step1MinusMat_mulVec {N : ℕ} [NeZero N] (u : Fin N → ℝ)
    (i : Fin N) :
    (upwind5Step1MinusMat (N := N)).mulVec u i = upwind5Step1Minus (periodicExtend u) i := by
  rw [upwind5Step1MinusMat, periodicStencil5Mat_mulVec, upwind5Step1Minus_eq_stencil]

@[simp, grind =] theorem upwind5Step1PlusMat_mulVec {N : ℕ} [NeZero N] (u : Fin N → ℝ)
    (i : Fin N) :
    (upwind5Step1PlusMat (N := N)).mulVec u i = upwind5Step1Plus (periodicExtend u) i := by
  rw [upwind5Step1PlusMat, periodicStencil5Mat_mulVec, upwind5Step1Plus_eq_stencil]

@[simp, grind =] theorem upwind5Step2Mat_mulVec {N : ℕ} [NeZero N] (m : Fin 3)
    (u : Fin N → ℝ) (j : Fin N) :
    (upwind5Step2Mat (N := N) m).mulVec u j = upwind5Step2 m (periodicExtend u) j := by
  rw [upwind5Step2Mat, periodicStencil5Mat_mulVec, upwind5Step2_eq_stencil]

/-- TT-Reconstruction Step 1 for `Upwind3` in $x$: reconstructs the $y$-core at Gauss–Legendre node
`m : Fin 2` while preserving TT ranks. -/
noncomputable def ttUpwind3Step1Y {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 2) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  T.mapCore (1 : Fin 2) (upwind3Step2Mat (N := Ny) m)

/-- Core-only 2D `Upwind3` TT reconstruction at $(x_{i+1/2}^-, y_j + \delta_m \Delta y)$
preserving TT bond ranks `r`. -/
noncomputable def ttUpwind3ReconXMinus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 2) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  (ttUpwind3Step1Y T m).mapCore (0 : Fin 2) (upwind3Step1MinusMat (N := Nx))

/-- Core-only 2D `Upwind3` TT reconstruction at $(x_{i-1/2}^+, y_j + \delta_m \Delta y)$
preserving TT bond ranks `r`. -/
noncomputable def ttUpwind3ReconXPlus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 2) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  (ttUpwind3Step1Y T m).mapCore (0 : Fin 2) (upwind3Step1PlusMat (N := Nx))

/-- TT-Reconstruction Step 1 for `Upwind5` in $x$: reconstructs the $y$-core at Gauss–Legendre node
`m : Fin 3` while preserving TT ranks. -/
noncomputable def ttUpwind5Step1Y {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 3) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  T.mapCore (1 : Fin 2) (upwind5Step2Mat (N := Ny) m)

/-- Core-only 2D `Upwind5` TT reconstruction at $(x_{i+1/2}^-, y_j + \delta_m \Delta y)$
preserving TT bond ranks `r`. -/
noncomputable def ttUpwind5ReconXMinus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 3) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  (ttUpwind5Step1Y T m).mapCore (0 : Fin 2) (upwind5Step1MinusMat (N := Nx))

/-- Core-only 2D `Upwind5` TT reconstruction at $(x_{i-1/2}^+, y_j + \delta_m \Delta y)$
preserving TT bond ranks `r`. -/
noncomputable def ttUpwind5ReconXPlus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 3) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  (ttUpwind5Step1Y T m).mapCore (0 : Fin 2) (upwind5Step1PlusMat (N := Nx))

/-- Core-level commutation of the $x$- and $y$-core operators in `ttUpwind3ReconXMinus`. -/
theorem ttUpwind3ReconXMinus_comm {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 2) :
    ttUpwind3ReconXMinus T m =
      (T.mapCore (0 : Fin 2) (upwind3Step1MinusMat (N := Nx))).mapCore (1 : Fin 2)
        (upwind3Step2Mat (N := Ny) m) :=
  mapCore_comm T (upwind3Step1MinusMat (N := Nx)) (upwind3Step2Mat (N := Ny) m)

/-- Core-level commutation of the $x$- and $y$-core operators in `ttUpwind5ReconXMinus`. -/
theorem ttUpwind5ReconXMinus_comm {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (m : Fin 3) :
    ttUpwind5ReconXMinus T m =
      (T.mapCore (0 : Fin 2) (upwind5Step1MinusMat (N := Nx))).mapCore (1 : Fin 2)
        (upwind5Step2Mat (N := Ny) m) :=
  mapCore_comm T (upwind5Step1MinusMat (N := Nx)) (upwind5Step2Mat (N := Ny) m)

/-- **Exact Entrywise Equivalence for Core-Only TT `Upwind3` ($-$ side)**:
evaluating `ttUpwind3ReconXMinus T m` matches full-tensor `upwind3DimByDimXMinus` on the periodic
grid extension of `T.eval`. -/
theorem eval_ttUpwind3ReconXMinus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (i : Fin Nx) (j : Fin Ny) (m : Fin 2) :
    (ttUpwind3ReconXMinus T m).eval (idx2D i j) =
      upwind3DimByDimXMinus (periodicExtend2D fun a b ↦ T.eval (idx2D a b)) i j m := by
  rw [ttUpwind3ReconXMinus, ttUpwind3Step1Y, eval_mapCore_zero]
  simp_rw [eval_mapCore_one]
  change ((upwind3Step1MinusMat (N := Nx)).mulVec
    (fun a ↦ (upwind3Step2Mat (N := Ny) m).mulVec (fun b ↦ T.eval (idx2D a b)) j)) i = _
  rw [upwind3Step1MinusMat_mulVec]
  simp_rw [upwind3Step2Mat_mulVec]
  rw [upwind3DimByDimXMinus_comm]; rfl

/-- **Exact Entrywise Equivalence for Core-Only TT `Upwind3` ($+$ side)**. -/
theorem eval_ttUpwind3ReconXPlus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (i : Fin Nx) (j : Fin Ny) (m : Fin 2) :
    (ttUpwind3ReconXPlus T m).eval (idx2D i j) =
      upwind3DimByDimXPlus (periodicExtend2D fun a b ↦ T.eval (idx2D a b)) i j m := by
  rw [ttUpwind3ReconXPlus, ttUpwind3Step1Y, eval_mapCore_zero]
  simp_rw [eval_mapCore_one]
  change ((upwind3Step1PlusMat (N := Nx)).mulVec
    (fun a ↦ (upwind3Step2Mat (N := Ny) m).mulVec (fun b ↦ T.eval (idx2D a b)) j)) i = _
  rw [upwind3Step1PlusMat_mulVec]
  simp_rw [upwind3Step2Mat_mulVec]
  rw [upwind3DimByDimXPlus_def]
  simp only [upwind3Step2_eq_stencil, upwind3Step1Plus_eq_stencil,
    Finset.mul_sum, periodicExtend_def, periodicExtend2D_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact Entrywise Equivalence for Core-Only TT `Upwind5` ($-$ side)**:
evaluating `ttUpwind5ReconXMinus T m` matches full-tensor `upwind5DimByDimXMinus` on the periodic
grid extension of `T.eval`. -/
theorem eval_ttUpwind5ReconXMinus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (i : Fin Nx) (j : Fin Ny) (m : Fin 3) :
    (ttUpwind5ReconXMinus T m).eval (idx2D i j) =
      upwind5DimByDimXMinus (periodicExtend2D fun a b ↦ T.eval (idx2D a b)) i j m := by
  rw [ttUpwind5ReconXMinus, ttUpwind5Step1Y, eval_mapCore_zero]
  simp_rw [eval_mapCore_one]
  change ((upwind5Step1MinusMat (N := Nx)).mulVec
    (fun a ↦ (upwind5Step2Mat (N := Ny) m).mulVec (fun b ↦ T.eval (idx2D a b)) j)) i = _
  rw [upwind5Step1MinusMat_mulVec]
  simp_rw [upwind5Step2Mat_mulVec]
  rw [upwind5DimByDimXMinus_comm]; rfl

/-- **Exact Entrywise Equivalence for Core-Only TT `Upwind5` ($+$ side)**. -/
theorem eval_ttUpwind5ReconXPlus {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (i : Fin Nx) (j : Fin Ny) (m : Fin 3) :
    (ttUpwind5ReconXPlus T m).eval (idx2D i j) =
      upwind5DimByDimXPlus (periodicExtend2D fun a b ↦ T.eval (idx2D a b)) i j m := by
  rw [ttUpwind5ReconXPlus, ttUpwind5Step1Y, eval_mapCore_zero]
  simp_rw [eval_mapCore_one]
  change ((upwind5Step1PlusMat (N := Nx)).mulVec
    (fun a ↦ (upwind5Step2Mat (N := Ny) m).mulVec (fun b ↦ T.eval (idx2D a b)) j)) i = _
  rw [upwind5Step1PlusMat_mulVec]
  simp_rw [upwind5Step2Mat_mulVec]
  rw [upwind5DimByDimXPlus_def]
  simp only [upwind5Step2_eq_stencil, upwind5Step1Plus_eq_stencil,
    Finset.mul_sum, periodicExtend_def, periodicExtend2D_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end CoreOnlyLinearRecon

/-! ### 4. TT-WENO Cross-Interpolation Stencils & Reshaping (Section 4.3.2, Algorithms 2 & 3) -/

section NonlinearWENOAndReshape

/-- 5-cell shift stencil extraction $\mathbf{S} = \{T_x^{-2} T, T_x^{-1} T, T, T_x^1 T, T_x^2 T\}$
in the $x$-direction for TT-WENO cross interpolation. -/
def ttStencilX5 {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (s : Fin 5) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  ttShiftX T ((s : ℤ) - 2)

/-- 5-cell shift stencil extraction
$\mathbf{S}^\pm = \{T_y^{-2} T, T_y^{-1} T, T, T_y^1 T, T_y^2 T\}$ in the $y$-direction for
TT-WENO cross interpolation. -/
def ttStencilY5 {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (s : Fin 5) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ :=
  ttShiftY T ((s : ℤ) - 2)

theorem ttStencilX5_def {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (s : Fin 5) :
    ttStencilX5 T s = ttShiftX T ((s : ℤ) - 2) := by rfl

theorem ttStencilY5_def {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (s : Fin 5) :
    ttStencilY5 T s = ttShiftY T ((s : ℤ) - 2) := by rfl

/-- Entrywise evaluation of `ttStencilX5` matches the 5-cell $x$-stencil of `T.eval`. -/
@[simp, grind =] theorem eval_ttStencilX5 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (s : Fin 5) (i : Fin Nx) (j : Fin Ny) :
    (ttStencilX5 T s).eval (idx2D i j) =
      periodicExtend2D (fun a b ↦ T.eval (idx2D a b)) ((i : ℤ) - 2 + s) j := by
  simp only [ttStencilX5_def, eval_ttShiftX, periodicExtend2D_def, finOfInt_natCast]
  rw [show (i : ℤ) - 2 + (s : ℤ) = (i : ℤ) + ((s : ℤ) - 2) by ring,
    finOfInt_add, finOfInt_natCast]

/-- Entrywise evaluation of `ttStencilY5` matches the 5-cell $y$-stencil of `T.eval`. -/
@[simp, grind =] theorem eval_ttStencilY5 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (s : Fin 5) (i : Fin Nx) (j : Fin Ny) :
    (ttStencilY5 T s).eval (idx2D i j) =
      periodicExtend2D (fun a b ↦ T.eval (idx2D a b)) i ((j : ℤ) - 2 + s) := by
  simp only [ttStencilY5_def, eval_ttShiftY, periodicExtend2D_def, finOfInt_natCast]
  rw [show (j : ℤ) - 2 + (s : ℤ) = (j : ℤ) + ((s : ℤ) - 2) by ring,
    finOfInt_add, finOfInt_natCast]

/-- Explicit 5-tuple match `(v_{i-2,j}, v_{i-1,j}, v_{i,j}, v_{i+1,j}, v_{i+2,j})` for
`ttStencilX5`. -/
theorem eval_ttStencilX5_tuple {Nx Ny : ℕ} [NeZero Nx] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (i : Fin Nx) (j : Fin Ny) :
    (fun s : Fin 5 ↦ (ttStencilX5 T s).eval (idx2D i j)) =
      ![T.eval (idx2D (i + finOfInt (-2)) j), T.eval (idx2D (i + finOfInt (-1)) j),
        T.eval (idx2D i j), T.eval (idx2D (i + finOfInt 1) j),
        T.eval (idx2D (i + finOfInt 2) j)] := by
  ext s; fin_cases s <;> simp [ttStencilX5_def, eval_ttShiftX]

/-- Explicit 5-tuple match `(v_{i,j-2}, v_{i,j-1}, v_{i,j}, v_{i,j+1}, v_{i,j+2})` for
`ttStencilY5`. -/
theorem eval_ttStencilY5_tuple {Nx Ny : ℕ} [NeZero Ny] {r : Fin 3 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![Nx, Ny] r ℝ) (i : Fin Nx) (j : Fin Ny) :
    (fun s : Fin 5 ↦ (ttStencilY5 T s).eval (idx2D i j)) =
      ![T.eval (idx2D i (j + finOfInt (-2))), T.eval (idx2D i (j + finOfInt (-1))),
        T.eval (idx2D i j), T.eval (idx2D i (j + finOfInt 1)),
        T.eval (idx2D i (j + finOfInt 2))] := by
  ext s; fin_cases s <;> simp [ttStencilY5_def, eval_ttShiftY]

/-- Three-mode multi-index `(p : Fin 3) → Fin (![n₀, n₁, n₂] p)` built from `(i, j, q)`. -/
def idx3D {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (q : Fin n₂) :
    (p : Fin 3) → Fin (![n₀, n₁, n₂] p) :=
  Fin.cases i (Fin.cases j (Fin.cases q finZeroElim))

theorem idx3D_def {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (q : Fin n₂) :
    idx3D i j q = Fin.cases i (Fin.cases j (Fin.cases q finZeroElim)) := by rfl

@[simp, grind =] theorem idx3D_zero {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (q : Fin n₂) :
    idx3D i j q 0 = i := by rfl
@[simp, grind =] theorem idx3D_one {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (q : Fin n₂) :
    idx3D i j q 1 = j := by rfl
@[simp, grind =] theorem idx3D_two {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (q : Fin n₂) :
    idx3D i j q 2 = q := by rfl

/-- Multi-index reshaping equivalence `(Fin Nx × (Fin Ny × Fin Nq)) ≃ (Fin Nx × Fin (Ny * Nq))`
merging the $y$- and quadrature modes. -/
def reshapeRightEquiv (Nx Ny Nq : ℕ) : (Fin Nx × (Fin Ny × Fin Nq)) ≃ (Fin Nx × Fin (Ny * Nq)) :=
  Equiv.prodCongr (Equiv.refl (Fin Nx)) finProdFinEquiv

/-- Multi-index permutation/reshaping equivalence
`((Fin Nx × Fin Nq) × Fin Ny) ≃ (Fin (Nx * Nq) × Fin Ny)` merging the $x$- and quadrature modes. -/
def reshapeLeftEquiv (Nx Ny Nq : ℕ) : ((Fin Nx × Fin Nq) × Fin Ny) ≃ (Fin (Nx * Nq) × Fin Ny) :=
  Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin Ny))

theorem reshapeRightEquiv_def (Nx Ny Nq : ℕ) :
    reshapeRightEquiv Nx Ny Nq = Equiv.prodCongr (Equiv.refl (Fin Nx)) finProdFinEquiv := by rfl
theorem reshapeLeftEquiv_def (Nx Ny Nq : ℕ) :
    reshapeLeftEquiv Nx Ny Nq = Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin Ny)) := by rfl
@[simp, grind =] theorem reshapeRightEquiv_apply (Nx Ny Nq : ℕ) (i : Fin Nx) (j : Fin Ny)
    (q : Fin Nq) : reshapeRightEquiv Nx Ny Nq (i, (j, q)) = (i, finProdFinEquiv (j, q)) := by rfl
@[simp, grind =] theorem reshapeLeftEquiv_apply (Nx Ny Nq : ℕ) (i : Fin Nx) (j : Fin Ny)
    (q : Fin Nq) : reshapeLeftEquiv Nx Ny Nq ((i, q), j) = (finProdFinEquiv (i, q), j) := by rfl

scoped instance instNeZeroVec4Zero (r₁ r₂ : ℕ) : NeZero (![1, r₁, r₂, 1] 0) :=
  ⟨by dsimp; exact Nat.one_ne_zero⟩
scoped instance instNeZeroVec4Last (r₁ r₂ : ℕ) : NeZero (![1, r₁, r₂, 1] (Fin.last 3)) :=
  ⟨by dsimp; exact Nat.one_ne_zero⟩

/-- Reshape a 3-mode `1 × Nx × Ny × Nq × 1` TT of ranks `![1, r₁, r₂, 1]` into a 2-mode
`1 × Nx × (Ny * Nq) × 1` TT of bond ranks `![1, r₁, 1]` by contracting cores `1` and `2`. -/
def ttReshapeRight {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ) :
    TensorTrain.TTDecomposition 2 ![Nx, Ny * Nq] ![1, r₁, 1] ℝ where
  cores := Fin.cases (fun _ i β ↦ T.cores 0 ⟨0, Nat.zero_lt_one⟩ i β)
    (Fin.cases
      (fun α jq _ ↦
        let p := finProdFinEquiv.symm jq
        ∑ γ : Fin r₂, T.cores 1 α p.1 γ * T.cores 2 γ p.2 ⟨0, Nat.zero_lt_one⟩)
      finZeroElim)

/-- Permute and reshape a 3-mode `1 × Nx × Ny × Nq × 1` TT of ranks `![1, r₁, r₂, 1]` into a
2-mode `1 × (Nx * Nq) × Ny × 1` TT of bond ranks `![1, r₁ * r₂, 1]` (reducing to `![1, r₁, 1]`
when `r₂ = 1`). -/
def ttReshapeLeft {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ) :
    TensorTrain.TTDecomposition 2 ![Nx * Nq, Ny] ![1, r₁ * r₂, 1] ℝ where
  cores := Fin.cases
    (fun _ iq αγ ↦
      let p := finProdFinEquiv.symm iq
      let b := finProdFinEquiv.symm αγ
      T.cores 0 ⟨0, Nat.zero_lt_one⟩ p.1 b.1 * T.cores 2 b.2 p.2 ⟨0, Nat.zero_lt_one⟩)
    (Fin.cases (fun αγ j _ ↦ let b := finProdFinEquiv.symm αγ; T.cores 1 b.1 j b.2) finZeroElim)

theorem ttReshapeRight_def {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ) :
    ttReshapeRight T =
      { cores := Fin.cases (fun _ i β ↦ T.cores 0 ⟨0, Nat.zero_lt_one⟩ i β)
          (Fin.cases
            (fun α jq _ ↦
              let p := finProdFinEquiv.symm jq
              ∑ γ : Fin r₂, T.cores 1 α p.1 γ * T.cores 2 γ p.2 ⟨0, Nat.zero_lt_one⟩)
            finZeroElim) } := by rfl

theorem ttReshapeLeft_def {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ) :
    ttReshapeLeft T =
      { cores := Fin.cases
          (fun _ iq αγ ↦
            let p := finProdFinEquiv.symm iq
            let b := finProdFinEquiv.symm αγ
            T.cores 0 ⟨0, Nat.zero_lt_one⟩ p.1 b.1 * T.cores 2 b.2 p.2 ⟨0, Nat.zero_lt_one⟩)
          (Fin.cases (fun αγ j _ ↦ let b := finProdFinEquiv.symm αγ; T.cores 1 b.1 j b.2)
            finZeroElim) } := by rfl

private lemma ttReshapeRight_slice_zero {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq)
    (α : Fin (![1, r₁, 1] (0 : Fin 2).castSucc))
    (β : Fin (![1, r₁, 1] (0 : Fin 2).succ)) :
    (ttReshapeRight T).slice 0 (idx2D i (finProdFinEquiv (j, q)) 0) α β =
      T.cores 0 ⟨0, Nat.zero_lt_one⟩ (idx3D i j q 0) β := by
  rw [TensorTrain.TTDecomposition.slice_apply, idx2D_zero, idx3D_zero]; rfl

private lemma ttReshapeRight_slice_one {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq)
    (α : Fin (![1, r₁, 1] (1 : Fin 2).castSucc))
    (β : Fin (![1, r₁, 1] (1 : Fin 2).succ)) :
    (ttReshapeRight T).slice 1 (idx2D i (finProdFinEquiv (j, q)) 1) α β =
      ∑ γ : Fin r₂,
        T.cores 1 α (idx3D i j q 1) γ * T.cores 2 γ (idx3D i j q 2) ⟨0, Nat.zero_lt_one⟩ := by
  rw [TensorTrain.TTDecomposition.slice_apply, idx2D_one, idx3D_one, idx3D_two]
  dsimp only [ttReshapeRight, idx3D, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons]
  have hp : finProdFinEquiv.symm (finProdFinEquiv (j, q)) = (j, q) :=
    finProdFinEquiv.symm_apply_apply (j, q)
  change (∑ γ : Fin r₂,
    T.cores 1 α (finProdFinEquiv.symm (finProdFinEquiv (j, q))).1 γ *
      T.cores 2 γ (finProdFinEquiv.symm (finProdFinEquiv (j, q))).2 ⟨0, Nat.zero_lt_one⟩) = _
  rw [hp]

private lemma ttReshapeLeft_slice_zero {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq)
    (α : Fin (![1, r₁ * r₂, 1] (0 : Fin 2).castSucc))
    (αγ : Fin (![1, r₁ * r₂, 1] (0 : Fin 2).succ)) :
    (ttReshapeLeft T).slice 0 (idx2D (finProdFinEquiv (i, q)) j 0) α αγ =
      let b := finProdFinEquiv.symm αγ
      T.cores 0 ⟨0, Nat.zero_lt_one⟩ (idx3D i j q 0) b.1 *
        T.cores 2 b.2 (idx3D i j q 2) ⟨0, Nat.zero_lt_one⟩ := by
  rw [TensorTrain.TTDecomposition.slice_apply, idx2D_zero, idx3D_zero, idx3D_two]
  dsimp only [ttReshapeLeft, idx3D, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons]
  have hp : finProdFinEquiv.symm (finProdFinEquiv (i, q)) = (i, q) :=
    finProdFinEquiv.symm_apply_apply (i, q)
  change (let b := finProdFinEquiv.symm αγ
    T.cores 0 ⟨0, Nat.zero_lt_one⟩ (finProdFinEquiv.symm (finProdFinEquiv (i, q))).1 b.1 *
      T.cores 2 b.2 (finProdFinEquiv.symm (finProdFinEquiv (i, q))).2 ⟨0, Nat.zero_lt_one⟩) = _
  rw [hp]

private lemma ttReshapeLeft_slice_one {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq)
    (αγ : Fin (![1, r₁ * r₂, 1] (1 : Fin 2).castSucc))
    (β : Fin (![1, r₁ * r₂, 1] (1 : Fin 2).succ)) :
    (ttReshapeLeft T).slice 1 (idx2D (finProdFinEquiv (i, q)) j 1) αγ β =
      let b := finProdFinEquiv.symm αγ
      T.cores 1 b.1 (idx3D i j q 1) b.2 := by
  rw [TensorTrain.TTDecomposition.slice_apply, idx2D_one, idx3D_one]; rfl

private lemma slice3_zero {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq)
    (a : Fin (![1, r₁, r₂, 1] (0 : Fin 3).castSucc)) (α : Fin r₁) :
    T.slice 0 (idx3D i j q 0) a α = T.cores 0 a (idx3D i j q 0) α :=
  TensorTrain.TTDecomposition.slice_apply _ _ _ _ _

private lemma slice3_one {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq) (α : Fin r₁) (γ : Fin r₂) :
    T.slice 1 (idx3D i j q 1) α γ = T.cores 1 α (idx3D i j q 1) γ :=
  TensorTrain.TTDecomposition.slice_apply _ _ _ _ _

private lemma slice3_two {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq) (γ : Fin r₂)
    (b : Fin (![1, r₁, r₂, 1] (Fin.last 2 : Fin 3).succ)) :
    T.slice (Fin.last 2) (idx3D i j q (Fin.last 2)) γ b =
      T.cores (Fin.last 2) γ (idx3D i j q (Fin.last 2)) b :=
  TensorTrain.TTDecomposition.slice_apply _ _ _ _ _

/-- Exact entrywise preservation under `ttReshapeRight`. -/
@[simp, grind =] theorem eval_ttReshapeRight {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq) :
    (ttReshapeRight T).eval (idx2D i (finProdFinEquiv (j, q))) = T.eval (idx3D i j q) := by
  rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
    Matrix.one_mul, Matrix.mul_apply]
  rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Fin.zero_eta, Fin.mk_one]
  trans ∑ α : Fin r₁, ∑ γ : Fin r₂,
      T.cores 0 ⟨0, Nat.zero_lt_one⟩ (idx3D i j q 0) α *
        (T.cores 1 α (idx3D i j q 1) γ * T.cores 2 γ (idx3D i j q 2) ⟨0, Nat.zero_lt_one⟩)
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ttReshapeRight_slice_zero, ttReshapeRight_slice_one, Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (γ : Fin r₂) _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun (α : Fin r₁) _ ↦ ?_
    rw [slice3_zero, slice3_one]
    have h2 := slice3_two T i j q γ ⟨0, Nat.zero_lt_one⟩
    exact (mul_assoc _ _ _).symm.trans
      (congrArg (T.cores 0 ⟨0, Nat.zero_lt_one⟩ (idx3D i j q 0) α *
        T.cores 1 α (idx3D i j q 1) γ * ·) h2).symm

/-- Exact entrywise preservation under `ttReshapeLeft`. -/
@[simp, grind =] theorem eval_ttReshapeLeft {Nx Ny Nq r₁ r₂ : ℕ}
    (T : TensorTrain.TTDecomposition 3 ![Nx, Ny, Nq] ![1, r₁, r₂, 1] ℝ)
    (i : Fin Nx) (j : Fin Ny) (q : Fin Nq) :
    (ttReshapeLeft T).eval (idx2D (finProdFinEquiv (i, q)) j) = T.eval (idx3D i j q) := by
  rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
    Matrix.one_mul, Matrix.mul_apply]
  rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Fin.zero_eta, Fin.mk_one]
  trans ∑ αγ : Fin (r₁ * r₂),
      let b := finProdFinEquiv.symm αγ
      (T.cores 0 ⟨0, Nat.zero_lt_one⟩ (idx3D i j q 0) b.1 *
          T.cores 1 b.1 (idx3D i j q 1) b.2) *
        T.cores 2 b.2 (idx3D i j q 2) ⟨0, Nat.zero_lt_one⟩
  · refine Finset.sum_congr rfl fun αγ _ ↦ ?_
    rw [ttReshapeLeft_slice_zero, ttReshapeLeft_slice_one]
    dsimp only; ring
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [finProdFinEquiv.symm_apply_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (γ : Fin r₂) _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun (α : Fin r₁) _ ↦ ?_
    rw [slice3_zero, slice3_one]
    have h2 := slice3_two T i j q γ ⟨0, Nat.zero_lt_one⟩
    exact (congrArg (T.cores 0 ⟨0, Nat.zero_lt_one⟩ (idx3D i j q 0) α *
      T.cores 1 α (idx3D i j q 1) γ * ·) h2).symm

end NonlinearWENOAndReshape

/-! ### 5. Dynamic $\varepsilon_{TT}$ Tolerance & TT-SSP-RK3 Time Integration (Section 4.4) -/

section DynamicEpsAndTTSSPRK3

/-- Standard TT rounding tolerance formula
$\varepsilon_{TT} = C_\varepsilon V^{1/2} \Delta x^{p - 1/2} / \max_{q \in \mathbf{Q}_{TT}}
\|q\|_F$. -/
noncomputable def standardEpsTT (Ceps V dx : ℝ) (p : ℕ) (maxNorm : ℝ) : ℝ :=
  Ceps * (Real.sqrt V * dx ^ ((p : ℝ) - 1 / 2)) / maxNorm

/-- Dynamic per-variable clipped TT rounding tolerance
$\varepsilon_{TT}^u = \min(10^{-3}, C_\varepsilon V^{1/2} \Delta x^{p - 1/2} / \|u\|_F)$,
clipped to $10^{-3}$ when $\|u\|_F \le 0$ (in particular when a conserved variable vanishes). -/
noncomputable def dynamicEpsTT (Ceps V dx : ℝ) (p : ℕ) (uNorm : ℝ) : ℝ :=
  if 0 < uNorm then
    min ((1 : ℝ) / 1000) (Ceps * (Real.sqrt V * dx ^ ((p : ℝ) - 1 / 2)) / uNorm)
  else (1 : ℝ) / 1000

theorem standardEpsTT_def (Ceps V dx : ℝ) (p : ℕ) (maxNorm : ℝ) :
    standardEpsTT Ceps V dx p maxNorm =
      Ceps * (Real.sqrt V * dx ^ ((p : ℝ) - 1 / 2)) / maxNorm := by rfl

theorem dynamicEpsTT_def (Ceps V dx : ℝ) (p : ℕ) (uNorm : ℝ) :
    dynamicEpsTT Ceps V dx p uNorm =
      if 0 < uNorm then
        min ((1 : ℝ) / 1000) (Ceps * (Real.sqrt V * dx ^ ((p : ℝ) - 1 / 2)) / uNorm)
      else (1 : ℝ) / 1000 := by rfl

theorem dynamicEpsTT_eq_min_standardEpsTT {Ceps V dx uNorm : ℝ} (hu : 0 < uNorm) (p : ℕ) :
    dynamicEpsTT Ceps V dx p uNorm = min ((1 : ℝ) / 1000) (standardEpsTT Ceps V dx p uNorm) := by
  simp [dynamicEpsTT_def, hu, standardEpsTT_def]

/-- The dynamic tolerance is always bounded above by $10^{-3}$ to prevent accuracy loss when
$\|u\|_F \to 0$. -/
theorem dynamicEpsTT_le_thousandth (Ceps V dx : ℝ) (p : ℕ) (uNorm : ℝ) :
    dynamicEpsTT Ceps V dx p uNorm ≤ 1 / 1000 := by
  rw [dynamicEpsTT_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Nonnegativity of `dynamicEpsTT` for `0 ≤ Ceps`, `0 < dx`, and `0 ≤ uNorm`. -/
theorem dynamicEpsTT_nonneg {Ceps V dx uNorm : ℝ}
    (hC : 0 ≤ Ceps) (hdx : 0 < dx) (hu : 0 ≤ uNorm) (p : ℕ) :
    0 ≤ dynamicEpsTT Ceps V dx p uNorm := by
  rw [dynamicEpsTT_def]
  split_ifs
  · exact le_min (by norm_num)
      (div_nonneg (mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg V) (Real.rpow_nonneg hdx.le _))) hu)
  · norm_num

/-- Clipping behavior at exact zero norm: `dynamicEpsTT Ceps V dx p 0 = 1 / 1000`. -/
@[simp, grind =] theorem dynamicEpsTT_zero_norm (Ceps V dx : ℝ) (p : ℕ) :
    dynamicEpsTT Ceps V dx p 0 = 1 / 1000 := by
  simp [dynamicEpsTT_def]

open scoped Topology in
/-- Right-hand limit consistency: as $\|u\|_F \to 0^+$, `dynamicEpsTT` equals $10^{-3}$
eventually and converges to $10^{-3}$ when $C_\varepsilon > 0$, $V > 0$, and $\Delta x > 0$. -/
theorem tendsto_dynamicEpsTT_zero {Ceps V dx : ℝ}
    (hC : 0 < Ceps) (hV : 0 < V) (hdx : 0 < dx) (p : ℕ) :
    Filter.Tendsto (dynamicEpsTT Ceps V dx p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 : ℝ) / 1000)) := by
  have hnum : 0 < Ceps * (Real.sqrt V * dx ^ ((p : ℝ) - 1 / 2)) :=
    mul_pos hC (mul_pos (Real.sqrt_pos.mpr hV) (Real.rpow_pos_of_pos hdx _))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hnum (by norm_num : (0 : ℝ) < 1000))] with u hu
  simp only [dynamicEpsTT_def, hu.1, ↓reduceIte]
  exact (min_eq_left ((le_div_iff₀ hu.1).mpr (by linarith [hu.2]))).symm

/-- Monotonicity in the denominator norm: since $\|u\|_F \le \max_{q} \|q\|_F$, the unclipped
per-variable tolerance is at least the global `standardEpsTT`. -/
theorem standardEpsTT_anti_norm {Ceps V dx uNorm maxNorm : ℝ}
    (hC : 0 ≤ Ceps) (hdx : 0 < dx) (hu : 0 < uNorm) (hle : uNorm ≤ maxNorm) (p : ℕ) :
    standardEpsTT Ceps V dx p maxNorm ≤ standardEpsTT Ceps V dx p uNorm := by
  rw [standardEpsTT_def, standardEpsTT_def]
  exact div_le_div_of_nonneg_left
    (mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg V) (Real.rpow_nonneg hdx.le _))) hu hle

/-- TT forward Euler step $\mathcal{F}(u) = \mathrm{round}(u + \Delta t\, L(u))$. -/
def ttForwardEuler {V : Type*} [AddCommGroup V] [Module ℝ V]
    (roundOp : V → V) (L : V → V) (dt : ℝ) (u : V) : V :=
  roundOp (u + dt • L u)

/-- Three-stage TT-SSP-RK3 step:
$u^{(1)} = \mathcal{F}(u^n)$,
$u^{(2)} = \mathrm{round}(\frac{3}{4} u^n + \frac{1}{4} \mathcal{F}(u^{(1)}))$,
$u^{n+1} = \mathrm{round}(\frac{1}{3} u^n + \frac{2}{3} \mathcal{F}(u^{(2)}))$. -/
noncomputable def ttSSPRK3Step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (roundOp : V → V) (L : V → V) (dt : ℝ) (u : V) : V :=
  let u1 := ttForwardEuler roundOp L dt u
  let u2 := roundOp (((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • ttForwardEuler roundOp L dt u1))
  roundOp (((1 / 3 : ℝ) • u) + ((2 / 3 : ℝ) • ttForwardEuler roundOp L dt u2))

theorem ttForwardEuler_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (roundOp : V → V) (L : V → V) (dt : ℝ) (u : V) :
    ttForwardEuler roundOp L dt u = roundOp (u + dt • L u) := by rfl

theorem ttSSPRK3Step_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (roundOp : V → V) (L : V → V) (dt : ℝ) (u : V) :
    ttSSPRK3Step roundOp L dt u =
      let u1 := ttForwardEuler roundOp L dt u
      let u2 := roundOp (((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • ttForwardEuler roundOp L dt u1))
      roundOp (((1 / 3 : ℝ) • u) + ((2 / 3 : ℝ) • ttForwardEuler roundOp L dt u2)) := by rfl

@[simp, grind =] theorem ttForwardEuler_id {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u : V) :
    ttForwardEuler id L dt u = forwardEulerStep L dt u := by rfl

private lemma rk3Alpha_1_0 : shuOsherRK3Alpha 1 0 = 1 := rfl
private lemma rk3Alpha_2_0 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
private lemma rk3Alpha_2_1 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
private lemma rk3Alpha_3_0 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
private lemma rk3Alpha_3_1 : shuOsherRK3Alpha 3 1 = 0 := rfl
private lemma rk3Alpha_3_2 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
private lemma rk3Beta_1_0 : shuOsherRK3Beta 1 0 = 1 := rfl
private lemma rk3Beta_2_0 : shuOsherRK3Beta 2 0 = 0 := rfl
private lemma rk3Beta_2_1 : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
private lemma rk3Beta_3_0 : shuOsherRK3Beta 3 0 = 0 := rfl
private lemma rk3Beta_3_1 : shuOsherRK3Beta 3 1 = 0 := rfl
private lemma rk3Beta_3_2 : shuOsherRK3Beta 3 2 = 2 / 3 := rfl

/-- **Exact Recovery of 3-Stage Shu–Osher SSP-RK3 under Identity Rounding**:
when `roundOp = id`, `ttSSPRK3Step id L dt u` coincides identically with
`shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3`. -/
theorem ttSSPRK3Step_id_eq_shuOsherStages {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u : V) :
    ttSSPRK3Step id L dt u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3 := by
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 1 =
      forwardEulerStep L dt u := by
    rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero,
      rk3Alpha_1_0, rk3Beta_1_0, forwardEulerStep_apply, one_smul, mul_one]
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 2 =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt u) := by
    rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      shuOsherStages_zero, hs1, rk3Alpha_2_0, rk3Alpha_2_1, rk3Beta_2_0, rk3Beta_2_1]
    simp only [forwardEulerStep_apply, mul_zero, zero_smul, add_zero]
    module
  rw [shuOsherStages_succ (i := 2), Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero, hs2, rk3Alpha_3_0, rk3Alpha_3_1, rk3Alpha_3_2,
    rk3Beta_3_0, rk3Beta_3_1, rk3Beta_3_2]
  simp only [ttSSPRK3Step_def, ttForwardEuler_id, id_eq, forwardEulerStep_apply,
    mul_zero, zero_smul, add_zero]
  module

private lemma norm_ttForwardEuler_sub_forwardEulerStep_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {roundOp : V → V} {L : V → V}
    {dt Λ ε : ℝ} (hdt : 0 ≤ dt)
    (hL : ∀ x y : V, ‖L x - L y‖ ≤ Λ * ‖x - y‖)
    (hround : ∀ z : V, ‖roundOp z - z‖ ≤ ε) (x y : V) :
    ‖ttForwardEuler roundOp L dt x - forwardEulerStep L dt y‖ ≤ ε + (1 + dt * Λ) * ‖x - y‖ := by
  have hsplit : ttForwardEuler roundOp L dt x - forwardEulerStep L dt y =
      (roundOp (x + dt • L x) - (x + dt • L x)) + ((x - y) + dt • (L x - L y)) := by
    simp only [ttForwardEuler_def, forwardEulerStep_apply, smul_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (hround _) ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul dt (L x - L y), Real.norm_of_nonneg hdt]
  have hLxy := mul_le_mul_of_nonneg_left (hL x y) hdt
  linarith

/-- **Explicit Lipschitz One-Step Rounding Perturbation Bound for TT-SSP-RK3**:
if `L` is `Λ`-Lipschitz (`0 ≤ Λ`), `0 ≤ dt`, and `‖roundOp z - z‖ ≤ ε`, then
`‖ttSSPRK3Step roundOp L dt u - shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3‖ ≤
  (5 / 3 + (5 / 6) * (1 + dt * Λ) + (1 / 6) * (1 + dt * Λ) ^ 2) * ε`. -/
theorem norm_ttSSPRK3Step_sub_shuOsherStages_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {roundOp : V → V} {L : V → V}
    {dt Λ ε : ℝ} (hdt : 0 ≤ dt) (hΛ : 0 ≤ Λ)
    (hL : ∀ x y : V, ‖L x - L y‖ ≤ Λ * ‖x - y‖)
    (hround : ∀ z : V, ‖roundOp z - z‖ ≤ ε) (u : V) :
    ‖ttSSPRK3Step roundOp L dt u - shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3‖ ≤
      (5 / 3 + (5 / 6) * (1 + dt * Λ) + (1 / 6) * (1 + dt * Λ) ^ 2) * ε := by
  rw [← ttSSPRK3Step_id_eq_shuOsherStages]
  set a : ℝ := 1 + dt * Λ
  have ha : 0 ≤ a := by positivity
  set u1 := ttForwardEuler roundOp L dt u
  set v1 := forwardEulerStep L dt u
  set u2 := roundOp (((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • ttForwardEuler roundOp L dt u1))
  set v2 := ((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • forwardEulerStep L dt v1)
  have he1 : ‖u1 - v1‖ ≤ ε := by
    have h := norm_ttForwardEuler_sub_forwardEulerStep_le hdt hL hround u u
    simpa [u1, v1] using h
  have he2 : ‖u2 - v2‖ ≤ (5 / 4 + (1 / 4) * a) * ε := by
    have hsplit : u2 - v2 =
        (roundOp (((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • ttForwardEuler roundOp L dt u1)) -
          (((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • ttForwardEuler roundOp L dt u1))) +
        (1 / 4 : ℝ) • (ttForwardEuler roundOp L dt u1 - forwardEulerStep L dt v1) := by
      simp only [u2, v2, smul_sub]; abel
    rw [hsplit]
    have hfe1 := norm_ttForwardEuler_sub_forwardEulerStep_le hdt hL hround u1 v1
    have hnorm : ‖(roundOp (((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • ttForwardEuler roundOp L dt u1)) -
          (((3 / 4 : ℝ) • u) + ((1 / 4 : ℝ) • ttForwardEuler roundOp L dt u1))) +
        (1 / 4 : ℝ) • (ttForwardEuler roundOp L dt u1 - forwardEulerStep L dt v1)‖ ≤
        ε + (1 / 4) * ‖ttForwardEuler roundOp L dt u1 - forwardEulerStep L dt v1‖ :=
      (norm_add_le _ _).trans (add_le_add (hround _) (by
        rw [norm_smul (1 / 4 : ℝ) (ttForwardEuler roundOp L dt u1 - forwardEulerStep L dt v1),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]))
    have ha_he1 : a * ‖u1 - v1‖ ≤ a * ε := mul_le_mul_of_nonneg_left he1 ha
    linarith
  have hsplit3 : ttSSPRK3Step roundOp L dt u - ttSSPRK3Step id L dt u =
      (roundOp (((1 / 3 : ℝ) • u) + ((2 / 3 : ℝ) • ttForwardEuler roundOp L dt u2)) -
        (((1 / 3 : ℝ) • u) + ((2 / 3 : ℝ) • ttForwardEuler roundOp L dt u2))) +
      (2 / 3 : ℝ) • (ttForwardEuler roundOp L dt u2 - forwardEulerStep L dt v2) := by
    simp only [ttSSPRK3Step_def, ttForwardEuler_id, id_eq, u1, u2, v1, v2, smul_sub]; abel
  rw [hsplit3]
  have hfe2 := norm_ttForwardEuler_sub_forwardEulerStep_le hdt hL hround u2 v2
  have hnorm3 : ‖roundOp (((1 / 3 : ℝ) • u) + ((2 / 3 : ℝ) • ttForwardEuler roundOp L dt u2)) -
        (((1 / 3 : ℝ) • u) + ((2 / 3 : ℝ) • ttForwardEuler roundOp L dt u2)) +
      (2 / 3 : ℝ) • (ttForwardEuler roundOp L dt u2 - forwardEulerStep L dt v2)‖ ≤
      ε + (2 / 3) * ‖ttForwardEuler roundOp L dt u2 - forwardEulerStep L dt v2‖ :=
    (norm_add_le _ _).trans (add_le_add (hround _) (by
      rw [norm_smul (2 / 3 : ℝ) (ttForwardEuler roundOp L dt u2 - forwardEulerStep L dt v2),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]))
  have ha_he2 : a * ‖u2 - v2‖ ≤ a * ((5 / 4 + (1 / 4) * a) * ε) :=
    mul_le_mul_of_nonneg_left he2 ha
  linarith [show ε + (2 / 3) * (ε + a * ((5 / 4 + (1 / 4) * a) * ε)) =
    (5 / 3 + (5 / 6) * a + (1 / 6) * a ^ 2) * ε by ring]

end DynamicEpsAndTTSSPRK3

end Papers.arxiv_2408_03483
