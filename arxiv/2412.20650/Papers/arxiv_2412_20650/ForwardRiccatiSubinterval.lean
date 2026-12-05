module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.EquivCost
public import Papers.arxiv_2412_20650.ForwardConnection
public import Papers.arxiv_2412_20650.ForwardRiccatiContinuation

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Subinterval Closed-Loop SDEs and Mean-Process ODE Helpers

Subinterval feedback well-posedness, mean-process ODE characterization, symmetric quadratic-form
norm bounds, and left extensions of subinterval Riccati solutions for Wencan Wang and Huanjun
Zhang, *Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`, Section 3.1, `Corollary 3.2`).

## Main declarations

- **Symmetric norm & block-vector helpers**:
  `Papers.arxiv_2412_20650.norm_le_of_isSymm_inner_le`,
  `Papers.arxiv_2412_20650.stackVec`, `Papers.arxiv_2412_20650.fstOfStack`,
  `Papers.arxiv_2412_20650.sndOfStack`.
- **Time-gating & mean ODE uniqueness**:
  `Papers.arxiv_2412_20650.memDetLinfty_ite_le`,
  `Papers.arxiv_2412_20650.MemProgressiveL2.ite_le`,
  `Papers.arxiv_2412_20650.MemProgressiveL2.ite_Ioc`,
  `Papers.arxiv_2412_20650.isVecItoProcessOn_expectedProcess`,
  `Papers.arxiv_2412_20650.expectedProcess_eq_add_intervalIntegral_of_isVecItoProcessOn`,
  `Papers.arxiv_2412_20650.detLinearODE_eqOn_of_integral_eq`,
  `Papers.arxiv_2412_20650.expectedProcess_eq_fundamentalMatrix_of_zero_left`,
  `Papers.arxiv_2412_20650.expectedProcess_eq_zero_of_zero_mean`.
- **Closed-loop feedback & Riccati left extension**:
  `Papers.arxiv_2412_20650.exists_closedLoop_forwardStateSolOn`,
  `Papers.arxiv_2412_20650.IsForwardRiccati1SolOn.extLeft`,
  `Papers.arxiv_2412_20650.IsForwardRiccati2SolOn.extLeft`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1
  (`Corollary 3.2`, `lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Symmetric Matrix Norm Bound & Block-Vector Helpers -/

section NormAndBlockHelpers

private lemma norm_sq_frobenius_eq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin p, ∑ j : Fin q, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num [Real.norm_eq_abs, sq_abs]

/-- Bounds the Frobenius norm of a symmetric matrix `S` by its quadratic-form supremum on the unit
sphere via polarization (`‖S‖ ≤ n * K`). -/
theorem norm_le_of_isSymm_inner_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ x : EuclideanSpace ℝ (Fin n), |⟪matVecMul S x, x⟫_ℝ| ≤ K * ‖x‖ ^ 2) :
    ‖S‖ ≤ (n : ℝ) * K := by
  have hentry (i j : Fin n) : |S i j| ≤ K := by
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
    have hni : ‖ei‖ = 1 := by simp [ei]
    have hnj : ‖ej‖ = 1 := by simp [ej]
    have hij : ⟪matVecMul S ej, ei⟫_ℝ = S i j := by
      rw [PiLp.inner_apply]
      have h1 (k : Fin n) : ej.ofLp k = if k = j then 1 else 0 := by
        simp [ej, EuclideanSpace.single]
      simp [ei, EuclideanSpace.single, Matrix.mulVec, dotProduct, h1]
    have hpol : ⟪matVecMul S (ei + ej), ei + ej⟫_ℝ - ⟪matVecMul S (ei - ej), ei - ej⟫_ℝ =
        4 * S i j := by
      have hsymm : ⟪matVecMul S ei, ej⟫_ℝ = S i j :=
        (inner_matVecMul_symm hS ei ej).trans ((real_inner_comm _ _).trans hij)
      rw [matVecMul_add, matVecMul_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, hsymm, hij]
      ring
    have hpar : ‖ei + ej‖ ^ 2 + ‖ei - ej‖ ^ 2 = 4 := by
      have h := parallelogram_law_with_norm ℝ ei ej
      rw [hni, hnj] at h; norm_num at h; exact h
    have h4 : 4 * |S i j| ≤ 4 * K := by
      calc 4 * |S i j| = |4 * S i j| := by rw [abs_mul]; norm_num
        _ = |⟪matVecMul S (ei + ej), ei + ej⟫_ℝ - ⟪matVecMul S (ei - ej), ei - ej⟫_ℝ| := by
            rw [hpol]
        _ ≤ |⟪matVecMul S (ei + ej), ei + ej⟫_ℝ| + |⟪matVecMul S (ei - ej), ei - ej⟫_ℝ| :=
            abs_sub _ _
        _ ≤ K * ‖ei + ej‖ ^ 2 + K * ‖ei - ej‖ ^ 2 := add_le_add (hle _) (hle _)
        _ = 4 * K := by rw [← mul_add, hpar, mul_comm]
    linarith
  have hsq : ‖S‖ ^ 2 ≤ ((n : ℝ) * K) ^ 2 := by
    rw [norm_sq_frobenius_eq]
    calc ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2
        ≤ ∑ _ : Fin n, ∑ _ : Fin n, K ^ 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
      _ = ((n : ℝ) * K) ^ 2 := by simp [mul_pow]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Stacked `(n + m)`-dimensional Euclidean vector combining `v : ℝ^n` and `u : ℝ^m`. -/
def stackVec {n m : ℕ} (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  matVecMul (blockInl n m) v + matVecMul (blockInr n m) u

/-- Definitional expansion of `stackVec`. -/
theorem stackVec_def {n m : ℕ} (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    stackVec v u = matVecMul (blockInl n m) v + matVecMul (blockInr n m) u := by rfl

/-- Left (`n`-dimensional) block projection of a stacked vector. -/
def fstOfStack {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin n) :=
  matVecMul (blockInl n m)ᵀ z

/-- Definitional expansion of `fstOfStack`. -/
theorem fstOfStack_def {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    fstOfStack z = matVecMul (blockInl n m)ᵀ z := by rfl

/-- Right (`m`-dimensional) block projection of a stacked vector. -/
def sndOfStack {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin m) :=
  matVecMul (blockInr n m)ᵀ z

/-- Definitional expansion of `sndOfStack`. -/
theorem sndOfStack_def {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    sndOfStack z = matVecMul (blockInr n m)ᵀ z := by rfl

@[simp] private lemma blockInl_castAdd (n m : ℕ) (i j : Fin n) :
    blockInl n m (Fin.castAdd m i) j = if i = j then 1 else 0 := by
  rw [blockInl_def, colStackMat_castAdd, Matrix.one_apply]

@[simp] private lemma blockInl_natAdd (n m : ℕ) (i : Fin m) (j : Fin n) :
    blockInl n m (Fin.natAdd n i) j = 0 := by
  rw [blockInl_def, colStackMat_natAdd, Matrix.zero_apply]

@[simp] private lemma blockInr_castAdd (n m : ℕ) (i : Fin n) (j : Fin m) :
    blockInr n m (Fin.castAdd m i) j = 0 := by
  rw [blockInr_def, colStackMat_castAdd, Matrix.zero_apply]

@[simp] private lemma blockInr_natAdd (n m : ℕ) (i j : Fin m) :
    blockInr n m (Fin.natAdd n i) j = if i = j then 1 else 0 := by
  rw [blockInr_def, colStackMat_natAdd, Matrix.one_apply]

private lemma blockInlT_mul_inl (n m : ℕ) : (blockInl n m)ᵀ * blockInl n m = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [Matrix.one_apply, eq_comm]

private lemma blockInrT_mul_inr (n m : ℕ) : (blockInr n m)ᵀ * blockInr n m = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [Matrix.one_apply, eq_comm]

private lemma blockInlT_mul_inr (n m : ℕ) : (blockInl n m)ᵀ * blockInr n m = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp

private lemma blockInrT_mul_inl (n m : ℕ) : (blockInr n m)ᵀ * blockInl n m = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp

private lemma blockInl_mul_T_add (n m : ℕ) :
    blockInl n m * (blockInl n m)ᵀ + blockInr n m * (blockInr n m)ᵀ = 1 := by
  ext k l
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective l <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, blockInl_castAdd, blockInl_natAdd,
      blockInr_castAdd, blockInr_natAdd, mul_ite, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply]
  · simp
  · simp [Fin.ext_iff, show (i : ℕ) ≠ n + j by omega]
  · simp [Fin.ext_iff, show n + (i : ℕ) ≠ j by omega]
  · simp

@[simp] theorem fstOfStack_stackVec {n m : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : fstOfStack (stackVec v u) = v := by
  simp [fstOfStack, stackVec, matVecMul_matVecMul, blockInlT_mul_inl, blockInlT_mul_inr]

@[simp] theorem sndOfStack_stackVec {n m : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : sndOfStack (stackVec v u) = u := by
  simp [sndOfStack, stackVec, matVecMul_matVecMul, blockInrT_mul_inl, blockInrT_mul_inr]

@[simp] theorem stackVec_fst_snd {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    stackVec (fstOfStack z) (sndOfStack z) = z := by
  simp [stackVec, fstOfStack, sndOfStack, matVecMul_matVecMul, ← add_matVecMul, blockInl_mul_T_add]

@[simp] theorem norm_sq_stackVec {n m : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ‖stackVec v u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq v,
    ← real_inner_self_eq_norm_sq u]
  simp only [stackVec, inner_add_left, inner_add_right, inner_matVecMul_left, matVecMul_matVecMul,
    blockInlT_mul_inl, blockInrT_mul_inr, blockInlT_mul_inr, blockInrT_mul_inl, one_matVecMul,
    zero_matVecMul, inner_zero_right, add_zero, zero_add]

theorem inner_symmBlockMat_stackVec {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪matVecMul (symmBlockMat A₁₁ A₁₂ A₂₂) (stackVec v u), stackVec v u⟫_ℝ =
      ⟪matVecMul A₁₁ v, v⟫_ℝ + 2 * ⟪matVecMul A₁₂ u, v⟫_ℝ + ⟪matVecMul A₂₂ u, u⟫_ℝ := by
  have hL : matVecMul (blockInl n m)ᵀ (stackVec v u) = v := fstOfStack_stackVec v u
  have hR : matVecMul (blockInr n m)ᵀ (stackVec v u) = u := sndOfStack_stackVec v u
  rw [symmBlockMat_eq_sum]
  simp only [add_matVecMul, Matrix.mul_assoc, ← matVecMul_matVecMul, hL, hR,
    inner_add_left, inner_matVecMul_left]
  have hc : ⟪v, matVecMul A₁₂ᵀᵀ u⟫_ℝ = ⟪u, matVecMul A₁₂ᵀ v⟫_ℝ := by
    rw [Matrix.transpose_transpose, real_inner_comm, inner_matVecMul_left]
  rw [hc]; ring

theorem inner_colStackMat_stackVec {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪matVecMul (colStackMat L₁ L₂) x, stackVec v u⟫_ℝ =
      ⟪matVecMul L₁ x, v⟫_ℝ + ⟪matVecMul L₂ x, u⟫_ℝ := by
  rw [colStackMat_eq_add]
  simp only [add_matVecMul, ← matVecMul_matVecMul, inner_add_left, inner_matVecMul_left]
  rw [show matVecMul (blockInl n m)ᵀ (stackVec v u) = v from fstOfStack_stackVec v u,
    show matVecMul (blockInr n m)ᵀ (stackVec v u) = u from sndOfStack_stackVec v u]

theorem norm_stackVec_le {n m : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ‖stackVec v u‖ ≤ ‖v‖ + ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_stackVec]; nlinarith [norm_nonneg v, norm_nonneg u]

theorem norm_fstOfStack_le {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    ‖fstOfStack z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := norm_sq_stackVec (fstOfStack z) (sndOfStack z)
  rw [stackVec_fst_snd] at h; linarith [sq_nonneg ‖sndOfStack z‖]

theorem norm_sndOfStack_le {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    ‖sndOfStack z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := norm_sq_stackVec (fstOfStack z) (sndOfStack z)
  rw [stackVec_fst_snd] at h; linarith [sq_nonneg ‖fstOfStack z‖]

end NormAndBlockHelpers

/-! ### 2. Time-Gating Helpers for `MemDetLinfty` and `MemProgressiveL2` -/

section TimeGating

/-- Piecewise combination `if t ≤ t₁ then M₁ t else M₂ t` preserves `MemDetLinfty T`. -/
theorem memDetLinfty_ite_le {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} (t₁ : ℝ)
    {M₁ M₂ : ℝ → E} (h₁ : MemDetLinfty T M₁) (h₂ : MemDetLinfty T M₂) :
    MemDetLinfty T (fun t ↦ if t ≤ t₁ then M₁ t else M₂ t) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁.exists_ae_norm_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₂.exists_ae_norm_le
  refine (memDetLinfty_iff_exists_ae_norm_le T _).mpr ⟨?_, max C₁ C₂, le_max_of_le_left hC₁0, ?_⟩
  · have hm : MeasurableSet {t : Icc (0 : ℝ) T | (t : ℝ) ≤ t₁} :=
      measurable_subtype_coe measurableSet_Iic
    exact h₁.1.ite hm h₂.1
  · filter_upwards [hC₁, hC₂] with t ht₁ ht₂
    split_ifs with h
    · exact ht₁.trans (le_max_left _ _)
    · exact ht₂.trans (le_max_right _ _)

/-- Piecewise combination `if t₁ < t then M₁ t else M₂ t` preserves `MemDetLinfty T`. -/
theorem memDetLinfty_ite_lt {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} (t₁ : ℝ)
    {M₁ M₂ : ℝ → E} (h₁ : MemDetLinfty T M₁) (h₂ : MemDetLinfty T M₂) :
    MemDetLinfty T (fun t ↦ if t₁ < t then M₁ t else M₂ t) := by
  have heq : (fun t ↦ if t₁ < t then M₁ t else M₂ t) = fun t ↦ if t ≤ t₁ then M₂ t else M₁ t := by
    funext t; by_cases h : t ≤ t₁ <;> simp [h, not_le.mp]
  rw [heq]; exact memDetLinfty_ite_le t₁ h₂ h₁

/-- Piecewise combination `if t ≤ t₁ then u₁ t ω else u₂ t ω` preserves `MemProgressiveL2`. -/
theorem MemProgressiveL2.ite_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} (t₁ : ℝ≥0)
    {u₁ u₂ : ℝ≥0 → Ω → E} (h₁ : MemProgressiveL2 ℱ P T u₁)
    (h₂ : MemProgressiveL2 ℱ P T u₂) :
    MemProgressiveL2 ℱ P T (fun t ω ↦ if t ≤ t₁ then u₁ t ω else u₂ t ω) := by
  have hprog : IsProgMeasurableOn ℱ T (fun t ω ↦ if t ≤ t₁ then u₁ t ω else u₂ t ω) := by
    intro t ht
    have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
        {p : Set.Iic t × Ω | p.1.1 ≤ t₁} :=
      (measurable_subtype_coe.comp measurable_fst) measurableSet_Iic
    exact (h₁.1 t ht).ite hm (h₂.1 t ht)
  refine ⟨hprog, (h₁.2.norm.add h₂.2.norm).of_le hprog.aestronglyMeasurable_prod
    (.of_forall fun p ↦ ?_)⟩
  change ‖if p.1 ≤ t₁ then u₁ p.1 p.2 else u₂ p.1 p.2‖ ≤ ‖‖u₁ p.1 p.2‖ + ‖u₂ p.1 p.2‖‖
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  split_ifs <;> linarith [norm_nonneg (u₁ p.1 p.2), norm_nonneg (u₂ p.1 p.2)]

/-- Time-interval restriction `if a < t ∧ t ≤ b then u t ω else 0` preserves
`MemProgressiveL2`. -/
theorem MemProgressiveL2.ite_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} (a b : ℝ≥0)
    {u : ℝ≥0 → Ω → E} (hu : MemProgressiveL2 ℱ P T u) :
    MemProgressiveL2 ℱ P T (fun t ω ↦ if a < t ∧ t ≤ b then u t ω else 0) := by
  have hprog : IsProgMeasurableOn ℱ T (fun t ω ↦ if a < t ∧ t ≤ b then u t ω else 0) := by
    intro t ht
    have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
        {p : Set.Iic t × Ω | a < p.1.1 ∧ p.1.1 ≤ b} :=
      (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc
    exact (hu.1 t ht).ite hm stronglyMeasurable_zero
  refine ⟨hprog, hu.2.of_le hprog.aestronglyMeasurable_prod (.of_forall fun p ↦ ?_)⟩
  change ‖if a < p.1 ∧ p.1 ≤ b then u p.1 p.2 else 0‖ ≤ ‖u p.1 p.2‖
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg (u p.1 p.2)

theorem expectedProcess_ite_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Measure Ω) (t₁ t : ℝ≥0)
    (u₁ u₂ : ℝ≥0 → Ω → E) :
    expectedProcess P (fun s ω ↦ if s ≤ t₁ then u₁ s ω else u₂ s ω) t =
      if t ≤ t₁ then expectedProcess P u₁ t else expectedProcess P u₂ t := by
  by_cases h : t ≤ t₁ <;> simp [expectedProcess_apply, h]

theorem expectedProcess_ite_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Measure Ω) (a b t : ℝ≥0)
    (u : ℝ≥0 → Ω → E) :
    expectedProcess P (fun s ω ↦ if a < s ∧ s ≤ b then u s ω else 0) t =
      if a < t ∧ t ≤ b then expectedProcess P u t else 0 := by
  by_cases h : a < t ∧ t ≤ b <;> simp [expectedProcess_apply, h]

end TimeGating

/-! ### 3. Mean-Process ODE Characterization and Closed-Loop Feedback SDEs -/

section MeanODEAndClosedLoop

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m d : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma isVecItoProcessOn_const (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsVecItoProcessOn hW T (fun _ ↦ c) 0 0 (fun _ _ ↦ c) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  refine ⟨memAtTimeL2_const ℱ P 0 c, memProgressiveL2_zero ℱ P T, memProgressiveL2_zero ℱ P T,
    isProgMeasurableOn_const ℱ T c, .of_forall fun _ ↦ continuousOn_const, fun i ↦
      ⟨0, 0, .rfl, .rfl, isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _,
        h0_bi, h0_bi, fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const,
        fun t ↦ ((hW.itoIntegral_zero_indist hc).ae_eq_eval t).mono fun ω hI0 ↦ by
          have hI0' : hW.itoIntegral 0 t ω = 0 := hI0; simp [hI0']⟩⟩⟩

private lemma continuousOn_expectedProcess [IsProbabilityMeasure P] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : MemContinuousL2 ℱ P T X) :
    ContinuousOn (expectedProcess P X) (Icc 0 T) := by
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_seqContinuous.mpr fun u t₀ hu ↦ ?_)
  simpa only [Function.comp_def, Set.domRestrict_apply, expectedProcess_apply] using
    tendsto_integral_of_dominated_convergence S
      (fun k ↦ ((hX.1.stronglyMeasurable_eval (u k).2.2).mono (ℱ.le _)).aestronglyMeasurable)
      (hX.2.2.integrable one_le_two)
      (fun k ↦ hX.2.1.mono fun ω hcX ↦
        le_csSup (isCompact_Icc.image_of_continuousOn hcX.norm).bddAbove ⟨u k, (u k).2, rfl⟩)
      (hX.2.1.mono fun ω hcX ↦ (hcX t₀ t₀.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_subtype_val.tendsto t₀).comp hu) (.of_forall fun k ↦ (u k).2)))

/-- The deterministic mean process `t ↦ expectedProcess P X t` of an `IsVecItoProcessOn` solves
the corresponding zero-diffusion deterministic `IsVecItoProcessOn`. -/
theorem isVecItoProcessOn_expectedProcess {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsVecItoProcessOn hW T X₀ b σ X) :
    IsVecItoProcessOn hW T (fun _ ↦ ∫ ω, X₀ ω ∂P) (fun t _ ↦ expectedProcess P b t) 0
      (fun t _ ↦ expectedProcess P X t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X₀' : Ω → EuclideanSpace ℝ (Fin d) := fun _ ↦ ∫ ω, X₀ ω ∂P
  let b' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t _ ↦ expectedProcess P b t
  let X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t _ ↦ expectedProcess P X t
  let E_X := vecItoProcessOn hW T X₀' b' 0
  have hb' := h.memProgressiveL2_drift.expectedProcess
  have h0' : MemProgressiveL2 ℱ P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :=
    memProgressiveL2_zero ℱ P T
  have hE_ito := isVecItoProcessOn_vecItoProcessOn hW hc
    (memAtTimeL2_const ℱ P 0 (∫ ω, X₀ ω ∂P)) hb' h0'
  change IsVecItoProcessOn hW T X₀' b' 0 X'
  have hEX_ae : ∀ t ≤ T, E_X t =ᵐ[P] X' t := fun t ht ↦ by
    have hcoord (i : Fin d) : (fun ω ↦ (E_X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X' t ω).ofLp i := by
      obtain ⟨bi', σi', hbi', hσi', hi'⟩ := hE_ito.2.2.2.2.2 i
      obtain ⟨bi, σi, hbi, _, hi⟩ := h.2.2.2.2.2 i
      have h_int_0 : hW.itoIntegral σi' t =ᵐ[P] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp <| by
        rw [hW.eLpNorm_itoIntegral_eq hc hi'.brownianIntegrable_diffusion t,
          eLpNorm_congr_ae ((hσi'.filter_mono (ae_mono (prod_timeMeasure_mono P ht))).mono
            fun p hp ↦ by simpa [Function.uncurry] using hp),
          show (fun _ : ℝ≥0 × Ω ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero]
      have hbi'_int : Integrable (Function.uncurry bi') ((timeMeasure t).prod P) :=
        ((memLp_coord_timeMeasure ht hb'.2 i).ae_eq
          (hbi'.filter_mono (ae_mono (prod_timeMeasure_mono P ht))).symm).integrable one_le_two
      have hb'_int : Integrable (fun p : ℝ≥0 × Ω ↦ (b' p.1 p.2).ofLp i)
          ((timeMeasure t).prod P) := (memLp_coord_timeMeasure ht hb'.2 i).integrable one_le_two
      have hb_int : Integrable (fun p : ℝ≥0 × Ω ↦ (b p.1 p.2).ofLp i)
          ((timeMeasure t).prod P) :=
        (memLp_coord_timeMeasure ht h.memProgressiveL2_drift.2 i).integrable one_le_two
      have hdiff_int := (hbi'_int.sub hb'_int).norm
      have hae_ω : ∀ᵐ ω ∂P, ∫ s, |bi' s ω - (b' s ω).ofLp i| ∂(timeMeasure t) = 0 := by
        simp_rw [← Real.norm_eq_abs]
        refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ integral_nonneg fun _ ↦
          norm_nonneg _) hdiff_int.integral_prod_right).mp ?_ |>.mono fun _ hω ↦
          le_antisymm hω.le (integral_nonneg fun _ ↦ norm_nonneg _)
        rw [← integral_prod_symm _ hdiff_int]
        have hzero : (fun a : ℝ≥0 × Ω ↦ ‖(Function.uncurry bi' -
            fun (p : ℝ≥0 × Ω) ↦ (b' p.1 p.2).ofLp i) a‖) =ᵐ[(timeMeasure t).prod P] 0 := by
          filter_upwards [hbi'.filter_mono (ae_mono (prod_timeMeasure_mono P ht))] with p hp
          dsimp only [Function.uncurry, Pi.sub_apply, Pi.zero_apply] at hp ⊢
          rw [hp, sub_self, norm_zero]
        rw [integral_congr_ae hzero]; simp only [Pi.zero_apply, integral_zero]
      have h_prod_b : ∫ p, (b' p.1 p.2).ofLp i ∂((timeMeasure t).prod P) =
          ∫ p, (b p.1 p.2).ofLp i ∂((timeMeasure t).prod P) := by
        rw [integral_prod _ hb'_int, integral_prod _ hb_int]
        refine integral_congr_ae (((h.memProgressiveL2_drift.2.mono_measure
          (prod_timeMeasure_mono P ht) |>.integrable one_le_two).prod_right_ae).mono fun s hs ↦ ?_)
        change (∫ _, (expectedProcess P b s).ofLp i ∂P) = ∫ ω, (b s ω).ofLp i ∂P
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, expectedProcess_apply]
        exact ((EuclideanSpace.proj i).integral_comp_comm hs).symm
      have hbi'_eq : ∀ᵐ ω ∂P,
          ∫ s, bi' s ω ∂(timeMeasure t) = ∫ p, (b p.1 p.2).ofLp i ∂((timeMeasure t).prod P) := by
        filter_upwards [hae_ω, hbi'_int.prod_left_ae, hb'_int.prod_left_ae] with ω hω hb1 hb2
        have hsub0 : ∫ s, (bi' s ω - (b' s ω).ofLp i) ∂(timeMeasure t) = 0 := norm_eq_zero.mp
          (le_antisymm ((norm_integral_le_integral_norm _).trans_eq (by
            simpa [Real.norm_eq_abs] using hω)) (norm_nonneg _))
        have hsub_eq : ∫ s, bi' s ω ∂(timeMeasure t) = ∫ s, (b' s ω).ofLp i ∂(timeMeasure t) :=
          sub_eq_zero.mp ((integral_sub hb1 hb2).symm.trans hsub0)
        rw [hsub_eq, ← h_prod_b, integral_prod _ hb'_int]
        refine (integral_congr_ae (.of_forall fun s ↦ ?_)).symm
        change (∫ _, (expectedProcess P b s).ofLp i ∂P) = (expectedProcess P b s).ofLp i
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hEX_int := hi.integral_eq hc t
      simp only [min_eq_left ht] at hEX_int
      have hX0_eq : ∫ ω, (X₀ ω).ofLp i ∂P = (∫ ω, X₀ ω ∂P).ofLp i :=
        (EuclideanSpace.proj i).integral_comp_comm (h.memAtTimeL2_init.2.integrable one_le_two)
      have hXt_eq : ∫ ω, (X t ω).ofLp i ∂P = (∫ ω, X t ω ∂P).ofLp i :=
        (EuclideanSpace.proj i).integral_comp_comm
          (((h.memContinuousL2 hc).memAtTimeL2 ht).2.integrable one_le_two)
      filter_upwards [hi'.ae_eq_decomp t, h_int_0, hbi'_eq] with ω hdec h0 hb
      rw [min_eq_left ht] at hdec
      change (E_X t ω).ofLp i = (expectedProcess P X t).ofLp i
      have hX0'i : (X₀' ω).ofLp i = ∫ ω', (X₀ ω').ofLp i ∂P := hX0_eq.symm
      have hbi_int_eq : ∫ p, bi p.1 p.2 ∂((timeMeasure t).prod P) =
          ∫ p, (b p.1 p.2).ofLp i ∂((timeMeasure t).prod P) :=
        integral_congr_ae (hbi.filter_mono (ae_mono (prod_timeMeasure_mono P ht)))
      rw [hdec, hX0'i, hb, h0, Pi.zero_apply, add_zero, ← hbi_int_eq, ← hEX_int]
      simpa only [expectedProcess_apply] using hXt_eq
    exact (eventually_all.mpr hcoord).mono fun _ hω ↦ by ext i; exact hω i
  exact hE_ito.congr (memAtTimeL2_const ℱ P 0 _) .rfl hb' .rfl h0' .rfl
    ((h.memContinuousL2 hc).memProgressiveL2.expectedProcess.1)
    (.of_forall fun _ ↦ continuousOn_expectedProcess (h.memContinuousL2 hc))
    hEX_ae

/-- Interval-integral formula for `expectedProcess P X` of any `IsVecItoProcessOn`. -/
theorem expectedProcess_eq_add_intervalIntegral_of_isVecItoProcessOn
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsVecItoProcessOn hW T X₀ b σ X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    expectedProcess P X t.toNNReal =
      ∫ ω, X₀ ω ∂P + ∫ s in (0 : ℝ)..t, expectedProcess P b s.toNNReal := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have htNN : t.toNNReal ≤ T := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hb_int : IntervalIntegrable (fun s : ℝ ↦ expectedProcess P b s.toNNReal) volume 0 t := by
    have hmem : MemLp (fun p : ℝ≥0 × Ω ↦ expectedProcess P b p.1) 2 ((timeMeasure T).prod P) :=
      h.memProgressiveL2_drift.expectedProcess.2
    have h1 : Integrable (fun u : ℝ≥0 ↦ expectedProcess P b u) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, one_smul] using
        (hmem.integrable one_le_two).integral_prod_left
    have h1' : Integrable ((fun s : ℝ ↦ expectedProcess P b s.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ))
        (timeMeasure T) := by
      simpa only [Function.comp_def, Real.toNNReal_coe] using h1
    have h2 : Integrable (fun s : ℝ ↦ expectedProcess P b s.toNNReal)
        (volume.restrict (Ioc (0 : ℝ) T)) := by
      rwa [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
        map_coe_timeMeasure] at h1'
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (h2.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
  have hEx := isVecItoProcessOn_expectedProcess hc h
  have hsingle {v : EuclideanSpace ℝ (Fin d)} (i : Fin d) :
      ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v.ofLp i := by
    rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
  ext i
  have h1 := hEx.integral_inner_eq hc (isVecItoProcessOn_const hW hc T (EuclideanSpace.single i 1))
    htNN
  have hL : ∫ _ : Ω, ⟪expectedProcess P X t.toNNReal, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ∂P =
      (expectedProcess P X t.toNNReal).ofLp i := by
    rw [integral_const, probReal_univ, one_smul, hsingle]
  have h0 : ∫ _ : Ω, ⟪∫ ω', X₀ ω' ∂P, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ∂P =
      (∫ ω', X₀ ω' ∂P).ofLp i := by
    rw [integral_const, probReal_univ, one_smul, hsingle]
  have hB : ∫ p, ⟪expectedProcess P b p.1, EuclideanSpace.single i (1 : ℝ)⟫_ℝ
        ∂((timeMeasure t.toNNReal).prod P) =
      ∫ s in (0 : ℝ)..t, (expectedProcess P b s.toNNReal).ofLp i := by
    have hi_int : Integrable (fun p : ℝ≥0 × Ω ↦ (expectedProcess P b p.1).ofLp i)
        ((timeMeasure t.toNNReal).prod P) :=
      (memLp_coord_timeMeasure htNN h.memProgressiveL2_drift.expectedProcess.2 i).integrable
        one_le_two
    have heq : ∫ p, ⟪expectedProcess P b p.1, EuclideanSpace.single i (1 : ℝ)⟫_ℝ
          ∂((timeMeasure t.toNNReal).prod P) =
        ∫ p, (expectedProcess P b p.1).ofLp i ∂((timeMeasure t.toNNReal).prod P) :=
      integral_congr_ae (.of_forall fun p ↦ hsingle i)
    rw [heq, integral_prod _ hi_int]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_timeMeasure_eq_setIntegral, Real.coe_toNNReal t ht.1,
      intervalIntegral.integral_of_le ht.1]
  have hcomm : (∫ s in (0 : ℝ)..t, expectedProcess P b s.toNNReal).ofLp i =
      ∫ s in (0 : ℝ)..t, (expectedProcess P b s.toNNReal).ofLp i :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).intervalIntegral_comp_comm
      hb_int).symm
  simp only [Pi.zero_apply, inner_zero_right, zero_add, add_zero] at h1
  rw [hL, h0, hB] at h1
  rw [PiLp.add_apply, hcomm, h1]

private lemma integrableOn_matVecMul_of_memDetLinfty_continuousOn {k : ℕ} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin k) (Fin k) ℝ} (hM : MemDetLinfty T M)
    {d : ℝ → EuclideanSpace ℝ (Fin k)} (hd : ContinuousOn d (Icc (0 : ℝ) T)) :
    IntegrableOn (fun s ↦ matVecMul (M s) (d s)) (Icc (0 : ℝ) T) := by
  obtain ⟨CM, _, hCM⟩ := hM.exists_ae_norm_le
  obtain ⟨CD, hCD⟩ := (isCompact_Icc.image_of_continuousOn hd).isBounded.exists_norm_le
  have hae : AEStronglyMeasurable (fun s ↦ matVecMul (M s) (d s))
      (volume.restrict (Icc (0 : ℝ) T)) :=
    continuous_matVecMul.comp_aestronglyMeasurable
      (hM.2.aestronglyMeasurable.prodMk (memDetLinfty_of_continuousOn hd).2.aestronglyMeasurable)
  refine (integrableOn_const (C := CM * max CD 0) (hs := measure_Icc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hCM] with s hs hsM
  exact (norm_matVecMul_le (M s) (d s)).trans (mul_le_mul hsM
    ((hCD (d s) (mem_image_of_mem d hs)).trans (le_max_left _ _)) (norm_nonneg _)
    ((norm_nonneg (M s)).trans hsM))

/-- Uniqueness for deterministic linear Carathéodory integral equations `y(t) = y₀ + ∫ M y`. -/
theorem detLinearODE_eqOn_of_integral_eq {k : ℕ} {T : ℝ≥0} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hM : MemDetLinfty T M) {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k)}
    (hy₁ : ContinuousOn y₁ (Icc (0 : ℝ) T)) (hy₂ : ContinuousOn y₂ (Icc (0 : ℝ) T))
    (hsub : ∀ t ∈ Icc (0 : ℝ) T, y₁ t - y₂ t = ∫ s in (0 : ℝ)..t, matVecMul (M s) (y₁ s - y₂ s)) :
    EqOn y₁ y₂ (Icc (0 : ℝ) T) := by
  let u : ℝ → ℝ := fun s ↦ ‖y₁ s - y₂ s‖
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) T) := (hy₁.sub hy₂).norm
  obtain ⟨L, hL0, hML⟩ := hM.exists_ae_norm_le
  have hdom_int : IntegrableOn (fun s ↦ L * u s) (Icc (0 : ℝ) T) :=
    (memDetLinfty_of_continuousOn (continuousOn_const.mul hu_cont)).integrableOn
  have hle : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ 0 + ∫ s in (0 : ℝ)..t, L * u s := by
    intro t ht
    rw [zero_add, show u t = ‖y₁ t - y₂ t‖ from rfl, hsub t ht]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hdom_int.mono_set (Icc_subset_Icc_right ht.2)))
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hML] with s hs hst
    have hst' : s ∈ Ioc (0 : ℝ) t := uIoc_of_le ht.1 ▸ hst
    exact (norm_matVecMul_le (M s) (y₁ s - y₂ s)).trans
      (mul_le_mul_of_nonneg_right (hs ⟨hst'.1.le, hst'.2.trans ht.2⟩) (norm_nonneg _))
  intro t ht
  have h0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (.of_forall fun _ ↦ hL0) hle t ht
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

private lemma memDetLinfty_mono_le {E : Type*} [NormedAddCommGroup E] {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T)
    {M : ℝ → E} (hM : MemDetLinfty T M) : MemDetLinfty t₀ M := by
  have hincl : Continuous (fun r : Icc (0 : ℝ) t₀ ↦ (⟨r.1, ⟨r.2.1,
      r.2.2.trans (NNReal.coe_le_coe.mpr ht₀)⟩⟩ : Icc (0 : ℝ) T)) :=
    continuous_subtype_val.subtype_mk _
  exact ⟨hM.1.comp_measurable hincl.measurable,
    hM.2.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht₀))
      le_rfl)⟩

/-- If an `IsForwardStateSol` has zero-mean controls `(u, v)` on `[0, t₀]` and deterministic mean
`∫ ξ = ξ₀`, then `E[X(t)] = Φ_{ATilde}(t, 0) ξ₀` for all `t ∈ [0, t₀]`. -/
theorem expectedProcess_eq_fundamentalMatrix_of_zero_left {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T t₀ : ℝ≥0} (ht₀ : t₀ ≤ T)
    {c : MeanFieldCoeffs n m} (hc_bd : IsBoundedCoeffs T c)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ : ∫ ω, ξ ω ∂P = ξ₀)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T u)
    (huv0 : ∀ t ≤ t₀, expectedProcess P u t = 0 ∧ expectedProcess P v t = 0)
    (hsol : IsForwardStateSol hW T c ξ u v X) :
    ∀ t ≤ t₀, expectedProcess P X t = matVecMul (fundamentalMatrix T c.ATilde 0 t) ξ₀ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Φ := fundamentalMatrix T c.ATilde 0
  let y₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ expectedProcess P X r.toNNReal
  let y₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ matVecMul (Φ r) ξ₀
  have hy₁_cont : ContinuousOn y₁ (Icc (0 : ℝ) t₀) := by
    have hcontX := continuousOn_expectedProcess hsol.1
    exact (hcontX.comp continuous_real_toNNReal.continuousOn fun r hr ↦
      ⟨zero_le, (Real.toNNReal_le_toNNReal (hr.2.trans (NNReal.coe_le_coe.mpr ht₀))).trans
        (by simp)⟩)
  have hy₂_ac : AbsolutelyContinuousOnInterval y₂ 0 T := by
    let clM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ matVecMul M ξ₀
          map_add' := fun M N ↦ add_matVecMul M N ξ₀
          map_smul' := fun r M ↦ smul_matVecMul r M ξ₀ } ‖ξ₀‖
        fun M ↦ (norm_matVecMul_le M ξ₀).trans_eq (mul_comm _ _)
    exact clM.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_fundamentalMatrix T c.ATilde 0)
  have hy₂_cont : ContinuousOn y₂ (Icc (0 : ℝ) t₀) :=
    (uIcc_of_le T.coe_nonneg ▸ hy₂_ac.continuousOn).mono
      (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht₀))
  have hy₂_int_eq : ∀ t ∈ Icc (0 : ℝ) T,
      y₂ t = ξ₀ + ∫ s in (0 : ℝ)..t, matVecMul (c.ATilde s) (y₂ s) := by
    let clM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ matVecMul M ξ₀
          map_add' := fun M N ↦ add_matVecMul M N ξ₀
          map_smul' := fun r M ↦ smul_matVecMul r M ξ₀ } ‖ξ₀‖
        fun M ↦ (norm_matVecMul_le M ξ₀).trans_eq (mul_comm _ _)
    have hy₂_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt y₂ (matVecMul (c.ATilde t) (y₂ t)) t := by
      filter_upwards [ae_hasDerivAt_fundamentalMatrix hc_bd.memDetLinfty_ATilde 0] with t hdt
      exact (clM.hasFDerivAt.comp_hasDerivAt t hdt).congr_deriv
        (by simp [clM, y₂, Φ, matVecMul_matVecMul])
    have hy₂_g_int : IntegrableOn (fun s ↦ matVecMul (c.ATilde s) (y₂ s)) (Icc (0 : ℝ) T) :=
      integrableOn_matVecMul_of_memDetLinfty_continuousOn hc_bd.memDetLinfty_ATilde
        (uIcc_of_le T.coe_nonneg ▸ hy₂_ac.continuousOn)
    have hint := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      T.coe_nonneg hy₂_g_int).mp ⟨hy₂_ac, hy₂_deriv⟩
    intro t ht
    have hy₂0 : y₂ 0 = ξ₀ := by
      dsimp only [y₂, Φ]; rw [fundamentalMatrix_self ⟨le_rfl, T.coe_nonneg⟩, one_matVecMul]
    rw [hint t ht, hy₂0]
  have hy₁_int_eq : ∀ t ∈ Icc (0 : ℝ) t₀,
      y₁ t = ξ₀ + ∫ s in (0 : ℝ)..t, matVecMul (c.ATilde s) (y₁ s) := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.mpr ht₀)⟩
    have hEX := expectedProcess_eq_add_intervalIntegral_of_isVecItoProcessOn hc hsol.2 htT
    dsimp only [y₁] at hEX ⊢
    rw [hEX, hξ]; congr 1
    let rNN := t.toNNReal
    have hrNN_le : rNN ≤ t₀ := by simpa [rNN] using Real.toNNReal_le_toNNReal ht.2
    have htime_le : timeMeasure rNN ≤ timeMeasure T := by
      rw [← timeMeasure_restrict_Iic_of_le (hrNN_le.trans ht₀)]; exact Measure.restrict_le_self
    have hm_X := (ae_memLp_two_of_memProgressiveL2 hsol.1.memProgressiveL2).filter_mono
      (ae_mono htime_le)
    have hm_u := (ae_memLp_two_of_memProgressiveL2 hu).filter_mono (ae_mono htime_le)
    have hm_v := (ae_memLp_two_of_memProgressiveL2 hsol.2.memProgressiveL2_diffusion).filter_mono
      (ae_mono htime_le)
    have hb_ii : IntervalIntegrable (fun s : ℝ ↦ expectedProcess P
        (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal)
        volume 0 t := by
      have h1 : Integrable (fun r : ℝ≥0 ↦ expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) r) (timeMeasure T) := by
        simpa only [Function.uncurry, integral_const, probReal_univ, one_smul] using
          (hsol.2.memProgressiveL2_drift.expectedProcess.2.integrable one_le_two).integral_prod_left
      have h1' : Integrable ((fun s : ℝ ↦ expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal) ∘
          ((↑) : ℝ≥0 → ℝ)) (timeMeasure T) := by
        simpa only [Function.comp_def, Real.toNNReal_coe] using h1
      have h2 : Integrable (fun s : ℝ ↦ expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal)
          (volume.restrict (Ioc (0 : ℝ) T)) := by
        rwa [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
          map_coe_timeMeasure] at h1'
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (h2.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right htT.2) le_rfl))
    have hR_ii : IntervalIntegrable (fun s : ℝ ↦
        matVecMul (c.ATilde s) (expectedProcess P X s.toNNReal)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_matVecMul_of_memDetLinfty_continuousOn
          (memDetLinfty_mono_le ht₀ hc_bd.memDetLinfty_ATilde) hy₁_cont).mono_set
          (Icc_subset_Icc_right ht.2))
    ext i
    have hLcomm : (∫ s in (0 : ℝ)..t, expectedProcess P
        (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal).ofLp i =
        ∫ s in (0 : ℝ)..t, (expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal).ofLp i :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).intervalIntegral_comp_comm
        hb_ii).symm
    have hRcomm : (∫ s in (0 : ℝ)..t,
        matVecMul (c.ATilde s) (expectedProcess P X s.toNNReal)).ofLp i =
        ∫ s in (0 : ℝ)..t, (matVecMul (c.ATilde s) (expectedProcess P X s.toNNReal)).ofLp i :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).intervalIntegral_comp_comm
        hR_ii).symm
    rw [hLcomm, hRcomm, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    have hL_set : ∫ s in Ioc (0 : ℝ) t, (expectedProcess P
        (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal).ofLp i =
        ∫ r, (expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) r).ofLp i
          ∂(timeMeasure rNN) := by
      rw [← Real.coe_toNNReal t ht.1]
      exact (integral_timeMeasure_eq_setIntegral rNN
        (fun r : ℝ≥0 ↦ (expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) r).ofLp i)).symm
    have hR_set : ∫ s in Ioc (0 : ℝ) t,
        (matVecMul (c.ATilde s) (expectedProcess P X s.toNNReal)).ofLp i =
        ∫ r, (matVecMul (c.ATilde (r : ℝ)) (expectedProcess P X r)).ofLp i
          ∂(timeMeasure rNN) := by
      rw [← Real.coe_toNNReal t ht.1]
      refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans
        (integral_timeMeasure_eq_setIntegral rNN
          (fun r : ℝ≥0 ↦ (matVecMul (c.ATilde (r : ℝ)) (expectedProcess P X r)).ofLp i)).symm
      rw [Real.coe_toNNReal s hs.1.le]
    rw [hL_set, hR_set]
    refine integral_congr_ae ?_
    filter_upwards [ae_timeMeasure_mem_Ioc rNN, hm_X, hm_u, hm_v] with r hr hXr hur hvr
    refine congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) ?_
    have hrt₀ : r ≤ t₀ := hr.2.trans hrNN_le
    obtain ⟨hu0, hv0⟩ := huv0 r hrt₀
    have iX := hXr.integrable one_le_two
    have iu := hur.integrable one_le_two
    have iv : Integrable (v r) P :=
      (hvr.integrable one_le_two).congr (.of_forall fun ω ↦ by simp [meanFieldSDEDiff_apply])
    have mM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)}
        (hf : Integrable f P) : Integrable (fun ω ↦ matVecMul M (f ω)) P := by
      simpa only [matVecCLM_apply] using (matVecCLM M).integrable_comp hf
    have eM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)}
        (hf : Integrable f P) : ∫ ω, matVecMul M (f ω) ∂P = matVecMul M (∫ ω, f ω ∂P) := by
      simpa only [matVecCLM_apply] using (matVecCLM M).integral_comp_comm hf
    have a1 := mM (c.A r) iX
    have a2 : Integrable (fun _ : Ω ↦ matVecMul (c.AHat r) (∫ ω', X r ω' ∂P)) P :=
      integrable_const _
    have a3 := mM (c.B r) iu
    have a4 : Integrable (fun _ : Ω ↦ matVecMul (c.BHat r) (∫ ω', u r ω' ∂P)) P :=
      integrable_const _
    have a5 := mM (c.C r) iv
    have a6 : Integrable (fun _ : Ω ↦ matVecMul (c.CHat r) (∫ ω', v r ω' ∂P)) P :=
      integrable_const _
    have i34 : Integrable (fun ω ↦ matVecMul (c.B (r : ℝ)) (u r ω) +
        matVecMul (c.BHat (r : ℝ)) (∫ ω', u r ω' ∂P)) P := a3.add a4
    have i345 : Integrable (fun ω ↦ matVecMul (c.B (r : ℝ)) (u r ω) +
        matVecMul (c.BHat (r : ℝ)) (∫ ω', u r ω' ∂P) + matVecMul (c.C (r : ℝ)) (v r ω)) P :=
      i34.add a5
    have i3456 : Integrable (fun ω ↦ matVecMul (c.B (r : ℝ)) (u r ω) +
        matVecMul (c.BHat (r : ℝ)) (∫ ω', u r ω' ∂P) + matVecMul (c.C (r : ℝ)) (v r ω) +
        matVecMul (c.CHat (r : ℝ)) (∫ ω', v r ω' ∂P)) P := i345.add a6
    have i12 : Integrable (fun ω ↦ matVecMul (c.A (r : ℝ)) (X r ω) +
        matVecMul (c.AHat (r : ℝ)) (∫ ω', X r ω' ∂P)) P := a1.add a2
    simp only [expectedProcess_apply, meanFieldSDEDrift_apply, forwardStateInhomog_apply]
    rw [integral_add i12 i3456, integral_add a1 a2, integral_add i345 a6, integral_add i34 a5,
      integral_add a3 a4, eM (c.A r) iX, eM (c.B r) iu, eM (c.C r) iv,
      integral_const, integral_const, integral_const, probReal_univ, one_smul, one_smul, one_smul]
    simp only [expectedProcess_apply] at hu0 hv0
    rw [hu0, hv0]
    simp only [matVecMul_zero, add_zero, MeanFieldCoeffs.ATilde_apply, add_matVecMul]
  have hsub : ∀ t ∈ Icc (0 : ℝ) t₀,
      y₁ t - y₂ t = ∫ s in (0 : ℝ)..t, matVecMul (c.ATilde s) (y₁ s - y₂ s) := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.mpr ht₀)⟩
    have hii₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_matVecMul_of_memDetLinfty_continuousOn
        (memDetLinfty_mono_le ht₀ hc_bd.memDetLinfty_ATilde) hy₁_cont).mono_set
        (Icc_subset_Icc_right ht.2))
    have hii₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_matVecMul_of_memDetLinfty_continuousOn
        (memDetLinfty_mono_le ht₀ hc_bd.memDetLinfty_ATilde) hy₂_cont).mono_set
        (Icc_subset_Icc_right ht.2))
    rw [hy₁_int_eq t ht, hy₂_int_eq t htT, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      hii₁ hii₂]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
    rw [matVecMul_sub]
  have heq := detLinearODE_eqOn_of_integral_eq
    (memDetLinfty_mono_le ht₀ hc_bd.memDetLinfty_ATilde) hy₁_cont hy₂_cont hsub
  intro t ht
  have hpt := heq (show (t : ℝ) ∈ Icc (0 : ℝ) t₀ from ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩)
  simpa only [y₁, y₂, Real.toNNReal_coe] using hpt

/-- If an `IsForwardStateSol` with `ξ = 0` has zero-mean controls `(u, v)`, then `E[X] = 0`. -/
theorem expectedProcess_eq_zero_of_zero_mean {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc_bd : IsBoundedCoeffs T c) {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hu : MemProgressiveL2 ℱ P T u)
    (hu0 : ∀ t ≤ T, expectedProcess P u t = 0) (hv0 : ∀ t ≤ T, expectedProcess P v t = 0)
    (hsol : IsForwardStateSol hW T c 0 u v X) :
    ∀ t ≤ T, expectedProcess P X t = 0 := fun t ht ↦ by
  have h := expectedProcess_eq_fundamentalMatrix_of_zero_left hc le_rfl hc_bd
    (by simp : ∫ ω, (0 : Ω → EuclideanSpace ℝ (Fin n)) ω ∂P = 0) hu
    (fun s hs ↦ ⟨hu0 s hs, hv0 s hs⟩) hsol t ht
  simpa only [matVecMul_zero] using h

/-- Closed-loop forward SDE well-posedness with open-loop `(u₀, v₀)` on `[0, t₁]` and coupled
affine state-feedback `Z = K₁ (X - E[X]) + K₂ E[X]` on `(t₁, T]`. -/
theorem exists_closedLoop_forwardStateSolOn (hSW : IsStandardWienerFiltration ℱ W P)
    {T t₁ : ℝ≥0} (_ht₁ : t₁ ≤ T) {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ)
    {u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu₀ : MemProgressiveL2 ℱ P T u₀) (hv₀ : MemProgressiveL2 ℱ P T v₀)
    {K₁u K₂u : ℝ → Matrix (Fin m) (Fin n) ℝ} {K₁v K₂v : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK₁u : MemDetLinfty T K₁u) (hK₂u : MemDetLinfty T K₂u)
    (hK₁v : MemDetLinfty T K₁v) (hK₂v : MemDetLinfty T K₂v) :
    ∃ (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)),
      MemProgressiveL2 ℱ P T u ∧ MemProgressiveL2 ℱ P T v ∧
        IsForwardStateSol hSW.isFilteredPreBrownian T c ξ u v X ∧
        (∀ t ≤ t₁, ∀ ω, u t ω = u₀ t ω ∧ v t ω = v₀ t ω) ∧
        (∀ t, t₁ < t → ∀ ω,
          u t ω = matVecMul (K₁u t) (X t ω - expectedProcess P X t) +
            matVecMul (K₂u t) (expectedProcess P X t) ∧
          v t ω = matVecMul (K₁v t) (X t ω - expectedProcess P X t) +
            matVecMul (K₂v t) (expectedProcess P X t)) := by
  have := hSW.isProbabilityMeasure
  let A_cl : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    if t ≤ (t₁ : ℝ) then c.A t else c.A t + c.B t * K₁u t + c.C t * K₁v t
  let AHat_cl : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    if t ≤ (t₁ : ℝ) then c.AHat t else
      c.AHat t + c.B t * (K₂u t - K₁u t) + c.BHat t * K₂u t +
        c.C t * (K₂v t - K₁v t) + c.CHat t * K₂v t
  let C_cl : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ (t₁ : ℝ) then 0 else K₁v t
  let CHat_cl : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    if t ≤ (t₁ : ℝ) then 0 else K₂v t - K₁v t
  let b_cl : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
    if t ≤ t₁ then forwardStateInhomog P c u₀ v₀ t ω else 0
  let σ_cl : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ if t ≤ t₁ then v₀ t ω else 0
  have hAcl : MemDetLinfty T A_cl := memDetLinfty_ite_le t₁ hc.1
    ((hc.1.add (hc.2.2.1.mul hK₁u)).add (hc.2.2.2.2.1.mul hK₁v))
  have hAHatcl : MemDetLinfty T AHat_cl := memDetLinfty_ite_le t₁ hc.2.1
    ((((hc.2.1.add (hc.2.2.1.mul (hK₂u.sub hK₁u))).add (hc.2.2.2.1.mul hK₂u)).add
      (hc.2.2.2.2.1.mul (hK₂v.sub hK₁v))).add (hc.2.2.2.2.2.mul hK₂v))
  have hCcl : MemDetLinfty T C_cl := memDetLinfty_ite_le t₁ (memDetLinfty_zero T) hK₁v
  have hCHatcl : MemDetLinfty T CHat_cl :=
    memDetLinfty_ite_le t₁ (memDetLinfty_zero T) (hK₂v.sub hK₁v)
  have hbcl : MemProgressiveL2 ℱ P T b_cl :=
    MemProgressiveL2.ite_le t₁ (memProgressiveL2_forwardStateInhomog hc hu₀ hv₀)
      (memProgressiveL2_zero ℱ P T)
  have hσcl : MemProgressiveL2 ℱ P T σ_cl :=
    MemProgressiveL2.ite_le t₁ hv₀ (memProgressiveL2_zero ℱ P T)
  obtain ⟨X, hX_sol⟩ := exists_isMeanFieldLinearSDESol hSW.isFilteredPreBrownian hSW.ae_continuous
    hAcl hAHatcl hCcl hCHatcl hξ hbcl hσcl
  let Xf : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ X t ω - expectedProcess P X t
  let u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun t ω ↦
    if t ≤ t₁ then u₀ t ω else
      matVecMul (K₁u t) (Xf t ω) + matVecMul (K₂u t) (expectedProcess P X t)
  let v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
    if t ≤ t₁ then v₀ t ω else
      matVecMul (K₁v t) (Xf t ω) + matVecMul (K₂v t) (expectedProcess P X t)
  have hXp : MemProgressiveL2 ℱ P T X := hX_sol.1.memProgressiveL2
  have hXfp : MemProgressiveL2 ℱ P T Xf := hXp.sub hXp.expectedProcess
  have hu : MemProgressiveL2 ℱ P T u := MemProgressiveL2.ite_le t₁ hu₀
    ((hXfp.matVecMul hK₁u).add (hXp.expectedProcess.matVecMul hK₂u))
  have hv : MemProgressiveL2 ℱ P T v := MemProgressiveL2.ite_le t₁ hv₀
    ((hXfp.matVecMul hK₁v).add (hXp.expectedProcess.matVecMul hK₂v))
  have hzero_fluct {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)}
      (hf : MemLp f 2 P) :
      ∫ ω, matVecMul M (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
    have hi := hf.integrable one_le_two
    have his : Integrable (fun ω ↦ f ω - ∫ ω', f ω' ∂P) P := hi.sub (integrable_const _)
    have h0 : ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    simpa only [matVecCLM_apply, h0, map_zero] using (matVecCLM M).integral_comp_comm his
  have hEu {t : ℝ≥0} (ht : t ≤ T) : expectedProcess P u t =
      if t ≤ t₁ then expectedProcess P u₀ t else matVecMul (K₂u t) (expectedProcess P X t) := by
    by_cases htt₁ : t ≤ t₁
    · simp only [htt₁, ↓reduceIte, expectedProcess_apply, u]
    · simp only [htt₁, ↓reduceIte, expectedProcess_apply, u, Xf]
      have hXt := (hX_sol.1.memAtTimeL2 ht).2
      have his : Integrable (fun ω ↦ X t ω - ∫ ω', X t ω' ∂P) P :=
        (hXt.integrable one_le_two).sub (integrable_const _)
      have i1 : Integrable (fun ω ↦ matVecMul (K₁u t) (X t ω - ∫ ω', X t ω' ∂P)) P := by
        simpa only [matVecCLM_apply] using (matVecCLM (K₁u t)).integrable_comp his
      rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul,
        hzero_fluct (K₁u t) hXt, zero_add]
  have hEv {t : ℝ≥0} (ht : t ≤ T) : expectedProcess P v t =
      if t ≤ t₁ then expectedProcess P v₀ t else matVecMul (K₂v t) (expectedProcess P X t) := by
    by_cases htt₁ : t ≤ t₁
    · simp only [htt₁, ↓reduceIte, expectedProcess_apply, v]
    · simp only [htt₁, ↓reduceIte, expectedProcess_apply, v, Xf]
      have hXt := (hX_sol.1.memAtTimeL2 ht).2
      have his : Integrable (fun ω ↦ X t ω - ∫ ω', X t ω' ∂P) P :=
        (hXt.integrable one_le_two).sub (integrable_const _)
      have i1 : Integrable (fun ω ↦ matVecMul (K₁v t) (X t ω - ∫ ω', X t ω' ∂P)) P := by
        simpa only [matVecCLM_apply] using (matVecCLM (K₁v t)).integrable_comp his
      rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul,
        hzero_fluct (K₁v t) hXt, zero_add]
  have hdrift : MemProgressiveL2 ℱ P T
      (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) := by
    have heq : meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X =
        fun (t : ℝ≥0) ω ↦ matVecMul (c.A (t : ℝ)) (X t ω) +
          matVecMul (c.AHat (t : ℝ)) (expectedProcess P X t) +
          forwardStateInhomog P c u v t ω := by
      funext t ω; exact meanFieldSDEDrift_apply P c.A c.AHat _ X t ω
    rw [heq]
    exact ((hXp.matVecMul hc.1).add (hXp.expectedProcess.matVecMul hc.2.1)).add
      (memProgressiveL2_forwardStateInhomog hc hu hv)
  have hdiff : MemProgressiveL2 ℱ P T (meanFieldSDEDiff P 0 0 v X) := by
    have heq : meanFieldSDEDiff P (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) 0 v X = v := by
      funext t ω; simp [meanFieldSDEDiff_apply]
    rwa [heq]
  have hsol : IsForwardStateSol hSW.isFilteredPreBrownian T c ξ u v X := by
    refine ⟨hX_sol.1, hX_sol.2.congr hξ .rfl hdrift ?_ hdiff ?_
      hX_sol.1.1 hX_sol.1.2.1 fun _ _ ↦ .rfl⟩
    · filter_upwards [ae_prod_le_of_timeMeasure P T] with p ht
      rcases p with ⟨t, ω⟩; dsimp only at ht
      have hEu' := hEu ht; have hEv' := hEv ht
      dsimp only [Function.uncurry]
      rw [meanFieldSDEDrift_apply, meanFieldSDEDrift_apply, forwardStateInhomog_apply, hEu', hEv']
      by_cases htt₁ : t ≤ t₁
      · have htt₁' : (t : ℝ) ≤ (t₁ : ℝ) := NNReal.coe_le_coe.mpr htt₁
        simp only [A_cl, AHat_cl, b_cl, u, v, htt₁, htt₁', ↓reduceIte, forwardStateInhomog_apply]
      · have htt₁' : ¬ ((t : ℝ) ≤ (t₁ : ℝ)) := fun h ↦ htt₁ (NNReal.coe_le_coe.mp h)
        simp only [A_cl, AHat_cl, b_cl, u, v, Xf, htt₁, htt₁', ↓reduceIte, Matrix.mul_sub,
          add_matVecMul, sub_matVecMul, matVecMul_add, matVecMul_sub, matVecMul_matVecMul]
        abel_nf
    · filter_upwards [ae_prod_le_of_timeMeasure P T] with p ht
      rcases p with ⟨t, ω⟩; dsimp only at ht
      dsimp only [Function.uncurry]
      by_cases htt₁ : t ≤ t₁
      · have htt₁' : (t : ℝ) ≤ (t₁ : ℝ) := NNReal.coe_le_coe.mpr htt₁
        simp only [meanFieldSDEDiff_apply, C_cl, CHat_cl, σ_cl, v, htt₁, htt₁', ↓reduceIte,
          Pi.zero_apply, zero_matVecMul]
      · have htt₁' : ¬ ((t : ℝ) ≤ (t₁ : ℝ)) := fun h ↦ htt₁ (NNReal.coe_le_coe.mp h)
        simp only [meanFieldSDEDiff_apply, C_cl, CHat_cl, σ_cl, v, Xf, htt₁, htt₁', ↓reduceIte,
          Pi.zero_apply, zero_matVecMul, add_zero, sub_matVecMul, matVecMul_sub]
        abel_nf
  refine ⟨u, v, X, hu, hv, hsol, fun t htt₁ ω ↦ ?_, fun t htt₁ ω ↦ ?_⟩
  · simp [u, v, htt₁]
  · have hnot : ¬ t ≤ t₁ := not_le.mpr htt₁
    simp [u, v, Xf, hnot]

end MeanODEAndClosedLoop

/-! ### 4. Constant Left Extension for Subinterval Riccati Solutions -/

section RiccatiLeftExtension

private lemma ac_const_glue_left {k : ℕ} {t₁ T : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {P : ℝ → Matrix (Fin k) (Fin k) ℝ} (hP : AbsolutelyContinuousOnInterval P t₁ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ if t ≤ t₁ then P t₁ else P t) 0 T := by
  let P_ext : ℝ → Matrix (Fin k) (Fin k) ℝ := fun t ↦ if t ≤ t₁ then P t₁ else P t
  have h1 : AbsolutelyContinuousOnInterval P_ext 0 t₁ :=
    ((LipschitzWith.const (P t₁)).lipschitzOnWith.absolutelyContinuousOnInterval).congr
      fun t ht ↦ by
        rw [uIcc_of_le ht₁0] at ht
        simp [P_ext, ht.2]
  have h2 : AbsolutelyContinuousOnInterval P_ext t₁ T := hP.congr fun t ht ↦ by
    rw [uIcc_of_le ht₁T] at ht
    by_cases h : t ≤ t₁
    · simp [P_ext, le_antisymm h ht.1]
    · simp [P_ext, h]
  exact h1.trans h2

/-- Constant left extension `P_ext t := if t ≤ t₁ then P t₁ else P t` of a subinterval
`IsForwardRiccati1SolOn t₁ T` solution. -/
theorem IsForwardRiccati1SolOn.extLeft {n m : ℕ} {t₁ : ℝ} {T : ℝ≥0} (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsForwardRiccati1SolOn t₁ T c w lam P) :
    let P_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ t₁ then P t₁ else P t
    AbsolutelyContinuousOnInterval P_ext 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (P_ext t).IsSymm) ∧
      MemDetLinfty T P_ext ∧ (∀ t ∈ Icc t₁ T, P_ext t = P t) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, P_ext t = P t₁) ∧
      IsUniformlyPosDefOnIcc t₁ T (fun t ↦ forwardRiccatiBlockR1 w t (P_ext t)) ∧
      ∀ᵐ t ∂volume.restrict (Icc t₁ T),
        HasDerivAt P_ext (forwardRiccati1RHS c w t (P_ext t)) t := by
  intro P_ext
  have hAc := ac_const_glue_left ht₁0 ht₁T hP.1
  have hSymm : ∀ t ∈ Icc (0 : ℝ) T, (P_ext t).IsSymm := fun t ht ↦ by
    dsimp only [P_ext]; split_ifs with h
    · exact hP.2.1 t₁ ⟨le_rfl, ht₁T⟩
    · exact hP.2.1 t ⟨le_of_not_ge h, ht.2⟩
  have hMem : MemDetLinfty T P_ext :=
    memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hAc.continuousOn)
  have hR : ∀ t ∈ Icc t₁ T, P_ext t = P t := fun t ht ↦ by
    dsimp only [P_ext]; split_ifs with h
    · rw [le_antisymm h ht.1]
    · rfl
  have hL : ∀ t ∈ Icc (0 : ℝ) t₁, P_ext t = P t₁ := fun t ht ↦ by simp [P_ext, ht.2]
  have hUp : IsUniformlyPosDefOnIcc t₁ T (fun t ↦ forwardRiccatiBlockR1 w t (P_ext t)) := by
    obtain ⟨hS, α, hα, hq⟩ := hP.2.2.2.1
    refine ⟨?_, α, hα, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hS] with t ht htS
      rwa [hR t ht]
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hq] with t ht htq x
      rw [hR t ht]; exact htq x
  have hDeriv : ∀ᵐ t ∂volume.restrict (Icc t₁ T),
      HasDerivAt P_ext (forwardRiccati1RHS c w t (P_ext t)) t := by
    have hne : ∀ᵐ t : ℝ, t ≠ t₁ := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne,
      hP.2.2.2.2] with t ht hne1 hd
    have hgt : t₁ < t := lt_of_le_of_ne ht.1 hne1.symm
    rw [hR t ht]
    exact hd.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ by
      simp [P_ext, not_le.mpr hs])
  exact ⟨hAc, hSymm, hMem, hR, hL, hUp, hDeriv⟩

/-- Constant left extension `PT_ext t := if t ≤ t₁ then PT t₁ else PT t` of a subinterval
`IsForwardRiccati2SolOn t₁ T` solution. -/
theorem IsForwardRiccati2SolOn.extLeft {n m : ℕ} {t₁ : ℝ} {T : ℝ≥0} (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {PiMat PT : ℝ → Matrix (Fin n) (Fin n) ℝ} (hPT : IsForwardRiccati2SolOn t₁ T c w lam PiMat PT) :
    let PT_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ t₁ then PT t₁ else PT t
    AbsolutelyContinuousOnInterval PT_ext 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (PT_ext t).IsSymm) ∧
      MemDetLinfty T PT_ext ∧ (∀ t ∈ Icc t₁ T, PT_ext t = PT t) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, PT_ext t = PT t₁) ∧
      ∀ᵐ t ∂volume.restrict (Icc t₁ T),
        HasDerivAt PT_ext (forwardRiccati2RHS c w t (PiMat t) (PT_ext t)) t := by
  intro PT_ext
  have hAc := ac_const_glue_left ht₁0 ht₁T hPT.1
  have hSymm : ∀ t ∈ Icc (0 : ℝ) T, (PT_ext t).IsSymm := fun t ht ↦ by
    dsimp only [PT_ext]; split_ifs with h
    · exact hPT.2.1 t₁ ⟨le_rfl, ht₁T⟩
    · exact hPT.2.1 t ⟨le_of_not_ge h, ht.2⟩
  have hMem : MemDetLinfty T PT_ext :=
    memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hAc.continuousOn)
  have hR : ∀ t ∈ Icc t₁ T, PT_ext t = PT t := fun t ht ↦ by
    dsimp only [PT_ext]; split_ifs with h
    · rw [le_antisymm h ht.1]
    · rfl
  have hL : ∀ t ∈ Icc (0 : ℝ) t₁, PT_ext t = PT t₁ := fun t ht ↦ by simp [PT_ext, ht.2]
  have hDeriv : ∀ᵐ t ∂volume.restrict (Icc t₁ T),
      HasDerivAt PT_ext (forwardRiccati2RHS c w t (PiMat t) (PT_ext t)) t := by
    have hne : ∀ᵐ t : ℝ, t ≠ t₁ := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne,
      hPT.2.2.2.2] with t ht hne1 hd
    have hgt : t₁ < t := lt_of_le_of_ne ht.1 hne1.symm
    rw [hR t ht]
    exact hd.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ by
      simp [PT_ext, not_le.mpr hs])
  exact ⟨hAc, hSymm, hMem, hR, hL, hDeriv⟩

end RiccatiLeftExtension

end Papers.arxiv_2412_20650

end
