module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_08561.Calculus
public import Papers.arxiv_2412_08561.SpectralBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gram-Reduced Levenberg--Marquardt Algorithm and Preliminary Estimates

This module formalizes the Gram-Reduced Levenberg--Marquardt (GRLM) iteration on
`EuclideanSpace ℝ (Fin d)`, together with its periodic snapshot index `π(t) = m * (t / m)`, the
baseline Gradient Descent (GD) and standard Levenberg--Marquardt (LM) iterations, the orthogonal
SVD formulation of the GRLM update, the Lipschitz continuity of the Jacobian Gram map, and the
single-step and sequence regularization/residual bounds.

## Main declarations

- **Snapshot index**: `Papers.arxiv_2412_08561.snapshotIdx`, `snapshotIdx_def`,
  `snapshotIdx_zero`, `snapshotIdx_zero_left`, `snapshotIdx_one`, `snapshotIdx_le`,
  `snapshotIdx_mul`, `snapshotIdx_mul_right`, `snapshotIdx_eq_self_of_dvd`,
  `snapshotIdx_eq_self_of_lt`, `snapshotIdx_mod_sub`, `snapshotIdx_add_lt`.
- **GRLM regularization and iteration**: `Papers.arxiv_2412_08561.grlmReg`, `grlmReg_def`,
  `grlmReg_nonneg`, `grlmReg_sq`, `grlmReg_eq_zero_iff`, `Papers.arxiv_2412_08561.grlmStep`,
  `grlmStep_def`, `grlmStep_eq_sub`, `grlmStep_sub_eq`, `Papers.arxiv_2412_08561.grlmSeq`,
  `grlmSeq_zero`, `grlmSeq_succ`, `grlmSeq_sub_eq`, `Papers.arxiv_2412_08561.grlmSnap`,
  `grlmSnap_def`, `grlmSnap_zero`, `grlmSnap_mul`, `grlmSnap_mul_right`,
  `Papers.arxiv_2412_08561.grlmStepNorm`, `grlmStepNorm_def`, `grlmStepNorm_nonneg`.
- **SVD implementation and baseline algorithms**: `Papers.arxiv_2412_08561.grlmStep_eq_svd`,
  `Papers.arxiv_2412_08561.standardLmSeq`, `standardLmSeq_zero`, `standardLmSeq_succ`,
  `Papers.arxiv_2412_08561.grlmSeq_one_eq_standardLmSeq`,
  `Papers.arxiv_2412_08561.gdStep`, `gdStep_def`, `Papers.arxiv_2412_08561.gdSeq`,
  `gdSeq_zero`, `gdSeq_succ`.
- **Lipschitz Gram bounds**: `Papers.arxiv_2412_08561.HasBoundedLipJacobian.norm_gramMatrix_le`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.norm_gramMatrix_sub_le`.
- **Step-norm and residual bounds**: `Papers.arxiv_2412_08561.grlmStep_norm_bounds`,
  `Papers.arxiv_2412_08561.grlmSeq_stepNorm_bounds`,
  `Papers.arxiv_2412_08561.grlmStep_pre_norm`, `Papers.arxiv_2412_08561.grlmStep_pre_inner`,
  `Papers.arxiv_2412_08561.grlmSeq_pre_norm`, `Papers.arxiv_2412_08561.grlmSeq_pre_inner`.

## Source correspondence

Formalizes the algorithmic definitions and preliminary bounds from
`main.tex` and `appendix.tex`
(`arXiv:2412.08561v1`):
- Snapshot index `π(t) = m ⌊t / m⌋` (`main.tex:220, 356`): `snapshotIdx` and API lemmas.
- Proposition 4, Eq. (10) (`main.tex:303-311`, `appendix.tex:20-31`):
  `HasBoundedLipJacobian.norm_gramMatrix_le`, `HasBoundedLipJacobian.norm_gramMatrix_sub_le`.
- Algorithm 1 (`main.tex:350-374`): `grlmReg`, `grlmStep`, `grlmSeq`, `grlmSnap`,
  `grlmStepNorm`.
- Lemma 5, Eq. (12) (`main.tex:376-383`,
  `appendix.tex:33-66`): `grlmStep_norm_bounds`, `grlmSeq_stepNorm_bounds`.
- Lemma 6, Eq. (13) (`main.tex:388-401`, `appendix.tex:68-89`):
  `grlmStep_pre_norm`, `grlmStep_pre_inner`, `grlmSeq_pre_norm`, `grlmSeq_pre_inner`.
- Remark 10 & Remark 16 (`main.tex:448-454, 558-564`) and Appendix I
  baseline Algorithms 2 and 3 (`appendix.tex:273-295`):
  `gdStep`, `gdSeq`, `standardLmSeq`, `grlmSeq_one_eq_standardLmSeq`.
- Orthogonal SVD implementation of the GRLM step (`main.tex:459-469`): `grlmStep_eq_svd`.

## Formalization notes

In `main.tex` (`arXiv:2412.08561v1`), line 357 inside Algorithm 1 writes
`\sqrt{c\|\J(\x_t)^{\top}\nabla f(\x_t)\|}` in the regularization term,
whereas Eq. (5) (`main.tex:201`), the formal definition of `\lambda_t` immediately
following the algorithm (`main.tex:370`), Algorithm 3 (`appendix.tex:292`), and all
convergence proofs use `\sqrt{c\|\J(\x_t)^{\top}\F(\x_t)\|}` (note that `f` is only introduced
later in Section 5 for logistic regression). `grlmReg` and `grlmStep` use `F x` accordingly.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2412_08561

/-! ### Periodic Snapshot Index -/

/-- Periodic snapshot index `π(t) = m * (t / m)`, rounding `t` down to the nearest multiple of the
Gram-reuse period `m`. -/
def snapshotIdx (m t : ℕ) : ℕ :=
  m * (t / m)

/-- Definitional unfolding of `snapshotIdx`. -/
lemma snapshotIdx_def (m t : ℕ) : snapshotIdx m t = m * (t / m) := by rfl

@[simp]
lemma snapshotIdx_zero (m : ℕ) : snapshotIdx m 0 = 0 := by
  simp [snapshotIdx]

@[simp]
lemma snapshotIdx_zero_left (t : ℕ) : snapshotIdx 0 t = 0 := by
  simp [snapshotIdx]

@[simp]
lemma snapshotIdx_one (t : ℕ) : snapshotIdx 1 t = t := by
  simp [snapshotIdx]

/-- The snapshot index never exceeds the current iteration index: `snapshotIdx m t ≤ t`. -/
lemma snapshotIdx_le (m t : ℕ) : snapshotIdx m t ≤ t :=
  Nat.mul_div_le t m

@[simp]
lemma snapshotIdx_mul (m k : ℕ) : snapshotIdx m (m * k) = m * k := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [snapshotIdx]
  · simp [snapshotIdx, Nat.mul_div_right k (Nat.pos_of_ne_zero hm)]

@[simp]
lemma snapshotIdx_mul_right (k m : ℕ) : snapshotIdx m (k * m) = k * m := by
  rw [mul_comm k m, snapshotIdx_mul, mul_comm m k]

/-- Whenever `m ∣ t`, the snapshot index equals `t`. -/
lemma snapshotIdx_eq_self_of_dvd {m t : ℕ} (h : m ∣ t) : snapshotIdx m t = t := by
  rcases h with ⟨k, rfl⟩
  exact snapshotIdx_mul m k

/-- In the initial epoch `t < m`, the snapshot index is `0`. -/
lemma snapshotIdx_eq_self_of_lt {m t : ℕ} (ht : t < m) : snapshotIdx m t = 0 := by
  simp [snapshotIdx, Nat.div_eq_zero_iff.mpr (Or.inr ht)]

/-- The offset from the current snapshot equals the remainder `t % m`:
`t - snapshotIdx m t = t % m`. -/
lemma snapshotIdx_mod_sub (m t : ℕ) : t - snapshotIdx m t = t % m := by
  have hdiv := (Nat.div_add_mod t m).symm
  rw [snapshotIdx_def]
  omega

/-- Within the `k`-th epoch (`j < m`), `snapshotIdx m (m * k + j) = m * k`. -/
lemma snapshotIdx_add_lt {m k j : ℕ} (hj : j < m) :
    snapshotIdx m (m * k + j) = m * k := by
  have hm : 0 < m := Nat.zero_le j |>.trans_lt hj
  rw [snapshotIdx_def, Nat.mul_add_div hm, Nat.div_eq_zero_iff.mpr (Or.inr hj), add_zero]

/-! ### GRLM Regularization, Single Step, and Iteration Sequence -/

section Iteration

variable {d : ℕ}

/-- Adaptive Levenberg--Marquardt regularization parameter
`λ(x) = √(c * ‖J(x)ᵀ F(x)‖)` at point `x`. -/
noncomputable def grlmReg
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (c * ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖)

/-- Definitional unfolding of `grlmReg`. -/
lemma grlmReg_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    grlmReg F c x = Real.sqrt (c * ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖) := by rfl

/-- `grlmReg F c x` is always nonnegative. -/
lemma grlmReg_nonneg
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ grlmReg F c x :=
  Real.sqrt_nonneg _

/-- For `0 ≤ c`, squaring `grlmReg F c x` recovers `c * ‖J(x)ᵀ F(x)‖`. -/
lemma grlmReg_sq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    grlmReg F c x ^ 2 = c * ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ :=
  Real.sq_sqrt (mul_nonneg hc (norm_nonneg _))

/-- For `0 < c`, `grlmReg F c x = 0` if and only if `(jacobian F x)ᵀ.toEuclideanLin (F x) = 0`. -/
lemma grlmReg_eq_zero_iff
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    grlmReg F c x = 0 ↔ (jacobian F x)ᵀ.toEuclideanLin (F x) = 0 := by
  rw [grlmReg_def, Real.sqrt_eq_zero (mul_nonneg hc.le (norm_nonneg _)),
    mul_eq_zero, or_iff_right hc.ne', norm_eq_zero]

/-- Single step of the Gram-Reduced Levenberg--Marquardt method from current point `x` using
snapshot point `z`:
`x - (G(z) + λ(x) • 1)⁻¹ J(x)ᵀ F(x)` where `G(z) = J(z)ᵀ J(z)` and `λ(x) = √(c ‖J(x)ᵀ F(x)‖)`. -/
noncomputable def grlmStep
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (z x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let g := (jacobian F x)ᵀ.toEuclideanLin (F x)
  let lam := Real.sqrt (c * ‖g‖)
  x - (gramMatrix (jacobian F z) + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin g

/-- Definitional unfolding of `grlmStep`. -/
lemma grlmStep_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    grlmStep F c z x =
      x - (gramMatrix (jacobian F z) +
        Real.sqrt (c * ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖) •
          (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin
        ((jacobian F x)ᵀ.toEuclideanLin (F x)) := by rfl

/-- Expression of `grlmStep` in terms of `grlmReg`. -/
lemma grlmStep_eq_sub
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    grlmStep F c z x =
      x - (gramMatrix (jacobian F z) +
        grlmReg F c x • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin
        ((jacobian F x)ᵀ.toEuclideanLin (F x)) := by rfl

/-- Displacement `grlmStep F c z x - x` of a single GRLM update. -/
lemma grlmStep_sub_eq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    grlmStep F c z x - x =
      -((gramMatrix (jacobian F z) +
        grlmReg F c x • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin
        ((jacobian F x)ᵀ.toEuclideanLin (F x))) :=
  sub_sub_cancel_left x _

/-- Iterate sequence `x_t` generated by the Gram-Reduced Levenberg--Marquardt (GRLM) method with
initial point `x₀`, regularization scale `c`, and Gram-reuse period `m`. -/
noncomputable def grlmSeq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m : ℕ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => grlmStep F c (grlmSeq F x₀ c m (snapshotIdx m t)) (grlmSeq F x₀ c m t)
termination_by t => t
decreasing_by
  · exact Nat.lt_succ_of_le (snapshotIdx_le m t)
  · exact Nat.lt_succ_self t

@[simp]
lemma grlmSeq_zero
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m : ℕ) :
    grlmSeq F x₀ c m 0 = x₀ := by
  rw [grlmSeq]

/-- Recurrence equation for `grlmSeq` at step `t + 1`. -/
lemma grlmSeq_succ
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m t : ℕ) :
    grlmSeq F x₀ c m (t + 1) =
      grlmStep F c (grlmSeq F x₀ c m (snapshotIdx m t)) (grlmSeq F x₀ c m t) := by
  rw [grlmSeq]

/-- Snapshot point `z_t = x_{π(t)}` used at iteration `t` of the GRLM method. -/
noncomputable def grlmSnap
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  grlmSeq F x₀ c m (snapshotIdx m t)

/-- Definitional unfolding of `grlmSnap`. -/
lemma grlmSnap_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m t : ℕ) :
    grlmSnap F x₀ c m t = grlmSeq F x₀ c m (snapshotIdx m t) := by rfl

@[simp]
lemma grlmSnap_zero
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m : ℕ) :
    grlmSnap F x₀ c m 0 = x₀ := by
  simp [grlmSnap]

@[simp]
lemma grlmSnap_mul
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m k : ℕ) :
    grlmSnap F x₀ c m (m * k) = grlmSeq F x₀ c m (m * k) := by
  simp [grlmSnap]

@[simp]
lemma grlmSnap_mul_right
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (k m : ℕ) :
    grlmSnap F x₀ c m (k * m) = grlmSeq F x₀ c m (k * m) := by
  simp [grlmSnap]

/-- Displacement `x_{t+1} - x_t` along `grlmSeq`. -/
lemma grlmSeq_sub_eq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m t : ℕ) :
    grlmSeq F x₀ c m (t + 1) - grlmSeq F x₀ c m t =
      -((gramMatrix (jacobian F (grlmSnap F x₀ c m t)) +
        grlmReg F c (grlmSeq F x₀ c m t) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin
        ((jacobian F (grlmSeq F x₀ c m t))ᵀ.toEuclideanLin (F (grlmSeq F x₀ c m t)))) := by
  rw [grlmSeq_succ, grlmSnap_def, grlmStep_sub_eq]

/-- Step-length sequence `r_t = ‖x_{t+1} - x_t‖` of the GRLM iteration. -/
noncomputable def grlmStepNorm
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m t : ℕ) : ℝ :=
  ‖grlmSeq F x₀ c m (t + 1) - grlmSeq F x₀ c m t‖

/-- Definitional unfolding of `grlmStepNorm`. -/
lemma grlmStepNorm_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m t : ℕ) :
    grlmStepNorm F x₀ c m t = ‖grlmSeq F x₀ c m (t + 1) - grlmSeq F x₀ c m t‖ := by rfl

/-- The step length `grlmStepNorm` is always nonnegative. -/
lemma grlmStepNorm_nonneg
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (m t : ℕ) :
    0 ≤ grlmStepNorm F x₀ c m t :=
  norm_nonneg _

/-! ### SVD Implementation and Baseline Algorithms (GD and Standard LM) -/

/-- Orthogonal SVD formula for the GRLM update: whenever `0 < grlmReg F c x` and the snapshot
Jacobian factors as `jacobian F z = U * diagonal σ * Vᵀ` with `U, V` orthogonal, the matrix
inversion in `grlmStep F c z x` reduces to inverting the positive diagonal matrix
`diagonal σ ^ 2 + grlmReg F c x • 1`. -/
theorem grlmStep_eq_svd
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (z x : EuclideanSpace ℝ (Fin d))
    {U V : Matrix.orthogonalGroup (Fin d) ℝ} {σ : Fin d → ℝ}
    (hJ : jacobian F z =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
        (V : Matrix (Fin d) (Fin d) ℝ)ᵀ)
    (hlam : 0 < grlmReg F c x) :
    grlmStep F c z x =
      x - ((V : Matrix (Fin d) (Fin d) ℝ) *
        (Matrix.diagonal σ ^ 2 + grlmReg F c x • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        (V : Matrix (Fin d) (Fin d) ℝ)ᵀ).toEuclideanLin
        ((jacobian F x)ᵀ.toEuclideanLin (F x)) := by
  rw [grlmStep_eq_sub, inv_gramMatrix_add_smul_one_of_svd hJ hlam]

/-- Iterate sequence of the standard regularized Levenberg--Marquardt method (updating the Gram
matrix at every step `z_t = x_t`). -/
noncomputable def standardLmSeq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => grlmStep F c (standardLmSeq F x₀ c t) (standardLmSeq F x₀ c t)

@[simp]
lemma standardLmSeq_zero
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    standardLmSeq F x₀ c 0 = x₀ := by rfl

/-- Recurrence equation for `standardLmSeq` at step `t + 1`. -/
lemma standardLmSeq_succ
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) (t : ℕ) :
    standardLmSeq F x₀ c (t + 1) =
      grlmStep F c (standardLmSeq F x₀ c t) (standardLmSeq F x₀ c t) := by rfl

/-- When the Gram-reuse period is `m = 1`, the GRLM iteration coincides with the standard
regularized Levenberg--Marquardt iteration. -/
theorem grlmSeq_one_eq_standardLmSeq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    grlmSeq F x₀ c 1 = standardLmSeq F x₀ c := by
  funext t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [grlmSeq_succ, snapshotIdx_one, ih, standardLmSeq_succ]

/-- Single step of Gradient Descent on the nonlinear least-squares objective `φ(x) = ‖F(x)‖² / 2`:
`x - η • J(x)ᵀ F(x)`. -/
noncomputable def gdStep
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - η • (jacobian F x)ᵀ.toEuclideanLin (F x)

/-- Definitional unfolding of `gdStep`. -/
lemma gdStep_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gdStep F η x = x - η • (jacobian F x)ᵀ.toEuclideanLin (F x) := by rfl

/-- Iterate sequence of Gradient Descent for solving nonlinear equations with initial point `x₀`
and stepsize `η`. -/
noncomputable def gdSeq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => gdStep F η (gdSeq F x₀ η t)

@[simp]
lemma gdSeq_zero
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    gdSeq F x₀ η 0 = x₀ := by rfl

/-- Recurrence equation for `gdSeq` at step `t + 1`. -/
lemma gdSeq_succ
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (t : ℕ) :
    gdSeq F x₀ η (t + 1) = gdStep F η (gdSeq F x₀ η t) := by rfl

/-! ### Boundedness and Lipschitz Continuity of the Jacobian Gram Map -/

namespace HasBoundedLipJacobian

variable {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}

/-- If `F` has a bounded Lipschitz Jacobian with constants `(L₁, L₂)`, then the Gram matrix
`gramMatrix (jacobian F x)` has spectral norm at most `L₁ ^ 2` at every `x`. -/
theorem norm_gramMatrix_le (h : HasBoundedLipJacobian F L₁ L₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gramMatrix (jacobian F x)‖ ≤ L₁ ^ 2 :=
  Papers.arxiv_2412_08561.norm_gramMatrix_le (jacobian F x) (h.norm_jacobian_le x)

/-- If `F` has a bounded Lipschitz Jacobian with constants `(L₁, L₂)`, then the Gram map
`x ↦ gramMatrix (jacobian F x)` is `(2 * L₁ * L₂)`-Lipschitz in spectral norm:
`‖gramMatrix (jacobian F y) - gramMatrix (jacobian F x)‖ ≤ 2 * L₁ * L₂ * ‖x - y‖`. -/
theorem norm_gramMatrix_sub_le (h : HasBoundedLipJacobian F L₁ L₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gramMatrix (jacobian F y) - gramMatrix (jacobian F x)‖ ≤ 2 * L₁ * L₂ * ‖x - y‖ := by
  have h1 := Papers.arxiv_2412_08561.norm_gramMatrix_sub_le
    (jacobian F y) (jacobian F x) (h.norm_jacobian_le y) (h.norm_jacobian_le x)
  have h2 : ‖jacobian F y - jacobian F x‖ ≤ L₂ * ‖x - y‖ := by
    rw [norm_sub_rev]
    exact h.norm_jacobian_sub_le x y
  have hL₁ : 0 ≤ 2 * L₁ := by
    have := h.L₁_nonneg
    linarith
  calc
    ‖gramMatrix (jacobian F y) - gramMatrix (jacobian F x)‖
      ≤ 2 * L₁ * ‖jacobian F y - jacobian F x‖ := h1
    _ ≤ 2 * L₁ * (L₂ * ‖x - y‖) := mul_le_mul_of_nonneg_left h2 hL₁
    _ = 2 * L₁ * L₂ * ‖x - y‖ := by ring

end HasBoundedLipJacobian

/-! ### Step-Norm and Residual Bounds -/

/-- Reorganization of the GRLM update: when `0 < c`, the step `s = grlmStep F c z x - x` satisfies
`G(z) s + g = -λ • s`, where `g = J(x)ᵀ F(x)` and `λ = grlmReg F c x` (valid both when `g = 0` and
when `0 < λ`). -/
private lemma grlmStep_gram_add_grad_eq
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) (z x : EuclideanSpace ℝ (Fin d)) :
    (gramMatrix (jacobian F z)).toEuclideanLin (grlmStep F c z x - x) +
        (jacobian F x)ᵀ.toEuclideanLin (F x) =
      -(grlmReg F c x • (grlmStep F c z x - x)) := by
  set g := (jacobian F x)ᵀ.toEuclideanLin (F x)
  set lam := grlmReg F c x
  set G := gramMatrix (jacobian F z)
  by_cases hg : g = 0
  · have hs : grlmStep F c z x - x = 0 := by
      simp [grlmStep_sub_eq, g, hg]
    simp [hs, hg]
  · have hlam : 0 < lam := by
      have hne : lam ≠ 0 := mt (grlmReg_eq_zero_iff F hc x).mp hg
      exact lt_of_le_of_ne (grlmReg_nonneg F c x) hne.symm
    set M := G + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hunit : IsUnit M := isUnit_add_smul_one_of_posSemidef (posSemidef_gramMatrix _) hlam
    have hMs : M.toEuclideanLin (grlmStep F c z x - x) = -g := by
      rw [grlmStep_sub_eq, map_neg, toEuclideanLin_mul_inv_cancel hunit]
    have hexpand : M.toEuclideanLin (grlmStep F c z x - x) =
        G.toEuclideanLin (grlmStep F c z x - x) + lam • (grlmStep F c z x - x) := by
      have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (grlmStep F c z x - x) =
          grlmStep F c z x - x := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_one]
        rfl
      simp only [M, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hone]
    rw [hexpand] at hMs
    have h1 := congr_arg (· + g) hMs
    have h2 : G.toEuclideanLin (grlmStep F c z x - x) + g =
        -g + g - lam • (grlmStep F c z x - x) := by
      calc
        G.toEuclideanLin (grlmStep F c z x - x) + g
          = (G.toEuclideanLin (grlmStep F c z x - x) + lam • (grlmStep F c z x - x) + g) -
              lam • (grlmStep F c z x - x) := by abel
        _ = -g + g - lam • (grlmStep F c z x - x) := by rw [h1]
    simpa using h2

/-- Single-step lower and upper bounds on the GRLM step norm `r = ‖grlmStep F c z x - x‖` in terms
of `λ = grlmReg F c x`: for `0 < c` and `HasBoundedLipJacobian F L₁ L₂`,
`λ ^ 2 / (c * (L₁ ^ 2 + λ)) ≤ r` and `r ≤ λ / c`. -/
theorem grlmStep_norm_bounds
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hc : 0 < c)
    (z x : EuclideanSpace ℝ (Fin d)) :
    let lam := grlmReg F c x
    let r := ‖grlmStep F c z x - x‖
    lam ^ 2 / (c * (L₁ ^ 2 + lam)) ≤ r ∧ r ≤ lam / c := by
  dsimp only
  set g := (jacobian F x)ᵀ.toEuclideanLin (F x)
  set lam := grlmReg F c x
  set s := grlmStep F c z x - x
  set r := ‖s‖
  by_cases hg : g = 0
  · have hlam0 : lam = 0 := (grlmReg_eq_zero_iff F hc x).mpr hg
    have hs0 : s = 0 := by simp [s, grlmStep_sub_eq, g, hg]
    have hr0 : r = 0 := by simp [r, hs0]
    simp [hlam0, hr0]
  · have hlam : 0 < lam := by
      have hne : lam ≠ 0 := mt (grlmReg_eq_zero_iff F hc x).mp hg
      exact lt_of_le_of_ne (grlmReg_nonneg F c x) hne.symm
    have hlam_sq : lam ^ 2 = c * ‖g‖ := grlmReg_sq F hc.le x
    have hg_eq : ‖g‖ = lam ^ 2 / c := by
      rw [hlam_sq, mul_div_cancel_left₀ _ hc.ne']
    set G := gramMatrix (jacobian F z)
    set M := G + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
    refine ⟨?_, ?_⟩
    · have hreorg := grlmStep_gram_add_grad_eq F hc z x
      have hg_vec : g = -(G.toEuclideanLin s + lam • s) := by
        have h1 : G.toEuclideanLin s + g = -(lam • s) := hreorg
        calc
          g = (G.toEuclideanLin s + g) - G.toEuclideanLin s := by abel
          _ = -(lam • s) - G.toEuclideanLin s := by rw [h1]
          _ = -(G.toEuclideanLin s + lam • s) := by abel
      have hG_norm : ‖G‖ ≤ L₁ ^ 2 := hF.norm_gramMatrix_le z
      have hg_upper : ‖g‖ ≤ (L₁ ^ 2 + lam) * r := by
        calc
          ‖g‖ = ‖G.toEuclideanLin s + lam • s‖ := by rw [hg_vec, norm_neg]
          _ ≤ ‖G.toEuclideanLin s‖ + ‖lam • s‖ := norm_add_le _ _
          _ ≤ ‖G‖ * r + lam * r := by
            have hGs : ‖G.toEuclideanLin s‖ ≤ ‖G‖ * r := norm_toEuclideanLin_le G s
            have hls : ‖lam • s‖ = lam * r := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
            linarith
          _ ≤ L₁ ^ 2 * r + lam * r := by
            gcongr
          _ = (L₁ ^ 2 + lam) * r := by ring
      have hdenom_pos : 0 < c * (L₁ ^ 2 + lam) := by positivity
      rw [div_le_iff₀ hdenom_pos]
      have hmul : lam ^ 2 ≤ c * ((L₁ ^ 2 + lam) * r) := by
        rw [hlam_sq]
        exact mul_le_mul_of_nonneg_left hg_upper hc.le
      linarith
    · have hinv : ‖M⁻¹‖ ≤ lam⁻¹ :=
        norm_inv_add_smul_one_le_of_posSemidef (posSemidef_gramMatrix _) hlam
      have hs_eq : s = -(M⁻¹.toEuclideanLin g) := grlmStep_sub_eq F c z x
      calc
        r = ‖M⁻¹.toEuclideanLin g‖ := by rw [show r = ‖s‖ from rfl, hs_eq, norm_neg]
        _ ≤ ‖M⁻¹‖ * ‖g‖ := norm_toEuclideanLin_le M⁻¹ g
        _ ≤ lam⁻¹ * (lam ^ 2 / c) := by
          rw [← hg_eq]
          exact mul_le_mul_of_nonneg_right hinv (norm_nonneg g)
        _ = lam / c := by
          field_simp [hlam.ne', hc.ne']

/-- Sequence version of the step-norm bounds for `grlmSeq`: at every iteration `t`,
`λ_t ^ 2 / (c * (L₁ ^ 2 + λ_t)) ≤ r_t` and `r_t ≤ λ_t / c`. -/
theorem grlmSeq_stepNorm_bounds
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) :
    let lam := grlmReg F c (grlmSeq F x₀ c m t)
    let r := grlmStepNorm F x₀ c m t
    lam ^ 2 / (c * (L₁ ^ 2 + lam)) ≤ r ∧ r ≤ lam / c := by
  simpa only [grlmStepNorm_def, grlmSeq_succ] using
    grlmStep_norm_bounds hF hc (grlmSeq F x₀ c m (snapshotIdx m t)) (grlmSeq F x₀ c m t)

/-- Single-step norm residual bound for GRLM: for `0 < c` and `HasBoundedLipJacobian F L₁ L₂`,
`‖G(x)(x' - x) + J(x)ᵀ F(x)‖ ≤ λ r + 2 * L₁ * L₂ * r * ‖z - x‖`, where `x' = grlmStep F c z x`,
`λ = grlmReg F c x`, and `r = ‖x' - x‖`. -/
theorem grlmStep_pre_norm
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hc : 0 < c)
    (z x : EuclideanSpace ℝ (Fin d)) :
    let s := grlmStep F c z x - x
    let lam := grlmReg F c x
    let r := ‖s‖
    ‖(gramMatrix (jacobian F x)).toEuclideanLin s + (jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤
      lam * r + 2 * L₁ * L₂ * r * ‖z - x‖ := by
  dsimp only
  set s := grlmStep F c z x - x
  set g := (jacobian F x)ᵀ.toEuclideanLin (F x)
  set lam := grlmReg F c x
  set r := ‖s‖
  have hreorg := grlmStep_gram_add_grad_eq F hc z x
  have hsplit : (gramMatrix (jacobian F x)).toEuclideanLin s + g =
      ((gramMatrix (jacobian F z)).toEuclideanLin s + g) +
        (gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s := by
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    abel
  have h1 : ‖(gramMatrix (jacobian F z)).toEuclideanLin s + g‖ = lam * r := by
    rw [hreorg, norm_neg, norm_smul, Real.norm_of_nonneg (grlmReg_nonneg F c x)]
  have h2 : ‖(gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s‖ ≤
      2 * L₁ * L₂ * r * ‖z - x‖ := by
    calc
      ‖(gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s‖
        ≤ ‖gramMatrix (jacobian F x) - gramMatrix (jacobian F z)‖ * r :=
          norm_toEuclideanLin_le _ s
      _ ≤ (2 * L₁ * L₂ * ‖z - x‖) * r := by
        gcongr
        exact hF.norm_gramMatrix_sub_le z x
      _ = 2 * L₁ * L₂ * r * ‖z - x‖ := by ring
  calc
    ‖(gramMatrix (jacobian F x)).toEuclideanLin s + g‖
      ≤ ‖(gramMatrix (jacobian F z)).toEuclideanLin s + g‖ +
          ‖(gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ lam * r + 2 * L₁ * L₂ * r * ‖z - x‖ := by linarith

/-- Single-step inner-product residual bound for GRLM: for `0 < c` and
`HasBoundedLipJacobian F L₁ L₂`,
`⟪J(x)ᵀ F(x) + G(x)(x' - x), x' - x⟫_ℝ ≤ -λ r ^ 2 + 2 * L₁ * L₂ * r ^ 2 * ‖x - z‖`, where
`x' = grlmStep F c z x`, `λ = grlmReg F c x`, and `r = ‖x' - x‖`. -/
theorem grlmStep_pre_inner
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hc : 0 < c)
    (z x : EuclideanSpace ℝ (Fin d)) :
    let s := grlmStep F c z x - x
    let lam := grlmReg F c x
    let r := ‖s‖
    ⟪(jacobian F x)ᵀ.toEuclideanLin (F x) + (gramMatrix (jacobian F x)).toEuclideanLin s, s⟫_ℝ ≤
      -lam * r ^ 2 + 2 * L₁ * L₂ * r ^ 2 * ‖x - z‖ := by
  dsimp only
  set s := grlmStep F c z x - x
  set g := (jacobian F x)ᵀ.toEuclideanLin (F x)
  set lam := grlmReg F c x
  set r := ‖s‖
  have hreorg := grlmStep_gram_add_grad_eq F hc z x
  have hsplit : g + (gramMatrix (jacobian F x)).toEuclideanLin s =
      ((gramMatrix (jacobian F z)).toEuclideanLin s + g) +
        (gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s := by
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    abel
  have h1 : ⟪(gramMatrix (jacobian F z)).toEuclideanLin s + g, s⟫_ℝ = -lam * r ^ 2 := by
    rw [hreorg, inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪(gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s, s⟫_ℝ ≤
      2 * L₁ * L₂ * r ^ 2 * ‖x - z‖ := by
    calc
      ⟪(gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s, s⟫_ℝ
        ≤ ‖(gramMatrix (jacobian F x) - gramMatrix (jacobian F z)).toEuclideanLin s‖ * r :=
          real_inner_le_norm _ s
      _ ≤ (‖gramMatrix (jacobian F x) - gramMatrix (jacobian F z)‖ * r) * r :=
          mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le _ s) (norm_nonneg s)
      _ ≤ (2 * L₁ * L₂ * ‖z - x‖ * r) * r := by
        gcongr
        exact hF.norm_gramMatrix_sub_le z x
      _ = 2 * L₁ * L₂ * r ^ 2 * ‖x - z‖ := by
        rw [norm_sub_rev z x]
        ring
  rw [hsplit, inner_add_left, h1]
  linarith

/-- Sequence version of `grlmStep_pre_norm` along `grlmSeq`. -/
theorem grlmSeq_pre_norm
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) :
    let x := grlmSeq F x₀ c m t
    let z := grlmSnap F x₀ c m t
    let s := grlmSeq F x₀ c m (t + 1) - x
    let lam := grlmReg F c x
    let r := grlmStepNorm F x₀ c m t
    ‖(gramMatrix (jacobian F x)).toEuclideanLin s + (jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤
      lam * r + 2 * L₁ * L₂ * r * ‖z - x‖ := by
  simpa only [grlmStepNorm_def, grlmSeq_succ, grlmSnap_def] using
    grlmStep_pre_norm hF hc (grlmSeq F x₀ c m (snapshotIdx m t)) (grlmSeq F x₀ c m t)

/-- Sequence version of `grlmStep_pre_inner` along `grlmSeq`. -/
theorem grlmSeq_pre_inner
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) :
    let x := grlmSeq F x₀ c m t
    let z := grlmSnap F x₀ c m t
    let s := grlmSeq F x₀ c m (t + 1) - x
    let lam := grlmReg F c x
    let r := grlmStepNorm F x₀ c m t
    ⟪(jacobian F x)ᵀ.toEuclideanLin (F x) + (gramMatrix (jacobian F x)).toEuclideanLin s, s⟫_ℝ ≤
      -lam * r ^ 2 + 2 * L₁ * L₂ * r ^ 2 * ‖x - z‖ := by
  simpa only [grlmStepNorm_def, grlmSeq_succ, grlmSnap_def] using
    grlmStep_pre_inner hF hc (grlmSeq F x₀ c m (snapshotIdx m t)) (grlmSeq F x₀ c m t)

end Iteration

end Papers.arxiv_2412_08561
