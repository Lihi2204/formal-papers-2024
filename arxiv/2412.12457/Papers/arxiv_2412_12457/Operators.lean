module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457v1, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2412_12457.Defs

/-!
# Fourier Operators, Dispersion Cancellation, and Pointwise Evaluation on `QPSobolev`

This module defines the canonical Fourier multiplier operators on `QPSobolev N s` (`castLE`,
`toL2`, `chiTrunc`, `dataReg`, `dataRegLift`, `hilbertTransform`, `derivOp`, `deriv2Op`,
`fracDerivOp`, `fracDerivL2`, `chiDerivOp`, `chiHilbertDeriv2Op`), proves norm equivalences and
cancellation of the linear dispersive term, and defines pointwise
evaluation, duality pairing, and concrete trigonometric polynomial witnesses.

## Source correspondence

Formalizes operators, Section 2, and Section 3.1
of Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2412_12457

namespace QPSobolev

variable {N : ℕ} {s : ℝ}

section Multipliers

/-! ### Canonical Sobolev Embeddings and Fourier Operators -/

/-- Continuous Sobolev embedding $H^{s_2}_{qp} \hookrightarrow H^{s_1}_{qp}$ for $s_1 \le s_2$. -/
def castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : QPSobolev N s₂ →L[ℝ] QPSobolev N s₁ :=
  ofMultiplier (fun _ ↦ (1 : ℂ)) 1 zero_le_one
    (fun _ ↦ by simp) (fun k ↦ by simpa using jpBracket_mono_rpow k h)

@[simp] lemma castLE_coeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : QPSobolev N s₂) (k : Fin N → ℤ) :
    (castLE h u).coeff k = u.coeff k := by
  simp only [castLE, ofMultiplier_coeff, one_mul]
lemma opNorm_castLE_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : ‖castLE (N := N) h‖ ≤ 1 :=
  opNorm_ofMultiplier_le _ 1 zero_le_one _ _
lemma norm_castLE_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : QPSobolev N s₂) : ‖castLE h u‖ ≤ ‖u‖ := by
  simpa using (ContinuousLinearMap.le_opNorm (castLE h) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_castLE_le (N := N) h) (norm_nonneg u))
@[simp] lemma castLE_castLE {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃) (u : QPSobolev N s₃) :
    castLE h₁ (castLE h₂ u) = castLE (h₁.trans h₂) u := by
  ext k; simp only [castLE_coeff]
@[simp] lemma castLE_refl (u : QPSobolev N s) : castLE le_rfl u = u := by
  ext k; simp only [castLE_coeff]
lemma castLE_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : Function.Injective (castLE (N := N) h) := by
  intro u v huv; ext k; simpa using congrArg (fun w : QPSobolev N s₁ ↦ w.coeff k) huv

/-- Continuous inclusion $H^s_{qp} \hookrightarrow L^2_{qp}$ for $s \ge 0$. -/
def toL2 {s : ℝ} (hs : 0 ≤ s) : QPSobolev N s →L[ℝ] QPSobolev N 0 := castLE hs

@[simp] lemma toL2_coeff {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (toL2 hs u).coeff k = u.coeff k := castLE_coeff hs u k
lemma norm_toL2_le {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) : ‖toL2 hs u‖ ≤ ‖u‖ :=
  norm_castLE_le hs u

/-- Frequency truncation operator $\chi_n$ with symbol $\mathbb{I}_{|\alpha \cdot k| < n}$. -/
def chiTrunc (α : Fin N → ℝ) (n : ℝ) : QPSobolev N s →L[ℝ] QPSobolev N s :=
  ofMultiplier (fun k ↦ if |freqDot α k| < n then (1 : ℂ) else 0) 1 zero_le_one
    (fun k ↦ by simp only [freqDot_neg, abs_neg]; split_ifs <;> simp)
    (fun k ↦ by split_ifs <;> simp [(jpBracket_rpow_pos k s).le])

@[simp] lemma chiTrunc_coeff (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (chiTrunc α n u).coeff k = if |freqDot α k| < n then u.coeff k else 0 := by
  simp only [chiTrunc, ofMultiplier_coeff]; split_ifs <;> simp
lemma opNorm_chiTrunc_le (α : Fin N → ℝ) (n : ℝ) : ‖chiTrunc (N := N) (s := s) α n‖ ≤ 1 :=
  opNorm_ofMultiplier_le _ 1 zero_le_one _ _
lemma norm_chiTrunc_le (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) : ‖chiTrunc α n u‖ ≤ ‖u‖ := by
  simpa using (ContinuousLinearMap.le_opNorm (chiTrunc α n) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_chiTrunc_le (N := N) (s := s) α n) (norm_nonneg u))
@[simp] lemma chiTrunc_idempotent (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    chiTrunc α n (chiTrunc α n u) = chiTrunc α n u := by
  ext k; simp only [chiTrunc_coeff]; split_ifs <;> rfl
lemma inner_chiTrunc_left (α : Fin N → ℝ) (n : ℝ) (u v : QPSobolev N s) :
    ⟪chiTrunc α n u, v⟫_ℝ = ⟪u, chiTrunc α n v⟫_ℝ := by
  simp only [inner_def]; congr 1; ext k; simp only [chiTrunc_coeff]; split_ifs <;> simp
lemma chiTrunc_comm_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s₂) :
    chiTrunc α n (castLE h u) = castLE h (chiTrunc α n u) := by
  ext k; simp [castLE_coeff]

/-- Bona-Smith initial data regularization $u_\delta$ with symbol $\mathbb{I}_{|k| \le \delta}$. -/
def dataReg (δ : ℝ) : QPSobolev N s →L[ℝ] QPSobolev N s :=
  ofMultiplier (fun k ↦ if latticeNorm k ≤ δ then (1 : ℂ) else 0) 1 zero_le_one
    (fun k ↦ by simp only [latticeNorm_neg]; split_ifs <;> simp)
    (fun k ↦ by split_ifs <;> simp [(jpBracket_rpow_pos k s).le])

@[simp] lemma dataReg_coeff (δ : ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (dataReg δ u).coeff k = if latticeNorm k ≤ δ then u.coeff k else 0 := by
  simp only [dataReg, ofMultiplier_coeff]; split_ifs <;> simp
lemma opNorm_dataReg_le (δ : ℝ) : ‖dataReg (N := N) (s := s) δ‖ ≤ 1 :=
  opNorm_ofMultiplier_le _ 1 zero_le_one _ _
lemma norm_dataReg_le (δ : ℝ) (u : QPSobolev N s) : ‖dataReg δ u‖ ≤ ‖u‖ := by
  simpa using (ContinuousLinearMap.le_opNorm (dataReg δ) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_dataReg_le (N := N) (s := s) δ) (norm_nonneg u))
@[simp] lemma dataReg_idempotent (δ : ℝ) (u : QPSobolev N s) :
    dataReg δ (dataReg δ u) = dataReg δ u := by
  ext k; simp only [dataReg_coeff]; split_ifs <;> rfl
lemma inner_dataReg_left (δ : ℝ) (u v : QPSobolev N s) :
    ⟪dataReg δ u, v⟫_ℝ = ⟪u, dataReg δ v⟫_ℝ := by
  simp only [inner_def]; congr 1; ext k; simp only [dataReg_coeff]; split_ifs <;> simp

/-- Bona-Smith data regularization viewed as a bounded operator into higher Sobolev regularity
$H^{s + j}_{qp}$ for $j \ge 0$, with operator norm bounded by $(1 + \max(\delta, 0)^2)^{j / 2}$. -/
def dataRegLift (δ : ℝ) {s j : ℝ} (hj : 0 ≤ j) :
    QPSobolev N s →L[ℝ] QPSobolev N (s + j) :=
  ofMultiplier (fun k ↦ if latticeNorm k ≤ δ then (1 : ℂ) else 0)
    ((1 + max δ 0 ^ 2) ^ (j / 2)) (Real.rpow_nonneg (by positivity) _)
    (fun k ↦ by simp only [latticeNorm_neg]; split_ifs <;> simp)
    (fun k ↦ by
      split_ifs with hk
      · simp only [norm_one, mul_one]
        rw [Real.rpow_add (jpBracket_pos k), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (jpBracket_rpow_pos k s).le
        have hjp_sq : 1 + latticeNormSq k ≤ 1 + max δ 0 ^ 2 := by
          have h2 : latticeNormSq k ≤ max δ 0 ^ 2 := by
            rw [← latticeNorm_sq]
            exact pow_le_pow_left₀ (latticeNorm_nonneg k) (hk.trans (le_max_left δ 0)) 2
          linarith
        have hjp_eq : jpBracket k ^ j = (1 + latticeNormSq k) ^ (j / 2) := by
          rw [jpBracket_def, Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by linarith [latticeNormSq_nonneg k])]
          ring_nf
        rw [hjp_eq]
        exact Real.rpow_le_rpow (by linarith [latticeNormSq_nonneg k]) hjp_sq (by linarith)
      · simp only [norm_zero, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (jpBracket_rpow_pos k s).le)

@[simp] lemma dataRegLift_coeff (δ : ℝ) {s j : ℝ} (hj : 0 ≤ j) (u : QPSobolev N s)
    (k : Fin N → ℤ) :
    (dataRegLift δ hj u).coeff k = if latticeNorm k ≤ δ then u.coeff k else 0 := by
  simp only [dataRegLift, ofMultiplier_coeff]; split_ifs <;> simp
lemma opNorm_dataRegLift_le (δ : ℝ) {s j : ℝ} (hj : 0 ≤ j) :
    ‖dataRegLift (N := N) (s := s) δ hj‖ ≤ (1 + max δ 0 ^ 2) ^ (j / 2) :=
  opNorm_ofMultiplier_le _ _ _ _ _
lemma norm_dataRegLift_le (δ : ℝ) {s j : ℝ} (hj : 0 ≤ j) (u : QPSobolev N s) :
    ‖dataRegLift δ hj u‖ ≤ (1 + max δ 0 ^ 2) ^ (j / 2) * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_dataRegLift_le (N := N) (s := s) δ hj) (norm_nonneg u))
@[simp] lemma castLE_dataRegLift (δ : ℝ) {s j : ℝ} (hj : 0 ≤ j) (u : QPSobolev N s) :
    castLE (le_add_of_nonneg_right hj) (dataRegLift δ hj u) = dataReg δ u := by
  ext k; simp [dataRegLift_coeff]

/-- The quasiperiodic Hilbert transform $H$, defined by the Fourier multiplier
$-i \mathrm{sgn}(\alpha \cdot k)$. -/
def hilbertTransform (α : Fin N → ℝ) : QPSobolev N s →L[ℝ] QPSobolev N s :=
  ofMultiplier (fun k ↦ -Complex.I * (Real.sign (freqDot α k) : ℂ)) 1 zero_le_one
    (fun k ↦ by
      simp only [freqDot_neg, Real.sign_neg, Complex.ofReal_neg, mul_neg, neg_neg,
        Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring)
    (fun k ↦ by
      rw [one_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hsign : |Real.sign (freqDot α k)| ≤ 1 := by
        rcases Real.sign_apply_eq (freqDot α k) with h | h | h <;> simp [h]
      exact mul_le_of_le_one_right (jpBracket_rpow_pos k s).le hsign)

@[simp] lemma hilbertTransform_coeff (α : Fin N → ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (hilbertTransform α u).coeff k = -Complex.I * (Real.sign (freqDot α k) : ℂ) * u.coeff k := by
  simp only [hilbertTransform, ofMultiplier_coeff]
lemma opNorm_hilbertTransform_le (α : Fin N → ℝ) :
    ‖hilbertTransform (N := N) (s := s) α‖ ≤ 1 := opNorm_ofMultiplier_le _ 1 zero_le_one _ _
lemma norm_hilbertTransform_le (α : Fin N → ℝ) (u : QPSobolev N s) :
    ‖hilbertTransform α u‖ ≤ ‖u‖ := by
  simpa using (ContinuousLinearMap.le_opNorm (hilbertTransform α) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_hilbertTransform_le (N := N) (s := s) α) (norm_nonneg u))
lemma inner_hilbertTransform_left (α : Fin N → ℝ) (u v : QPSobolev N s) :
    ⟪hilbertTransform α u, v⟫_ℝ = -⟪u, hilbertTransform α v⟫_ℝ := by
  simp only [inner_def, ← tsum_neg]; congr 1; ext k
  simp only [hilbertTransform_coeff, map_mul, map_neg, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, neg_neg]
  have hre : (-Complex.I * (Real.sign (freqDot α k) : ℂ) * u.coeff k * star (v.coeff k)).re =
      -(u.coeff k * (Complex.I * (Real.sign (freqDot α k) : ℂ) * star (v.coeff k))).re := by
    have : -Complex.I * (Real.sign (freqDot α k) : ℂ) * u.coeff k * star (v.coeff k) =
        -(u.coeff k * (Complex.I * (Real.sign (freqDot α k) : ℂ) * star (v.coeff k))) := by ring
    rw [this, Complex.neg_re]
  rw [Complex.star_def] at hre; rw [hre, mul_neg]
/-- The quasiperiodic Hilbert transform vanishes on the zero Fourier mode. -/
lemma hilbertTransform_apply_zero_mode (α : Fin N → ℝ) (u : QPSobolev N s) :
    (hilbertTransform α u).coeff 0 = 0 := by simp [hilbertTransform_coeff]
lemma hilbertTransform_comm_chiTrunc (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    hilbertTransform α (chiTrunc α n u) = chiTrunc α n (hilbertTransform α u) := by
  ext k; simp only [hilbertTransform_coeff, chiTrunc_coeff]; split_ifs <;> simp

/-- First spatial derivative $\partial_x : H^s_{qp} \to H^{s - 1}_{qp}$ with Fourier multiplier
$i (\alpha \cdot k)$. -/
def derivOp (α : Fin N → ℝ) : QPSobolev N s →L[ℝ] QPSobolev N (s - 1) :=
  ofMultiplier (fun k ↦ Complex.I * (freqDot α k : ℂ)) (freqNorm α) (freqNorm_nonneg α)
    (fun k ↦ by simp [Complex.conj_I, Complex.conj_ofReal])
    (fun k ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |freqDot α k| ≤ freqNorm α * jpBracket k :=
        (abs_freqDot_le α k).trans
          (mul_le_mul_of_nonneg_left (latticeNorm_le_jpBracket k) (freqNorm_nonneg α))
      calc jpBracket k ^ (s - 1) * |freqDot α k|
          ≤ jpBracket k ^ (s - 1) * (freqNorm α * jpBracket k) :=
            mul_le_mul_of_nonneg_left h1 (jpBracket_rpow_pos k (s - 1)).le
        _ = freqNorm α * (jpBracket k ^ (s - 1) * jpBracket k ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = freqNorm α * jpBracket k ^ s := by
            rw [← Real.rpow_add (jpBracket_pos k), sub_add_cancel])

@[simp] lemma derivOp_coeff (α : Fin N → ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (derivOp α u).coeff k = Complex.I * (freqDot α k : ℂ) * u.coeff k := by
  simp only [derivOp, ofMultiplier_coeff]
lemma opNorm_derivOp_le (α : Fin N → ℝ) : ‖derivOp (N := N) (s := s) α‖ ≤ freqNorm α :=
  opNorm_ofMultiplier_le _ _ _ _ _
lemma norm_derivOp_le (α : Fin N → ℝ) (u : QPSobolev N s) : ‖derivOp α u‖ ≤ freqNorm α * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_derivOp_le (N := N) (s := s) α) (norm_nonneg u))

/-- Second spatial derivative $\partial_x^2 : H^s_{qp} \to H^{s - 2}_{qp}$ with Fourier multiplier
$-(\alpha \cdot k)^2$. -/
def deriv2Op (α : Fin N → ℝ) : QPSobolev N s →L[ℝ] QPSobolev N (s - 2) :=
  ofMultiplier (fun k ↦ -((freqDot α k : ℂ) ^ 2)) (freqNorm α ^ 2) (sq_nonneg _)
    (fun k ↦ by simp [Complex.conj_ofReal])
    (fun k ↦ by
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |freqDot α k| ^ 2 ≤ (freqNorm α * jpBracket k) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _)
          ((abs_freqDot_le α k).trans
            (mul_le_mul_of_nonneg_left (latticeNorm_le_jpBracket k) (freqNorm_nonneg α))) 2
      calc jpBracket k ^ (s - 2) * |freqDot α k| ^ 2
          ≤ jpBracket k ^ (s - 2) * (freqNorm α * jpBracket k) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (jpBracket_rpow_pos k (s - 2)).le
        _ = freqNorm α ^ 2 * (jpBracket k ^ (s - 2) * jpBracket k ^ (2 : ℝ)) := by
            rw [mul_pow, Real.rpow_two]; ring
        _ = freqNorm α ^ 2 * jpBracket k ^ s := by
            rw [← Real.rpow_add (jpBracket_pos k), sub_add_cancel])

@[simp] lemma deriv2Op_coeff (α : Fin N → ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (deriv2Op α u).coeff k = -((freqDot α k : ℂ) ^ 2) * u.coeff k := by
  simp only [deriv2Op, ofMultiplier_coeff]
lemma opNorm_deriv2Op_le (α : Fin N → ℝ) : ‖deriv2Op (N := N) (s := s) α‖ ≤ freqNorm α ^ 2 :=
  opNorm_ofMultiplier_le _ _ _ _ _
lemma norm_deriv2Op_le (α : Fin N → ℝ) (u : QPSobolev N s) :
    ‖deriv2Op α u‖ ≤ freqNorm α ^ 2 * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_deriv2Op_le (N := N) (s := s) α) (norm_nonneg u))

/-- Fractional derivative operator $D^r_x : H^s_{qp} \to H^{s - r}_{qp}$ for $r \ge 0$, with
Fourier multiplier $|k|^r$. -/
def fracDerivOp (r : ℝ) (hr : 0 ≤ r) : QPSobolev N s →L[ℝ] QPSobolev N (s - r) :=
  ofMultiplier (fun k ↦ ((latticeNorm k ^ r : ℝ) : ℂ)) 1 zero_le_one
    (fun k ↦ by simp [Complex.conj_ofReal])
    (fun k ↦ by
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg (latticeNorm_nonneg k) r)]
      have h1 : latticeNorm k ^ r ≤ jpBracket k ^ r :=
        Real.rpow_le_rpow (latticeNorm_nonneg k) (latticeNorm_le_jpBracket k) hr
      calc jpBracket k ^ (s - r) * latticeNorm k ^ r
          ≤ jpBracket k ^ (s - r) * jpBracket k ^ r :=
            mul_le_mul_of_nonneg_left h1 (jpBracket_rpow_pos k (s - r)).le
        _ = jpBracket k ^ s := by rw [← Real.rpow_add (jpBracket_pos k), sub_add_cancel])

@[simp] lemma fracDerivOp_coeff (r : ℝ) (hr : 0 ≤ r) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (fracDerivOp r hr u).coeff k = ((latticeNorm k ^ r : ℝ) : ℂ) * u.coeff k := by
  simp only [fracDerivOp, ofMultiplier_coeff]
lemma opNorm_fracDerivOp_le (r : ℝ) (hr : 0 ≤ r) :
    ‖fracDerivOp (N := N) (s := s) r hr‖ ≤ 1 := opNorm_ofMultiplier_le _ 1 zero_le_one _ _
lemma norm_fracDerivOp_le (r : ℝ) (hr : 0 ≤ r) (u : QPSobolev N s) :
    ‖fracDerivOp r hr u‖ ≤ ‖u‖ := by
  simpa using (ContinuousLinearMap.le_opNorm (fracDerivOp r hr) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_fracDerivOp_le (N := N) (s := s) r hr) (norm_nonneg u))

/-- The $s$-th fractional derivative $D^s_x : H^s_{qp} \to L^2_{qp}$ for $s \ge 0$. -/
def fracDerivL2 {s : ℝ} (hs : 0 ≤ s) : QPSobolev N s →L[ℝ] QPSobolev N 0 :=
  ofMultiplier (fun k ↦ ((latticeNorm k ^ s : ℝ) : ℂ)) 1 zero_le_one
    (fun k ↦ by simp [Complex.conj_ofReal])
    (fun k ↦ by
      simp only [Real.rpow_zero, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg k) s)]
      exact Real.rpow_le_rpow (latticeNorm_nonneg k) (latticeNorm_le_jpBracket k) hs)

@[simp] lemma fracDerivL2_coeff {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (fracDerivL2 hs u).coeff k = ((latticeNorm k ^ s : ℝ) : ℂ) * u.coeff k := by
  simp only [fracDerivL2, ofMultiplier_coeff]
lemma opNorm_fracDerivL2_le {s : ℝ} (hs : 0 ≤ s) : ‖fracDerivL2 (N := N) hs‖ ≤ 1 :=
  opNorm_ofMultiplier_le _ 1 zero_le_one _ _
lemma norm_fracDerivL2_le {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) : ‖fracDerivL2 hs u‖ ≤ ‖u‖ := by
  simpa using (ContinuousLinearMap.le_opNorm (fracDerivL2 hs) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_fracDerivL2_le (N := N) hs) (norm_nonneg u))

/-- Norm equivalence upper bound for $H^s_{qp}$ in terms of $L^2_{qp}$ and $D^s_x$:
$\|u\|_{H^s_{qp}} \le 2^{s/2} (\|u\|_{L^2_{qp}} + \|D^s_x u\|_{L^2_{qp}})$ for $s \ge 0$. -/
theorem norm_le_toL2_add_fracDerivL2 {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) :
    ‖u‖ ≤ (2 : ℝ) ^ (s / 2) * (‖toL2 hs u‖ + ‖fracDerivL2 hs u‖) := by
  have hpt : ∀ k : Fin N → ℤ,
      jpBracket k ^ (2 * s) ≤ (2 : ℝ) ^ s * (1 + latticeNorm k ^ (2 * s)) := by
    intro k
    have hpow_eq : jpBracket k ^ (2 * s) = (1 + latticeNormSq k) ^ s := by
      rw [jpBracket_rpow_two_mul, ← Real.rpow_two, ← Real.rpow_mul (jpBracket_pos k).le,
        mul_comm, Real.rpow_mul (jpBracket_pos k).le, Real.rpow_two, jpBracket_sq]
    rw [hpow_eq]
    by_cases hk : latticeNormSq k ≤ 1
    · have h1 : (1 + latticeNormSq k) ^ s ≤ (2 : ℝ) ^ s :=
        Real.rpow_le_rpow (by linarith [latticeNormSq_nonneg k]) (by linarith) hs
      have h2 : (1 : ℝ) ≤ 1 + latticeNorm k ^ (2 * s) :=
        by linarith [Real.rpow_nonneg (latticeNorm_nonneg k) (2 * s)]
      calc (1 + latticeNormSq k) ^ s ≤ (2 : ℝ) ^ s * 1 := by linarith
        _ ≤ (2 : ℝ) ^ s * (1 + latticeNorm k ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) s)
    · push Not at hk
      have h2 : (1 + latticeNormSq k) ^ s ≤ (2 * latticeNormSq k) ^ s :=
        Real.rpow_le_rpow (by linarith [latticeNormSq_nonneg k]) (by linarith) hs
      rw [Real.mul_rpow (by norm_num) (latticeNormSq_nonneg k)] at h2
      have hlat : latticeNormSq k ^ s = latticeNorm k ^ (2 * s) := by
        rw [← latticeNorm_sq, ← Real.rpow_two, ← Real.rpow_mul (latticeNorm_nonneg k)]
      rw [hlat] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) s))
  have hsq : ‖u‖ ^ 2 ≤ ((2 : ℝ) ^ (s / 2) * (‖toL2 hs u‖ + ‖fracDerivL2 hs u‖)) ^ 2 := by
    have hsum1 : Summable (fun k : Fin N → ℤ ↦ ‖u.coeff k‖ ^ 2) := by
      simpa using (toL2 hs u).summable_sq
    have hsum2 : Summable (fun k : Fin N → ℤ ↦ latticeNorm k ^ (2 * s) * ‖u.coeff k‖ ^ 2) := by
      refine (fracDerivL2 hs u).summable_sq.congr fun k ↦ ?_
      simp only [mul_zero, Real.rpow_zero, one_mul, fracDerivL2_coeff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg k) s), mul_pow,
        ← Real.rpow_two, ← Real.rpow_mul (latticeNorm_nonneg k), mul_comm s 2]
    have htsum : ‖u‖ ^ 2 ≤ (2 : ℝ) ^ s * (‖toL2 hs u‖ ^ 2 + ‖fracDerivL2 hs u‖ ^ 2) := by
      rw [norm_sq_eq, norm_sq_eq, norm_sq_eq]
      have hL2 : ∑' k : Fin N → ℤ, jpBracket k ^ (2 * (0 : ℝ)) * ‖(toL2 hs u).coeff k‖ ^ 2 =
          ∑' k : Fin N → ℤ, ‖u.coeff k‖ ^ 2 := by congr 1; ext k; simp
      have hDs : ∑' k : Fin N → ℤ, jpBracket k ^ (2 * (0 : ℝ)) * ‖(fracDerivL2 hs u).coeff k‖ ^ 2 =
          ∑' k : Fin N → ℤ, latticeNorm k ^ (2 * s) * ‖u.coeff k‖ ^ 2 := by
        congr 1; ext k
        simp only [mul_zero, Real.rpow_zero, one_mul, fracDerivL2_coeff, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg k) s),
          mul_pow, ← Real.rpow_two, ← Real.rpow_mul (latticeNorm_nonneg k), mul_comm s 2]
      rw [hL2, hDs, ← hsum1.tsum_add hsum2, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) u.summable_sq
        ((hsum1.add hsum2).mul_left ((2 : ℝ) ^ s))
      calc jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2
          ≤ (2 : ℝ) ^ s * (1 + latticeNorm k ^ (2 * s)) * ‖u.coeff k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hpt k) (sq_nonneg _)
        _ = (2 : ℝ) ^ s * (‖u.coeff k‖ ^ 2 + latticeNorm k ^ (2 * s) * ‖u.coeff k‖ ^ 2) := by ring
    have h2pow : ((2 : ℝ) ^ (s / 2)) ^ 2 = (2 : ℝ) ^ s := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    rw [mul_pow, h2pow]
    have hcross : ‖toL2 hs u‖ ^ 2 + ‖fracDerivL2 hs u‖ ^ 2 ≤
        (‖toL2 hs u‖ + ‖fracDerivL2 hs u‖) ^ 2 := by
      nlinarith [norm_nonneg (toL2 hs u), norm_nonneg (fracDerivL2 hs u)]
    exact htsum.trans (mul_le_mul_of_nonneg_left hcross (Real.rpow_nonneg (by norm_num) s))
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (by simpa [sq] using hsq)

/-- Frequency-truncated spatial derivative $\chi_n \partial_x : H^s_{qp} \to H^s_{qp}$,
bounded on $H^s_{qp}$ with operator norm at most $\max(n, 0)$. -/
def chiDerivOp (α : Fin N → ℝ) (n : ℝ) : QPSobolev N s →L[ℝ] QPSobolev N s :=
  ofMultiplier (fun k ↦ if |freqDot α k| < n then Complex.I * (freqDot α k : ℂ) else 0)
    (max n 0) (le_max_right n 0)
    (fun k ↦ by simp only [freqDot_neg, abs_neg]; split_ifs <;>
      simp [Complex.conj_I, Complex.conj_ofReal])
    (fun k ↦ by
      split_ifs with hk
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hk.le.trans (le_max_left n 0))
          (jpBracket_rpow_pos k s).le
      · simp only [norm_zero, mul_zero]
        exact mul_nonneg (le_max_right n 0) (jpBracket_rpow_pos k s).le)

@[simp] lemma chiDerivOp_coeff (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (chiDerivOp α n u).coeff k =
      if |freqDot α k| < n then Complex.I * (freqDot α k : ℂ) * u.coeff k else 0 := by
  simp only [chiDerivOp, ofMultiplier_coeff]; split_ifs <;> simp
lemma opNorm_chiDerivOp_le (α : Fin N → ℝ) (n : ℝ) :
    ‖chiDerivOp (N := N) (s := s) α n‖ ≤ max n 0 := opNorm_ofMultiplier_le _ _ _ _ _
lemma norm_chiDerivOp_le (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    ‖chiDerivOp α n u‖ ≤ max n 0 * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_chiDerivOp_le (N := N) (s := s) α n) (norm_nonneg u))

/-- Frequency-truncated linear Benjamin-Ono dispersive operator
$\chi_n H \partial_x^2 : H^s_{qp} \to H^s_{qp}$, bounded with operator norm at most
$\max(n, 0)^2$. -/
def chiHilbertDeriv2Op (α : Fin N → ℝ) (n : ℝ) : QPSobolev N s →L[ℝ] QPSobolev N s :=
  ofMultiplier
    (fun k ↦ if |freqDot α k| < n then
      (-Complex.I * (Real.sign (freqDot α k) : ℂ)) * (Complex.I * (freqDot α k : ℂ)) ^ 2 else 0)
    (max n 0 ^ 2) (sq_nonneg _)
    (fun k ↦ by
      simp only [freqDot_neg, abs_neg]; split_ifs
      · simp only [Real.sign_neg, Complex.ofReal_neg, mul_neg, neg_sq, Complex.star_def,
          map_mul, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring
      · simp)
    (fun k ↦ by
      split_ifs with hk
      · rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_comm]
        have hsign : |Real.sign (freqDot α k)| ≤ 1 := by
          rcases Real.sign_apply_eq (freqDot α k) with h | h | h <;> simp [h]
        have hsq : |freqDot α k| ^ 2 ≤ max n 0 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hk.le.trans (le_max_left n 0)) 2
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (sq_nonneg _) hsign).trans hsq) (jpBracket_rpow_pos k s).le
      · simp only [norm_zero, mul_zero]
        exact mul_nonneg (sq_nonneg _) (jpBracket_rpow_pos k s).le)

@[simp] lemma chiHilbertDeriv2Op_coeff (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s)
    (k : Fin N → ℤ) :
    (chiHilbertDeriv2Op α n u).coeff k =
      if |freqDot α k| < n then
        (-Complex.I * (Real.sign (freqDot α k) : ℂ)) * (Complex.I * (freqDot α k : ℂ)) ^ 2 *
          u.coeff k
      else 0 := by
  simp only [chiHilbertDeriv2Op, ofMultiplier_coeff]; split_ifs <;> simp
lemma opNorm_chiHilbertDeriv2Op_le (α : Fin N → ℝ) (n : ℝ) :
    ‖chiHilbertDeriv2Op (N := N) (s := s) α n‖ ≤ max n 0 ^ 2 :=
  opNorm_ofMultiplier_le _ _ _ _ _
lemma norm_chiHilbertDeriv2Op_le (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    ‖chiHilbertDeriv2Op α n u‖ ≤ max n 0 ^ 2 * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_chiHilbertDeriv2Op_le (N := N) (s := s) α n)
      (norm_nonneg u))

/-! ### Linear Dispersion Cancellation -/

/-- The frequency-truncated linear dispersive operator $\chi_n H \partial_x^2$ is skew-symmetric,
so $\langle \chi_n H \partial_x^2 u, u \rangle_{H^s_{qp}} = 0$ for every $u \in H^s_{qp}$. -/
theorem inner_chiHilbertDeriv2Op_self (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    ⟪chiHilbertDeriv2Op α n u, u⟫_ℝ = 0 := by
  rw [inner_def]
  have hzero : ∀ k : Fin N → ℤ,
      jpBracket k ^ (2 * s) * ((chiHilbertDeriv2Op α n u).coeff k * star (u.coeff k)).re = 0 := by
    intro k; simp only [chiHilbertDeriv2Op_coeff]; split_ifs
    · have hcalc :
          (-Complex.I * (Real.sign (freqDot α k) : ℂ)) * (Complex.I * (freqDot α k : ℂ)) ^ 2 *
            u.coeff k * star (u.coeff k) =
          Complex.I *
            (((Real.sign (freqDot α k) * freqDot α k ^ 2 * ‖u.coeff k‖ ^ 2 : ℝ)) : ℂ) := by
        have huc : u.coeff k * star (u.coeff k) = ((‖u.coeff k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
        have hi2 : (Complex.I * (freqDot α k : ℂ)) ^ 2 = -((freqDot α k : ℂ) ^ 2) := by
          rw [mul_pow, Complex.I_sq]; ring
        rw [mul_assoc, huc, hi2]; push_cast; ring
      have hre :
          (-Complex.I * (Real.sign (freqDot α k) : ℂ) * (Complex.I * (freqDot α k : ℂ)) ^ 2 *
            u.coeff k * star (u.coeff k)).re = 0 := by
        rw [hcalc, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]; ring
      rw [hre, mul_zero]
    · simp
  simp only [hzero, tsum_zero]

/-- Summability of the linear dispersive Fourier pairing
$\sum_k \widehat{H \partial_x^2 D^r_x u}(k) \widehat{D^r_x u}(-k)$ for $u \in H^{r + 1}_{qp}$. -/
theorem summable_hilbert_deriv2_fracDeriv (α : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (u : QPSobolev N (r + 1)) :
    Summable (fun k : Fin N → ℤ ↦
      (hilbertTransform α (deriv2Op α (fracDerivOp r hr u))).coeff k *
        (fracDerivOp r hr u).coeff (-k)) := by
  refine Summable.of_norm_bounded (u.summable_sq.mul_left (freqNorm α ^ 2)) ?_
  intro k
  simp only [hilbertTransform_coeff, deriv2Op_coeff, fracDerivOp_coeff, u.hermitian,
    latticeNorm_neg, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, norm_star]
  have hsign : |Real.sign (freqDot α k)| ≤ 1 := by
    rcases Real.sign_apply_eq (freqDot α k) with h | h | h <;> simp [h]
  have hdot : |freqDot α k| ^ 2 ≤ freqNorm α ^ 2 * jpBracket k ^ 2 := by
    have h := (abs_freqDot_le α k).trans
      (mul_le_mul_of_nonneg_left (latticeNorm_le_jpBracket k) (freqNorm_nonneg α))
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hlat : |latticeNorm k ^ r| = latticeNorm k ^ r :=
    abs_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg k) r)
  have hlat_le : latticeNorm k ^ r ≤ jpBracket k ^ r :=
    Real.rpow_le_rpow (latticeNorm_nonneg k) (latticeNorm_le_jpBracket k) hr
  have hjp : jpBracket k ^ (2 * (r + 1)) = jpBracket k ^ 2 * (jpBracket k ^ r) ^ 2 := by
    rw [show 2 * (r + 1) = 2 + 2 * r by ring, Real.rpow_add (jpBracket_pos k), Real.rpow_two,
      jpBracket_rpow_two_mul]
  rw [hlat, hjp]
  have h1 : |Real.sign (freqDot α k)| * |freqDot α k| ^ 2 ≤ freqNorm α ^ 2 * jpBracket k ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hsign).trans hdot
  have h2 : (latticeNorm k ^ r) ^ 2 ≤ (jpBracket k ^ r) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (latticeNorm_nonneg k) r) hlat_le 2
  have hprod : (|Real.sign (freqDot α k)| * |freqDot α k| ^ 2) * (latticeNorm k ^ r) ^ 2 ≤
      freqNorm α ^ 2 * (jpBracket k ^ 2 * (jpBracket k ^ r) ^ 2) :=
    (mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)
  calc |Real.sign (freqDot α k)| * (|freqDot α k| ^ 2 * (latticeNorm k ^ r * ‖u.coeff k‖)) *
        (latticeNorm k ^ r * ‖u.coeff k‖)
      = (|Real.sign (freqDot α k)| * |freqDot α k| ^ 2) * (latticeNorm k ^ r) ^ 2 *
        ‖u.coeff k‖ ^ 2 := by ring
    _ ≤ freqNorm α ^ 2 * (jpBracket k ^ 2 * (jpBracket k ^ r) ^ 2) * ‖u.coeff k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    _ = freqNorm α ^ 2 * (jpBracket k ^ 2 * (jpBracket k ^ r) ^ 2 * ‖u.coeff k‖ ^ 2) := by ring

/-- Linear dispersion cancellation: for $r \ge 0$ and
$u \in H^{r + 1}_{qp}$ (ensuring absolute convergence of the series),
$\sum_{k \in \mathbb{Z}^N} \widehat{H \partial_x^2 D^r_x u}(k) \widehat{D^r_x u}(-k) = 0$. -/
theorem tsum_hilbert_deriv2_fracDeriv_eq_zero (α : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (u : QPSobolev N (r + 1)) :
    ∑' k : Fin N → ℤ,
      (hilbertTransform α (deriv2Op α (fracDerivOp r hr u))).coeff k *
        (fracDerivOp r hr u).coeff (-k) = 0 := by
  let f : (Fin N → ℤ) → ℂ := fun k ↦
    (hilbertTransform α (deriv2Op α (fracDerivOp r hr u))).coeff k *
      (fracDerivOp r hr u).coeff (-k)
  have hodd : ∀ k : Fin N → ℤ, f (-k) = -f k := by
    intro k
    simp only [f, hilbertTransform_coeff, deriv2Op_coeff, fracDerivOp_coeff, freqDot_neg,
      Real.sign_neg, latticeNorm_neg, u.hermitian, Complex.ofReal_neg, neg_sq]
    have hss : star (star (u.coeff k)) = u.coeff k := star_star _
    have hcomm : star (u.coeff k) * u.coeff k = u.coeff k * star (u.coeff k) := mul_comm _ _
    rw [hss]
    calc -Complex.I * -(Real.sign (freqDot α k) : ℂ) *
          (-((freqDot α k : ℂ) ^ 2) * (((latticeNorm k ^ r : ℝ) : ℂ) * star (u.coeff k))) *
          (((latticeNorm k ^ r : ℝ) : ℂ) * u.coeff k)
        = (Complex.I * (Real.sign (freqDot α k) : ℂ) * -((freqDot α k : ℂ) ^ 2) *
            ((latticeNorm k ^ r : ℝ) : ℂ) * ((latticeNorm k ^ r : ℝ) : ℂ)) *
            (star (u.coeff k) * u.coeff k) := by ring
      _ = (Complex.I * (Real.sign (freqDot α k) : ℂ) * -((freqDot α k : ℂ) ^ 2) *
            ((latticeNorm k ^ r : ℝ) : ℂ) * ((latticeNorm k ^ r : ℝ) : ℂ)) *
            (u.coeff k * star (u.coeff k)) := by rw [hcomm]
      _ = -(-Complex.I * (Real.sign (freqDot α k) : ℂ) *
            (-((freqDot α k : ℂ) ^ 2) * (((latticeNorm k ^ r : ℝ) : ℂ) * u.coeff k)) *
            (((latticeNorm k ^ r : ℝ) : ℂ) * star (u.coeff k))) := by ring
  have hsum : ∑' k : Fin N → ℤ, f k = ∑' k : Fin N → ℤ, -f k := by
    rw [← (Equiv.neg (Fin N → ℤ)).tsum_eq]; exact tsum_congr hodd
  rw [tsum_neg] at hsum
  have h2 : (2 : ℂ) * (∑' k : Fin N → ℤ, f k) = 0 := by
    calc (2 : ℂ) * (∑' k : Fin N → ℤ, f k)
        = (∑' k : Fin N → ℤ, f k) + (∑' k : Fin N → ℤ, f k) := two_mul _
      _ = (∑' k : Fin N → ℤ, f k) + -(∑' k : Fin N → ℤ, f k) := by rw [← hsum]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Summability of the truncated linear dispersive Fourier pairing
$\sum_k \widehat{\chi_n H \partial_x^2 D^s_x u}(k) \widehat{D^s_x u}(-k)$ for any $s \ge 0$
and $u \in H^s_{qp}$. -/
theorem summable_chiHilbertDeriv2_fracDerivL2 (α : Fin N → ℝ) (n : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (u : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦
      (chiHilbertDeriv2Op α n (fracDerivL2 hs u)).coeff k * (fracDerivL2 hs u).coeff (-k)) := by
  refine Summable.of_norm_bounded ((fracDerivL2 hs u).summable_sq.mul_left (max n 0 ^ 2)) ?_
  intro k; simp only [chiHilbertDeriv2Op_coeff, (fracDerivL2 hs u).hermitian]
  split_ifs with hk
  · have hsign : |Real.sign (freqDot α k)| ≤ 1 := by
      rcases Real.sign_apply_eq (freqDot α k) with h | h | h <;> simp [h]
    have hsq : |freqDot α k| ^ 2 ≤ max n 0 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hk.le.trans (le_max_left n 0)) 2
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_pow, norm_star]
    have hmul : |Real.sign (freqDot α k)| * |freqDot α k| ^ 2 ≤ max n 0 ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg _) hsign).trans hsq
    calc |Real.sign (freqDot α k)| * |freqDot α k| ^ 2 * ‖(fracDerivL2 hs u).coeff k‖ *
          ‖(fracDerivL2 hs u).coeff k‖
        = (|Real.sign (freqDot α k)| * |freqDot α k| ^ 2) *
          (jpBracket k ^ (2 * (0 : ℝ)) * ‖(fracDerivL2 hs u).coeff k‖ ^ 2) := by simp [sq]; ring
      _ ≤ max n 0 ^ 2 * (jpBracket k ^ (2 * (0 : ℝ)) * ‖(fracDerivL2 hs u).coeff k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (mul_nonneg (jpBracket_rpow_pos k _).le (sq_nonneg _))
  · simp only [zero_mul, norm_zero, mul_zero, Real.rpow_zero, one_mul]; positivity

/-- Truncated linear dispersion cancellation: for any $s \ge 0$
and $u \in H^s_{qp}$,
$\sum_{k \in \mathbb{Z}^N} \widehat{\chi_n H \partial_x^2 D^s_x u}(k) \widehat{D^s_x u}(-k) = 0$. -/
theorem tsum_chiHilbertDeriv2_fracDerivL2_eq_zero (α : Fin N → ℝ) (n : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (u : QPSobolev N s) :
    ∑' k : Fin N → ℤ,
      (chiHilbertDeriv2Op α n (fracDerivL2 hs u)).coeff k * (fracDerivL2 hs u).coeff (-k) = 0 := by
  have h1 :
      ∑' k : Fin N → ℤ,
        (chiHilbertDeriv2Op α n (fracDerivL2 hs u)).coeff k * (fracDerivL2 hs u).coeff (-k) =
      (⟪chiHilbertDeriv2Op α n (fracDerivL2 hs u), fracDerivL2 hs u⟫_ℝ : ℂ) := by
    simpa using tsum_coeff_mul_neg_zero (chiHilbertDeriv2Op α n (fracDerivL2 hs u))
      (fracDerivL2 hs u)
  rw [h1, inner_chiHilbertDeriv2Op_self, Complex.ofReal_zero]

end Multipliers

/-! ### Pointwise Evaluation, Dual Pairing, and Concrete Witnesses -/

section EvalAndPairing

/-- Complex Fourier series evaluation
$x \mapsto \sum_{k \in \mathbb{Z}^N} \hat{u}(k) e^{i (\alpha \cdot k) x}$ of $u \in H^s_{qp}$. -/
def evalComplex (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) : ℂ :=
  ∑' k : Fin N → ℤ, u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))

lemma evalComplex_def (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) :
    evalComplex α u x =
      ∑' k : Fin N → ℤ, u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)) := by
  show evalComplex α u x = _
  rfl

/-- Real-valued pointwise evaluation of $u \in H^s_{qp}$ at $x \in \mathbb{R}$. -/
def eval (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) : ℝ := (evalComplex α u x).re

lemma eval_def (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) :
    eval α u x = (evalComplex α u x).re := by rfl

/-- When the Fourier series of $u \in H^s_{qp}$ is absolutely summable, `evalComplex α u x` is
real-valued, i.e., equals `(eval α u x : ℂ)`. -/
theorem evalComplex_eq_ofReal (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ)
    (hsum : Summable (fun k : Fin N → ℤ ↦ ‖u.coeff k‖)) :
    evalComplex α u x = (eval α u x : ℂ) := by
  have _ : Summable (fun k : Fin N → ℤ ↦
      u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_
    have hexp : ‖Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))‖ = 1 := by
      have hre : Complex.I * (freqDot α k : ℂ) * (x : ℂ) =
          ((freqDot α k * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hre, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one]
  have hconj : star (evalComplex α u x) = evalComplex α u x := by
    rw [evalComplex, Complex.star_def, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
    rw [← (Equiv.neg (Fin N → ℤ)).tsum_eq]; refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← Complex.exp_conj,
      map_neg, Complex.conj_I, Complex.conj_ofReal, u.hermitian, Complex.star_def,
      freqDot_neg, Complex.ofReal_neg]
    rw [Complex.conj_conj]; congr 2; ring
  have him : (evalComplex α u x).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  apply Complex.ext <;> simp [eval, him]

/-- Dual pairing between $H^{-s}_{qp}$ and $H^s_{qp}$, defined by
$\langle \varphi, u \rangle = \sum_{k \in \mathbb{Z}^N}
\mathrm{Re}(\hat{\varphi}(k) \overline{\hat{u}(k)})$. -/
def dualPairing (φ : QPSobolev N (-s)) (u : QPSobolev N s) : ℝ :=
  ∑' k : Fin N → ℤ, (φ.coeff k * star (u.coeff k)).re

lemma dualPairing_def (φ : QPSobolev N (-s)) (u : QPSobolev N s) :
    dualPairing φ u = ∑' k : Fin N → ℤ, (φ.coeff k * star (u.coeff k)).re := by rfl

private lemma summable_dualPairing_norm (φ : QPSobolev N (-s)) (u : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦ ‖φ.coeff k‖ * ‖u.coeff k‖) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun k ↦ ?_) ((φ.summable_sq.add u.summable_sq).mul_left (1 / 2 : ℝ))
  have ha : ‖φ.coeff k‖ * ‖u.coeff k‖ =
      (jpBracket k ^ (-s) * ‖φ.coeff k‖) * (jpBracket k ^ s * ‖u.coeff k‖) := by
    have hmul : jpBracket k ^ (-s) * jpBracket k ^ s = 1 := by
      rw [← Real.rpow_add (jpBracket_pos k), neg_add_cancel, Real.rpow_zero]
    calc ‖φ.coeff k‖ * ‖u.coeff k‖ = 1 * (‖φ.coeff k‖ * ‖u.coeff k‖) := (one_mul _).symm
      _ = (jpBracket k ^ (-s) * jpBracket k ^ s) * (‖φ.coeff k‖ * ‖u.coeff k‖) := by rw [hmul]
      _ = (jpBracket k ^ (-s) * ‖φ.coeff k‖) * (jpBracket k ^ s * ‖u.coeff k‖) := by ring
  rw [ha]
  have hab : (jpBracket k ^ (-s) * ‖φ.coeff k‖) * (jpBracket k ^ s * ‖u.coeff k‖) ≤
      (1 / 2 : ℝ) * ((jpBracket k ^ (-s) * ‖φ.coeff k‖) ^ 2 +
        (jpBracket k ^ s * ‖u.coeff k‖) ^ 2) := by
    nlinarith [sq_nonneg (jpBracket k ^ (-s) * ‖φ.coeff k‖ - jpBracket k ^ s * ‖u.coeff k‖)]
  exact hab.trans_eq (by rw [mul_pow, mul_pow, ← jpBracket_rpow_two_mul, ← jpBracket_rpow_two_mul])

lemma summable_dualPairing (φ : QPSobolev N (-s)) (u : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦ (φ.coeff k * star (u.coeff k)).re) := by
  refine Summable.of_norm_bounded (summable_dualPairing_norm φ u) fun k ↦ ?_
  calc ‖(φ.coeff k * star (u.coeff k)).re‖
      = |(φ.coeff k * star (u.coeff k)).re| := Real.norm_eq_abs _
    _ ≤ ‖φ.coeff k * star (u.coeff k)‖ := Complex.abs_re_le_norm _
    _ = ‖φ.coeff k‖ * ‖u.coeff k‖ := by rw [norm_mul, norm_star]

/-- Cauchy-Schwarz inequality for the $H^{-s}_{qp}$–$H^s_{qp}$ dual pairing:
$|\langle \varphi, u \rangle| \le \|\varphi\|_{H^{-s}_{qp}} \|u\|_{H^s_{qp}}$. -/
theorem abs_dualPairing_le (φ : QPSobolev N (-s)) (u : QPSobolev N s) :
    |dualPairing φ u| ≤ ‖φ‖ * ‖u‖ := by
  have h1 : |dualPairing φ u| ≤ ∑' k : Fin N → ℤ, ‖φ.coeff k‖ * ‖u.coeff k‖ := by
    rw [dualPairing]
    have hnorm := norm_tsum_le_tsum_norm (summable_dualPairing φ u).norm
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (Summable.tsum_le_tsum (fun k ↦ ?_) (summable_dualPairing φ u).norm
      (summable_dualPairing_norm φ u))
    calc ‖(φ.coeff k * star (u.coeff k)).re‖
        = |(φ.coeff k * star (u.coeff k)).re| := Real.norm_eq_abs _
      _ ≤ ‖φ.coeff k * star (u.coeff k)‖ := Complex.abs_re_le_norm _
      _ = ‖φ.coeff k‖ * ‖u.coeff k‖ := by rw [norm_mul, norm_star]
  have h2 : ∑' k : Fin N → ℤ, ‖φ.coeff k‖ * ‖u.coeff k‖ ≤ ‖φ‖ * ‖u‖ := by
    have hinner := (lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
      (by rw [Real.holderConjugate_iff]; norm_num) (toLp N (-s) φ) (toLp N s u)).2
    rw [(toLp N (-s)).norm_map, (toLp N s).norm_map] at hinner
    refine le_of_eq_of_le ?_ hinner
    congr 1; ext k
    simp only [toLp_apply, norm_smul, Real.norm_of_nonneg (jpBracket_rpow_pos k (-s)).le,
      Real.norm_of_nonneg (jpBracket_rpow_pos k s).le]
    have hmul : jpBracket k ^ (-s) * jpBracket k ^ s = 1 := by
      rw [← Real.rpow_add (jpBracket_pos k), neg_add_cancel, Real.rpow_zero]
    calc ‖φ.coeff k‖ * ‖u.coeff k‖ = 1 * (‖φ.coeff k‖ * ‖u.coeff k‖) := (one_mul _).symm
      _ = (jpBracket k ^ (-s) * jpBracket k ^ s) * (‖φ.coeff k‖ * ‖u.coeff k‖) := by rw [hmul]
      _ = jpBracket k ^ (-s) * ‖φ.coeff k‖ * (jpBracket k ^ s * ‖u.coeff k‖) := by ring
  exact h1.trans h2

lemma dualPairing_add_left (φ₁ φ₂ : QPSobolev N (-s)) (u : QPSobolev N s) :
    dualPairing (φ₁ + φ₂) u = dualPairing φ₁ u + dualPairing φ₂ u := by
  simp only [dualPairing]
  rw [← (summable_dualPairing φ₁ u).tsum_add (summable_dualPairing φ₂ u)]
  congr 1; ext k; simp [add_mul]

lemma dualPairing_add_right (φ : QPSobolev N (-s)) (u₁ u₂ : QPSobolev N s) :
    dualPairing φ (u₁ + u₂) = dualPairing φ u₁ + dualPairing φ u₂ := by
  simp only [dualPairing]
  rw [← (summable_dualPairing φ u₁).tsum_add (summable_dualPairing φ u₂)]
  congr 1; ext k; simp [mul_add]

lemma dualPairing_sub_right (φ : QPSobolev N (-s)) (u₁ u₂ : QPSobolev N s) :
    dualPairing φ (u₁ - u₂) = dualPairing φ u₁ - dualPairing φ u₂ := by
  simp only [dualPairing]
  rw [← (summable_dualPairing φ u₁).tsum_sub (summable_dualPairing φ u₂)]
  congr 1; ext k
  change (φ.coeff k * star (u₁.coeff k - u₂.coeff k)).re =
    (φ.coeff k * star (u₁.coeff k)).re - (φ.coeff k * star (u₂.coeff k)).re
  rw [star_sub, mul_sub, Complex.sub_re]

lemma dualPairing_smul_right (φ : QPSobolev N (-s)) (c : ℝ) (u : QPSobolev N s) :
    dualPairing φ (c • u) = c * dualPairing φ u := by
  simp only [dualPairing, ← tsum_mul_left]; congr 1; ext k
  simp only [smul_coeff, map_mul, Complex.star_def, Complex.conj_ofReal]
  have : φ.coeff k * ((c : ℂ) * (starRingEnd ℂ) (u.coeff k)) =
      (c : ℂ) * (φ.coeff k * (starRingEnd ℂ) (u.coeff k)) := by ring
  rw [this, Complex.re_ofReal_mul]

lemma dualPairing_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (φ : QPSobolev N (-s₁))
    (u : QPSobolev N s₂) :
    dualPairing (castLE (neg_le_neg h) φ) u = dualPairing φ (castLE h u) := by
  simp [dualPairing, castLE_coeff]

/-- Construct a trigonometric polynomial in `QPSobolev N s` from Hermitian-symmetric Fourier
coefficients supported on a finite set `S : Finset (Fin N → ℤ)`. -/
def ofFinset (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ)
    (hsupp : ∀ k, k ∉ S → c k = 0)
    (hherm : ∀ k, c (-k) = star (c k)) : QPSobolev N s where
  coeff := c
  hermitian := hherm
  summable_sq := summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hsupp k hk]

@[simp] lemma ofFinset_coeff (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ)
    (hsupp : ∀ k, k ∉ S → c k = 0) (hherm : ∀ k, c (-k) = star (c k)) (k : Fin N → ℤ) :
    (ofFinset (s := s) S c hsupp hherm).coeff k = c k := by rfl

/-- Four-mode lattice support `{(±1, 0), (0, ±1)}` of `cos(x) + cos(√2 x)`. -/
def cosOnePlusCosSqrtTwoSupp : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

private lemma mem_cosOnePlusCosSqrtTwoSupp_iff (k : Fin 2 → ℤ) :
    k ∈ cosOnePlusCosSqrtTwoSupp ↔
      (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = -1 ∧ k 1 = 0) ∨
      (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = -1) := by
  simp only [cosOnePlusCosSqrtTwoSupp, Finset.mem_insert, Finset.mem_singleton]
  have hfin : ∀ a b : ℤ, k = ![a, b] ↔ (k 0 = a ∧ k 1 = b) := by
    intro a b; constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simpa using ‹_›
  rw [hfin 1 0, hfin (-1) 0, hfin 0 1, hfin 0 (-1)]

lemma cosOnePlusCosSqrtTwoCoeff_herm (k : Fin 2 → ℤ) :
    (if (-k 0 = 1 ∧ -k 1 = 0) ∨ (-k 0 = -1 ∧ -k 1 = 0) ∨
        (-k 0 = 0 ∧ -k 1 = 1) ∨ (-k 0 = 0 ∧ -k 1 = -1)
     then (1 / 2 : ℂ) else 0) =
    star (if (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = -1 ∧ k 1 = 0) ∨
        (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = -1)
     then (1 / 2 : ℂ) else 0) := by
  by_cases hk : (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = -1 ∧ k 1 = 0) ∨
      (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = -1)
  · have hneg : (-k 0 = 1 ∧ -k 1 = 0) ∨ (-k 0 = -1 ∧ -k 1 = 0) ∨
        (-k 0 = 0 ∧ -k 1 = 1) ∨ (-k 0 = 0 ∧ -k 1 = -1) := by omega
    rw [ite_eq_left hneg, ite_eq_left hk]; simp
  · have hneg : ¬((-k 0 = 1 ∧ -k 1 = 0) ∨ (-k 0 = -1 ∧ -k 1 = 0) ∨
        (-k 0 = 0 ∧ -k 1 = 1) ∨ (-k 0 = 0 ∧ -k 1 = -1)) := by omega
    rw [ite_eq_right hneg, ite_eq_right hk]; simp

/-- The canonical quasiperiodic initial datum $u_0(x) = \cos(x) + \cos(\sqrt{2}\, x)$ in
$H^s_{qp}$ with $N = 2$ frequencies. -/
def cosOnePlusCosSqrtTwo (s : ℝ) : QPSobolev 2 s :=
  ofFinset cosOnePlusCosSqrtTwoSupp
    (fun k ↦ if (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = -1 ∧ k 1 = 0) ∨
        (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = -1) then (1 / 2 : ℂ) else 0)
    (fun k hk ↦ by rw [mem_cosOnePlusCosSqrtTwoSupp_iff] at hk; exact ite_eq_right hk)
    cosOnePlusCosSqrtTwoCoeff_herm

@[simp] lemma cosOnePlusCosSqrtTwo_coeff (s : ℝ) (k : Fin 2 → ℤ) :
    (cosOnePlusCosSqrtTwo s).coeff k =
      if (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = -1 ∧ k 1 = 0) ∨
          (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = -1)
      then (1 / 2 : ℂ) else 0 := by rfl

/-- The canonical quasiperiodic datum $\cos(x) + \cos(\sqrt{2}\, x)$ is nonzero in $H^s_{qp}$. -/
theorem cosOnePlusCosSqrtTwo_ne_zero (s : ℝ) : cosOnePlusCosSqrtTwo s ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : QPSobolev 2 s ↦ u.coeff ![1, 0]) h
  simp only [cosOnePlusCosSqrtTwo_coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_coeff] at h0
  norm_num at h0

private lemma cosOnePlusCosSqrtTwo_eval_sum (x : ℝ) :
    evalComplex sqrtTwoFreq (cosOnePlusCosSqrtTwo s) x =
      (1 / 2 : ℂ) * Complex.exp ((x : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp (((-x : ℝ) : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp (((Real.sqrt 2 * x : ℝ) : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp (((-(Real.sqrt 2 * x) : ℝ) : ℂ) * Complex.I) := by
  have htsum : evalComplex sqrtTwoFreq (cosOnePlusCosSqrtTwo s) x =
      ∑ k ∈ cosOnePlusCosSqrtTwoSupp, (cosOnePlusCosSqrtTwo s).coeff k *
        Complex.exp (Complex.I * (freqDot sqrtTwoFreq k : ℂ) * (x : ℂ)) := by
    rw [evalComplex]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [mem_cosOnePlusCosSqrtTwoSupp_iff] at hk
    rw [cosOnePlusCosSqrtTwo_coeff, ite_eq_right hk, zero_mul]
  have hne : ∀ a b c d : ℤ, (a ≠ c ∨ b ≠ d) → (![a, b] : Fin 2 → ℤ) ≠ ![c, d] := by
    rintro a b c d (h | h) heq
    · exact h (by simpa using congrFun heq 0)
    · exact h (by simpa using congrFun heq 1)
  rw [htsum]; dsimp only [cosOnePlusCosSqrtTwoSupp]
  rw [Finset.sum_insert (by simp [hne 1 0 (-1) 0, hne 1 0 0 1, hne 1 0 0 (-1)]),
    Finset.sum_insert (by simp [hne (-1) 0 0 1, hne (-1) 0 0 (-1)]),
    Finset.sum_insert (by simp [hne 0 1 0 (-1)]), Finset.sum_singleton]
  simp only [cosOnePlusCosSqrtTwo_coeff, freqDot_def, sqrtTwoFreq_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
    Int.cast_zero, mul_zero, add_zero, zero_add, mul_neg, mul_one]
  norm_num
  have e3 : Complex.I * (Real.sqrt 2 : ℂ) * (x : ℂ) = (Real.sqrt 2 : ℂ) * (x : ℂ) * Complex.I := by
    ring
  simp_rw [mul_comm Complex.I (x : ℂ), e3]
  ring

/-- Pointwise evaluation of `cosOnePlusCosSqrtTwo s` against `sqrtTwoFreq` equals
$\cos(x) + \cos(\sqrt{2}\, x)$. -/
theorem eval_cosOnePlusCosSqrtTwo (s : ℝ) (x : ℝ) :
    eval sqrtTwoFreq (cosOnePlusCosSqrtTwo s) x = Real.cos x + Real.cos (Real.sqrt 2 * x) := by
  rw [eval, cosOnePlusCosSqrtTwo_eval_sum]
  simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, one_div]
  have hhalf_re : ((2 : ℂ)⁻¹).re = 1 / 2 := by norm_num
  have hhalf_im : ((2 : ℂ)⁻¹).im = 0 := by norm_num
  rw [hhalf_re, hhalf_im]; ring

end EvalAndPairing

end QPSobolev

end Papers.arxiv_2412_12457

end
