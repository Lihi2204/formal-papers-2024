module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Soumitra Ghara, Surjit Kumar, and Shailesh
Trivedi, "A short note on similarity of operator-valued multishifts", arXiv:2401.12144 (v1),
https://arxiv.org/abs/2401.12144. Original paper copyright (c) 2024 Soumitra Ghara, Surjit Kumar,
and Shailesh Trivedi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_12144/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Pochhammer Asymptotics, Matrix-Operator Loewner Bridges, and Unit-Ball Kernel Series

Analytic, matrix-theoretic, and multivariate power-series foundations supporting Section 3 of
*A short note on similarity of operator-valued multishifts* (`arXiv:2401.12144v1`).

## Main declarations

* **Rising factorial and Gamma ratio asymptotics**:
  `Real.risingFactorial`, `Real.risingFactorial_def`, `Real.risingFactorial_zero`,
  `Real.risingFactorial_succ`, `Real.risingFactorial_eq_prod`,
  `Real.risingFactorial_eq_ascPochhammer`, `Real.risingFactorial_pos`,
  `Real.risingFactorial_ne_zero`, `Real.risingFactorial_div_factorial_eq_choose`,
  `Real.tendsto_risingFactorial_div_mul_rpow`, `Real.eq_of_risingFactorial_bounds`.
* **Matrix-to-Euclidean operator bridge and Loewner order inversion**:
  `Matrix.toEuclideanCLM_def`, `Matrix.toEuclideanCLM_comp`,
  `Matrix.toEuclideanCLM_conjTranspose`, `Matrix.toEuclideanCLM_smul_real`,
  `Matrix.toEuclideanCLM_injective`, `Matrix.isUnit_toEuclideanCLM_iff`,
  `Matrix.isPositive_toEuclideanCLM_iff`, `Matrix.toEuclideanCLM_le_iff`,
  `Matrix.toEuclideanCLM_nonneg_iff`, `Matrix.posDef_iff_isPositive_toEuclideanCLM_and_isUnit`,
  `Matrix.coe_toEuclideanCLE_symm`, `ContinuousLinearEquiv.loewner_inv_le_inv_iff`,
  `ContinuousLinearEquiv.loewner_conj_iff`,
  `ContinuousLinearEquiv.exists_loewner_conj_symm_iff`.
* **$2 \times 2$ diagonal Pochhammer Loewner rigidity**:
  `Matrix.pochhammerDiag`, `Matrix.pochhammerDiag_def`, `Matrix.pochhammerDiag_apply`,
  `Matrix.pochhammerDiag_posDef`, `Matrix.pochhammerInvDiag`, `Matrix.pochhammerInvDiag_def`,
  `Matrix.pochhammerInvDiag_apply`, `Matrix.pochhammerInvDiag_posDef`,
  `Matrix.pochhammerInvDiag_eq_inv`, `Matrix.pochhammerDiag_loewner_iff_pair_eq`,
  `Matrix.pochhammerInvDiag_loewner_iff_pair_eq`.
* **Multi-index and unit-ball kernel expansions**:
  `InnerProductSpace.multiIndexDeg`, `InnerProductSpace.mem_piAntidiag_iff_multiIndexDeg`,
  `InnerProductSpace.multiIndexFactorial`, `InnerProductSpace.multiIndexMonomial`,
  `InnerProductSpace.sum_norm_mul_lt_one`, `InnerProductSpace.norm_inner_lt_one`,
  `InnerProductSpace.one_sub_inner_mem_slitPlane`,
  `InnerProductSpace.inner_pow_eq_sum_piAntidiag`,
  `InnerProductSpace.hasSum_wallachScalarKernel`,
  `InnerProductSpace.summable_norm_mul_rpow_of_summable_ball`,
  `InnerProductSpace.hasSum_homogeneousBallKernel_of_summable_norm`,
  `InnerProductSpace.hasSum_homogeneousBallKernel`.

## Source correspondence

* `main.tex` (Section 3, lines 357--516):
  - Lines 374--384: `Real.risingFactorial`, `Real.risingFactorial_div_factorial_eq_choose`,
    `InnerProductSpace.multiIndexDeg`, `InnerProductSpace.multiIndexFactorial`,
    `InnerProductSpace.multiIndexMonomial`, `InnerProductSpace.hasSum_wallachScalarKernel`.
  - Lines 405--471 (equations (12)--(14), Case I & Case II, and line 460):
    `Real.tendsto_risingFactorial_div_mul_rpow`, `Real.eq_of_risingFactorial_bounds`,
    `Matrix.pochhammerDiag`, `Matrix.pochhammerInvDiag`,
    `Matrix.pochhammerDiag_loewner_iff_pair_eq`, `Matrix.pochhammerInvDiag_loewner_iff_pair_eq`.
  - Lines 506--513: `Matrix.toEuclideanCLM_le_iff`,
    `ContinuousLinearEquiv.loewner_inv_le_inv_iff`,
    `ContinuousLinearEquiv.exists_loewner_conj_symm_iff`,
    `InnerProductSpace.inner_pow_eq_sum_piAntidiag`,
    `InnerProductSpace.hasSum_homogeneousBallKernel`.
-/

public section

open Filter Finset
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2401_12144

/-! ### Rising Factorial and Gamma Ratio Asymptotics -/

namespace Real

/-- The rising factorial (Pochhammer symbol) `(x)_n := Γ(x + n) / Γ(x)`. -/
noncomputable def risingFactorial (x : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (x + n) / Real.Gamma x

/-- Definitional unfolding of `Real.risingFactorial`. -/
theorem risingFactorial_def (x : ℝ) (n : ℕ) :
    risingFactorial x n = Real.Gamma (x + n) / Real.Gamma x := by
  rw [risingFactorial]

@[simp]
theorem risingFactorial_zero {x : ℝ} (hx : 0 < x) : risingFactorial x 0 = 1 := by
  rw [risingFactorial_def, Nat.cast_zero, add_zero, div_self (Real.Gamma_pos_of_pos hx).ne']

/-- Recurrence relation `(x)_{n+1} = (x + n) * (x)_n` for `0 < x`. -/
theorem risingFactorial_succ {x : ℝ} (hx : 0 < x) (n : ℕ) :
    risingFactorial x (n + 1) = (x + n) * risingFactorial x n := by
  rw [risingFactorial_def, risingFactorial_def, Nat.cast_add, Nat.cast_one, ← add_assoc,
    Real.Gamma_add_one (by positivity)]
  ring

/-- Product representation `(x)_n = ∏ j ∈ Finset.range n, (x + j)` for `0 < x`. -/
theorem risingFactorial_eq_prod {x : ℝ} (hx : 0 < x) (n : ℕ) :
    risingFactorial x n = ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [risingFactorial_succ hx, ih, Finset.prod_range_succ, mul_comm]

/-- Identification of `Real.risingFactorial x n` with `(ascPochhammer ℝ n).eval x` for `0 < x`. -/
theorem risingFactorial_eq_ascPochhammer {x : ℝ} (hx : 0 < x) (n : ℕ) :
    risingFactorial x n = (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [risingFactorial_succ hx, ih, ascPochhammer_succ_eval, mul_comm]

/-- Positivity of `(x)_n` for `0 < x`. -/
theorem risingFactorial_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < risingFactorial x n := by
  rw [risingFactorial_eq_prod hx]
  exact Finset.prod_pos fun j _ ↦ by positivity

@[simp]
theorem risingFactorial_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) : risingFactorial x n ≠ 0 :=
  (risingFactorial_pos hx n).ne'

/-- Relation `(x)_n / n! = Ring.choose ((x : ℂ) + n - 1) n` connecting rising factorials to
generalized binomial coefficients. -/
theorem risingFactorial_div_factorial_eq_choose {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((risingFactorial x n : ℝ) : ℂ) / (n.factorial : ℂ) = Ring.choose ((x : ℂ) + n - 1) n := by
  rw [risingFactorial_eq_ascPochhammer hx, Ring.choose_eq_smul]
  have h1 : (descPochhammer ℤ n).smeval ((x : ℂ) + n - 1) = (ascPochhammer ℂ n).eval (x : ℂ) := by
    rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_cast,
      Polynomial.ascPochhammer_smeval_eq_eval]
    ring_nf
  have h2 : (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
    clear h1
    induction n with
    | zero => simp
    | succ n ih => simp [ascPochhammer_succ_eval, ih]
  rw [h1, h2, smul_eq_mul, div_eq_inv_mul]

/-- Asymptotic ratio of rising factorials: for `0 < x` and `0 < y`,
`((x)_n / (y)_n) * n ^ (y - x) → Γ(y) / Γ(x)` as `n → ∞`. -/
theorem tendsto_risingFactorial_div_mul_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (risingFactorial x n / risingFactorial y n) * (n : ℝ) ^ (y - x))
      atTop (𝓝 (Real.Gamma y / Real.Gamma x)) := by
  have hcongr : ∀ᶠ n : ℕ in atTop,
      (risingFactorial x n / risingFactorial y n) * (n : ℝ) ^ (y - x) =
        (Real.GammaSeq y n / Real.GammaSeq x n) * ((y + n) / (x + n)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrx : 0 < risingFactorial x n := risingFactorial_pos hx n
    have hry : 0 < risingFactorial y n := risingFactorial_pos hy n
    have hpx : ∏ j ∈ Finset.range (n + 1), (x + j) = risingFactorial x n * (x + n) := by
      rw [Finset.prod_range_succ, risingFactorial_eq_prod hx]
    have hpy : ∏ j ∈ Finset.range (n + 1), (y + j) = risingFactorial y n * (y + n) := by
      rw [Finset.prod_range_succ, risingFactorial_eq_prod hy]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hrpow : (n : ℝ) ^ (y - x) = (n : ℝ) ^ y / (n : ℝ) ^ x := Real.rpow_sub hn_pos y x
    have hnx : (n : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos hn_pos x).ne'
    have hpx_ne : x + n ≠ 0 := by positivity
    have hpy_ne : y + n ≠ 0 := by positivity
    rw [Real.GammaSeq, Real.GammaSeq, hpx, hpy, hrpow]
    field_simp
  have hrat : Tendsto (fun n : ℕ ↦ (y + n) / (x + n)) atTop (𝓝 1) := by
    have hcongr2 : ∀ᶠ n : ℕ in atTop,
        (y + n) / (x + n) = (y / n + 1) / (x / n + 1) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      field_simp
    refine Tendsto.congr' (EventuallyEq.symm hcongr2) ?_
    have hy0 : Tendsto (fun n : ℕ ↦ y / n + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    have hx0 : Tendsto (fun n : ℕ ↦ x / n + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    have hdiv := hy0.div hx0 (by norm_num)
    simpa only [Pi.div_def, zero_add, div_one] using hdiv
  have hlim : Tendsto (fun n : ℕ ↦ (Real.GammaSeq y n / Real.GammaSeq x n) * ((y + n) / (x + n)))
      atTop (𝓝 ((Real.Gamma y / Real.Gamma x) * 1)) :=
    ((Real.GammaSeq_tendsto_Gamma y).div (Real.GammaSeq_tendsto_Gamma x)
      (Real.Gamma_pos_of_pos hx).ne').mul hrat
  rw [mul_one] at hlim
  exact hlim.congr' (EventuallyEq.symm hcongr)

private lemma not_lt_of_mul_risingFactorial_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a < b) (h : ∀ n : ℕ, c * risingFactorial b n ≤ risingFactorial a n) :
    False := by
  have htend := tendsto_risingFactorial_div_mul_rpow ha hb
  have htop : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (b - a)) atTop atTop :=
    Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop)
  have hle : ∀ n : ℕ,
      c * (n : ℝ) ^ (b - a) ≤ (risingFactorial a n / risingFactorial b n) * (n : ℝ) ^ (b - a) := by
    intro n
    have hdiv : c ≤ risingFactorial a n / risingFactorial b n :=
      (le_div_iff₀ (risingFactorial_pos hb n)).mpr (h n)
    exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact not_tendsto_atTop_of_tendsto_nhds htend (tendsto_atTop_mono hle htop)

/-- Exponent rigidity for rising factorials: two-sided multiplicative comparability of `(x)_n` and
`(y)_n` forces `x = y`. -/
theorem eq_of_risingFactorial_bounds {x y c₁ c₂ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ n : ℕ, c₁ * risingFactorial x n ≤ risingFactorial y n ∧
      risingFactorial y n ≤ c₂ * risingFactorial x n) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exfalso
    refine not_lt_of_mul_risingFactorial_le hx hy (inv_pos.mpr hc₂) hlt fun n ↦ ?_
    rw [inv_mul_le_iff₀ hc₂]
    exact (h n).2
  · rfl
  · exact False.elim (not_lt_of_mul_risingFactorial_le hy hx hc₁ hgt fun n ↦ (h n).1)

end Real

/-! ### Matrix-to-Euclidean Operator Bridge and Loewner Order Inversion -/

namespace Matrix

section OperatorBridge

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Definitional identification of `Matrix.toEuclideanCLM` with
`A.toEuclideanLin.toContinuousLinearMap`. -/
theorem toEuclideanCLM_def (A : Matrix n n 𝕜) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A = A.toEuclideanLin.toContinuousLinearMap := by
  ext x
  simp

/-- `Matrix.toEuclideanCLM` intertwines matrix multiplication with operator composition. -/
theorem toEuclideanCLM_comp (A B : Matrix n n 𝕜) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (A * B) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A ∘L
        Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) B :=
  map_mul (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) A B

/-- `Matrix.toEuclideanCLM` maps conjugate transpose to the Hilbert-space adjoint. -/
theorem toEuclideanCLM_conjTranspose (A : Matrix n n 𝕜) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) Aᴴ =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A) :=
  (Matrix.adjoint_toEuclideanCLM A).symm

/-- `Matrix.toEuclideanCLM` over `ℂ` preserves real scalar multiplication. -/
theorem toEuclideanCLM_smul_real (r : ℝ) (A : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (r • A) =
      r • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A := by
  have h1 : (r • A : Matrix n n ℂ) = (r : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  have h2 : r • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A =
      (r : ℂ) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A := by
    ext x i
    simp [Complex.real_smul]
  rw [h1, h2, map_smul]

/-- `Matrix.toEuclideanCLM` is injective. -/
theorem toEuclideanCLM_injective :
    Function.Injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).injective

/-- Invertibility of a square matrix is equivalent to invertibility of its Euclidean operator. -/
theorem isUnit_toEuclideanCLM_iff {A : Matrix n n 𝕜} :
    IsUnit (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A) ↔ IsUnit A :=
  isUnit_map_iff (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) A

/-- Positivity of `Matrix.toEuclideanCLM A` as a Hilbert-space operator is equivalent to positive
semidefiniteness of `A`. -/
@[simp]
theorem isPositive_toEuclideanCLM_iff {A : Matrix n n 𝕜} :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A).IsPositive ↔ A.PosSemidef := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isPositive_toEuclideanLin_iff]

/-- `Matrix.toEuclideanCLM` is an order embedding for the Loewner partial orders (`MatrixOrder` on
matrices and `ContinuousLinearMap.instLoewnerPartialOrder` on Euclidean operators). -/
@[simp]
theorem toEuclideanCLM_le_iff {A B : Matrix n n 𝕜} :
    Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A ≤
      Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) B ↔ A ≤ B := by
  rw [Matrix.le_iff, ContinuousLinearMap.le_def, ← map_sub, isPositive_toEuclideanCLM_iff]

/-- Nonnegativity in `MatrixOrder` matches nonnegativity of `Matrix.toEuclideanCLM`. -/
@[simp]
theorem toEuclideanCLM_nonneg_iff {A : Matrix n n 𝕜} :
    0 ≤ Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A ↔ 0 ≤ A := by
  simpa only [map_zero] using toEuclideanCLM_le_iff (A := 0) (B := A)

/-- Positive definiteness of a matrix is equivalent to positivity plus invertibility of its
Euclidean operator. -/
theorem posDef_iff_isPositive_toEuclideanCLM_and_isUnit {A : Matrix n n 𝕜} :
    A.PosDef ↔ (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A).IsPositive ∧
      IsUnit (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A) := by
  rw [isPositive_toEuclideanCLM_iff, isUnit_toEuclideanCLM_iff]
  exact ⟨fun h ↦ ⟨h.posSemidef, h.isUnit⟩, fun ⟨h1, h2⟩ ↦ h1.posDef_iff_isUnit.mpr h2⟩

/-- Coercion of the inverse of `Matrix.toEuclideanCLE` agrees with `Matrix.toEuclideanCLM A⁻¹`. -/
@[simp]
theorem coe_toEuclideanCLE_symm {A : Matrix n n 𝕜} (hA : A.det ≠ 0) :
    ((Matrix.toEuclideanCLE A hA).symm : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A⁻¹ := by
  ext x
  simp [Matrix.toEuclideanCLE_symm_apply]

end OperatorBridge

end Matrix

namespace ContinuousLinearEquiv

section LoewnerOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Loewner order inversion for positive invertible operators on a complex Hilbert space:
`A ≤ B ↔ B⁻¹ ≤ A⁻¹`. -/
theorem loewner_inv_le_inv_iff {A B : E ≃L[ℂ] E} (hA : 0 ≤ (A : E →L[ℂ] E))
    (hB : 0 ≤ (B : E →L[ℂ] E)) :
    (A : E →L[ℂ] E) ≤ (B : E →L[ℂ] E) ↔ (B.symm : E →L[ℂ] E) ≤ (A.symm : E →L[ℂ] E) := by
  let uA : (E →L[ℂ] E)ˣ := (ContinuousLinearEquiv.unitsEquiv ℂ E).symm A
  let uB : (E →L[ℂ] E)ˣ := (ContinuousLinearEquiv.unitsEquiv ℂ E).symm B
  have huA : (uA : E →L[ℂ] E) = (A : E →L[ℂ] E) := rfl
  have huB : (uB : E →L[ℂ] E) = (B : E →L[ℂ] E) := rfl
  have huAinv : ((uA⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (A.symm : E →L[ℂ] E) := by
    ext x
    change ((ContinuousLinearEquiv.unitsEquiv ℂ E (uA⁻¹)) : E →L[ℂ] E) x = A.symm x
    rw [map_inv]
    rfl
  have huBinv : ((uB⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (B.symm : E →L[ℂ] E) := by
    ext x
    change ((ContinuousLinearEquiv.unitsEquiv ℂ E (uB⁻¹)) : E →L[ℂ] E) x = B.symm x
    rw [map_inv]
    rfl
  simpa only [huA, huB, huAinv, huBinv] using
    (CStarAlgebra.inv_le_inv_iff (a := uB) (b := uA) (huB ▸ hB) (huA ▸ hA)).symm

/-- Congruence by an invertible operator `C : E ≃L[ℂ] E` preserves and reflects the Loewner
partial order on `E →L[ℂ] E`. -/
theorem loewner_conj_iff (C : E ≃L[ℂ] E) (T₁ T₂ : E →L[ℂ] E) :
    T₁ ≤ T₂ ↔
      star (C : E →L[ℂ] E) * T₁ * (C : E →L[ℂ] E) ≤
        star (C : E →L[ℂ] E) * T₂ * (C : E →L[ℂ] E) := by
  constructor
  · intro h
    rw [ContinuousLinearMap.le_def] at h ⊢
    have hdiff :
        star (C : E →L[ℂ] E) * T₂ * (C : E →L[ℂ] E) -
          star (C : E →L[ℂ] E) * T₁ * (C : E →L[ℂ] E) =
          ContinuousLinearMap.adjoint (C : E →L[ℂ] E) ∘L (T₂ - T₁) ∘L (C : E →L[ℂ] E) := by
      simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc]
    rw [hdiff]
    exact h.adjoint_conj (C : E →L[ℂ] E)
  · intro h
    rw [ContinuousLinearMap.le_def] at h ⊢
    have hconj := h.adjoint_conj (C.symm : E →L[ℂ] E)
    have hcc : (C : E →L[ℂ] E) ∘L (C.symm : E →L[ℂ] E) = 1 := by
      ext x
      simp
    have hcc' : ContinuousLinearMap.adjoint (C.symm : E →L[ℂ] E) ∘L
        ContinuousLinearMap.adjoint (C : E →L[ℂ] E) = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp, hcc, ContinuousLinearMap.adjoint_one]
    have heq :
        ContinuousLinearMap.adjoint (C.symm : E →L[ℂ] E) ∘L
          (star (C : E →L[ℂ] E) * T₂ * (C : E →L[ℂ] E) -
            star (C : E →L[ℂ] E) * T₁ * (C : E →L[ℂ] E)) ∘L
          (C.symm : E →L[ℂ] E) = T₂ - T₁ := by
      simp only [← ContinuousLinearMap.mul_def, mul_sub, sub_mul,
        ContinuousLinearMap.star_eq_adjoint]
      have hmul : ∀ X : E →L[ℂ] E,
          ContinuousLinearMap.adjoint (C.symm : E →L[ℂ] E) *
            ContinuousLinearMap.adjoint (C : E →L[ℂ] E) * X * (C : E →L[ℂ] E) *
            (C.symm : E →L[ℂ] E) = X := fun X ↦ by
        calc
          ContinuousLinearMap.adjoint (C.symm : E →L[ℂ] E) *
              ContinuousLinearMap.adjoint (C : E →L[ℂ] E) * X * (C : E →L[ℂ] E) *
              (C.symm : E →L[ℂ] E)
            = (ContinuousLinearMap.adjoint (C.symm : E →L[ℂ] E) ∘L
                ContinuousLinearMap.adjoint (C : E →L[ℂ] E)) * X *
                ((C : E →L[ℂ] E) ∘L (C.symm : E →L[ℂ] E)) := by
              simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
          _ = 1 * X * 1 := by rw [hcc, hcc']
          _ = X := by simp
      simp only [mul_assoc]
      have hmul' : ∀ X : E →L[ℂ] E,
          ContinuousLinearMap.adjoint (C.symm : E →L[ℂ] E) *
            (ContinuousLinearMap.adjoint (C : E →L[ℂ] E) *
              (X * ((C : E →L[ℂ] E) * (C.symm : E →L[ℂ] E)))) = X := fun X ↦ by
        simpa only [mul_assoc] using hmul X
      rw [hmul' T₂, hmul' T₁]
    rwa [heq] at hconj

private noncomputable def starInvEquiv (K : E ≃L[ℂ] E) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.unitsEquiv ℂ E
    ⟨star (K.symm : E →L[ℂ] E), star (K : E →L[ℂ] E),
      by
        rw [← star_mul]
        have h : (K : E →L[ℂ] E) * (K.symm : E →L[ℂ] E) = 1 := by ext x; simp
        simp [h],
      by
        rw [← star_mul]
        have h : (K.symm : E →L[ℂ] E) * (K : E →L[ℂ] E) = 1 := by ext x; simp
        simp [h]⟩

private lemma starInvEquiv_coe (K : E ≃L[ℂ] E) :
    (starInvEquiv K : E →L[ℂ] E) = star (K.symm : E →L[ℂ] E) := rfl

private lemma star_starInvEquiv_coe (K : E ≃L[ℂ] E) :
    star (starInvEquiv K : E →L[ℂ] E) = (K.symm : E →L[ℂ] E) := by
  rw [starInvEquiv_coe, star_star]

omit [CompleteSpace E] in
private lemma smul_nonneg_of_pos {r : ℝ} (hr : 0 < r) {T : E →L[ℂ] E} (hT : 0 ≤ T) :
    0 ≤ r • T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hT ⊢
  have hclm : r • T = (r : ℂ) • T := by ext x; simp
  rw [hclm]
  exact hT.smul_of_nonneg (Complex.zero_le_real.mpr hr.le)

private lemma symm_nonneg_of_nonneg (A : E ≃L[ℂ] E) (hA : 0 ≤ (A : E →L[ℂ] E)) :
    0 ≤ (A.symm : E →L[ℂ] E) := by
  let uA : (E →L[ℂ] E)ˣ := (ContinuousLinearEquiv.unitsEquiv ℂ E).symm A
  have huA : (uA : E →L[ℂ] E) = (A : E →L[ℂ] E) := rfl
  have huAinv : ((uA⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (A.symm : E →L[ℂ] E) := by
    ext x
    change ((ContinuousLinearEquiv.unitsEquiv ℂ E (uA⁻¹)) : E →L[ℂ] E) x = A.symm x
    rw [map_inv]
    rfl
  rw [← huAinv]
  exact CFC.inv_nonneg_of_nonneg uA (huA ▸ hA)

private lemma loewner_conj_symm_of_loewner_conj {ι : Type*} {A A' : ι → E ≃L[ℂ] E}
    (hA : ∀ m, 0 ≤ (A m : E →L[ℂ] E)) (hA' : ∀ m, 0 ≤ (A' m : E →L[ℂ] E))
    (h : ∃ (K : E ≃L[ℂ] E), ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ m : ι,
      m₁ • (star (K : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (K : E →L[ℂ] E)) ≤ (A' m : E →L[ℂ] E) ∧
      (A' m : E →L[ℂ] E) ≤
        m₂ • (star (K : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (K : E →L[ℂ] E))) :
    ∃ (C : E ≃L[ℂ] E), ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ m : ι,
      m₁ • (star (C : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) * (C : E →L[ℂ] E)) ≤
        ((A' m).symm : E →L[ℂ] E) ∧
      ((A' m).symm : E →L[ℂ] E) ≤
        m₂ • (star (C : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) * (C : E →L[ℂ] E)) := by
  rcases h with ⟨K, m₁, hm₁, m₂, hm₂, hbound⟩
  refine ⟨starInvEquiv K, m₂⁻¹, inv_pos.mpr hm₂, m₁⁻¹, inv_pos.mpr hm₁, fun m ↦ ?_⟩
  have hAm_pos : (A m : E →L[ℂ] E).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive).mp (hA m)
  have hKconj_pos : 0 ≤ star (K : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (K : E →L[ℂ] E) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.star_eq_adjoint]
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
      hAm_pos.adjoint_conj (K : E →L[ℂ] E)
  have hsmul1_pos := smul_nonneg_of_pos hm₁ hKconj_pos
  have hsmul2_pos := smul_nonneg_of_pos hm₂ hKconj_pos
  have hinv_conj : ∀ {r : ℝ} (hr : 0 < r),
      ∃ Eop : E ≃L[ℂ] E,
        (Eop : E →L[ℂ] E) = r • (star (K : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (K : E →L[ℂ] E)) ∧
        (Eop.symm : E →L[ℂ] E) =
          r⁻¹ • (star (starInvEquiv K : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) *
            (starInvEquiv K : E →L[ℂ] E)) := by
    intro r hr
    let L : E →L[ℂ] E := r • (star (K : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (K : E →L[ℂ] E))
    let R : E →L[ℂ] E := r⁻¹ • (star (starInvEquiv K : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) *
      (starInvEquiv K : E →L[ℂ] E))
    have hKsymm : (K : E →L[ℂ] E) * (K.symm : E →L[ℂ] E) = 1 := by ext x; simp
    have hsymmK : (K.symm : E →L[ℂ] E) * (K : E →L[ℂ] E) = 1 := by ext x; simp
    have hAA : (A m : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) = 1 := by ext x; simp
    have hAA' : ((A m).symm : E →L[ℂ] E) * (A m : E →L[ℂ] E) = 1 := by ext x; simp
    have hst1 : star (K : E →L[ℂ] E) * star (K.symm : E →L[ℂ] E) = 1 := by
      rw [← star_mul, hsymmK, star_one]
    have hst2 : star (K.symm : E →L[ℂ] E) * star (K : E →L[ℂ] E) = 1 := by
      rw [← star_mul, hKsymm, star_one]
    have hLR : L * R = 1 := by
      dsimp only [L, R]
      rw [star_starInvEquiv_coe, starInvEquiv_coe, smul_mul_smul_comm, mul_inv_cancel₀ hr.ne',
        one_smul]
      calc
        star (K : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (K : E →L[ℂ] E) *
            ((K.symm : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) * star (K.symm : E →L[ℂ] E))
          = star (K : E →L[ℂ] E) * ((A m : E →L[ℂ] E) * ((K : E →L[ℂ] E) * (K.symm : E →L[ℂ] E)) *
              ((A m).symm : E →L[ℂ] E)) * star (K.symm : E →L[ℂ] E) := by
              simp only [mul_assoc]
        _ = star (K : E →L[ℂ] E) * ((A m : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E)) *
              star (K.symm : E →L[ℂ] E) := by rw [hKsymm, mul_one]
        _ = star (K : E →L[ℂ] E) * star (K.symm : E →L[ℂ] E) := by rw [hAA, mul_one]
        _ = 1 := hst1
    have hRL : R * L = 1 := by
      dsimp only [L, R]
      rw [star_starInvEquiv_coe, starInvEquiv_coe, smul_mul_smul_comm, inv_mul_cancel₀ hr.ne',
        one_smul]
      calc
        (K.symm : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) * star (K.symm : E →L[ℂ] E) *
            (star (K : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (K : E →L[ℂ] E))
          = (K.symm : E →L[ℂ] E) * (((A m).symm : E →L[ℂ] E) *
              (star (K.symm : E →L[ℂ] E) * star (K : E →L[ℂ] E)) *
              (A m : E →L[ℂ] E)) * (K : E →L[ℂ] E) := by
              simp only [mul_assoc]
        _ = (K.symm : E →L[ℂ] E) * (((A m).symm : E →L[ℂ] E) * (A m : E →L[ℂ] E)) *
              (K : E →L[ℂ] E) := by rw [hst2, mul_one]
        _ = (K.symm : E →L[ℂ] E) * (K : E →L[ℂ] E) := by rw [hAA', mul_one]
        _ = 1 := hsymmK
    let Eop : E ≃L[ℂ] E := ContinuousLinearEquiv.unitsEquiv ℂ E ⟨L, R, hLR, hRL⟩
    refine ⟨Eop, rfl, ?_⟩
    ext x
    change ((ContinuousLinearEquiv.unitsEquiv ℂ E ⟨L, R, hLR, hRL⟩).symm : E →L[ℂ] E) x = R x
    rfl
  obtain ⟨E₁, hE₁, hE₁_symm⟩ := hinv_conj hm₁
  obtain ⟨E₂, hE₂, hE₂_symm⟩ := hinv_conj hm₂
  have h1 := (loewner_inv_le_inv_iff (hE₁ ▸ hsmul1_pos) (hA' m)).mp (hE₁.symm ▸ (hbound m).1)
  have h2 := (loewner_inv_le_inv_iff (hA' m) (hE₂ ▸ hsmul2_pos)).mp (hE₂.symm ▸ (hbound m).2)
  exact ⟨hE₂_symm ▸ h2, hE₁_symm ▸ h1⟩

/-- Conjugation duality for Loewner comparability of positive invertible operators on a complex
Hilbert space. -/
theorem exists_loewner_conj_symm_iff {ι : Type*} {A A' : ι → E ≃L[ℂ] E}
    (hA : ∀ m, 0 ≤ (A m : E →L[ℂ] E)) (hA' : ∀ m, 0 ≤ (A' m : E →L[ℂ] E)) :
    (∃ (K : E ≃L[ℂ] E), ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ m : ι,
      m₁ • (star (K : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) * (K : E →L[ℂ] E)) ≤
        ((A' m).symm : E →L[ℂ] E) ∧
      ((A' m).symm : E →L[ℂ] E) ≤
        m₂ • (star (K : E →L[ℂ] E) * ((A m).symm : E →L[ℂ] E) * (K : E →L[ℂ] E))) ↔
    (∃ (C : E ≃L[ℂ] E), ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ m : ι,
      m₁ • (star (C : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (C : E →L[ℂ] E)) ≤ (A' m : E →L[ℂ] E) ∧
      (A' m : E →L[ℂ] E) ≤
        m₂ • (star (C : E →L[ℂ] E) * (A m : E →L[ℂ] E) * (C : E →L[ℂ] E))) := by
  have hAsymm : ∀ m, 0 ≤ ((A m).symm : E →L[ℂ] E) := fun m ↦ symm_nonneg_of_nonneg (A m) (hA m)
  have hAsymm' : ∀ m, 0 ≤ ((A' m).symm : E →L[ℂ] E) := fun m ↦ symm_nonneg_of_nonneg (A' m) (hA' m)
  constructor
  · intro h
    simpa only [ContinuousLinearEquiv.symm_symm] using
      loewner_conj_symm_of_loewner_conj hAsymm hAsymm' h
  · exact loewner_conj_symm_of_loewner_conj hA hA'

end LoewnerOrder

end ContinuousLinearEquiv

/-! ### 2 × 2 Diagonal Pochhammer Loewner Rigidity -/

namespace Matrix

/-- Diagonal $2 \times 2$ matrix with rising-factorial entries `((lam)_n, (mu)_n)`. -/
noncomputable def pochhammerDiag (lam mu : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.risingFactorial lam n : ℂ), (Real.risingFactorial mu n : ℂ)]

/-- Definitional unfolding of `Matrix.pochhammerDiag`. -/
theorem pochhammerDiag_def (lam mu : ℝ) (n : ℕ) :
    pochhammerDiag lam mu n =
      Matrix.diagonal ![(Real.risingFactorial lam n : ℂ), (Real.risingFactorial mu n : ℂ)] := by
  rw [pochhammerDiag]

/-- Inverse diagonal $2 \times 2$ matrix with entries `((lam)_n⁻¹, (mu)_n⁻¹)`. -/
noncomputable def pochhammerInvDiag (lam mu : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.risingFactorial lam n : ℂ)⁻¹, (Real.risingFactorial mu n : ℂ)⁻¹]

/-- Definitional unfolding of `Matrix.pochhammerInvDiag`. -/
theorem pochhammerInvDiag_def (lam mu : ℝ) (n : ℕ) :
    pochhammerInvDiag lam mu n =
      Matrix.diagonal ![(Real.risingFactorial lam n : ℂ)⁻¹, (Real.risingFactorial mu n : ℂ)⁻¹] :=
  by rw [pochhammerInvDiag]

@[simp]
theorem pochhammerDiag_apply (lam mu : ℝ) (n : ℕ) (i j : Fin 2) :
    pochhammerDiag lam mu n i j =
      if i = j then
        (if i = 0 then (Real.risingFactorial lam n : ℂ) else (Real.risingFactorial mu n : ℂ))
      else 0 := by
  rw [pochhammerDiag_def]
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem pochhammerInvDiag_apply (lam mu : ℝ) (n : ℕ) (i j : Fin 2) :
    pochhammerInvDiag lam mu n i j =
      if i = j then
        (if i = 0 then (Real.risingFactorial lam n : ℂ)⁻¹ else (Real.risingFactorial mu n : ℂ)⁻¹)
      else 0 := by
  rw [pochhammerInvDiag_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `Matrix.pochhammerDiag lam mu n` is positive definite for `0 < lam` and `0 < mu`. -/
theorem pochhammerDiag_posDef {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (n : ℕ) :
    (pochhammerDiag lam mu n).PosDef := by
  rw [pochhammerDiag_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact Complex.zero_lt_real.mpr (Real.risingFactorial_pos hlam n)
  · exact Complex.zero_lt_real.mpr (Real.risingFactorial_pos hmu n)

/-- `Matrix.pochhammerInvDiag lam mu n` is positive definite for `0 < lam` and `0 < mu`. -/
theorem pochhammerInvDiag_posDef {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (n : ℕ) :
    (pochhammerInvDiag lam mu n).PosDef := by
  rw [pochhammerInvDiag_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · simpa [Complex.zero_lt_real] using inv_pos.mpr (Real.risingFactorial_pos hlam n)
  · simpa [Complex.zero_lt_real] using inv_pos.mpr (Real.risingFactorial_pos hmu n)

/-- `Matrix.pochhammerInvDiag lam mu n` is the matrix inverse of
`Matrix.pochhammerDiag lam mu n`. -/
theorem pochhammerInvDiag_eq_inv {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (n : ℕ) :
    pochhammerInvDiag lam mu n = (pochhammerDiag lam mu n)⁻¹ := by
  rw [pochhammerDiag_def, pochhammerInvDiag_def]
  refine (Matrix.inv_eq_left_inv ?_).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hlam, hmu]

private lemma diag_re_mul_diagonal_conjTranspose (C : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ)
    (i : Fin 2) :
    (C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ) i i =
      ((‖C i 0‖ ^ 2 * a + ‖C i 1‖ ^ 2 * b : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte, mul_zero,
    add_zero, zero_add]
  have hz : ∀ j : Fin 2, ∀ x : ℝ, C i j * (x : ℂ) * star (C i j) = ((‖C i j‖ ^ 2 * x : ℝ) : ℂ) :=
    fun j x ↦ by
      have hmul : C i j * star (C i j) = ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc
        C i j * (x : ℂ) * star (C i j) = (C i j * star (C i j)) * (x : ℂ) := by ring
        _ = ((‖C i j‖ ^ 2 * x : ℝ) : ℂ) := by rw [hmul, ← Complex.ofReal_mul]
  rw [hz 0 a, hz 1 b, Complex.ofReal_add]

private lemma loewner_conj_le_real_entries (C : Matrix (Fin 2) (Fin 2) ℂ)
    {a b c d m : ℝ}
    (hle : C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ ≤
      (m : ℂ) • Matrix.diagonal ![(c : ℂ), (d : ℂ)]) :
    ‖C 0 0‖ ^ 2 * a + ‖C 0 1‖ ^ 2 * b ≤ m * c ∧
      ‖C 1 0‖ ^ 2 * a + ‖C 1 1‖ ^ 2 * b ≤ m * d := by
  have hpsd :
      ((m : ℂ) • Matrix.diagonal ![(c : ℂ), (d : ℂ)] -
        C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ).PosSemidef :=
    Matrix.le_iff.mp hle
  have hdiag0 := hpsd.diag_nonneg (i := 0)
  have hdiag1 := hpsd.diag_nonneg (i := 1)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    diag_re_mul_diagonal_conjTranspose] at hdiag0 hdiag1
  have h0 : ((m * c - (‖C 0 0‖ ^ 2 * a + ‖C 0 1‖ ^ 2 * b) : ℝ) : ℂ) ≥ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using hdiag0
  have h1 : ((m * d - (‖C 1 0‖ ^ 2 * a + ‖C 1 1‖ ^ 2 * b) : ℝ) : ℂ) ≥ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using hdiag1
  exact ⟨sub_nonneg.mp (Complex.zero_le_real.mp h0), sub_nonneg.mp (Complex.zero_le_real.mp h1)⟩

private lemma loewner_le_conj_inv_real_entries {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : IsUnit C)
    {a b c d m : ℝ}
    (hle : (m : ℂ) • Matrix.diagonal ![(c : ℂ), (d : ℂ)] ≤
      C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ) :
    m * (‖C⁻¹ 0 0‖ ^ 2 * c + ‖C⁻¹ 0 1‖ ^ 2 * d) ≤ a ∧
      m * (‖C⁻¹ 1 0‖ ^ 2 * c + ‖C⁻¹ 1 1‖ ^ 2 * d) ≤ b := by
  have hpsd :
      (C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ -
        (m : ℂ) • Matrix.diagonal ![(c : ℂ), (d : ℂ)]).PosSemidef :=
    Matrix.le_iff.mp hle
  have hconj := hpsd.mul_mul_conjTranspose_same C⁻¹
  have hCinvC : C⁻¹ * C = 1 :=
    Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
  have hCCinvH : Cᴴ * (C⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hCinvC, Matrix.conjTranspose_one]
  have hmid : C⁻¹ * (C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ) * (C⁻¹)ᴴ =
      Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by
    calc
      C⁻¹ * (C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ) * (C⁻¹)ᴴ
        = (C⁻¹ * C) * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * (Cᴴ * (C⁻¹)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by
          rw [hCinvC, hCCinvH, Matrix.one_mul, Matrix.mul_one]
  have hsub :
      C⁻¹ * (C * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * Cᴴ -
        (m : ℂ) • Matrix.diagonal ![(c : ℂ), (d : ℂ)]) * (C⁻¹)ᴴ =
        Matrix.diagonal ![(a : ℂ), (b : ℂ)] -
          (m : ℂ) • (C⁻¹ * Matrix.diagonal ![(c : ℂ), (d : ℂ)] * (C⁻¹)ᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmid, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsub] at hconj
  have hdiag0 := hconj.diag_nonneg (i := 0)
  have hdiag1 := hconj.diag_nonneg (i := 1)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    diag_re_mul_diagonal_conjTranspose] at hdiag0 hdiag1
  have h0 : ((a - m * (‖C⁻¹ 0 0‖ ^ 2 * c + ‖C⁻¹ 0 1‖ ^ 2 * d) : ℝ) : ℂ) ≥ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using hdiag0
  have h1 : ((b - m * (‖C⁻¹ 1 0‖ ^ 2 * c + ‖C⁻¹ 1 1‖ ^ 2 * d) : ℝ) : ℂ) ≥ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using hdiag1
  exact ⟨sub_nonneg.mp (Complex.zero_le_real.mp h0), sub_nonneg.mp (Complex.zero_le_real.mp h1)⟩

private lemma fin_two_inv_entries {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : IsUnit C) :
    C⁻¹ 0 0 = C 1 1 / C.det ∧ C⁻¹ 0 1 = -C 0 1 / C.det ∧
      C⁻¹ 1 0 = -C 1 0 / C.det ∧ C⁻¹ 1 1 = C 0 0 / C.det := by
  have hdet : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp hC |>.ne_zero
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [div_eq_inv_mul]

private lemma eq_of_diag_entry_bounds {x y m₁ m₂ : ℝ} {a b : ℂ}
    (hx : 0 < x) (hy : 0 < y) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ha : a ≠ 0) (hb : b ≠ 0)
    (hle : ∀ n : ℕ,
      m₁ * (‖a‖ ^ 2 * Real.risingFactorial x n) ≤ Real.risingFactorial y n ∧
      ‖b‖ ^ 2 * Real.risingFactorial y n ≤ m₂ * Real.risingFactorial x n) :
    x = y := by
  refine Real.eq_of_risingFactorial_bounds hx hy
    (mul_pos hm₁ (sq_pos_of_pos (norm_pos_iff.mpr ha)))
    (div_pos hm₂ (sq_pos_of_pos (norm_pos_iff.mpr hb))) fun n ↦ ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hle n).1
  · have hb2 : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
    rw [div_mul_eq_mul_div, le_div_iff₀ hb2, mul_comm]
    exact (hle n).2

/-- Direct $2 \times 2$ diagonal Pochhammer Loewner rigidity: two-sided Loewner comparability up
to invertible congruence characterizes equality of the positive parameter pairs. -/
theorem pochhammerDiag_loewner_iff_pair_eq {lam mu lam' mu' : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlam' : 0 < lam') (hmu' : 0 < mu') :
    (∃ (C : Matrix (Fin 2) (Fin 2) ℂ), IsUnit C ∧ ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ),
      ∀ n : ℕ,
        (m₁ : ℂ) • pochhammerDiag lam mu n ≤ C * pochhammerDiag lam' mu' n * Cᴴ ∧
        C * pochhammerDiag lam' mu' n * Cᴴ ≤ (m₂ : ℂ) • pochhammerDiag lam mu n) ↔
      ({lam, mu} : Set ℝ) = {lam', mu'} := by
  constructor
  · rintro ⟨C, hC, m₁, hm₁, m₂, hm₂, hbound⟩
    have hdet : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp hC |>.ne_zero
    obtain ⟨hi00, hi01, hi10, hi11⟩ := fin_two_inv_entries hC
    have hupper : ∀ n : ℕ,
        ‖C 0 0‖ ^ 2 * Real.risingFactorial lam' n +
          ‖C 0 1‖ ^ 2 * Real.risingFactorial mu' n ≤ m₂ * Real.risingFactorial lam n ∧
        ‖C 1 0‖ ^ 2 * Real.risingFactorial lam' n +
          ‖C 1 1‖ ^ 2 * Real.risingFactorial mu' n ≤ m₂ * Real.risingFactorial mu n :=
      fun n ↦ loewner_conj_le_real_entries C (by simpa [pochhammerDiag_def] using (hbound n).2)
    have hlower : ∀ n : ℕ,
        m₁ * (‖C⁻¹ 0 0‖ ^ 2 * Real.risingFactorial lam n +
          ‖C⁻¹ 0 1‖ ^ 2 * Real.risingFactorial mu n) ≤ Real.risingFactorial lam' n ∧
        m₁ * (‖C⁻¹ 1 0‖ ^ 2 * Real.risingFactorial lam n +
          ‖C⁻¹ 1 1‖ ^ 2 * Real.risingFactorial mu n) ≤ Real.risingFactorial mu' n :=
      fun n ↦ loewner_le_conj_inv_real_entries hC (by simpa [pochhammerDiag_def] using (hbound n).1)
    by_cases hdiag : C 0 0 ≠ 0 ∧ C 1 1 ≠ 0
    · rcases hdiag with ⟨hc00, hc11⟩
      have hinv00 : C⁻¹ 0 0 ≠ 0 := by rw [hi00]; exact div_ne_zero hc11 hdet
      have hinv11 : C⁻¹ 1 1 ≠ 0 := by rw [hi11]; exact div_ne_zero hc00 hdet
      have hlam_eq : lam = lam' :=
        eq_of_diag_entry_bounds hlam hlam' hm₁ hm₂ hinv00 hc00 fun n ↦
          ⟨le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hmu n).le)) hm₁.le) (hlower n).1,
          le_trans (le_add_of_nonneg_right
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hmu' n).le)) (hupper n).1⟩
      have hmu_eq : mu = mu' :=
        eq_of_diag_entry_bounds hmu hmu' hm₁ hm₂ hinv11 hc11 fun n ↦
          ⟨le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hlam n).le)) hm₁.le) (hlower n).2,
          le_trans (le_add_of_nonneg_left
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hlam' n).le)) (hupper n).2⟩
      rw [hlam_eq, hmu_eq]
    · have hoff : C 0 1 ≠ 0 ∧ C 1 0 ≠ 0 := by
        rw [Matrix.det_fin_two] at hdet
        by_contra hnot
        simp only [not_and_or, not_not] at hdiag hnot
        rcases hdiag with h00 | h11 <;> rcases hnot with h01 | h10 <;> simp_all
      rcases hoff with ⟨hc01, hc10⟩
      have hinv01 : C⁻¹ 0 1 ≠ 0 := by rw [hi01]; exact div_ne_zero (neg_ne_zero.mpr hc01) hdet
      have hinv10 : C⁻¹ 1 0 ≠ 0 := by rw [hi10]; exact div_ne_zero (neg_ne_zero.mpr hc10) hdet
      have hlam_eq : lam = mu' :=
        eq_of_diag_entry_bounds hlam hmu' hm₁ hm₂ hinv10 hc01 fun n ↦
          ⟨le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hmu n).le)) hm₁.le) (hlower n).2,
          le_trans (le_add_of_nonneg_left
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hlam' n).le)) (hupper n).1⟩
      have hmu_eq : mu = lam' :=
        eq_of_diag_entry_bounds hmu hlam' hm₁ hm₂ hinv01 hc10 fun n ↦
          ⟨le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hlam n).le)) hm₁.le) (hlower n).1,
          le_trans (le_add_of_nonneg_right
            (mul_nonneg (sq_nonneg _) (Real.risingFactorial_pos hmu' n).le)) (hupper n).2⟩
      rw [hlam_eq, hmu_eq, Set.pair_comm]
  · intro hpair
    have hcases : (lam = lam' ∧ mu = mu') ∨ (lam = mu' ∧ mu = lam') := by
      by_cases h1 : lam = lam'
      · subst h1
        by_cases h2 : mu = mu'
        · exact Or.inl ⟨rfl, h2⟩
        · have hm2 : mu ∈ ({lam, mu'} : Set ℝ) :=
            hpair ▸ Set.mem_insert_of_mem lam (Set.mem_singleton mu)
          have hm2' : mu' ∈ ({lam, mu} : Set ℝ) :=
            hpair.symm ▸ Set.mem_insert_of_mem lam (Set.mem_singleton mu')
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm2 hm2'
          exact Or.inl ⟨rfl, (hm2.resolve_right h2).trans (hm2'.resolve_right (Ne.symm h2)).symm⟩
      · have hm1 : lam ∈ ({lam', mu'} : Set ℝ) := hpair ▸ Set.mem_insert lam {mu}
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1
        have hlam_mu' : lam = mu' := hm1.resolve_left h1
        subst hlam_mu'
        have hm1' : lam' ∈ ({lam, mu} : Set ℝ) := by rw [hpair]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1'
        exact Or.inr ⟨rfl, (hm1'.resolve_left (Ne.symm h1)).symm⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨1, isUnit_one, 1, one_pos, 1, one_pos, fun n ↦ ?_⟩
      simp
    · let S : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1
      have hSS : S * S = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
      have hSH : Sᴴ = S := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [S]
      refine ⟨S, ⟨⟨S, S, hSS, hSS⟩, rfl⟩, 1, one_pos, 1, one_pos, fun n ↦ ?_⟩
      have hconj : S * pochhammerDiag mu lam n * Sᴴ = pochhammerDiag lam mu n := by
        rw [hSH]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [S, pochhammerDiag_def, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hconj]

private lemma loewner_matrix_conj_iff {M A B : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M) :
    A ≤ B ↔ M * A * Mᴴ ≤ M * B * Mᴴ := by
  have h1 : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℂ} (N : Matrix (Fin 2) (Fin 2) ℂ),
      X ≤ Y → N * X * Nᴴ ≤ N * Y * Nᴴ := fun {X Y} N hXY ↦ by
    rw [Matrix.le_iff] at hXY ⊢
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact hXY.mul_mul_conjTranspose_same N
  refine ⟨h1 M, fun h ↦ ?_⟩
  have hconj := h1 M⁻¹ h
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMH : Mᴴ * (M⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hMM, Matrix.conjTranspose_one]
  have hcancel : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, M⁻¹ * (M * X * Mᴴ) * (M⁻¹)ᴴ = X := fun X ↦ by
    calc
      M⁻¹ * (M * X * Mᴴ) * (M⁻¹)ᴴ = (M⁻¹ * M) * X * (Mᴴ * (M⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hMM, hMMH, Matrix.one_mul, Matrix.mul_one]
  rwa [hcancel A, hcancel B] at hconj

private lemma loewner_matrix_conj_transpose_eq_iff
    (P Q : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ (C : Matrix (Fin 2) (Fin 2) ℂ), IsUnit C ∧ ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ),
      ∀ n : ℕ,
        (m₁ : ℂ) • (Cᴴ * P n * C) ≤ Q n ∧ Q n ≤ (m₂ : ℂ) • (Cᴴ * P n * C)) ↔
    (∃ (D : Matrix (Fin 2) (Fin 2) ℂ), IsUnit D ∧ ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ),
      ∀ n : ℕ,
        (m₁ : ℂ) • P n ≤ D * Q n * Dᴴ ∧ D * Q n * Dᴴ ≤ (m₂ : ℂ) • P n) := by
  constructor
  · rintro ⟨C, hC, m₁, hm₁, m₂, hm₂, hbound⟩
    have hCH_det : IsUnit Cᴴ.det := by
      rw [Matrix.det_conjTranspose]
      exact ((Matrix.isUnit_iff_isUnit_det C).mp hC).star
    let D : Matrix (Fin 2) (Fin 2) ℂ := (Cᴴ)⁻¹
    have hDCH : D * Cᴴ = 1 := Matrix.nonsing_inv_mul Cᴴ hCH_det
    have hCHD : Cᴴ * D = 1 := Matrix.mul_nonsing_inv Cᴴ hCH_det
    have hD : IsUnit D := ⟨⟨D, Cᴴ, hDCH, hCHD⟩, rfl⟩
    have hCDH : C * Dᴴ = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hDCH
    refine ⟨D, hD, m₁, hm₁, m₂, hm₂, fun n ↦ ?_⟩
    have hb1 := (loewner_matrix_conj_iff hD).mp (hbound n).1
    have hb2 := (loewner_matrix_conj_iff hD).mp (hbound n).2
    have hmid : D * (Cᴴ * P n * C) * Dᴴ = P n := by
      calc
        D * (Cᴴ * P n * C) * Dᴴ = (D * Cᴴ) * P n * (C * Dᴴ) := by simp only [Matrix.mul_assoc]
        _ = P n := by rw [hDCH, hCDH, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_smul, Matrix.smul_mul, hmid] at hb1 hb2
    exact ⟨hb1, hb2⟩
  · rintro ⟨D, hD, m₁, hm₁, m₂, hm₂, hbound⟩
    have hDdet := (Matrix.isUnit_iff_isUnit_det D).mp hD
    have hDC : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDdet
    have hCD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDdet
    have hDinv : IsUnit D⁻¹ := ⟨⟨D⁻¹, D, hDC, hCD⟩, rfl⟩
    let C : Matrix (Fin 2) (Fin 2) ℂ := (D⁻¹)ᴴ
    have hCH_eq : Cᴴ = D⁻¹ := Matrix.conjTranspose_conjTranspose D⁻¹
    have hC : IsUnit C := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
      exact ((Matrix.isUnit_iff_isUnit_det D⁻¹).mp hDinv).star
    have hDHC : Dᴴ * C = 1 := by
      simpa only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hDC
    refine ⟨C, hC, m₁, hm₁, m₂, hm₂, fun n ↦ ?_⟩
    have hb1 := (loewner_matrix_conj_iff hDinv).mp (hbound n).1
    have hb2 := (loewner_matrix_conj_iff hDinv).mp (hbound n).2
    have hmid : D⁻¹ * (D * Q n * Dᴴ) * (D⁻¹)ᴴ = Q n := by
      calc
        D⁻¹ * (D * Q n * Dᴴ) * (D⁻¹)ᴴ = (D⁻¹ * D) * Q n * (Dᴴ * C) := by
            simp only [Matrix.mul_assoc, C]
        _ = Q n := by rw [hDC, hDHC, Matrix.one_mul, Matrix.mul_one]
    have hmid' : D⁻¹ * P n * (D⁻¹)ᴴ = Cᴴ * P n * C := by
      simp only [C, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_smul, Matrix.smul_mul, hmid, hmid'] at hb1 hb2
    exact ⟨hb1, hb2⟩

private lemma loewner_matrix_to_cle_iff
    {P Q : ℕ → Matrix (Fin 2) (Fin 2) ℂ} :
    (∃ (C : Matrix (Fin 2) (Fin 2) ℂ), IsUnit C ∧ ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ),
      ∀ n : ℕ, (m₁ : ℂ) • (Cᴴ * P n * C) ≤ Q n ∧ Q n ≤ (m₂ : ℂ) • (Cᴴ * P n * C)) ↔
    (∃ (K : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ n : ℕ,
        m₁ • (star (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P n) *
          (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≤
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Q n) ∧
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Q n) ≤
          m₂ • (star (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P n) *
            (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) := by
  have hsmul_real : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      (r : ℂ) • M = r • M := fun r M ↦ by ext i j; simp [Complex.real_smul]
  constructor
  · rintro ⟨C, hC, m₁, hm₁, m₂, hm₂, hbound⟩
    have hCdet : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp hC |>.ne_zero
    refine ⟨Matrix.toEuclideanCLE C hCdet, m₁, hm₁, m₂, hm₂, fun n ↦ ?_⟩
    rw [Matrix.coe_toEuclideanCLE, ← map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
      Matrix.star_eq_conjTranspose,
      ← map_mul (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
      ← map_mul (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
      ← toEuclideanCLM_smul_real, ← toEuclideanCLM_smul_real,
      toEuclideanCLM_le_iff, toEuclideanCLM_le_iff, ← hsmul_real, ← hsmul_real]
    exact hbound n
  · rintro ⟨K, m₁, hm₁, m₂, hm₂, hbound⟩
    let uK := Matrix.GeneralLinearGroup.ofEuclideanCLE K
    refine ⟨(uK : Matrix (Fin 2) (Fin 2) ℂ), uK.isUnit, m₁, hm₁, m₂, hm₂, fun n ↦ ?_⟩
    have hKcoe : (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (uK : Matrix (Fin 2) (Fin 2) ℂ) :=
      (Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE K).symm
    have hb := hbound n
    rw [hKcoe, ← map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
      Matrix.star_eq_conjTranspose,
      ← map_mul (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
      ← map_mul (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
      ← toEuclideanCLM_smul_real, ← toEuclideanCLM_smul_real,
      toEuclideanCLM_le_iff, toEuclideanCLM_le_iff, ← hsmul_real, ← hsmul_real] at hb
    exact hb

/-- Inverse $2 \times 2$ diagonal Pochhammer Loewner rigidity. -/
theorem pochhammerInvDiag_loewner_iff_pair_eq {lam mu lam' mu' : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlam' : 0 < lam') (hmu' : 0 < mu') :
    (∃ (C : Matrix (Fin 2) (Fin 2) ℂ), IsUnit C ∧ ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ),
      ∀ n : ℕ,
        (m₁ : ℂ) • (Cᴴ * pochhammerInvDiag lam mu n * C) ≤ pochhammerInvDiag lam' mu' n ∧
        pochhammerInvDiag lam' mu' n ≤ (m₂ : ℂ) • (Cᴴ * pochhammerInvDiag lam mu n * C)) ↔
      ({lam, mu} : Set ℝ) = {lam', mu'} := by
  rw [← pochhammerDiag_loewner_iff_pair_eq hlam hmu hlam' hmu']
  rw [loewner_matrix_to_cle_iff]
  let A : ℕ → EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) := fun n ↦
    Matrix.toEuclideanCLE (pochhammerDiag lam mu n) (pochhammerDiag_posDef hlam hmu n).det_pos.ne'
  let A' : ℕ → EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) := fun n ↦
    Matrix.toEuclideanCLE (pochhammerDiag lam' mu' n)
      (pochhammerDiag_posDef hlam' hmu' n).det_pos.ne'
  have hAsymm : ∀ n : ℕ, ((A n).symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pochhammerInvDiag lam mu n) := fun n ↦ by
    dsimp only [A]
    rw [coe_toEuclideanCLE_symm, ← pochhammerInvDiag_eq_inv hlam hmu n]
  have hAsymm' : ∀ n : ℕ, ((A' n).symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pochhammerInvDiag lam' mu' n) := fun n ↦ by
    dsimp only [A']
    rw [coe_toEuclideanCLE_symm, ← pochhammerInvDiag_eq_inv hlam' hmu' n]
  have hpos1 : ∀ n : ℕ, 0 ≤ (A n : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun n ↦ by
      dsimp only [A]
      rw [Matrix.coe_toEuclideanCLE, toEuclideanCLM_nonneg_iff]
      exact (pochhammerDiag_posDef hlam hmu n).posSemidef.nonneg
  have hpos2 : ∀ n : ℕ, 0 ≤ (A' n : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun n ↦ by
      dsimp only [A']
      rw [Matrix.coe_toEuclideanCLE, toEuclideanCLM_nonneg_iff]
      exact (pochhammerDiag_posDef hlam' hmu' n).posSemidef.nonneg
  simp_rw [← hAsymm, ← hAsymm']
  rw [ContinuousLinearEquiv.exists_loewner_conj_symm_iff hpos1 hpos2]
  have hAcoe : ∀ n : ℕ, (A n : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pochhammerDiag lam mu n) := fun n ↦ by
    dsimp only [A]; rw [Matrix.coe_toEuclideanCLE]
  have hA'coe : ∀ n : ℕ, (A' n : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pochhammerDiag lam' mu' n) := fun n ↦ by
    dsimp only [A']; rw [Matrix.coe_toEuclideanCLE]
  simp_rw [hAcoe, hA'coe]
  rw [← loewner_matrix_to_cle_iff, loewner_matrix_conj_transpose_eq_iff]

end Matrix

/-! ### Multi-Index Calculus and Unit-Ball Kernel Series -/

namespace InnerProductSpace

section MultiIndex

/-- Total degree `|α| := ∑ j, α j` of a multi-index `α : Fin d → ℕ`. -/
def multiIndexDeg {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ j, α j

/-- Definitional unfolding of `InnerProductSpace.multiIndexDeg`. -/
theorem multiIndexDeg_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexDeg α = ∑ j, α j := by
  rw [multiIndexDeg]

@[simp]
theorem multiIndexDeg_zero (d : ℕ) : multiIndexDeg (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexDeg_def]

@[simp]
theorem multiIndexDeg_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexDeg (α + β) = multiIndexDeg α + multiIndexDeg β := by
  simp [multiIndexDeg_def, Finset.sum_add_distrib]

@[simp]
theorem multiIndexDeg_single {d : ℕ} (j : Fin d) (k : ℕ) :
    multiIndexDeg (Pi.single j k) = k := by
  simp [multiIndexDeg_def]

/-- Surjectivity of `multiIndexDeg` when `0 < d`. -/
theorem multiIndexDeg_surjective {d : ℕ} [NeZero d] :
    Function.Surjective (multiIndexDeg (d := d)) :=
  fun m ↦ ⟨Pi.single 0 m, multiIndexDeg_single 0 m⟩

/-- Membership in `Finset.univ.piAntidiag m` is equivalent to `multiIndexDeg α = m`. -/
theorem mem_piAntidiag_iff_multiIndexDeg {d m : ℕ} {α : Fin d → ℕ} :
    α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m ↔ multiIndexDeg α = m := by
  simp [Finset.mem_piAntidiag, multiIndexDeg_def]

/-- Multi-index factorial `α! := ∏ j, (α j)!`. -/
def multiIndexFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∏ j, (α j).factorial

/-- Definitional unfolding of `InnerProductSpace.multiIndexFactorial`. -/
theorem multiIndexFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexFactorial α = ∏ j, (α j).factorial := by
  rw [multiIndexFactorial]

/-- Positivity of `α!`. -/
theorem multiIndexFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexFactorial α := by
  rw [multiIndexFactorial_def]
  exact Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)

@[simp]
theorem multiIndexFactorial_ne_zero {d : ℕ} (α : Fin d → ℕ) : multiIndexFactorial α ≠ 0 :=
  (multiIndexFactorial_pos α).ne'

@[simp]
theorem multiIndexFactorial_zero (d : ℕ) : multiIndexFactorial (0 : Fin d → ℕ) = 1 := by
  simp [multiIndexFactorial_def]

@[simp]
theorem multiIndexFactorial_single {d : ℕ} (j : Fin d) (k : ℕ) :
    multiIndexFactorial (Pi.single j k) = k.factorial := by
  rw [multiIndexFactorial_def, Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Increment identity `(α + e_j)! = (α_j + 1) * α!`. -/
theorem multiIndexFactorial_add_single {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    multiIndexFactorial (α + Pi.single j 1) = (α j + 1) * multiIndexFactorial α := by
  let β : Fin d → ℕ := α + Pi.single j 1
  change multiIndexFactorial β = (α j + 1) * multiIndexFactorial α
  rw [multiIndexFactorial_def, multiIndexFactorial_def, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hhead : (β j).factorial = (α j + 1) * (α j).factorial := by
    dsimp only [β]
    rw [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]
  have htail :
      ∏ i ∈ Finset.univ.erase j, (β i).factorial =
        ∏ i ∈ Finset.univ.erase j, (α i).factorial := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    dsimp only [β]
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1, add_zero]
  rw [hhead, htail, mul_assoc]

/-- Multi-index monomial `z ^ α := ∏ j, (z j) ^ (α j)` for `z : EuclideanSpace ℂ (Fin d)`. -/
def multiIndexMonomial {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (α : Fin d → ℕ) : ℂ :=
  ∏ j, (z j) ^ (α j)

/-- Definitional unfolding of `InnerProductSpace.multiIndexMonomial`. -/
theorem multiIndexMonomial_def {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (α : Fin d → ℕ) :
    multiIndexMonomial z α = ∏ j, (z j) ^ (α j) := by
  rw [multiIndexMonomial]

@[simp]
theorem multiIndexMonomial_zero {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    multiIndexMonomial z 0 = 1 := by
  simp [multiIndexMonomial_def]

@[simp]
theorem multiIndexMonomial_add {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (α β : Fin d → ℕ) :
    multiIndexMonomial z (α + β) = multiIndexMonomial z α * multiIndexMonomial z β := by
  simp [multiIndexMonomial_def, pow_add, Finset.prod_mul_distrib]

@[simp]
theorem multiIndexMonomial_single {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (j : Fin d) (k : ℕ) :
    multiIndexMonomial z (Pi.single j k) = (z j) ^ k := by
  rw [multiIndexMonomial_def, Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Scaling property `(c • z) ^ α = c ^ |α| * z ^ α`. -/
theorem multiIndexMonomial_smul {d : ℕ} (c : ℂ) (z : EuclideanSpace ℂ (Fin d)) (α : Fin d → ℕ) :
    multiIndexMonomial (c • z) α = c ^ multiIndexDeg α * multiIndexMonomial z α := by
  simp [multiIndexMonomial_def, multiIndexDeg_def, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

end MultiIndex

section UnitBall

/-- On the open unit ball of `EuclideanSpace ℂ (Fin d)`, `∑ j, ‖z j‖ * ‖w j‖ < 1`. -/
theorem sum_norm_mul_lt_one {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ∑ j : Fin d, ‖z j‖ * ‖w j‖ < 1 := by
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hwn : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hcs : (∑ j : Fin d, ‖z j‖ * ‖w j‖) ^ 2 ≤
      (∑ j : Fin d, ‖z j‖ ^ 2) * (∑ j : Fin d, ‖w j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖z j‖) (fun j ↦ ‖w j‖)
  have hzsq : ∑ j : Fin d, ‖z j‖ ^ 2 = ‖z‖ ^ 2 := (EuclideanSpace.norm_sq_eq z).symm
  have hwsq : ∑ j : Fin d, ‖w j‖ ^ 2 = ‖w‖ ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
  have hlt1 : ‖z‖ ^ 2 * ‖w‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖]
  have hsq : (∑ j : Fin d, ‖z j‖ * ‖w j‖) ^ 2 < 1 := hcs.trans_lt (by rwa [hzsq, hwsq])
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_nonneg (norm_nonneg (z j))
    (norm_nonneg (w j))]

/-- On the open unit ball of `EuclideanSpace ℂ (Fin d)`, `‖⟪w, z⟫_ℂ‖ < 1`. -/
theorem norm_inner_lt_one {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ‖⟪w, z⟫_ℂ‖ < 1 := by
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hwn : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hmul : ‖w‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  exact (norm_inner_le_norm w z).trans_lt hmul

/-- On the open unit ball of `EuclideanSpace ℂ (Fin d)`, `1 - ⟪w, z⟫_ℂ` lies in the slit plane. -/
theorem one_sub_inner_mem_slitPlane {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    1 - ⟪w, z⟫_ℂ ∈ Complex.slitPlane := by
  have hre : 0 < (1 - ⟪w, z⟫_ℂ).re := by
    have hlt := (Complex.re_le_norm ⟪w, z⟫_ℂ).trans_lt (norm_inner_lt_one hz hw)
    simpa [Complex.sub_re] using sub_pos.mpr hlt
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)

/-- Multinomial expansion of `⟪w, z⟫_ℂ ^ m` on `EuclideanSpace ℂ (Fin d)`. -/
theorem inner_pow_eq_sum_piAntidiag {d : ℕ} (z w : EuclideanSpace ℂ (Fin d)) (m : ℕ) :
    (⟪w, z⟫_ℂ) ^ m =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
        ((m.factorial : ℂ) / (multiIndexFactorial α : ℂ)) *
          (multiIndexMonomial z α * star (multiIndexMonomial w α)) := by
  have hinner : ⟪w, z⟫_ℂ = ∑ j : Fin d, z j * star (w j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  rw [hinner, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : ∑ j : Fin d, α j = m := (Finset.mem_piAntidiag.mp hα).1
  have hmult : (Nat.multinomial Finset.univ α : ℂ) =
      (m.factorial : ℂ) / (multiIndexFactorial α : ℂ) := by
    rw [Nat.multinomial, hdeg, multiIndexFactorial_def,
      Nat.cast_div (hdeg ▸ Nat.prod_factorial_dvd_factorial_sum Finset.univ α)
        (Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)).ne')]
  have hprod : ∏ j : Fin d, (z j * star (w j)) ^ (α j) =
      multiIndexMonomial z α * star (multiIndexMonomial w α) := by
    simp only [mul_pow, Finset.prod_mul_distrib, multiIndexMonomial_def, star_prod, star_pow]
  rw [hmult, hprod]

private lemma summable_and_tsum_piAntidiag {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F] (f : (Fin d → ℕ) → F)
    (hs : Summable (fun m : ℕ ↦ ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, ‖f α‖)) :
    Summable f ∧
      ∑' α : Fin d → ℕ, f α =
        ∑' m : ℕ, ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, f α := by
  let s : ℕ → Set (Fin d → ℕ) :=
    fun m ↦ ((Finset.univ : Finset (Fin d)).piAntidiag m : Set (Fin d → ℕ))
  have hpart : ∀ α : Fin d → ℕ, ∃! m : ℕ, α ∈ s m := fun α ↦ by
    refine ⟨multiIndexDeg α, ?_, fun m hm ↦ ?_⟩
    · simp [s, multiIndexDeg_def]
    · simp only [s, Finset.mem_coe, mem_piAntidiag_iff_multiIndexDeg] at hm
      exact hm.symm
  have hnorm_sum : Summable (fun α ↦ ‖f α‖) := by
    rw [summable_partition (fun α ↦ norm_nonneg (f α)) hpart]
    refine ⟨fun m ↦ ((Finset.univ : Finset (Fin d)).piAntidiag m).finite_toSet.summable
      (fun α ↦ ‖f α‖), ?_⟩
    have htsum_eq : ∀ m : ℕ,
        (∑' α : s m, ‖f α‖) =
          ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, ‖f α‖ := fun m ↦
      Finset.tsum_subtype' ((Finset.univ : Finset (Fin d)).piAntidiag m) (fun α ↦ ‖f α‖)
    simpa only [htsum_eq] using hs
  have hf_sum : Summable f := hnorm_sum.of_norm
  refine ⟨hf_sum, ?_⟩
  have hfib := hf_sum.hasSum.tsum_fiberwise (multiIndexDeg (d := d))
  have hfib_eq : ∀ m : ℕ,
      (∑' α : (multiIndexDeg (d := d)) ⁻¹' {m}, f α) =
        ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, f α := fun m ↦ by
    let e : ↥((multiIndexDeg (d := d)) ⁻¹' {m}) ≃
        ↥((Finset.univ : Finset (Fin d)).piAntidiag m : Set (Fin d → ℕ)) :=
      Equiv.subtypeEquiv (Equiv.refl _) fun α ↦ by simp [multiIndexDeg_def]
    have hsub :
        (∑' α : (multiIndexDeg (d := d)) ⁻¹' {m}, f α) =
          ∑' α : ((Finset.univ : Finset (Fin d)).piAntidiag m : Set (Fin d → ℕ)), f α :=
      e.tsum_eq (fun α ↦ f α.1)
    exact hsub.trans (Finset.tsum_subtype ((Finset.univ : Finset (Fin d)).piAntidiag m) f)
  simp only [hfib_eq] at hfib
  exact hfib.tsum_eq.symm

/-- Scalar Wallach kernel expansion on the open unit ball of `EuclideanSpace ℂ (Fin d)`:
`∑_{α ∈ ℕ^d} ((λ)_{|α|} / α!) z^α w̄^α = (1 - ⟪w, z⟫_ℂ)^(-λ)`. -/
theorem hasSum_wallachScalarKernel {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    HasSum
      (fun α : Fin d → ℕ ↦
        ((Real.risingFactorial lam (multiIndexDeg α) : ℂ) / (multiIndexFactorial α : ℂ)) *
          (multiIndexMonomial z α * star (multiIndexMonomial w α)))
      (1 / (1 - ⟪w, z⟫_ℂ) ^ (lam : ℂ)) := by
  have hpow := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (lam : ℂ)
  have hball_inner : ⟪w, z⟫_ℂ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    exact norm_inner_lt_one hz hw
  have hsum_inner : HasSum
      (fun m : ℕ ↦ Ring.choose ((lam : ℂ) + m - 1) m * (⟪w, z⟫_ℂ) ^ m)
      (1 / (1 - ⟪w, z⟫_ℂ) ^ (lam : ℂ)) := by
    have h1 := hpow.hasSum hball_inner
    simpa [FormalMultilinearSeries.ofScalars, smul_eq_mul, zero_add] using h1
  let f : (Fin d → ℕ) → ℂ := fun α ↦
    ((Real.risingFactorial lam (multiIndexDeg α) : ℂ) / (multiIndexFactorial α : ℂ)) *
      (multiIndexMonomial z α * star (multiIndexMonomial w α))
  have hgroup : ∀ m : ℕ,
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, f α =
        Ring.choose ((lam : ℂ) + m - 1) m * (⟪w, z⟫_ℂ) ^ m := fun m ↦ by
    rw [← Real.risingFactorial_div_factorial_eq_choose hlam m, inner_pow_eq_sum_piAntidiag z w m,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg : multiIndexDeg α = m := mem_piAntidiag_iff_multiIndexDeg.mp hα
    have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    dsimp only [f]
    rw [hdeg]
    field_simp
  let r : ℝ := ∑ j : Fin d, ‖z j‖ * ‖w j‖
  have hr_nonneg : 0 ≤ r :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (z j)) (norm_nonneg (w j))
  have hr_lt : r < 1 := sum_norm_mul_lt_one hz hw
  have hball_r : (r : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    exact hr_lt
  have hsum_r_c : Summable
      (fun m : ℕ ↦
        ((Real.risingFactorial lam m : ℂ) / (m.factorial : ℂ)) * (r : ℂ) ^ m) := by
    have h1 := (hpow.hasSum hball_r).summable
    refine h1.congr fun m ↦ ?_
    simp [FormalMultilinearSeries.ofScalars, smul_eq_mul,
      Real.risingFactorial_div_factorial_eq_choose hlam]
  have hsum_r : Summable
      (fun m : ℕ ↦ (Real.risingFactorial lam m / (m.factorial : ℝ)) * r ^ m) := by
    have hre := Complex.reCLM.summable hsum_r_c
    refine hre.congr fun m ↦ ?_
    norm_cast
  have hnorm_eq : ∀ m : ℕ,
      (∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, ‖f α‖) =
        (Real.risingFactorial lam m / (m.factorial : ℝ)) * r ^ m := fun m ↦ by
    have hrpow : r ^ m =
        ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ * ‖w j‖) ^ (α j) := by
      dsimp only [r]
      exact Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j ↦ ‖z j‖ * ‖w j‖) m
    rw [hrpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg : multiIndexDeg α = m := mem_piAntidiag_iff_multiIndexDeg.mp hα
    have hdeg' : ∑ j : Fin d, α j = m := by simpa [multiIndexDeg_def] using hdeg
    have hmult : (Nat.multinomial Finset.univ α : ℝ) =
        (m.factorial : ℝ) / (multiIndexFactorial α : ℝ) := by
      rw [Nat.multinomial, hdeg', multiIndexFactorial_def,
        Nat.cast_div (hdeg' ▸ Nat.prod_factorial_dvd_factorial_sum Finset.univ α)
          (Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)).ne')]
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    dsimp only [f]
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (Real.risingFactorial_pos hlam _).le, norm_mul, norm_star,
      multiIndexMonomial_def, multiIndexMonomial_def, norm_prod, norm_prod]
    simp only [norm_pow, ← Finset.prod_mul_distrib, ← mul_pow, hdeg, hmult]
    field_simp
  have hs_norm : Summable (fun m : ℕ ↦ ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, ‖f α‖) :=
    hsum_r.congr fun m ↦ (hnorm_eq m).symm
  obtain ⟨hf_sum, htsum⟩ := summable_and_tsum_piAntidiag f hs_norm
  have htsum_val :
      (∑' m : ℕ, ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, f α) =
        1 / (1 - ⟪w, z⟫_ℂ) ^ (lam : ℂ) :=
    (hsum_inner.congr_fun hgroup).tsum_eq
  rw [← htsum_val, ← htsum]
  exact hf_sum.hasSum

/-- Radial norm summability on `[0, 1)` deduced from pointwise convergence of `∑ ⟪w, z⟫^m • A_m`
on the open unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1` (`[NeZero d]`). -/
theorem summable_norm_mul_rpow_of_summable_ball {d : ℕ} [NeZero d] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : ℕ → F)
    (hA : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
        Summable (fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • A m))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ r ^ m * ‖A m‖) := by
  let s : ℝ := (r + 1) / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hrs : r < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  let u : EuclideanSpace ℂ (Fin d) :=
    (Real.sqrt s : ℂ) • EuclideanSpace.single (0 : Fin d) (1 : ℂ)
  have hu_norm : ‖u‖ = Real.sqrt s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s),
      PiLp.norm_single, norm_one, mul_one]
  have hu_ball : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hu_norm]
    exact Real.sqrt_lt' one_pos |>.mpr (by simpa using hs1)
  have hu_inner : ⟪u, u⟫_ℂ = (s : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hu_norm]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Real.sq_sqrt hs0.le]
  have hsum_u : Summable (fun m : ℕ ↦ ((s : ℂ) ^ m) • A m) := by
    simpa only [hu_inner] using hA u hu_ball u hu_ball
  have htend0 : Tendsto (fun m : ℕ ↦ s ^ m * ‖A m‖) atTop (𝓝 0) := by
    have h0 := hsum_u.tendsto_atTop_zero.norm
    rw [norm_zero] at h0
    refine h0.congr fun m ↦ ?_
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hev : ∀ᶠ m : ℕ in atTop, s ^ m * ‖A m‖ ≤ 1 :=
    htend0 (Iic_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun k : ℕ ↦ (r / s) ^ (k + N)) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hs0.le) ((div_lt_one hs0).mpr hrs)).comp_injective
      (fun a b hab ↦ by omega)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hr0 _) (norm_nonneg _))
    (fun k ↦ ?_) hgeom
  have hle1 : s ^ (k + N) * ‖A (k + N)‖ ≤ 1 := hN (k + N) (Nat.le_add_left N k)
  have hpow_pos : 0 < s ^ (k + N) := pow_pos hs0 _
  calc
    r ^ (k + N) * ‖A (k + N)‖
      = (r / s) ^ (k + N) * (s ^ (k + N) * ‖A (k + N)‖) := by
          rw [div_pow]
          field_simp
    _ ≤ (r / s) ^ (k + N) * 1 :=
        mul_le_mul_of_nonneg_left hle1 (pow_nonneg (div_nonneg hr0 hs0.le) _)
    _ = (r / s) ^ (k + N) := mul_one _

/-- Homogeneous ball kernel expansion under radial norm summability. -/
theorem hasSum_homogeneousBallKernel_of_summable_norm {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (A : ℕ → F)
    (hA : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun m : ℕ ↦ r ^ m * ‖A m‖))
    {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    HasSum
      (fun α : Fin d → ℕ ↦
        ((((multiIndexDeg α).factorial : ℂ) / (multiIndexFactorial α : ℂ)) *
          (multiIndexMonomial z α * star (multiIndexMonomial w α))) • A (multiIndexDeg α))
      (∑' m : ℕ, ((⟪w, z⟫_ℂ) ^ m) • A m) := by
  let g : (Fin d → ℕ) → F := fun α ↦
    ((((multiIndexDeg α).factorial : ℂ) / (multiIndexFactorial α : ℂ)) *
      (multiIndexMonomial z α * star (multiIndexMonomial w α))) • A (multiIndexDeg α)
  have hgroup : ∀ m : ℕ,
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, g α = ((⟪w, z⟫_ℂ) ^ m) • A m := fun m ↦ by
    rw [inner_pow_eq_sum_piAntidiag z w m, Finset.sum_smul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg : multiIndexDeg α = m := mem_piAntidiag_iff_multiIndexDeg.mp hα
    dsimp only [g]
    rw [hdeg]
  let r : ℝ := ∑ j : Fin d, ‖z j‖ * ‖w j‖
  have hr_nonneg : 0 ≤ r :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (z j)) (norm_nonneg (w j))
  have hr_lt : r < 1 := sum_norm_mul_lt_one hz hw
  have hsum_r : Summable (fun m : ℕ ↦ r ^ m * ‖A m‖) := hA r hr_nonneg hr_lt
  have hnorm_eq : ∀ m : ℕ,
      (∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, ‖g α‖) = r ^ m * ‖A m‖ := fun m ↦ by
    have hrpow : r ^ m =
        ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ * ‖w j‖) ^ (α j) := by
      dsimp only [r]
      exact Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j ↦ ‖z j‖ * ‖w j‖) m
    rw [hrpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg : multiIndexDeg α = m := mem_piAntidiag_iff_multiIndexDeg.mp hα
    have hdeg' : ∑ j : Fin d, α j = m := by simpa [multiIndexDeg_def] using hdeg
    have hmult : (Nat.multinomial Finset.univ α : ℝ) =
        (m.factorial : ℝ) / (multiIndexFactorial α : ℝ) := by
      rw [Nat.multinomial, hdeg', multiIndexFactorial_def,
        Nat.cast_div (hdeg' ▸ Nat.prod_factorial_dvd_factorial_sum Finset.univ α)
          (Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)).ne')]
    dsimp only [g]
    rw [norm_smul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_mul,
      norm_star, multiIndexMonomial_def, multiIndexMonomial_def, norm_prod, norm_prod]
    simp only [norm_pow, ← Finset.prod_mul_distrib, ← mul_pow, hdeg, hmult]
  have hs_norm : Summable (fun m : ℕ ↦ ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, ‖g α‖) :=
    hsum_r.congr fun m ↦ (hnorm_eq m).symm
  obtain ⟨hg_sum, htsum⟩ := summable_and_tsum_piAntidiag g hs_norm
  have htsum_eq : ∑' α : Fin d → ℕ, g α = ∑' m : ℕ, ((⟪w, z⟫_ℂ) ^ m) • A m := by
    rw [htsum]
    exact tsum_congr hgroup
  rw [← htsum_eq]
  exact hg_sum.hasSum

/-- Homogeneous operator-valued ball expansion: for `[NeZero d]` and any sequence `A` in a
complete complex normed space whose homogeneous series `∑_m ⟪w, z⟫^m • A_m` converges on the
open unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1`, the multi-index expansion converges
to the same sum on the ball. -/
theorem hasSum_homogeneousBallKernel {d : ℕ} [NeZero d] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (A : ℕ → F)
    (hA : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
        Summable (fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • A m))
    {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    HasSum
      (fun α : Fin d → ℕ ↦
        ((((multiIndexDeg α).factorial : ℂ) / (multiIndexFactorial α : ℂ)) *
          (multiIndexMonomial z α * star (multiIndexMonomial w α))) • A (multiIndexDeg α))
      (∑' m : ℕ, ((⟪w, z⟫_ℂ) ^ m) • A m) :=
  hasSum_homogeneousBallKernel_of_summable_norm A
    (fun _ hr0 hr1 ↦ summable_norm_mul_rpow_of_summable_ball A hA hr0 hr1) hz hw

end UnitBall

end InnerProductSpace

end Papers.arxiv_2401_12144
