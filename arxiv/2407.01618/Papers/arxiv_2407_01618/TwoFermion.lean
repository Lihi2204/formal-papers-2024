module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, "Simple proof that there is no
   sign problem in Path Integral Monte Carlo simulations of fermions in one dimension",
   arXiv:2407.01618 (v1), https://arxiv.org/abs/2407.01618. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01618.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Fermion Propagator Sign Analysis in $d$ Dimensions and One Dimension

This module formalizes the two-fermion analysis from Sections 3 and 4 of Chin (2024):
explicit evaluation of the two-fermion free propagator in $d$ dimensions, determination of its
sign in terms of the relative displacement inner product, positivity of 1-bead and 2-bead closed
loops in any dimension, existence of negative 3-bead free and interacting closed-loop integrands in
dimensions $d \ge 2$, and Gaussian factorization and closed-loop positivity for two fermions in
one dimension.

## Main declarations

* `Papers.arxiv_2407_01618.freePropagator_two_eq`: Exact two-fermion free propagator formula in
  $d$ spatial dimensions.
* `Papers.arxiv_2407_01618.sign_freePropagator_two`: Sign of the $d$-dimensional two-fermion free
  propagator as $\mathrm{sgn}\bigl((\mathbf{r}_2' - \mathbf{r}_1') \cdot (\mathbf{r}_2 -
  \mathbf{r}_1)\bigr)$.
* `Papers.arxiv_2407_01618.freeLoopIntegrand_two_one_nonneg`,
  `Papers.arxiv_2407_01618.freeLoopIntegrand_two_two_nonneg`: Non-negativity of 1-bead and 2-bead
  two-fermion closed loops in arbitrary dimension $d$.
* `Papers.arxiv_2407_01618.sign_freeLoopIntegrand_two_three`: Sign formula for 3-bead
  two-fermion closed loops in $d$ dimensions.
* `Papers.arxiv_2407_01618.exists_neg_freeLoopIntegrand_two_three`,
  `Papers.arxiv_2407_01618.exists_neg_primitiveLoopIntegrand_two_three`: Explicit negative
  3-bead two-fermion closed loops in every dimension $d \ge 2$.
* `Papers.arxiv_2407_01618.freePropagator1D_two_eq`: Gaussian factorization of the 1D
  two-fermion propagator.
* `Papers.arxiv_2407_01618.sign_freePropagator1D_two`: Sign of the 1D two-fermion propagator as
  $\mathrm{sgn}\bigl((x_2' - x_1')(x_2 - x_1)\bigr)$.
* `Papers.arxiv_2407_01618.sign_freeLoopIntegrand1D_two`,
  `Papers.arxiv_2407_01618.freeLoopIntegrand1D_two_nonneg`,
  `Papers.arxiv_2407_01618.freeLoopIntegrand1D_two_pos_of_ne_zero`: Sign and non-negativity of
  $k$-bead closed loops for two fermions in one dimension.

## Source correspondence

* `main.tex` (`arXiv:2407.01618v1`), Section 3 (`\la{nosign}`),
  Eqs. `(\ref{twofd})`, `(\ref{propr2})`, `(3.3)`–`(3.7)`, lines 204–253.
* `main.tex` (`arXiv:2407.01618v1`), Section 4 (`\la{twofer}`),
  Eqs. `(\ref{ftwo})`, `(\ref{twof})`, `(\ref{fdet})`, `(\ref{abo})`, `(\ref{nonep})`,
  lines 254–310.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_01618

/-! ### Helper Lemmas -/

/-- The sign of $1 - \exp(-u / \epsilon)$ for $\epsilon > 0$ equals $\mathrm{sgn}(u)$. -/
theorem sign_one_sub_exp_neg_div (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (1 - Real.exp (-u / ε)) = Real.sign u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpos : 0 < -u / ε := div_pos (neg_pos.mpr hu) hε
    have hexp : 1 < Real.exp (-u / ε) := Real.one_lt_exp_iff.mpr hpos
    rw [Real.sign_of_neg (sub_neg.mpr hexp), Real.sign_of_neg hu]
  · simp
  · have hneg : -u / ε < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) hε
    have hexp : Real.exp (-u / ε) < 1 := Real.exp_lt_one_iff.mpr hneg
    rw [Real.sign_of_pos (sub_pos.mpr hexp), Real.sign_of_pos hu]

/-- A non-negative real number has non-negative `Real.sign`. -/
private theorem real_sign_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ Real.sign a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · rw [Real.sign_of_pos hpos]
    norm_num

/-- Squared Euclidean distance identity relating cross-pairings to same-index pairings and the
relative displacement inner product. -/
private theorem norm_cross_sq_add_eq {d : ℕ} (r₁' r₂' r₁ r₂ : EuclideanSpace ℝ (Fin d)) :
    ‖r₁' - r₂‖ ^ 2 + ‖r₂' - r₁‖ ^ 2 =
      ‖r₁' - r₁‖ ^ 2 + ‖r₂' - r₂‖ ^ 2 + 2 * inner ℝ (r₂' - r₁') (r₂ - r₁) := by
  have h1 : r₁' - r₂ = (r₁' - r₁) - (r₂ - r₁) := by abel
  have h2 : r₂' - r₁ = (r₂' - r₂) + (r₂ - r₁) := by abel
  rw [h1, h2, norm_sub_sq_real, norm_add_sq_real]
  have heq : r₂' - r₁' = (r₂' - r₂) - (r₁' - r₁) + (r₂ - r₁) := by abel_nf
  have hself : inner ℝ (r₂ - r₁) (r₂ - r₁) = ‖r₂ - r₁‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hsub : inner ℝ (r₂' - r₁') (r₂ - r₁) =
      inner ℝ (r₂' - r₂) (r₂ - r₁) - inner ℝ (r₁' - r₁) (r₂ - r₁) + ‖r₂ - r₁‖ ^ 2 := by
    rw [heq, inner_add_left, inner_sub_left, hself]
  linarith

/-! ### Section 3: Two-Fermion Propagator and Closed Loops in $d$ Dimensions -/

/-- Exact evaluation of the $d$-dimensional two-fermion free propagator
$G_0(\mathbf{r}_1', \mathbf{r}_2', \mathbf{r}_1, \mathbf{r}_2; \epsilon)$. -/
theorem freePropagator_two_eq {d : ℕ} (r₁' r₂' r₁ r₂ : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    freePropagator ![r₁', r₂'] ![r₁, r₂] ε =
      (1 / 2 : ℝ) * (((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹) ^ 2 *
        Real.exp (-(‖r₁' - r₁‖ ^ 2 + ‖r₂' - r₂‖ ^ 2) / (2 * ε)) *
        (1 - Real.exp (-inner ℝ (r₂' - r₁') (r₂ - r₁) / ε)) := by
  rw [freePropagator_eq_prefactor_mul_det]
  have hfac : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num
  rw [hfac, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Real.exp_add, ← Real.exp_add]
  have hdiag :
      -‖r₁' - r₁‖ ^ 2 / (2 * ε) + -‖r₂' - r₂‖ ^ 2 / (2 * ε) =
        -(‖r₁' - r₁‖ ^ 2 + ‖r₂' - r₂‖ ^ 2) / (2 * ε) := by
    ring
  have hoff :
      -‖r₁' - r₂‖ ^ 2 / (2 * ε) + -‖r₂' - r₁‖ ^ 2 / (2 * ε) =
        -(‖r₁' - r₁‖ ^ 2 + ‖r₂' - r₂‖ ^ 2) / (2 * ε) +
          (-inner ℝ (r₂' - r₁') (r₂ - r₁) / ε) := by
    have hsq := norm_cross_sq_add_eq r₁' r₂' r₁ r₂
    have hε0 : ε ≠ 0 := hε.ne'
    calc
      -‖r₁' - r₂‖ ^ 2 / (2 * ε) + -‖r₂' - r₁‖ ^ 2 / (2 * ε)
        = -(‖r₁' - r₂‖ ^ 2 + ‖r₂' - r₁‖ ^ 2) / (2 * ε) := by ring
      _ = -(‖r₁' - r₁‖ ^ 2 + ‖r₂' - r₂‖ ^ 2 + 2 * inner ℝ (r₂' - r₁') (r₂ - r₁)) / (2 * ε) := by
          rw [hsq]
      _ = -(‖r₁' - r₁‖ ^ 2 + ‖r₂' - r₂‖ ^ 2) / (2 * ε) +
            (-inner ℝ (r₂' - r₁') (r₂ - r₁) / ε) := by
          field_simp [hε0]
          ring
  rw [hdiag, hoff, Real.exp_add]
  ring

/-- The sign of the $d$-dimensional two-fermion free propagator depends only on the inner product
$(\mathbf{r}_2' - \mathbf{r}_1') \cdot (\mathbf{r}_2 - \mathbf{r}_1)$ and is independent of
$\epsilon > 0$. -/
theorem sign_freePropagator_two {d : ℕ} (r₁' r₂' r₁ r₂ : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freePropagator ![r₁', r₂'] ![r₁, r₂] ε) =
      Real.sign (inner ℝ (r₂' - r₁') (r₂ - r₁)) := by
  rw [freePropagator_two_eq r₁' r₂' r₁ r₂ hε, real_sign_mul]
  have hbase : 0 < 2 * Real.pi * ε := by positivity
  have hpre :
      0 < (1 / 2 : ℝ) * (((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹) ^ 2 *
        Real.exp (-(‖r₁' - r₁‖ ^ 2 + ‖r₂' - r₂‖ ^ 2) / (2 * ε)) := by
    refine mul_pos (mul_pos (by norm_num) (pow_pos (inv_pos.mpr ?_) 2)) (Real.exp_pos _)
    exact Real.rpow_pos_of_pos hbase _
  rw [Real.sign_of_pos hpre, one_mul, sign_one_sub_exp_neg_div _ hε]

/-- Variant of `sign_freePropagator_two` for configurations indexed by `Fin 2`. -/
theorem sign_freePropagator_two_eq {d : ℕ} (x' x : Fin 2 → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freePropagator x' x ε) = Real.sign (inner ℝ (x' 1 - x' 0) (x 1 - x 0)) := by
  have hx' : x' = ![x' 0, x' 1] := by
    ext i
    fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hx', hx]
  exact sign_freePropagator_two (x' 0) (x' 1) (x 0) (x 1) hε

/-- A 1-bead closed loop for two fermions has non-negative free integrand in any dimension $d$. -/
theorem freeLoopIntegrand_two_one_nonneg {d : ℕ}
    (γ : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ freeLoopIntegrand γ ε := by
  apply nonneg_of_real_sign_nonneg
  rw [freeLoopIntegrand_def, Fin.prod_univ_one]
  have h0 : (0 : Fin 1) + 1 = 0 := rfl
  rw [h0, sign_freePropagator_two_eq _ _ hε]
  exact real_sign_nonneg_of_nonneg real_inner_self_nonneg

/-- A 2-bead closed loop for two fermions has non-negative free integrand in any dimension $d$. -/
theorem freeLoopIntegrand_two_two_nonneg {d : ℕ}
    (γ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ freeLoopIntegrand γ ε := by
  apply nonneg_of_real_sign_nonneg
  rw [freeLoopIntegrand_def, Fin.prod_univ_two, real_sign_mul]
  have h0 : (0 : Fin 2) + 1 = 1 := rfl
  have h1 : (1 : Fin 2) + 1 = 0 := rfl
  rw [h0, h1, sign_freePropagator_two_eq _ _ hε, sign_freePropagator_two_eq _ _ hε,
    real_inner_comm (γ 1 1 - γ 1 0) (γ 0 1 - γ 0 0)]
  exact mul_self_nonneg _

/-- Sign of a 3-bead closed loop for two fermions in $d$ dimensions. -/
theorem sign_freeLoopIntegrand_two_three {d : ℕ}
    (γ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freeLoopIntegrand γ ε) =
      Real.sign (inner ℝ (γ 0 1 - γ 0 0) (γ 1 1 - γ 1 0) *
        inner ℝ (γ 1 1 - γ 1 0) (γ 2 1 - γ 2 0) *
        inner ℝ (γ 2 1 - γ 2 0) (γ 0 1 - γ 0 0)) := by
  rw [freeLoopIntegrand_def, Fin.prod_univ_three, real_sign_mul, real_sign_mul]
  have h0 : (0 : Fin 3) + 1 = 1 := rfl
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  have h2 : (2 : Fin 3) + 1 = 0 := rfl
  rw [h0, h1, h2, sign_freePropagator_two_eq _ _ hε, sign_freePropagator_two_eq _ _ hε,
    sign_freePropagator_two_eq _ _ hε, real_sign_mul, real_sign_mul]

/-- In every spatial dimension $d \ge 2$ and for every $\epsilon > 0$, there exists a 3-bead
closed configuration of two fermions whose free loop integrand is strictly negative. -/
theorem exists_neg_freeLoopIntegrand_two_three {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin d), freeLoopIntegrand γ ε < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  let v₀ : EuclideanSpace ℝ (Fin d) := e₀
  let v₁ : EuclideanSpace ℝ (Fin d) := e₀ + e₁
  let v₂ : EuclideanSpace ℝ (Fin d) := -e₀ + (2 : ℝ) • e₁
  let γ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin d) :=
    ![![0, v₀], ![0, v₁], ![0, v₂]]
  refine ⟨γ, ?_⟩
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have he₀₀ : inner ℝ e₀ e₀ = 1 := by
    simp [e₀]
  have he₁₁ : inner ℝ e₁ e₁ = 1 := by
    simp [e₁]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, hne]
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by
    rw [real_inner_comm, he₀₁]
  have hd0 : γ 0 1 - γ 0 0 = v₀ := by simp [γ]
  have hd1 : γ 1 1 - γ 1 0 = v₁ := by simp [γ]
  have hd2 : γ 2 1 - γ 2 0 = v₂ := by simp [γ]
  have hip01 : inner ℝ v₀ v₁ = 1 := by
    simp only [v₀, v₁, inner_add_right, he₀₀, he₀₁, add_zero]
  have hip12 : inner ℝ v₁ v₂ = 1 := by
    simp only [v₁, v₂, inner_add_left, inner_add_right, inner_neg_right, inner_smul_right,
      he₀₀, he₀₁, he₁₀, he₁₁]
    norm_num
  have hip20 : inner ℝ v₂ v₀ = -1 := by
    simp only [v₂, v₀, inner_add_left, inner_neg_left, inner_smul_left, he₀₀, he₁₀]
    norm_num
  have hsign : Real.sign (freeLoopIntegrand γ ε) = -1 := by
    rw [sign_freeLoopIntegrand_two_three γ hε, hd0, hd1, hd2, hip01, hip12, hip20]
    norm_num
    exact Real.sign_of_neg (by norm_num)
  rcases lt_trichotomy (freeLoopIntegrand γ ε) 0 with hlt | heq | hgt
  · exact hlt
  · rw [heq, Real.sign_zero] at hsign
    norm_num at hsign
  · rw [Real.sign_of_pos hgt] at hsign
    norm_num at hsign

/-- In every spatial dimension $d \ge 2$, for any interaction potential $V$ and any $\epsilon > 0$,
there exists a 3-bead closed configuration of two fermions whose primitive interacting loop
integrand is strictly negative. -/
theorem exists_neg_primitiveLoopIntegrand_two_three {d : ℕ} (hd : 2 ≤ d)
    (V : (Fin 2 → EuclideanSpace ℝ (Fin d)) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin d), primitiveLoopIntegrand V γ ε < 0 := by
  obtain ⟨γ, hγ⟩ := exists_neg_freeLoopIntegrand_two_three hd hε
  refine ⟨γ, ?_⟩
  rw [primitiveLoopIntegrand_eq_exp_mul_freeLoopIntegrand]
  have hpos : 0 < ∏ m : Fin 3, Real.exp (-ε * V (γ m)) :=
    Finset.prod_pos fun m _ ↦ Real.exp_pos _
  exact mul_neg_of_pos_of_neg hpos hγ

/-! ### Section 4: Two-Fermion Propagator and Closed Loops in One Dimension -/

/-- Gaussian factorization of the one-dimensional two-fermion free propagator
$G_0^{(1)}(x_1', x_2', x_1, x_2; \epsilon)$. -/
theorem freePropagator1D_two_eq (x₁' x₂' x₁ x₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    freePropagator1D ![x₁', x₂'] ![x₁, x₂] ε =
      (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ 2 *
        Real.exp (-(x₁' ^ 2 + x₂' ^ 2 + x₁ ^ 2 + x₂ ^ 2) / (2 * ε)) *
        (Matrix.of fun i j : Fin 2 ↦
          Real.exp ((![x₁', x₂'] i * ![x₁, x₂] j) / ε)).det := by
  rw [freePropagator1D_eq_prefactor_mul_det]
  have hfac : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num
  rw [hfac, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hε0 : ε ≠ 0 := hε.ne'
  have hterm1 :
      Real.exp (-(x₁' - x₁) ^ 2 / (2 * ε)) * Real.exp (-(x₂' - x₂) ^ 2 / (2 * ε)) =
        Real.exp (-(x₁' ^ 2 + x₂' ^ 2 + x₁ ^ 2 + x₂ ^ 2) / (2 * ε)) *
          (Real.exp (x₁' * x₁ / ε) * Real.exp (x₂' * x₂ / ε)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hε0]
    ring
  have hterm2 :
      Real.exp (-(x₁' - x₂) ^ 2 / (2 * ε)) * Real.exp (-(x₂' - x₁) ^ 2 / (2 * ε)) =
        Real.exp (-(x₁' ^ 2 + x₂' ^ 2 + x₁ ^ 2 + x₂ ^ 2) / (2 * ε)) *
          (Real.exp (x₁' * x₂ / ε) * Real.exp (x₂' * x₁ / ε)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hε0]
    ring
  rw [hterm1, hterm2]
  ring

/-- The sign of the one-dimensional two-fermion free propagator is
$\mathrm{sgn}\bigl((x_2' - x_1')(x_2 - x_1)\bigr)$, independent of $\epsilon > 0$. -/
theorem sign_freePropagator1D_two (x₁' x₂' x₁ x₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freePropagator1D ![x₁', x₂'] ![x₁, x₂] ε) =
      Real.sign ((x₂' - x₁') * (x₂ - x₁)) := by
  rw [freePropagator1D_two_eq x₁' x₂' x₁ x₂ hε, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hε0 : ε ≠ 0 := hε.ne'
  have hterm :
      Real.exp (x₁' * x₂ / ε) * Real.exp (x₂' * x₁ / ε) =
        (Real.exp (x₁' * x₁ / ε) * Real.exp (x₂' * x₂ / ε)) *
          Real.exp (-((x₂' - x₁') * (x₂ - x₁)) / ε) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hε0]
    ring
  have hdet :
      Real.exp (x₁' * x₁ / ε) * Real.exp (x₂' * x₂ / ε) -
          Real.exp (x₁' * x₂ / ε) * Real.exp (x₂' * x₁ / ε) =
        (Real.exp (x₁' * x₁ / ε) * Real.exp (x₂' * x₂ / ε)) *
          (1 - Real.exp (-((x₂' - x₁') * (x₂ - x₁)) / ε)) := by
    rw [hterm]
    ring
  rw [hdet]
  simp_rw [real_sign_mul]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * ε) := Real.sqrt_pos.mpr (by positivity)
  have hpow : 0 < ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ 2 := pow_pos (inv_pos.mpr hsqrt) 2
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.sign_of_pos hpow,
    Real.sign_of_pos (Real.exp_pos _), Real.sign_of_pos (Real.exp_pos _),
    Real.sign_of_pos (Real.exp_pos _), sign_one_sub_exp_neg_div _ hε]
  simp [real_sign_mul]

/-- Variant of `sign_freePropagator1D_two` for configurations indexed by `Fin 2`. -/
theorem sign_freePropagator1D_two_eq (x' x : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freePropagator1D x' x ε) = Real.sign ((x' 1 - x' 0) * (x 1 - x 0)) := by
  have hx' : x' = ![x' 0, x' 1] := by
    ext i
    fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hx', hx]
  exact sign_freePropagator1D_two (x' 0) (x' 1) (x 0) (x 1) hε

/-- For two fermions in one dimension, the sign of any closed $k$-bead free loop integrand equals
the sign of the product of squared relative displacements
$\prod_{m=0}^{k-1} (x_{m,1} - x_{m,0})^2$. -/
theorem sign_freeLoopIntegrand1D_two {k : ℕ} [NeZero k]
    (γ : Fin k → Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freeLoopIntegrand1D γ ε) = Real.sign (∏ m : Fin k, (γ m 1 - γ m 0) ^ 2) := by
  rw [freeLoopIntegrand1D_def, real_sign_prod]
  simp_rw [sign_freePropagator1D_two_eq _ _ hε, real_sign_mul]
  rw [Finset.prod_mul_distrib]
  have hshift :
      (∏ m : Fin k, Real.sign (γ (m + 1) 1 - γ (m + 1) 0)) =
        ∏ m : Fin k, Real.sign (γ m 1 - γ m 0) := by
    refine Fintype.prod_bijective (fun m : Fin k ↦ m + 1) (Equiv.addRight (1 : Fin k)).bijective
      _ _ fun _ ↦ rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  have hsq :
      (∏ m : Fin k, Real.sign (γ m 1 - γ m 0) * Real.sign (γ m 1 - γ m 0)) =
        ∏ m : Fin k, Real.sign ((γ m 1 - γ m 0) ^ 2) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [sq, real_sign_mul]
  rw [hsq, ← real_sign_prod]

/-- Every closed $k$-bead free-fermion loop integrand for two fermions in one dimension is
non-negative. -/
theorem freeLoopIntegrand1D_two_nonneg {k : ℕ} [NeZero k]
    (γ : Fin k → Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ freeLoopIntegrand1D γ ε := by
  apply nonneg_of_real_sign_nonneg
  rw [sign_freeLoopIntegrand1D_two γ hε]
  exact real_sign_nonneg_of_nonneg (Finset.prod_nonneg fun m _ ↦ sq_nonneg _)

/-- Every non-vanishing closed $k$-bead free-fermion loop integrand for two fermions in one
dimension is strictly positive. -/
theorem freeLoopIntegrand1D_two_pos_of_ne_zero {k : ℕ} [NeZero k]
    (γ : Fin k → Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (hne : freeLoopIntegrand1D γ ε ≠ 0) :
    0 < freeLoopIntegrand1D γ ε :=
  lt_of_le_of_ne (freeLoopIntegrand1D_two_nonneg γ hε) hne.symm

/-- Every closed $k$-bead primitive interacting loop integrand for two fermions in one dimension
is non-negative for any potential $V$. -/
theorem primitiveLoopIntegrand1D_two_nonneg {k : ℕ} [NeZero k]
    (V : (Fin 2 → ℝ) → ℝ) (γ : Fin k → Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ primitiveLoopIntegrand1D V γ ε := by
  rw [primitiveLoopIntegrand1D_eq_exp_mul_freeLoopIntegrand1D]
  exact mul_nonneg (Finset.prod_nonneg fun m _ ↦ (Real.exp_pos _).le)
    (freeLoopIntegrand1D_two_nonneg γ hε)

end Papers.arxiv_2407_01618
