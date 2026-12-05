module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunghyun Kim, Zhichen Liu, and Richard A. Klemm,
"An advance in the arithmetic of the Lie groups as an alternative to the forms of the
Campbell-Baker-Hausdorff-Dynkin theorem", arXiv:2401.15732 (v1), https://arxiv.org/abs/2401.15732,
published in Physica Scripta vol. 99, 08219 (2024), https://doi.org/10.1088/1402-4896/ad5e11.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2401_15732.Defs
import PaperLib.Analysis.BanachAlgebra.CommutatorExponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exponential Product Theorem and Trigonometric Transformation Calculus (`arXiv:2401.15732v1`)

This module formalizes Section III ("The result") of Sunghyun Kim, Zhichen Liu, and Richard A.
Klemm, *An advance in the arithmetic of the Lie groups as an alternative to the forms of the
Campbell-Baker-Hausdorff-Dynkin theorem* (`arXiv:2401.15732v1`, *Physica Scripta* vol. 99, 08219
(2024), DOI `10.1088/1402-4896/ad5e11`): the iterated commutator derivatives (Eqs. (12)–(13)), the
convergent Hadamard Taylor commutator series (Eq. (14)) and its even/odd term reductions
(Eq. (15)), the trigonometric transformation formulas of Table I (Eq. (16) and Table I) over both
$\mathbb{R}$ and $\mathbb{C}$, Theorem 1 (Eqs. (17)–(25)) over both $\mathbb{R}$ and $\mathbb{C}$
(covering complex structure constants such as $\kappa = \mathrm{i}$ for spin operators), and
Corollary 1 (`Corollary III.1.1`, Eqs. (27)–(35)) over both $\mathbb{R}$ and $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2401_15732.hasDerivAt_expTransform`,
  `Papers.arxiv_2401_15732.deriv_expTransform`,
  `Papers.arxiv_2401_15732.deriv_expTransform_zero`,
  `Papers.arxiv_2401_15732.iteratedDeriv_expTransform`, and
  `Papers.arxiv_2401_15732.iteratedDeriv_expTransform_zero`: first and $m$-th derivatives of
  `p ↦ expTransform p Z X` over `[RCLike 𝕂]`.
* `Papers.arxiv_2401_15732.hasSum_expTransform_taylor` and
  `Papers.arxiv_2401_15732.expTransform_eq_tsum_taylor`: convergent Taylor commutator series
  $\mathrm{e}^{-p Z} X \mathrm{e}^{p Z} = \sum_{m=0}^\infty \frac{(-1)^m}{m!} p^m
  (\mathrm{ad}_Z)^m(X)$ over `[RCLike 𝕂]`, together with even/odd term reductions
  `IsCyclicLieTriple.taylorTerm_two_mul` and `IsCyclicLieTriple.taylorTerm_two_mul_add_one`.
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.expTransform_Z_X`, `expTransform_Z_Y`,
  `expTransform_X_Y`, `expTransform_X_Z`, `expTransform_Y_Z`, `expTransform_Y_X` (and their
  complex counterparts `*_complex`, alongside `expTransform_self` from `Defs.lean`): all nine
  entries of Table I over $\mathbb{R}$ and $\mathbb{C}$.
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.expTransform_Z_linearComb2`,
  `exists_exp_linearComb2_eq_conj_Z_X`, `exists_exp_linearComb2_eq_conj_Z_X_sqrt`,
  `exp_linearComb2_eq_conj_Z_X_arctan`, `exists_exp_linearComb2_eq_conj_Z_Y_sqrt`,
  `exp_linearComb2_eq_conj_Z_Y_arctan`, and their complex-scalar counterparts
  `exists_exp_linearComb2_eq_conj_Z_X_smul_complex`,
  `exists_exp_linearComb2_eq_conj_Z_X_complex`,
  `exp_linearComb2_eq_conj_Z_X_arctan_complex`: Theorem 1 and its $Y$-target variant.
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_Y_X`,
  `exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt`, `exp_linearComb3_eq_conj_Z_Y_X_arctan`, and
  their complex-scalar counterparts `exists_exp_linearComb3_eq_conj_Z_Y_X_complex`,
  `exp_linearComb3_eq_conj_Z_Y_X_arctan_complex`: Corollary 1.

## Source correspondence

* Section III, Theorem 1, lines 212–218 ->
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_X`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_X_sqrt`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.exp_linearComb2_eq_conj_Z_X_arctan`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_X_complex`.
* Section III, Eqs. (12)–(13), lines 221–226 ->
  `Papers.arxiv_2401_15732.hasDerivAt_expTransform`,
  `Papers.arxiv_2401_15732.deriv_expTransform_zero`,
  `Papers.arxiv_2401_15732.iteratedDeriv_expTransform`,
  `Papers.arxiv_2401_15732.iteratedDeriv_expTransform_zero`.
* Section III, Eqs. (14)–(15), lines 229–245 ->
  `Papers.arxiv_2401_15732.hasSum_expTransform_taylor`,
  `Papers.arxiv_2401_15732.expTransform_eq_tsum_taylor`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.taylorTerm_two_mul`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.taylorTerm_two_mul_add_one`.
* Section III, Eq. (16) and Table I, lines 244–277 ->
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.expTransform_Z_X` through
  `expTransform_Y_X`, their `*_complex` counterparts, and `expTransform_self`.
* Section III, Eqs. (18)–(23), lines 286–328 ->
  `expTransform_Z_linearComb2`, `expTransform_Z_linearComb2_of_cos_sin`,
  `expTransform_Z_linearComb2_arctan_X`, `expTransform_Z_linearComb2_pow_arctan_X`,
  `expTransform_Z_exp_linearComb2_arctan_X`.
* Section III, Eqs. (24)–(25), lines 330–337 ->
  `expTransform_Z_linearComb2_arctan_Y`, `exp_linearComb2_eq_conj_Z_Y_arctan`,
  `exists_exp_linearComb2_eq_conj_Z_Y_sqrt`.
* Section III, Corollary 1 and Eqs. (28)–(35), lines 341–380 ->
  `expTransform_Z_linearComb3_arctan_X`, `expTransform_Y_add_Z`,
  `expTransform_Y_add_Z_arctan_X`, `expTransform_Y_sqrt_X_add_Z_arctan`,
  `exists_exp_linearComb3_eq_conj_Z_Y_X`, `exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt`,
  `exp_linearComb3_eq_conj_Z_Y_X_arctan`, `exists_exp_linearComb3_eq_conj_Z_Y_X_complex`,
  `exp_linearComb3_eq_conj_Z_Y_X_arctan_complex`.

## Formalization Notes

* In Eqs. (19), (24), and (30), the inverse tangent expressions
  $p = \frac{1}{\kappa}\tan^{-1}(b/a)$, $p' = -\frac{1}{\kappa}\tan^{-1}(a/b)$, and
  $q_1 = -\frac{1}{\kappa}\tan^{-1}(c/\sqrt{a^2+b^2})$ using the principal branch
  $\tan^{-1} : \mathbb{R} \to (-\pi/2, \pi/2)$ yield the positive square root signs in Eqs. (20)
  and (32) when the denominators are strictly positive ($a > 0$, $b > 0$, and
  $\sqrt{a^2+b^2} > 0$). For arbitrary $(a, b, c) \in \mathbb{R}^3$ with $\kappa \neq 0$, using the
  full polar angle $\theta = \kappa p$ yields Theorem 1 and Corollary 1 with $q = \sqrt{a^2+b^2}$
  and $r = \sqrt{a^2+b^2+c^2}$ without sign restriction. Both forms are proved below.
-/

public section

namespace Papers.arxiv_2401_15732

/-! ### Section 1: Adjoint Conjugation Derivatives and Hadamard Taylor Series -/

section DerivativesAndTaylor

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

/-- First derivative of `t ↦ expTransform t Z X` at `p : 𝕂`:
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=p}(\mathrm{e}^{-t Z} X \mathrm{e}^{t Z}) =
-\mathrm{e}^{-p Z} [Z, X] \mathrm{e}^{p Z}$. -/
theorem hasDerivAt_expTransform (Z X : A) (p : 𝕂) :
    HasDerivAt (fun t : 𝕂 ↦ expTransform t Z X) (-expTransform p Z ⁅Z, X⁆) p := by
  have hfun : (fun t : 𝕂 ↦ expTransform t Z X) =
      fun t : 𝕂 ↦ NormedSpace.exp (t • (-Z)) * X * NormedSpace.exp (t • Z) := by
    ext t
    rw [expTransform_def, neg_smul, smul_neg]
  rw [hfun]
  have hleftX :
      HasDerivAt (fun t : 𝕂 ↦ NormedSpace.exp (t • (-Z)) * X)
        ((NormedSpace.exp (p • (-Z)) * (-Z)) * X) p :=
    (hasDerivAt_exp_smul_const (-Z) p).mul_const X
  have hright :
      HasDerivAt (fun t : 𝕂 ↦ NormedSpace.exp (t • Z))
        (Z * NormedSpace.exp (p • Z)) p :=
    hasDerivAt_exp_smul_const' Z p
  have hmul := hleftX.mul hright
  convert hmul using 1
  rw [expTransform_def, Ring.lie_def, neg_smul, smul_neg]
  simp only [mul_sub, sub_mul, mul_assoc, mul_neg, neg_mul]
  abel

/-- `deriv` form of `hasDerivAt_expTransform`. -/
theorem deriv_expTransform (Z X : A) (p : 𝕂) :
    deriv (fun t : 𝕂 ↦ expTransform t Z X) p = -expTransform p Z ⁅Z, X⁆ :=
  (hasDerivAt_expTransform Z X p).deriv

/-- Derivative of `t ↦ expTransform t Z X` at `0`:
$\frac{\mathrm{d}}{\mathrm{d}p}(\mathrm{e}^{-p Z} X \mathrm{e}^{p Z})\big|_{p=0} = -[Z, X]$. -/
theorem deriv_expTransform_zero (Z X : A) :
    deriv (fun t : 𝕂 ↦ expTransform t Z X) (0 : 𝕂) = -⁅Z, X⁆ := by
  rw [deriv_expTransform, expTransform_zero]

/-- $m$-th iterated derivative of `t ↦ expTransform t Z X` at `p : 𝕂`:
$\frac{\mathrm{d}^m}{\mathrm{d}p^m}(\mathrm{e}^{-p Z} X \mathrm{e}^{p Z}) =
(-1)^m \mathrm{e}^{-p Z} (\mathrm{ad}_Z)^m(X) \mathrm{e}^{p Z}$. -/
theorem iteratedDeriv_expTransform (Z X : A) (m : ℕ) (p : 𝕂) :
    iteratedDeriv m (fun t : 𝕂 ↦ expTransform t Z X) p =
      (-1 : 𝕂) ^ m • expTransform p Z ((fun U ↦ ⁅Z, U⁆)^[m] X) := by
  induction m generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun :
        iteratedDeriv m (fun t : 𝕂 ↦ expTransform t Z X) =
          fun t : 𝕂 ↦ (-1 : 𝕂) ^ m • expTransform t Z ((fun U ↦ ⁅Z, U⁆)^[m] X) :=
      funext ih
    rw [hfun]
    have hd :
        HasDerivAt (fun t : 𝕂 ↦ (-1 : 𝕂) ^ m • expTransform t Z ((fun U ↦ ⁅Z, U⁆)^[m] X))
          ((-1 : 𝕂) ^ m • (-expTransform p Z ⁅Z, (fun U ↦ ⁅Z, U⁆)^[m] X⁆)) p :=
      (hasDerivAt_expTransform Z ((fun U ↦ ⁅Z, U⁆)^[m] X) p).const_smul ((-1 : 𝕂) ^ m)
    rw [hd.deriv, Function.iterate_succ_apply', smul_neg, ← neg_smul, pow_succ']
    congr 1
    ring

/-- $m$-th iterated derivative of `t ↦ expTransform t Z X` evaluated at `0`:
$\frac{\mathrm{d}^m}{\mathrm{d}p^m}(\mathrm{e}^{-p Z} X \mathrm{e}^{p Z})\big|_{p=0} =
(-1)^m (\mathrm{ad}_Z)^m(X)$. -/
theorem iteratedDeriv_expTransform_zero (Z X : A) (m : ℕ) :
    iteratedDeriv m (fun t : 𝕂 ↦ expTransform t Z X) (0 : 𝕂) =
      (-1 : 𝕂) ^ m • (fun U ↦ ⁅Z, U⁆)^[m] X := by
  rw [iteratedDeriv_expTransform, expTransform_zero]

/-- Convergent Hadamard Taylor commutator series for exponential conjugation over $\mathbb{R}$ or
$\mathbb{C}$:
$\mathrm{e}^{-p Z} X \mathrm{e}^{p Z} =
\sum_{m=0}^\infty \frac{(-1)^m}{m!} p^m (\mathrm{ad}_Z)^m(X)$. -/
theorem hasSum_expTransform_taylor (Z X : A) (p : 𝕂) :
    HasSum
      (fun m : ℕ ↦
        (((-1 : 𝕂) ^ m / (m.factorial : 𝕂)) * p ^ m) • ((fun U ↦ ⁅Z, U⁆)^[m] X))
      (expTransform p Z X) := by
  have heq :
      expTransform p Z X =
        NormedSpace.exp ((-p) • TauCeti.Lie.continuousCommutator 𝕂 Z) X := by
    rw [← map_smul (TauCeti.Lie.continuousCommutator 𝕂),
      NormedSpace.exp_continuousCommutator_apply_rclike, expTransform_def, neg_smul, neg_neg]
  rw [heq]
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂)
    ((-p) • TauCeti.Lie.continuousCommutator 𝕂 Z)).mapL (ContinuousLinearMap.apply 𝕂 A X)
  refine hsum.congr_fun fun m ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, map_smul, smul_pow, smul_smul,
    continuousCommutator_pow_apply]
  congr 1
  rw [neg_eq_neg_one_mul p, mul_pow, div_eq_mul_inv]
  ring

/-- `tsum` form of the Hadamard Taylor commutator series `hasSum_expTransform_taylor`. -/
theorem expTransform_eq_tsum_taylor (Z X : A) (p : 𝕂) :
    expTransform p Z X =
      ∑' m : ℕ, (((-1 : 𝕂) ^ m / (m.factorial : 𝕂)) * p ^ m) • ((fun U ↦ ⁅Z, U⁆)^[m] X) :=
  (hasSum_expTransform_taylor Z X p).tsum_eq.symm

end DerivativesAndTaylor

section TaylorTerms

variable {𝕂 A : Type*} [RCLike 𝕂] [Ring A] [Algebra 𝕂 A] {κ : 𝕂} {X Y Z : A}

/-- Even-index term ($m = 2k$) of the Hadamard Taylor commutator series for a 3-cyclic Lie triple
reduces to the cosine series coefficient $\frac{(-1)^k (\kappa p)^{2k}}{(2k)!} X$. -/
theorem IsCyclicLieTriple.taylorTerm_two_mul
    (h : IsCyclicLieTriple κ X Y Z) (p : 𝕂) (k : ℕ) :
    (((-1 : 𝕂) ^ (2 * k) / ((2 * k).factorial : 𝕂)) * p ^ (2 * k)) •
        ((fun U ↦ ⁅Z, U⁆)^[2 * k] X) =
      (((-1 : 𝕂) ^ k * (κ * p) ^ (2 * k)) / ((2 * k).factorial : 𝕂)) • X := by
  rw [h.iteratedLie_Z_two_mul_X, smul_smul]
  congr 1
  rw [pow_mul (-1 : 𝕂), neg_one_sq, one_pow, mul_pow]
  ring

/-- Odd-index term ($m = 2k + 1$) of the Hadamard Taylor commutator series for a 3-cyclic Lie
triple reduces to the negated sine series coefficient
$-\frac{(-1)^k (\kappa p)^{2k+1}}{(2k+1)!} Y$. -/
theorem IsCyclicLieTriple.taylorTerm_two_mul_add_one
    (h : IsCyclicLieTriple κ X Y Z) (p : 𝕂) (k : ℕ) :
    (((-1 : 𝕂) ^ (2 * k + 1) / ((2 * k + 1).factorial : 𝕂)) * p ^ (2 * k + 1)) •
        ((fun U ↦ ⁅Z, U⁆)^[2 * k + 1] X) =
      -(((((-1 : 𝕂) ^ k * (κ * p) ^ (2 * k + 1)) / ((2 * k + 1).factorial : 𝕂))) • Y) := by
  rw [h.iteratedLie_Z_two_mul_add_one_X, smul_smul, ← neg_smul]
  congr 1
  rw [pow_add (-1 : 𝕂), pow_mul (-1 : 𝕂), neg_one_sq, one_pow, pow_one, mul_pow]
  ring

end TaylorTerms

/-! ### Section 2: Trigonometric Transformation Identities (Table I, Real and Complex) -/

section TrigTransformReal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {κ : ℝ} {X Y Z : A}

private lemma cos_smul_expTransform_add_sin_smul_expTransform_eq_real
    (hzx : ⁅Z, X⁆ = κ • Y) (hzy : ⁅Z, Y⁆ = -(κ • X)) (p : ℝ) :
    Real.cos (κ * p) • expTransform p Z X + Real.sin (κ * p) • expTransform p Z Y = X := by
  let F : ℝ → A := fun t ↦
    Real.cos (κ * t) • expTransform t Z X + Real.sin (κ * t) • expTransform t Z Y
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (κ * s)) (-Real.sin (κ * t) * κ) t :=
      (Real.hasDerivAt_cos (κ * t)).comp t hlin
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (κ * s)) (Real.cos (κ * t) * κ) t :=
      (Real.hasDerivAt_sin (κ * t)).comp t hlin
    have hZX : HasDerivAt (fun s : ℝ ↦ expTransform s Z X) (-(κ • expTransform t Z Y)) t := by
      simpa [hzx, expTransform_smul_right] using hasDerivAt_expTransform Z X t
    have hZY : HasDerivAt (fun s : ℝ ↦ expTransform s Z Y) (κ • expTransform t Z X) t := by
      simpa [hzy, expTransform_neg_right, expTransform_smul_right] using
        hasDerivAt_expTransform Z Y t
    have hsum := (hcos.smul hZX).add (hsin.smul hZY)
    convert hsum using 1
    simp only [smul_neg, neg_mul, neg_smul, smul_smul]
    abel
  have hconst : F p = F 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
      (fun t ↦ (hF_deriv t).deriv) p 0
  simpa [F] using hconst

private lemma expTransform_Z_pair_real (h : IsCyclicLieTriple κ X Y Z) (p : ℝ) :
    Real.cos (κ * p) • expTransform p Z X + Real.sin (κ * p) • expTransform p Z Y = X ∧
      Real.cos (κ * p) • expTransform p Z Y - Real.sin (κ * p) • expTransform p Z X = Y := by
  refine ⟨cos_smul_expTransform_add_sin_smul_expTransform_eq_real h.lie_zx h.lie_zy p, ?_⟩
  have h2 :
      Real.cos (κ * p) • expTransform p Z Y + Real.sin (κ * p) • expTransform p Z (-X) = Y := by
    refine cos_smul_expTransform_add_sin_smul_expTransform_eq_real ?_ ?_ p
    · rw [h.lie_zy, smul_neg]
    · rw [← h.lie_zx, Ring.lie_def, Ring.lie_def, mul_neg, neg_mul]
      abel
  simpa [expTransform_neg_right, smul_neg, sub_eq_add_neg] using h2

/-- Transformation of `X` by `Z`:
$\mathrm{e}^{-p Z} X \mathrm{e}^{p Z} = \cos(\kappa p) X - \sin(\kappa p) Y$. -/
theorem IsCyclicLieTriple.expTransform_Z_X (h : IsCyclicLieTriple κ X Y Z) (p : ℝ) :
    expTransform p Z X = Real.cos (κ * p) • X - Real.sin (κ * p) • Y := by
  obtain ⟨h1, h2⟩ := expTransform_Z_pair_real h p
  calc
    expTransform p Z X
      = (Real.cos (κ * p) ^ 2 + Real.sin (κ * p) ^ 2) • expTransform p Z X := by
        rw [Real.cos_sq_add_sin_sq, one_smul]
    _ = Real.cos (κ * p) •
          (Real.cos (κ * p) • expTransform p Z X + Real.sin (κ * p) • expTransform p Z Y) -
        Real.sin (κ * p) •
          (Real.cos (κ * p) • expTransform p Z Y - Real.sin (κ * p) • expTransform p Z X) := by
        simp only [smul_add, smul_sub, smul_smul, add_smul, sq]
        rw [mul_comm (Real.sin (κ * p)) (Real.cos (κ * p))]
        abel
    _ = Real.cos (κ * p) • X - Real.sin (κ * p) • Y := by
        rw [h1, h2]

/-- Transformation of `Y` by `Z`:
$\mathrm{e}^{-p Z} Y \mathrm{e}^{p Z} = \cos(\kappa p) Y + \sin(\kappa p) X$. -/
theorem IsCyclicLieTriple.expTransform_Z_Y (h : IsCyclicLieTriple κ X Y Z) (p : ℝ) :
    expTransform p Z Y = Real.cos (κ * p) • Y + Real.sin (κ * p) • X := by
  obtain ⟨h1, h2⟩ := expTransform_Z_pair_real h p
  calc
    expTransform p Z Y
      = (Real.cos (κ * p) ^ 2 + Real.sin (κ * p) ^ 2) • expTransform p Z Y := by
        rw [Real.cos_sq_add_sin_sq, one_smul]
    _ = Real.cos (κ * p) •
          (Real.cos (κ * p) • expTransform p Z Y - Real.sin (κ * p) • expTransform p Z X) +
        Real.sin (κ * p) •
          (Real.cos (κ * p) • expTransform p Z X + Real.sin (κ * p) • expTransform p Z Y) := by
        simp only [smul_add, smul_sub, smul_smul, add_smul, sq]
        rw [mul_comm (Real.sin (κ * p)) (Real.cos (κ * p))]
        abel
    _ = Real.cos (κ * p) • Y + Real.sin (κ * p) • X := by
        rw [h1, h2]

/-- Transformation of `Y` by `X`:
$\mathrm{e}^{-p X} Y \mathrm{e}^{p X} = \cos(\kappa p) Y - \sin(\kappa p) Z$. -/
theorem IsCyclicLieTriple.expTransform_X_Y (h : IsCyclicLieTriple κ X Y Z) (p : ℝ) :
    expTransform p X Y = Real.cos (κ * p) • Y - Real.sin (κ * p) • Z :=
  h.perm_yzx.expTransform_Z_X p

/-- Transformation of `Z` by `X`:
$\mathrm{e}^{-p X} Z \mathrm{e}^{p X} = \cos(\kappa p) Z + \sin(\kappa p) Y$. -/
theorem IsCyclicLieTriple.expTransform_X_Z (h : IsCyclicLieTriple κ X Y Z) (p : ℝ) :
    expTransform p X Z = Real.cos (κ * p) • Z + Real.sin (κ * p) • Y :=
  h.perm_yzx.expTransform_Z_Y p

/-- Transformation of `Z` by `Y`:
$\mathrm{e}^{-p Y} Z \mathrm{e}^{p Y} = \cos(\kappa p) Z - \sin(\kappa p) X$. -/
theorem IsCyclicLieTriple.expTransform_Y_Z (h : IsCyclicLieTriple κ X Y Z) (p : ℝ) :
    expTransform p Y Z = Real.cos (κ * p) • Z - Real.sin (κ * p) • X :=
  h.perm_zxy.expTransform_Z_X p

/-- Transformation of `X` by `Y`:
$\mathrm{e}^{-p Y} X \mathrm{e}^{p Y} = \cos(\kappa p) X + \sin(\kappa p) Z$. -/
theorem IsCyclicLieTriple.expTransform_Y_X (h : IsCyclicLieTriple κ X Y Z) (p : ℝ) :
    expTransform p Y X = Real.cos (κ * p) • X + Real.sin (κ * p) • Z :=
  h.perm_zxy.expTransform_Z_Y p

end TrigTransformReal

section TrigTransformComplex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {κ : ℂ} {X Y Z : A}

private lemma cos_smul_expTransform_add_sin_smul_expTransform_eq_complex
    (hzx : ⁅Z, X⁆ = κ • Y) (hzy : ⁅Z, Y⁆ = -(κ • X)) (p : ℂ) :
    Complex.cos (κ * p) • expTransform p Z X + Complex.sin (κ * p) • expTransform p Z Y = X := by
  let F : ℂ → A := fun t ↦
    Complex.cos (κ * t) • expTransform t Z X + Complex.sin (κ * t) • expTransform t Z Y
  have hF_deriv : ∀ t : ℂ, HasDerivAt F 0 t := by
    intro t
    have hlin : HasDerivAt (fun s : ℂ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have hcos : HasDerivAt (fun s : ℂ ↦ Complex.cos (κ * s)) (-Complex.sin (κ * t) * κ) t :=
      (Complex.hasDerivAt_cos (κ * t)).comp t hlin
    have hsin : HasDerivAt (fun s : ℂ ↦ Complex.sin (κ * s)) (Complex.cos (κ * t) * κ) t :=
      (Complex.hasDerivAt_sin (κ * t)).comp t hlin
    have hZX : HasDerivAt (fun s : ℂ ↦ expTransform s Z X) (-(κ • expTransform t Z Y)) t := by
      simpa [hzx, expTransform_smul_right] using hasDerivAt_expTransform Z X t
    have hZY : HasDerivAt (fun s : ℂ ↦ expTransform s Z Y) (κ • expTransform t Z X) t := by
      simpa [hzy, expTransform_neg_right, expTransform_smul_right] using
        hasDerivAt_expTransform Z Y t
    have hsum := (hcos.smul hZX).add (hsin.smul hZY)
    convert hsum using 1
    simp only [smul_neg, neg_mul, neg_smul, smul_smul]
    abel
  have hconst : F p = F 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
      (fun t ↦ (hF_deriv t).deriv) p 0
  simpa [F] using hconst

private lemma expTransform_Z_pair_complex (h : IsCyclicLieTriple κ X Y Z) (p : ℂ) :
    Complex.cos (κ * p) • expTransform p Z X + Complex.sin (κ * p) • expTransform p Z Y = X ∧
      Complex.cos (κ * p) • expTransform p Z Y - Complex.sin (κ * p) • expTransform p Z X = Y := by
  refine ⟨cos_smul_expTransform_add_sin_smul_expTransform_eq_complex h.lie_zx h.lie_zy p, ?_⟩
  have h2 :
      Complex.cos (κ * p) • expTransform p Z Y +
        Complex.sin (κ * p) • expTransform p Z (-X) = Y := by
    refine cos_smul_expTransform_add_sin_smul_expTransform_eq_complex ?_ ?_ p
    · rw [h.lie_zy, smul_neg]
    · rw [← h.lie_zx, Ring.lie_def, Ring.lie_def, mul_neg, neg_mul]
      abel
  simpa [expTransform_neg_right, smul_neg, sub_eq_add_neg] using h2

/-- Complex transformation of `X` by `Z` (covering e.g. $\kappa = \mathrm{i}$ for spin operators):
$\mathrm{e}^{-p Z} X \mathrm{e}^{p Z} = \cos(\kappa p) X - \sin(\kappa p) Y$. -/
theorem IsCyclicLieTriple.expTransform_Z_X_complex (h : IsCyclicLieTriple κ X Y Z) (p : ℂ) :
    expTransform p Z X = Complex.cos (κ * p) • X - Complex.sin (κ * p) • Y := by
  obtain ⟨h1, h2⟩ := expTransform_Z_pair_complex h p
  calc
    expTransform p Z X
      = (Complex.cos (κ * p) ^ 2 + Complex.sin (κ * p) ^ 2) • expTransform p Z X := by
        rw [Complex.cos_sq_add_sin_sq, one_smul]
    _ = Complex.cos (κ * p) •
          (Complex.cos (κ * p) • expTransform p Z X +
            Complex.sin (κ * p) • expTransform p Z Y) -
        Complex.sin (κ * p) •
          (Complex.cos (κ * p) • expTransform p Z Y -
            Complex.sin (κ * p) • expTransform p Z X) := by
        simp only [smul_add, smul_sub, smul_smul, add_smul, sq]
        rw [mul_comm (Complex.sin (κ * p)) (Complex.cos (κ * p))]
        abel
    _ = Complex.cos (κ * p) • X - Complex.sin (κ * p) • Y := by
        rw [h1, h2]

/-- Complex transformation of `Y` by `Z`:
$\mathrm{e}^{-p Z} Y \mathrm{e}^{p Z} = \cos(\kappa p) Y + \sin(\kappa p) X$. -/
theorem IsCyclicLieTriple.expTransform_Z_Y_complex (h : IsCyclicLieTriple κ X Y Z) (p : ℂ) :
    expTransform p Z Y = Complex.cos (κ * p) • Y + Complex.sin (κ * p) • X := by
  obtain ⟨h1, h2⟩ := expTransform_Z_pair_complex h p
  calc
    expTransform p Z Y
      = (Complex.cos (κ * p) ^ 2 + Complex.sin (κ * p) ^ 2) • expTransform p Z Y := by
        rw [Complex.cos_sq_add_sin_sq, one_smul]
    _ = Complex.cos (κ * p) •
          (Complex.cos (κ * p) • expTransform p Z Y -
            Complex.sin (κ * p) • expTransform p Z X) +
        Complex.sin (κ * p) •
          (Complex.cos (κ * p) • expTransform p Z X +
            Complex.sin (κ * p) • expTransform p Z Y) := by
        simp only [smul_add, smul_sub, smul_smul, add_smul, sq]
        rw [mul_comm (Complex.sin (κ * p)) (Complex.cos (κ * p))]
        abel
    _ = Complex.cos (κ * p) • Y + Complex.sin (κ * p) • X := by
        rw [h1, h2]

/-- Complex transformation of `Y` by `X`. -/
theorem IsCyclicLieTriple.expTransform_X_Y_complex (h : IsCyclicLieTriple κ X Y Z) (p : ℂ) :
    expTransform p X Y = Complex.cos (κ * p) • Y - Complex.sin (κ * p) • Z :=
  h.perm_yzx.expTransform_Z_X_complex p

/-- Complex transformation of `Z` by `X`. -/
theorem IsCyclicLieTriple.expTransform_X_Z_complex (h : IsCyclicLieTriple κ X Y Z) (p : ℂ) :
    expTransform p X Z = Complex.cos (κ * p) • Z + Complex.sin (κ * p) • Y :=
  h.perm_yzx.expTransform_Z_Y_complex p

/-- Complex transformation of `Z` by `Y`. -/
theorem IsCyclicLieTriple.expTransform_Y_Z_complex (h : IsCyclicLieTriple κ X Y Z) (p : ℂ) :
    expTransform p Y Z = Complex.cos (κ * p) • Z - Complex.sin (κ * p) • X :=
  h.perm_zxy.expTransform_Z_X_complex p

/-- Complex transformation of `X` by `Y`. -/
theorem IsCyclicLieTriple.expTransform_Y_X_complex (h : IsCyclicLieTriple κ X Y Z) (p : ℂ) :
    expTransform p Y X = Complex.cos (κ * p) • X + Complex.sin (κ * p) • Z :=
  h.perm_zxy.expTransform_Z_Y_complex p

end TrigTransformComplex

/-! ### Section 3: Polar-Angle Lemmas and Two-Operator Product Theorem (Real and Complex) -/

section PolarAngleLemmas

/-- Cosine identity for `arctan (b / a)` when `a > 0`:
$\cos(\arctan(b / a)) = a / \sqrt{a^2 + b^2}$. -/
theorem cos_arctan_div_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.cos (Real.arctan (b / a)) = a / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 ha.ne')]
  rw [Real.cos_arctan, hsq, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le, one_div_div]

/-- Sine identity for `arctan (b / a)` when `a > 0`:
$\sin(\arctan(b / a)) = b / \sqrt{a^2 + b^2}$. -/
theorem sin_arctan_div_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.sin (Real.arctan (b / a)) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 ha.ne')]
  rw [Real.sin_arctan, hsq, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le,
    div_div_div_cancel_right₀ ha.ne']

/-- Reduction $a \cos(\arctan(b / a)) + b \sin(\arctan(b / a)) = \sqrt{a^2 + b^2}$ for `a > 0`. -/
theorem mul_cos_arctan_add_mul_sin_arctan_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a * Real.cos (Real.arctan (b / a)) + b * Real.sin (Real.arctan (b / a)) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [cos_arctan_div_of_pos ha b, sin_arctan_div_of_pos ha b]
  calc
    a * (a / Real.sqrt (a ^ 2 + b ^ 2)) + b * (b / Real.sqrt (a ^ 2 + b ^ 2))
      = (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) := by ring
    _ = Real.sqrt (a ^ 2 + b ^ 2) ^ 2 / Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [Real.sq_sqrt hpos.le]
    _ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [sq, mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hpos)]

/-- Cancellation $-a \sin(\arctan(b / a)) + b \cos(\arctan(b / a)) = 0$ for `a > 0`. -/
theorem neg_mul_sin_arctan_add_mul_cos_arctan_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    -a * Real.sin (Real.arctan (b / a)) + b * Real.cos (Real.arctan (b / a)) = 0 := by
  rw [cos_arctan_div_of_pos ha b, sin_arctan_div_of_pos ha b]
  ring

/-- Existence of a polar angle $\theta \in \mathbb{R}$ with
$\cos\theta = a / \sqrt{a^2 + b^2}$ and $\sin\theta = b / \sqrt{a^2 + b^2}$ whenever
$a^2 + b^2 \neq 0$. -/
theorem exists_angle_cos_sin_div_sqrt {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ∃ θ : ℝ,
      Real.cos θ = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
        Real.sin θ = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · exact ⟨Real.arctan (b / a), cos_arctan_div_of_pos ha b, sin_arctan_div_of_pos ha b⟩
  · have hb : b ≠ 0 := by
      intro hb0
      exact hab (by simp [hb0])
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · refine ⟨-(Real.pi / 2), by simp, ?_⟩
      have hnb : 0 < -b := neg_pos.mpr hb_neg
      have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + b ^ 2) = -b := by
        have : (0 : ℝ) ^ 2 + b ^ 2 = (-b) ^ 2 := by ring
        rw [this, Real.sqrt_sq hnb.le]
      rw [Real.sin_neg, Real.sin_pi_div_two, hsqrt, div_neg, div_self hb]
    · refine ⟨Real.pi / 2, by simp, ?_⟩
      have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + b ^ 2) = b := by
        have : (0 : ℝ) ^ 2 + b ^ 2 = b ^ 2 := by ring
        rw [this, Real.sqrt_sq hb_pos.le]
      rw [Real.sin_pi_div_two, hsqrt, div_self hb]
  · have hna : 0 < -a := neg_pos.mpr ha
    refine ⟨Real.arctan ((-b) / (-a)) + Real.pi, ?_, ?_⟩
    · rw [Real.cos_add_pi, cos_arctan_div_of_pos hna (-b), neg_sq, neg_sq, neg_div, neg_neg]
    · rw [Real.sin_add_pi, sin_arctan_div_of_pos hna (-b), neg_sq, neg_sq, neg_div, neg_neg]

/-- Unrestricted polar reduction: for any $a, b \in \mathbb{R}$, there exists
$\theta \in \mathbb{R}$ with $a \cos\theta + b \sin\theta = \sqrt{a^2 + b^2}$ and
$-a \sin\theta + b \cos\theta = 0$. -/
theorem exists_angle_cos_sin_eq_sqrt (a b : ℝ) :
    ∃ θ : ℝ,
      a * Real.cos θ + b * Real.sin θ = Real.sqrt (a ^ 2 + b ^ 2) ∧
        -a * Real.sin θ + b * Real.cos θ = 0 := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    refine ⟨0, ?_, ?_⟩ <;> simp [ha, hb]
  · obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_div_sqrt hab
    have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    refine ⟨θ, ?_, ?_⟩
    · rw [hcos, hsin]
      calc
        a * (a / Real.sqrt (a ^ 2 + b ^ 2)) + b * (b / Real.sqrt (a ^ 2 + b ^ 2))
          = (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) := by ring
        _ = Real.sqrt (a ^ 2 + b ^ 2) ^ 2 / Real.sqrt (a ^ 2 + b ^ 2) := by
          rw [Real.sq_sqrt hpos.le]
        _ = Real.sqrt (a ^ 2 + b ^ 2) := by
          rw [sq, mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hpos)]
    · rw [hcos, hsin]
      ring

end PolarAngleLemmas

section Theorem1Real

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {κ : ℝ} {X Y Z : A}

/-- Transformation of $a X + b Y$ by $Z$:
$\mathrm{e}^{-p Z} (a X + b Y) \mathrm{e}^{p Z} =
(a \cos(\kappa p) + b \sin(\kappa p)) X + (-a \sin(\kappa p) + b \cos(\kappa p)) Y$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb2
    (h : IsCyclicLieTriple κ X Y Z) (a b p : ℝ) :
    expTransform p Z (linearComb2 a b X Y) =
      (a * Real.cos (κ * p) + b * Real.sin (κ * p)) • X +
        (-a * Real.sin (κ * p) + b * Real.cos (κ * p)) • Y := by
  rw [linearComb2_def, expTransform_add_right, expTransform_smul_right, expTransform_smul_right,
    h.expTransform_Z_X, h.expTransform_Z_Y]
  simp only [smul_sub, smul_add, smul_smul, add_smul, neg_mul, neg_smul]
  abel

/-- Reduction of `expTransform p Z (a X + b Y)` to $\sqrt{a^2 + b^2} X$ from polar angle
equations. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb2_of_cos_sin
    (h : IsCyclicLieTriple κ X Y Z) {a b p : ℝ}
    (hcos : a * Real.cos (κ * p) + b * Real.sin (κ * p) = Real.sqrt (a ^ 2 + b ^ 2))
    (hsin : -a * Real.sin (κ * p) + b * Real.cos (κ * p) = 0) :
    expTransform p Z (linearComb2 a b X Y) = Real.sqrt (a ^ 2 + b ^ 2) • X := by
  rw [h.expTransform_Z_linearComb2, hcos, hsin, zero_smul, add_zero]

/-- Explicit `arctan` transformation of $a X + b Y$ to $\sqrt{a^2 + b^2} X$ for $\kappa \neq 0$
and $a > 0$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb2_arctan_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    expTransform (κ⁻¹ * Real.arctan (b / a)) Z (linearComb2 a b X Y) =
      Real.sqrt (a ^ 2 + b ^ 2) • X := by
  apply h.expTransform_Z_linearComb2_of_cos_sin
  · rw [mul_inv_cancel_left₀ hκ]
    exact mul_cos_arctan_add_mul_sin_arctan_of_pos ha b
  · rw [mul_inv_cancel_left₀ hκ]
    exact neg_mul_sin_arctan_add_mul_cos_arctan_of_pos ha b

/-- Power transformation $\mathrm{e}^{-p Z} (a X + b Y)^m \mathrm{e}^{p Z} =
(\sqrt{a^2 + b^2} X)^m$ for $p = \kappa^{-1}\arctan(b / a)$ when $\kappa \neq 0$ and $a > 0$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb2_pow_arctan_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b : ℝ) (m : ℕ) :
    expTransform (κ⁻¹ * Real.arctan (b / a)) Z (linearComb2 a b X Y ^ m) =
      (Real.sqrt (a ^ 2 + b ^ 2) • X) ^ m := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [expTransform_pow_right, h.expTransform_Z_linearComb2_arctan_X hκ ha b]

/-- Exponential transformation $\mathrm{e}^{-p Z} \mathrm{e}^{a X + b Y} \mathrm{e}^{p Z} =
\mathrm{e}^{\sqrt{a^2 + b^2} X}$ for $p = \kappa^{-1}\arctan(b / a)$ when $\kappa \neq 0$ and
$a > 0$. -/
theorem IsCyclicLieTriple.expTransform_Z_exp_linearComb2_arctan_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    expTransform (κ⁻¹ * Real.arctan (b / a)) Z (NormedSpace.exp (linearComb2 a b X Y)) =
      NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2) • X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [expTransform_exp_right, h.expTransform_Z_linearComb2_arctan_X hκ ha b]

/-- Real two-operator exponential product theorem with explicit norm $q = \sqrt{a^2 + b^2}$:
for any 3-cyclic Lie triple $(X, Y, Z)$ with $\kappa \neq 0$ and any $a, b \in \mathbb{R}$, there
exists $p \in \mathbb{R}$ with
$\mathrm{e}^{a X + b Y} = \mathrm{e}^{p Z}\mathrm{e}^{\sqrt{a^2+b^2} X}\mathrm{e}^{-p Z}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_X_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) :
    ∃ p : ℝ,
      NormedSpace.exp (linearComb2 a b X Y) =
        NormedSpace.exp (p • Z) * NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2) • X) *
          NormedSpace.exp ((-p) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_eq_sqrt a b
  refine ⟨κ⁻¹ * θ, exp_eq_conj_of_expTransform_eq ?_⟩
  apply h.expTransform_Z_linearComb2_of_cos_sin
  · simpa [mul_inv_cancel_left₀ hκ] using hcos
  · simpa [mul_inv_cancel_left₀ hκ] using hsin

/-- Real two-operator exponential product theorem: for any 3-cyclic Lie triple $(X, Y, Z)$ with
$\kappa \neq 0$ and any $a, b \in \mathbb{R}$, there exist $p, q \in \mathbb{R}$ with
$\mathrm{e}^{a X + b Y} = \mathrm{e}^{p Z}\mathrm{e}^{q X}\mathrm{e}^{-p Z}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) :
    ∃ p q : ℝ,
      NormedSpace.exp (linearComb2 a b X Y) =
        NormedSpace.exp (p • Z) * NormedSpace.exp (q • X) * NormedSpace.exp ((-p) • Z) := by
  obtain ⟨p, hp⟩ := h.exists_exp_linearComb2_eq_conj_Z_X_sqrt hκ a b
  exact ⟨p, Real.sqrt (a ^ 2 + b ^ 2), hp⟩

/-- Closed-form `arctan` factorization of $\mathrm{e}^{a X + b Y}$ via $Z$ and $X$ when
$\kappa \neq 0$ and $a > 0$. -/
theorem IsCyclicLieTriple.exp_linearComb2_eq_conj_Z_X_arctan
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    NormedSpace.exp (linearComb2 a b X Y) =
      NormedSpace.exp ((κ⁻¹ * Real.arctan (b / a)) • Z) *
        NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2) • X) *
        NormedSpace.exp ((-(κ⁻¹ * Real.arctan (b / a))) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact exp_eq_conj_of_expTransform_eq (h.expTransform_Z_linearComb2_arctan_X hκ ha b)

/-- Explicit `arctan` transformation of $a X + b Y$ to $\sqrt{a^2 + b^2} Y$ for $\kappa \neq 0$
and $b > 0$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb2_arctan_Y
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    expTransform (-κ⁻¹ * Real.arctan (a / b)) Z (linearComb2 a b X Y) =
      Real.sqrt (a ^ 2 + b ^ 2) • Y := by
  rw [h.expTransform_Z_linearComb2]
  have hangle : κ * (-κ⁻¹ * Real.arctan (a / b)) = -Real.arctan (a / b) := by
    rw [neg_mul, mul_neg, mul_inv_cancel_left₀ hκ]
  rw [hangle, Real.cos_neg, Real.sin_neg]
  have hX : a * Real.cos (Real.arctan (a / b)) + b * -Real.sin (Real.arctan (a / b)) = 0 := by
    have h0 := neg_mul_sin_arctan_add_mul_cos_arctan_of_pos hb a
    linarith
  have hY :
      -a * -Real.sin (Real.arctan (a / b)) + b * Real.cos (Real.arctan (a / b)) =
        Real.sqrt (a ^ 2 + b ^ 2) := by
    have h1 := mul_cos_arctan_add_mul_sin_arctan_of_pos hb a
    rw [add_comm (b ^ 2) (a ^ 2)] at h1
    linarith
  rw [hX, hY, zero_smul, zero_add]

/-- Closed-form `arctan` factorization of $\mathrm{e}^{a X + b Y}$ via $Z$ and $Y$ when
$\kappa \neq 0$ and $b > 0$. -/
theorem IsCyclicLieTriple.exp_linearComb2_eq_conj_Z_Y_arctan
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    NormedSpace.exp (linearComb2 a b X Y) =
      NormedSpace.exp ((-κ⁻¹ * Real.arctan (a / b)) • Z) *
        NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2) • Y) *
        NormedSpace.exp ((-(-κ⁻¹ * Real.arctan (a / b))) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact exp_eq_conj_of_expTransform_eq (h.expTransform_Z_linearComb2_arctan_Y hκ a hb)

/-- Unrestricted existential $Y$-conjugation form of $\mathrm{e}^{a X + b Y}$ for $\kappa \neq 0$
and arbitrary $a, b \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_Y_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) :
    ∃ p' : ℝ,
      NormedSpace.exp (linearComb2 a b X Y) =
        NormedSpace.exp (p' • Z) * NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2) • Y) *
          NormedSpace.exp ((-p') • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_eq_sqrt b a
  refine ⟨-(κ⁻¹ * θ), exp_eq_conj_of_expTransform_eq ?_⟩
  rw [h.expTransform_Z_linearComb2, mul_neg, mul_inv_cancel_left₀ hκ, Real.cos_neg, Real.sin_neg]
  have hX : a * Real.cos θ + b * -Real.sin θ = 0 := by linarith
  have hY : -a * -Real.sin θ + b * Real.cos θ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [add_comm (b ^ 2) (a ^ 2)] at hcos
    linarith
  rw [hX, hY, zero_smul, zero_add]

end Theorem1Real

section Theorem1Complex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {κ : ℂ} {X Y Z : A}

/-- Complex transformation of $a X + b Y$ by $Z$ for arbitrary complex $a, b, p \in \mathbb{C}$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb2_complex
    (h : IsCyclicLieTriple κ X Y Z) (a b p : ℂ) :
    expTransform p Z (linearComb2 a b X Y) =
      (a * Complex.cos (κ * p) + b * Complex.sin (κ * p)) • X +
        (-a * Complex.sin (κ * p) + b * Complex.cos (κ * p)) • Y := by
  rw [linearComb2_def, expTransform_add_right, expTransform_smul_right, expTransform_smul_right,
    h.expTransform_Z_X_complex, h.expTransform_Z_Y_complex]
  simp only [smul_sub, smul_add, smul_smul, add_smul, neg_mul, neg_smul]
  abel

/-- Complex reduction of `expTransform (κ⁻¹ * θ) Z (α a X + α b Y)` to
$\alpha \sqrt{a^2 + b^2} X$ for any $\kappa \neq 0$, $\alpha \in \mathbb{C}$, and
$a, b \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb2_smul_complex_of_cos_sin
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (α : ℂ) {a b θ : ℝ}
    (hcos : a * Real.cos θ + b * Real.sin θ = Real.sqrt (a ^ 2 + b ^ 2))
    (hsin : -a * Real.sin θ + b * Real.cos θ = 0) :
    expTransform (κ⁻¹ * (θ : ℂ)) Z (linearComb2 (α * (a : ℂ)) (α * (b : ℂ)) X Y) =
      (α * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)) • X := by
  rw [h.expTransform_Z_linearComb2_complex, mul_inv_cancel_left₀ hκ]
  have h1 :
      α * (a : ℂ) * Complex.cos (θ : ℂ) + α * (b : ℂ) * Complex.sin (θ : ℂ) =
        α * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) := by
    have hcosC : ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) = (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) :=
      congrArg Complex.ofReal hcos
    push_cast at hcosC
    linear_combination α * hcosC
  have h2 :
      -(α * (a : ℂ)) * Complex.sin (θ : ℂ) + α * (b : ℂ) * Complex.cos (θ : ℂ) = 0 := by
    have hsinC : ((-a * Real.sin θ + b * Real.cos θ : ℝ) : ℂ) = (0 : ℂ) := by
      simpa using congrArg Complex.ofReal hsin
    push_cast at hsinC
    linear_combination α * hsinC
  rw [h1, h2, zero_smul, add_zero]

/-- Complex two-operator product theorem with a common complex prefactor $\alpha \in \mathbb{C}$
(covering both real coefficients $\alpha = 1$ and purely imaginary quantum evolution factors
$\alpha = -\mathrm{i}$ for complex structure constants such as $\kappa = \mathrm{i}$). -/
theorem IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_X_smul_complex
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (α : ℂ) (a b : ℝ) :
    ∃ p : ℂ,
      NormedSpace.exp (linearComb2 (α * (a : ℂ)) (α * (b : ℂ)) X Y) =
        NormedSpace.exp (p • Z) *
          NormedSpace.exp ((α * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)) • X) *
          NormedSpace.exp ((-p) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_eq_sqrt a b
  exact ⟨κ⁻¹ * (θ : ℂ), exp_eq_conj_of_expTransform_eq
    (h.expTransform_Z_linearComb2_smul_complex_of_cos_sin hκ α hcos hsin)⟩

/-- Complex two-operator product theorem for any complex structure constant $\kappa \neq 0$ and
real coefficients $a, b \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb2_eq_conj_Z_X_complex
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) :
    ∃ p : ℂ,
      NormedSpace.exp (linearComb2 (a : ℂ) (b : ℂ) X Y) =
        NormedSpace.exp (p • Z) *
          NormedSpace.exp ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) • X) *
          NormedSpace.exp ((-p) • Z) := by
  simpa using h.exists_exp_linearComb2_eq_conj_Z_X_smul_complex hκ 1 a b

/-- Closed-form complex `arctan` factorization of $\mathrm{e}^{a X + b Y}$ for $\kappa \neq 0$
in $\mathbb{C}$, $a > 0$, and $b \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.exp_linearComb2_eq_conj_Z_X_arctan_complex
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    NormedSpace.exp (linearComb2 (a : ℂ) (b : ℂ) X Y) =
      NormedSpace.exp ((κ⁻¹ * (Real.arctan (b / a) : ℂ)) • Z) *
        NormedSpace.exp ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) • X) *
        NormedSpace.exp ((-(κ⁻¹ * (Real.arctan (b / a) : ℂ))) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have htr := h.expTransform_Z_linearComb2_smul_complex_of_cos_sin hκ 1
    (mul_cos_arctan_add_mul_sin_arctan_of_pos ha b)
    (neg_mul_sin_arctan_add_mul_cos_arctan_of_pos ha b)
  simpa using exp_eq_conj_of_expTransform_eq htr

end Theorem1Complex

/-! ### Section 4: Three-Operator Product Corollary (Real and Complex) -/

section Corollary1Real

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {κ : ℝ} {X Y Z : A}

/-- First conjugation step on $V = a X + b Y + c Z$: transforming by $Z$ with
$p_1 = \kappa^{-1}\arctan(b / a)$ yields $\sqrt{a^2 + b^2} X + c Z$ when $\kappa \neq 0$ and
$a > 0$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb3_arctan_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    expTransform (κ⁻¹ * Real.arctan (b / a)) Z (linearComb3 a b c X Y Z) =
      Real.sqrt (a ^ 2 + b ^ 2) • X + c • Z := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [linearComb3_eq_linearComb2_add, expTransform_add_right,
    h.expTransform_Z_linearComb2_arctan_X hκ ha b, expTransform_smul_right, expTransform_self]

/-- Transformation of $u X + c Z$ by $Y$:
$\mathrm{e}^{-q_1 Y}(u X + c Z)\mathrm{e}^{q_1 Y} =
(u \cos(\kappa q_1) - c \sin(\kappa q_1)) X + (u \sin(\kappa q_1) + c \cos(\kappa q_1)) Z$. -/
theorem IsCyclicLieTriple.expTransform_Y_add_Z
    (h : IsCyclicLieTriple κ X Y Z) (u c q₁ : ℝ) :
    expTransform q₁ Y (u • X + c • Z) =
      (u * Real.cos (κ * q₁) - c * Real.sin (κ * q₁)) • X +
        (u * Real.sin (κ * q₁) + c * Real.cos (κ * q₁)) • Z := by
  rw [expTransform_add_right, expTransform_smul_right, expTransform_smul_right,
    h.expTransform_Y_X, h.expTransform_Y_Z]
  simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
  abel

/-- Explicit `arctan` transformation of $u X + c Z$ by $Y$ with $q_1 = -\kappa^{-1}\arctan(c / u)$
yielding $\sqrt{u^2 + c^2} X$ when $\kappa \neq 0$ and $u > 0$. -/
theorem IsCyclicLieTriple.expTransform_Y_add_Z_arctan_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    expTransform (-κ⁻¹ * Real.arctan (c / u)) Y (u • X + c • Z) =
      Real.sqrt (u ^ 2 + c ^ 2) • X := by
  rw [h.expTransform_Y_add_Z]
  have hangle : κ * (-κ⁻¹ * Real.arctan (c / u)) = -Real.arctan (c / u) := by
    rw [neg_mul, mul_neg, mul_inv_cancel_left₀ hκ]
  rw [hangle, Real.cos_neg, Real.sin_neg]
  have hX :
      u * Real.cos (Real.arctan (c / u)) - c * -Real.sin (Real.arctan (c / u)) =
        Real.sqrt (u ^ 2 + c ^ 2) := by
    have h1 := mul_cos_arctan_add_mul_sin_arctan_of_pos hu c
    linarith
  have hZ :
      u * -Real.sin (Real.arctan (c / u)) + c * Real.cos (Real.arctan (c / u)) = 0 := by
    have h0 := neg_mul_sin_arctan_add_mul_cos_arctan_of_pos hu c
    linarith
  rw [hX, hZ, zero_smul, add_zero]

/-- Second conjugation step on $\sqrt{a^2 + b^2} X + c Z$ yielding $\sqrt{a^2 + b^2 + c^2} X$
when $\kappa \neq 0$ and $\sqrt{a^2 + b^2} > 0$. -/
theorem IsCyclicLieTriple.expTransform_Y_sqrt_X_add_Z_arctan
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a b : ℝ}
    (hab : 0 < Real.sqrt (a ^ 2 + b ^ 2)) (c : ℝ) :
    expTransform (-κ⁻¹ * Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2))) Y
        (Real.sqrt (a ^ 2 + b ^ 2) • X + c • Z) =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) • X := by
  rw [h.expTransform_Y_add_Z_arctan_X hκ hab c, Real.sq_sqrt (by positivity)]

/-- Real three-operator exponential product corollary with explicit norm
$r = \sqrt{a^2 + b^2 + c^2}$ for any 3-cyclic Lie triple with $\kappa \neq 0$ and arbitrary
$a, b, c \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₁ q₁ : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₁ • Z) * NormedSpace.exp (q₁ • Y) *
          NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) • X) *
          NormedSpace.exp ((-q₁) • Y) * NormedSpace.exp ((-p₁) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨θ₁, hcos₁, hsin₁⟩ := exists_angle_cos_sin_eq_sqrt a b
  obtain ⟨θ₂, hcos₂, hsin₂⟩ := exists_angle_cos_sin_eq_sqrt (Real.sqrt (a ^ 2 + b ^ 2)) c
  refine ⟨κ⁻¹ * θ₁, -(κ⁻¹ * θ₂), exp_eq_double_conj_of_expTransform_eq ?_⟩
  have hstep1 :
      expTransform (κ⁻¹ * θ₁) Z (linearComb3 a b c X Y Z) =
        Real.sqrt (a ^ 2 + b ^ 2) • X + c • Z := by
    rw [linearComb3_eq_linearComb2_add, expTransform_add_right, expTransform_smul_right,
      expTransform_self]
    congr 1
    apply h.expTransform_Z_linearComb2_of_cos_sin
    · simpa [mul_inv_cancel_left₀ hκ] using hcos₁
    · simpa [mul_inv_cancel_left₀ hκ] using hsin₁
  rw [hstep1, h.expTransform_Y_add_Z, mul_neg, mul_inv_cancel_left₀ hκ, Real.cos_neg,
    Real.sin_neg]
  have hX :
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos θ₂ - c * -Real.sin θ₂ =
        Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [Real.sq_sqrt (by positivity)] at hcos₂
    linarith
  have hZ : Real.sqrt (a ^ 2 + b ^ 2) * -Real.sin θ₂ + c * Real.cos θ₂ = 0 := by linarith
  rw [hX, hZ, zero_smul, add_zero]

/-- Real three-operator exponential product corollary: for any 3-cyclic Lie triple with
$\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_1, q_1, r \in \mathbb{R}$ with
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_1 Z}\mathrm{e}^{q_1 Y}\mathrm{e}^{r X}\mathrm{e}^{-q_1 Y}\mathrm{e}^{-p_1 Z}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_Y_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₁ q₁ r : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₁ • Z) * NormedSpace.exp (q₁ • Y) * NormedSpace.exp (r • X) *
          NormedSpace.exp ((-q₁) • Y) * NormedSpace.exp ((-p₁) • Z) := by
  obtain ⟨p₁, q₁, hpq⟩ := h.exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt hκ a b c
  exact ⟨p₁, q₁, Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2), hpq⟩

/-- Closed-form `arctan` three-operator factorization for $\kappa \neq 0$, $a > 0$, and
$b, c \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_eq_conj_Z_Y_X_arctan
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp ((κ⁻¹ * Real.arctan (b / a)) • Z) *
        NormedSpace.exp ((-κ⁻¹ * Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2))) • Y) *
        NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) • X) *
        NormedSpace.exp ((-(-κ⁻¹ * Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2)))) • Y) *
        NormedSpace.exp ((-(κ⁻¹ * Real.arctan (b / a))) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  apply exp_eq_double_conj_of_expTransform_eq
  rw [h.expTransform_Z_linearComb3_arctan_X hκ ha b c]
  exact h.expTransform_Y_sqrt_X_add_Z_arctan hκ (Real.sqrt_pos.mpr (by positivity)) c

end Corollary1Real

section Corollary1Complex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {κ : ℂ} {X Y Z : A}

/-- Complex three-operator exponential product corollary for any complex structure constant
$\kappa \neq 0$ (such as $\kappa = \mathrm{i}$) and arbitrary real coefficients
$a, b, c \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_Y_X_complex
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₁ q₁ : ℂ,
      NormedSpace.exp (linearComb3 (a : ℂ) (b : ℂ) (c : ℂ) X Y Z) =
        NormedSpace.exp (p₁ • Z) * NormedSpace.exp (q₁ • Y) *
          NormedSpace.exp ((Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) : ℂ) • X) *
          NormedSpace.exp ((-q₁) • Y) * NormedSpace.exp ((-p₁) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨θ₁, hcos₁, hsin₁⟩ := exists_angle_cos_sin_eq_sqrt a b
  obtain ⟨θ₂, hcos₂, hsin₂⟩ := exists_angle_cos_sin_eq_sqrt (Real.sqrt (a ^ 2 + b ^ 2)) c
  refine ⟨κ⁻¹ * (θ₁ : ℂ), -(κ⁻¹ * (θ₂ : ℂ)), exp_eq_double_conj_of_expTransform_eq ?_⟩
  have hstep1 :
      expTransform (κ⁻¹ * (θ₁ : ℂ)) Z (linearComb3 (a : ℂ) (b : ℂ) (c : ℂ) X Y Z) =
        (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) • X + (c : ℂ) • Z := by
    rw [linearComb3_eq_linearComb2_add, expTransform_add_right, expTransform_smul_right,
      expTransform_self]
    congr 1
    simpa using h.expTransform_Z_linearComb2_smul_complex_of_cos_sin hκ 1 hcos₁ hsin₁
  rw [hstep1, expTransform_add_right, expTransform_smul_right, expTransform_smul_right,
    h.expTransform_Y_X_complex, h.expTransform_Y_Z_complex, mul_neg, mul_inv_cancel_left₀ hκ,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsum :
      (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) •
          ((Real.cos θ₂ : ℂ) • X + (-(Real.sin θ₂ : ℂ)) • Z) +
        (c : ℂ) • ((Real.cos θ₂ : ℂ) • Z - (-(Real.sin θ₂ : ℂ)) • X) =
      ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.cos θ₂ : ℂ) +
          (c : ℂ) * (Real.sin θ₂ : ℂ)) • X +
        (-((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.sin θ₂ : ℂ)) +
          (c : ℂ) * (Real.cos θ₂ : ℂ)) • Z := by
    simp only [smul_add, smul_sub, smul_neg, smul_smul, add_smul, neg_smul]
    abel
  rw [hsum]
  have hX :
      (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.cos θ₂ : ℂ) + (c : ℂ) * (Real.sin θ₂ : ℂ) =
        (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) : ℂ) := by
    have hcosC := congrArg Complex.ofReal hcos₂
    rw [Real.sq_sqrt (by positivity)] at hcosC
    simpa using hcosC
  have hZ :
      -((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.sin θ₂ : ℂ)) + (c : ℂ) * (Real.cos θ₂ : ℂ) =
        0 := by
    have hsinC := congrArg Complex.ofReal hsin₂
    simpa [neg_mul] using hsinC
  rw [hX, hZ, zero_smul, add_zero]

/-- Closed-form complex `arctan` three-operator factorization for $\kappa \neq 0$ in $\mathbb{C}$,
$a > 0$, and $b, c \in \mathbb{R}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_eq_conj_Z_Y_X_arctan_complex
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    NormedSpace.exp (linearComb3 (a : ℂ) (b : ℂ) (c : ℂ) X Y Z) =
      NormedSpace.exp ((κ⁻¹ * (Real.arctan (b / a) : ℂ)) • Z) *
        NormedSpace.exp ((-κ⁻¹ * (Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2)) : ℂ)) • Y) *
        NormedSpace.exp ((Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) : ℂ) • X) *
        NormedSpace.exp ((-(-κ⁻¹ * (Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2)) : ℂ))) • Y) *
        NormedSpace.exp ((-(κ⁻¹ * (Real.arctan (b / a) : ℂ))) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hab : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  apply exp_eq_double_conj_of_expTransform_eq
  have hstep1 :
      expTransform (κ⁻¹ * (Real.arctan (b / a) : ℂ)) Z
          (linearComb3 (a : ℂ) (b : ℂ) (c : ℂ) X Y Z) =
        (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) • X + (c : ℂ) • Z := by
    rw [linearComb3_eq_linearComb2_add, expTransform_add_right, expTransform_smul_right,
      expTransform_self]
    congr 1
    simpa using h.expTransform_Z_linearComb2_smul_complex_of_cos_sin hκ 1
      (mul_cos_arctan_add_mul_sin_arctan_of_pos ha b)
      (neg_mul_sin_arctan_add_mul_cos_arctan_of_pos ha b)
  rw [hstep1, expTransform_add_right, expTransform_smul_right, expTransform_smul_right,
    h.expTransform_Y_X_complex, h.expTransform_Y_Z_complex]
  have hangle :
      κ * (-κ⁻¹ * (Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2)) : ℂ)) =
        -(Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2)) : ℂ) := by
    rw [neg_mul, mul_neg, mul_inv_cancel_left₀ hκ]
  rw [hangle, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set θ := Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2))
  have hsum :
      (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) •
          ((Real.cos θ : ℂ) • X + (-(Real.sin θ : ℂ)) • Z) +
        (c : ℂ) • ((Real.cos θ : ℂ) • Z - (-(Real.sin θ : ℂ)) • X) =
      ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.cos θ : ℂ) +
          (c : ℂ) * (Real.sin θ : ℂ)) • X +
        (-((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.sin θ : ℂ)) +
          (c : ℂ) * (Real.cos θ : ℂ)) • Z := by
    simp only [smul_add, smul_sub, smul_neg, smul_smul, add_smul, neg_smul]
    abel
  rw [hsum]
  have hX :
      (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.cos θ : ℂ) + (c : ℂ) * (Real.sin θ : ℂ) =
        (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) : ℂ) := by
    have h1 := congrArg Complex.ofReal (mul_cos_arctan_add_mul_sin_arctan_of_pos hab c)
    rw [Real.sq_sqrt (by positivity)] at h1
    simpa [θ] using h1
  have hZ :
      -((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * (Real.sin θ : ℂ)) + (c : ℂ) * (Real.cos θ : ℂ) =
        0 := by
    have h0 := congrArg Complex.ofReal (neg_mul_sin_arctan_add_mul_cos_arctan_of_pos hab c)
    simpa [θ, neg_mul] using h0
  rw [hX, hZ, zero_smul, add_zero]

end Corollary1Complex

end Papers.arxiv_2401_15732
