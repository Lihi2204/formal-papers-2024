module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Representation of Linear
   Waves in Inhomogeneous Media", arXiv:2410.13197 (v1), https://arxiv.org/abs/2410.13197v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13197/README.md.
-/

public import Papers.arxiv_2410_13197.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elements of the Laplace Cascade Method

Formalization of Section 2 ("Elements of Laplace cascade method") and Euler's wave-speed exponent
sequence from Section 1 of O. V. Kaptsov, *Representation of Linear Waves in Inhomogeneous Media*
(`arXiv:2410.13197v1`).

## Main declarations

* `principalSymbol_eq_mul_iff`, `strictHyperbolic_discriminant_eq`,
  `strictHyperbolic_discriminant_pos_iff`: symbol factorization and strict hyperbolicity.
* `charDeriv_charDeriv`, `charCoeffS1`, `charCoeffQ1`, `charCoeffS2`, `charCoeffQ2`,
  `hyperbolicOp_eq_charForm1`, `hyperbolicOp_eq_charForm2`, `charForm_coeffs_unique`:
  characteristic forms of `\label{utt}` and uniqueness of their coefficients.
* `shiftedCharDeriv_comp_sub_laplaceInvariant`, `hyperbolicOp_eq_factorized1`,
  `hyperbolicOp_eq_factorized2`: Darboux–Laplace factorizations `\label{D1D2}`, `\label{D_2D_1}`.
* `isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_left`,
  `isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_right`, `isHyperbolicSolutionOn_add`,
  `isHyperbolicSolutionOn_add_of_intermediate_integrals`, `deriv_along_characteristic_eq`,
  `charDeriv_div_eq_zero`, `shiftedCharDeriv_mul_comp_eq_zero`,
  `euler_char_label_swap_counterexample`, `isHyperbolicSolutionOn_rankZeroAnsatz`: intermediate
  integrals, characteristic ODEs, and rank-0 solutions.
* `laplaceTransformStep`, `laplaceCascade_forward`, `laplaceCascade_converse`,
  `laplaceIterStep`, `rankNCascadeAnsatz`, `laplaceIterStep_rankN_representation`,
  `isHyperbolicSolutionOn_laplaceIterStep`: Darboux–Laplace cascade steps and finite-rank
  cascade representation.
* `waveOp_eq_charForm1`, `waveOp_eq_charForm2`, `wave_laplaceInvariant_left`,
  `wave_laplaceInvariant_right`, `waveLaplaceInvariant_sq_affine`,
  `waveLaplaceInvariant_neg_sq_affine`, `waveLaplaceInvariant_eq_zero_iff_pos`,
  `waveLaplaceInvariant_eq_zero_iff_ne_zero`, `waveLaplaceInvariant_eq_zero_iff_nonneg`:
  Laplace invariants and $h = 0$ classification $K(x) = (m_1 x + m_2)^2$ for `\label{uKt}`.
* `eulerWaveExponent`, `eulerWaveExponent_special_values`, `euler_intermediate_integral_plus`,
  `euler_intermediate_integral_minus`, `isOneDimWaveSolutionOn_euler_quartic`,
  `euler_quartic_trig_solution_nonvacuous`: Euler's exponents and $u_{tt} = x^4 u_{xx}$.

## Source correspondence

* `main.tex`, lines 53–59 (`\label{p}`, Euler exponents) and
  Section 2, lines 84–177 (`arXiv:2410.13197v1`).

## Formalization Notes

* Between `\label{FirstIn}` (`\mathcal{D}_2 v + s_1 v = 0`, `\mathcal{D}_1 w + s_2 w = 0`, line
  114) and `\label{Char}` (`dt/1 = dx/\lambda_1 = dv/(-s_2 v)`,
  `dt/1 = dx/\lambda_2 = dw/(-s_1 w)`, lines 123–125) together with line 132 (`v = A T(I_1)`,
  `w = B X(I_2)`), the labels $v$ and $w$ are swapped: the first system and $A T(I_1)$ solve
  $\mathcal{D}_1 \varphi + s_2 \varphi = 0$, while the second system and $B X(I_2)$ solve
  $\mathcal{D}_2 \psi + s_1 \psi = 0$. See `euler_char_label_swap_counterexample`.
-/

public section

namespace Papers.arxiv_2410_13197

open Set

/-! ### 1. Principal Symbol Factorization and Strict Hyperbolicity -/

section PrincipalSymbol

/-- Factorization of the principal symbol $S(t, x, \xi_1, \xi_2) = \xi_1^2 + a_{11}\xi_1\xi_2 +
a_{02}\xi_2^2$ into $(\xi_1 + \lambda_1\xi_2)(\xi_1 + \lambda_2\xi_2)$ for all $(\xi_1, \xi_2)$
holds iff $a_{11} = \lambda_1 + \lambda_2$ and $a_{02} = \lambda_1 \lambda_2$ at $(t, x)$. -/
theorem principalSymbol_eq_mul_iff {a₁₁ a₀₂ lam₁ lam₂ : ℝ → ℝ → ℝ} {t x : ℝ} :
    (∀ ξ₁ ξ₂ : ℝ, principalSymbol a₁₁ a₀₂ t x ξ₁ ξ₂ =
      (ξ₁ + lam₁ t x * ξ₂) * (ξ₁ + lam₂ t x * ξ₂)) ↔
      a₁₁ t x = lam₁ t x + lam₂ t x ∧ a₀₂ t x = lam₁ t x * lam₂ t x := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ξ₁ ξ₂ ↦ by rw [principalSymbol_apply, h₁, h₂]; ring⟩
  have h01 := h 0 1; have h11 := h 1 1; simp only [principalSymbol_apply] at h01 h11
  exact ⟨by linarith, by linarith⟩

/-- Under Vieta factorization, $(\lambda_1 - \lambda_2)^2 = a_{11}^2 - 4 a_{02}$. -/
theorem strictHyperbolic_discriminant_eq {a₁₁ a₀₂ lam₁ lam₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (ha₁₁ : a₁₁ t x = lam₁ t x + lam₂ t x) (ha₀₂ : a₀₂ t x = lam₁ t x * lam₂ t x) :
    (lam₁ t x - lam₂ t x) ^ 2 = a₁₁ t x ^ 2 - 4 * a₀₂ t x := by rw [ha₁₁, ha₀₂]; ring

/-- Strict hyperbolicity criterion: $\lambda_1 \neq \lambda_2$ iff $a_{11}^2 - 4 a_{02} > 0$. -/
theorem strictHyperbolic_discriminant_pos_iff {a₁₁ a₀₂ lam₁ lam₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (ha₁₁ : a₁₁ t x = lam₁ t x + lam₂ t x) (ha₀₂ : a₀₂ t x = lam₁ t x * lam₂ t x) :
    lam₁ t x ≠ lam₂ t x ↔ a₁₁ t x ^ 2 - 4 * a₀₂ t x > 0 := by
  rw [← strictHyperbolic_discriminant_eq ha₁₁ ha₀₂, gt_iff_lt, sq_pos_iff, sub_ne_zero]

end PrincipalSymbol

/-! ### 2. Characteristic Composition and Characteristic Forms of `\label{utt}` -/

section CharacteristicForms

private lemma diffAt_t {v : ℝ → ℝ → ℝ} {t x : ℝ}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, x)) :
    DifferentiableAt ℝ (fun τ ↦ v τ x) t := by
  have hc : HasDerivAt (fun τ ↦ (τ, x)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (hv.hasFDerivAt.comp_hasDerivAt t hc).differentiableAt

private lemma diffAt_x {v : ℝ → ℝ → ℝ} {t x : ℝ}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, x)) : DifferentiableAt ℝ (v t) x := by
  have hc : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  exact (hv.hasFDerivAt.comp_hasDerivAt x hc).differentiableAt

private lemma charDeriv_add {lam f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    charDeriv lam (fun τ y ↦ f τ y + g τ y) t x = charDeriv lam f t x + charDeriv lam g t x := by
  simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply]
  rw [((diffAt_t hf).hasDerivAt.fun_add (diffAt_t hg).hasDerivAt).deriv,
    ((diffAt_x hf).hasDerivAt.fun_add (diffAt_x hg).hasDerivAt).deriv]; ring

private lemma charDeriv_mul {lam f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    charDeriv lam (fun τ y ↦ f τ y * g τ y) t x =
      f t x * charDeriv lam g t x + charDeriv lam f t x * g t x := by
  simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply]
  rw [((diffAt_t hf).hasDerivAt.fun_mul (diffAt_t hg).hasDerivAt).deriv,
    ((diffAt_x hf).hasDerivAt.fun_mul (diffAt_x hg).hasDerivAt).deriv]; ring

private lemma charDeriv_div {lam f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, x)) (hgne : g t x ≠ 0) :
    charDeriv lam (fun τ y ↦ f τ y / g τ y) t x =
      (charDeriv lam f t x * g t x - f t x * charDeriv lam g t x) / g t x ^ 2 := by
  simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply]
  rw [((diffAt_t hf).hasDerivAt.fun_div (diffAt_t hg).hasDerivAt hgne).deriv,
    ((diffAt_x hf).hasDerivAt.fun_div (diffAt_x hg).hasDerivAt hgne).deriv]; ring

/-- Second-order composition of characteristic directional derivatives
$\mathcal{D}_{\lambda_1} \mathcal{D}_{\lambda_2} u = u_{tt} + (\lambda_1 + \lambda_2) u_{tx} +
\lambda_1 \lambda_2 u_{xx} + \mathcal{D}_{\lambda_1}(\lambda_2) u_x$ at a $C^2$ point of $u$. -/
theorem charDeriv_charDeriv {lam₁ lam₂ u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hlam₂ : DifferentiableAt ℝ (Function.uncurry lam₂) (t, x)) :
    charDeriv lam₁ (charDeriv lam₂ u) t x =
      timeDeriv2 u t x + (lam₁ t x + lam₂ t x) * mixedDerivTX u t x +
        lam₁ t x * lam₂ t x * spaceDeriv2 u t x + charDeriv lam₁ lam₂ t x * spaceDeriv u t x := by
  obtain ⟨hxt, htx, hsym⟩ := deriv_timeDeriv_eq_mixedDerivTX hu
  have hut : DifferentiableAt ℝ (fun s ↦ timeDeriv u s x) t := by
    simpa only [timeDeriv_apply] using ((contDiffAt_time_of_uncurry hu).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hux : DifferentiableAt ℝ (fun y ↦ spaceDeriv u t y) x := by
    simpa only [spaceDeriv_apply] using ((contDiffAt_space_of_uncurry hu).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hdt := hut.hasDerivAt.fun_add ((diffAt_t hlam₂).hasDerivAt.fun_mul htx.hasDerivAt)
  have hdx := hxt.hasDerivAt.fun_add ((diffAt_x hlam₂).hasDerivAt.fun_mul hux.hasDerivAt)
  rw [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply,
    show (fun τ ↦ charDeriv lam₂ u τ x) = fun τ ↦ timeDeriv u τ x + lam₂ τ x * spaceDeriv u τ x
      from funext fun τ ↦ charDeriv_apply lam₂ u τ x,
    show charDeriv lam₂ u t = fun y ↦ timeDeriv u t y + lam₂ t y * spaceDeriv u t y
      from funext fun y ↦ charDeriv_apply lam₂ u t y, hdt.deriv, hdx.deriv, hsym]
  simp only [charDeriv_apply, timeDeriv2_apply, spaceDeriv2_apply, mixedDerivTX_apply,
    timeDeriv_apply, spaceDeriv_apply]; ring

/-- First characteristic-form coefficient $s_1 = (a_2 - \mathcal{D}_{\lambda_1}(\lambda_2) -
a_1 \lambda_2) / (\lambda_1 - \lambda_2)$ for `\label{utt}`. -/
noncomputable def charCoeffS1 (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (a₂ t x - charDeriv lam₁ lam₂ t x - a₁ t x * lam₂ t x) / (lam₁ t x - lam₂ t x)

lemma charCoeffS1_def (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) :
    charCoeffS1 lam₁ lam₂ a₁ a₂ = fun t x ↦
      (a₂ t x - charDeriv lam₁ lam₂ t x - a₁ t x * lam₂ t x) / (lam₁ t x - lam₂ t x) := by rfl

@[simp] theorem charCoeffS1_apply (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) :
    charCoeffS1 lam₁ lam₂ a₁ a₂ t x =
      (a₂ t x - charDeriv lam₁ lam₂ t x - a₁ t x * lam₂ t x) / (lam₁ t x - lam₂ t x) := by rfl

/-- Second characteristic-form coefficient $q_1 = (a_1 \lambda_1 - a_2 +
\mathcal{D}_{\lambda_1}(\lambda_2)) / (\lambda_1 - \lambda_2)$ for `\label{utt}`. -/
noncomputable def charCoeffQ1 (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (a₁ t x * lam₁ t x - a₂ t x + charDeriv lam₁ lam₂ t x) / (lam₁ t x - lam₂ t x)

lemma charCoeffQ1_def (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) :
    charCoeffQ1 lam₁ lam₂ a₁ a₂ = fun t x ↦
      (a₁ t x * lam₁ t x - a₂ t x + charDeriv lam₁ lam₂ t x) / (lam₁ t x - lam₂ t x) := by rfl

@[simp] theorem charCoeffQ1_apply (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) :
    charCoeffQ1 lam₁ lam₂ a₁ a₂ t x =
      (a₁ t x * lam₁ t x - a₂ t x + charDeriv lam₁ lam₂ t x) / (lam₁ t x - lam₂ t x) := by rfl

/-- Dual characteristic-form coefficient $s_2$ obtained by swapping $\lambda_1$ and $\lambda_2$.
-/
noncomputable def charCoeffS2 (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  charCoeffS1 lam₂ lam₁ a₁ a₂ t x

lemma charCoeffS2_def (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) :
    charCoeffS2 lam₁ lam₂ a₁ a₂ = fun t x ↦ charCoeffS1 lam₂ lam₁ a₁ a₂ t x := by rfl

@[simp] theorem charCoeffS2_apply (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) :
    charCoeffS2 lam₁ lam₂ a₁ a₂ t x =
      (a₂ t x - charDeriv lam₂ lam₁ t x - a₁ t x * lam₁ t x) / (lam₂ t x - lam₁ t x) := by rfl

/-- Dual characteristic-form coefficient $q_2$ obtained by swapping $\lambda_1$ and $\lambda_2$.
-/
noncomputable def charCoeffQ2 (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  charCoeffQ1 lam₂ lam₁ a₁ a₂ t x

lemma charCoeffQ2_def (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) :
    charCoeffQ2 lam₁ lam₂ a₁ a₂ = fun t x ↦ charCoeffQ1 lam₂ lam₁ a₁ a₂ t x := by rfl

@[simp] theorem charCoeffQ2_apply (lam₁ lam₂ a₁ a₂ : ℝ → ℝ → ℝ) (t x : ℝ) :
    charCoeffQ2 lam₁ lam₂ a₁ a₂ t x =
      (a₁ t x * lam₂ t x - a₂ t x + charDeriv lam₂ lam₁ t x) / (lam₂ t x - lam₁ t x) := by rfl

/-- First characteristic form (`main.tex` line 99) of `\label{utt}` when
$\lambda_1 \neq \lambda_2$. -/
theorem hyperbolicOp_eq_charForm1 {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ha₁₁ : a₁₁ t x = lam₁ t x + lam₂ t x) (ha₀₂ : a₀₂ t x = lam₁ t x * lam₂ t x)
    (hne : lam₁ t x ≠ lam₂ t x) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hlam₂ : DifferentiableAt ℝ (Function.uncurry lam₂) (t, x)) :
    hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u t x =
      charDeriv lam₁ (charDeriv lam₂ u) t x +
        charCoeffS1 lam₁ lam₂ a₁ a₂ t x * charDeriv lam₁ u t x +
        charCoeffQ1 lam₁ lam₂ a₁ a₂ t x * charDeriv lam₂ u t x + a₀ t x * u t x := by
  rw [charDeriv_charDeriv hu hlam₂, hyperbolicOp_apply, ha₁₁, ha₀₂, charCoeffS1_apply,
    charCoeffQ1_apply, charDeriv_apply lam₁ u, charDeriv_apply lam₂ u]
  field_simp [sub_ne_zero.mpr hne]; ring

/-- Second characteristic form (`main.tex` line 100) of `\label{utt}` when
$\lambda_1 \neq \lambda_2$. -/
theorem hyperbolicOp_eq_charForm2 {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ha₁₁ : a₁₁ t x = lam₁ t x + lam₂ t x) (ha₀₂ : a₀₂ t x = lam₁ t x * lam₂ t x)
    (hne : lam₁ t x ≠ lam₂ t x) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hlam₁ : DifferentiableAt ℝ (Function.uncurry lam₁) (t, x)) :
    hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u t x =
      charDeriv lam₂ (charDeriv lam₁ u) t x +
        charCoeffS2 lam₁ lam₂ a₁ a₂ t x * charDeriv lam₂ u t x +
        charCoeffQ2 lam₁ lam₂ a₁ a₂ t x * charDeriv lam₁ u t x + a₀ t x * u t x := by
  simpa only [charCoeffS2_def, charCoeffQ2_def] using
    hyperbolicOp_eq_charForm1 (by linarith) (by rw [ha₀₂, mul_comm]) hne.symm hu hlam₁

/-- Uniqueness of the characteristic-form coefficients $(s_1, q_1, c_1)$ at $(t, x)$ when
$\lambda_1(t, x) \neq \lambda_2(t, x)$ and the representation holds on all $C^2$ functions. -/
theorem charForm_coeffs_unique {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ : ℝ → ℝ → ℝ} {s₁ q₁ c₁ t x : ℝ}
    (ha₁₁ : a₁₁ t x = lam₁ t x + lam₂ t x) (ha₀₂ : a₀₂ t x = lam₁ t x * lam₂ t x)
    (hne : lam₁ t x ≠ lam₂ t x) (hlam₂ : DifferentiableAt ℝ (Function.uncurry lam₂) (t, x))
    (hmatch : ∀ u : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry u) →
      hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u t x = charDeriv lam₁ (charDeriv lam₂ u) t x +
        s₁ * charDeriv lam₁ u t x + q₁ * charDeriv lam₂ u t x + c₁ * u t x) :
    s₁ = charCoeffS1 lam₁ lam₂ a₁ a₂ t x ∧
      q₁ = charCoeffQ1 lam₁ lam₂ a₁ a₂ t x ∧ c₁ = a₀ t x := by
  have eval_on : ∀ u : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry u) →
      (s₁ - charCoeffS1 lam₁ lam₂ a₁ a₂ t x) * charDeriv lam₁ u t x +
        (q₁ - charCoeffQ1 lam₁ lam₂ a₁ a₂ t x) * charDeriv lam₂ u t x +
        (c₁ - a₀ t x) * u t x = 0 := fun u hu ↦ by
    have hf := hyperbolicOp_eq_charForm1 (a₁ := a₁) (a₂ := a₂) (a₀ := a₀)
      ha₁₁ ha₀₂ hne hu.contDiffAt hlam₂; linarith [hmatch u hu]
  have hc₁ : c₁ = a₀ t x := by
    have h := eval_on (fun _ _ ↦ 1) contDiff_const
    simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, deriv_const, mul_zero,
      add_zero] at h; linarith
  have eq1 := eval_on (fun τ _ ↦ τ - t) (contDiff_fst.sub contDiff_const)
  have eq2 := eval_on (fun _ y ↦ y - x) (contDiff_snd.sub contDiff_const)
  have hdt : deriv (fun τ ↦ τ - t) t = 1 := ((hasDerivAt_id' t).sub_const t).deriv
  have hdx : deriv (fun y ↦ y - x) x = 1 := ((hasDerivAt_id' x).sub_const x).deriv
  simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, deriv_const, hdt, hdx, sub_self,
    mul_zero, mul_one, add_zero, zero_add] at eq1 eq2
  have hs0 : s₁ - charCoeffS1 lam₁ lam₂ a₁ a₂ t x = 0 :=
    (mul_eq_zero.mp (by linear_combination eq2 - lam₂ t x * eq1 :
      (s₁ - charCoeffS1 lam₁ lam₂ a₁ a₂ t x) * (lam₁ t x - lam₂ t x) = 0)).resolve_right
      (sub_ne_zero.mpr hne)
  exact ⟨sub_eq_zero.mp hs0, sub_eq_zero.mp (by linarith), hc₁⟩

end CharacteristicForms

/-! ### 3. Darboux–Laplace Operator Factorizations -/

section OperatorFactorizations

/-- Product-rule expansion $(\mathcal{D}_1 + q_1)(\mathcal{D}_2 + s_1) u - h u =
\mathcal{D}_1 \mathcal{D}_2 u + s_1 \mathcal{D}_1 u + q_1 \mathcal{D}_2 u + c_1 u$, where
$h = \mathcal{D}_1(s_1) + s_1 q_1 - c_1$. -/
theorem shiftedCharDeriv_comp_sub_laplaceInvariant {lam₁ lam₂ s₁ q₁ c₁ u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hs₁ : DifferentiableAt ℝ (Function.uncurry s₁) (t, x))
    (hd₂u : DifferentiableAt ℝ (Function.uncurry (charDeriv lam₂ u)) (t, x)) :
    shiftedCharDeriv lam₁ q₁ (shiftedCharDeriv lam₂ s₁ u) t x -
        laplaceInvariant lam₁ s₁ q₁ c₁ t x * u t x =
      charDeriv lam₁ (charDeriv lam₂ u) t x + s₁ t x * charDeriv lam₁ u t x +
        q₁ t x * charDeriv lam₂ u t x + c₁ t x * u t x := by
  have hmul : DifferentiableAt ℝ (Function.uncurry fun τ y ↦ s₁ τ y * u τ y) (t, x) :=
    hs₁.fun_mul hu
  rw [shiftedCharDeriv_apply, shiftedCharDeriv_apply, shiftedCharDeriv_def,
    charDeriv_add hd₂u hmul, charDeriv_mul hs₁ hu, laplaceInvariant_apply]; ring

private lemma diffAt_charDeriv {lam u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hlam : DifferentiableAt ℝ (Function.uncurry lam) (t, x)) :
    DifferentiableAt ℝ (Function.uncurry (charDeriv lam u)) (t, x) := by
  have hdU' := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ((hdU'.clm_apply (differentiableAt_const (1, 0))).fun_add
    (hlam.fun_mul (hdU'.clm_apply (differentiableAt_const (0, 1))))).congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with ⟨τ, y⟩ hq
  have hd := hq.differentiableAt (by norm_num)
  simp only [Function.uncurry, charDeriv_apply, timeDeriv_eq_fderiv_uncurry hd,
    spaceDeriv_eq_fderiv_uncurry hd]

/-- First Darboux–Laplace factorized form of `\label{utt}`:
$L u = (\mathcal{D}_1 + q_1)(\mathcal{D}_2 + s_1) u - h u$. -/
theorem hyperbolicOp_eq_factorized1 {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ha₁₁ : a₁₁ t x = lam₁ t x + lam₂ t x) (ha₀₂ : a₀₂ t x = lam₁ t x * lam₂ t x)
    (hne : lam₁ t x ≠ lam₂ t x) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hlam₂ : DifferentiableAt ℝ (Function.uncurry lam₂) (t, x))
    (hs₁ : DifferentiableAt ℝ (Function.uncurry (charCoeffS1 lam₁ lam₂ a₁ a₂)) (t, x)) :
    hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u t x =
      shiftedCharDeriv lam₁ (charCoeffQ1 lam₁ lam₂ a₁ a₂)
          (shiftedCharDeriv lam₂ (charCoeffS1 lam₁ lam₂ a₁ a₂) u) t x -
        laplaceInvariant lam₁ (charCoeffS1 lam₁ lam₂ a₁ a₂)
          (charCoeffQ1 lam₁ lam₂ a₁ a₂) a₀ t x * u t x := by
  rw [shiftedCharDeriv_comp_sub_laplaceInvariant (hu.differentiableAt (by norm_num)) hs₁
    (diffAt_charDeriv hu hlam₂), hyperbolicOp_eq_charForm1 ha₁₁ ha₀₂ hne hu hlam₂]

/-- Second Darboux–Laplace factorized form of `\label{utt}`:
$L u = (\mathcal{D}_2 + q_2)(\mathcal{D}_1 + s_2) u - k u$. -/
theorem hyperbolicOp_eq_factorized2 {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ha₁₁ : a₁₁ t x = lam₁ t x + lam₂ t x) (ha₀₂ : a₀₂ t x = lam₁ t x * lam₂ t x)
    (hne : lam₁ t x ≠ lam₂ t x) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hlam₁ : DifferentiableAt ℝ (Function.uncurry lam₁) (t, x))
    (hs₂ : DifferentiableAt ℝ (Function.uncurry (charCoeffS2 lam₁ lam₂ a₁ a₂)) (t, x)) :
    hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u t x =
      shiftedCharDeriv lam₂ (charCoeffQ2 lam₁ lam₂ a₁ a₂)
          (shiftedCharDeriv lam₁ (charCoeffS2 lam₁ lam₂ a₁ a₂) u) t x -
        laplaceInvariant lam₂ (charCoeffS2 lam₁ lam₂ a₁ a₂)
          (charCoeffQ2 lam₁ lam₂ a₁ a₂) a₀ t x * u t x := by
  simpa only [charCoeffS2_def, charCoeffQ2_def] using
    hyperbolicOp_eq_factorized1 (by linarith) (by rw [ha₀₂, mul_comm]) hne.symm hu hlam₁ hs₂

end OperatorFactorizations

/-! ### 4. Intermediate Integrals and Characteristic Curves
-/

section IntermediateIntegrals

private lemma shiftedCharDeriv_congr_of_eqOn {lam q f g : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {t x : ℝ} (hΩ : IsOpen Ω) (hq : (t, x) ∈ Ω) (heq : ∀ p ∈ Ω, f p.1 p.2 = g p.1 p.2) :
    shiftedCharDeriv lam q f t x = shiftedCharDeriv lam q g t x := by
  have hevt : (fun τ ↦ f τ x) =ᶠ[nhds t] fun τ ↦ g τ x :=
    ((continuousAt_id.prodMk continuousAt_const).eventually_mem (hΩ.mem_nhds hq)).mono
      fun τ hτ ↦ heq (τ, x) hτ
  have hevx : f t =ᶠ[nhds x] g t :=
    ((continuousAt_const.prodMk continuousAt_id).eventually_mem (hΩ.mem_nhds hq)).mono
      fun y hy ↦ heq (t, y) hy
  simp only [shiftedCharDeriv_apply, charDeriv_apply, timeDeriv_apply, spaceDeriv_apply,
    hevt.deriv_eq, hevx.deriv_eq, heq (t, x) hq]

private lemma deriv2_fun_add {f g : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 2 f a)
    (hg : ContDiffAt ℝ 2 g a) :
    deriv (deriv fun s ↦ f s + g s) a = deriv (deriv f) a + deriv (deriv g) a := by
  have hev : deriv (fun s ↦ f s + g s) =ᶠ[nhds a] fun s ↦ deriv f s + deriv g s := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with s ⟨h1, h2⟩
    exact ((h1.differentiableAt (by norm_num)).hasDerivAt.fun_add
      (h2.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h1 := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [hev.deriv_eq, (h1.hasDerivAt.fun_add h2.hasDerivAt).deriv]

/-- When $h = 0$ on open $\Omega$, any $C^2$ solution $v$ of $\mathcal{D}_2 v + s_1 v = 0$
solves `\label{utt}` on $\Omega$. -/
theorem isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_left
    {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (ha₁₁ : ∀ q ∈ Ω, a₁₁ q.1 q.2 = lam₁ q.1 q.2 + lam₂ q.1 q.2)
    (ha₀₂ : ∀ q ∈ Ω, a₀₂ q.1 q.2 = lam₁ q.1 q.2 * lam₂ q.1 q.2)
    (hne : ∀ q ∈ Ω, lam₁ q.1 q.2 ≠ lam₂ q.1 q.2)
    (hlam₂ : DifferentiableOn ℝ (Function.uncurry lam₂) Ω)
    (hs₁ : DifferentiableOn ℝ (Function.uncurry (charCoeffS1 lam₁ lam₂ a₁ a₂)) Ω)
    (hh : ∀ q ∈ Ω, laplaceInvariant lam₁ (charCoeffS1 lam₁ lam₂ a₁ a₂)
      (charCoeffQ1 lam₁ lam₂ a₁ a₂) a₀ q.1 q.2 = 0)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) Ω)
    (hv_eq : ∀ q ∈ Ω, shiftedCharDeriv lam₂ (charCoeffS1 lam₁ lam₂ a₁ a₂) v q.1 q.2 = 0) :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ v Ω := by
  rw [isHyperbolicSolutionOn_iff]; refine ⟨hv, fun ⟨t, x⟩ hq ↦ ?_⟩
  rw [hyperbolicOp_eq_factorized1 (ha₁₁ _ hq) (ha₀₂ _ hq) (hne _ hq)
    (hv.contDiffAt (hΩ.mem_nhds hq)) (hlam₂.differentiableAt (hΩ.mem_nhds hq))
    (hs₁.differentiableAt (hΩ.mem_nhds hq)),
    shiftedCharDeriv_congr_of_eqOn hΩ hq (g := fun _ _ ↦ 0) hv_eq, hh _ hq]
  simp only [shiftedCharDeriv_apply, charDeriv_apply, timeDeriv_apply, spaceDeriv_apply,
    deriv_const, mul_zero, zero_mul, add_zero, sub_zero]

/-- When $k = 0$ on open $\Omega$, any $C^2$ solution $w$ of $\mathcal{D}_1 w + s_2 w = 0$
solves `\label{utt}` on $\Omega$. -/
theorem isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_right
    {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ w : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (ha₁₁ : ∀ q ∈ Ω, a₁₁ q.1 q.2 = lam₁ q.1 q.2 + lam₂ q.1 q.2)
    (ha₀₂ : ∀ q ∈ Ω, a₀₂ q.1 q.2 = lam₁ q.1 q.2 * lam₂ q.1 q.2)
    (hne : ∀ q ∈ Ω, lam₁ q.1 q.2 ≠ lam₂ q.1 q.2)
    (hlam₁ : DifferentiableOn ℝ (Function.uncurry lam₁) Ω)
    (hs₂ : DifferentiableOn ℝ (Function.uncurry (charCoeffS2 lam₁ lam₂ a₁ a₂)) Ω)
    (hk : ∀ q ∈ Ω, laplaceInvariant lam₂ (charCoeffS2 lam₁ lam₂ a₁ a₂)
      (charCoeffQ2 lam₁ lam₂ a₁ a₂) a₀ q.1 q.2 = 0)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) Ω)
    (hw_eq : ∀ q ∈ Ω, shiftedCharDeriv lam₁ (charCoeffS2 lam₁ lam₂ a₁ a₂) w q.1 q.2 = 0) :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ w Ω := by
  simpa only [charCoeffS2_def, charCoeffQ2_def] using
    isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_left hΩ
      (fun q hq ↦ by linarith [ha₁₁ q hq]) (fun q hq ↦ by rw [ha₀₂ q hq, mul_comm])
      (fun q hq ↦ (hne q hq).symm) hlam₁ hs₂ hk hw hw_eq

/-- Linear superposition of solutions of `\label{utt}` on an open set $\Omega$. -/
theorem isHyperbolicSolutionOn_add {a₁₁ a₀₂ a₁ a₂ a₀ v w : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hv : IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ v Ω)
    (hw : IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ w Ω) :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ (fun t x ↦ v t x + w t x) Ω := by
  rw [isHyperbolicSolutionOn_iff] at hv hw ⊢; refine ⟨hv.1.add hw.1, fun ⟨t, x⟩ hq ↦ ?_⟩
  have hvc := hv.1.contDiffAt (hΩ.mem_nhds hq); have hwc := hw.1.contDiffAt (hΩ.mem_nhds hq)
  have hvt := contDiffAt_time_of_uncurry hvc; have hwt := contDiffAt_time_of_uncurry hwc
  have hvx := contDiffAt_space_of_uncurry hvc; have hwx := contDiffAt_space_of_uncurry hwc
  have hdt := ((hvt.differentiableAt (by norm_num)).hasDerivAt.fun_add
    (hwt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hdx := ((hvx.differentiableAt (by norm_num)).hasDerivAt.fun_add
    (hwx.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd_tx : mixedDerivTX (fun τ y ↦ v τ y + w τ y) t x =
      mixedDerivTX v t x + mixedDerivTX w t x := by
    have hev : (fun τ ↦ deriv (fun y ↦ v τ y + w τ y) x) =ᶠ[nhds t]
        fun τ ↦ spaceDeriv v τ x + spaceDeriv w τ x := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        ((hvc.eventually (by simp)).and (hwc.eventually (by simp)))] with τ ⟨h1, h2⟩
      simp only [spaceDeriv_apply]
      exact (((contDiffAt_space_of_uncurry h1).differentiableAt (by norm_num)).hasDerivAt.fun_add
        ((contDiffAt_space_of_uncurry h2).differentiableAt (by norm_num)).hasDerivAt).deriv
    obtain ⟨_, hvtx, _⟩ := deriv_timeDeriv_eq_mixedDerivTX hvc
    obtain ⟨_, hwtx, _⟩ := deriv_timeDeriv_eq_mixedDerivTX hwc
    rw [mixedDerivTX_apply, hev.deriv_eq, (hvtx.hasDerivAt.fun_add hwtx.hasDerivAt).deriv]
    simp only [mixedDerivTX_apply, spaceDeriv_apply]
  have hv0 := hv.2 (t, x) hq; have hw0 := hw.2 (t, x) hq; rw [hyperbolicOp_apply] at hv0 hw0 ⊢
  rw [timeDeriv2_apply, spaceDeriv2_apply, deriv2_fun_add hvt hwt, deriv2_fun_add hvx hwx,
    hd_tx, timeDeriv_apply, spaceDeriv_apply, hdt, hdx]
  simp only [timeDeriv2_apply, spaceDeriv2_apply, timeDeriv_apply, spaceDeriv_apply] at hv0 hw0
  linarith

/-- When $h = k = 0$ on open $\Omega$, $C^2$ solutions $v, w$ of `\label{FirstIn}` give solutions
$v$, $w$, and $v + w$ of `\label{utt}` (`main.tex` line 116). -/
theorem isHyperbolicSolutionOn_add_of_intermediate_integrals
    {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ v w : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (ha₁₁ : ∀ q ∈ Ω, a₁₁ q.1 q.2 = lam₁ q.1 q.2 + lam₂ q.1 q.2)
    (ha₀₂ : ∀ q ∈ Ω, a₀₂ q.1 q.2 = lam₁ q.1 q.2 * lam₂ q.1 q.2)
    (hne : ∀ q ∈ Ω, lam₁ q.1 q.2 ≠ lam₂ q.1 q.2)
    (hlam₁ : DifferentiableOn ℝ (Function.uncurry lam₁) Ω)
    (hlam₂ : DifferentiableOn ℝ (Function.uncurry lam₂) Ω)
    (hs₁ : DifferentiableOn ℝ (Function.uncurry (charCoeffS1 lam₁ lam₂ a₁ a₂)) Ω)
    (hs₂ : DifferentiableOn ℝ (Function.uncurry (charCoeffS2 lam₁ lam₂ a₁ a₂)) Ω)
    (hh : ∀ q ∈ Ω, laplaceInvariant lam₁ (charCoeffS1 lam₁ lam₂ a₁ a₂)
      (charCoeffQ1 lam₁ lam₂ a₁ a₂) a₀ q.1 q.2 = 0)
    (hk : ∀ q ∈ Ω, laplaceInvariant lam₂ (charCoeffS2 lam₁ lam₂ a₁ a₂)
      (charCoeffQ2 lam₁ lam₂ a₁ a₂) a₀ q.1 q.2 = 0)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) Ω)
    (hv_eq : ∀ q ∈ Ω, shiftedCharDeriv lam₂ (charCoeffS1 lam₁ lam₂ a₁ a₂) v q.1 q.2 = 0)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) Ω)
    (hw_eq : ∀ q ∈ Ω, shiftedCharDeriv lam₁ (charCoeffS2 lam₁ lam₂ a₁ a₂) w q.1 q.2 = 0) :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ v Ω ∧
      IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ w Ω ∧
      IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ (fun t x ↦ v t x + w t x) Ω :=
  let h1 := isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_left
    hΩ ha₁₁ ha₀₂ hne hlam₂ hs₁ hh hv hv_eq
  let h2 := isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_right
    hΩ ha₁₁ ha₀₂ hne hlam₁ hs₂ hk hw hw_eq
  ⟨h1, h2, isHyperbolicSolutionOn_add hΩ h1 h2⟩

/-- Characteristic ODE reduction: along $\gamma'(t) = \lambda(t, \gamma(t))$, a
differentiable solution of $(\mathcal{D}_\lambda + s)\varphi = 0$ satisfies
$\frac{d}{dt}\varphi(t, \gamma(t)) = -s(t, \gamma(t))\varphi(t, \gamma(t))$. -/
theorem deriv_along_characteristic_eq {lam s φ : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (lam t (γ t)) t)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, γ t))
    (hpde : shiftedCharDeriv lam s φ t (γ t) = 0) :
    deriv (fun τ ↦ φ τ (γ τ)) t = -s t (γ t) * φ t (γ t) := by
  have hcomp : HasDerivAt (fun τ ↦ φ τ (γ τ))
      (fderiv ℝ (Function.uncurry φ) (t, γ t) (1, lam t (γ t))) t := by
    change HasDerivAt (Function.uncurry φ ∘ fun τ ↦ (τ, γ τ)) _ t
    exact hφ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hγ)
  have hlin : ((1 : ℝ), lam t (γ t)) = (1, 0) + lam t (γ t) • ((0 : ℝ), (1 : ℝ)) :=
    by ext <;> simp
  rw [hcomp.deriv, hlin, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul,
    ← timeDeriv_eq_fderiv_uncurry hφ, ← spaceDeriv_eq_fderiv_uncurry hφ]
  rw [shiftedCharDeriv_apply, charDeriv_apply] at hpde; linarith

/-- Quotient first integral (`main.tex` line 130): if $(\mathcal{D}_\lambda + s)\varphi = 0$ and
$(\mathcal{D}_\lambda + s)A = 0$ with $A(t, x) \neq 0$, then
$\mathcal{D}_\lambda(\varphi / A) = 0$. -/
theorem charDeriv_div_eq_zero {lam s φ A : ℝ → ℝ → ℝ} {t x : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hA : DifferentiableAt ℝ (Function.uncurry A) (t, x)) (hAne : A t x ≠ 0)
    (hφ_eq : shiftedCharDeriv lam s φ t x = 0) (hA_eq : shiftedCharDeriv lam s A t x = 0) :
    charDeriv lam (fun τ y ↦ φ τ y / A τ y) t x = 0 := by
  rw [charDeriv_div hφ hA hAne]; rw [shiftedCharDeriv_apply] at hφ_eq hA_eq
  rw [show charDeriv lam φ t x * A t x - φ t x * charDeriv lam A t x = 0 by
    linear_combination A t x * hφ_eq - φ t x * hA_eq, zero_div]

/-- General intermediate-integral solution formula (`main.tex` line 132): if
$\mathcal{D}_\lambda I = 0$ and $(\mathcal{D}_\lambda + s)A = 0$, then $A \cdot F(I)$ solves
$(\mathcal{D}_\lambda + s)(\cdot) = 0$ for every differentiable $F$. -/
theorem shiftedCharDeriv_mul_comp_eq_zero {lam s A I : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {t x : ℝ}
    (hA : DifferentiableAt ℝ (Function.uncurry A) (t, x))
    (hI : DifferentiableAt ℝ (Function.uncurry I) (t, x)) (hF : DifferentiableAt ℝ F (I t x))
    (hA_eq : shiftedCharDeriv lam s A t x = 0) (hI_eq : charDeriv lam I t x = 0) :
    shiftedCharDeriv lam s (fun τ y ↦ A τ y * F (I τ y)) t x = 0 := by
  have hdFI : charDeriv lam (fun τ y ↦ F (I τ y)) t x = 0 := by
    rw [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply] at hI_eq ⊢
    change deriv (F ∘ fun τ ↦ I τ x) t + lam t x * deriv (F ∘ I t) x = 0
    rw [(hF.hasDerivAt.comp t (diffAt_t hI).hasDerivAt).deriv,
      (hF.hasDerivAt.comp x (diffAt_x hI).hasDerivAt).deriv]
    linear_combination deriv F (I t x) * hI_eq
  have hFI : DifferentiableAt ℝ (Function.uncurry fun τ y ↦ F (I τ y)) (t, x) := hF.comp (t, x) hI
  rw [shiftedCharDeriv_apply, charDeriv_mul hA hFI, hdFI, mul_zero, zero_add]
  rw [shiftedCharDeriv_apply] at hA_eq; linear_combination F (I t x) * hA_eq

/-- Concrete witness for the dependent-variable label swap between `\label{FirstIn}` and
`\label{Char}`: for Euler's equation ($\lambda_1 = x^2$, $\lambda_2 = -x^2$, $s_1 = x$,
$s_2 = -x$), $v(t, x) = x(t + 1/x)$ solves $\mathcal{D}_1 v + s_2 v = 0$ at $(0, 1)$, whereas
$\mathcal{D}_2 v + s_1 v = 2 \neq 0$. -/
theorem euler_char_label_swap_counterexample :
    let v : ℝ → ℝ → ℝ := fun t x ↦ x * (t + 1 / x)
    shiftedCharDeriv (fun _ x ↦ x ^ 2) (fun _ x ↦ -x) v 0 1 = 0 ∧
      shiftedCharDeriv (fun _ x ↦ -(x ^ 2)) (fun _ x ↦ x) v 0 1 = 2 := by
  dsimp only
  have hvt : deriv (fun τ : ℝ ↦ (1 : ℝ) * (τ + 1 / (1 : ℝ))) 0 = 1 := by
    rw [show (fun τ : ℝ ↦ (1 : ℝ) * (τ + 1 / (1 : ℝ))) = fun τ : ℝ ↦ τ + 1
        from funext fun _ ↦ by ring, ((hasDerivAt_id' (0 : ℝ)).add_const (1 : ℝ)).deriv]
  have hvx : deriv (fun y : ℝ ↦ y * ((0 : ℝ) + 1 / y)) 1 = 0 := by
    have hev : (fun y : ℝ ↦ y * ((0 : ℝ) + 1 / y)) =ᶠ[nhds (1 : ℝ)] fun _ ↦ 1 :=
      (continuousAt_id.eventually_ne one_ne_zero).mono fun y (hy : y ≠ 0) ↦ by
        field_simp [hy]; ring
    rw [hev.deriv_eq, deriv_const]
  simp only [shiftedCharDeriv_apply, charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, hvt,
    hvx]; norm_num

/-- Zeroth-rank cascade representation (`main.tex` line 134): when $h = k = 0$ on open $\Omega$,
$I_1, I_2$ are $C^2$ characteristic invariants, and $A, B$ are $C^2$ solutions of
$\mathcal{D}_1 A + s_2 A = 0$ and $\mathcal{D}_2 B + s_1 B = 0$, the ansatz
$u = A T(I_1) + B X(I_2)$ solves `\label{utt}` on $\Omega$ for all $C^2$ profiles $T, X$. -/
theorem isHyperbolicSolutionOn_rankZeroAnsatz
    {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ A B I₁ I₂ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (ha₁₁ : ∀ q ∈ Ω, a₁₁ q.1 q.2 = lam₁ q.1 q.2 + lam₂ q.1 q.2)
    (ha₀₂ : ∀ q ∈ Ω, a₀₂ q.1 q.2 = lam₁ q.1 q.2 * lam₂ q.1 q.2)
    (hne : ∀ q ∈ Ω, lam₁ q.1 q.2 ≠ lam₂ q.1 q.2)
    (hlam₁ : DifferentiableOn ℝ (Function.uncurry lam₁) Ω)
    (hlam₂ : DifferentiableOn ℝ (Function.uncurry lam₂) Ω)
    (hs₁ : DifferentiableOn ℝ (Function.uncurry (charCoeffS1 lam₁ lam₂ a₁ a₂)) Ω)
    (hs₂ : DifferentiableOn ℝ (Function.uncurry (charCoeffS2 lam₁ lam₂ a₁ a₂)) Ω)
    (hh : ∀ q ∈ Ω, laplaceInvariant lam₁ (charCoeffS1 lam₁ lam₂ a₁ a₂)
      (charCoeffQ1 lam₁ lam₂ a₁ a₂) a₀ q.1 q.2 = 0)
    (hk : ∀ q ∈ Ω, laplaceInvariant lam₂ (charCoeffS2 lam₁ lam₂ a₁ a₂)
      (charCoeffQ2 lam₁ lam₂ a₁ a₂) a₀ q.1 q.2 = 0)
    (hA : ContDiffOn ℝ 2 (Function.uncurry A) Ω) (hB : ContDiffOn ℝ 2 (Function.uncurry B) Ω)
    (hI₁ : ContDiffOn ℝ 2 (Function.uncurry I₁) Ω) (hI₂ : ContDiffOn ℝ 2 (Function.uncurry I₂) Ω)
    (hA_eq : ∀ q ∈ Ω, shiftedCharDeriv lam₁ (charCoeffS2 lam₁ lam₂ a₁ a₂) A q.1 q.2 = 0)
    (hB_eq : ∀ q ∈ Ω, shiftedCharDeriv lam₂ (charCoeffS1 lam₁ lam₂ a₁ a₂) B q.1 q.2 = 0)
    (hI₁_eq : ∀ q ∈ Ω, charDeriv lam₁ I₁ q.1 q.2 = 0)
    (hI₂_eq : ∀ q ∈ Ω, charDeriv lam₂ I₂ q.1 q.2 = 0)
    (T X : ℝ → ℝ) (hT : ContDiff ℝ 2 T) (hX : ContDiff ℝ 2 X) :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ (rankZeroAnsatz A B I₁ I₂ T X) Ω := by
  have hw_c2 : ContDiffOn ℝ 2 (Function.uncurry fun t x ↦ A t x * T (I₁ t x)) Ω :=
    hA.mul (hT.comp_contDiffOn hI₁)
  have hv_c2 : ContDiffOn ℝ 2 (Function.uncurry fun t x ↦ B t x * X (I₂ t x)) Ω :=
    hB.mul (hX.comp_contDiffOn hI₂)
  have hw_sol := isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_right hΩ ha₁₁ ha₀₂ hne hlam₁
    hs₂ hk hw_c2 fun ⟨t, x⟩ hq ↦ shiftedCharDeriv_mul_comp_eq_zero
      ((hA.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num))
      ((hI₁.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num))
      (hT.contDiffAt.differentiableAt (by norm_num)) (hA_eq (t, x) hq) (hI₁_eq (t, x) hq)
  have hv_sol := isHyperbolicSolutionOn_of_shiftedCharDeriv_eq_zero_left hΩ ha₁₁ ha₀₂ hne hlam₂
    hs₁ hh hv_c2 fun ⟨t, x⟩ hq ↦ shiftedCharDeriv_mul_comp_eq_zero
      ((hB.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num))
      ((hI₂.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num))
      (hX.contDiffAt.differentiableAt (by norm_num)) (hB_eq (t, x) hq) (hI₂_eq (t, x) hq)
  simpa only [rankZeroAnsatz_def] using isHyperbolicSolutionOn_add hΩ hw_sol hv_sol

end IntermediateIntegrals

/-! ### 5. Darboux–Laplace Cascade Transformation Step for $h \neq 0$ -/

section CascadeTransform

/-- Single Darboux–Laplace transformation step (`main.tex` line 137):
$u = ((\mathcal{D}_1 + q_1) u_1) / h$. -/
noncomputable def laplaceTransformStep (lam₁ q₁ h u₁ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  shiftedCharDeriv lam₁ q₁ u₁ t x / h t x

lemma laplaceTransformStep_def (lam₁ q₁ h u₁ : ℝ → ℝ → ℝ) :
    laplaceTransformStep lam₁ q₁ h u₁ =
      fun t x ↦ shiftedCharDeriv lam₁ q₁ u₁ t x / h t x := by rfl

@[simp] theorem laplaceTransformStep_apply (lam₁ q₁ h u₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    laplaceTransformStep lam₁ q₁ h u₁ t x = shiftedCharDeriv lam₁ q₁ u₁ t x / h t x := by rfl

private lemma shiftedCharDeriv_div_eq {lam₂ s₁ h f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x))
    (hh : DifferentiableAt ℝ (Function.uncurry h) (t, x)) (hhne : h t x ≠ 0) :
    shiftedCharDeriv lam₂ s₁ (fun τ y ↦ f τ y / h τ y) t x =
      shiftedCharDeriv lam₂ (fun τ y ↦ s₁ τ y - charDeriv lam₂ h τ y / h τ y) f t x / h t x := by
  rw [shiftedCharDeriv_apply, shiftedCharDeriv_apply, charDeriv_div hf hh hhne]
  field_simp [hhne]; ring

/-- Forward Darboux–Laplace cascade step (`main.tex` lines 136–138) on open $\Omega$ where
$h \neq 0$: $u_1 = (\mathcal{D}_2 + s_1) u$ yields $u = ((\mathcal{D}_1 + q_1) u_1)/h$ and
$(\mathcal{D}_2 + s_1 - \mathcal{D}_2(h)/h)(\mathcal{D}_1 + q_1) u_1 - h u_1 = 0$. -/
theorem laplaceCascade_forward {lam₁ lam₂ s₁ q₁ h u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hh_diff : DifferentiableOn ℝ (Function.uncurry h) Ω)
    (hh_ne : ∀ q ∈ Ω, h q.1 q.2 ≠ 0)
    (hf_diff : DifferentiableOn ℝ
      (Function.uncurry (shiftedCharDeriv lam₁ q₁ (shiftedCharDeriv lam₂ s₁ u))) Ω)
    (hpde : ∀ q ∈ Ω, shiftedCharDeriv lam₁ q₁ (shiftedCharDeriv lam₂ s₁ u) q.1 q.2 -
      h q.1 q.2 * u q.1 q.2 = 0) :
    let u₁ := shiftedCharDeriv lam₂ s₁ u
    (∀ q ∈ Ω, u q.1 q.2 = laplaceTransformStep lam₁ q₁ h u₁ q.1 q.2) ∧
      (∀ q ∈ Ω, shiftedCharDeriv lam₂ (fun τ y ↦ s₁ τ y - charDeriv lam₂ h τ y / h τ y)
        (shiftedCharDeriv lam₁ q₁ u₁) q.1 q.2 - h q.1 q.2 * u₁ q.1 q.2 = 0) := by
  intro u₁; have hu_eq : ∀ q ∈ Ω, u q.1 q.2 = laplaceTransformStep lam₁ q₁ h u₁ q.1 q.2 :=
    fun ⟨t, x⟩ hq ↦ by
      rw [laplaceTransformStep_apply]
      exact (div_eq_of_eq_mul (hh_ne (t, x) hq) (by linarith [hpde (t, x) hq])).symm
  refine ⟨hu_eq, fun ⟨t, x⟩ hq ↦ ?_⟩; have hhne : h t x ≠ 0 := hh_ne (t, x) hq
  have heq : u₁ t x = shiftedCharDeriv lam₂ (fun τ y ↦ s₁ τ y - charDeriv lam₂ h τ y / h τ y)
      (shiftedCharDeriv lam₁ q₁ u₁) t x / h t x := by
    have h1 := shiftedCharDeriv_congr_of_eqOn (lam := lam₂) (q := s₁) hΩ hq hu_eq
    have h2 := shiftedCharDeriv_div_eq (lam₂ := lam₂) (s₁ := s₁)
      (hf_diff.differentiableAt (hΩ.mem_nhds hq)) (hh_diff.differentiableAt (hΩ.mem_nhds hq)) hhne
    simpa only [u₁, laplaceTransformStep_def] using h1.trans h2
  have hmul : h t x * u₁ t x = shiftedCharDeriv lam₂
      (fun τ y ↦ s₁ τ y - charDeriv lam₂ h τ y / h τ y) (shiftedCharDeriv lam₁ q₁ u₁) t x := by
    rw [heq, mul_div_cancel₀ _ hhne]
  linarith

/-- Converse Darboux–Laplace cascade step (`main.tex` lines 136–138): if $u_1$ solves the
transformed equation on open $\Omega$ where $h \neq 0$, then $u = ((\mathcal{D}_1 + q_1) u_1)/h$
satisfies $(\mathcal{D}_2 + s_1) u = u_1$ and $(\mathcal{D}_1 + q_1)(\mathcal{D}_2 + s_1) u -
h u = 0$ on $\Omega$. -/
theorem laplaceCascade_converse {lam₁ lam₂ s₁ q₁ h u₁ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hh_diff : DifferentiableOn ℝ (Function.uncurry h) Ω)
    (hh_ne : ∀ q ∈ Ω, h q.1 q.2 ≠ 0)
    (hf_diff : DifferentiableOn ℝ (Function.uncurry (shiftedCharDeriv lam₁ q₁ u₁)) Ω)
    (hu₁_pde : ∀ q ∈ Ω, shiftedCharDeriv lam₂ (fun τ y ↦ s₁ τ y - charDeriv lam₂ h τ y / h τ y)
      (shiftedCharDeriv lam₁ q₁ u₁) q.1 q.2 - h q.1 q.2 * u₁ q.1 q.2 = 0) :
    let u := laplaceTransformStep lam₁ q₁ h u₁
    (∀ q ∈ Ω, shiftedCharDeriv lam₂ s₁ u q.1 q.2 = u₁ q.1 q.2) ∧
      (∀ q ∈ Ω, shiftedCharDeriv lam₁ q₁ (shiftedCharDeriv lam₂ s₁ u) q.1 q.2 -
        h q.1 q.2 * u q.1 q.2 = 0) := by
  intro u
  have hdu : ∀ q ∈ Ω, shiftedCharDeriv lam₂ s₁ u q.1 q.2 = u₁ q.1 q.2 := fun ⟨t, x⟩ hq ↦ by
    have hhne : h t x ≠ 0 := hh_ne (t, x) hq
    have hdef : u = fun τ y ↦ shiftedCharDeriv lam₁ q₁ u₁ τ y / h τ y :=
      laplaceTransformStep_def ..
    rw [hdef, shiftedCharDeriv_div_eq (hf_diff.differentiableAt (hΩ.mem_nhds hq))
      (hh_diff.differentiableAt (hΩ.mem_nhds hq)) hhne]
    exact div_eq_of_eq_mul hhne (by linarith [hu₁_pde (t, x) hq])
  refine ⟨hdu, fun ⟨t, x⟩ hq ↦ ?_⟩
  rw [shiftedCharDeriv_congr_of_eqOn (lam := lam₁) (q := q₁) hΩ hq hdu]
  dsimp only [u]; rw [laplaceTransformStep_apply, mul_div_cancel₀ _ (hh_ne (t, x) hq), sub_self]

/-- Iterated Darboux–Laplace transformation (`main.tex` lines 136–142): applying $n$ inverse
cascade steps $v \mapsto ((\mathcal{D}_1 + q_m) v) / h_m$ starting from a seed field $u_0$. -/
noncomputable def laplaceIterStep (lam₁ : ℝ → ℝ → ℝ) (qSeq hSeq : ℕ → ℝ → ℝ → ℝ) :
    ℕ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, u₀ => u₀
  | m + 1, u₀ => laplaceTransformStep lam₁ (qSeq m) (hSeq m) (laplaceIterStep lam₁ qSeq hSeq m u₀)

@[simp] theorem laplaceIterStep_zero (lam₁ : ℝ → ℝ → ℝ) (qSeq hSeq : ℕ → ℝ → ℝ → ℝ)
    (u₀ : ℝ → ℝ → ℝ) : laplaceIterStep lam₁ qSeq hSeq 0 u₀ = u₀ := by rfl

@[simp] theorem laplaceIterStep_succ (lam₁ : ℝ → ℝ → ℝ) (qSeq hSeq : ℕ → ℝ → ℝ → ℝ) (m : ℕ)
    (u₀ : ℝ → ℝ → ℝ) :
    laplaceIterStep lam₁ qSeq hSeq (m + 1) u₀ =
      laplaceTransformStep lam₁ (qSeq m) (hSeq m) (laplaceIterStep lam₁ qSeq hSeq m u₀) := by rfl

/-- Finite-rank Darboux–Laplace cascade representation (`\label{Repr}`, `main.tex` lines 139–142):
$u(t, x) = \sum_{k=0}^n A_k(t, x) T^{(k)}(I_1(t, x)) + \sum_{k=0}^n B_k(t, x) X^{(k)}(I_2(t, x))$.
-/
noncomputable def rankNCascadeAnsatz (n : ℕ) (A B : ℕ → ℝ → ℝ → ℝ) (I₁ I₂ : ℝ → ℝ → ℝ)
    (T X : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), A k t x * iteratedDeriv k T (I₁ t x)) +
    ∑ k ∈ Finset.range (n + 1), B k t x * iteratedDeriv k X (I₂ t x)

lemma rankNCascadeAnsatz_def (n : ℕ) (A B : ℕ → ℝ → ℝ → ℝ) (I₁ I₂ : ℝ → ℝ → ℝ) (T X : ℝ → ℝ) :
    rankNCascadeAnsatz n A B I₁ I₂ T X = fun t x ↦
      (∑ k ∈ Finset.range (n + 1), A k t x * iteratedDeriv k T (I₁ t x)) +
        ∑ k ∈ Finset.range (n + 1), B k t x * iteratedDeriv k X (I₂ t x) := by rfl

@[simp] theorem rankNCascadeAnsatz_apply (n : ℕ) (A B : ℕ → ℝ → ℝ → ℝ) (I₁ I₂ : ℝ → ℝ → ℝ)
    (T X : ℝ → ℝ) (t x : ℝ) :
    rankNCascadeAnsatz n A B I₁ I₂ T X t x =
      (∑ k ∈ Finset.range (n + 1), A k t x * iteratedDeriv k T (I₁ t x)) +
        ∑ k ∈ Finset.range (n + 1), B k t x * iteratedDeriv k X (I₂ t x) := by rfl

private lemma contDiff_iteratedDeriv_le {N k : ℕ} {F : ℝ → ℝ}
    (hF : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) F) (hk : k ≤ N) :
    ContDiff ℝ (((N - k : ℕ) : WithTop ℕ∞)) (iteratedDeriv k F) := by
  rw [iteratedDeriv_eq_iterate]
  have heq : ((N : ℕ) : WithTop ℕ∞) = (((N - k) + k : ℕ) : WithTop ℕ∞) :=
    Nat.cast_inj.mpr (Nat.sub_add_cancel hk).symm
  rw [heq] at hF; exact hF.iterate_deriv' (N - k) k

private lemma contDiffOn_charDeriv_of_isOpen {r : ℕ} {lam f : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hlam : ContDiffOn ℝ r (Function.uncurry lam) Ω)
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) Ω) :
    ContDiffOn ℝ r (Function.uncurry (charDeriv lam f)) Ω := by
  have hdf := hf.fderiv_of_isOpen hΩ (m := r) (by norm_num)
  refine ((hdf.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).add
    (hlam.mul (hdf.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))))).congr
      fun ⟨t, x⟩ hq ↦ ?_
  have hd := (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)
  simp only [Function.uncurry, charDeriv_apply, timeDeriv_eq_fderiv_uncurry hd,
    spaceDeriv_eq_fderiv_uncurry hd]

private lemma shiftedCharDeriv_sum_iteratedDeriv {m : ℕ} {lam q I : ℝ → ℝ → ℝ}
    {C : ℕ → ℝ → ℝ → ℝ} {F : ℝ → ℝ} {t x : ℝ}
    (hC : ∀ k ≤ m, DifferentiableAt ℝ (Function.uncurry (C k)) (t, x))
    (hI : DifferentiableAt ℝ (Function.uncurry I) (t, x))
    (hF : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F) :
    DifferentiableAt ℝ (Function.uncurry fun τ y ↦
        ∑ k ∈ Finset.range (m + 1), C k τ y * iteratedDeriv k F (I τ y)) (t, x) ∧
      shiftedCharDeriv lam q
          (fun τ y ↦ ∑ k ∈ Finset.range (m + 1), C k τ y * iteratedDeriv k F (I τ y)) t x =
        ∑ k ∈ Finset.range (m + 2),
          ((if k ≤ m then shiftedCharDeriv lam q (C k) t x else 0) +
            (if 1 ≤ k then C (k - 1) t x * charDeriv lam I t x else 0)) *
            iteratedDeriv k F (I t x) := by
  have hFk : ∀ k ≤ m, DifferentiableAt ℝ (iteratedDeriv k F) (I t x) := fun k hk ↦
    (contDiff_iteratedDeriv_le hF (Nat.le_succ_of_le hk)).contDiffAt.differentiableAt
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr (Nat.sub_pos_of_lt
        (Nat.lt_succ_of_le hk)) : (1 : WithTop ℕ∞) ≤ _)))
  have hFI : ∀ k ≤ m,
      DifferentiableAt ℝ (Function.uncurry fun τ y ↦ iteratedDeriv k F (I τ y)) (t, x) :=
    fun k hk ↦ (hFk k hk).comp (t, x) hI
  have htd : ∀ k ∈ Finset.range (m + 1), DifferentiableAt ℝ
      (Function.uncurry fun τ y ↦ C k τ y * iteratedDeriv k F (I τ y)) (t, x) := fun k hk ↦
    (hC k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).fun_mul
      (hFI k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hsum_dcd : ∀ s : Finset ℕ, (∀ k ∈ s, DifferentiableAt ℝ
      (Function.uncurry fun τ y ↦ C k τ y * iteratedDeriv k F (I τ y)) (t, x)) →
      DifferentiableAt ℝ
        (Function.uncurry fun τ y ↦ ∑ k ∈ s, C k τ y * iteratedDeriv k F (I τ y)) (t, x) ∧
      charDeriv lam (fun τ y ↦ ∑ k ∈ s, C k τ y * iteratedDeriv k F (I τ y)) t x =
        ∑ k ∈ s, charDeriv lam (fun τ y ↦ C k τ y * iteratedDeriv k F (I τ y)) t x := by
    intro s hs; classical
    induction s using Finset.induction_on with
    | empty => exact ⟨differentiableAt_const 0,
        by simp [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply]⟩
    | @insert a s ha ih =>
      obtain ⟨hd_s, hcd_s⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have heq : (fun τ y ↦ ∑ k ∈ insert a s, C k τ y * iteratedDeriv k F (I τ y)) =
          fun τ y ↦ C a τ y * iteratedDeriv a F (I τ y) +
            ∑ k ∈ s, C k τ y * iteratedDeriv k F (I τ y) := by ext; simp [Finset.sum_insert ha]
      have hd_a := hs a (Finset.mem_insert_self a s); rw [heq]
      exact ⟨hd_a.fun_add hd_s, by rw [charDeriv_add hd_a hd_s, hcd_s, Finset.sum_insert ha]⟩
  obtain ⟨hd_all, hcd_all⟩ := hsum_dcd _ htd; refine ⟨hd_all, ?_⟩
  rw [shiftedCharDeriv_apply, hcd_all, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hstep : ∀ k ∈ Finset.range (m + 1),
      charDeriv lam (fun τ y ↦ C k τ y * iteratedDeriv k F (I τ y)) t x +
        q t x * (C k t x * iteratedDeriv k F (I t x)) =
      shiftedCharDeriv lam q (C k) t x * iteratedDeriv k F (I t x) +
        (C k t x * charDeriv lam I t x) * iteratedDeriv (k + 1) F (I t x) := fun k hk ↦ by
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : charDeriv lam (fun τ y ↦ iteratedDeriv k F (I τ y)) t x =
        charDeriv lam I t x * iteratedDeriv (k + 1) F (I t x) := by
      rw [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, charDeriv_apply,
        timeDeriv_apply, spaceDeriv_apply, iteratedDeriv_succ]
      change deriv ((iteratedDeriv k F) ∘ fun τ ↦ I τ x) t +
        lam t x * deriv ((iteratedDeriv k F) ∘ I t) x = _
      rw [((hFk k hle).hasDerivAt.comp t (diffAt_t hI).hasDerivAt).deriv,
        ((hFk k hle).hasDerivAt.comp x (diffAt_x hI).hasDerivAt).deriv]; ring
    rw [charDeriv_mul (hC k hle) (hFI k hle), hch, shiftedCharDeriv_apply]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
    show (∑ k ∈ Finset.range (m + 1),
        shiftedCharDeriv lam q (C k) t x * iteratedDeriv k F (I t x)) =
      ∑ k ∈ Finset.range (m + 2),
        (if k ≤ m then shiftedCharDeriv lam q (C k) t x else 0) * iteratedDeriv k F (I t x) by
      rw [Finset.sum_range_succ (n := m + 1), ite_eq_right_iff.mpr (by omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left_iff.mpr fun h ↦
        False.elim (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))],
    show (∑ k ∈ Finset.range (m + 1),
        (C k t x * charDeriv lam I t x) * iteratedDeriv (k + 1) F (I t x)) =
      ∑ k ∈ Finset.range (m + 2),
        (if 1 ≤ k then C (k - 1) t x * charDeriv lam I t x else 0) * iteratedDeriv k F (I t x) by
      rw [Finset.sum_range_succ' _ (m + 1), ite_eq_right_iff.mpr (by omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.le_add_left 1 k)), Nat.add_sub_cancel],
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-rank Darboux–Laplace cascade representation (`\label{Repr}`, `main.tex` lines 138–145):
starting from $u_0 = A_0 T(I_1) + B_0 X(I_2)$ on open $\Omega$ with $\mathcal{D}_1 I_1 = 0$ and
$h_m \neq 0$, $n$ inverse cascade steps yield $C^2$ profile-independent coefficients $A_k, B_k$
($A_k = 0$ on $\Omega$ for $k \ge 1$) representing `laplaceIterStep` as `rankNCascadeAnsatz`. -/
theorem laplaceIterStep_rankN_representation (n : ℕ)
    {lam₁ A₀ B₀ I₁ I₂ : ℝ → ℝ → ℝ} {qSeq hSeq : ℕ → ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hlam₁ : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry lam₁) Ω)
    (hq : ∀ m < n, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry (qSeq m)) Ω)
    (hh : ∀ m < n, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry (hSeq m)) Ω)
    (hh_ne : ∀ m < n, ∀ p ∈ Ω, hSeq m p.1 p.2 ≠ 0)
    (hA₀ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry A₀) Ω)
    (hB₀ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry B₀) Ω)
    (hI₁ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry I₁) Ω)
    (hI₂ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry I₂) Ω)
    (hI₁_eq : ∀ p ∈ Ω, charDeriv lam₁ I₁ p.1 p.2 = 0) :
    ∃ A B : ℕ → ℝ → ℝ → ℝ,
      (∀ k ≤ n, ContDiffOn ℝ 2 (Function.uncurry (A k)) Ω ∧
        ContDiffOn ℝ 2 (Function.uncurry (B k)) Ω ∧ (1 ≤ k → ∀ p ∈ Ω, A k p.1 p.2 = 0)) ∧
      ∀ T X : ℝ → ℝ, ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) T →
        ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) X →
        ContDiffOn ℝ 2 (Function.uncurry
          (laplaceIterStep lam₁ qSeq hSeq n (rankZeroAnsatz A₀ B₀ I₁ I₂ T X))) Ω ∧
        ∀ p ∈ Ω, laplaceIterStep lam₁ qSeq hSeq n (rankZeroAnsatz A₀ B₀ I₁ I₂ T X) p.1 p.2 =
          rankNCascadeAnsatz n A B I₁ I₂ T X p.1 p.2 := by
  suffices hgen : ∀ m ≤ n, ∃ A B : ℕ → ℝ → ℝ → ℝ,
      (∀ k ≤ m, ContDiffOn ℝ (((n + 2 - m : ℕ) : WithTop ℕ∞)) (Function.uncurry (A k)) Ω ∧
        ContDiffOn ℝ (((n + 2 - m : ℕ) : WithTop ℕ∞)) (Function.uncurry (B k)) Ω ∧
        (1 ≤ k → ∀ p ∈ Ω, A k p.1 p.2 = 0)) ∧
      ∀ T X : ℝ → ℝ, ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) T →
        ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) X →
        ∀ p ∈ Ω, laplaceIterStep lam₁ qSeq hSeq m (rankZeroAnsatz A₀ B₀ I₁ I₂ T X) p.1 p.2 =
          rankNCascadeAnsatz m A B I₁ I₂ T X p.1 p.2 by
    obtain ⟨A, B, hAB, hrep⟩ := hgen n le_rfl
    rw [show (((n + 2 - n : ℕ) : WithTop ℕ∞)) = 2 by norm_num] at hAB
    refine ⟨A, B, hAB, fun T X hT hX ↦ ⟨?_, hrep T X hT hX⟩⟩
    have hsum : ∀ (C : ℕ → ℝ → ℝ → ℝ) (I : ℝ → ℝ → ℝ) (F : ℝ → ℝ),
        (∀ k ≤ n, ContDiffOn ℝ 2 (Function.uncurry (C k)) Ω) →
        ContDiffOn ℝ 2 (Function.uncurry I) Ω → ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) F →
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦
          ∑ k ∈ Finset.range (n + 1), C k p.1 p.2 * iteratedDeriv k F (I p.1 p.2)) Ω :=
      fun C I F hC hI hF ↦ ContDiffOn.sum fun k hk ↦ by
        have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h2le : (2 : WithTop ℕ∞) ≤ (((n + 2 - k : ℕ) : WithTop ℕ∞)) := by
          exact_mod_cast (by omega : 2 ≤ n + 2 - k)
        exact (hC k hle).mul
          (((contDiff_iteratedDeriv_le hF (by omega)).of_le h2le).comp_contDiffOn hI)
    exact ((hsum A I₁ T (fun k hk ↦ (hAB k hk).1) (hI₁.of_le (by norm_num)) hT).add
      (hsum B I₂ X (fun k hk ↦ (hAB k hk).2.1) (hI₂.of_le (by norm_num)) hX)).congr
      (hrep T X hT hX)
  intro m hm; induction m with
  | zero => exact ⟨fun _ ↦ A₀, fun _ ↦ B₀,
      fun k hk ↦ ⟨by simpa using hA₀, by simpa using hB₀, fun hk1 ↦ by omega⟩,
      fun T X _ _ ⟨t, x⟩ _ ↦ by simp [rankNCascadeAnsatz_apply, rankZeroAnsatz_apply]⟩
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    obtain ⟨A, B, hAB, hrep⟩ := ih (Nat.le_of_lt hm_lt); let r : ℕ := n + 2 - (m + 1)
    have hr_succ : n + 2 - m = r + 1 := by omega
    have hr_le : ((r : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
    have hr1_le : ((r + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_le.mpr (by omega)
    have hr_succ_le : ((r : ℕ) : WithTop ℕ∞) ≤ ((r + 1 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_le.mpr (Nat.le_succ r)
    have hlam_r := hlam₁.of_le hr_le; have hh_r := (hh m hm_lt).of_le hr_le
    let A' : ℕ → ℝ → ℝ → ℝ := fun k t x ↦
      if k = 0 then shiftedCharDeriv lam₁ (qSeq m) (A 0) t x / hSeq m t x else 0
    let B' : ℕ → ℝ → ℝ → ℝ := fun k t x ↦
      ((if k ≤ m then shiftedCharDeriv lam₁ (qSeq m) (B k) t x else 0) +
        (if 1 ≤ k then B (k - 1) t x * charDeriv lam₁ I₂ t x else 0)) / hSeq m t x
    have hcd_sh : ∀ {C : ℝ → ℝ → ℝ},
        ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry C) Ω →
        ContDiffOn ℝ r (Function.uncurry (shiftedCharDeriv lam₁ (qSeq m) C)) Ω := fun hC ↦ by
      rw [shiftedCharDeriv_def]; exact (contDiffOn_charDeriv_of_isOpen hΩ hlam_r hC).add
        (((hq m hm_lt).of_le hr_le).mul (hC.of_le hr_succ_le))
    refine ⟨A', B', fun k hk ↦ ⟨?_, ?_, fun hk1 _ _ ↦ by simp [A', show k ≠ 0 by omega]⟩,
      fun T X hT hX ⟨t, x⟩ hp ↦ ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0; have hc := (hAB 0 (Nat.zero_le m)).1; rw [hr_succ] at hc
        exact (hcd_sh hc).div hh_r (hh_ne m hm_lt)
      · rw [show Function.uncurry (A' k) = fun _ ↦ 0 from by ext ⟨τ, y⟩; simp [A', hk0]]
        exact contDiffOn_const
    · have h1 : ContDiffOn ℝ r (fun p : ℝ × ℝ ↦
          if k ≤ m then shiftedCharDeriv lam₁ (qSeq m) (B k) p.1 p.2 else 0) Ω := by
        split_ifs with hkm <;> [exact (by
          have hc := (hAB k hkm).2.1; rw [hr_succ] at hc; exact hcd_sh hc);
          exact contDiffOn_const]
      have h2 : ContDiffOn ℝ r (fun p : ℝ × ℝ ↦
          if 1 ≤ k then B (k - 1) p.1 p.2 * charDeriv lam₁ I₂ p.1 p.2 else 0) Ω := by
        split_ifs with hk1 <;> [exact (by
          have hc := (hAB (k - 1) (by omega)).2.1; rw [hr_succ] at hc
          exact (hc.of_le hr_succ_le).mul
            (contDiffOn_charDeriv_of_isOpen hΩ hlam_r (hI₂.of_le hr1_le)));
          exact contDiffOn_const]
      exact (h1.add h2).div hh_r (hh_ne m hm_lt)
    · rw [laplaceIterStep_succ, laplaceTransformStep_apply,
        shiftedCharDeriv_congr_of_eqOn hΩ hp (hrep T X hT hX)]
      have h1_pos : (((n + 2 - m : ℕ) : WithTop ℕ∞)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1_le : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (by omega)
      have hAdiff : ∀ k ≤ m, DifferentiableAt ℝ (Function.uncurry (A k)) (t, x) := fun k hk ↦
        ((hAB k hk).1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt h1_pos
      have hBdiff : ∀ k ≤ m, DifferentiableAt ℝ (Function.uncurry (B k)) (t, x) := fun k hk ↦
        ((hAB k hk).2.1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt h1_pos
      obtain ⟨hsA_d, hsA_eq⟩ := shiftedCharDeriv_sum_iteratedDeriv (lam := lam₁) (q := qSeq m)
        hAdiff ((hI₁.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))
        (hT.of_le hm1_le)
      obtain ⟨hsB_d, hsB_eq⟩ := shiftedCharDeriv_sum_iteratedDeriv (lam := lam₁) (q := qSeq m)
        hBdiff ((hI₂.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))
        (hX.of_le hm1_le)
      have hsplit : shiftedCharDeriv lam₁ (qSeq m) (rankNCascadeAnsatz m A B I₁ I₂ T X) t x =
          shiftedCharDeriv lam₁ (qSeq m) (fun τ y ↦ ∑ k ∈ Finset.range (m + 1),
              A k τ y * iteratedDeriv k T (I₁ τ y)) t x + shiftedCharDeriv lam₁ (qSeq m)
            (fun τ y ↦ ∑ k ∈ Finset.range (m + 1), B k τ y * iteratedDeriv k X (I₂ τ y)) t x := by
        rw [rankNCascadeAnsatz_def, shiftedCharDeriv_apply, shiftedCharDeriv_apply,
          shiftedCharDeriv_apply, charDeriv_add hsA_d hsB_d]; ring
      rw [hsplit, hsA_eq, hsB_eq, add_div, Finset.sum_div, Finset.sum_div,
        rankNCascadeAnsatz_apply]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        (Finset.sum_congr rfl fun k _ ↦ by dsimp [B']; ring)
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [A', ↓reduceIte, Nat.zero_le, show ¬ (1 ≤ 0) by omega, add_zero]; ring
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        simp only [A', hk0, ↓reduceIte, hk1, hI₁_eq (t, x) hp, mul_zero, add_zero, zero_mul]
        by_cases hkm : k ≤ m
        · simp only [hkm, ↓reduceIte]
          rw [shiftedCharDeriv_congr_of_eqOn hΩ hp (g := fun _ _ ↦ 0) ((hAB k hkm).2.2 hk1)]
          simp [shiftedCharDeriv_apply, charDeriv_apply, timeDeriv_apply, spaceDeriv_apply]
        · simp [hkm]

private lemma shiftedCharDeriv_comm_eq {lam₁ lam₂ s₁ q₀ h₀ sTil q₁ h₁ v : ℝ → ℝ → ℝ} {t x : ℝ}
    (hv : ContDiffAt ℝ 2 (Function.uncurry v) (t, x))
    (hlam₁ : DifferentiableAt ℝ (Function.uncurry lam₁) (t, x))
    (hlam₂ : DifferentiableAt ℝ (Function.uncurry lam₂) (t, x))
    (hs₁ : DifferentiableAt ℝ (Function.uncurry s₁) (t, x))
    (hq₁ : DifferentiableAt ℝ (Function.uncurry q₁) (t, x))
    (h1 : s₁ t x + q₀ t x = sTil t x + q₁ t x)
    (h2 : charDeriv lam₁ lam₂ t x + s₁ t x * lam₁ t x + q₀ t x * lam₂ t x =
      charDeriv lam₂ lam₁ t x + sTil t x * lam₁ t x + q₁ t x * lam₂ t x)
    (h3 : charDeriv lam₁ s₁ t x + s₁ t x * q₀ t x - h₀ t x =
      charDeriv lam₂ q₁ t x + sTil t x * q₁ t x - h₁ t x) :
    shiftedCharDeriv lam₁ q₀ (shiftedCharDeriv lam₂ s₁ v) t x - h₀ t x * v t x =
      shiftedCharDeriv lam₂ sTil (shiftedCharDeriv lam₁ q₁ v) t x - h₁ t x * v t x := by
  let c₁ : ℝ → ℝ → ℝ := fun τ y ↦ charDeriv lam₁ s₁ τ y + s₁ τ y * q₀ τ y - h₀ τ y
  let c₂ : ℝ → ℝ → ℝ := fun τ y ↦ charDeriv lam₂ q₁ τ y + q₁ τ y * sTil τ y - h₁ τ y
  have hl : laplaceInvariant lam₁ s₁ q₀ c₁ t x = h₀ t x := by simp [c₁]
  have hr : laplaceInvariant lam₂ q₁ sTil c₂ t x = h₁ t x := by simp [c₂]
  rw [← hl, shiftedCharDeriv_comp_sub_laplaceInvariant (hv.differentiableAt (by norm_num)) hs₁
      (diffAt_charDeriv hv hlam₂), charDeriv_charDeriv hv hlam₂, ← hr,
    shiftedCharDeriv_comp_sub_laplaceInvariant (hv.differentiableAt (by norm_num)) hq₁
      (diffAt_charDeriv hv hlam₁), charDeriv_charDeriv hv hlam₁]
  simp only [charDeriv_apply] at h2 ⊢
  linear_combination timeDeriv v t x * h1 + spaceDeriv v t x * h2 +
    v t x * (by dsimp only [c₁, c₂]; linarith [h3] : c₁ t x = c₂ t x)

/-- Soundness of $n$-step Darboux–Laplace cascade (`main.tex` lines 136–142): if $u_0$ solves the
bottom cascade equation on open $\Omega$ and $(s_m, q_m, h_m)_{m < n}$ satisfy the cascade step
relations, then `laplaceIterStep lam₁ qSeq hSeq n u₀` solves `\label{utt}` on $\Omega$. -/
theorem isHyperbolicSolutionOn_laplaceIterStep (n : ℕ)
    {a₁₁ a₀₂ a₁ a₂ a₀ lam₁ lam₂ u₀ : ℝ → ℝ → ℝ}
    {sSeq qSeq hSeq : ℕ → ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (ha₁₁ : ∀ p ∈ Ω, a₁₁ p.1 p.2 = lam₁ p.1 p.2 + lam₂ p.1 p.2)
    (ha₀₂ : ∀ p ∈ Ω, a₀₂ p.1 p.2 = lam₁ p.1 p.2 * lam₂ p.1 p.2)
    (hne : ∀ p ∈ Ω, lam₁ p.1 p.2 ≠ lam₂ p.1 p.2)
    (hlam₁ : DifferentiableOn ℝ (Function.uncurry lam₁) Ω)
    (hlam₂ : DifferentiableOn ℝ (Function.uncurry lam₂) Ω)
    (hs_top : sSeq n = charCoeffS1 lam₁ lam₂ a₁ a₂)
    (hq_top : ∀ m, m + 1 = n → qSeq m = charCoeffQ1 lam₁ lam₂ a₁ a₂)
    (hh_top : ∀ m, m + 1 = n → hSeq m =
      laplaceInvariant lam₁ (charCoeffS1 lam₁ lam₂ a₁ a₂) (charCoeffQ1 lam₁ lam₂ a₁ a₂) a₀)
    (hs_diff : DifferentiableOn ℝ (Function.uncurry (charCoeffS1 lam₁ lam₂ a₁ a₂)) Ω)
    (hs_seq_diff : ∀ m, m + 1 < n → DifferentiableOn ℝ (Function.uncurry (sSeq (m + 1))) Ω)
    (hq_seq_diff : ∀ m, m + 1 < n → DifferentiableOn ℝ (Function.uncurry (qSeq (m + 1))) Ω)
    (hh_diff : ∀ m < n, DifferentiableOn ℝ (Function.uncurry (hSeq m)) Ω)
    (hh_ne : ∀ m < n, ∀ p ∈ Ω, hSeq m p.1 p.2 ≠ 0)
    (hstep_sum : ∀ m, m + 1 < n → ∀ p ∈ Ω, sSeq (m + 1) p.1 p.2 + qSeq m p.1 p.2 =
      sSeq (m + 2) p.1 p.2 - charDeriv lam₂ (hSeq (m + 1)) p.1 p.2 / hSeq (m + 1) p.1 p.2 +
        qSeq (m + 1) p.1 p.2)
    (hstep_char : ∀ m, m + 1 < n → ∀ p ∈ Ω,
      charDeriv lam₁ lam₂ p.1 p.2 + sSeq (m + 1) p.1 p.2 * lam₁ p.1 p.2 +
        qSeq m p.1 p.2 * lam₂ p.1 p.2 = charDeriv lam₂ lam₁ p.1 p.2 + (sSeq (m + 2) p.1 p.2 -
          charDeriv lam₂ (hSeq (m + 1)) p.1 p.2 / hSeq (m + 1) p.1 p.2) * lam₁ p.1 p.2 +
        qSeq (m + 1) p.1 p.2 * lam₂ p.1 p.2)
    (hstep_inv : ∀ m, m + 1 < n → ∀ p ∈ Ω,
      charDeriv lam₁ (sSeq (m + 1)) p.1 p.2 + sSeq (m + 1) p.1 p.2 * qSeq m p.1 p.2 -
        hSeq m p.1 p.2 = charDeriv lam₂ (qSeq (m + 1)) p.1 p.2 + (sSeq (m + 2) p.1 p.2 -
          charDeriv lam₂ (hSeq (m + 1)) p.1 p.2 / hSeq (m + 1) p.1 p.2) *
          qSeq (m + 1) p.1 p.2 - hSeq (m + 1) p.1 p.2)
    (hf₀_diff : 0 < n →
      DifferentiableOn ℝ (Function.uncurry (shiftedCharDeriv lam₁ (qSeq 0) u₀)) Ω)
    (hbase : if n = 0 then IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ u₀ Ω
      else ∀ p ∈ Ω, shiftedCharDeriv lam₂
        (fun τ y ↦ sSeq 1 τ y - charDeriv lam₂ (hSeq 0) τ y / hSeq 0 τ y)
        (shiftedCharDeriv lam₁ (qSeq 0) u₀) p.1 p.2 - hSeq 0 p.1 p.2 * u₀ p.1 p.2 = 0)
    (hv_c2 : ∀ m < n,
      ContDiffOn ℝ 2 (Function.uncurry (laplaceIterStep lam₁ qSeq hSeq (m + 1) u₀)) Ω) :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ (laplaceIterStep lam₁ qSeq hSeq n u₀) Ω := by
  rcases n with _ | k
  · simpa using hbase
  · simp only [Nat.succ_ne_zero, ↓reduceIte] at hbase
    have hd := fun {f : ℝ → ℝ → ℝ} (hf : DifferentiableOn ℝ (Function.uncurry f) Ω)
      {p : ℝ × ℝ} (hp : p ∈ Ω) ↦ hf.differentiableAt (hΩ.mem_nhds hp)
    have hind : ∀ m ≤ k, ∀ p ∈ Ω, shiftedCharDeriv lam₁ (qSeq m) (shiftedCharDeriv lam₂
        (sSeq (m + 1)) (laplaceIterStep lam₁ qSeq hSeq (m + 1) u₀)) p.1 p.2 -
        hSeq m p.1 p.2 * laplaceIterStep lam₁ qSeq hSeq (m + 1) u₀ p.1 p.2 = 0 := by
      intro m hm; induction m with
      | zero => exact (laplaceCascade_converse hΩ (hh_diff 0 (Nat.zero_lt_succ k))
          (hh_ne 0 (Nat.zero_lt_succ k)) (hf₀_diff (Nat.zero_lt_succ k)) hbase).2
      | succ m ih =>
        have hm_lt : m + 1 < k + 1 := Nat.succ_lt_succ (Nat.lt_of_succ_le hm)
        have hv_m := hv_c2 m (Nat.lt_trans (Nat.lt_succ_self m) hm_lt)
        have hca := fun {p : ℝ × ℝ} (hp : p ∈ Ω) ↦ hv_m.contDiffAt (hΩ.mem_nhds hp)
        have hf_m : DifferentiableOn ℝ (Function.uncurry (shiftedCharDeriv lam₁ (qSeq (m + 1))
            (laplaceIterStep lam₁ qSeq hSeq (m + 1) u₀))) Ω := by
          rw [shiftedCharDeriv_def]; exact fun ⟨t, x⟩ hp ↦ ((diffAt_charDeriv (hca hp)
            (hd hlam₁ hp)).fun_add ((hd (hq_seq_diff m hm_lt) hp).fun_mul
              ((hca hp).differentiableAt (by norm_num)))).differentiableWithinAt
        exact (laplaceCascade_converse hΩ (hh_diff (m + 1) hm_lt) (hh_ne (m + 1) hm_lt) hf_m
          fun ⟨t, x⟩ hp ↦ (shiftedCharDeriv_comm_eq (hca hp) (hd hlam₁ hp) (hd hlam₂ hp)
            (hd (hs_seq_diff m hm_lt) hp) (hd (hq_seq_diff m hm_lt) hp) (hstep_sum m hm_lt _ hp)
            (hstep_char m hm_lt _ hp) (hstep_inv m hm_lt _ hp)).symm.trans
            (ih (Nat.le_of_succ_le hm) (t, x) hp)).2
    have htop := hind k le_rfl; rw [hs_top, hq_top k rfl, hh_top k rfl] at htop
    have hu_c2 := hv_c2 k (Nat.lt_succ_self k); rw [isHyperbolicSolutionOn_iff]
    exact ⟨hu_c2, fun ⟨t, x⟩ hp ↦ by
      rw [hyperbolicOp_eq_factorized1 (ha₁₁ _ hp) (ha₀₂ _ hp) (hne _ hp)
        (hu_c2.contDiffAt (hΩ.mem_nhds hp)) (hd hlam₂ hp) (hd hs_diff hp)]; exact htop _ hp⟩

end CascadeTransform

/-! ### 6. Inhomogeneous Wave Equation $u_{tt} = K^2(x) u_{xx}$ and $h = 0$ -/

section WaveEquationInvariants

/-- First characteristic form (`main.tex` line 155) of $u_{tt} - K^2(x) u_{xx}$. -/
theorem waveOp_eq_charForm1 {K : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hK : DifferentiableAt ℝ K x) :
    charDeriv (fun _ y ↦ K y) (charDeriv (fun _ y ↦ -K y) u) t x +
        deriv K x / 2 * (charDeriv (fun _ y ↦ K y) u t x - charDeriv (fun _ y ↦ -K y) u t x) =
      timeDeriv2 u t x - K x ^ 2 * spaceDeriv2 u t x := by
  have hdneg : deriv (fun y ↦ -K y) x = -deriv K x := hK.hasDerivAt.fun_neg.deriv
  rw [charDeriv_charDeriv hu (hK.comp (t, x) differentiableAt_snd).fun_neg]
  simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, deriv_const, hdneg]; ring

/-- Second characteristic form (`main.tex` line 157) of $u_{tt} - K^2(x) u_{xx}$. -/
theorem waveOp_eq_charForm2 {K : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hK : DifferentiableAt ℝ K x) :
    charDeriv (fun _ y ↦ -K y) (charDeriv (fun _ y ↦ K y) u) t x +
        deriv K x / 2 * (charDeriv (fun _ y ↦ K y) u t x - charDeriv (fun _ y ↦ -K y) u t x) =
      timeDeriv2 u t x - K x ^ 2 * spaceDeriv2 u t x := by
  rw [charDeriv_charDeriv hu (hK.comp (t, x) differentiableAt_snd)]
  simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, deriv_const]; ring

/-- First Laplace invariant $h$ (`main.tex` lines 160–161) of $u_{tt} = K^2(x) u_{xx}$. -/
theorem wave_laplaceInvariant_left {K : ℝ → ℝ} {t x : ℝ} (hK' : DifferentiableAt ℝ (deriv K) x) :
    laplaceInvariant (fun _ y ↦ K y) (fun _ y ↦ deriv K y / 2)
      (fun _ y ↦ -(deriv K y / 2)) (fun _ _ ↦ 0) t x = waveLaplaceInvariant K x := by
  rw [laplaceInvariant_apply, charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, deriv_const,
    (hK'.hasDerivAt.div_const 2).deriv, waveLaplaceInvariant_apply]; ring

/-- Second Laplace invariant $k$ (`main.tex` lines 160–161) of $u_{tt} = K^2(x) u_{xx}$. -/
theorem wave_laplaceInvariant_right {K : ℝ → ℝ} {t x : ℝ} (hK' : DifferentiableAt ℝ (deriv K) x) :
    laplaceInvariant (fun _ y ↦ -K y) (fun _ y ↦ -(deriv K y / 2))
      (fun _ y ↦ deriv K y / 2) (fun _ _ ↦ 0) t x = waveLaplaceInvariant K x := by
  rw [laplaceInvariant_apply, charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, deriv_const,
    (hK'.hasDerivAt.div_const 2).fun_neg.deriv, waveLaplaceInvariant_apply]; ring

private lemma deriv_sq_affine (m₁ m₂ x : ℝ) :
    deriv (fun z ↦ (m₁ * z + m₂) ^ 2) x = 2 * m₁ * (m₁ * x + m₂) := by
  have h1 : HasDerivAt (fun z ↦ m₁ * z + m₂) m₁ x := by
    simpa using ((hasDerivAt_id' x).const_mul m₁).add_const m₂
  convert (h1.pow 2).deriv using 1; ring

private lemma deriv2_sq_affine (m₁ m₂ x : ℝ) :
    deriv (deriv fun z ↦ (m₁ * z + m₂) ^ 2) x = 2 * m₁ ^ 2 := by
  rw [show (deriv fun z ↦ (m₁ * z + m₂) ^ 2) = fun y ↦ 2 * m₁ * (m₁ * y + m₂) from
    funext (deriv_sq_affine m₁ m₂)]
  have h1 : HasDerivAt (fun y ↦ m₁ * y + m₂) m₁ x := by
    simpa using ((hasDerivAt_id' x).const_mul m₁).add_const m₂
  convert (h1.const_mul (2 * m₁)).deriv using 1; ring

private lemma waveLaplaceInvariant_neg (K : ℝ → ℝ) (x : ℝ) :
    waveLaplaceInvariant (fun y ↦ -K y) x = waveLaplaceInvariant K x := by
  have hd1 : deriv (fun y ↦ -K y) = fun y ↦ -deriv K y := funext fun _ ↦ deriv.neg
  have hd2 : deriv (deriv fun y ↦ -K y) x = -deriv (deriv K) x := by rw [hd1]; exact deriv.neg
  rw [waveLaplaceInvariant_apply, waveLaplaceInvariant_apply, hd2, congrFun hd1 x]; ring

/-- Every quadratic profile $K(x) = (m_1 x + m_2)^2$ satisfies `waveLaplaceInvariant K x = 0`
(`main.tex` lines 162–164). -/
theorem waveLaplaceInvariant_sq_affine (m₁ m₂ x : ℝ) :
    waveLaplaceInvariant (fun y ↦ (m₁ * y + m₂) ^ 2) x = 0 := by
  rw [waveLaplaceInvariant_apply, deriv2_sq_affine, deriv_sq_affine]; ring

/-- Every negated quadratic profile $K(x) = -(m_1 x + m_2)^2$ satisfies
`waveLaplaceInvariant K x = 0`. -/
theorem waveLaplaceInvariant_neg_sq_affine (m₁ m₂ x : ℝ) :
    waveLaplaceInvariant (fun y ↦ -((m₁ * y + m₂) ^ 2)) x = 0 := by
  rw [waveLaplaceInvariant_neg, waveLaplaceInvariant_sq_affine]

private lemma eq_sq_affine_of_waveLaplaceInvariant_pos {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {K : ℝ → ℝ} (hK : ContDiffOn ℝ 2 K I)
    (hK_pos : ∀ x ∈ I, 0 < K x) (hinv : ∀ x ∈ I, waveLaplaceInvariant K x = 0) :
    ∃ m₁ m₂ : ℝ, ∀ x ∈ I, K x = (m₁ * x + m₂) ^ 2 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, fun _ hx ↦ False.elim hx⟩
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (K x)
  have hf_c2 : ContDiffOn ℝ 2 f I := fun x hx ↦
    ((Real.contDiffAt_sqrt (hK_pos x hx).ne').comp x
      (hK.contDiffAt (hI_open.mem_nhds hx))).contDiffWithinAt
  have hdf1 : ∀ x ∈ I, deriv K x = 2 * f x * deriv f x := fun x hx ↦ by
    have hev : K =ᶠ[nhds x] fun y ↦ f y ^ 2 := Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx)
      fun y hy ↦ (Real.sq_sqrt (hK_pos y hy).le).symm
    rw [hev.deriv_eq]; convert (((hf_c2.contDiffAt (hI_open.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt.pow 2).deriv using 1; ring
  have hf'' : ∀ x ∈ I, deriv (deriv f) x = 0 := fun x hx ↦ by
    have hev : deriv K =ᶠ[nhds x] fun y ↦ 2 * f y * deriv f y :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) fun y hy ↦ hdf1 y hy
    have hfx := (hf_c2.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)
    have hdfx := ((hf_c2.contDiffAt (hI_open.mem_nhds hx)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
    have hd2 : deriv (deriv K) x = 2 * deriv f x ^ 2 + 2 * f x * deriv (deriv f) x := by
      rw [hev.deriv_eq]
      convert ((hfx.hasDerivAt.const_mul 2).fun_mul hdfx.hasDerivAt).deriv using 1; ring
    have h0 := hinv x hx
    rw [waveLaplaceInvariant_apply, hdf1 x hx, hd2, ← Real.sq_sqrt (hK_pos x hx).le] at h0
    exact (mul_eq_zero.mp (by linarith : f x ^ 3 * deriv (deriv f) x = 0)).resolve_left
      (pow_ne_zero 3 (Real.sqrt_pos.mpr (hK_pos x hx)).ne')
  have hm₁ : ∀ x ∈ I, deriv f x = deriv f x₀ := fun x hx ↦
    hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
      ((hf_c2.deriv_of_isOpen hI_open (m := 1) (by norm_num)).differentiableOn (by norm_num))
      (fun y hy ↦ hf'' y hy) hx hx₀
  set m₁ := deriv f x₀; have hg_const : ∀ x ∈ I, f x - m₁ * x = f x₀ - m₁ * x₀ := fun x hx ↦
    hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
      ((hf_c2.differentiableOn (by norm_num)).fun_sub
        (differentiable_id.const_mul m₁).differentiableOn)
      (fun y hy ↦ by
        have hfy : HasDerivAt f m₁ y := by
          rw [← hm₁ y hy]
          exact ((hf_c2.contDiffAt (hI_open.mem_nhds hy)).differentiableAt
            (by norm_num)).hasDerivAt
        have hl : HasDerivAt (fun z ↦ m₁ * z) m₁ y := by
          simpa using (hasDerivAt_id' y).const_mul m₁
        simpa using (hfy.fun_sub hl).deriv) hx hx₀
  refine ⟨m₁, f x₀ - m₁ * x₀, fun x hx ↦ ?_⟩; rw [← Real.sq_sqrt (hK_pos x hx).le,
    show Real.sqrt (K x) = m₁ * x + (f x₀ - m₁ * x₀) by linarith [hg_const x hx]]

/-- Complete $h = 0$ classification (`main.tex` lines 162–164) for strictly positive $C^2$
profiles $K > 0$ on an open convex set $I \subseteq \mathbb{R}$. -/
theorem waveLaplaceInvariant_eq_zero_iff_pos {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {K : ℝ → ℝ} (hK : ContDiffOn ℝ 2 K I) (hK_pos : ∀ x ∈ I, 0 < K x) :
    (∀ x ∈ I, waveLaplaceInvariant K x = 0) ↔ ∃ m₁ m₂ : ℝ, ∀ x ∈ I, K x = (m₁ * x + m₂) ^ 2 := by
  refine ⟨eq_sq_affine_of_waveLaplaceInvariant_pos hI_open hI_conv hK hK_pos, ?_⟩
  rintro ⟨m₁, m₂, hKm⟩ x hx; have hev := Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) hKm
  rw [waveLaplaceInvariant_apply, hKm x hx, hev.deriv_eq, hev.deriv.deriv_eq,
    deriv2_sq_affine, deriv_sq_affine]; ring

/-- Complete sign-unrestricted classification on open convex $I$ when $K(x) \neq 0$ on $I$:
`waveLaplaceInvariant K = 0` on $I$ iff $K(x) = \pm (m_1 x + m_2)^2$. -/
theorem waveLaplaceInvariant_eq_zero_iff_ne_zero {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {K : ℝ → ℝ} (hK : ContDiffOn ℝ 2 K I) (hK_ne : ∀ x ∈ I, K x ≠ 0) :
    (∀ x ∈ I, waveLaplaceInvariant K x = 0) ↔ ∃ m₁ m₂ : ℝ,
      (∀ x ∈ I, K x = (m₁ * x + m₂) ^ 2) ∨ (∀ x ∈ I, K x = -((m₁ * x + m₂) ^ 2)) := by
  refine ⟨fun hinv ↦ ?_, fun ⟨m₁, m₂, hm⟩ x hx ↦ ?_⟩
  · have hord :=
      isPreconnected_iff_ordConnected.mp (hI_conv.isPreconnected.image K hK.continuousOn)
    have hsign : (∀ x ∈ I, 0 < K x) ∨ (∀ x ∈ I, K x < 0) := by
      by_contra h; push Not at h; obtain ⟨⟨x, hx, hKx⟩, ⟨y, hy, hKy⟩⟩ := h
      obtain ⟨z, hz, hKz⟩ := hord.out (mem_image_of_mem K hx) (mem_image_of_mem K hy) ⟨hKx, hKy⟩
      exact hK_ne z hz hKz
    rcases hsign with hpos | hneg
    · obtain ⟨m₁, m₂, hm⟩ := eq_sq_affine_of_waveLaplaceInvariant_pos hI_open hI_conv hK hpos hinv
      exact ⟨m₁, m₂, Or.inl hm⟩
    · obtain ⟨m₁, m₂, hm⟩ := eq_sq_affine_of_waveLaplaceInvariant_pos hI_open hI_conv hK.neg
        (fun x hx ↦ neg_pos.mpr (hneg x hx))
        fun x hx ↦ by rw [waveLaplaceInvariant_neg, hinv x hx]
      exact ⟨m₁, m₂, Or.inr fun x hx ↦ by linarith [hm x hx]⟩
  · rcases hm with hm | hm
    · have hev := Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) hm
      rw [waveLaplaceInvariant_apply, hm x hx, hev.deriv_eq, hev.deriv.deriv_eq,
        deriv2_sq_affine, deriv_sq_affine]; ring
    · have hev := Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) hm
      have h0 := waveLaplaceInvariant_neg_sq_affine m₁ m₂ x
      rw [waveLaplaceInvariant_apply] at h0 ⊢; rw [hm x hx, hev.deriv_eq, hev.deriv.deriv_eq]
      exact h0

private lemma isOpen_pos_set {I : Set ℝ} (hI_open : IsOpen I) {K : ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 K I) : IsOpen {x ∈ I | 0 < K x} :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨hxI, hxpos⟩ ↦ Filter.inter_mem (hI_open.mem_nhds hxI)
    ((hK.contDiffAt (hI_open.mem_nhds hxI)).continuousAt.eventually (isOpen_Ioi.mem_nhds hxpos))

private lemma eq_sq_on_pos_comp {I : Set ℝ} (hI_open : IsOpen I) {K : ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 K I) (hinv : ∀ x ∈ I, waveLaplaceInvariant K x = 0) (x₀ : ℝ) :
    ∃ m₁ m₂ : ℝ, ∀ x ∈ connectedComponentIn {x ∈ I | 0 < K x} x₀, K x = (m₁ * x + m₂) ^ 2 := by
  have hsub := connectedComponentIn_subset {x ∈ I | 0 < K x} x₀
  exact eq_sq_affine_of_waveLaplaceInvariant_pos (isOpen_pos_set hI_open hK).connectedComponentIn
    (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).convex
    (hK.mono fun x hx ↦ (hsub hx).1) (fun x hx ↦ (hsub hx).2) fun x hx ↦ hinv x (hsub hx).1

private lemma deriv_sq_on_open {U : Set ℝ} (hU : IsOpen U) {K : ℝ → ℝ} {m₁ m₂ : ℝ}
    (hK : ∀ x ∈ U, K x = (m₁ * x + m₂) ^ 2) {x : ℝ} (hx : x ∈ U) :
    deriv K x = 2 * m₁ * (m₁ * x + m₂) ∧ deriv (deriv K) x = 2 * m₁ ^ 2 :=
  ⟨by rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hK).deriv_eq, deriv_sq_affine],
    by rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hK).deriv.deriv_eq, deriv2_sq_affine]⟩

private lemma pos_of_deriv2_pos {I : Set ℝ} (hI_open : IsOpen I) {K : ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 K I) {c δ : ℝ} (hδ : 0 < δ) (hKc : K c = 0) (hdKc : deriv K c = 0)
    (hIoo : ∀ ⦃z : ℝ⦄, z ∈ Ioo (c - δ) (c + δ) → z ∈ I ∧ 0 < deriv (deriv K) z)
    {y : ℝ} (hy : y ∈ Ioo (c - δ) (c + δ)) (hyne : y ≠ c) : y ∈ {x ∈ I | 0 < K x} := by
  have hK'c := (hK.deriv_of_isOpen hI_open (m := 1) (by norm_num)).continuousOn
  refine ⟨(hIoo hy).1, ?_⟩
  rcases hyne.lt_or_gt with hyc | hcy
  · have hsub : Icc y c ⊆ I := fun z hz ↦ (hIoo ⟨by linarith [hy.1, hz.1], by linarith [hz.2]⟩).1
    have hm1 := strictMonoOn_of_deriv_pos (convex_Icc y c) (hK'c.mono hsub) fun z hz ↦ by
      rw [interior_Icc] at hz; exact (hIoo ⟨by linarith [hy.1, hz.1], by linarith [hz.2]⟩).2
    have hm2 := strictAntiOn_of_deriv_neg (convex_Icc y c) (hK.continuousOn.mono hsub) fun z hz ↦
      by rw [interior_Icc] at hz
         have := hm1 ⟨hz.1.le, hz.2.le⟩ ⟨hyc.le, le_rfl⟩ hz.2; rwa [hdKc] at this
    have hKy := hm2 ⟨le_rfl, hyc.le⟩ ⟨hyc.le, le_rfl⟩ hyc; rwa [hKc] at hKy
  · have hsub : Icc c y ⊆ I := fun z hz ↦ (hIoo ⟨by linarith [hz.1], by linarith [hy.2, hz.2]⟩).1
    have hm1 := strictMonoOn_of_deriv_pos (convex_Icc c y) (hK'c.mono hsub) fun z hz ↦ by
      rw [interior_Icc] at hz; exact (hIoo ⟨by linarith [hz.1], by linarith [hy.2, hz.2]⟩).2
    have hm2 := strictMonoOn_of_deriv_pos (convex_Icc c y) (hK.continuousOn.mono hsub) fun z hz ↦
      by rw [interior_Icc] at hz
         have := hm1 ⟨le_rfl, hcy.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1; rwa [hdKc] at this
    have hKy := hm2 ⟨le_rfl, hcy.le⟩ ⟨hcy.le, le_rfl⟩ hcy; rwa [hKc] at hKy

/-- Complete classification (`main.tex` lines 162–164) for nonnegative $C^2$ profiles $K \ge 0$ on
an open convex set $I \subseteq \mathbb{R}$: `waveLaplaceInvariant K = 0` on $I$ iff
$K(x) = (m_1 x + m_2)^2$ on $I$ for some $m_1, m_2 \in \mathbb{R}$. -/
theorem waveLaplaceInvariant_eq_zero_iff_nonneg {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {K : ℝ → ℝ} (hK : ContDiffOn ℝ 2 K I) (hK_nonneg : ∀ x ∈ I, 0 ≤ K x) :
    (∀ x ∈ I, waveLaplaceInvariant K x = 0) ↔ ∃ m₁ m₂ : ℝ, ∀ x ∈ I, K x = (m₁ * x + m₂) ^ 2 := by
  refine ⟨fun hinv ↦ ?_, fun ⟨m₁, m₂, hKm⟩ x hx ↦ ?_⟩
  · by_cases hzero : ∀ x ∈ I, K x = 0
    · exact ⟨0, 0, fun x hx ↦ by simp [hzero x hx]⟩
    push Not at hzero; obtain ⟨x₀, hx₀, hKx₀_ne⟩ := hzero
    let P : Set ℝ := {x ∈ I | 0 < K x}; have hP_open : IsOpen P := isOpen_pos_set hI_open hK
    have hx₀C : x₀ ∈ connectedComponentIn P x₀ :=
      mem_connectedComponentIn ⟨hx₀, lt_of_le_of_ne (hK_nonneg x₀ hx₀) hKx₀_ne.symm⟩
    obtain ⟨m₁, m₂, hCm⟩ := eq_sq_on_pos_comp hI_open hK hinv x₀
    have : PreconnectedSpace I := Subtype.preconnectedSpace hI_conv.isPreconnected
    have hK'c := (hK.deriv_of_isOpen hI_open (m := 1) (by norm_num)).continuousOn
    have hK''c := ((hK.deriv_of_isOpen hI_open (m := 1) (by norm_num)).deriv_of_isOpen hI_open
      (m := 0) (by norm_num)).continuousOn
    by_cases hm₁0 : m₁ = 0
    · let T : Set I := {x : I | K x.1 = m₂ ^ 2 ∧ deriv K x.1 = 0}
      have hm₂_pos : 0 < m₂ ^ 2 := by
        have := hCm x₀ hx₀C; rw [hm₁0, zero_mul, zero_add] at this
        linarith [lt_of_le_of_ne (hK_nonneg x₀ hx₀) hKx₀_ne.symm]
      have hT_cl : IsClosed T := (isClosed_eq
        (hK.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2)
        continuous_const).inter
        (isClosed_eq (hK'c.comp_continuous continuous_subtype_val fun x ↦ x.2) continuous_const)
      have hT_op : IsOpen T := isOpen_iff_mem_nhds.mpr fun ⟨c, hcI⟩ ⟨hcK, hcK'⟩ ↦ by
        obtain ⟨n₁, n₂, hCn⟩ := eq_sq_on_pos_comp hI_open hK hinv c
        have hCc := hP_open.connectedComponentIn (x := c)
        have hcc : c ∈ connectedComponentIn P c := mem_connectedComponentIn ⟨hcI, hcK ▸ hm₂_pos⟩
        have hnc0 : n₁ * c + n₂ ≠ 0 := fun h ↦ by have := hCn c hcc; rw [h] at this; linarith
        have hn₁0 : n₁ = 0 := by
          have := (deriv_sq_on_open hCc hCn hcc).1; rw [hcK'] at this
          rcases mul_eq_zero.mp this.symm with h | h <;> [linarith; exact False.elim (hnc0 h)]
        have hn₂_sq : n₂ ^ 2 = m₂ ^ 2 := by simpa [hn₁0] using (hCn c hcc).symm.trans hcK
        exact Filter.mem_of_superset ((hCc.preimage continuous_subtype_val).mem_nhds hcc)
          fun ⟨y, _⟩ hy ↦ ⟨by simpa [hn₁0, hn₂_sq] using hCn y hy,
            by simpa [hn₁0] using (deriv_sq_on_open hCc hCn hy).1⟩
      have hx₀T : (⟨x₀, hx₀⟩ : I) ∈ T := ⟨by simpa [hm₁0] using hCm x₀ hx₀C,
        by simpa [hm₁0] using (deriv_sq_on_open hP_open.connectedComponentIn hCm hx₀C).1⟩
      rcases isClopen_iff.mp ⟨hT_cl, hT_op⟩ with hemp | huniv
      · exact False.elim (by rw [hemp] at hx₀T; exact hx₀T)
      · exact ⟨0, m₂, fun x hx ↦ by simpa using ((huniv ▸ trivial : (⟨x, hx⟩ : I) ∈ T).1)⟩
    · let S : Set I := {x : I | deriv (deriv K) x.1 = 2 * m₁ ^ 2}
      have hS_cl : IsClosed S := isClosed_eq
        (hK''c.comp_continuous continuous_subtype_val fun x ↦ x.2) continuous_const
      have hx₀S : (⟨x₀, hx₀⟩ : I) ∈ S :=
        (deriv_sq_on_open hP_open.connectedComponentIn hCm hx₀C).2
      have hS_op : IsOpen S := isOpen_iff_mem_nhds.mpr fun ⟨c, hcI⟩ (hcS : _ = 2 * m₁ ^ 2) ↦ by
        by_cases hKc : 0 < K c
        · obtain ⟨n₁, n₂, hCn⟩ := eq_sq_on_pos_comp hI_open hK hinv c
          have hCc := hP_open.connectedComponentIn (x := c)
          have hcc : c ∈ connectedComponentIn P c := mem_connectedComponentIn ⟨hcI, hKc⟩
          exact Filter.mem_of_superset ((hCc.preimage continuous_subtype_val).mem_nhds hcc)
            fun ⟨y, _⟩ hy ↦ (deriv_sq_on_open hCc hCn hy).2.trans
              ((deriv_sq_on_open hCc hCn hcc).2.symm.trans hcS)
        · have hKc0 : K c = 0 := le_antisymm (not_lt.mp hKc) (hK_nonneg c hcI)
          have hdc0 : deriv K c = 0 := IsLocalMin.deriv_eq_zero
            (Filter.eventually_of_mem (hI_open.mem_nhds hcI) fun y hy ↦ hKc0 ▸ hK_nonneg y hy)
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem
            (hI_open.mem_nhds hcI) ((hK''c.continuousAt (hI_open.mem_nhds hcI)).eventually
              (isOpen_Ioi.mem_nhds (by rw [hcS]; positivity : 0 < deriv (deriv K) c))))
          have hIoo : ∀ ⦃z : ℝ⦄, z ∈ Ioo (c - δ) (c + δ) → z ∈ I ∧ 0 < deriv (deriv K) z :=
            fun z hz ↦ hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
          refine Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds
            (⟨by linarith, by linarith⟩ : c ∈ Ioo (c - δ) (c + δ))) fun ⟨y, _⟩ hy ↦ ?_
          change deriv (deriv K) y = 2 * m₁ ^ 2; rcases eq_or_ne y c with rfl | hyne
          · exact hcS
          · obtain ⟨n₁, n₂, hCn⟩ := eq_sq_on_pos_comp hI_open hK hinv y
            have hCy := hP_open.connectedComponentIn (x := y)
            have hyC : y ∈ connectedComponentIn P y :=
              mem_connectedComponentIn (pos_of_deriv2_pos hI_open hK hδ hKc0 hdc0 hIoo hy hyne)
            have hc_cl : c ∈ closure (connectedComponentIn P y) := by
              rcases hyne.lt_or_gt with hyc | hcy
              · refine closure_mono (isPreconnected_Ioo.subset_connectedComponentIn ⟨hy.1, hyc⟩
                  fun z hz ↦ pos_of_deriv2_pos hI_open hK hδ hKc0 hdc0 hIoo
                    ⟨hz.1, by linarith [hz.2]⟩ hz.2.ne) ?_
                rw [closure_Ioo (by linarith : c - δ ≠ c)]; exact ⟨by linarith, le_rfl⟩
              · refine closure_mono (isPreconnected_Ioo.subset_connectedComponentIn ⟨hcy, hy.2⟩
                  fun z hz ↦ pos_of_deriv2_pos hI_open hK hδ hKc0 hdc0 hIoo
                    ⟨by linarith [hz.1], hz.2⟩ hz.1.ne') ?_
                rw [closure_Ioo (by linarith : c ≠ c + δ)]; exact ⟨le_rfl, by linarith⟩
            have := mem_closure_iff_nhdsWithin_neBot.mp hc_cl
            have h2eq : deriv (deriv K) c = 2 * n₁ ^ 2 := tendsto_nhds_unique
              ((hK''c.continuousAt (hI_open.mem_nhds hcI)).tendsto.mono_left nhdsWithin_le_nhds)
              (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
                fun z hz ↦ (deriv_sq_on_open hCy hCn hz).2.symm))
            rw [(deriv_sq_on_open hCy hCn hyC).2, ← h2eq, hcS]
      have hK'' : ∀ x ∈ I, deriv (deriv K) x = 2 * m₁ ^ 2 := fun x hx ↦ by
        rcases isClopen_iff.mp ⟨hS_cl, hS_op⟩ with hemp | huniv
        · exact False.elim (by rw [hemp] at hx₀S; exact hx₀S)
        · exact show (⟨x, hx⟩ : I) ∈ S from huniv ▸ trivial
      let q : ℝ → ℝ := fun y ↦ (m₁ * y + m₂) ^ 2
      have hq : ContDiff ℝ 2 q := ((contDiff_id.const_smul m₁).add contDiff_const).pow 2
      let d : ℝ → ℝ := fun x ↦ K x - q x; have hd_c2 : ContDiffOn ℝ 2 d I := hK.sub hq.contDiffOn
      have hd'' : ∀ x ∈ I, deriv (deriv d) x = 0 := fun x hx ↦ by
        have hd1 : deriv d =ᶠ[nhds x] fun y ↦ deriv K y - deriv q y :=
          Filter.eventually_of_mem (hI_open.mem_nhds hx) fun y hy ↦
            (((hK.contDiffAt (hI_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt.sub
              ((hq.contDiffAt (x := y)).differentiableAt (by norm_num)).hasDerivAt).deriv
        have h1 := (((hK.contDiffAt (hI_open.mem_nhds hx)).derivWithin (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
        have h2 := (((hq.contDiffAt (x := x)).derivWithin (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
        rw [hd1.deriv_eq, (h1.fun_sub h2).deriv, hK'' x hx, deriv2_sq_affine, sub_self]
      have hd0 : d =ᶠ[nhds x₀] fun _ ↦ 0 := Filter.eventuallyEq_of_mem
        (hP_open.connectedComponentIn.mem_nhds hx₀C) fun y hy ↦ sub_eq_zero.mpr (hCm y hy)
      have hd' : ∀ x ∈ I, deriv d x = 0 := fun x hx ↦ by
        rw [hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
          ((hd_c2.deriv_of_isOpen hI_open (m := 1) (by norm_num)).differentiableOn (by norm_num))
          (fun y hy ↦ hd'' y hy) hx hx₀, hd0.deriv_eq, deriv_const]
      refine ⟨m₁, m₂, fun x hx ↦ ?_⟩
      linarith [hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
        (hd_c2.differentiableOn (by norm_num)) (fun y hy ↦ hd' y hy) hx hx₀,
        (sub_eq_zero.mpr (hCm x₀ hx₀C) : d x₀ = 0)]
  · have hev : K =ᶠ[nhds x] fun y ↦ (m₁ * y + m₂) ^ 2 :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) fun y hy ↦ hKm y hy
    rw [waveLaplaceInvariant_apply, hKm x hx, hev.deriv_eq, hev.deriv.deriv_eq,
      deriv2_sq_affine, deriv_sq_affine]; ring

end WaveEquationInvariants

/-! ### 7. Euler's Wave Exponents and $u_{tt} = x^4 u_{xx}$ -/

section EulerQuarticWave

/-- Euler's integrable wave-speed exponent sequence $c^2(x) = x^{\frac{4m}{2m - 1}}$ for $m \in
\mathbb{Z}$ (`main.tex` lines 57–59). -/
noncomputable def eulerWaveExponent (m : ℤ) : ℝ := (4 * (m : ℝ)) / (2 * (m : ℝ) - 1)

lemma eulerWaveExponent_def (m : ℤ) :
    eulerWaveExponent m = (4 * (m : ℝ)) / (2 * (m : ℝ) - 1) := by rfl

@[simp] theorem eulerWaveExponent_apply (m : ℤ) :
    eulerWaveExponent m = (4 * (m : ℝ)) / (2 * (m : ℝ) - 1) := by rfl

/-- Evaluation of Euler's exponent at $m = 0, 1, -1, 2, -2$ (`main.tex` lines 58, 172, 244–245).
-/
theorem eulerWaveExponent_special_values :
    eulerWaveExponent 0 = 0 ∧ eulerWaveExponent 1 = 4 ∧ eulerWaveExponent (-1) = 4 / 3 ∧
      eulerWaveExponent 2 = 8 / 3 ∧ eulerWaveExponent (-2) = 8 / 5 := by
  simp only [eulerWaveExponent_apply]; norm_num

/-- First Euler intermediate integral (`main.tex` lines 166–168): for $x \neq 0$ and
differentiable $T$, $v(t, x) = x T(t + 1/x)$ solves $v_t + x^2 v_x - x v = 0$. -/
theorem euler_intermediate_integral_plus {T : ℝ → ℝ} {t x : ℝ} (hx : x ≠ 0)
    (hT : DifferentiableAt ℝ T (t + 1 / x)) :
    timeDeriv (fun τ y ↦ y * T (τ + 1 / y)) t x +
      x ^ 2 * spaceDeriv (fun τ y ↦ y * T (τ + 1 / y)) t x - x * (x * T (t + 1 / x)) = 0 := by
  have hd_t : HasDerivAt (fun τ ↦ x * T (τ + 1 / x)) (x * (deriv T (t + 1 / x) * 1)) t :=
    (hT.hasDerivAt.comp t ((hasDerivAt_id' t).add_const (1 / x))).const_mul x
  have hinv : HasDerivAt (fun y ↦ 1 / y) (-(1 / x ^ 2)) x := by simpa using hasDerivAt_inv hx
  have hd_x : HasDerivAt (fun y ↦ y * T (t + 1 / y))
      (1 * T (t + 1 / x) + x * (deriv T (t + 1 / x) * -(1 / x ^ 2))) x :=
    (hasDerivAt_id' x).fun_mul (hT.hasDerivAt.comp x (hinv.const_add t))
  rw [timeDeriv_apply, spaceDeriv_apply, hd_t.deriv]
  change x * (deriv T (t + 1 / x) * 1) + x ^ 2 * deriv (fun y ↦ y * T (t + 1 / y)) x -
    x * (x * T (t + 1 / x)) = 0; rw [hd_x.deriv]; field_simp [hx]; ring

/-- Second Euler intermediate integral (`main.tex` lines 166–168): for $x \neq 0$ and
differentiable $X$, $w(t, x) = x X(t - 1/x)$ solves $w_t - x^2 w_x + x w = 0$. -/
theorem euler_intermediate_integral_minus {X : ℝ → ℝ} {t x : ℝ} (hx : x ≠ 0)
    (hX : DifferentiableAt ℝ X (t - 1 / x)) :
    timeDeriv (fun τ y ↦ y * X (τ - 1 / y)) t x -
      x ^ 2 * spaceDeriv (fun τ y ↦ y * X (τ - 1 / y)) t x + x * (x * X (t - 1 / x)) = 0 := by
  have hd_t : HasDerivAt (fun τ ↦ x * X (τ - 1 / x)) (x * (deriv X (t - 1 / x) * 1)) t :=
    (hX.hasDerivAt.comp t ((hasDerivAt_id' t).sub_const (1 / x))).const_mul x
  have hinv : HasDerivAt (fun y ↦ 1 / y) (-(1 / x ^ 2)) x := by simpa using hasDerivAt_inv hx
  have hd_x : HasDerivAt (fun y ↦ y * X (t - 1 / y))
      (1 * X (t - 1 / x) + x * (deriv X (t - 1 / x) * (0 - -(1 / x ^ 2)))) x :=
    (hasDerivAt_id' x).fun_mul (hX.hasDerivAt.comp x ((hasDerivAt_const x t).fun_sub hinv))
  rw [timeDeriv_apply, spaceDeriv_apply, hd_t.deriv]
  change x * (deriv X (t - 1 / x) * 1) - x ^ 2 * deriv (fun y ↦ y * X (t - 1 / y)) x +
    x * (x * X (t - 1 / x)) = 0; rw [hd_x.deriv]; field_simp [hx]; ring

private lemma wave_pde_of_intermediate {K : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hK : ContDiff ℝ 2 K) (hinv : ∀ x, waveLaplaceInvariant K x = 0)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω)
    (h0 : ∀ q ∈ Ω, shiftedCharDeriv (fun _ y ↦ -K y) (fun _ y ↦ deriv K y / 2) u q.1 q.2 = 0) :
    ∀ q ∈ Ω, timeDeriv2 u q.1 q.2 = K q.2 ^ 2 * spaceDeriv2 u q.1 q.2 := fun ⟨t, x⟩ hx ↦ by
  have huc := hu.contDiffAt (hΩ.mem_nhds hx)
  have hKd := (hK.deriv' (n := 1)).differentiable (by norm_num)
  have hs₁ : DifferentiableAt ℝ (Function.uncurry fun _ y ↦ deriv K y / 2) (t, x) :=
    (((hK.deriv' (n := 1)).comp contDiff_snd).div_const 2).differentiable (by norm_num) _
  have h1 := waveOp_eq_charForm1 (K := K) huc (hK.contDiffAt.differentiableAt (by norm_num))
  have h2 := shiftedCharDeriv_comp_sub_laplaceInvariant (lam₁ := fun _ y ↦ K y)
    (lam₂ := fun _ y ↦ -K y) (s₁ := fun _ y ↦ deriv K y / 2) (q₁ := fun _ y ↦ -(deriv K y / 2))
    (c₁ := fun _ _ ↦ 0) (huc.differentiableAt (by norm_num)) hs₁
    (diffAt_charDeriv huc
      ((hK.comp contDiff_snd).neg.differentiable (by norm_num)).differentiableAt)
  rw [wave_laplaceInvariant_left (hKd x), hinv x,
    shiftedCharDeriv_congr_of_eqOn hΩ hx (g := fun _ _ ↦ 0) h0] at h2
  simp only [shiftedCharDeriv_apply, charDeriv_apply, timeDeriv_apply, spaceDeriv_apply,
    deriv_const, mul_zero, add_zero, zero_mul, sub_zero] at h2
  simp only [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply] at h1 h2; linarith

/-- Euler's general solution theorem for $u_{tt} = x^4 u_{xx}$ (`\label{x^4}`, `main.tex` lines
171–175): for all $C^2$ wave profiles $T, X : \mathbb{R} \to \mathbb{R}$,
$u(t, x) = x (T(t + 1/x) + X(t - 1/x))$ solves `IsOneDimWaveSolutionOn (fun x ↦ x ^ 4) u` on
$\{(t, x) \in \mathbb{R}^2 \mid x \neq 0\}$. -/
theorem isOneDimWaveSolutionOn_euler_quartic (T X : ℝ → ℝ)
    (hT : ContDiff ℝ 2 T) (hX : ContDiff ℝ 2 X) :
    IsOneDimWaveSolutionOn (fun x ↦ x ^ 4)
      (fun t x ↦ x * (T (t + 1 / x) + X (t - 1 / x))) {q : ℝ × ℝ | q.2 ≠ 0} := by
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne.preimage continuous_snd
  have hdK : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := funext fun y ↦ by
    simpa only [one_mul, add_zero, mul_one] using deriv_sq_affine 1 0 y
  have hdKn : deriv (fun y : ℝ ↦ -(y ^ 2)) = fun y ↦ -(2 * y) := funext fun y ↦ by
    rw [show (fun z : ℝ ↦ -(z ^ 2)) = -(fun z : ℝ ↦ z ^ 2) from rfl, deriv.neg, hdK]
  have hinv_c2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ 1 / q.2) Ω := fun q (hq : q.2 ≠ 0) ↦
    (contDiffAt_const.div contDiffAt_snd hq).contDiffWithinAt
  let v : ℝ → ℝ → ℝ := fun t x ↦ x * T (t + 1 / x)
  let w : ℝ → ℝ → ℝ := fun t x ↦ x * X (t - 1 / x)
  have hv_c2 : ContDiffOn ℝ 2 (Function.uncurry v) Ω :=
    contDiff_snd.contDiffOn.mul (hT.comp_contDiffOn (contDiff_fst.contDiffOn.add hinv_c2))
  have hw_c2 : ContDiffOn ℝ 2 (Function.uncurry w) Ω :=
    contDiff_snd.contDiffOn.mul (hX.comp_contDiffOn (contDiff_fst.contDiffOn.sub hinv_c2))
  have hv_pde := wave_pde_of_intermediate (K := fun y ↦ -(y ^ 2)) hΩ (contDiff_id.pow 2).neg
    (fun x ↦ by simpa using waveLaplaceInvariant_neg_sq_affine 1 0 x) hv_c2 fun ⟨τ, y⟩ hy ↦ by
      dsimp only [v]; rw [shiftedCharDeriv_apply, charDeriv_apply, hdKn]
      linarith [euler_intermediate_integral_plus (T := T) (t := τ) hy
        (hT.contDiffAt.differentiableAt (by norm_num))]
  have hw_pde := wave_pde_of_intermediate (K := fun y ↦ y ^ 2) hΩ (contDiff_id.pow 2)
    (fun x ↦ by simpa using waveLaplaceInvariant_sq_affine 1 0 x) hw_c2 fun ⟨τ, y⟩ hy ↦ by
      dsimp only [w]; rw [shiftedCharDeriv_apply, charDeriv_apply, hdK]
      linarith [euler_intermediate_integral_minus (X := X) (t := τ) hy
        (hX.contDiffAt.differentiableAt (by norm_num))]
  have heq : (fun t x ↦ x * (T (t + 1 / x) + X (t - 1 / x))) = fun t x ↦ v t x + w t x := by
    ext t x; dsimp only [v, w]; ring
  rw [isOneDimWaveSolutionOn_iff, heq]; refine ⟨hv_c2.add hw_c2, fun ⟨t, x⟩ hx ↦ ?_⟩
  have hvc := hv_c2.contDiffAt (hΩ.mem_nhds hx); have hwc := hw_c2.contDiffAt (hΩ.mem_nhds hx)
  rw [timeDeriv2_apply, spaceDeriv2_apply, deriv2_fun_add (contDiffAt_time_of_uncurry hvc)
    (contDiffAt_time_of_uncurry hwc), deriv2_fun_add (contDiffAt_space_of_uncurry hvc)
    (contDiffAt_space_of_uncurry hwc)]
  have hv0 := hv_pde (t, x) hx; have hw0 := hw_pde (t, x) hx
  simp only [timeDeriv2_apply, spaceDeriv2_apply, neg_sq] at hv0 hw0; linarith

/-- Non-vacuity witness: concrete non-constant Euler wave
$u(t, x) = x (\sin(t + 1/x) + \cos(t - 1/x))$ solving $u_{tt} = x^4 u_{xx}$ on $\{x \neq 0\}$. -/
theorem euler_quartic_trig_solution_nonvacuous :
    let u : ℝ → ℝ → ℝ := fun t x ↦ x * (Real.sin (t + 1 / x) + Real.cos (t - 1 / x))
    IsOneDimWaveSolutionOn (fun x ↦ x ^ 4) u {q : ℝ × ℝ | q.2 ≠ 0} ∧
      u 0 (1 / Real.pi) ≠ u 0 (1 / (2 * Real.pi)) := by
  refine ⟨isOneDimWaveSolutionOn_euler_quartic Real.sin Real.cos
    Real.contDiff_sin Real.contDiff_cos, ?_⟩
  dsimp only; rw [one_div_one_div, one_div_one_div, zero_add, zero_sub, zero_add, zero_sub,
    Real.sin_pi, Real.cos_neg, Real.cos_pi, Real.sin_two_pi, Real.cos_neg, Real.cos_two_pi]
  linarith [one_div_pos.mpr Real.pi_pos,
    one_div_pos.mpr (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]

end EulerQuarticWave

end Papers.arxiv_2410_13197
