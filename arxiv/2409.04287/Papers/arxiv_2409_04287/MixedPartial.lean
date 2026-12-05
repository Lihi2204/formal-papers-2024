module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Papers.arxiv_2409_04287.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Mixed Partial Derivatives, Leibniz Rule, and Two-Dimensional Taylor Remainder

This module develops the foundational calculus API for the mixed partial derivative operator
`mixedPartialAB` ($\partial_a^j \partial_b^m$) under standard Lean axioms, including smoothness,
linearity, Schwarz symmetry, the two-variable Leibniz product rule, directional iterated
derivatives along affine lines, and the two-variable Lagrange Taylor remainder formula on
$[0, 1] \times [0, 1]$.

## Main declarations

* `contDiff_mixedPartialAB`: mixed partial derivatives of a $C^\infty$ function on $\mathbb{R}^2$
  are $C^\infty$.
* `mixedPartialAB_comm`: Schwarz symmetry of mixed partial derivatives.
* `mixedPartialAB_mul`: two-variable Leibniz product rule.
* `iteratedDeriv_affine_line`: directional iterated derivative of $s \mapsto f(a_0 + u s,
  b_0 + v s)$ in terms of homogeneous antidiagonal sums of `mixedPartialAB`.
* `taylor_2d_unit`: two-variable Lagrange Taylor remainder on $[0, 1] \times [0, 1]$ expanding
  $f(1, 1)$ around $(0, 0)$ to arbitrary order $k \in \mathbb{N}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v1`), two-variable
Leibniz and Taylor steps in Sections 3.2 and 3.4.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Finset

/-! ### Basic API, Smoothness, Schwarz Symmetry, and 2D Leibniz Rule -/

/-- Zeroth mixed partial derivative $\partial_a^0\partial_b^0 f(a,b) = f(a,b)$. -/
theorem mixedPartialAB_zero_zero (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB 0 0 f a b = f a b := by
  simp [mixedPartialAB_def]

@[simp]
theorem mixedPartialAB_zero_left (m : ℕ) (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB 0 m f a b = iteratedDeriv m (fun b' ↦ f a b') b := by
  simp [mixedPartialAB_def]

@[simp]
theorem mixedPartialAB_zero_right (j : ℕ) (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB j 0 f a b = iteratedDeriv j (fun a' ↦ f a' b) a := by
  simp [mixedPartialAB_def]

/-- First-argument step identity $\partial_a^{j+1}\partial_b^m f(a,b) =
\partial_a(\partial_a^j\partial_b^m f(\cdot, b))(a)$. -/
theorem mixedPartialAB_succ_left (j m : ℕ) (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB (j + 1) m f a b =
      deriv (fun a' ↦ mixedPartialAB j m f a' b) a := by
  simp [mixedPartialAB_def, iteratedDeriv_succ]

/-- Inner second-argument step identity $\partial_a^j\partial_b^{m+1} f(a,b) =
\partial_a^j\partial_b^m(\partial_b f)(a,b)$. -/
theorem mixedPartialAB_succ_right (j m : ℕ) (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB j (m + 1) f a b =
      mixedPartialAB j m (fun a' b' ↦ deriv (fun y ↦ f a' y) b') a b := by
  simp [mixedPartialAB_def, iteratedDeriv_succ']

private lemma contDiff_partial1 {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun x ↦ h (x, p.2)) p.1) := by
  have h1 : ∀ p : ℝ × ℝ, deriv (fun x ↦ h (x, p.2)) p.1 = fderiv ℝ h p (1, 0) := by
    intro p
    have hg : HasDerivAt (fun x ↦ (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa [Function.comp_def] using
      ((hh.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hg).deriv
  simp_rw [h1]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff).comp
    (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

private lemma contDiff_partial2 {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun y ↦ h (p.1, y)) p.2) := by
  have h2 : ∀ p : ℝ × ℝ, deriv (fun y ↦ h (p.1, y)) p.2 = fderiv ℝ h p (0, 1) := by
    intro p
    have hg : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    simpa [Function.comp_def] using
      ((hh.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hg).deriv
  simp_rw [h2]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff).comp
    (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

/-- Every mixed partial derivative of a $C^\infty$ function on $\mathbb{R}^2$ is $C^\infty$. -/
theorem contDiff_mixedPartialAB (j m : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ mixedPartialAB j m f p.1 p.2) := by
  have hm : ∀ m' : ℕ, ∀ g : ℝ → ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ iteratedDeriv m' (fun b' ↦ g p.1 b') p.2) := by
    intro m'
    induction m' with
    | zero => intro g hg; simpa [Function.uncurry_def] using hg
    | succ m' ih =>
      intro g hg
      have hg' : ContDiff ℝ (⊤ : ℕ∞)
          (Function.uncurry fun a' b' ↦ deriv (fun y ↦ g a' y) b') :=
        contDiff_partial2 hg
      simpa [iteratedDeriv_succ'] using ih _ hg'
  induction j with
  | zero => simpa [mixedPartialAB_def] using hm m f hf
  | succ j ih =>
    have hstep : ∀ p : ℝ × ℝ,
        mixedPartialAB (j + 1) m f p.1 p.2 =
          deriv (fun a' ↦ mixedPartialAB j m f a' p.2) p.1 :=
      fun p ↦ mixedPartialAB_succ_left j m f p.1 p.2
    simp_rw [hstep]
    exact contDiff_partial1 ih

/-- Partial derivatives along the first argument are $C^\infty$ for fixed second argument. -/
theorem contDiff_mixedPartialAB_left (j m : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a ↦ mixedPartialAB j m f a b) :=
  (contDiff_mixedPartialAB j m hf).comp (contDiff_id.prodMk contDiff_const)

/-- Partial derivatives along the second argument are $C^\infty$ for fixed first argument. -/
theorem contDiff_mixedPartialAB_right (j m : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun b ↦ mixedPartialAB j m f a b) :=
  (contDiff_mixedPartialAB j m hf).comp (contDiff_const.prodMk contDiff_id)

/-- Additivity of `mixedPartialAB` on $C^\infty$ functions. -/
theorem mixedPartialAB_add (j m : ℕ) {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g)) (a b : ℝ) :
    mixedPartialAB j m (fun a' b' ↦ f a' b' + g a' b') a b =
      mixedPartialAB j m f a b + mixedPartialAB j m g a b := by
  have h1 : ∀ a', iteratedDeriv m (fun b' ↦ f a' b' + g a' b') b =
      iteratedDeriv m (fun b' ↦ f a' b') b + iteratedDeriv m (fun b' ↦ g a' b') b := by
    intro a'
    have hfa : ContDiff ℝ (⊤ : ℕ∞) (fun b' ↦ f a' b') :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    have hga : ContDiff ℝ (⊤ : ℕ∞) (fun b' ↦ g a' b') :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    exact iteratedDeriv_fun_add
      (hfa.contDiffAt.of_le (by simp))
      (hga.contDiffAt.of_le (by simp))
  simp only [mixedPartialAB_def, h1]
  have hfb : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv m (fun b' ↦ f a' b') b) := by
    simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 m hf b
  have hgb : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv m (fun b' ↦ g a' b') b) := by
    simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 m hg b
  exact iteratedDeriv_fun_add
    (hfb.contDiffAt.of_le (by simp))
    (hgb.contDiffAt.of_le (by simp))

/-- Linearity under subtraction for `mixedPartialAB` on $C^\infty$ functions. -/
theorem mixedPartialAB_sub (j m : ℕ) {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g)) (a b : ℝ) :
    mixedPartialAB j m (fun a' b' ↦ f a' b' - g a' b') a b =
      mixedPartialAB j m f a b - mixedPartialAB j m g a b := by
  have h1 : ∀ a', iteratedDeriv m (fun b' ↦ f a' b' - g a' b') b =
      iteratedDeriv m (fun b' ↦ f a' b') b - iteratedDeriv m (fun b' ↦ g a' b') b := by
    intro a'
    have hfa : ContDiff ℝ (⊤ : ℕ∞) (fun b' ↦ f a' b') :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    have hga : ContDiff ℝ (⊤ : ℕ∞) (fun b' ↦ g a' b') :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    exact iteratedDeriv_fun_sub
      (hfa.contDiffAt.of_le (by simp))
      (hga.contDiffAt.of_le (by simp))
  simp only [mixedPartialAB_def, h1]
  have hfb : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv m (fun b' ↦ f a' b') b) := by
    simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 m hf b
  have hgb : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv m (fun b' ↦ g a' b') b) := by
    simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 m hg b
  exact iteratedDeriv_fun_sub
    (hfb.contDiffAt.of_le (by simp))
    (hgb.contDiffAt.of_le (by simp))

/-- Scalar multiplication commutes with `mixedPartialAB`. -/
theorem mixedPartialAB_smul (j m : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB j m (fun a' b' ↦ c • f a' b') a b = c • mixedPartialAB j m f a b := by
  simp [mixedPartialAB_def, smul_eq_mul]

/-- Left constant multiplication commutes with `mixedPartialAB`. -/
theorem mixedPartialAB_const_mul (j m : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB j m (fun a' b' ↦ c * f a' b') a b = c * mixedPartialAB j m f a b := by
  simp [mixedPartialAB_def]

/-- Right constant multiplication commutes with `mixedPartialAB`. -/
theorem mixedPartialAB_mul_const (j m : ℕ) (f : ℝ → ℝ → ℝ) (c a b : ℝ) :
    mixedPartialAB j m (fun a' b' ↦ f a' b' * c) a b = mixedPartialAB j m f a b * c := by
  simp [mixedPartialAB_def]

/-- Equality of `mixedPartialAB` on an open neighborhood where two functions coincide. -/
theorem mixedPartialAB_congr_nhds (j m : ℕ) {f g : ℝ → ℝ → ℝ} {a₀ b₀ : ℝ}
    (hfg : ∀ᶠ p : ℝ × ℝ in nhds (a₀, b₀), f p.1 p.2 = g p.1 p.2) :
    mixedPartialAB j m f a₀ b₀ = mixedPartialAB j m g a₀ b₀ := by
  obtain ⟨U, hU_sub, hU_open, habU⟩ := mem_nhds_iff.mp hfg
  obtain ⟨u, v, hu, hv, ha₀, hb₀, huv⟩ := isOpen_prod_iff.mp hU_open a₀ b₀ habU
  have h1 : ∀ᶠ a in nhds a₀,
      iteratedDeriv m (fun b ↦ f a b) b₀ = iteratedDeriv m (fun b ↦ g a b) b₀ := by
    refine Filter.eventually_of_mem (hu.mem_nhds ha₀) fun a ha ↦ ?_
    refine Filter.EventuallyEq.iteratedDeriv_eq m ?_
    refine Filter.eventually_of_mem (hv.mem_nhds hb₀) fun b hb ↦ ?_
    have hmem : (a, b) ∈ U := huv ⟨ha, hb⟩
    exact hU_sub hmem
  simpa only [mixedPartialAB_def] using Filter.EventuallyEq.iteratedDeriv_eq j h1

private lemma deriv_swap_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (a b : ℝ) :
    deriv (fun a' ↦ deriv (fun b' ↦ f a' b') b) a =
      deriv (fun b' ↦ deriv (fun a' ↦ f a' b') a) b := by
  set g := Function.uncurry f
  have hg1 : ∀ a', deriv (fun b' ↦ f a' b') b = fderiv ℝ g (a', b) (0, 1) := by
    intro a'
    have hpath : HasDerivAt (fun b' ↦ (a', b')) (0, 1) b :=
      (hasDerivAt_const b a').prodMk (hasDerivAt_id b)
    simpa [g, Function.comp_def] using
      ((hf.differentiable (by simp) (a', b)).hasFDerivAt.comp_hasDerivAt b hpath).deriv
  have hg2 : ∀ b', deriv (fun a' ↦ f a' b') a = fderiv ℝ g (a, b') (1, 0) := by
    intro b'
    have hpath : HasDerivAt (fun a' ↦ (a', b')) (1, 0) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b')
    simpa [g, Function.comp_def] using
      ((hf.differentiable (by simp) (a, b')).hasFDerivAt.comp_hasDerivAt a hpath).deriv
  simp_rw [hg1, hg2]
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) (a, b) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) (a, b)
  have hL : deriv (fun a' ↦ fderiv ℝ g (a', b) (0, 1)) a =
      fderiv ℝ (fderiv ℝ g) (a, b) (1, 0) (0, 1) := by
    have h1 : HasDerivAt (fun a' ↦ fderiv ℝ g (a', b))
        (fderiv ℝ (fderiv ℝ g) (a, b) (1, 0)) a :=
      hdf.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp_hasDerivAt a
      h1).deriv
  have hR : deriv (fun b' ↦ fderiv ℝ g (a, b') (1, 0)) b =
      fderiv ℝ (fderiv ℝ g) (a, b) (0, 1) (1, 0) := by
    have h2 : HasDerivAt (fun b' ↦ fderiv ℝ g (a, b'))
        (fderiv ℝ (fderiv ℝ g) (a, b) (0, 1)) b :=
      hdf.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
    exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp_hasDerivAt b
      h2).deriv
  rw [hL, hR]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)

/-- Schwarz symmetry of mixed partial derivatives for $C^\infty$ functions on $\mathbb{R}^2$. -/
theorem mixedPartialAB_comm (j m : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (a b : ℝ) :
    mixedPartialAB j m f a b = mixedPartialAB m j (fun b' a' ↦ f a' b') b a := by
  have h1m : ∀ m' : ℕ, ∀ g : ℝ → ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) → ∀ a' b',
      mixedPartialAB 1 m' g a' b' =
        iteratedDeriv m' (fun y ↦ deriv (fun x ↦ g x y) a') b' := by
    intro m'
    induction m' with
    | zero => intro g _ a' b'; simp [mixedPartialAB_def]
    | succ m' ih =>
      intro g hg a' b'
      rw [mixedPartialAB_succ_right,
        ih (fun x y ↦ deriv (fun z ↦ g x z) y) (contDiff_partial2 hg) a' b',
        iteratedDeriv_succ']
      congr 1 with y
      exact deriv_swap_of_contDiff hg a' y
  induction j generalizing f a b with
  | zero => simp [mixedPartialAB_def]
  | succ j ih =>
    have hleft : mixedPartialAB (j + 1) m f a b =
        iteratedDeriv j (fun a' ↦ mixedPartialAB 1 m f a' b) a := by
      simp [mixedPartialAB_def, iteratedDeriv_succ']
    rw [hleft]
    simp_rw [h1m m f hf _ b]
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun a' b' ↦ deriv (fun x ↦ f x b') a') :=
      contDiff_partial1 hf
    have hstep : iteratedDeriv j
        (fun a' ↦ iteratedDeriv m (fun y ↦ deriv (fun x ↦ f x y) a') b) a =
        mixedPartialAB j m (fun a' b' ↦ deriv (fun x ↦ f x b') a') a b :=
      (mixedPartialAB_def j m (fun a' b' ↦ deriv (fun x ↦ f x b') a') a b).symm
    rw [hstep, ih hf1 a b, mixedPartialAB_succ_right]

/-- Outer second-argument step identity $\partial_a^j\partial_b^{m+1} f(a, b) =
\partial_b(\partial_a^j\partial_b^m f(a, \cdot))(b)$ for $C^\infty$ functions. -/
theorem mixedPartialAB_succ_right_deriv (j m : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (a b : ℝ) :
    mixedPartialAB j (m + 1) f a b =
      deriv (fun b' ↦ mixedPartialAB j m f a b') b := by
  rw [mixedPartialAB_comm j (m + 1) hf a b, mixedPartialAB_succ_left]
  congr 1 with b'
  exact (mixedPartialAB_comm j m hf a b').symm

/-- Two-variable Leibniz product rule for `mixedPartialAB`. -/
theorem mixedPartialAB_mul (j m : ℕ) {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g)) (a b : ℝ) :
    mixedPartialAB j m (fun a' b' ↦ f a' b' * g a' b') a b =
      ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (m + 1),
        (j.choose p : ℝ) * (m.choose q : ℝ) *
          mixedPartialAB p q f a b * mixedPartialAB (j - p) (m - q) g a b := by
  have hm : ∀ a', iteratedDeriv m (fun b' ↦ f a' b' * g a' b') b =
      ∑ q ∈ Finset.range (m + 1),
        (m.choose q : ℝ) * iteratedDeriv q (fun b' ↦ f a' b') b *
          iteratedDeriv (m - q) (fun b' ↦ g a' b') b := by
    intro a'
    have hfa : ContDiff ℝ (⊤ : ℕ∞) (fun b' ↦ f a' b') :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    have hga : ContDiff ℝ (⊤ : ℕ∞) (fun b' ↦ g a' b') :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    exact iteratedDeriv_fun_mul
      (hfa.contDiffAt.of_le (by simp))
      (hga.contDiffAt.of_le (by simp))
  simp only [mixedPartialAB_def, hm]
  rw [iteratedDeriv_fun_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hmul : iteratedDeriv j (fun a' ↦
        (m.choose q : ℝ) * iteratedDeriv q (fun b' ↦ f a' b') b *
          iteratedDeriv (m - q) (fun b' ↦ g a' b') b) a =
        (m.choose q : ℝ) * iteratedDeriv j (fun a' ↦
          iteratedDeriv q (fun b' ↦ f a' b') b *
            iteratedDeriv (m - q) (fun b' ↦ g a' b') b) a := by
      simp [mul_assoc]
    have hfq : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv q (fun b' ↦ f a' b') b) := by
      simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 q hf b
    have hgq : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv (m - q) (fun b' ↦ g a' b') b) := by
      simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 (m - q) hg b
    rw [hmul, iteratedDeriv_fun_mul
      (hfq.contDiffAt.of_le (by simp))
      (hgq.contDiffAt.of_le (by simp)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  · intro q _
    have hq1 : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv q (fun b' ↦ f a' b') b) := by
      simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 q hf b
    have hq2 : ContDiff ℝ (⊤ : ℕ∞) (fun a' ↦ iteratedDeriv (m - q) (fun b' ↦ g a' b') b) := by
      simpa [mixedPartialAB_def] using contDiff_mixedPartialAB_left 0 (m - q) hg b
    exact (((contDiffAt_const (n := (⊤ : ℕ∞))).mul hq1.contDiffAt).mul
      hq2.contDiffAt).of_le (by simp)

/-! ### Directional Iterated Derivatives and Two-Dimensional Lagrange Taylor Remainder -/

private lemma deriv_comp_affine {h : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry h)) (a₀ b₀ u v s : ℝ) :
    HasDerivAt (fun t ↦ h (a₀ + u * t) (b₀ + v * t))
      (u * mixedPartialAB 1 0 h (a₀ + u * s) (b₀ + v * s) +
        v * mixedPartialAB 0 1 h (a₀ + u * s) (b₀ + v * s)) s := by
  let g := Function.uncurry h
  let path : ℝ → ℝ × ℝ := fun t ↦ (a₀ + u * t, b₀ + v * t)
  have hpath : HasDerivAt path (u, v) s := by
    have h1 : HasDerivAt (fun t ↦ a₀ + u * t) u s := by
      simpa using ((hasDerivAt_id s).const_mul u).const_add a₀
    have h2 : HasDerivAt (fun t ↦ b₀ + v * t) v s := by
      simpa using ((hasDerivAt_id s).const_mul v).const_add b₀
    exact h1.prodMk h2
  have hfd : HasFDerivAt g (fderiv ℝ g (path s)) (path s) :=
    (hh.differentiable (by simp) (path s)).hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ g (path t)) (fderiv ℝ g (path s) (u, v)) s :=
    hfd.comp_hasDerivAt s hpath
  have hdecomp : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hp1 : fderiv ℝ g (path s) (1, 0) = mixedPartialAB 1 0 h (a₀ + u * s) (b₀ + v * s) := by
    have hp : HasDerivAt (fun x ↦ (x, b₀ + v * s)) (1, 0) (a₀ + u * s) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    symm
    rw [mixedPartialAB_def, iteratedDeriv_one]
    simpa [g, path, Function.comp_def, mixedPartialAB_def] using
      (hfd.comp_hasDerivAt (a₀ + u * s) hp).deriv
  have hp2 : fderiv ℝ g (path s) (0, 1) = mixedPartialAB 0 1 h (a₀ + u * s) (b₀ + v * s) := by
    have hp : HasDerivAt (fun y ↦ (a₀ + u * s, y)) (0, 1) (b₀ + v * s) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    symm
    rw [mixedPartialAB_def, iteratedDeriv_zero, iteratedDeriv_one]
    simpa [g, path, Function.comp_def] using
      (hfd.comp_hasDerivAt (b₀ + v * s) hp).deriv
  set L := fderiv ℝ g (path s)
  have hval : L (u, v) =
      u * mixedPartialAB 1 0 h (a₀ + u * s) (b₀ + v * s) +
        v * mixedPartialAB 0 1 h (a₀ + u * s) (b₀ + v * s) := by
    calc L (u, v)
        = L (u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ))) := congrArg L hdecomp
      _ = u * L (1, 0) + v * L (0, 1) := by
          rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
      _ = u * mixedPartialAB 1 0 h (a₀ + u * s) (b₀ + v * s) +
            v * mixedPartialAB 0 1 h (a₀ + u * s) (b₀ + v * s) := by rw [hp1, hp2]
  simpa [g, path, L, hval] using hcomp

/-- Directional $k$-th derivative of $s \mapsto f(a_0 + u s, b_0 + v s)$ divided by $k!$,
expressed as a homogeneous antidiagonal sum of mixed partial derivatives. -/
theorem iteratedDeriv_affine_line_div_factorial (k : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (a₀ b₀ u v s : ℝ) :
    (1 / (k.factorial : ℝ)) * iteratedDeriv k (fun t ↦ f (a₀ + u * t) (b₀ + v * t)) s =
      ∑ p ∈ Finset.antidiagonal k,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2 *
          mixedPartialAB p.1 p.2 f (a₀ + u * s) (b₀ + v * s) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun τ ↦ f (a₀ + u * τ) (b₀ + v * τ)) =
        fun t ↦ (k.factorial : ℝ) * ∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2 *
            mixedPartialAB p.1 p.2 f (a₀ + u * t) (b₀ + v * t) := by
      ext t
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h := ih t
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hk_ne] at h
      exact h
    rw [iteratedDeriv_succ, hfun]
    have hterm_hd : ∀ p ∈ Finset.antidiagonal k,
        HasDerivAt (fun t ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 *
          v ^ p.2 * mixedPartialAB p.1 p.2 f (a₀ + u * t) (b₀ + v * t))
          (((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2) *
            (u * mixedPartialAB (p.1 + 1) p.2 f (a₀ + u * s) (b₀ + v * s) +
              v * mixedPartialAB p.1 (p.2 + 1) f (a₀ + u * s) (b₀ + v * s))) s := by
      intro p _
      have hsm : ContDiff ℝ (⊤ : ℕ∞)
          (Function.uncurry fun a b ↦ mixedPartialAB p.1 p.2 f a b) :=
        contDiff_mixedPartialAB p.1 p.2 hf
      have hd := deriv_comp_affine hsm a₀ b₀ u v s
      have h10 : mixedPartialAB 1 0 (fun a b ↦ mixedPartialAB p.1 p.2 f a b)
          (a₀ + u * s) (b₀ + v * s) =
          mixedPartialAB (p.1 + 1) p.2 f (a₀ + u * s) (b₀ + v * s) := by
        simp [mixedPartialAB_succ_left]
      have h01 : mixedPartialAB 0 1 (fun a b ↦ mixedPartialAB p.1 p.2 f a b)
          (a₀ + u * s) (b₀ + v * s) =
          mixedPartialAB p.1 (p.2 + 1) f (a₀ + u * s) (b₀ + v * s) := by
        rw [mixedPartialAB_succ_right_deriv 0 0 hsm, mixedPartialAB_succ_right_deriv p.1 p.2 hf]
        simp
      rw [h10, h01] at hd
      exact hd.const_mul _
    have hsum_hd : HasDerivAt (fun t ↦ (k.factorial : ℝ) * ∑ p ∈ Finset.antidiagonal k,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2 *
          mixedPartialAB p.1 p.2 f (a₀ + u * t) (b₀ + v * t))
        ((k.factorial : ℝ) * ∑ p ∈ Finset.antidiagonal k,
          (((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2) *
            (u * mixedPartialAB (p.1 + 1) p.2 f (a₀ + u * s) (b₀ + v * s) +
              v * mixedPartialAB p.1 (p.2 + 1) f (a₀ + u * s) (b₀ + v * s)))) s :=
      (HasDerivAt.fun_sum hterm_hd).const_mul (k.factorial : ℝ)
    rw [hsum_hd.deriv]
    have hfac_succ : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      simp [Nat.factorial_succ]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfac_succ, show (1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) *
        ((k.factorial : ℝ) * ∑ p ∈ Finset.antidiagonal k,
          (((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2) *
            (u * mixedPartialAB (p.1 + 1) p.2 f (a₀ + u * s) (b₀ + v * s) +
              v * mixedPartialAB p.1 (p.2 + 1) f (a₀ + u * s) (b₀ + v * s)))) =
        (1 / ((k + 1 : ℕ) : ℝ)) * ∑ p ∈ Finset.antidiagonal k,
          (((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2) *
            (u * mixedPartialAB (p.1 + 1) p.2 f (a₀ + u * s) (b₀ + v * s) +
              v * mixedPartialAB p.1 (p.2 + 1) f (a₀ + u * s) (b₀ + v * s))) by
      field_simp [hk_ne, hk1_ne]]
    -- Split sum into (p.1 + 1, p.2) and (p.1, p.2 + 1) and combine via Pascal's identity
    let term : ℕ × ℕ → ℝ := fun q ↦
      (1 / ((q.1.factorial : ℝ) * (q.2.factorial : ℝ))) * u ^ q.1 * v ^ q.2 *
        mixedPartialAB q.1 q.2 f (a₀ + u * s) (b₀ + v * s)
    have hsplit : (∑ p ∈ Finset.antidiagonal k,
        (((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * u ^ p.1 * v ^ p.2) *
          (u * mixedPartialAB (p.1 + 1) p.2 f (a₀ + u * s) (b₀ + v * s) +
            v * mixedPartialAB p.1 (p.2 + 1) f (a₀ + u * s) (b₀ + v * s)))) =
        (∑ p ∈ Finset.antidiagonal k, ((p.1 + 1 : ℕ) : ℝ) * term (p.1 + 1, p.2)) +
        (∑ p ∈ Finset.antidiagonal k, ((p.2 + 1 : ℕ) : ℝ) * term (p.1, p.2 + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [term]
      have hf1 : ((p.1 + 1).factorial : ℝ) = ((p.1 + 1 : ℕ) : ℝ) * (p.1.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      have hf2 : ((p.2 + 1).factorial : ℝ) = ((p.2 + 1 : ℕ) : ℝ) * (p.2.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      have hp1_ne : (p.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2_ne : (p.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp1s_ne : ((p.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hp2s_ne : ((p.2 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hf1, hf2, pow_succ u, pow_succ v]
      field_simp [hp1_ne, hp2_ne, hp1s_ne, hp2s_ne]
    rw [hsplit]
    have hsum1 : (∑ p ∈ Finset.antidiagonal k, ((p.1 + 1 : ℕ) : ℝ) * term (p.1 + 1, p.2)) =
        ∑ q ∈ Finset.antidiagonal (k + 1), (q.1 : ℝ) * term q := by
      rw [Finset.Nat.sum_antidiagonal_succ (f := fun q ↦ (q.1 : ℝ) * term q)]
      simp
    have hsum2 : (∑ p ∈ Finset.antidiagonal k, ((p.2 + 1 : ℕ) : ℝ) * term (p.1, p.2 + 1)) =
        ∑ q ∈ Finset.antidiagonal (k + 1), (q.2 : ℝ) * term q := by
      rw [Finset.Nat.sum_antidiagonal_succ' (f := fun q ↦ (q.2 : ℝ) * term q)]
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_sum : (q.1 : ℝ) + (q.2 : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.mem_antidiagonal.mp hq
    dsimp only [term]
    calc (1 / ((k + 1 : ℕ) : ℝ)) * ((q.1 : ℝ) * term q + (q.2 : ℝ) * term q)
        = (1 / ((k + 1 : ℕ) : ℝ)) * (((q.1 : ℝ) + (q.2 : ℝ)) * term q) := by ring
      _ = (1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * term q) := by rw [hq_sum]
      _ = term q := by field_simp [hk1_ne]

/-- Two-dimensional Lagrange Taylor remainder formula along the diagonal of $[0, 1]^2$:
for any function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on an open
neighborhood of $[0, 1] \times [0, 1]$ and any $k \in \mathbb{N}$, there exists
$\theta \in [0, 1]$ such that
$$f(1, 1) - \sum_{d=0}^{k-1} \sum_{j+m=d} \frac{1}{j! m!} \partial_a^j \partial_b^m f(0, 0)
  = \sum_{j+m=k} \frac{1}{j! m!} \partial_a^j \partial_b^m f(\theta, \theta).$$ -/
theorem taylor_2d_unit_of_contDiff (k : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      f 1 1 -
        (∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 f 0 0) =
        ∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 f θ θ := by
  cases k with
  | zero =>
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp
  | succ n =>
    let g : ℝ → ℝ := fun t ↦ f t t
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      hf.comp (contDiff_id.prodMk contDiff_id)
    have hg_on : ContDiffOn ℝ (n + 1) g (Set.uIcc 0 1) :=
      (hg_smooth.of_le (by simp)).contDiffOn
    obtain ⟨θ, hθ_mem, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := (1 : ℝ))
        zero_ne_one hg_on
    rw [Set.uIcc_of_le zero_le_one] at hrem
    rw [Set.uIoo_of_le zero_le_one] at hθ_mem
    refine ⟨θ, ⟨le_of_lt hθ_mem.1, le_of_lt hθ_mem.2⟩, ?_⟩
    have htaylor : taylorWithinEval g n (Set.Icc 0 1) 0 1 =
        ∑ d ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.antidiagonal d,
            (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              mixedPartialAB p.1 p.2 f 0 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd_within : iteratedDerivWithin d g (Set.Icc 0 1) 0 = iteratedDeriv d g 0 :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hg_smooth.contDiffAt.of_le (by simp)) (Set.left_mem_Icc.mpr zero_le_one)
      have hline := iteratedDeriv_affine_line_div_factorial d hf 0 0 1 1 0
      simp only [zero_add, one_mul, one_pow, mul_one] at hline
      rw [hd_within, sub_zero, one_pow, mul_one, smul_eq_mul, ← one_div]
      exact hline
    have hrem_rhs : iteratedDeriv (n + 1) g θ * ((1 : ℝ) - 0) ^ (n + 1) / ((n + 1).factorial : ℝ) =
        ∑ p ∈ Finset.antidiagonal (n + 1),
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 f θ θ := by
      have hline := iteratedDeriv_affine_line_div_factorial (n + 1) hf 0 0 1 1 θ
      simp only [zero_add, one_mul, one_pow, mul_one] at hline
      rw [sub_zero, one_pow, mul_one, div_eq_inv_mul, ← one_div]
      exact hline
    simpa only [g, htaylor, hrem_rhs] using hrem

/-- Any function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on
$(-\varepsilon, 1 + \varepsilon)^2$ ($\varepsilon > 0$) agrees on
$(-\varepsilon / 2, 1 + \varepsilon / 2)^2$ (and hence on a neighborhood of every point of
$[0, 1]^2$) with a globally $C^\infty$ function $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem exists_contDiff_eq_on_box {f : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε))) :
    ∃ F : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
      (∀ x ∈ Set.Ioo (-ε / 2) (1 + ε / 2), ∀ y ∈ Set.Ioo (-ε / 2) (1 + ε / 2),
        F x y = f x y) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ j m : ℕ,
        mixedPartialAB j m f a b = mixedPartialAB j m F a b) := by
  let b : ContDiffBump ((1 / 2 : ℝ)) :=
    { rIn := 1 / 2 + ε / 2
      rOut := 1 / 2 + 3 * ε / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let χ : ℝ × ℝ → ℝ := fun p ↦ b p.1 * b p.2
  let F : ℝ → ℝ → ℝ := fun x y ↦ χ (x, y) * f x y
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (b.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  let U : Set (ℝ × ℝ) := Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)
  let K : Set (ℝ × ℝ) :=
    Metric.closedBall (1 / 2 : ℝ) (1 / 2 + 3 * ε / 4) ×ˢ
      Metric.closedBall (1 / 2 : ℝ) (1 / 2 + 3 * ε / 4)
  have hK_closed : IsClosed K := Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  have hsupp_K : Function.support χ ⊆ K := by
    intro p hp
    have hp1 : p.1 ∈ Function.support b := fun h0 ↦ hp (by simp [χ, h0])
    have hp2 : p.2 ∈ Function.support b := fun h0 ↦ hp (by simp [χ, h0])
    rw [b.support_eq] at hp1 hp2
    exact ⟨ Metric.ball_subset_closedBall hp1, Metric.ball_subset_closedBall hp2 ⟩
  have hK_sub_U : K ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx hy
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hpK : p ∈ K
    · have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) p :=
        hf.contDiffAt (hU_open.mem_nhds (hK_sub_U hpK))
      exact (hχ_smooth.contDiffAt.mul hf_at)
    · have hzero : Function.uncurry F =ᶠ[nhds p] 0 := by
        refine Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hpK) fun q hq ↦ ?_
        have hχ0 : χ q = 0 := by
          by_contra hne
          exact hq (hsupp_K hne)
        rcases q with ⟨qx, qy⟩
        simp [Function.uncurry, F, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have heq_box : ∀ x ∈ Set.Ioo (-ε / 2) (1 + ε / 2), ∀ y ∈ Set.Ioo (-ε / 2) (1 + ε / 2),
      F x y = f x y := by
    intro x hx y hy
    have hbx : b x = 1 := by
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [b]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hby : b y = 1 := by
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [b]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp [F, χ, hbx, hby]
  refine ⟨F, hF_smooth, heq_box, fun a ha b' hb j m ↦ ?_⟩
  refine mixedPartialAB_congr_nhds j m ?_
  let V : Set (ℝ × ℝ) := Set.Ioo (-ε / 2) (1 + ε / 2) ×ˢ Set.Ioo (-ε / 2) (1 + ε / 2)
  have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have habV : (a, b') ∈ V :=
    ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  exact Filter.eventually_of_mem (hV_open.mem_nhds habV) fun q hq ↦ (heq_box q.1 hq.1 q.2 hq.2).symm

/-- Local two-variable Leibniz product rule on $[0, 1]^2$ for functions smooth on
$(-\varepsilon, 1 + \varepsilon)^2$. -/
theorem mixedPartialAB_mul_on (j m : ℕ) {f g : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g)
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    mixedPartialAB j m (fun a' b' ↦ f a' b' * g a' b') a b =
      ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (m + 1),
        (j.choose p : ℝ) * (m.choose q : ℝ) *
          mixedPartialAB p q f a b * mixedPartialAB (j - p) (m - q) g a b := by
  obtain ⟨F, hF, hFeq, hFpart⟩ := exists_contDiff_eq_on_box hε hf
  obtain ⟨G, hG, hGeq, hGpart⟩ := exists_contDiff_eq_on_box hε hg
  have hprod : mixedPartialAB j m (fun a' b' ↦ f a' b' * g a' b') a b =
      mixedPartialAB j m (fun a' b' ↦ F a' b' * G a' b') a b := by
    refine mixedPartialAB_congr_nhds j m ?_
    let V : Set (ℝ × ℝ) := Set.Ioo (-ε / 2) (1 + ε / 2) ×ˢ Set.Ioo (-ε / 2) (1 + ε / 2)
    have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
    have habV : (a, b) ∈ V :=
      ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
    refine Filter.eventually_of_mem (hV_open.mem_nhds habV) fun q hq ↦ ?_
    rw [hFeq q.1 hq.1 q.2 hq.2, hGeq q.1 hq.1 q.2 hq.2]
  rw [hprod, mixedPartialAB_mul j m hF hG a b]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hFpart a ha b hb p q, hGpart a ha b hb (j - p) (m - q)]

/-- Local version of `taylor_2d_unit_of_contDiff` for a function $f$ that is $C^\infty$ on
$(-\varepsilon, 1 + \varepsilon)^2$ ($\varepsilon > 0$). -/
theorem taylor_2d_unit (k : ℕ) {f : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε))) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      f 1 1 -
        (∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 f 0 0) =
        ∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 f θ θ := by
  obtain ⟨F, hF, hFeq, hFpart⟩ := exists_contDiff_eq_on_box hε hf
  obtain ⟨θ, hθ, hrem⟩ := taylor_2d_unit_of_contDiff k hF
  refine ⟨θ, hθ, ?_⟩
  have h11 : F 1 1 = f 1 1 :=
    hFeq 1 ⟨by linarith, by linarith⟩ 1 ⟨by linarith, by linarith⟩
  have h00_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsum0 : (∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 f 0 0) =
      ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 F 0 0 :=
    Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [hFpart 0 h00_mem 0 h00_mem p.1 p.2]
  have hsumθ : (∑ p ∈ Finset.antidiagonal k,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 f θ θ) =
      ∑ p ∈ Finset.antidiagonal k,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 F θ θ :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hFpart θ hθ θ hθ p.1 p.2]
  rw [← h11, hsum0, hsumθ]
  exact hrem

end

end

end Papers.arxiv_2409_04287
