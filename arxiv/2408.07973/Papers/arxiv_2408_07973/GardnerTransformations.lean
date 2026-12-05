module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2408_07973.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Gardner and Miura Transformations and Jet-Space Scaling Derivations

This module formalizes Section 10 and the Miura specialization in Section 12 of Hereman and Göktaş
(*Using Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons
of the Gardner Equation*, `arXiv:2408.07973v1`).

## Main declarations

- `Papers.arxiv_2408_07973.gardnerTransform`, `gardnerTransform_residual_identity`, and
  `IsGardnerSolution.gardnerTransform`: the Gardner transformation mapping Gardner solutions to
  KdV solutions via its exact off-shell operator factorization, together with the jet-space
  scaling-ansatz derivations (`candidateGardnerTransform_kdv_iff`,
  `candidateGardnerTransform_kdv_solved_iff`, `gardner_connecting_operator_system_iff`,
  `gardner_connecting_operator_solved_iff`).
- `Papers.arxiv_2408_07973.miuraTransform`, `miuraTransform_residual_identity`, and
  `IsMKdVSolution.miuraTransform`: the $\alpha = 0$ Miura transformation specialization.
- `Papers.arxiv_2408_07973.gardnerTransform_defocusing_soliton_witness` and
  `Papers.arxiv_2408_07973.miuraTransform_kink_witness`: explicit non-constant defocusing
  solitary-wave witnesses instantiating `IsGardnerSolution.gardnerTransform` and
  `IsMKdVSolution.miuraTransform`.

## Source correspondence

- `arXiv:2408.07973v1`, Section 10 (`\ref{gardnertfgardnertokdv}`–`\ref{gardneroperatorsystem}`)
  and Section 12 (`\ref{miuratfmkdvtokdv}`, `\ref{miuraconnectkdvmkdv}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07973

open MvPolynomial PaperLib.MvPolynomial

/-! ### 0. Shared private calculus helpers -/

section PrivateCalculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

private lemma hasDerivAt_prod_left (t x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

private lemma hasDerivAt_prod_right (t x : ℝ) : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_id x)

private lemma contDiff_iteratedDeriv_of_add {n k : ℕ} {f : ℝ → 𝕜}
    (hf : ContDiff ℝ (n + k : ℕ) f) : ContDiff ℝ (n : ℕ) (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) :=
      ih (n := n + 1) (by
        have hc : ((n + 1 + k : ℕ) : WithTop ℕ∞) = ((n + (k + 1) : ℕ) : WithTop ℕ∞) := by
          congr 1; omega
        rwa [hc])
    have hfun : deriv (iteratedDeriv k f) = fun x ↦ fderiv ℝ (iteratedDeriv k f) x 1 := by
      funext x
      have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      exact ((h1.of_le hle).differentiable (by norm_num) x).hasFDerivAt.hasDerivAt.deriv
    rw [hfun]
    exact (h1.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma hasDerivAt_iteratedDeriv_of_contDiff {k : ℕ} {f : ℝ → 𝕜}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have h1 : ContDiff ℝ (1 : ℕ) (iteratedDeriv k f) :=
    contDiff_iteratedDeriv_of_add (n := 1) (k := k) (by
      have hc : ((1 + k : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) := by congr 1; omega
      rwa [hc])
  have hd := (h1.differentiable (by norm_num) x).hasDerivAt
  rwa [← iteratedDeriv_succ] at hd

private lemma contDiff_spatial_slice {m : WithTop ℕ∞} {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ m (Function.uncurry f)) (t : ℝ) : ContDiff ℝ m (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_time_slice {m : WithTop ℕ∞} {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ m (Function.uncurry f)) (x : ℝ) : ContDiff ℝ m (fun s ↦ f s x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_spatial_deriv {n : ℕ} {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry f)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry fun t x ↦ deriv (f t) x) := by
  have hfun : (Function.uncurry fun t x ↦ deriv (f t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    funext ⟨t, x⟩
    rw [Function.uncurry_apply_pair]
    have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    have hdiff := (hf.of_le hle).differentiable (by norm_num) (t, x)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)).deriv
  rw [hfun]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma hasDerivAt_spatial_deriv_t {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (fun s ↦ deriv (f s) x)
      (deriv (fun y ↦ deriv (fun s ↦ f s y) t) x) t ∧
    HasDerivAt (fun y ↦ deriv (fun s ↦ f s y) t)
      (deriv (fun y ↦ deriv (fun s ↦ f s y) t) x) x := by
  have hcd_fd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := (t, x))
  have hfd := (hcd_fd.differentiable (by norm_num) (t, x)).hasFDerivAt
  have hfx_eq : ∀ s y, deriv (f s) y = fderiv ℝ (Function.uncurry f) (s, y) (0, 1) := fun s y ↦ by
    have hd := (hf.differentiable (by norm_num) (s, y)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_prod_right s y)
    exact hd.deriv
  have hft_eq : ∀ s y, deriv (fun τ ↦ f τ y) s = fderiv ℝ (Function.uncurry f) (s, y) (1, 0) :=
    fun s y ↦ by
      have hd := (hf.differentiable (by norm_num) (s, y)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_prod_left s y)
      exact hd.deriv
  have hdt_fx : HasDerivAt (fun s ↦ deriv (f s) x)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) (1, 0)) t := by
    rw [show (fun s ↦ deriv (f s) x) = fun s ↦ fderiv ℝ (Function.uncurry f) (s, x) (0, 1) from
      funext fun s ↦ hfx_eq s x]
    exact ((hcd_fd.clm_apply contDiff_const).differentiable (by norm_num)
      (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_left t x)
  have hdx_ft : HasDerivAt (fun y ↦ deriv (fun s ↦ f s y) t)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) (0, 1)) x := by
    rw [show (fun y ↦ deriv (fun s ↦ f s y) t) =
        fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0) from funext fun y ↦ hft_eq t y]
    exact ((hcd_fd.clm_apply contDiff_const).differentiable (by norm_num)
      (t, x)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)
  have hschwarz :
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) (1, 0) =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) (0, 1) := by
    have hl := ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (t, x) hfd).fderiv
    have hr := ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (t, x) hfd).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))) ∘
        fderiv ℝ (Function.uncurry f)) (t, x) (1, 0) =
      fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))) ∘
        fderiv ℝ (Function.uncurry f)) (t, x) (0, 1)
    rw [hl, hr]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
      (hsym (0, 1) (1, 0)).symm
  rw [hdx_ft.deriv]
  exact ⟨hschwarz ▸ hdt_fx, hdx_ft⟩

end PrivateCalculus

/-! ### 1. Gardner and Miura transformations (Sections 10 & 12) -/

section GardnerAndMiura

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- The Gardner transformation:
$u = \frac{\beta}{\gamma}\left(v^2 + c v_x + \frac{\alpha}{\beta} v\right)$, where
$c^2 = -6/\beta$ (recovering $c = \pm\sqrt{-6/\beta}$ over $\mathbb{R}$ when $\beta < 0$, and
over $\mathbb{C}$ for every $\beta \ne 0$). -/
noncomputable def gardnerTransform (α β γ c : 𝕜) (v : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  (β / γ) * (v t x ^ 2 + c * deriv (v t) x + (α / β) * v t x)

/-- Definitional characterization of `gardnerTransform`. -/
lemma gardnerTransform_def (α β γ c : 𝕜) (v : ℝ → ℝ → 𝕜) (t x : ℝ) :
    gardnerTransform α β γ c v t x =
      (β / γ) * (v t x ^ 2 + c * deriv (v t) x + (α / β) * v t x) := by
  rfl

/-- Pointwise evaluation of `gardnerTransform`. -/
@[simp]
lemma gardnerTransform_apply (α β γ c : 𝕜) (v : ℝ → ℝ → 𝕜) (t x : ℝ) :
    gardnerTransform α β γ c v t x =
      (β / γ) * (v t x ^ 2 + c * deriv (v t) x + (α / β) * v t x) := by
  rfl

private lemma gardnerTransform_spatial_derivs {α β c : 𝕜} {v : ℝ → ℝ → 𝕜} {t : ℝ}
    (hv : ContDiff ℝ 4 (v t)) (x : ℝ) :
    let w := fun y ↦ v t y ^ 2 + c * deriv (v t) y + (α / β) * v t y
    deriv w x = 2 * v t x * deriv (v t) x + c * iteratedDeriv 2 (v t) x +
        (α / β) * deriv (v t) x ∧
    iteratedDeriv 3 w x = 6 * deriv (v t) x * iteratedDeriv 2 (v t) x +
        2 * v t x * iteratedDeriv 3 (v t) x + c * iteratedDeriv 4 (v t) x +
        (α / β) * iteratedDeriv 3 (v t) x := by
  intro w
  have h0 : ∀ y, HasDerivAt (v t) (deriv (v t) y) y :=
    fun y ↦ (hv.differentiable (by norm_num) y).hasDerivAt
  have h1 : ∀ y, HasDerivAt (deriv (v t)) (iteratedDeriv 2 (v t) y) y := fun y ↦ by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (hv.of_le (by norm_num)) y
  have h2 : ∀ y, HasDerivAt (iteratedDeriv 2 (v t)) (iteratedDeriv 3 (v t) y) y :=
    fun y ↦ hasDerivAt_iteratedDeriv_of_contDiff (k := 2) (hv.of_le (by norm_num)) y
  have hw1 : ∀ y, HasDerivAt w
      (2 * v t y * deriv (v t) y + c * iteratedDeriv 2 (v t) y +
        (α / β) * deriv (v t) y) y := fun y ↦ by
    convert (((h0 y).pow 2).add ((h1 y).const_mul c)).add ((h0 y).const_mul (α / β)) using 1; ring
  have hw2 : ∀ y, HasDerivAt
      (fun z ↦ 2 * v t z * deriv (v t) z + c * iteratedDeriv 2 (v t) z +
        (α / β) * deriv (v t) z)
      (2 * deriv (v t) y ^ 2 + 2 * v t y * iteratedDeriv 2 (v t) y +
        c * iteratedDeriv 3 (v t) y + (α / β) * iteratedDeriv 2 (v t) y) y := fun y ↦ by
    convert ((((h0 y).const_mul 2).mul (h1 y)).add ((h2 y).const_mul c)).add
      ((h1 y).const_mul (α / β)) using 1
    ring
  have hw3 : HasDerivAt
      (fun z ↦ 2 * deriv (v t) z ^ 2 + 2 * v t z * iteratedDeriv 2 (v t) z +
        c * iteratedDeriv 3 (v t) z + (α / β) * iteratedDeriv 2 (v t) z)
      (6 * deriv (v t) x * iteratedDeriv 2 (v t) x + 2 * v t x * iteratedDeriv 3 (v t) x +
        c * iteratedDeriv 4 (v t) x + (α / β) * iteratedDeriv 3 (v t) x) x := by
    have h3 := hasDerivAt_iteratedDeriv_of_contDiff (k := 3) hv x
    convert (((((h1 x).pow 2).const_mul 2).add (((h0 x).const_mul 2).mul (h2 x))).add
      (h3.const_mul c)).add ((h2 x).const_mul (α / β)) using 1
    ring
  refine ⟨(hw1 x).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv w = _ from funext fun y ↦ (hw1 y).deriv,
    show deriv _ = _ from funext fun y ↦ (hw2 y).deriv]
  exact hw3.deriv

/-- Exact off-shell operator factorization identity for the Gardner transformation: for every
jointly $C^4$ field $v$, $\beta \ne 0$, $\gamma \ne 0$, and $c^2 = -6/\beta$,
$u_t + \gamma u u_x + u_{3x} =
\frac{\beta}{\gamma}\left((2v + \frac{\alpha}{\beta}) R_v + c \partial_x R_v\right)$. -/
theorem gardnerTransform_residual_identity {α β γ c : 𝕜} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hc : c ^ 2 = -6 / β) {v : ℝ → ℝ → 𝕜} (hv : ContDiff ℝ 4 (Function.uncurry v)) (t x : ℝ) :
    gardnerResidual γ 0 (gardnerTransform α β γ c v) t x =
      (β / γ) * ((2 * v t x + α / β) * gardnerResidual α β v t x +
        c * deriv (fun y ↦ gardnerResidual α β v t y) x) := by
  have hv_x := contDiff_spatial_slice hv t
  have hv_t := ((contDiff_time_slice hv x).differentiable (by norm_num) t).hasDerivAt
  obtain ⟨hvxt, hvtx⟩ := hasDerivAt_spatial_deriv_t (hv.of_le (by norm_num)) t x
  have hut : deriv (fun s ↦ gardnerTransform α β γ c v s x) t =
      (β / γ) * (2 * v t x * deriv (fun s ↦ v s x) t +
        c * deriv (fun y ↦ deriv (fun s ↦ v s y) t) x +
        (α / β) * deriv (fun s ↦ v s x) t) := by
    have hd : HasDerivAt (fun s ↦ gardnerTransform α β γ c v s x)
        ((β / γ) * (2 * v t x * deriv (fun s ↦ v s x) t +
          c * deriv (fun y ↦ deriv (fun s ↦ v s y) t) x +
          (α / β) * deriv (fun s ↦ v s x) t)) t := by
      simp only [gardnerTransform_def]
      convert (((hv_t.pow 2).add (hvxt.const_mul c)).add
        (hv_t.const_mul (α / β))).const_mul (β / γ) using 1
      ring
    exact hd.deriv
  obtain ⟨hwx, hw3x⟩ := gardnerTransform_spatial_derivs (α := α) (β := β) (c := c) hv_x x
  have hux : deriv (gardnerTransform α β γ c v t) x =
      (β / γ) * (2 * v t x * deriv (v t) x + c * iteratedDeriv 2 (v t) x +
        (α / β) * deriv (v t) x) := by
    change deriv (fun y ↦ (β / γ) * (v t y ^ 2 + c * deriv (v t) y + (α / β) * v t y)) x = _
    rw [deriv_const_mul_field, hwx]
  have hu3x : iteratedDeriv 3 (gardnerTransform α β γ c v t) x =
      (β / γ) * (6 * deriv (v t) x * iteratedDeriv 2 (v t) x +
        2 * v t x * iteratedDeriv 3 (v t) x + c * iteratedDeriv 4 (v t) x +
        (α / β) * iteratedDeriv 3 (v t) x) := by
    have hfun : gardnerTransform α β γ c v t =
        (β / γ) • fun y ↦ v t y ^ 2 + c * deriv (v t) y + (α / β) * v t y :=
      funext fun y ↦ by simp [smul_eq_mul]
    rw [hfun, iteratedDeriv_const_smul_field, hw3x, smul_eq_mul]
  have hRx : deriv (fun y ↦ gardnerResidual α β v t y) x =
      deriv (fun y ↦ deriv (fun s ↦ v s y) t) x +
      α * (deriv (v t) x ^ 2 + v t x * iteratedDeriv 2 (v t) x) +
      β * (2 * v t x * deriv (v t) x ^ 2 + v t x ^ 2 * iteratedDeriv 2 (v t) x) +
      iteratedDeriv 4 (v t) x := by
    have h0 := (hv_x.differentiable (by norm_num) x).hasDerivAt
    have h1 : HasDerivAt (deriv (v t)) (iteratedDeriv 2 (v t) x) x := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (hv_x.of_le (by norm_num)) x
    have h3 : HasDerivAt (iteratedDeriv 3 (v t)) (iteratedDeriv 4 (v t) x) x :=
      hasDerivAt_iteratedDeriv_of_contDiff (k := 3) hv_x x
    have hterm1 : HasDerivAt (fun y ↦ α * v t y * deriv (v t) y)
        (α * (deriv (v t) x ^ 2 + v t x * iteratedDeriv 2 (v t) x)) x := by
      convert (h0.const_mul α).mul h1 using 1; ring
    have hterm2 : HasDerivAt (fun y ↦ β * v t y ^ 2 * deriv (v t) y)
        (β * (2 * v t x * deriv (v t) x ^ 2 + v t x ^ 2 * iteratedDeriv 2 (v t) x)) x := by
      convert ((h0.pow 2).const_mul β).mul h1 using 1
      simp only [Pi.pow_apply]; ring
    have hR : HasDerivAt (fun y ↦ gardnerResidual α β v t y)
        (deriv (fun y ↦ deriv (fun s ↦ v s y) t) x +
          α * (deriv (v t) x ^ 2 + v t x * iteratedDeriv 2 (v t) x) +
          β * (2 * v t x * deriv (v t) x ^ 2 + v t x ^ 2 * iteratedDeriv 2 (v t) x) +
          iteratedDeriv 4 (v t) x) x := by
      simp only [gardnerResidual_def]
      exact ((hvtx.add hterm1).add hterm2).add h3
    exact hR.deriv
  rw [gardnerResidual_def, gardnerResidual_def, hut, hux, hu3x, hRx, gardnerTransform_def]
  have hbc : β * c ^ 2 = -6 := by rw [hc, mul_div_cancel₀ _ hβ]
  field_simp [hβ, hγ]
  linear_combination γ ^ 2 * β * deriv (v t) x * iteratedDeriv 2 (v t) x * hbc

/-- The Gardner transformation maps every jointly $C^4$ solution of the Gardner equation
($\beta \ne 0$) to a solution of the KdV equation with parameter $\gamma \ne 0$. -/
theorem IsGardnerSolution.gardnerTransform {α β γ c : 𝕜} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hc : c ^ 2 = -6 / β) {v : ℝ → ℝ → 𝕜} (hv : ContDiff ℝ 4 (Function.uncurry v))
    (hsol : IsGardnerSolution α β v) :
    IsKdVSolution γ (Papers.arxiv_2408_07973.gardnerTransform α β γ c v) := by
  have hvx_cd := contDiff_spatial_deriv (n := 3) hv
  have hv3 := hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hu_cd : ContDiff ℝ 3
      (Function.uncurry (Papers.arxiv_2408_07973.gardnerTransform α β γ c v)) := by
    have hfun : Function.uncurry (Papers.arxiv_2408_07973.gardnerTransform α β γ c v) =
        fun p : ℝ × ℝ ↦ (β / γ) * (Function.uncurry v p ^ 2 +
          c * Function.uncurry (fun t x ↦ deriv (v t) x) p +
          (α / β) * Function.uncurry v p) := rfl
    rw [hfun]
    exact contDiff_const.mul (((hv3.pow 2).add (contDiff_const.mul hvx_cd)).add
      (contDiff_const.mul hv3))
  have hres0 := (isGardnerSolution_iff.mp hsol).2.2
  rw [isKdVSolution_def, isGardnerSolution_iff]
  refine ⟨fun t x ↦ (contDiff_time_slice hu_cd x).differentiable (by norm_num) t,
    fun t ↦ contDiff_spatial_slice hu_cd t, fun t x ↦ ?_⟩
  rw [gardnerTransform_residual_identity hβ hγ hc hv t x,
    show (fun y ↦ gardnerResidual α β v t y) = fun _ ↦ 0 from funext fun y ↦ hres0 t y,
    deriv_const]
  simp [hres0 t x]

/-- The Miura transformation: the $\alpha = 0$ specialization of the Gardner transformation,
$u = \frac{\beta}{\gamma}(v^2 + c v_x)$ with $c^2 = -6/\beta$. -/
noncomputable def miuraTransform (β γ c : 𝕜) (v : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  (β / γ) * (v t x ^ 2 + c * deriv (v t) x)

/-- Definitional characterization of `miuraTransform`. -/
lemma miuraTransform_def (β γ c : 𝕜) (v : ℝ → ℝ → 𝕜) (t x : ℝ) :
    miuraTransform β γ c v t x = (β / γ) * (v t x ^ 2 + c * deriv (v t) x) := by
  rfl

/-- Pointwise evaluation of `miuraTransform`. -/
@[simp]
lemma miuraTransform_apply (β γ c : 𝕜) (v : ℝ → ℝ → 𝕜) (t x : ℝ) :
    miuraTransform β γ c v t x = (β / γ) * (v t x ^ 2 + c * deriv (v t) x) := by
  rfl

/-- `miuraTransform` is the $\alpha = 0$ specialization of `gardnerTransform`. -/
lemma miuraTransform_eq_gardnerTransform (β γ c : 𝕜) (v : ℝ → ℝ → 𝕜) :
    miuraTransform β γ c v = gardnerTransform 0 β γ c v := by
  funext t x; simp

/-- Exact off-shell operator factorization identity for the Miura transformation. -/
theorem miuraTransform_residual_identity {β γ c : 𝕜} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hc : c ^ 2 = -6 / β) {v : ℝ → ℝ → 𝕜} (hv : ContDiff ℝ 4 (Function.uncurry v)) (t x : ℝ) :
    gardnerResidual γ 0 (miuraTransform β γ c v) t x =
      (β / γ) * (2 * v t x * gardnerResidual 0 β v t x +
        c * deriv (fun y ↦ gardnerResidual 0 β v t y) x) := by
  rw [miuraTransform_eq_gardnerTransform, gardnerTransform_residual_identity hβ hγ hc hv t x]; simp

/-- The Miura transformation maps every jointly $C^4$ mKdV solution ($\beta \ne 0$) to a KdV
solution with parameter $\gamma \ne 0$. -/
theorem IsMKdVSolution.miuraTransform {β γ c : 𝕜} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hc : c ^ 2 = -6 / β) {v : ℝ → ℝ → 𝕜} (hv : ContDiff ℝ 4 (Function.uncurry v))
    (hsol : IsMKdVSolution β v) :
    IsKdVSolution γ (Papers.arxiv_2408_07973.miuraTransform β γ c v) := by
  rw [miuraTransform_eq_gardnerTransform]
  rw [isMKdVSolution_def] at hsol
  exact hsol.gardnerTransform hβ hγ hc hv

end GardnerAndMiura

/-! ### 2. Jet-space scaling-ansatz derivation of the Gardner transformation (Section 10) -/

section GardnerJetDerivation

/-- Candidate Gardner transformation in jet space:
$u = c_1 v^2 + \alpha c_2 v + \alpha^2 c_3 + c_4 v_x$. -/
noncomputable def candidateGardnerTransform {R : Type*} [CommRing R]
    (c₁ c₂ c₃ c₄ α : R) : MvPolynomial ℕ R :=
  C c₁ * X 0 ^ 2 + C (α * c₂) * X 0 + C (α ^ 2 * c₃) + C c₄ * X 1

/-- Definitional characterization of `candidateGardnerTransform`. -/
lemma candidateGardnerTransform_def {R : Type*} [CommRing R] (c₁ c₂ c₃ c₄ α : R) :
    candidateGardnerTransform c₁ c₂ c₃ c₄ α =
      C c₁ * X 0 ^ 2 + C (α * c₂) * X 0 + C (α ^ 2 * c₃) + C c₄ * X 1 := by
  rfl

private lemma deriv_C_zero {R : Type*} [CommRing R]
    (d : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R)) (r : R) :
    d (C r) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma dx_gardnerF {R : Type*} [CommRing R] (α β : R) :
    natShiftDerivation R (gardnerF α β) =
      -(C α * X 1 ^ 2 + C α * X 0 * X 2 + C (2 * β) * X 0 * X 1 ^ 2 +
        C β * X 0 ^ 2 * X 2 + X 4) := by
  rw [gardnerF_def]
  simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
    natShiftDerivation_X, smul_eq_mul]
  rw [show C (2 * β) = (2 : MvPolynomial ℕ R) * C β by rw [map_mul, map_ofNat]]
  ring

private lemma candidateGardnerTransform_evo {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ : R) :
    evolutionDeriv (gardnerF α β) (candidateGardnerTransform c₁ c₂ c₃ c₄ α) =
      (C (2 * c₁) * X 0 + C (α * c₂)) * gardnerF α β +
        C c₄ * natShiftDerivation R (gardnerF α β) := by
  simp only [candidateGardnerTransform_def, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    deriv_C_zero, evolutionDeriv_X, Function.iterate_zero, id_eq, Function.iterate_one, smul_eq_mul]
  rw [show C (2 * c₁) = (2 : MvPolynomial ℕ R) * C c₁ by rw [map_mul, map_ofNat]]
  ring

private lemma candidateGardnerTransform_kdv_expand {R : Type*} [CommRing R]
    (α β γ c₁ c₂ c₃ c₄ : R) :
    let u := candidateGardnerTransform c₁ c₂ c₃ c₄ α
    let Dx := natShiftDerivation R
    evolutionDeriv (gardnerF α β) u + C γ * u * Dx u + (⇑Dx)^[3] u =
      C (6 * c₁ + γ * c₄ ^ 2) * (X 1 * X 2) +
      C (2 * c₁ * (γ * c₁ - β)) * (X 0 ^ 3 * X 1) +
      C (c₄ * (γ * c₁ - β)) * (X 0 ^ 2 * X 2 + 2 * X 0 * X 1 ^ 2) +
      C (α * (3 * γ * c₁ * c₂ - β * c₂ - 2 * c₁)) * (X 0 ^ 2 * X 1) +
      C (α * c₄ * (γ * c₂ - 1)) * (X 0 * X 2 + X 1 ^ 2) +
      C (α ^ 2 * (γ * c₂ ^ 2 - c₂ + 2 * γ * c₁ * c₃)) * (X 0 * X 1) +
      C (α ^ 2 * γ * c₃ * c₄) * X 2 +
      C (α ^ 3 * γ * c₂ * c₃) * X 1 := by
  intro u Dx
  have hDx1 : Dx u = C (2 * c₁) * X 0 * X 1 + C (α * c₂) * X 1 + C c₄ * X 2 := by
    simp only [u, Dx, candidateGardnerTransform_def, map_add, Derivation.leibniz,
      Derivation.leibniz_pow, deriv_C_zero, natShiftDerivation_X, smul_eq_mul]
    rw [show C (2 * c₁) = (2 : MvPolynomial ℕ R) * C c₁ by rw [map_mul, map_ofNat]]
    ring
  have hDx2 : Dx (Dx u) =
      C (2 * c₁) * X 1 ^ 2 + C (2 * c₁) * X 0 * X 2 + C (α * c₂) * X 2 + C c₄ * X 3 := by
    rw [hDx1]
    simp only [Dx, map_add, Derivation.leibniz, deriv_C_zero, natShiftDerivation_X, smul_eq_mul]
    ring
  have hDx3 : (⇑Dx)^[3] u =
      C (6 * c₁) * X 1 * X 2 + C (2 * c₁) * X 0 * X 3 + C (α * c₂) * X 3 + C c₄ * X 4 := by
    change Dx (Dx (Dx u)) = _
    rw [hDx2]
    simp only [Dx, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      natShiftDerivation_X, smul_eq_mul]
    rw [show C (6 * c₁) = (3 : MvPolynomial ℕ R) * C (2 * c₁) by
      rw [← map_ofNat C 3, ← map_mul]; congr 1; ring]
    ring
  rw [show evolutionDeriv (gardnerF α β) u = _ from candidateGardnerTransform_evo α β c₁ c₂ c₃ c₄,
    hDx3, hDx1, dx_gardnerF, gardnerF_def]
  dsimp only [u]
  rw [candidateGardnerTransform_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- Vanishing of the KdV residual on the Gardner jet space for the quadratic scaling-symmetry
ansatz with $c_4 \ne 0$, $\alpha \ne 0$, $\gamma \ne 0$ is equivalent to $c_3 = 0$ and the
coupled algebraic coefficient system. -/
theorem candidateGardnerTransform_kdv_iff {K : Type*} [Field K]
    {α β γ c₁ c₂ c₃ c₄ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) (hc4 : c₄ ≠ 0) :
    evolutionDeriv (gardnerF α β) (candidateGardnerTransform c₁ c₂ c₃ c₄ α) +
        C γ * candidateGardnerTransform c₁ c₂ c₃ c₄ α *
          natShiftDerivation K (candidateGardnerTransform c₁ c₂ c₃ c₄ α) +
        (⇑(natShiftDerivation K))^[3] (candidateGardnerTransform c₁ c₂ c₃ c₄ α) = 0 ↔
      c₃ = 0 ∧ γ * c₁ - β = 0 ∧ γ * c₂ - 1 = 0 ∧ 6 * c₁ + γ * c₄ ^ 2 = 0 ∧
        3 * γ * c₁ * c₂ - β * c₂ - 2 * c₁ = 0 := by
  rw [candidateGardnerTransform_kdv_expand]
  constructor
  · intro h
    have heval : ∀ a b d : K,
        (6 * c₁ + γ * c₄ ^ 2) * (b * d) + 2 * c₁ * (γ * c₁ - β) * (a ^ 3 * b) +
          c₄ * (γ * c₁ - β) * (a ^ 2 * d + 2 * a * b ^ 2) +
          α * (3 * γ * c₁ * c₂ - β * c₂ - 2 * c₁) * (a ^ 2 * b) +
          α * c₄ * (γ * c₂ - 1) * (a * d + b ^ 2) +
          α ^ 2 * (γ * c₂ ^ 2 - c₂ + 2 * γ * c₁ * c₃) * (a * b) +
          α ^ 2 * γ * c₃ * c₄ * d + α ^ 3 * γ * c₂ * c₃ * b = 0 := fun a b d ↦ by
      have h0 := congr_arg (MvPolynomial.eval fun n : ℕ ↦
        if n = 0 then a else if n = 1 then b else if n = 2 then d else 0) h
      simpa using h0
    have h001 : α ^ 2 * γ * c₃ * c₄ = 0 := by simpa using heval 0 0 1
    have hc3 : c₃ = 0 := by
      have hre : (α ^ 2 * γ * c₄) * c₃ = 0 := by linear_combination h001
      exact (mul_eq_zero.mp hre).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hγ) hc4)
    have h010 : α * c₄ * (γ * c₂ - 1) = 0 := by simpa [hc3] using heval 0 1 0
    have hc2 : γ * c₂ - 1 = 0 := (mul_eq_zero.mp h010).resolve_left (mul_ne_zero hα hc4)
    have h011 : 6 * c₁ + γ * c₄ ^ 2 = 0 := by simpa [hc3, hc2] using heval 0 1 1
    have h101 : c₄ * (γ * c₁ - β) = 0 := by simpa [hc3, hc2] using heval 1 0 1
    have hc1 : γ * c₁ - β = 0 := (mul_eq_zero.mp h101).resolve_left hc4
    exact ⟨hc3, hc1, hc2, h011, by linear_combination c₂ * hc1 + 2 * c₁ * hc2⟩
  · rintro ⟨hc3, hc1, hc2, hc4eq, hcomb⟩
    have h8 : γ * c₂ ^ 2 - c₂ = 0 := by linear_combination c₂ * hc2
    simp only [hc3, hc1, hc2, hc4eq, hcomb, h8, mul_zero, zero_mul, add_zero, map_zero]

/-- Unique solution of the scaling-ansatz coefficient system yielding
$c_1 = \beta/\gamma$, $c_2 = 1/\gamma$, $c_3 = 0$, and $c_4^2 = -6\beta/\gamma^2$. -/
theorem candidateGardnerTransform_kdv_solved_iff {K : Type*} [Field K]
    {α β γ c₁ c₂ c₃ c₄ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) (hc4 : c₄ ≠ 0) :
    evolutionDeriv (gardnerF α β) (candidateGardnerTransform c₁ c₂ c₃ c₄ α) +
        C γ * candidateGardnerTransform c₁ c₂ c₃ c₄ α *
          natShiftDerivation K (candidateGardnerTransform c₁ c₂ c₃ c₄ α) +
        (⇑(natShiftDerivation K))^[3] (candidateGardnerTransform c₁ c₂ c₃ c₄ α) = 0 ↔
      c₁ = β / γ ∧ c₂ = 1 / γ ∧ c₃ = 0 ∧ c₄ ^ 2 = -6 * β / γ ^ 2 := by
  rw [candidateGardnerTransform_kdv_iff hα hγ hc4]
  constructor
  · rintro ⟨hc3, hc1, hc2, hc4eq, _⟩
    have h1 : c₁ = β / γ := eq_div_of_mul_eq hγ (by linear_combination hc1)
    have h2 : c₂ = 1 / γ := eq_div_of_mul_eq hγ (by linear_combination hc2)
    refine ⟨h1, h2, hc3, ?_⟩
    rw [h1] at hc4eq
    field_simp [hγ] at hc4eq ⊢
    linear_combination hc4eq
  · rintro ⟨rfl, rfl, rfl, h4⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · field_simp [hγ]; ring
    · field_simp [hγ]; ring
    · field_simp [hγ] at h4 ⊢; linear_combination h4
    · field_simp [hγ]; ring

/-- Jet-space polynomial for the solved Gardner transformation
$u = \frac{\beta}{\gamma} v^2 + \frac{\alpha}{\gamma} v + \frac{\beta c}{\gamma} v_x$. -/
noncomputable def solvedGardnerTransformPoly {K : Type*} [Field K] (α β γ c : K) :
    MvPolynomial ℕ K :=
  C (β / γ) * X 0 ^ 2 + C (α / γ) * X 0 + C ((β / γ) * c) * X 1

/-- Definitional characterization of `solvedGardnerTransformPoly`. -/
lemma solvedGardnerTransformPoly_def {K : Type*} [Field K] (α β γ c : K) :
    solvedGardnerTransformPoly α β γ c =
      C (β / γ) * X 0 ^ 2 + C (α / γ) * X 0 + C ((β / γ) * c) * X 1 := by
  rfl

/-- Jet-space derivation of the linear coefficient system for the connecting differential
operator $(C_1 v + \alpha C_2)\mathrm{I} + C_3 \mathrm{D}_x$. -/
theorem gardner_connecting_operator_system_iff {K : Type*} [Field K]
    {α β γ c C₁ C₂ C₃ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hc : c ^ 2 = -6 / β) :
    C γ * solvedGardnerTransformPoly α β γ c *
          natShiftDerivation K (solvedGardnerTransformPoly α β γ c) +
        (⇑(natShiftDerivation K))^[3] (solvedGardnerTransformPoly α β γ c) =
      (C C₁ * X 0 + C (α * C₂)) * (-gardnerF α β) +
        C C₃ * natShiftDerivation K (-gardnerF α β) ↔
      γ * C₁ - 2 * β = 0 ∧ γ * C₂ - 1 = 0 ∧ γ * C₃ - β * c = 0 ∧
        γ * C₁ + β * γ * C₂ - 3 * β = 0 := by
  set u := solvedGardnerTransformPoly α β γ c
  set Dx := natShiftDerivation K
  have hu_eq : u = candidateGardnerTransform (β / γ) (1 / γ) 0 ((β / γ) * c) α := by
    simp only [u, solvedGardnerTransformPoly_def, candidateGardnerTransform_def, mul_one_div,
      mul_zero, map_zero, add_zero]
  have hvanish : evolutionDeriv (gardnerF α β) u + C γ * u * Dx u + (⇑Dx)^[3] u = 0 := by
    rw [hu_eq, candidateGardnerTransform_kdv_expand]
    have h1 : γ * (β / γ) - β = 0 := by field_simp [hγ]; ring
    have h2 : γ * (1 / γ) - 1 = 0 := by field_simp [hγ]; ring
    have h3 : 6 * (β / γ) + γ * ((β / γ) * c) ^ 2 = 0 := by
      have hbc : β * c ^ 2 = -6 := by rw [hc, mul_div_cancel₀ _ hβ]
      field_simp [hγ]; linear_combination β * hbc
    have h4 : 3 * γ * (β / γ) * (1 / γ) - β * (1 / γ) - 2 * (β / γ) = 0 := by
      field_simp [hγ]; ring
    have h5 : γ * (1 / γ) ^ 2 - 1 / γ = 0 := by field_simp [hγ]; ring
    simp only [h1, h2, h3, h4, h5, mul_zero, zero_mul, add_zero, map_zero]
  have hspatial : C γ * u * Dx u + (⇑Dx)^[3] u =
      (C (2 * (β / γ)) * X 0 + C (α * (1 / γ))) * (-gardnerF α β) +
        C ((β / γ) * c) * Dx (-gardnerF α β) := by
    have hevo : evolutionDeriv (gardnerF α β) u =
        (C (2 * (β / γ)) * X 0 + C (α * (1 / γ))) * gardnerF α β +
          C ((β / γ) * c) * Dx (gardnerF α β) := by
      rw [hu_eq]; exact candidateGardnerTransform_evo α β (β / γ) (1 / γ) 0 ((β / γ) * c)
    rw [hevo] at hvanish
    rw [map_neg]
    linear_combination hvanish
  rw [hspatial, ← sub_eq_zero]
  have hdiff_eq :
      ((C (2 * (β / γ)) * X 0 + C (α * (1 / γ))) * (-gardnerF α β) +
          C ((β / γ) * c) * Dx (-gardnerF α β)) -
        ((C C₁ * X 0 + C (α * C₂)) * (-gardnerF α β) + C C₃ * Dx (-gardnerF α β)) =
      (C (2 * (β / γ) - C₁) * X 0 + C (α * (1 / γ - C₂))) * (-gardnerF α β) +
        C ((β / γ) * c - C₃) * Dx (-gardnerF α β) := by
    simp only [map_sub, map_mul]; ring
  rw [hdiff_eq]
  constructor
  · intro h
    have heval : ∀ v : ℕ → K,
        ((2 * (β / γ) - C₁) * v 0 + α * (1 / γ - C₂)) *
            (α * v 0 * v 1 + β * v 0 ^ 2 * v 1 + v 3) +
          ((β / γ) * c - C₃) *
            (α * v 1 ^ 2 + α * v 0 * v 2 + 2 * β * v 0 * v 1 ^ 2 +
              β * v 0 ^ 2 * v 2 + v 4) = 0 := fun v ↦ by
      have h0 := congr_arg (MvPolynomial.eval v) h
      rw [map_neg, dx_gardnerF, gardnerF_def] at h0
      simpa [neg_neg] using h0
    have h4 : (β / γ) * c - C₃ = 0 := by simpa using heval (fun n ↦ if n = 4 then 1 else 0)
    have h3 : α * (1 / γ - C₂) = 0 := by simpa using heval (fun n ↦ if n = 3 then 1 else 0)
    have hC2' : 1 / γ - C₂ = 0 := (mul_eq_zero.mp h3).resolve_left hα
    have h03 : 2 * (β / γ) - C₁ = 0 := by
      have htmp := heval (fun n ↦ if n = 0 ∨ n = 3 then 1 else 0)
      rw [hC2'] at htmp
      simpa using htmp
    have hC1 : γ * C₁ - 2 * β = 0 := by field_simp [hγ] at h03; linear_combination -h03
    have hC2 : γ * C₂ - 1 = 0 := by field_simp [hγ] at hC2'; linear_combination -hC2'
    have hC3 : γ * C₃ - β * c = 0 := by field_simp [hγ] at h4; linear_combination -h4
    exact ⟨hC1, hC2, hC3, by linear_combination hC1 + β * hC2⟩
  · rintro ⟨hC1, hC2, hC3, _⟩
    have e1 : 2 * (β / γ) - C₁ = 0 := by field_simp [hγ]; linear_combination -hC1
    have e2 : 1 / γ - C₂ = 0 := by field_simp [hγ]; linear_combination -hC2
    have e3 : (β / γ) * c - C₃ = 0 := by field_simp [hγ]; linear_combination -hC3
    simp only [e1, e2, e3, mul_zero, zero_mul, map_zero, add_zero]

/-- Unique solution of the connecting-operator coefficient system:
$C_1 = 2\beta/\gamma$, $C_2 = 1/\gamma$, $C_3 = (\beta/\gamma) c$. -/
theorem gardner_connecting_operator_solved_iff {K : Type*} [Field K]
    {α β γ c C₁ C₂ C₃ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hc : c ^ 2 = -6 / β) :
    C γ * solvedGardnerTransformPoly α β γ c *
          natShiftDerivation K (solvedGardnerTransformPoly α β γ c) +
        (⇑(natShiftDerivation K))^[3] (solvedGardnerTransformPoly α β γ c) =
      (C C₁ * X 0 + C (α * C₂)) * (-gardnerF α β) +
        C C₃ * natShiftDerivation K (-gardnerF α β) ↔
      C₁ = 2 * β / γ ∧ C₂ = 1 / γ ∧ C₃ = (β / γ) * c := by
  rw [gardner_connecting_operator_system_iff hα hβ hγ hc]
  constructor
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨by field_simp [hγ]; linear_combination h1,
      by field_simp [hγ]; linear_combination h2,
      by field_simp [hγ]; linear_combination h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hγ]; ring)

end GardnerJetDerivation

/-! ### 3. Non-vacuity solitary-wave witnesses for Gardner and Miura transformations -/

section NonVacuityWitnesses

private lemma hasDerivAt_tanh_sub_sq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh x

private lemma hasDerivAt_tanh_shift_t (s x y : ℝ) :
    HasDerivAt (fun τ ↦ Real.tanh (y + s * τ)) (s * (1 - Real.tanh (y + s * x) ^ 2)) x := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ y + s * τ) (0 + s * 1) x :=
    (hasDerivAt_const x y).add ((hasDerivAt_id x).const_mul s)
  rw [zero_add, mul_one] at hlin
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_tanh_sub_sq (y + s * x)).comp x hlin

private lemma deriv_tanh_add_const (a x : ℝ) :
    deriv (fun y ↦ Real.tanh (y + a)) x = 1 - Real.tanh (x + a) ^ 2 := by
  have hd : HasDerivAt (fun y ↦ Real.tanh (y + a)) (1 - Real.tanh (x + a) ^ 2) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_tanh_sub_sq (x + a)).comp x ((hasDerivAt_id x).add_const a)
  exact hd.deriv

private lemma iteratedDeriv_three_tanh_add_const (a x : ℝ) :
    iteratedDeriv 3 (fun y ↦ Real.tanh (y + a)) x =
      (-2 + 6 * Real.tanh (x + a) ^ 2) * (1 - Real.tanh (x + a) ^ 2) := by
  have h1 : ∀ y, HasDerivAt (fun z ↦ Real.tanh (z + a)) (1 - Real.tanh (y + a) ^ 2) y :=
    fun y ↦ by
      simpa [Function.comp_def] using
        (hasDerivAt_tanh_sub_sq (y + a)).comp y ((hasDerivAt_id y).add_const a)
  have hd1 : deriv (fun y ↦ Real.tanh (y + a)) = fun y ↦ 1 - Real.tanh (y + a) ^ 2 :=
    funext fun y ↦ (h1 y).deriv
  have h2 : ∀ y, HasDerivAt (fun z ↦ 1 - Real.tanh (z + a) ^ 2)
      (-2 * Real.tanh (y + a) + 2 * Real.tanh (y + a) ^ 3) y := fun y ↦ by
    convert (hasDerivAt_const y (1 : ℝ)).sub ((h1 y).pow 2) using 1
    ring
  have hd2 : iteratedDeriv 2 (fun y ↦ Real.tanh (y + a)) =
      fun y ↦ -2 * Real.tanh (y + a) + 2 * Real.tanh (y + a) ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact funext fun y ↦ (h2 y).deriv
  have h3 : HasDerivAt (fun y ↦ -2 * Real.tanh (y + a) + 2 * Real.tanh (y + a) ^ 3)
      ((-2 + 6 * Real.tanh (x + a) ^ 2) * (1 - Real.tanh (x + a) ^ 2)) x := by
    convert ((h1 x).const_mul (-2)).add (((h1 x).pow 3).const_mul 2) using 1
    ring
  rw [iteratedDeriv_succ, hd2]
  exact h3.deriv

private lemma iteratedDeriv_three_const_add (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 3 (fun y ↦ c + f y) x = iteratedDeriv 3 f x := by
  rw [iteratedDeriv_succ',
    show deriv (fun y ↦ c + f y) = deriv f from funext fun _ ↦ deriv_const_add c,
    ← iteratedDeriv_succ']

/-- Concrete non-vacuity witness for `IsGardnerSolution.gardnerTransform` on the defocusing
Gardner kink $v(t, x) = 1 + \tanh(x - 4 t)$ with $\alpha = 12$, $\beta = -6$, $\gamma = 6$,
$c = -1$: $v$ is a $C^4$ defocusing Gardner solution whose Gardner transform is the non-constant
KdV 1-soliton $u(t, x) = 2\,\mathrm{sech}^2(x - 4 t)$ solving `IsKdVSolution 6 u`. -/
theorem gardnerTransform_defocusing_soliton_witness :
    let v : ℝ → ℝ → ℝ := fun t x ↦ 1 + Real.tanh (x - 4 * t)
    IsGardnerSolution 12 (-6) v ∧
    ContDiff ℝ 4 (Function.uncurry v) ∧
    (∀ t x, gardnerTransform 12 (-6) 6 (-1) v t x = 2 / Real.cosh (x - 4 * t) ^ 2) ∧
    gardnerTransform 12 (-6) 6 (-1) v 0 0 = 2 ∧
    gardnerTransform 12 (-6) 6 (-1) v 0 1 ≠ 2 ∧
    IsKdVSolution 6 (gardnerTransform 12 (-6) 6 (-1) v) := by
  intro v
  have hv_cd : ContDiff ℝ 4 (Function.uncurry v) :=
    contDiff_const.add
      (Real.contDiff_tanh.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  have hv_sol : IsGardnerSolution 12 (-6) v := by
    refine isGardnerSolution_iff.mpr ⟨?_, ?_, ?_⟩
    · intro t x
      have hfun : (fun s ↦ v s x) = fun s ↦ 1 + Real.tanh (x + (-4) * s) :=
        funext fun s ↦ by simp [v, sub_eq_add_neg, neg_mul]
      rw [hfun]
      exact ((hasDerivAt_tanh_shift_t (-4) t x).const_add 1).differentiableAt
    · intro t
      exact (contDiff_spatial_slice hv_cd t).of_le (by norm_num)
    · intro t x
      have ht : deriv (fun s ↦ v s x) t = -4 * (1 - Real.tanh (x - 4 * t) ^ 2) := by
        have hd : HasDerivAt (fun s ↦ 1 + Real.tanh (x + (-4) * s))
            (-4 * (1 - Real.tanh (x + (-4) * t) ^ 2)) t :=
          (hasDerivAt_tanh_shift_t (-4) t x).const_add 1
        simpa [v, sub_eq_add_neg] using hd.deriv
      have hx : deriv (v t) x = 1 - Real.tanh (x - 4 * t) ^ 2 := by
        have hfun : v t = fun y ↦ 1 + Real.tanh (y + -(4 * t)) :=
          funext fun y ↦ by simp [v, sub_eq_add_neg]
        rw [hfun, deriv_const_add, deriv_tanh_add_const, ← sub_eq_add_neg]
      have h3 : iteratedDeriv 3 (v t) x =
          (-2 + 6 * Real.tanh (x - 4 * t) ^ 2) * (1 - Real.tanh (x - 4 * t) ^ 2) := by
        have hfun : v t = fun y ↦ 1 + Real.tanh (y + -(4 * t)) :=
          funext fun y ↦ by simp [v, sub_eq_add_neg]
        rw [hfun, iteratedDeriv_three_const_add, iteratedDeriv_three_tanh_add_const,
          ← sub_eq_add_neg]
      rw [gardnerResidual_def, ht, hx, h3]
      dsimp only [v]
      ring
  have hform : ∀ t x, gardnerTransform 12 (-6) 6 (-1) v t x = 2 / Real.cosh (x - 4 * t) ^ 2 := by
    intro t x
    have hx : deriv (v t) x = 1 - Real.tanh (x - 4 * t) ^ 2 := by
      have hfun : v t = fun y ↦ 1 + Real.tanh (y + -(4 * t)) :=
        funext fun y ↦ by simp [v, sub_eq_add_neg]
      rw [hfun, deriv_const_add, deriv_tanh_add_const, ← sub_eq_add_neg]
    rw [gardnerTransform_def, hx]
    dsimp only [v]
    have halg : (-6 / 6 : ℝ) * ((1 + Real.tanh (x - 4 * t)) ^ 2 +
          (-1) * (1 - Real.tanh (x - 4 * t) ^ 2) +
          (12 / (-6)) * (1 + Real.tanh (x - 4 * t))) =
        2 * (1 - Real.tanh (x - 4 * t) ^ 2) := by ring
    rw [halg, Real.one_sub_tanh_sq]
    ring
  have h00 : gardnerTransform 12 (-6) 6 (-1) v 0 0 = 2 := by
    rw [hform]; norm_num
  have h01 : gardnerTransform 12 (-6) 6 (-1) v 0 1 ≠ 2 := by
    rw [hform]
    simp only [mul_zero, sub_zero]
    rw [show (2 : ℝ) / Real.cosh 1 ^ 2 = 2 * (1 / Real.cosh 1 ^ 2) by ring,
      ← Real.one_sub_tanh_sq 1]
    have htpos : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono one_pos
    nlinarith [sq_pos_of_pos htpos]
  have hkdv : IsKdVSolution 6 (gardnerTransform 12 (-6) 6 (-1) v) :=
    hv_sol.gardnerTransform (by norm_num) (by norm_num) (by norm_num) hv_cd
  exact ⟨hv_sol, hv_cd, hform, h00, h01, hkdv⟩

/-- Concrete non-vacuity witness for `IsMKdVSolution.miuraTransform` on the defocusing mKdV kink
$v(t, x) = \tanh(x + 2 t)$ with $\beta = -6$ and $\gamma = 6$: $c = -1$ produces the non-constant
KdV solution $2\,\mathrm{sech}^2(x + 2 t) - 1$, while $c = 1$ maps the kink to the constant $-1$.
-/
theorem miuraTransform_kink_witness :
    let v : ℝ → ℝ → ℝ := fun t x ↦ Real.tanh (x + 2 * t)
    IsMKdVSolution (-6) v ∧
    ContDiff ℝ 4 (Function.uncurry v) ∧
    (∀ t x, miuraTransform (-6) 6 (-1) v t x = 2 / Real.cosh (x + 2 * t) ^ 2 - 1) ∧
    (∀ t x, miuraTransform (-6) 6 1 v t x = -1) ∧
    miuraTransform (-6) 6 (-1) v 0 0 = 1 ∧
    miuraTransform (-6) 6 (-1) v 0 1 ≠ 1 ∧
    IsKdVSolution 6 (miuraTransform (-6) 6 (-1) v) ∧
    IsKdVSolution 6 (miuraTransform (-6) 6 1 v) := by
  intro v
  have hv_cd : ContDiff ℝ 4 (Function.uncurry v) :=
    Real.contDiff_tanh.comp (contDiff_snd.add (contDiff_const.mul contDiff_fst))
  have hv_sol : IsMKdVSolution (-6) v := by
    rw [isMKdVSolution_def, isGardnerSolution_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t x
      exact (hasDerivAt_tanh_shift_t 2 t x).differentiableAt
    · intro t
      exact (contDiff_spatial_slice hv_cd t).of_le (by norm_num)
    · intro t x
      have ht : deriv (fun s ↦ v s x) t = 2 * (1 - Real.tanh (x + 2 * t) ^ 2) :=
        (hasDerivAt_tanh_shift_t 2 t x).deriv
      have hx : deriv (v t) x = 1 - Real.tanh (x + 2 * t) ^ 2 := deriv_tanh_add_const (2 * t) x
      have h3 : iteratedDeriv 3 (v t) x =
          (-2 + 6 * Real.tanh (x + 2 * t) ^ 2) * (1 - Real.tanh (x + 2 * t) ^ 2) :=
        iteratedDeriv_three_tanh_add_const (2 * t) x
      rw [gardnerResidual_def, ht, hx, h3]
      dsimp only [v]
      ring
  have hform_neg : ∀ t x, miuraTransform (-6) 6 (-1) v t x = 2 / Real.cosh (x + 2 * t) ^ 2 - 1 := by
    intro t x
    rw [miuraTransform_def, deriv_tanh_add_const (2 * t) x]
    dsimp only [v]
    have halg : (-6 / 6 : ℝ) * (Real.tanh (x + 2 * t) ^ 2 +
          (-1) * (1 - Real.tanh (x + 2 * t) ^ 2)) =
        2 * (1 - Real.tanh (x + 2 * t) ^ 2) - 1 := by ring
    rw [halg, Real.one_sub_tanh_sq]
    ring
  have hform_pos : ∀ t x, miuraTransform (-6) 6 1 v t x = -1 := by
    intro t x
    rw [miuraTransform_def, deriv_tanh_add_const (2 * t) x]
    dsimp only [v]
    ring
  have h00 : miuraTransform (-6) 6 (-1) v 0 0 = 1 := by
    rw [hform_neg]; norm_num
  have h01 : miuraTransform (-6) 6 (-1) v 0 1 ≠ 1 := by
    rw [hform_neg]
    simp only [mul_zero, add_zero]
    rw [show (2 : ℝ) / Real.cosh 1 ^ 2 = 2 * (1 / Real.cosh 1 ^ 2) by ring,
      ← Real.one_sub_tanh_sq 1]
    have htpos : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono one_pos
    nlinarith [sq_pos_of_pos htpos]
  have hkdv_neg : IsKdVSolution 6 (miuraTransform (-6) 6 (-1) v) :=
    hv_sol.miuraTransform (by norm_num) (by norm_num) (by norm_num) hv_cd
  have hkdv_pos : IsKdVSolution 6 (miuraTransform (-6) 6 1 v) :=
    hv_sol.miuraTransform (by norm_num) (by norm_num) (by norm_num) hv_cd
  exact ⟨hv_sol, hv_cd, hform_neg, hform_pos, h00, h01, hkdv_neg, hkdv_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2408_07973
