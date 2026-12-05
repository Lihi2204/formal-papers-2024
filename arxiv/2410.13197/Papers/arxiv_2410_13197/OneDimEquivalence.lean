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
public import Papers.arxiv_2410_13197.LaplaceCascade
public import Papers.arxiv_2410_13197.FirstRankSolutions
public import Papers.arxiv_2410_13197.RiccatiExamples
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# One-Dimensional Wave Equivalences, Spherical Waves, and Cylindrical Waves

Formalization of the one-dimensional coordinate reduction and examples in Section 4 (`main.tex`
lines 330–367) together with the spherical and cylindrical reductions and radial Euclidean
acoustic wave bridges in Section 5 (`main.tex` lines 471–486) of O. V. Kaptsov, *Representation of
Linear Waves in Inhomogeneous Media* (`arXiv:2410.13197v1`).

## Main declarations

* `Papers.arxiv_2410_13197.pullback_derivs_comp_space`,
  `Papers.arxiv_2410_13197.inverse_coord_first_second_deriv`,
  `Papers.arxiv_2410_13197.oneDimWave_eq_damped_iff`,
  `oneDimWave_eq_damped_inv_iff`: 1D pullback formulas and equivalence between $u_{tt} = u_{xx}
  / (a'(x))^2$ and $v_{tt} = v_{yy} + s(y) v_y$ in
  forward and inverse coordinates ($s(y) = a''/a'^2 = -x''/x'$).
* `Papers.arxiv_2410_13197.epdPrintedCoord`, `Papers.arxiv_2410_13197.epdCoord`,
  `Papers.arxiv_2410_13197.epdInvCoord`,
  `Papers.arxiv_2410_13197.not_epdPrintedCoord_reduces_powerWave`,
  `Papers.arxiv_2410_13197.not_epdPrinted_const_drift`,
  `Papers.arxiv_2410_13197.epdCoord_properties`,
  `Papers.arxiv_2410_13197.epd_reduction_iff`: Euler–Poisson–Darboux reduction (lines 341–347),
  counterexamples to the printed exponent and constant drift, and sharp repaired equivalence.
* `Papers.arxiv_2410_13197.line352PrintedCoord`,
  `Papers.arxiv_2410_13197.line354PrintedDrift`,
  `Papers.arxiv_2410_13197.genEulerDampedDrift`,
  `Papers.arxiv_2410_13197.genEulerInvCoord`,
  `Papers.arxiv_2410_13197.not_line352PrintedCoord_reduces_genEuler`,
  `Papers.arxiv_2410_13197.genEulerCoord_diffeo_properties`,
  `Papers.arxiv_2410_13197.genEuler_damped_reduction_iff`,
  `Papers.arxiv_2410_13197.line352Printed_dual_damped_reduction_iff`,
  `Papers.arxiv_2410_13197.genEulerDamped_rankOne_solution`: generalized Euler damped reduction
  (lines 349–355), counterexample, sharp repaired reduction, dual reduction, and wired rank-1
  solution.
* `Papers.arxiv_2410_13197.neg_secondDeriv_div_deriv_riccatiTanhCoord`,
  `Papers.arxiv_2410_13197.tanh4_reduction_iff`: reduction of `\label{tanh4}` to
  $v_{tt} = v_{yy} - (4 / \sinh(2 y)) v_y$ (lines 357–366).
* `Papers.arxiv_2410_13197.spherical_reduction_iff`,
  `Papers.arxiv_2410_13197.radial3D_isAcousticWaveSolutionOn_iff`,
  `Papers.arxiv_2410_13197.radial3D_quartic_spherical_solution`,
  `Papers.arxiv_2410_13197.radial3D_quartic_spherical_nonvacuous`,
  `Papers.arxiv_2410_13197.cylindrical_reduction_iff`,
  `Papers.arxiv_2410_13197.radial2D_isAcousticWaveSolutionOn_iff`,
  `Papers.arxiv_2410_13197.radial2D_log_quartic_cylindrical_solution`,
  `radial2D_log_quartic_cylindrical_nonvacuous`: spherical and cylindrical reductions, canonical
  3D and 2D radial
  Euclidean acoustic bridges via `ContDiffAt.laplacian_comp_norm`, explicit general wave
  solutions, and non-vacuity checks.

## Source correspondence

* `main.tex`, Section 4 lines 330–367 and Section 5 lines 471–486
  (`arXiv:2410.13197v1`).

## Formalization Notes

* **Section 4, lines 342–346 (Euler–Poisson–Darboux reduction)**: For $u_{tt} = x^\alpha u_{xx}$,
  line 343 substitutes $y = x^{1-\alpha}/(1-\alpha)$ (which yields $(y')^{-2} = x^{2\alpha}$, not
  $x^\alpha$) and line 346 prints constant drift $\alpha/(\alpha-1)$ instead of
  $\frac{\alpha}{\alpha - 2}\frac{1}{y}$
  (or $\frac{\alpha}{\alpha-1}\frac{1}{y}$ for $x^{2\alpha}$); see
  `not_epdPrintedCoord_reduces_powerWave`, `not_epdPrinted_const_drift`, and the sharp repair
  `epd_reduction_iff`.
* **Section 4, lines 351–355 (Generalized Euler damped reduction)**: Line 352 inherits the
  inverted cube root $((c_1 x + c_2)/(s_1 x + s_2))^{1/3}$ from `\label{B=A}`, reducing the dual
  equation $((s_1 x + s_2)^2 (c_1 x + c_2))^{4/3}$ to line 354 rather than `\label{GenEuler}`;
  for `\label{GenEuler}`, $y = \mathrm{genEulerCoord}\ s_1\ s_2\ c_1\ c_2\ x$ yields the swapped
  drift $-2(s_1 q^3 + 2 c_1 y^3)/(y(s_1 q^3 - c_1 y^3))$
  (`not_line352PrintedCoord_reduces_genEuler`, `genEuler_damped_reduction_iff`,
  `line352Printed_dual_damped_reduction_iff`).
-/

public section

namespace Papers.arxiv_2410_13197

open InnerProductSpace Laplacian Set
open scoped ContDiff Topology

/-! ### 1. General 1D Coordinate Reduction to the Damped Wave Equation -/

section OneDimPullback

private lemma diffAt2 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by norm_num)

private lemma diffAt2_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma contDiffOn_comp_space {I U V : Set ℝ} {a : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hmaps : MapsTo a U V) (ha : ContDiffOn ℝ 2 a U)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ V)) :
    ContDiffOn ℝ 2 (Function.uncurry fun t x ↦ v t (a x)) (I ×ˢ U) := by
  have hpair : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, a q.2)) (I ×ˢ U) :=
    contDiffOn_fst.prodMk (ha.comp contDiffOn_snd fun _ hq ↦ hq.2)
  exact hv.comp hpair fun _ hq ↦ ⟨hq.1, hmaps hq.2⟩

/-- Pullback of time and spatial derivatives under $u(t, x) = v(t, a(x))$:
`timeDeriv2 u t x = timeDeriv2 v t (a x)`, `spaceDeriv u t x = deriv a x * spaceDeriv v t (a x)`,
and `spaceDeriv2 u t x = deriv a x ^ 2 * spaceDeriv2 v t (a x) +
deriv (deriv a) x * spaceDeriv v t (a x)`. -/
theorem pullback_derivs_comp_space {a : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {t x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hv : ContDiffAt ℝ 2 (Function.uncurry v) (t, a x)) :
    timeDeriv2 (fun τ y ↦ v τ (a y)) t x = timeDeriv2 v t (a x) ∧
      spaceDeriv (fun τ y ↦ v τ (a y)) t x = deriv a x * spaceDeriv v t (a x) ∧
      spaceDeriv2 (fun τ y ↦ v τ (a y)) t x =
        deriv a x ^ 2 * spaceDeriv2 v t (a x) + deriv (deriv a) x * spaceDeriv v t (a x) := by
  have htime : timeDeriv2 (fun τ y ↦ v τ (a y)) t x = timeDeriv2 v t (a x) := by
    simp only [timeDeriv2_apply]
  have hcont_a : ContinuousAt a x := ha.continuousAt
  have hv_nhd : ∀ᶠ q in 𝓝 (t, a x), ContDiffAt ℝ 2 (Function.uncurry v) q :=
    hv.eventually (by simp)
  have hvs_nhd : ∀ᶠ y in 𝓝 (a x), ContDiffAt ℝ 2 (v t) y := by
    have hc : ContinuousAt (fun y : ℝ ↦ (t, y)) (a x) := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hv_nhd] with y hy
    exact contDiffAt_space_of_uncurry hy
  have ha_nhd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 a z := ha.eventually (by simp)
  have hd1_eq : deriv (fun z ↦ v t (a z)) =ᶠ[𝓝 x] fun z ↦ deriv a z * spaceDeriv v t (a z) := by
    filter_upwards [ha_nhd, hcont_a.eventually hvs_nhd] with z hza hzv
    have hcomp : HasDerivAt (fun w ↦ v t (a w)) (deriv (v t) (a z) * deriv a z) z :=
      (diffAt2 hzv).hasDerivAt.comp z (diffAt2 hza).hasDerivAt
    rw [spaceDeriv_apply, hcomp.deriv]; ring
  have hd1_at : spaceDeriv (fun τ y ↦ v τ (a y)) t x = deriv a x * spaceDeriv v t (a x) := by
    rw [spaceDeriv_apply]; exact hd1_eq.self_of_nhds
  have hvs : ContDiffAt ℝ 2 (v t) (a x) := contDiffAt_space_of_uncurry hv
  have hdv_at : HasDerivAt (fun z ↦ spaceDeriv v t (a z))
      (spaceDeriv2 v t (a x) * deriv a x) x := by
    simp_rw [spaceDeriv_apply, spaceDeriv2_apply]
    exact (diffAt2_deriv hvs).hasDerivAt.comp x (diffAt2 ha).hasDerivAt
  have hprod_at : HasDerivAt (fun z ↦ deriv a z * spaceDeriv v t (a z))
      (deriv (deriv a) x * spaceDeriv v t (a x) +
        deriv a x * (spaceDeriv2 v t (a x) * deriv a x)) x :=
    (diffAt2_deriv ha).hasDerivAt.mul hdv_at
  have hd2_at : spaceDeriv2 (fun τ y ↦ v τ (a y)) t x =
      deriv a x ^ 2 * spaceDeriv2 v t (a x) + deriv (deriv a) x * spaceDeriv v t (a x) := by
    rw [spaceDeriv2_apply, (hprod_at.congr_of_eventuallyEq hd1_eq).deriv]; ring
  exact ⟨htime, hd1_at, hd2_at⟩

/-- Inverse-coordinate derivative identities (`main.tex` lines 336–337): if `a` and `xFn` are
mutually inverse $C^2$ functions near `y` and `x = xFn y` with `deriv xFn y ≠ 0`, then
`deriv a (xFn y) = 1 / deriv xFn y`,
`deriv (deriv a) (xFn y) = -deriv (deriv xFn) y / deriv xFn y ^ 3`, and
`deriv (deriv a) (xFn y) / deriv a (xFn y) ^ 2 = -deriv (deriv xFn) y / deriv xFn y`. -/
theorem inverse_coord_first_second_deriv {a xFn : ℝ → ℝ} {y : ℝ}
    (ha : ContDiffAt ℝ 2 a (xFn y)) (hx : ContDiffAt ℝ 2 xFn y)
    (hright : ∀ᶠ z in 𝓝 y, a (xFn z) = z) (hx'_ne : deriv xFn y ≠ 0) :
    deriv a (xFn y) = 1 / deriv xFn y ∧
      deriv (deriv a) (xFn y) = -deriv (deriv xFn) y / deriv xFn y ^ 3 ∧
      deriv (deriv a) (xFn y) / deriv a (xFn y) ^ 2 = -deriv (deriv xFn) y / deriv xFn y := by
  have hx_nhd : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 xFn z := hx.eventually (by simp)
  have ha_nhd : ∀ᶠ w in 𝓝 (xFn y), ContDiffAt ℝ 2 a w := ha.eventually (by simp)
  have hx'_nhd : ∀ᶠ z in 𝓝 y, deriv xFn z ≠ 0 :=
    ((hx.derivWithin (m := 1) (by norm_num)).continuousAt.eventually_ne hx'_ne)
  have hd1_nhd : ∀ᶠ z in 𝓝 y, deriv a (xFn z) = 1 / deriv xFn z := by
    filter_upwards [hright.eventually_nhds, hx_nhd, hx.continuousAt.eventually ha_nhd,
      hx'_nhd] with z hz_nhd hxz haz hzx'
    have hcomp : HasDerivAt (fun w ↦ a (xFn w)) (deriv a (xFn z) * deriv xFn z) z :=
      (diffAt2 haz).hasDerivAt.comp z (diffAt2 hxz).hasDerivAt
    have hid : HasDerivAt (fun w ↦ a (xFn w)) 1 z :=
      (hasDerivAt_id z).congr_of_eventuallyEq hz_nhd
    have hmul : deriv a (xFn z) * deriv xFn z = 1 := hcomp.unique hid
    exact eq_div_of_mul_eq hzx' hmul
  have hd1_y : deriv a (xFn y) = 1 / deriv xFn y := hd1_nhd.self_of_nhds
  have hcomp_d : HasDerivAt (fun z ↦ deriv a (xFn z))
      (deriv (deriv a) (xFn y) * deriv xFn y) y :=
    (diffAt2_deriv ha).hasDerivAt.comp y (diffAt2 hx).hasDerivAt
  have hinv_d : HasDerivAt (fun z ↦ (deriv xFn z)⁻¹)
      (-deriv (deriv xFn) y / deriv xFn y ^ 2) y := by
    have h := (diffAt2_deriv hx).hasDerivAt.inv hx'_ne
    exact h.congr_deriv (by ring)
  have hd2_eq : deriv (deriv a) (xFn y) * deriv xFn y =
      -deriv (deriv xFn) y / deriv xFn y ^ 2 := by
    have heq' : (fun z ↦ deriv a (xFn z)) =ᶠ[𝓝 y] fun z ↦ (deriv xFn z)⁻¹ := by
      filter_upwards [hd1_nhd] with z hz; rw [hz, one_div]
    exact (hcomp_d.congr_of_eventuallyEq heq'.symm).unique hinv_d
  have hd2_y : deriv (deriv a) (xFn y) = -deriv (deriv xFn) y / deriv xFn y ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hx'_ne)]
    calc deriv (deriv a) (xFn y) * deriv xFn y ^ 3
        = (deriv (deriv a) (xFn y) * deriv xFn y) * deriv xFn y ^ 2 := by ring
      _ = (-deriv (deriv xFn) y / deriv xFn y ^ 2) * deriv xFn y ^ 2 := by rw [hd2_eq]
      _ = -deriv (deriv xFn) y := div_mul_cancel₀ _ (pow_ne_zero 2 hx'_ne)
  have hratio : deriv (deriv a) (xFn y) / deriv a (xFn y) ^ 2 =
      -deriv (deriv xFn) y / deriv xFn y := by
    rw [hd2_y, hd1_y]; field_simp [hx'_ne]
  exact ⟨hd1_y, hd2_y, hratio⟩

/-- General 1D coordinate reduction (`\label{vtt=}`, `main.tex` lines 330–334): when $a : U \to V$
and $x_{\mathrm{fn}} : V \to U$ are mutually inverse $C^2$ diffeomorphisms between open sets
$U, V \subseteq \mathbb{R}$, $u(t, x) = v(t, a(x))$ solves $u_{tt} = u_{xx} / (a'(x))^2$ on
$I \times U$ iff $v$ solves $v_{tt} = v_{yy} + \frac{a''(x(y))}{(a'(x(y)))^2} v_y$ on
$I \times V$ (for any open $I \subseteq \mathbb{R}$). -/
theorem oneDimWave_eq_damped_iff {I U V : Set ℝ} {a xFn : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hV : IsOpen V)
    (haU : MapsTo a U V) (hxV : MapsTo xFn V U)
    (hleft : ∀ x ∈ U, xFn (a x) = x) (hright : ∀ y ∈ V, a (xFn y) = y)
    (ha : ContDiffOn ℝ 2 a U) (hx : ContDiffOn ℝ 2 xFn V)
    (ha' : ∀ x ∈ U, deriv a x ≠ 0) :
    IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv a x ^ 2) (fun t x ↦ v t (a x)) (I ×ˢ U) ↔
      IsDampedWaveSolutionOn (fun y ↦ deriv (deriv a) (xFn y) / deriv a (xFn y) ^ 2)
        v (I ×ˢ V) := by
  rw [isOneDimWaveSolutionOn_iff, isDampedWaveSolutionOn_iff]
  constructor
  · rintro ⟨hu_cd, hu_pde⟩
    have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ V) := by
      have hcomp := contDiffOn_comp_space hxV hx hu_cd
      refine hcomp.congr fun ⟨t, y⟩ hy ↦ ?_
      simp only [Function.uncurry_apply_pair, hright y hy.2]
    refine ⟨hv_cd, fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_⟩
    have hxyU : xFn y ∈ U := hxV hy
    have hv_at : ContDiffAt ℝ 2 (Function.uncurry v) (t, a (xFn y)) := by
      rw [hright y hy]
      exact hv_cd.contDiffAt ((hI.prod hV).mem_nhds ⟨ht, hy⟩)
    have ha_at : ContDiffAt ℝ 2 a (xFn y) := ha.contDiffAt (hU.mem_nhds hxyU)
    obtain ⟨hdt, hds1, hds2⟩ := pullback_derivs_comp_space ha_at hv_at
    have hpde := hu_pde (t, xFn y) ⟨ht, hxyU⟩
    dsimp only at hpde hdt hds1 hds2
    rw [hright y hy] at hdt hds1 hds2
    have ha'_ne : deriv a (xFn y) ≠ 0 := ha' (xFn y) hxyU
    rw [hdt, hds2] at hpde
    calc timeDeriv2 v t y
        = 1 / deriv a (xFn y) ^ 2 *
            (deriv a (xFn y) ^ 2 * spaceDeriv2 v t y +
              deriv (deriv a) (xFn y) * spaceDeriv v t y) := hpde
      _ = spaceDeriv2 v t y +
            deriv (deriv a) (xFn y) / deriv a (xFn y) ^ 2 * spaceDeriv v t y := by
          field_simp [ha'_ne]
  · rintro ⟨hv_cd, hv_pde⟩
    refine ⟨contDiffOn_comp_space haU ha hv_cd, fun ⟨t, x⟩ ⟨ht, hxU⟩ ↦ ?_⟩
    have haxV : a x ∈ V := haU hxU
    have ha_at : ContDiffAt ℝ 2 a x := ha.contDiffAt (hU.mem_nhds hxU)
    have hv_at : ContDiffAt ℝ 2 (Function.uncurry v) (t, a x) :=
      hv_cd.contDiffAt ((hI.prod hV).mem_nhds ⟨ht, haxV⟩)
    obtain ⟨hdt, _, hds2⟩ := pullback_derivs_comp_space ha_at hv_at
    have hpde := hv_pde (t, a x) ⟨ht, haxV⟩
    dsimp only at hpde hdt hds2
    rw [hleft x hxU] at hpde
    have ha'_ne : deriv a x ≠ 0 := ha' x hxU
    rw [hdt, hds2]
    calc timeDeriv2 v t (a x)
        = spaceDeriv2 v t (a x) + deriv (deriv a) x / deriv a x ^ 2 * spaceDeriv v t (a x) :=
          hpde
      _ = 1 / deriv a x ^ 2 *
            (deriv a x ^ 2 * spaceDeriv2 v t (a x) +
              deriv (deriv a) x * spaceDeriv v t (a x)) := by
          field_simp [ha'_ne]

/-- Inverse-coordinate version of the 1D reduction (`main.tex` lines 335–340): under the same
hypotheses with `deriv xFn y ≠ 0` on $V$, $u(t, x) = v(t, a(x))$ solves $u_{tt} = u_{xx} / (a')^2$
on $I \times U$ iff $v$ solves $v_{tt} = v_{yy} - \frac{x''(y)}{x'(y)} v_y$ on $I \times V$. -/
theorem oneDimWave_eq_damped_inv_iff {I U V : Set ℝ} {a xFn : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hV : IsOpen V)
    (haU : MapsTo a U V) (hxV : MapsTo xFn V U)
    (hleft : ∀ x ∈ U, xFn (a x) = x) (hright : ∀ y ∈ V, a (xFn y) = y)
    (ha : ContDiffOn ℝ 2 a U) (hx : ContDiffOn ℝ 2 xFn V)
    (ha' : ∀ x ∈ U, deriv a x ≠ 0) (hx' : ∀ y ∈ V, deriv xFn y ≠ 0) :
    IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv a x ^ 2) (fun t x ↦ v t (a x)) (I ×ˢ U) ↔
      IsDampedWaveSolutionOn (fun y ↦ -deriv (deriv xFn) y / deriv xFn y) v (I ×ˢ V) := by
  have h1 := oneDimWave_eq_damped_iff hI hU hV haU hxV hleft hright ha hx ha' (v := v)
  rw [h1, isDampedWaveSolutionOn_iff, isDampedWaveSolutionOn_iff]
  refine and_congr_right' (forall₂_congr fun ⟨t, y⟩ ⟨_, hy⟩ ↦ ?_)
  dsimp only
  have hr := (inverse_coord_first_second_deriv (ha.contDiffAt (hU.mem_nhds (hxV hy)))
    (hx.contDiffAt (hV.mem_nhds hy))
    (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ hright z hz) (hx' y hy)).2.2
  rw [hr]

end OneDimPullback

/-! ### 2. Example 1: Euler–Poisson–Darboux Reduction and Errata (Lines 341–347) -/

section EulerPoissonDarboux

/-- Printed coordinate substitution $y_{\mathrm{print}}(x) = x^{1 - \alpha} / (1 - \alpha)$ from
Section 4, line 343. -/
noncomputable def epdPrintedCoord (α x : ℝ) : ℝ := x ^ (1 - α) / (1 - α)

lemma epdPrintedCoord_def (α : ℝ) :
    epdPrintedCoord α = fun x ↦ x ^ (1 - α) / (1 - α) := by rfl

@[simp] theorem epdPrintedCoord_apply (α x : ℝ) :
    epdPrintedCoord α x = x ^ (1 - α) / (1 - α) := by rfl

/-- Repaired coordinate substitution $a_\alpha(x) = \frac{2}{2 - \alpha} x^{1 - \alpha / 2}$ for
$u_{tt} = x^\alpha u_{xx}$ ($\alpha \neq 2$). -/
noncomputable def epdCoord (α x : ℝ) : ℝ := (2 / (2 - α)) * x ^ (1 - α / 2)

lemma epdCoord_def (α : ℝ) :
    epdCoord α = fun x ↦ (2 / (2 - α)) * x ^ (1 - α / 2) := by rfl

@[simp] theorem epdCoord_apply (α x : ℝ) :
    epdCoord α x = (2 / (2 - α)) * x ^ (1 - α / 2) := by rfl

/-- Inverse coordinate $x_\alpha(y) = \left(\frac{2 - \alpha}{2} y\right)^{2 / (2 - \alpha)}$
corresponding to `epdCoord α` ($\alpha \neq 2$). -/
noncomputable def epdInvCoord (α y : ℝ) : ℝ := ((2 - α) / 2 * y) ^ (2 / (2 - α))

lemma epdInvCoord_def (α : ℝ) :
    epdInvCoord α = fun y ↦ ((2 - α) / 2 * y) ^ (2 / (2 - α)) := by rfl

@[simp] theorem epdInvCoord_apply (α y : ℝ) :
    epdInvCoord α y = ((2 - α) / 2 * y) ^ (2 / (2 - α)) := by rfl

private lemma hasDerivAt_const_mul_rpow (c p x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y ↦ c * y ^ p) (c * p * x ^ (p - 1)) x := by
  have hp := (hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx.ne')
  exact (hp.const_mul c).congr_deriv (by ring)

private lemma secondDeriv_const_mul_rpow (c p x : ℝ) (hx : 0 < x) :
    deriv (deriv (fun y ↦ c * y ^ p)) x = c * p * (p - 1) * x ^ (p - 2) := by
  have heq : deriv (fun y ↦ c * y ^ p) =ᶠ[𝓝 x] fun y ↦ (c * p) * y ^ (p - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_const_mul_rpow c p y hy).deriv
  rw [((hasDerivAt_const_mul_rpow (c * p) (p - 1) x hx).congr_of_eventuallyEq heq).deriv,
    show p - 1 - 1 = p - 2 by ring]

/-- **Erratum 1a (line 343)**: `epdPrintedCoord α` gives $(y_{\mathrm{print}}'(x))^{-2} =
x^{2\alpha}$, NOT $x^\alpha$. At $\alpha = 4$, $x = 2$, $1 / (y_{\mathrm{print}}'(2))^2 = 256 \neq
16 = 2^4$. -/
theorem not_epdPrintedCoord_reduces_powerWave :
    1 / deriv (epdPrintedCoord 4) 2 ^ 2 = (256 : ℝ) ∧
      1 / deriv (epdPrintedCoord 4) 2 ^ 2 ≠ (2 : ℝ) ^ (4 : ℝ) := by
  have h1 : epdPrintedCoord 4 = fun x ↦ -(1 / 3 : ℝ) * x ^ (-3 : ℝ) := funext fun x ↦ by
    rw [epdPrintedCoord_apply]; norm_num; ring
  have hd : deriv (epdPrintedCoord 4) 2 = 1 / 16 := by
    rw [h1, (hasDerivAt_const_mul_rpow (-(1 / 3)) (-3) 2 (by norm_num)).deriv]
    norm_num
  rw [hd]
  norm_num

/-- **Erratum 1b (line 346)**: Even for $\alpha = 2$ applied to Euler's $u_{tt} = x^4 u_{xx}$
($y = -1/x = \mathrm{epdPrintedCoord}\ 2\ x$), the transformed function
$v(t, y) = -(1 / y) \sin(t - y)$ solves $v_{tt} = v_{yy} + \frac{2}{y} v_y$ on
$\mathbb{R} \times (0, \infty)$ (drift $\frac{\alpha}{\alpha - 1} \frac{1}{y}$), whereas it does
NOT satisfy the constant-drift equation $v_{tt} = v_{yy} + 2 v_y$ printed on line 346. -/
theorem not_epdPrinted_const_drift :
    let v : ℝ → ℝ → ℝ := fun t y ↦ -(1 / y) * Real.sin (t - y)
    IsDampedWaveSolutionOn (fun y ↦ 2 / y) v (univ ×ˢ Ioi 0) ∧
      ¬ IsDampedWaveSolutionOn (fun _ ↦ 2) v (univ ×ˢ Ioi 0) := by
  dsimp only
  let v : ℝ → ℝ → ℝ := fun t y ↦ -(1 / y) * Real.sin (t - y)
  have hdv_c2 : ContDiffOn ℝ 2 (Function.uncurry v) (univ ×ˢ Ioi 0) := by
    refine ((contDiffOn_const.div contDiffOn_snd
      fun q (hq : q ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ↦ hq.2.ne').neg).mul ?_
    exact Real.contDiff_sin.comp_contDiffOn (contDiffOn_fst.sub contDiffOn_snd)
  have hdt2 : ∀ t y : ℝ, timeDeriv2 v t y = (1 / y) * Real.sin (t - y) := fun t y ↦ by
    have hd1 : (fun s ↦ deriv (fun τ ↦ v τ y) s) = fun s ↦ -(1 / y) * Real.cos (s - y) :=
      funext fun s ↦ by
        have h : HasDerivAt (fun τ ↦ -(1 / y) * Real.sin (τ - y))
            (-(1 / y) * Real.cos (s - y)) s :=
          (((hasDerivAt_id' s).sub_const y).sin.const_mul (-(1 / y))).congr_deriv (by ring)
        exact h.deriv
    have hd2 : HasDerivAt (fun s ↦ -(1 / y) * Real.cos (s - y))
        ((1 / y) * Real.sin (t - y)) t :=
      (((hasDerivAt_id' t).sub_const y).cos.const_mul (-(1 / y))).congr_deriv (by ring)
    rw [timeDeriv2_apply, hd1, hd2.deriv]
  have hds1 : ∀ t {y : ℝ}, y ≠ 0 →
      spaceDeriv v t y = (1 / y ^ 2) * Real.sin (t - y) + (1 / y) * Real.cos (t - y) := by
    intro t y hy
    have h1 : HasDerivAt (fun z ↦ -(1 / z)) (1 / y ^ 2) y := by
      have h : HasDerivAt (fun z : ℝ ↦ -(z⁻¹)) (1 / y ^ 2) y :=
        ((hasDerivAt_id' y).inv hy).neg.congr_deriv (by field_simp [hy])
      simpa only [one_div] using h
    have h2 : HasDerivAt (fun z ↦ Real.sin (t - z)) (-Real.cos (t - y)) y :=
      ((hasDerivAt_id' y).const_sub t).sin.congr_deriv (by ring)
    have hmul : HasDerivAt (fun z ↦ -(1 / z) * Real.sin (t - z))
        (1 / y ^ 2 * Real.sin (t - y) + (1 / y) * Real.cos (t - y)) y := by
      have h := h1.mul h2
      exact h.congr_deriv (by ring)
    rw [spaceDeriv_apply]
    exact hmul.deriv
  have hds2 : ∀ t {y : ℝ}, 0 < y →
      spaceDeriv2 v t y =
        (-2 / y ^ 3 + 1 / y) * Real.sin (t - y) - (2 / y ^ 2) * Real.cos (t - y) := by
    intro t y hy
    have heq : deriv (v t) =ᶠ[𝓝 y]
        fun z ↦ (1 / z ^ 2) * Real.sin (t - z) + (1 / z) * Real.cos (t - z) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      rw [← spaceDeriv_apply]; exact hds1 t hz.ne'
    have hinv2 : HasDerivAt (fun z : ℝ ↦ 1 / z ^ 2) (-2 / y ^ 3) y := by
      have h : HasDerivAt (fun z : ℝ ↦ (z ^ 2)⁻¹) (-2 / y ^ 3) y :=
        ((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy.ne')).congr_deriv
          (by field_simp [hy.ne']; ring)
      simpa only [one_div] using h
    have hsin : HasDerivAt (fun z ↦ Real.sin (t - z)) (-Real.cos (t - y)) y :=
      ((hasDerivAt_id' y).const_sub t).sin.congr_deriv (by ring)
    have hinv1 : HasDerivAt (fun z : ℝ ↦ 1 / z) (-1 / y ^ 2) y := by
      have h : HasDerivAt (fun z : ℝ ↦ z⁻¹) (-1 / y ^ 2) y :=
        ((hasDerivAt_id' y).inv hy.ne').congr_deriv (by field_simp [hy.ne'])
      simpa only [one_div] using h
    have hcos : HasDerivAt (fun z ↦ Real.cos (t - z)) (Real.sin (t - y)) y :=
      ((hasDerivAt_id' y).const_sub t).cos.congr_deriv (by ring)
    have hsum : HasDerivAt (fun z ↦ 1 / z ^ 2 * Real.sin (t - z) + 1 / z * Real.cos (t - z))
        ((-2 / y ^ 3 + 1 / y) * Real.sin (t - y) - 2 / y ^ 2 * Real.cos (t - y)) y :=
      ((hinv2.mul hsin).add (hinv1.mul hcos)).congr_deriv (by field_simp [hy.ne']; ring)
    rw [spaceDeriv2_apply, heq.deriv_eq]
    exact hsum.deriv
  have hsol : IsDampedWaveSolutionOn (fun y ↦ 2 / y) v (univ ×ˢ Ioi 0) := by
    rw [isDampedWaveSolutionOn_iff]
    refine ⟨hdv_c2, fun ⟨t, y⟩ ⟨_, hy⟩ ↦ ?_⟩
    dsimp only
    rw [hdt2 t y, hds2 t hy, hds1 t hy.ne']
    field_simp [hy.ne']; ring
  refine ⟨hsol, fun hbad ↦ ?_⟩
  have hpde := (isDampedWaveSolutionOn_iff.mp hbad).2 (2, 2) ⟨trivial, by norm_num⟩
  dsimp only at hpde
  rw [hdt2 2 2, hds2 2 (by norm_num), hds1 2 (by norm_num)] at hpde
  norm_num [sub_self, Real.sin_zero, Real.cos_zero] at hpde

/-- Derivative identity and target range for `epdCoord α` ($\alpha \neq 2$):
for $x > 0$, `deriv (epdCoord α) x = x ^ (-α / 2)` and `1 / deriv (epdCoord α) x ^ 2 = x ^ α`,
while on `Ioi 0`, `epdCoord α` and `epdInvCoord α` are mutually inverse $C^2$ diffeomorphisms
between `Ioi 0` and `Ioi 0` (when $\alpha < 2$) or `Iio 0` (when $2 < \alpha$). -/
theorem epdCoord_properties {α : ℝ} (hα : α ≠ 2) :
    let V : Set ℝ := if α < 2 then Ioi 0 else Iio 0
    IsOpen V ∧
      MapsTo (epdCoord α) (Ioi 0) V ∧
      MapsTo (epdInvCoord α) V (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), epdInvCoord α (epdCoord α x) = x) ∧
      (∀ y ∈ V, epdCoord α (epdInvCoord α y) = y) ∧
      ContDiffOn ℝ 2 (epdCoord α) (Ioi 0) ∧
      ContDiffOn ℝ 2 (epdInvCoord α) V ∧
      (∀ x ∈ Ioi (0 : ℝ), deriv (epdCoord α) x = x ^ (-(α / 2)) ∧
        1 / deriv (epdCoord α) x ^ 2 = x ^ α ∧ deriv (epdCoord α) x ≠ 0) ∧
      (∀ y ∈ V, deriv (deriv (epdCoord α)) (epdInvCoord α y) /
        deriv (epdCoord α) (epdInvCoord α y) ^ 2 = (α / (α - 2)) / y) := by
  dsimp only
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hmul : (1 - α / 2) * (2 / (2 - α)) = 1 := by field_simp [h2α]
  have hmul' : (2 / (2 - α)) * (1 - α / 2) = 1 := by field_simp [h2α]
  let V : Set ℝ := if α < 2 then Ioi 0 else Iio 0
  have hV_open : IsOpen V := by
    by_cases h : α < 2
    · simp only [V, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]; exact isOpen_Ioi
    · simp only [V, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]; exact isOpen_Iio
  have hmaps_a : MapsTo (epdCoord α) (Ioi 0) V := fun x (hx : 0 < x) ↦ by
    have hpow : 0 < x ^ (1 - α / 2) := Real.rpow_pos_of_pos hx _
    by_cases h : α < 2
    · simp only [V, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h), mem_Ioi, epdCoord_apply]
      exact mul_pos (div_pos two_pos (sub_pos.mpr h)) hpow
    · simp only [V, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'), mem_Iio, epdCoord_apply]
      have hneg : 2 - α < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp h) hα.symm)
      exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg two_pos hneg) hpow
  have harg_pos : ∀ y ∈ V, 0 < (2 - α) / 2 * y := fun y hy ↦ by
    by_cases h : α < 2
    · simp only [V, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h), mem_Ioi] at hy
      exact mul_pos (div_pos (sub_pos.mpr h) two_pos) hy
    · simp only [V, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'), mem_Iio] at hy
      have hneg : 2 - α < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp h) hα.symm)
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hneg two_pos) hy
  have hmaps_x : MapsTo (epdInvCoord α) V (Ioi 0) := fun y hy ↦ by
    rw [mem_Ioi, epdInvCoord_apply]
    exact Real.rpow_pos_of_pos (harg_pos y hy) _
  have hleft : ∀ x ∈ Ioi (0 : ℝ), epdInvCoord α (epdCoord α x) = x := fun x (hx : 0 < x) ↦ by
    rw [epdInvCoord_apply, epdCoord_apply]
    have hcancel : (2 - α) / 2 * (2 / (2 - α) * x ^ (1 - α / 2)) = x ^ (1 - α / 2) := by
      field_simp [h2α]
    rw [hcancel, ← Real.rpow_mul hx.le, hmul, Real.rpow_one]
  have hright : ∀ y ∈ V, epdCoord α (epdInvCoord α y) = y := fun y hy ↦ by
    rw [epdCoord_apply, epdInvCoord_apply, ← Real.rpow_mul (harg_pos y hy).le, hmul',
      Real.rpow_one]
    field_simp [h2α]
  have ha_cd : ContDiffOn ℝ 2 (epdCoord α) (Ioi 0) := fun x (hx : 0 < x) ↦ by
    rw [epdCoord_def]
    exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).contDiffWithinAt
  have hx_cd : ContDiffOn ℝ 2 (epdInvCoord α) V := fun y hy ↦ by
    rw [epdInvCoord_def]
    have harg_ne : (2 - α) / 2 * y ≠ 0 := (harg_pos y hy).ne'
    have hlin : ContDiffAt ℝ 2 (fun z : ℝ ↦ (2 - α) / 2 * z) y := by fun_prop
    exact (ContDiffAt.comp (g := fun z : ℝ ↦ z ^ (2 / (2 - α))) y
      (Real.contDiffAt_rpow_const_of_ne harg_ne) hlin).contDiffWithinAt
  have hderiv_a : ∀ x ∈ Ioi (0 : ℝ), deriv (epdCoord α) x = x ^ (-(α / 2)) ∧
      1 / deriv (epdCoord α) x ^ 2 = x ^ α ∧ deriv (epdCoord α) x ≠ 0 := fun x (hx : 0 < x) ↦ by
    have hd : deriv (epdCoord α) x = x ^ (-(α / 2)) := by
      rw [epdCoord_def, (hasDerivAt_const_mul_rpow (2 / (2 - α)) (1 - α / 2) x hx).deriv]
      have hcoef : 2 / (2 - α) * (1 - α / 2) = 1 := by field_simp [h2α]
      rw [hcoef, one_mul, show 1 - α / 2 - 1 = -(α / 2) by ring]
    have hne : deriv (epdCoord α) x ≠ 0 := by
      rw [hd]; exact (Real.rpow_pos_of_pos hx _).ne'
    have hsq : 1 / deriv (epdCoord α) x ^ 2 = x ^ α := by
      rw [hd, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le, one_div, ← Real.rpow_neg hx.le]
      congr 1; ring
    exact ⟨hd, hsq, hne⟩
  have hdrift : ∀ y ∈ V, deriv (deriv (epdCoord α)) (epdInvCoord α y) /
      deriv (epdCoord α) (epdInvCoord α y) ^ 2 = (α / (α - 2)) / y := fun y hy ↦ by
    set x := epdInvCoord α y
    have hx_pos : 0 < x := hmaps_x hy
    have hd1 : deriv (epdCoord α) x = x ^ (-(α / 2)) := (hderiv_a x hx_pos).1
    have hd2 : deriv (deriv (epdCoord α)) x = -(α / 2) * x ^ (-(α / 2) - 1) := by
      rw [epdCoord_def, secondDeriv_const_mul_rpow (2 / (2 - α)) (1 - α / 2) x hx_pos]
      have hcoef : 2 / (2 - α) * (1 - α / 2) = 1 := by field_simp [h2α]
      rw [hcoef, one_mul, show 1 - α / 2 - 1 = -(α / 2) by ring,
        show 1 - α / 2 - 2 = -(α / 2) - 1 by ring]
    have hy_eq : y = (2 / (2 - α)) * x ^ (1 - α / 2) := by
      simpa only [epdCoord_apply] using (hright y hy).symm
    have hpow_eq : x ^ (-(α / 2) - 1) / (x ^ (-(α / 2))) ^ 2 = x ^ (-(1 - α / 2)) := by
      rw [← Real.rpow_natCast (x ^ (-(α / 2))) 2, ← Real.rpow_mul hx_pos.le,
        ← Real.rpow_sub hx_pos]
      congr 1; ring
    have hpow_ne : x ^ (1 - α / 2) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [hd2, hd1, mul_div_assoc, hpow_eq, Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
    rw [hy_eq]
    field_simp [h2α, sub_ne_zero.mpr hα, hpow_ne]
    ring
  exact ⟨hV_open, hmaps_a, hmaps_x, hleft, hright, ha_cd, hx_cd, hderiv_a, hdrift⟩

/-- **Sharp repaired Euler–Poisson–Darboux reduction (lines 341–347)**: for $\alpha \neq 2$ and
any open time set $I \subseteq \mathbb{R}$, with $V = (0, \infty)$ when $\alpha < 2$ and
$V = (-\infty, 0)$ when $\alpha > 2$, $u(t, x) = v(t, \mathrm{epdCoord}\ \alpha\ x)$ solves
$u_{tt} = x^\alpha u_{xx}$ on $I \times (0, \infty)$ if and only if $v$ solves the
Euler–Poisson–Darboux equation $v_{tt} = v_{yy} + \frac{\alpha}{\alpha - 2}\frac{1}{y} v_y$ on
$I \times V$. -/
theorem epd_reduction_iff {I : Set ℝ} {α : ℝ} (hI : IsOpen I) (hα : α ≠ 2) {v : ℝ → ℝ → ℝ} :
    let V : Set ℝ := if α < 2 then Ioi 0 else Iio 0
    IsOneDimWaveSolutionOn (fun x ↦ x ^ α) (fun t x ↦ v t (epdCoord α x)) (I ×ˢ Ioi 0) ↔
      IsDampedWaveSolutionOn (fun y ↦ (α / (α - 2)) / y) v (I ×ˢ V) := by
  dsimp only
  obtain ⟨hV_open, hmaps_a, hmaps_x, hleft, hright, ha_cd, hx_cd, hderiv_a, hdrift⟩ :=
    epdCoord_properties hα
  have h1 := oneDimWave_eq_damped_iff hI isOpen_Ioi hV_open hmaps_a hmaps_x hleft hright
    ha_cd hx_cd (fun x hx ↦ (hderiv_a x hx).2.2) (v := v)
  have hspd : IsOneDimWaveSolutionOn (fun x ↦ x ^ α) (fun t x ↦ v t (epdCoord α x)) (I ×ˢ Ioi 0) ↔
      IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv (epdCoord α) x ^ 2)
        (fun t x ↦ v t (epdCoord α x)) (I ×ˢ Ioi 0) := by
    simp only [isOneDimWaveSolutionOn_iff]
    exact and_congr_right' (forall₂_congr fun ⟨_, x⟩ ⟨_, hx⟩ ↦ by rw [(hderiv_a x hx).2.1])
  have hdamp : IsDampedWaveSolutionOn (fun y ↦ deriv (deriv (epdCoord α)) (epdInvCoord α y) /
        deriv (epdCoord α) (epdInvCoord α y) ^ 2) v (I ×ˢ (if α < 2 then Ioi 0 else Iio 0)) ↔
      IsDampedWaveSolutionOn (fun y ↦ (α / (α - 2)) / y) v
        (I ×ˢ (if α < 2 then Ioi 0 else Iio 0)) := by
    simp only [isDampedWaveSolutionOn_iff]
    exact and_congr_right' (forall₂_congr fun ⟨_, y⟩ ⟨_, hy⟩ ↦ by rw [hdrift y hy])
  exact hspd.trans (h1.trans hdamp)

end EulerPoissonDarboux

/-! ### 3. Example 2: Generalized Euler Damped Equation and Errata (Lines 349–355) -/

section GeneralizedEulerDamped

/-- Printed coordinate substitution
$y_{\mathrm{print}}(x) = q ((c_1 x + c_2) / (s_1 x + s_2))^{1/3}$ from Section 4, line 352. -/
noncomputable def line352PrintedCoord (s₁ s₂ c₁ c₂ x : ℝ) : ℝ :=
  (3 / (c₁ * s₂ - c₂ * s₁)) * ((c₁ * x + c₂) / (s₁ * x + s₂)) ^ ((1 : ℝ) / 3)

lemma line352PrintedCoord_def (s₁ s₂ c₁ c₂ : ℝ) :
    line352PrintedCoord s₁ s₂ c₁ c₂ = fun x ↦
      (3 / (c₁ * s₂ - c₂ * s₁)) * ((c₁ * x + c₂) / (s₁ * x + s₂)) ^ ((1 : ℝ) / 3) := by rfl

@[simp] theorem line352PrintedCoord_apply (s₁ s₂ c₁ c₂ x : ℝ) :
    line352PrintedCoord s₁ s₂ c₁ c₂ x =
      (3 / (c₁ * s₂ - c₂ * s₁)) * ((c₁ * x + c₂) / (s₁ * x + s₂)) ^ ((1 : ℝ) / 3) := by rfl

/-- Printed drift coefficient $-2 \frac{c_1 q^3 + 2 s_1 y^3}{y (c_1 q^3 - s_1 y^3)}$ from
Section 4, line 354. -/
noncomputable def line354PrintedDrift (s₁ c₁ q y : ℝ) : ℝ :=
  -2 * (c₁ * q ^ 3 + 2 * s₁ * y ^ 3) / (y * (c₁ * q ^ 3 - s₁ * y ^ 3))

lemma line354PrintedDrift_def (s₁ c₁ q : ℝ) :
    line354PrintedDrift s₁ c₁ q = fun y ↦
      -2 * (c₁ * q ^ 3 + 2 * s₁ * y ^ 3) / (y * (c₁ * q ^ 3 - s₁ * y ^ 3)) := by rfl

@[simp] theorem line354PrintedDrift_apply (s₁ c₁ q y : ℝ) :
    line354PrintedDrift s₁ c₁ q y =
      -2 * (c₁ * q ^ 3 + 2 * s₁ * y ^ 3) / (y * (c₁ * q ^ 3 - s₁ * y ^ 3)) := by rfl

/-- Repaired drift coefficient $-2 \frac{s_1 q^3 + 2 c_1 y^3}{y (s_1 q^3 - c_1 y^3)}$ for the
damped reduction of `\label{GenEuler}` under $y = \mathrm{genEulerCoord}\ s_1\ s_2\ c_1\ c_2\ x$
with $q = 3 / (c_1 s_2 - c_2 s_1)$ (swapping $c_1$ and $s_1$ relative to line 354). -/
noncomputable def genEulerDampedDrift (s₁ c₁ q y : ℝ) : ℝ :=
  -2 * (s₁ * q ^ 3 + 2 * c₁ * y ^ 3) / (y * (s₁ * q ^ 3 - c₁ * y ^ 3))

lemma genEulerDampedDrift_def (s₁ c₁ q : ℝ) :
    genEulerDampedDrift s₁ c₁ q = fun y ↦
      -2 * (s₁ * q ^ 3 + 2 * c₁ * y ^ 3) / (y * (s₁ * q ^ 3 - c₁ * y ^ 3)) := by rfl

@[simp] theorem genEulerDampedDrift_apply (s₁ c₁ q y : ℝ) :
    genEulerDampedDrift s₁ c₁ q y =
      -2 * (s₁ * q ^ 3 + 2 * c₁ * y ^ 3) / (y * (s₁ * q ^ 3 - c₁ * y ^ 3)) := by rfl

/-- Explicit inverse coordinate $x(y) = \frac{c_2 y^3 - s_2 q^3}{s_1 q^3 - c_1 y^3}$ for
$y = q ((s_1 x + s_2) / (c_1 x + c_2))^{1/3}$ where $q = 3 / (c_1 s_2 - c_2 s_1)$. -/
noncomputable def genEulerInvCoord (s₁ s₂ c₁ c₂ y : ℝ) : ℝ :=
  let q := 3 / (c₁ * s₂ - c₂ * s₁)
  (c₂ * y ^ 3 - s₂ * q ^ 3) / (s₁ * q ^ 3 - c₁ * y ^ 3)

lemma genEulerInvCoord_def (s₁ s₂ c₁ c₂ : ℝ) :
    genEulerInvCoord s₁ s₂ c₁ c₂ = fun y ↦
      let q := 3 / (c₁ * s₂ - c₂ * s₁)
      (c₂ * y ^ 3 - s₂ * q ^ 3) / (s₁ * q ^ 3 - c₁ * y ^ 3) := by rfl

@[simp] theorem genEulerInvCoord_apply (s₁ s₂ c₁ c₂ y : ℝ) :
    genEulerInvCoord s₁ s₂ c₁ c₂ y =
      let q := 3 / (c₁ * s₂ - c₂ * s₁)
      (c₂ * y ^ 3 - s₂ * q ^ 3) / (s₁ * q ^ 3 - c₁ * y ^ 3) := by rfl

private lemma contDiffOn_genEulerInvCoord {s₁ s₂ c₁ c₂ : ℝ} {V : Set ℝ}
    (hden : ∀ y ∈ V, s₁ * (3 / (c₁ * s₂ - c₂ * s₁)) ^ 3 - c₁ * y ^ 3 ≠ 0) :
    ContDiffOn ℝ 2 (genEulerInvCoord s₁ s₂ c₁ c₂) V := fun y hy ↦ by
  rw [genEulerInvCoord_def]
  have hnum : ContDiffAt ℝ 2 (fun z : ℝ ↦
      c₂ * z ^ 3 - s₂ * (3 / (c₁ * s₂ - c₂ * s₁)) ^ 3) y := by fun_prop
  have hden_cd : ContDiffAt ℝ 2 (fun z : ℝ ↦
      s₁ * (3 / (c₁ * s₂ - c₂ * s₁)) ^ 3 - c₁ * z ^ 3) y := by fun_prop
  exact (hnum.div hden_cd (hden y hy)).contDiffWithinAt

private lemma hasDerivAt_genEulerInvCoord {s₁ s₂ c₁ c₂ y : ℝ}
    (hden : s₁ * (3 / (c₁ * s₂ - c₂ * s₁)) ^ 3 - c₁ * y ^ 3 ≠ 0) :
    let q := 3 / (c₁ * s₂ - c₂ * s₁)
    HasDerivAt (genEulerInvCoord s₁ s₂ c₁ c₂)
      (-3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁) * y ^ 2 / (s₁ * q ^ 3 - c₁ * y ^ 3) ^ 2) y := by
  dsimp only
  set q := 3 / (c₁ * s₂ - c₂ * s₁)
  have hnum : HasDerivAt (fun z : ℝ ↦ c₂ * z ^ 3 - s₂ * q ^ 3) (3 * c₂ * y ^ 2) y := by
    have h := (((hasDerivAt_pow 3 y).const_mul c₂).sub_const (s₂ * q ^ 3))
    exact h.congr_deriv (by ring)
  have hden_d : HasDerivAt (fun z : ℝ ↦ s₁ * q ^ 3 - c₁ * z ^ 3) (-3 * c₁ * y ^ 2) y := by
    have h := (((hasDerivAt_pow 3 y).const_mul c₁).const_sub (s₁ * q ^ 3))
    exact h.congr_deriv (by ring)
  rw [genEulerInvCoord_def]
  refine (hnum.div hden_d hden).congr_deriv ?_
  have hden2 : (s₁ * q ^ 3 - c₁ * y ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  rw [div_eq_div_iff hden2 hden2]
  ring

private lemma genEuler_cube_ratio {s₁ s₂ c₁ c₂ x : ℝ}
    (hs : 0 < s₁ * x + s₂) (hc : 0 < c₁ * x + c₂) :
    let q := 3 / (c₁ * s₂ - c₂ * s₁)
    genEulerCoord s₁ s₂ c₁ c₂ x ^ 3 = q ^ 3 * ((s₁ * x + s₂) / (c₁ * x + c₂)) := by
  dsimp only
  set q := 3 / (c₁ * s₂ - c₂ * s₁)
  have hr := div_pos hs hc
  have hpow : (((s₁ * x + s₂) / (c₁ * x + c₂)) ^ ((1 : ℝ) / 3)) ^ 3 =
      (s₁ * x + s₂) / (c₁ * x + c₂) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr.le]; norm_num
  rw [genEulerCoord_apply, mul_pow, hpow]

private lemma genEulerInv_left {s₁ s₂ c₁ c₂ x : ℝ} (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hs : 0 < s₁ * x + s₂) (hc : 0 < c₁ * x + c₂) :
    let q := 3 / (c₁ * s₂ - c₂ * s₁)
    s₁ * q ^ 3 - c₁ * genEulerCoord s₁ s₂ c₁ c₂ x ^ 3 ≠ 0 ∧
      genEulerInvCoord s₁ s₂ c₁ c₂ (genEulerCoord s₁ s₂ c₁ c₂ x) = x := by
  dsimp only
  set q := 3 / (c₁ * s₂ - c₂ * s₁)
  have hq_ne : q ≠ 0 := div_ne_zero (by norm_num) hdet
  have hc_ne : c₁ * x + c₂ ≠ 0 := hc.ne'
  have hratio : genEulerCoord s₁ s₂ c₁ c₂ x ^ 3 = q ^ 3 * ((s₁ * x + s₂) / (c₁ * x + c₂)) :=
    genEuler_cube_ratio hs hc
  have hden_eq : s₁ * q ^ 3 - c₁ * genEulerCoord s₁ s₂ c₁ c₂ x ^ 3 =
      -(q ^ 3 * (c₁ * s₂ - c₂ * s₁)) / (c₁ * x + c₂) := by
    rw [hratio]; field_simp [hc_ne]; ring
  have hden_ne : s₁ * q ^ 3 - c₁ * genEulerCoord s₁ s₂ c₁ c₂ x ^ 3 ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hq_ne) hdet)) hc_ne
  refine ⟨hden_ne, ?_⟩
  rw [genEulerInvCoord_apply]
  change (c₂ * genEulerCoord s₁ s₂ c₁ c₂ x ^ 3 - s₂ * q ^ 3) /
    (s₁ * q ^ 3 - c₁ * genEulerCoord s₁ s₂ c₁ c₂ x ^ 3) = x
  rw [div_eq_iff hden_ne, hratio]
  apply mul_right_cancel₀ hc_ne
  calc (c₂ * (q ^ 3 * ((s₁ * x + s₂) / (c₁ * x + c₂))) - s₂ * q ^ 3) * (c₁ * x + c₂)
      = q ^ 3 * (c₂ * ((s₁ * x + s₂) / (c₁ * x + c₂) * (c₁ * x + c₂)) - s₂ * (c₁ * x + c₂)) := by
        ring
    _ = q ^ 3 * (c₂ * (s₁ * x + s₂) - s₂ * (c₁ * x + c₂)) := by
        rw [div_mul_cancel₀ _ hc_ne]
    _ = x * (q ^ 3 * (s₁ * (c₁ * x + c₂) - c₁ * (s₁ * x + s₂))) := by ring
    _ = x * (q ^ 3 * (s₁ * (c₁ * x + c₂) -
          c₁ * ((s₁ * x + s₂) / (c₁ * x + c₂) * (c₁ * x + c₂)))) := by
        rw [div_mul_cancel₀ _ hc_ne]
    _ = x * (s₁ * q ^ 3 - c₁ * (q ^ 3 * ((s₁ * x + s₂) / (c₁ * x + c₂)))) * (c₁ * x + c₂) := by
        ring

/-- Target image and inverse-coordinate properties of `genEulerCoord` on an open set $U$ where
$s_1 x + s_2 > 0$, $c_1 x + c_2 > 0$, and $c_1 s_2 - c_2 s_1 \neq 0$:
for $V = \mathrm{genEulerCoord}\ s_1\ s_2\ c_1\ c_2 '' U$, $V$ is open, `genEulerCoord` and
`genEulerInvCoord` are mutually inverse $C^2$ diffeomorphisms between $U$ and $V$, and
$-x''(y)/x'(y) = \mathrm{genEulerDampedDrift}\ s_1\ c_1\ q\ y$ ($q = 3/(c_1 s_2 - c_2 s_1)$). -/
theorem genEulerCoord_diffeo_properties {U : Set ℝ} {s₁ s₂ c₁ c₂ : ℝ}
    (hU : IsOpen U) (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hpos : ∀ x ∈ U, 0 < s₁ * x + s₂ ∧ 0 < c₁ * x + c₂) :
    let q := 3 / (c₁ * s₂ - c₂ * s₁)
    let V := genEulerCoord s₁ s₂ c₁ c₂ '' U
    IsOpen V ∧
      MapsTo (genEulerCoord s₁ s₂ c₁ c₂) U V ∧
      MapsTo (genEulerInvCoord s₁ s₂ c₁ c₂) V U ∧
      (∀ x ∈ U, genEulerInvCoord s₁ s₂ c₁ c₂ (genEulerCoord s₁ s₂ c₁ c₂ x) = x) ∧
      (∀ y ∈ V, genEulerCoord s₁ s₂ c₁ c₂ (genEulerInvCoord s₁ s₂ c₁ c₂ y) = y) ∧
      ContDiffOn ℝ 2 (genEulerCoord s₁ s₂ c₁ c₂) U ∧
      ContDiffOn ℝ 2 (genEulerInvCoord s₁ s₂ c₁ c₂) V ∧
      (∀ x ∈ U, deriv (genEulerCoord s₁ s₂ c₁ c₂) x ≠ 0) ∧
      (∀ y ∈ V, deriv (genEulerInvCoord s₁ s₂ c₁ c₂) y ≠ 0 ∧
        -deriv (deriv (genEulerInvCoord s₁ s₂ c₁ c₂)) y /
          deriv (genEulerInvCoord s₁ s₂ c₁ c₂) y = genEulerDampedDrift s₁ c₁ q y) := by
  dsimp only
  set q := 3 / (c₁ * s₂ - c₂ * s₁)
  set a := genEulerCoord s₁ s₂ c₁ c₂
  set xFn := genEulerInvCoord s₁ s₂ c₁ c₂
  have hq_ne : q ≠ 0 := div_ne_zero (by norm_num) hdet
  have ha_cd : ContDiffOn ℝ 2 a U := contDiffOn_genEulerCoord hpos
  have ha'_ne : ∀ x ∈ U, deriv a x ≠ 0 := fun x hx ↦ by
    have hs := (hpos x hx).1; have hc := (hpos x hx).2
    rw [(deriv_genEulerCoord hdet hs hc).1, neg_mul]
    exact neg_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hc _)).ne'
  have hden_ax : ∀ x ∈ U, s₁ * q ^ 3 - c₁ * a x ^ 3 ≠ 0 := fun x hx ↦
    (genEulerInv_left hdet (hpos x hx).1 (hpos x hx).2).1
  have hleft : ∀ x ∈ U, xFn (a x) = x := fun x hx ↦
    (genEulerInv_left hdet (hpos x hx).1 (hpos x hx).2).2
  have hy_ne : ∀ y ∈ a '' U, y ≠ 0 := by
    rintro y ⟨x, hx, rfl⟩
    rw [show a x = q * ((s₁ * x + s₂) / (c₁ * x + c₂)) ^ ((1 : ℝ) / 3) from
      genEulerCoord_apply s₁ s₂ c₁ c₂ x]
    exact mul_ne_zero hq_ne (Real.rpow_pos_of_pos (div_pos (hpos x hx).1 (hpos x hx).2) _).ne'
  have hden_V : ∀ y ∈ a '' U, s₁ * q ^ 3 - c₁ * y ^ 3 ≠ 0 := by
    rintro y ⟨x, hx, rfl⟩; exact hden_ax x hx
  have hx_cd : ContDiffOn ℝ 2 xFn (a '' U) := contDiffOn_genEulerInvCoord hden_V
  have hmaps_a : MapsTo a U (a '' U) := mapsTo_image a U
  have hmaps_x : MapsTo xFn (a '' U) U := by
    rintro y ⟨x, hx, rfl⟩; rwa [hleft x hx]
  have hright : ∀ y ∈ a '' U, a (xFn y) = y := by
    rintro y ⟨x, hx, rfl⟩; rw [hleft x hx]
  have hV_open : IsOpen (a '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have ha_at : ContDiffAt ℝ 2 a x := ha_cd.contDiffAt (hU.mem_nhds hx)
    have hstrict := ha_at.hasStrictDerivAt_deriv (by norm_num)
    have hmap_nhds : Filter.map a (𝓝 x) = 𝓝 (a x) :=
      hstrict.map_nhds_eq (ha'_ne x hx)
    have hU_mem : a '' U ∈ Filter.map a (𝓝 x) := Filter.image_mem_map (hU.mem_nhds hx)
    rwa [hmap_nhds] at hU_mem
  have hx_drift : ∀ y ∈ a '' U, deriv xFn y ≠ 0 ∧
      -deriv (deriv xFn) y / deriv xFn y = genEulerDampedDrift s₁ c₁ q y := by
    rintro y hy
    have hden_y : s₁ * q ^ 3 - c₁ * y ^ 3 ≠ 0 := hden_V y hy
    have hy0 : y ≠ 0 := hy_ne y hy
    have hd1_fun : ∀ z, s₁ * q ^ 3 - c₁ * z ^ 3 ≠ 0 →
        HasDerivAt xFn (-3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁) * z ^ 2 /
          (s₁ * q ^ 3 - c₁ * z ^ 3) ^ 2) z := fun z hz ↦
      hasDerivAt_genEulerInvCoord hz
    have hd1_y : deriv xFn y =
        -3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁) * y ^ 2 / (s₁ * q ^ 3 - c₁ * y ^ 3) ^ 2 :=
      (hd1_fun y hden_y).deriv
    have hx'_ne : deriv xFn y ≠ 0 := by
      rw [hd1_y]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 3 hq_ne)) hdet) (pow_ne_zero 2 hy0)) (pow_ne_zero 2 hden_y)
    have hopen_den : IsOpen {z : ℝ | s₁ * q ^ 3 - c₁ * z ^ 3 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul (continuous_pow 3)))
    have heq_d : deriv xFn =ᶠ[𝓝 y] fun z ↦
        (-3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁)) * (z ^ 2 / (s₁ * q ^ 3 - c₁ * z ^ 3) ^ 2) := by
      filter_upwards [hopen_den.mem_nhds hden_y] with z hz
      rw [(hd1_fun z hz).deriv]; ring
    have hnum_d : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hsub_d : HasDerivAt (fun z : ℝ ↦ s₁ * q ^ 3 - c₁ * z ^ 3) (-3 * c₁ * y ^ 2) y :=
      (((hasDerivAt_pow 3 y).const_mul c₁).const_sub (s₁ * q ^ 3)).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun z : ℝ ↦ (s₁ * q ^ 3 - c₁ * z ^ 3) ^ 2)
        (2 * (s₁ * q ^ 3 - c₁ * y ^ 3) * (-3 * c₁ * y ^ 2)) y :=
      (hsub_d.pow 2).congr_deriv (by ring)
    have hquot_d : HasDerivAt
        (fun z : ℝ ↦ (-3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁)) * (z ^ 2 / (s₁ * q ^ 3 - c₁ * z ^ 3) ^ 2))
        ((-3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁)) *
          ((2 * y * (s₁ * q ^ 3 - c₁ * y ^ 3) ^ 2 -
            y ^ 2 * (2 * (s₁ * q ^ 3 - c₁ * y ^ 3) * (-3 * c₁ * y ^ 2))) /
          ((s₁ * q ^ 3 - c₁ * y ^ 3) ^ 2) ^ 2)) y :=
      ((hnum_d.fun_div hsq_d (pow_ne_zero 2 hden_y)).const_mul
        (-3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁)))
    have hd2_y : deriv (deriv xFn) y =
        (-3 * q ^ 3 * (c₁ * s₂ - c₂ * s₁)) *
          ((2 * y * (s₁ * q ^ 3 - c₁ * y ^ 3) ^ 2 -
            y ^ 2 * (2 * (s₁ * q ^ 3 - c₁ * y ^ 3) * (-3 * c₁ * y ^ 2))) /
          ((s₁ * q ^ 3 - c₁ * y ^ 3) ^ 2) ^ 2) := by
      rw [heq_d.deriv_eq, hquot_d.deriv]
    refine ⟨hx'_ne, ?_⟩
    rw [hd2_y, hd1_y, genEulerDampedDrift_apply]
    field_simp [hden_y, hy0, hq_ne, hdet]
    ring
  exact ⟨hV_open, hmaps_a, hmaps_x, hleft, hright, ha_cd, hx_cd, ha'_ne, hx_drift⟩

/-- **Sharp repaired generalized Euler damped reduction (lines 349–355)**:
on any open time set $I$ and open $U \subseteq \mathbb{R}$ where $s_1 x + s_2 > 0$,
$c_1 x + c_2 > 0$, and $c_1 s_2 - c_2 s_1 \neq 0$, setting $q = 3 / (c_1 s_2 - c_2 s_1)$ and
$V = \mathrm{genEulerCoord}\ s_1\ s_2\ c_1\ c_2 '' U$, $u(t, x) = v(t, \mathrm{genEulerCoord}\
s_1\ s_2\ c_1\ c_2\ x)$ solves `\label{GenEuler}` on $I \times U$ iff $v$ solves
$v_{tt} = v_{yy} + \mathrm{genEulerDampedDrift}\ s_1\ c_1\ q\ y\, v_y$ on $I \times V$. -/
theorem genEuler_damped_reduction_iff {I U : Set ℝ} {s₁ s₂ c₁ c₂ : ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hpos : ∀ x ∈ U, 0 < s₁ * x + s₂ ∧ 0 < c₁ * x + c₂) {v : ℝ → ℝ → ℝ} :
    let q := 3 / (c₁ * s₂ - c₂ * s₁)
    let V := genEulerCoord s₁ s₂ c₁ c₂ '' U
    IsOneDimWaveSolutionOn (genEulerSpeedSq s₁ s₂ c₁ c₂)
        (fun t x ↦ v t (genEulerCoord s₁ s₂ c₁ c₂ x)) (I ×ˢ U) ↔
      IsDampedWaveSolutionOn (genEulerDampedDrift s₁ c₁ q) v (I ×ˢ V) := by
  dsimp only
  obtain ⟨hV_open, hmaps_a, hmaps_x, hleft, hright, ha_cd, hx_cd, ha'_ne, hx_drift⟩ :=
    genEulerCoord_diffeo_properties hU hdet hpos
  have h1 := oneDimWave_eq_damped_inv_iff hI hU hV_open hmaps_a hmaps_x hleft hright
    ha_cd hx_cd ha'_ne (fun y hy ↦ (hx_drift y hy).1) (v := v)
  have hspd : IsOneDimWaveSolutionOn (genEulerSpeedSq s₁ s₂ c₁ c₂)
        (fun t x ↦ v t (genEulerCoord s₁ s₂ c₁ c₂ x)) (I ×ˢ U) ↔
      IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv (genEulerCoord s₁ s₂ c₁ c₂) x ^ 2)
        (fun t x ↦ v t (genEulerCoord s₁ s₂ c₁ c₂ x)) (I ×ˢ U) := by
    simp only [isOneDimWaveSolutionOn_iff]
    exact and_congr_right' (forall₂_congr fun ⟨_, x⟩ ⟨_, hx⟩ ↦ by
      rw [inv_deriv_sq_genEulerCoord hdet (hpos x hx).1 (hpos x hx).2])
  have hdamp : IsDampedWaveSolutionOn
        (fun y ↦ -deriv (deriv (genEulerInvCoord s₁ s₂ c₁ c₂)) y /
          deriv (genEulerInvCoord s₁ s₂ c₁ c₂) y) v (I ×ˢ (genEulerCoord s₁ s₂ c₁ c₂ '' U)) ↔
      IsDampedWaveSolutionOn (genEulerDampedDrift s₁ c₁ (3 / (c₁ * s₂ - c₂ * s₁))) v
        (I ×ˢ (genEulerCoord s₁ s₂ c₁ c₂ '' U)) := by
    simp only [isDampedWaveSolutionOn_iff]
    exact and_congr_right' (forall₂_congr fun ⟨_, y⟩ ⟨_, hy⟩ ↦ by rw [(hx_drift y hy).2])
  exact hspd.trans (h1.trans hdamp)

/-- **Erratum 2 (lines 352 and 354)**: at Euler's $x^{4/3}$ parameters
$s_1 = 1, s_2 = 0, c_1 = 0, c_2 = 1$ (so $q = 3 / (c_1 s_2 - c_2 s_1) = -3$),
`line352PrintedCoord 1 0 0 1` yields
$1 / (y_{\mathrm{print}}'(8))^2 = 256 \neq 16 = \mathrm{genEulerSpeedSq}\ 1\ 0\ 0\ 1\ 8$.
Moreover, $v(t, y) = y^2 - t^2$ solves the true damped equation
$v_{tt} = v_{yy} + \mathrm{genEulerDampedDrift}\ 1\ 0\ (-3)\ y\,v_y = v_{yy} - \frac{2}{y} v_y$ on
$\mathbb{R} \times (-\infty, 0)$, so $u(t, x) = v(t, \mathrm{genEulerCoord}\ 1\ 0\ 0\ 1\ x)$
solves $u_{tt} = x^{4/3} u_{xx}$ on $\mathbb{R} \times (0, \infty)$, whereas $v$ fails the printed
line 354 equation $v_{tt} = v_{yy} + \mathrm{line354PrintedDrift}\ 1\ 0\ (-3)\ y\,v_y$. -/
theorem not_line352PrintedCoord_reduces_genEuler :
    1 / deriv (line352PrintedCoord 1 0 0 1) 8 ^ 2 ≠ genEulerSpeedSq 1 0 0 1 8 ∧
      let v : ℝ → ℝ → ℝ := fun t y ↦ y ^ 2 - t ^ 2
      IsDampedWaveSolutionOn (genEulerDampedDrift 1 0 (3 / (0 * 0 - 1 * 1))) v (univ ×ˢ Iio 0) ∧
        IsOneDimWaveSolutionOn (genEulerSpeedSq 1 0 0 1)
          (fun t x ↦ v t (genEulerCoord 1 0 0 1 x)) (univ ×ˢ Ioi 0) ∧
        ¬ IsDampedWaveSolutionOn (line354PrintedDrift 1 0 (3 / (0 * 0 - 1 * 1))) v
          (univ ×ˢ Iio 0) := by
  have heq : line352PrintedCoord 1 0 0 1 = line237PrintedCoord 0 1 1 0 := funext fun x ↦ by
    rw [line352PrintedCoord_apply, line237PrintedCoord_apply]
  have hne : 1 / deriv (line352PrintedCoord 1 0 0 1) 8 ^ 2 ≠ genEulerSpeedSq 1 0 0 1 8 := by
    rw [heq]; exact line237PrintedCoord_inv_deriv_sq_ne
  refine ⟨hne, ?_⟩
  dsimp only
  let v : ℝ → ℝ → ℝ := fun t y ↦ y ^ 2 - t ^ 2
  have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (univ ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.2 ^ 2 - q.1 ^ 2) (univ ×ˢ univ)
    fun_prop
  have hdt2 : ∀ t y : ℝ, timeDeriv2 v t y = -2 := fun t y ↦ by
    have hd1 : (fun s ↦ deriv (fun τ ↦ v τ y) s) = fun s ↦ -2 * s := funext fun s ↦
      ((((hasDerivAt_id' s).pow 2).const_sub (y ^ 2)).congr_deriv (by ring)).deriv
    have hd2 : HasDerivAt (fun s ↦ -2 * s) (-2) t :=
      ((hasDerivAt_id' t).const_mul (-2)).congr_deriv (by ring)
    rw [timeDeriv2_apply, hd1, hd2.deriv]
  have hds1 : ∀ t y : ℝ, spaceDeriv v t y = 2 * y := fun t y ↦ by
    rw [spaceDeriv_apply]
    exact ((((hasDerivAt_id' y).pow 2).sub_const (t ^ 2)).congr_deriv (by ring)).deriv
  have hds2 : ∀ t y : ℝ, spaceDeriv2 v t y = 2 := fun t y ↦ by
    have hd1 : deriv (v t) = fun z ↦ 2 * z := funext fun z ↦ by
      simpa only [spaceDeriv_apply] using hds1 t z
    rw [spaceDeriv2_apply, hd1]
    exact (((hasDerivAt_id' y).const_mul 2).congr_deriv (by ring)).deriv
  have hq : (3 : ℝ) / (0 * 0 - 1 * 1) = -3 := by norm_num
  have hv_true : IsDampedWaveSolutionOn (genEulerDampedDrift 1 0 (3 / (0 * 0 - 1 * 1))) v
      (univ ×ˢ Iio 0) := by
    rw [isDampedWaveSolutionOn_iff]
    refine ⟨hv_cd.mono (prod_mono_right (subset_univ _)), fun ⟨t, y⟩ ⟨_, hy⟩ ↦ ?_⟩
    dsimp only
    rw [hdt2 t y, hds2 t y, hds1 t y, genEulerDampedDrift_apply, hq]
    have hy_ne : y ≠ 0 := (mem_Iio.mp hy).ne
    field_simp [hy_ne]; ring
  have hu_true : IsOneDimWaveSolutionOn (genEulerSpeedSq 1 0 0 1)
      (fun t x ↦ v t (genEulerCoord 1 0 0 1 x)) (univ ×ˢ Ioi 0) := by
    refine (genEuler_damped_reduction_iff isOpen_univ isOpen_Ioi (by norm_num)
      (fun x hx ↦ ⟨by linarith [mem_Ioi.mp hx], by norm_num⟩)).mpr ?_
    rw [isDampedWaveSolutionOn_iff] at hv_true ⊢
    have hcoord_neg : ∀ x ∈ Ioi (0 : ℝ), genEulerCoord 1 0 0 1 x < 0 := fun x hx ↦ by
      rw [genEulerCoord_apply, show (3 : ℝ) / (0 * 0 - 1 * 1) = -3 by norm_num]
      have hxpos : 0 < x := mem_Ioi.mp hx
      have hpow : 0 < ((1 * x + 0) / (0 * x + 1)) ^ ((1 : ℝ) / 3) := by positivity
      nlinarith
    refine ⟨hv_true.1.mono (prod_mono_right ?_), fun ⟨t, y⟩ ⟨ht, x, hx, hyx⟩ ↦ ?_⟩
    · rintro y ⟨x, hx, rfl⟩; exact hcoord_neg x hx
    · exact hv_true.2 (t, y) ⟨ht, hyx ▸ hcoord_neg x hx⟩
  refine ⟨hv_true, hu_true, fun hbad ↦ ?_⟩
  have hpde := (isDampedWaveSolutionOn_iff.mp hbad).2 (0, -1) ⟨trivial, by norm_num⟩
  dsimp only at hpde
  rw [hdt2 0 (-1), hds2 0 (-1), hds1 0 (-1), line354PrintedDrift_apply, hq] at hpde
  norm_num at hpde

private lemma isDampedWaveSolutionOn_neg_iff {I V : Set ℝ} (hI : IsOpen I) (hV : IsOpen V)
    {s : ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    IsDampedWaveSolutionOn s (fun t z ↦ v t (-z)) (I ×ˢ V) ↔
      IsDampedWaveSolutionOn (fun y ↦ -s (-y)) v (I ×ˢ (Neg.neg ⁻¹' V)) := by
  have hV_pre : IsOpen (Neg.neg ⁻¹' V) := hV.preimage continuous_neg
  have hneg_cd : ∀ w : ℝ, ContDiffAt ℝ 2 (fun z : ℝ ↦ -z) w := fun w ↦ by fun_prop
  have hd1 : ∀ w : ℝ, deriv (fun z : ℝ ↦ -z) w = -1 := fun w ↦ (hasDerivAt_id w).neg.deriv
  have hd2 : ∀ w : ℝ, deriv (deriv (fun z : ℝ ↦ -z)) w = 0 := fun w ↦ by
    rw [show deriv (fun z : ℝ ↦ -z) = fun _ ↦ -1 from funext hd1, deriv_const]
  rw [isDampedWaveSolutionOn_iff, isDampedWaveSolutionOn_iff]
  constructor
  · rintro ⟨hv'_cd, hv'_pde⟩
    have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ (Neg.neg ⁻¹' V)) :=
      (hv'_cd.comp (contDiffOn_fst.prodMk contDiffOn_snd.neg) fun ⟨t, y⟩ ⟨ht, hy⟩ ↦
        ⟨ht, hy⟩).congr fun ⟨t, y⟩ _ ↦ by simp
    refine ⟨hv_cd, fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_⟩
    have hpde := hv'_pde (t, -y) ⟨ht, hy⟩
    have hv_at : ContDiffAt ℝ 2 (Function.uncurry v) (t, -(-y)) := by
      rw [neg_neg]; exact hv_cd.contDiffAt ((hI.prod hV_pre).mem_nhds ⟨ht, hy⟩)
    obtain ⟨hdt, hds1, hds2⟩ :=
      pullback_derivs_comp_space (a := fun z : ℝ ↦ -z) (hneg_cd (-y)) hv_at
    rw [hd1 (-y)] at hds1 hds2
    rw [hd2 (-y)] at hds2
    dsimp only at hpde ⊢; rw [hdt, hds1, hds2, neg_neg] at hpde; linarith
  · rintro ⟨hv_cd, hv_pde⟩
    have hv'_cd : ContDiffOn ℝ 2 (Function.uncurry fun t z ↦ v t (-z)) (I ×ˢ V) :=
      hv_cd.comp (contDiffOn_fst.prodMk contDiffOn_snd.neg) fun ⟨t, z⟩ ⟨ht, hz⟩ ↦
        ⟨ht, by simpa only [mem_preimage, neg_neg] using hz⟩
    refine ⟨hv'_cd, fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ ?_⟩
    have hneg_z : -z ∈ Neg.neg ⁻¹' V := by simpa only [mem_preimage, neg_neg] using hz
    have hpde := hv_pde (t, -z) ⟨ht, hneg_z⟩
    have hv_at : ContDiffAt ℝ 2 (Function.uncurry v) (t, -z) :=
      hv_cd.contDiffAt ((hI.prod hV_pre).mem_nhds ⟨ht, hneg_z⟩)
    obtain ⟨hdt, hds1, hds2⟩ :=
      pullback_derivs_comp_space (a := fun z : ℝ ↦ -z) (hneg_cd z) hv_at
    rw [hd1 z] at hds1 hds2
    rw [hd2 z] at hds2
    dsimp only at hpde ⊢; rw [neg_neg] at hpde; rw [hdt, hds1, hds2]; linarith

/-- **Dual reduction for the printed formulas (lines 350–354)**:
`line352PrintedCoord s₁ s₂ c₁ c₂` instead reduces the dual wave equation with
`genEulerSpeedSq c₁ c₂ s₁ s₂` ($((c_1 x + c_2)(s_1 x + s_2)^2)^{4/3}$) to the printed drift
`line354PrintedDrift s₁ c₁ (3 / (c₁ * s₂ - c₂ * s₁))`! -/
theorem line352Printed_dual_damped_reduction_iff {I U : Set ℝ} {s₁ s₂ c₁ c₂ : ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hpos : ∀ x ∈ U, 0 < s₁ * x + s₂ ∧ 0 < c₁ * x + c₂) {v : ℝ → ℝ → ℝ} :
    let q := 3 / (c₁ * s₂ - c₂ * s₁)
    let V := line352PrintedCoord s₁ s₂ c₁ c₂ '' U
    IsOneDimWaveSolutionOn (genEulerSpeedSq c₁ c₂ s₁ s₂)
        (fun t x ↦ v t (line352PrintedCoord s₁ s₂ c₁ c₂ x)) (I ×ˢ U) ↔
      IsDampedWaveSolutionOn (line354PrintedDrift s₁ c₁ q) v (I ×ˢ V) := by
  dsimp only
  have hneg : line352PrintedCoord s₁ s₂ c₁ c₂ = fun x ↦ -genEulerCoord c₁ c₂ s₁ s₂ x :=
    funext fun x ↦ by
      rw [line352PrintedCoord_apply, genEulerCoord_apply,
        show s₁ * c₂ - s₂ * c₁ = -(c₁ * s₂ - c₂ * s₁) by ring, div_neg]
      ring
  have hdet' : s₁ * c₂ - s₂ * c₁ ≠ 0 := by intro h0; exact hdet (by linarith)
  have hpos' : ∀ x ∈ U, 0 < c₁ * x + c₂ ∧ 0 < s₁ * x + s₂ := fun x hx ↦
    ⟨(hpos x hx).2, (hpos x hx).1⟩
  have hred := genEuler_damped_reduction_iff hI hU hdet' hpos' (v := fun t z ↦ v t (-z))
  dsimp only at hred
  have heq_u : (fun t x ↦ v t (line352PrintedCoord s₁ s₂ c₁ c₂ x)) =
      fun t x ↦ v t (-genEulerCoord c₁ c₂ s₁ s₂ x) := by ext t x; rw [hneg]
  have hV_eq :
      line352PrintedCoord s₁ s₂ c₁ c₂ '' U = Neg.neg ⁻¹' (genEulerCoord c₁ c₂ s₁ s₂ '' U) := by
    ext y; simp only [mem_preimage, mem_image, hneg]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩⟩
  have hV'_open : IsOpen (genEulerCoord c₁ c₂ s₁ s₂ '' U) :=
    (genEulerCoord_diffeo_properties hU hdet' hpos').1
  rw [heq_u, hred, isDampedWaveSolutionOn_neg_iff hI hV'_open, ← hV_eq]
  simp only [isDampedWaveSolutionOn_iff]
  refine and_congr_right' (forall₂_congr fun ⟨_, y⟩ _ ↦ ?_)
  set q := 3 / (c₁ * s₂ - c₂ * s₁)
  have hq_neg : 3 / (s₁ * c₂ - s₂ * c₁) = -q := by
    dsimp [q]; rw [show s₁ * c₂ - s₂ * c₁ = -(c₁ * s₂ - c₂ * s₁) by ring, div_neg]
  have hdrift : -genEulerDampedDrift c₁ s₁ (3 / (s₁ * c₂ - s₂ * c₁)) (-y) =
      line354PrintedDrift s₁ c₁ q y := by
    rw [genEulerDampedDrift_apply, line354PrintedDrift_apply, hq_neg]
    have hden : -y * (c₁ * (-q) ^ 3 - s₁ * (-y) ^ 3) = y * (c₁ * q ^ 3 - s₁ * y ^ 3) := by ring
    have hnum : -2 * (c₁ * (-q) ^ 3 + 2 * s₁ * (-y) ^ 3) = 2 * (c₁ * q ^ 3 + 2 * s₁ * y ^ 3) := by
      ring
    rw [hnum, hden]; ring
  rw [hdrift]

private lemma isOneDimWaveSolutionOn_congr_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {cSq : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (heq : EqOn (Function.uncurry u₁) (Function.uncurry u₂) Ω)
    (hu₂ : IsOneDimWaveSolutionOn cSq u₂ Ω) :
    IsOneDimWaveSolutionOn cSq u₁ Ω := by
  rw [isOneDimWaveSolutionOn_iff] at hu₂ ⊢
  refine ⟨hu₂.1.congr heq, fun ⟨t, x⟩ htx ↦ ?_⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, htU₁, hxU₂, hsub⟩ := isOpen_prod_iff.mp hΩ t x htx
  have ht_eq : (fun τ ↦ u₁ τ x) =ᶠ[𝓝 t] fun τ ↦ u₂ τ x := by
    filter_upwards [hU₁.mem_nhds htU₁] with τ hτ
    exact heq (hsub (show (τ, x) ∈ U₁ ×ˢ U₂ from ⟨hτ, hxU₂⟩))
  have hx_eq : u₁ t =ᶠ[𝓝 x] u₂ t := by
    filter_upwards [hU₂.mem_nhds hxU₂] with y hy
    exact heq (hsub (show (t, y) ∈ U₁ ×ˢ U₂ from ⟨htU₁, hy⟩))
  rw [timeDeriv2_apply, ht_eq.deriv.deriv_eq, ← timeDeriv2_apply,
    spaceDeriv2_apply, hx_eq.deriv.deriv_eq, ← spaceDeriv2_apply]
  exact hu₂.2 (t, x) htx

/-- **Rank-1 general solution to the generalized Euler damped wave equation** (line 355):
under $y = \mathrm{genEulerCoord}\ s_1\ s_2\ c_1\ c_2\ x$ (so $x(y) = \mathrm{genEulerInvCoord}\
s_1\ s_2\ c_1\ c_2\ y$ and $A(x(y)) = c_1 x(y) + c_2$), pushing forward
`genEuler_rankOne_solution` from `FirstRankSolutions` yields the concrete rank-1 general solution
$v(t, y) = A(x(y)) (T(t + y) + X(t - y)) - y A(x(y)) (T'(t + y) - X'(t - y))$
to $v_{tt} = v_{yy} + \mathrm{genEulerDampedDrift}\ s_1\ c_1\ q\ y\, v_y$ on $I \times V$ for all
$C^3$ profiles $T, X$! -/
theorem genEulerDamped_rankOne_solution {I U : Set ℝ} {s₁ s₂ c₁ c₂ : ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hpos : ∀ x ∈ U, 0 < s₁ * x + s₂ ∧ 0 < c₁ * x + c₂)
    (T X : ℝ → ℝ) (hT : ContDiff ℝ 3 T) (hX : ContDiff ℝ 3 X) :
    let q := 3 / (c₁ * s₂ - c₂ * s₁)
    let V := genEulerCoord s₁ s₂ c₁ c₂ '' U
    let B : ℝ → ℝ := fun y ↦ c₁ * genEulerInvCoord s₁ s₂ c₁ c₂ y + c₂
    let v : ℝ → ℝ → ℝ := fun t y ↦
      B y * (T (t + y) + X (t - y)) - y * B y * (deriv T (t + y) - deriv X (t - y))
    IsDampedWaveSolutionOn (genEulerDampedDrift s₁ c₁ q) v (I ×ˢ V) := by
  dsimp only
  let a := genEulerCoord s₁ s₂ c₁ c₂
  let xFn := genEulerInvCoord s₁ s₂ c₁ c₂
  let A : ℝ → ℝ := fun x ↦ c₁ * x + c₂
  let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
  let B : ℝ → ℝ := fun y ↦ c₁ * xFn y + c₂
  let v : ℝ → ℝ → ℝ := fun t y ↦
    B y * (T (t + y) + X (t - y)) - y * B y * (deriv T (t + y) - deriv X (t - y))
  have hu := genEuler_rankOne_solution (I := I) (U := U) hU hdet hpos T X hT hX
  dsimp only at hu
  obtain ⟨_, _, _, hleft, _, _, _, _, _⟩ := genEulerCoord_diffeo_properties hU hdet hpos
  have heq : EqOn (Function.uncurry fun t x ↦ v t (a x))
      (Function.uncurry (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T X)) (I ×ˢ U) := by
    intro ⟨t, x⟩ ⟨_, hx⟩
    have hl : xFn (a x) = x := hleft x hx
    simp only [Function.uncurry_apply_pair, v, B, hl, rankOneAnsatz_apply, A, A₁]
    ring
  have hv_pull : IsOneDimWaveSolutionOn (genEulerSpeedSq s₁ s₂ c₁ c₂)
      (fun t x ↦ v t (a x)) (I ×ˢ U) :=
    isOneDimWaveSolutionOn_congr_open (hI.prod hU) heq hu
  exact (genEuler_damped_reduction_iff hI hU hdet hpos).mp hv_pull

end GeneralizedEulerDamped

/-! ### 4. Example 3: `\label{tanh4}` Reduction to `-4 / sinh(2y)` (Lines 357–366) -/

section Tanh4Reduction

private lemma real_sinh_two_mul (y : ℝ) :
    Real.sinh (2 * y) = 2 * Real.sinh y * Real.cosh y := by
  apply Complex.ofReal_inj.mp
  push_cast
  exact Complex.sinh_two_mul (y : ℂ)

private lemma real_tanh_eq_sinh_div_cosh (y : ℝ) :
    Real.tanh y = Real.sinh y / Real.cosh y := by
  apply Complex.ofReal_inj.mp
  push_cast
  exact Complex.tanh_eq_sinh_div_cosh (y : ℂ)

private lemma real_sinh_two_mul_ne_zero {y : ℝ} (hy : y ≠ 0) :
    Real.sinh (2 * y) ≠ 0 :=
  Real.sinh_ne_zero.mpr (mul_ne_zero two_ne_zero hy)

private lemma real_tanh_ne_zero {y : ℝ} (hy : y ≠ 0) : Real.tanh y ≠ 0 := by
  rw [real_tanh_eq_sinh_div_cosh]
  exact div_ne_zero (Real.sinh_ne_zero.mpr hy) (Real.cosh_pos y).ne'

/-- Second derivative and inverse-coordinate damping ratio for `riccatiTanhCoord` ($x = y -
\tanh y$): for every $y \neq 0$,
`deriv (deriv riccatiTanhCoord) y = 2 * Real.tanh y / Real.cosh y ^ 2` and
`-deriv (deriv riccatiTanhCoord) y / deriv riccatiTanhCoord y = -4 / Real.sinh (2 * y)`. -/
theorem neg_secondDeriv_div_deriv_riccatiTanhCoord {y : ℝ} (hy : y ≠ 0) :
    deriv (deriv riccatiTanhCoord) y = 2 * Real.tanh y / Real.cosh y ^ 2 ∧
      -deriv (deriv riccatiTanhCoord) y / deriv riccatiTanhCoord y = -4 / Real.sinh (2 * y) := by
  have hd1 : HasDerivAt (fun z : ℝ ↦ Real.tanh z ^ 2)
      (2 * Real.tanh y / Real.cosh y ^ 2) y := by
    have h := ((Real.hasDerivAt_tanh y).pow 2)
    exact h.congr_deriv (by ring)
  have hd2 : deriv (deriv riccatiTanhCoord) y = 2 * Real.tanh y / Real.cosh y ^ 2 := by
    rw [show deriv riccatiTanhCoord = fun z ↦ Real.tanh z ^ 2 from
      funext deriv_riccatiTanhCoord, hd1.deriv]
  refine ⟨hd2, ?_⟩
  rw [hd2, deriv_riccatiTanhCoord, real_tanh_eq_sinh_div_cosh, real_sinh_two_mul]
  have hsh : Real.sinh y ≠ 0 := Real.sinh_ne_zero.mpr hy
  have hch : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  field_simp [hsh, hch]
  ring

/-- **Reduction of `\label{tanh4}` (lines 357–363)**: for any open time set $I \subseteq
\mathbb{R}$, under $y = a(x) = \mathrm{riccatiTanhInv}\ x$ ($x = y - \tanh y$), $u(t, x) =
v(t, a(x))$ solves $u_{tt} = \tanh^4(a(x)) u_{xx}$ on $I \times (\mathbb{R} \setminus \{0\})$ iff
$v$ solves $v_{tt} = v_{yy} - \frac{4}{\sinh(2y)} v_y$ on $I \times (\mathbb{R} \setminus \{0\})$.
-/
theorem tanh4_reduction_iff {I : Set ℝ} (hI : IsOpen I) {v : ℝ → ℝ → ℝ} :
    IsOneDimWaveSolutionOn (fun x ↦ Real.tanh (riccatiTanhInv x) ^ 4)
        (fun t x ↦ v t (riccatiTanhInv x)) (I ×ˢ {x : ℝ | x ≠ 0}) ↔
      IsDampedWaveSolutionOn (fun y ↦ -4 / Real.sinh (2 * y)) v (I ×ˢ {y : ℝ | y ≠ 0}) := by
  let S : Set ℝ := {z : ℝ | z ≠ 0}
  have hS : IsOpen S := isOpen_ne
  have haS : MapsTo riccatiTanhInv S S := fun x hx ↦
    mt riccatiTanhInv_eq_zero_iff.mp hx
  have hxS : MapsTo riccatiTanhCoord S S := fun y hy ↦
    mt riccatiTanhCoord_eq_zero_iff.mp hy
  have ha_cd : ContDiffOn ℝ 2 riccatiTanhInv S := fun x hx ↦
    (contDiffAt_riccatiTanhInv hx).contDiffWithinAt
  have hx_cd : ContDiffOn ℝ 2 riccatiTanhCoord S :=
    contDiff_riccatiTanhCoord.contDiffOn
  have ha' : ∀ x ∈ S, deriv riccatiTanhInv x ≠ 0 := fun x hx ↦ by
    rw [(deriv_riccatiTanhInv hx).1]
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 (real_tanh_ne_zero (haS hx)))
  have hx' : ∀ y ∈ S, deriv riccatiTanhCoord y ≠ 0 := fun y hy ↦ by
    rw [deriv_riccatiTanhCoord]; exact pow_ne_zero 2 (real_tanh_ne_zero hy)
  have h1 := oneDimWave_eq_damped_inv_iff hI hS hS haS hxS
    (fun x _ ↦ riccatiTanhCoord_apply_riccatiTanhInv x)
    (fun y _ ↦ riccatiTanhInv_apply_riccatiTanhCoord y)
    ha_cd hx_cd ha' hx' (v := v)
  have hspd : IsOneDimWaveSolutionOn (fun x ↦ Real.tanh (riccatiTanhInv x) ^ 4)
        (fun t x ↦ v t (riccatiTanhInv x)) (I ×ˢ S) ↔
      IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv riccatiTanhInv x ^ 2)
        (fun t x ↦ v t (riccatiTanhInv x)) (I ×ˢ S) := by
    simp only [isOneDimWaveSolutionOn_iff]
    refine and_congr_right' (forall₂_congr fun ⟨_, x⟩ ⟨_, hx⟩ ↦ ?_)
    rw [(deriv_riccatiTanhInv hx).1, one_div, one_div, inv_pow, inv_inv, ← pow_mul]
  have hdamp : IsDampedWaveSolutionOn
        (fun y ↦ -deriv (deriv riccatiTanhCoord) y / deriv riccatiTanhCoord y) v (I ×ˢ S) ↔
      IsDampedWaveSolutionOn (fun y ↦ -4 / Real.sinh (2 * y)) v (I ×ˢ S) := by
    simp only [isDampedWaveSolutionOn_iff]
    refine and_congr_right' (forall₂_congr fun ⟨_, y⟩ ⟨_, hy⟩ ↦ ?_)
    rw [(neg_secondDeriv_div_deriv_riccatiTanhCoord hy).2]
  exact hspd.trans (h1.trans hdamp)

end Tanh4Reduction

/-! ### 5. Spherical and Cylindrical Waves and Radial Euclidean Bridges (Lines 471–486) -/

section SphericalAndCylindrical

private lemma deriv2_mul_id {p : ℝ → ℝ → ℝ} {t r : ℝ}
    (hp : ContDiffAt ℝ 2 (Function.uncurry p) (t, r)) :
    timeDeriv2 (fun τ y ↦ y * p τ y) t r = r * timeDeriv2 p t r ∧
      spaceDeriv2 (fun τ y ↦ y * p τ y) t r = r * spaceDeriv2 p t r + 2 * spaceDeriv p t r := by
  have hpt := contDiffAt_time_of_uncurry hp
  have hps := contDiffAt_space_of_uncurry hp
  have hdt1 : (fun s ↦ deriv (fun τ ↦ r * p τ r) s) =ᶠ[𝓝 t]
      fun s ↦ r * deriv (fun τ ↦ p τ r) s := by
    filter_upwards [hpt.eventually (by simp)] with s hs
    exact ((diffAt2 hs).hasDerivAt.const_mul r).deriv
  have hdt2 : timeDeriv2 (fun τ y ↦ y * p τ y) t r = r * timeDeriv2 p t r := by
    rw [timeDeriv2_apply, hdt1.deriv_eq,
      ((diffAt2_deriv hpt).hasDerivAt.const_mul r).deriv, ← timeDeriv2_apply]
  have hds1 : (fun z ↦ deriv (fun y ↦ y * p t y) z) =ᶠ[𝓝 r]
      fun z ↦ p t z + z * deriv (p t) z := by
    filter_upwards [hps.eventually (by simp)] with z hz
    have hd : HasDerivAt (fun y : ℝ ↦ y * p t y) (1 * p t z + z * deriv (p t) z) z :=
      (hasDerivAt_id' z).mul (diffAt2 hz).hasDerivAt
    simpa only [one_mul] using hd.deriv
  have hd2 : HasDerivAt (fun z : ℝ ↦ p t z + z * deriv (p t) z)
      (deriv (p t) r + (1 * deriv (p t) r + r * deriv (deriv (p t)) r)) r :=
    (diffAt2 hps).hasDerivAt.add ((hasDerivAt_id' r).mul (diffAt2_deriv hps).hasDerivAt)
  refine ⟨hdt2, ?_⟩
  rw [spaceDeriv2_apply, hds1.deriv_eq, hd2.deriv, ← spaceDeriv_apply, ← spaceDeriv2_apply]
  ring

/-- **Spherical wave reduction (`\label{sphera}`, lines 471–476)**:
for open $I \subseteq \mathbb{R}$ and open $U \subseteq (0, \infty)$, $p(t, r)$ solves the
spherical wave equation $p_{tt} = c^2(r)(p_{rr} + \frac{2}{r} p_r)$ on $I \times U$ if and only
if $v(t, r) = r p(t, r)$ solves the one-dimensional wave equation $v_{tt} = c^2(r) v_{rr}$ on
$I \times U$. -/
theorem spherical_reduction_iff {I U : Set ℝ} (hI : IsOpen I) (hU : IsOpen U)
    (hU_pos : U ⊆ Ioi 0) {cSq : ℝ → ℝ} {p : ℝ → ℝ → ℝ} :
    IsSphericalWaveSolutionOn cSq p (I ×ˢ U) ↔
      IsOneDimWaveSolutionOn cSq (fun t r ↦ r * p t r) (I ×ˢ U) := by
  rw [isSphericalWaveSolutionOn_iff, isOneDimWaveSolutionOn_iff]
  have hr_ne : ∀ r ∈ U, r ≠ 0 := fun r hr ↦ (mem_Ioi.mp (hU_pos hr)).ne'
  constructor
  · rintro ⟨hp_cd, hp_pde⟩
    refine ⟨contDiffOn_snd.mul hp_cd, fun ⟨t, r⟩ ⟨ht, hr⟩ ↦ ?_⟩
    obtain ⟨hdt2, hds2⟩ := deriv2_mul_id (hp_cd.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hr⟩))
    have hpde := hp_pde (t, r) ⟨ht, hr⟩
    dsimp only at hpde ⊢
    rw [hdt2, hds2, hpde]
    have hne := hr_ne r hr
    field_simp [hne]
  · rintro ⟨hv_cd, hv_pde⟩
    have hp_cd : ContDiffOn ℝ 2 (Function.uncurry p) (I ×ˢ U) := by
      have hdiv : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 * p q.1 q.2) / q.2) (I ×ˢ U) :=
        hv_cd.div contDiffOn_snd fun q hq ↦ hr_ne q.2 hq.2
      exact hdiv.congr fun ⟨t, r⟩ ⟨_, hr⟩ ↦ (mul_div_cancel_left₀ (p t r) (hr_ne r hr)).symm
    refine ⟨hp_cd, fun ⟨t, r⟩ ⟨ht, hr⟩ ↦ ?_⟩
    obtain ⟨hdt2, hds2⟩ := deriv2_mul_id (hp_cd.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hr⟩))
    have hpde := hv_pde (t, r) ⟨ht, hr⟩
    dsimp only at hpde ⊢
    rw [hdt2, hds2] at hpde
    have hne := hr_ne r hr
    apply mul_left_cancel₀ hne
    calc r * timeDeriv2 p t r
        = cSq r * (r * spaceDeriv2 p t r + 2 * spaceDeriv p t r) := hpde
      _ = r * (cSq r * (spaceDeriv2 p t r + 2 / r * spaceDeriv p t r)) := by field_simp [hne]

private lemma contDiffOn_radial_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e₀ : E) (he₀ : ‖e₀‖ = 1) {I U : Set ℝ} (hI : IsOpen I) (hU : IsOpen U)
    (hU_pos : U ⊆ Ioi 0) {p : ℝ → ℝ → ℝ} :
    ContDiffOn ℝ 2 (Function.uncurry fun t (x : E) ↦ p t ‖x‖)
        (I ×ˢ {x : E | ‖x‖ ∈ U}) ↔
      ContDiffOn ℝ 2 (Function.uncurry p) (I ×ˢ U) := by
  constructor
  · intro hp_E
    have hmap : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, q.2 • e₀)) (I ×ˢ U) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.smul contDiffOn_const)
    have hcomp := hp_E.comp hmap fun ⟨t, r⟩ ⟨ht, hr⟩ ↦ ⟨ht, by
      change ‖r • e₀‖ ∈ U; rwa [norm_smul, Real.norm_of_nonneg (hU_pos hr).le, he₀, mul_one]⟩
    refine hcomp.congr fun ⟨t, r⟩ ⟨_, hr⟩ ↦ ?_
    simp only [Function.comp_apply, Function.uncurry_apply_pair, norm_smul,
      Real.norm_of_nonneg (hU_pos hr).le, he₀, mul_one]
  · intro hp_R q hq
    have hx_ne : q.2 ≠ 0 := norm_ne_zero_iff.mp (hU_pos hq.2).ne'
    have hnorm_cd : ContDiffAt ℝ 2 (fun q' : ℝ × E ↦ (q'.1, ‖q'.2‖)) q :=
      contDiffAt_fst.prodMk ((contDiffAt_norm ℝ hx_ne).comp q contDiffAt_snd)
    exact ((hp_R.contDiffAt ((hI.prod hU).mem_nhds ⟨hq.1, hq.2⟩)).comp q
      hnorm_cd).contDiffWithinAt

private lemma radial_acoustic_bridge {n : ℕ} (hn : n ≠ 0) {I U : Set ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hU_pos : U ⊆ Ioi 0) {cSq : ℝ → ℝ} {p : ℝ → ℝ → ℝ} :
    IsAcousticWaveSolutionOn (fun x : EuclideanSpace ℝ (Fin n) ↦ cSq ‖x‖)
        (fun t x ↦ p t ‖x‖) (I ×ˢ {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ U}) ↔
      ContDiffOn ℝ 2 (Function.uncurry p) (I ×ˢ U) ∧
        ∀ q ∈ I ×ˢ U, timeDeriv2 p q.1 q.2 =
          cSq q.2 * (spaceDeriv2 p q.1 q.2 + ((n : ℝ) - 1) / q.2 * spaceDeriv p q.1 q.2) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    simpa only [e₀] using (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i₀
  rw [isAcousticWaveSolutionOn_iff, contDiffOn_radial_iff e₀ he₀ hI hU hU_pos]
  refine and_congr_right fun hp_cd ↦ ?_
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by
    rw [finrank_euclideanSpace_fin]
  constructor
  · intro hp_E ⟨t, r⟩ ⟨ht, hr⟩
    have hr_pos : 0 < r := hU_pos hr
    let x : EuclideanSpace ℝ (Fin n) := r • e₀
    have hx_norm : ‖x‖ = r := by
      simp only [x, norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact hr_pos.ne')
    have hpde := hp_E (t, x) ⟨ht, by change ‖x‖ ∈ U; rwa [hx_norm]⟩
    dsimp only at hpde
    have hp_at : ContDiffAt ℝ 2 (p t) ‖x‖ := by
      rw [hx_norm]
      exact contDiffAt_space_of_uncurry (hp_cd.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hr⟩))
    have hΔ := hp_at.laplacian_comp_norm hx_ne
    rw [hfin, hx_norm] at hΔ
    have ht_eq : timeDeriv2 (fun τ y ↦ p τ ‖y‖) t x = timeDeriv2 p t r := by
      simp only [timeDeriv2_apply, hx_norm]
    rw [ht_eq, hΔ, hx_norm, ← spaceDeriv_apply, ← spaceDeriv2_apply] at hpde
    rw [hpde]; ring
  · intro hp_R ⟨t, x⟩ ⟨ht, hxU⟩
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hU_pos hxU).ne'
    have hp_at : ContDiffAt ℝ 2 (p t) ‖x‖ :=
      contDiffAt_space_of_uncurry (hp_cd.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hxU⟩))
    have hΔ := hp_at.laplacian_comp_norm hx_ne
    rw [hfin] at hΔ
    have hpde := hp_R (t, ‖x‖) ⟨ht, hxU⟩
    dsimp only at hpde ⊢
    rw [hΔ, ← spaceDeriv_apply, ← spaceDeriv2_apply]
    simp only [timeDeriv2_apply] at hpde ⊢
    rw [hpde]; ring

/-- **Canonical 3D radial Euclidean acoustic wave bridge (`\label{3Dwave}` ↔ `\label{sphera}`)**:
for $E = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 3)$, open $I \subseteq \mathbb{R}$,
and open $U \subseteq (0, \infty)$, the radially symmetric field $P(t, x) = p(t, \|x\|)$ solves
the 3D acoustic wave equation $P_{tt} = c^2(\|x\|) \Delta P$ on
$I \times \{x \in E \mid \|x\| \in U\}$ iff $p$ solves `\label{sphera}` on $I \times U$. -/
theorem radial3D_isAcousticWaveSolutionOn_iff {I U : Set ℝ} (hI : IsOpen I) (hU : IsOpen U)
    (hU_pos : U ⊆ Ioi 0) {cSq : ℝ → ℝ} {p : ℝ → ℝ → ℝ} :
    IsAcousticWaveSolutionOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ cSq ‖x‖)
        (fun t x ↦ p t ‖x‖) (I ×ˢ {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ U}) ↔
      IsSphericalWaveSolutionOn cSq p (I ×ˢ U) := by
  rw [radial_acoustic_bridge (n := 3) (by norm_num) hI hU hU_pos, isSphericalWaveSolutionOn_iff]
  norm_num

/-- **Explicit general 3D radial spherical wave solution for $c^2(r) = r^4$** (wired from
`isOneDimWaveSolutionOn_euler_quartic`, `spherical_reduction_iff`, and
`radial3D_isAcousticWaveSolutionOn_iff`): for $C^2$ profiles $T, X : \mathbb{R} \to \mathbb{R}$,
$p(t, r) = T(t + 1/r) + X(t - 1/r)$ solves the spherical wave equation with $c^2(r) = r^4$ on
$\mathbb{R} \times (0, \infty)$, and $P(t, x) = T(t + 1/\|x\|) + X(t - 1/\|x\|)$ solves
$P_{tt} = \|x\|^4 \Delta P$ on $\mathbb{R} \times \{x \in \mathbb{R}^3 \mid x \neq 0\}$. -/
theorem radial3D_quartic_spherical_solution (T X : ℝ → ℝ)
    (hT : ContDiff ℝ 2 T) (hX : ContDiff ℝ 2 X) :
    IsSphericalWaveSolutionOn (fun r ↦ r ^ 4)
        (fun t r ↦ T (t + 1 / r) + X (t - 1 / r)) (univ ×ˢ Ioi 0) ∧
      IsAcousticWaveSolutionOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 4)
        (fun t x ↦ T (t + 1 / ‖x‖) + X (t - 1 / ‖x‖))
        (univ ×ˢ {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Ioi 0}) := by
  have hu := isOneDimWaveSolutionOn_euler_quartic T X hT hX
  have hsub : (univ ×ˢ Ioi (0 : ℝ)) ⊆ {q : ℝ × ℝ | q.2 ≠ 0} :=
    fun ⟨_, r⟩ ⟨_, hr⟩ ↦ (mem_Ioi.mp hr).ne'
  have h1d : IsOneDimWaveSolutionOn (fun r ↦ r ^ 4)
      (fun t r ↦ r * (T (t + 1 / r) + X (t - 1 / r))) (univ ×ˢ Ioi 0) := by
    rw [isOneDimWaveSolutionOn_iff] at hu ⊢
    exact ⟨hu.1.mono hsub, fun q hq ↦ hu.2 q (hsub hq)⟩
  have hsph := (spherical_reduction_iff isOpen_univ isOpen_Ioi subset_rfl).mpr h1d
  exact ⟨hsph, (radial3D_isAcousticWaveSolutionOn_iff isOpen_univ isOpen_Ioi subset_rfl).mpr hsph⟩

theorem radial3D_quartic_spherical_nonvacuous :
    let P : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun t x ↦ Real.sin (t + 1 / ‖x‖) + Real.cos (t - 1 / ‖x‖)
    IsAcousticWaveSolutionOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 4) P
        (univ ×ˢ {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Ioi 0}) ∧
      P 0 ((1 / Real.pi) • EuclideanSpace.single 0 (1 : ℝ)) ≠
        P 0 ((1 / (2 * Real.pi)) • EuclideanSpace.single 0 (1 : ℝ)) := by
  refine ⟨(radial3D_quartic_spherical_solution Real.sin Real.cos
    Real.contDiff_sin Real.contDiff_cos).2, ?_⟩
  have he₀ : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 (0 : Fin 3)]
  have hn1 : ‖(1 / Real.pi) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ =
      1 / Real.pi := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le), he₀, mul_one]
  have hn2 : ‖(1 / (2 * Real.pi)) •
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 / (2 * Real.pi) := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (by positivity)), he₀, mul_one]
  dsimp only
  rw [hn1, hn2, one_div_one_div, one_div_one_div, zero_add, zero_sub, zero_add, zero_sub,
    Real.sin_pi, Real.cos_neg, Real.cos_pi, Real.sin_two_pi, Real.cos_neg, Real.cos_two_pi]
  norm_num

/-- **Cylindrical wave reduction (`\label{cylindr}`, lines 477–482)**:
for open $I \subseteq \mathbb{R}$ and open $U \subseteq (0, \infty)$, under the logarithmic
coordinate $r = \exp y$ ($y = \log r$), $p(t, r) = v(t, \log r)$ solves the cylindrical wave
equation $p_{tt} = c^2(r)(p_{rr} + \frac{1}{r} p_r)$ on $I \times U$ if and only if $v$ solves
$v_{tt} = \frac{c^2(e^y)}{e^{2y}} v_{yy}$ on $I \times \log '' U$. -/
theorem cylindrical_reduction_iff {I U : Set ℝ} (hI : IsOpen I) (hU : IsOpen U)
    (hU_pos : U ⊆ Ioi 0) {cSq : ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    IsCylindricalWaveSolutionOn cSq (fun t r ↦ v t (Real.log r)) (I ×ˢ U) ↔
      IsOneDimWaveSolutionOn (fun y ↦ cSq (Real.exp y) / Real.exp (2 * y)) v
        (I ×ˢ (Real.log '' U)) := by
  let V : Set ℝ := Real.log '' U
  have hV_eq : V = Real.exp ⁻¹' U := by
    ext y; simp only [V, mem_image, mem_preimage]
    exact ⟨fun ⟨r, hr, hry⟩ ↦ hry ▸ (Real.exp_log (hU_pos hr)).symm ▸ hr,
      fun hy ↦ ⟨Real.exp y, hy, Real.log_exp y⟩⟩
  have hV_open : IsOpen V := by rw [hV_eq]; exact hU.preimage Real.continuous_exp
  have hmaps_log : MapsTo Real.log U V := mapsTo_image Real.log U
  have hmaps_exp : MapsTo Real.exp V U := fun y hy ↦ by rwa [hV_eq] at hy
  have hlog_cd : ContDiffOn ℝ 2 Real.log U := fun r hr ↦
    (Real.contDiffAt_log.mpr (hU_pos hr).ne').contDiffWithinAt
  have hexp_cd : ContDiffOn ℝ 2 Real.exp V := Real.contDiff_exp.contDiffOn
  have hlog_d1 : ∀ r > 0, deriv Real.log r = 1 / r := fun r hr ↦ by
    rw [(Real.hasDerivAt_log hr.ne').deriv, one_div]
  have hlog_d2 : ∀ r > 0, deriv (deriv Real.log) r = -(1 / r ^ 2) := fun r hr ↦ by
    have heq : deriv Real.log =ᶠ[𝓝 r] fun z ↦ z⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with z hz using (Real.hasDerivAt_log hz.ne').deriv
    rw [heq.deriv_eq, (hasDerivAt_inv hr.ne').deriv, one_div, neg_inv]
  rw [isCylindricalWaveSolutionOn_iff, isOneDimWaveSolutionOn_iff]
  constructor
  · rintro ⟨hp_cd, hp_pde⟩
    have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ V) :=
      (contDiffOn_comp_space hmaps_exp hexp_cd hp_cd).congr fun ⟨t, y⟩ _ ↦ by
        simp only [Function.uncurry_apply_pair, Real.log_exp]
    refine ⟨hv_cd, fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_⟩
    have hr_pos : 0 < Real.exp y := Real.exp_pos y
    have hv_at : ContDiffAt ℝ 2 (Function.uncurry v) (t, Real.log (Real.exp y)) := by
      rw [Real.log_exp]; exact hv_cd.contDiffAt ((hI.prod hV_open).mem_nhds ⟨ht, hy⟩)
    obtain ⟨hdt, hds1, hds2⟩ :=
      pullback_derivs_comp_space (Real.contDiffAt_log.mpr hr_pos.ne') hv_at
    rw [Real.log_exp] at hdt hds1 hds2
    rw [hlog_d1 _ hr_pos] at hds1 hds2
    rw [hlog_d2 _ hr_pos] at hds2
    have hpde := hp_pde (t, Real.exp y) ⟨ht, hmaps_exp hy⟩
    dsimp only at hpde ⊢
    rw [hdt, hds1, hds2] at hpde
    rw [show Real.exp (2 * y) = Real.exp y ^ 2 by rw [two_mul, Real.exp_add, sq]]
    have hexp_ne : Real.exp y ≠ 0 := hr_pos.ne'
    calc timeDeriv2 v t y
        = cSq (Real.exp y) * ((1 / Real.exp y) ^ 2 * spaceDeriv2 v t y +
            -(1 / Real.exp y ^ 2) * spaceDeriv v t y +
            1 / Real.exp y * (1 / Real.exp y * spaceDeriv v t y)) := hpde
      _ = cSq (Real.exp y) / Real.exp y ^ 2 * spaceDeriv2 v t y := by
          field_simp [hexp_ne]; ring
  · rintro ⟨hv_cd, hv_pde⟩
    refine ⟨contDiffOn_comp_space hmaps_log hlog_cd hv_cd, fun ⟨t, r⟩ ⟨ht, hr⟩ ↦ ?_⟩
    have hr_pos : 0 < r := hU_pos hr
    have hv_at : ContDiffAt ℝ 2 (Function.uncurry v) (t, Real.log r) :=
      hv_cd.contDiffAt ((hI.prod hV_open).mem_nhds ⟨ht, hmaps_log hr⟩)
    obtain ⟨hdt, hds1, hds2⟩ :=
      pullback_derivs_comp_space (Real.contDiffAt_log.mpr hr_pos.ne') hv_at
    have hpde := hv_pde (t, Real.log r) ⟨ht, hmaps_log hr⟩
    dsimp only at hpde ⊢
    rw [Real.exp_log hr_pos, show 2 * Real.log r = Real.log r + Real.log r by ring, Real.exp_add,
      Real.exp_log hr_pos, ← sq] at hpde
    rw [hdt, hds1, hds2, hlog_d1 r hr_pos, hlog_d2 r hr_pos, hpde]
    have hne := hr_pos.ne'
    field_simp [hne]; ring

/-- **Canonical 2D radial Euclidean acoustic wave bridge (`\label{u2D}` ↔ `\label{cylindr}`)**:
for $E = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$, open $I \subseteq \mathbb{R}$,
and open $U \subseteq (0, \infty)$, the radially symmetric field $P(t, x) = p(t, \|x\|)$ solves
the 2D acoustic wave equation $P_{tt} = c^2(\|x\|) \Delta P$ on
$I \times \{x \in E \mid \|x\| \in U\}$ iff $p$ solves `\label{cylindr}` on $I \times U$. -/
theorem radial2D_isAcousticWaveSolutionOn_iff {I U : Set ℝ} (hI : IsOpen I) (hU : IsOpen U)
    (hU_pos : U ⊆ Ioi 0) {cSq : ℝ → ℝ} {p : ℝ → ℝ → ℝ} :
    IsAcousticWaveSolutionOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ cSq ‖x‖)
        (fun t x ↦ p t ‖x‖) (I ×ˢ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ U}) ↔
      IsCylindricalWaveSolutionOn cSq p (I ×ˢ U) := by
  rw [radial_acoustic_bridge (n := 2) (by norm_num) hI hU hU_pos, isCylindricalWaveSolutionOn_iff]
  norm_num

/-- **Explicit general 2D radial cylindrical wave solution for $c^2(r) = r^2 (\log r)^4$** on
$r > 1$ (wired from `isOneDimWaveSolutionOn_euler_quartic`, `cylindrical_reduction_iff`, and
`radial2D_isAcousticWaveSolutionOn_iff`): for $C^2$ profiles $T, X : \mathbb{R} \to \mathbb{R}$,
$P(t, x) = (\log \|x\|) (T(t + 1 / \log \|x\|) + X(t - 1 / \log \|x\|))$ solves
$P_{tt} = \|x\|^2 (\log \|x\|)^4 \Delta P$ on $\mathbb{R} \times \{x \in \mathbb{R}^2 \mid 1 <
\|x\|\}$. -/
theorem radial2D_log_quartic_cylindrical_solution (T X : ℝ → ℝ)
    (hT : ContDiff ℝ 2 T) (hX : ContDiff ℝ 2 X) :
    IsCylindricalWaveSolutionOn (fun r ↦ r ^ 2 * Real.log r ^ 4)
        (fun t r ↦ Real.log r * (T (t + 1 / Real.log r) + X (t - 1 / Real.log r)))
        (univ ×ˢ Ioi 1) ∧
      IsAcousticWaveSolutionOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * Real.log ‖x‖ ^ 4)
        (fun t x ↦ Real.log ‖x‖ * (T (t + 1 / Real.log ‖x‖) + X (t - 1 / Real.log ‖x‖)))
        (univ ×ˢ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioi 1}) := by
  have hU_pos : Ioi (1 : ℝ) ⊆ Ioi 0 := fun _ hx ↦ lt_trans zero_lt_one hx
  have himg : Real.log '' Ioi (1 : ℝ) = Ioi 0 := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, hry⟩ ↦ hry ▸ Real.log_pos hr,
      fun hy ↦ ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy, Real.log_exp y⟩⟩
  have hu := isOneDimWaveSolutionOn_euler_quartic T X hT hX
  have h1d : IsOneDimWaveSolutionOn
      (fun y ↦ (Real.exp y ^ 2 * Real.log (Real.exp y) ^ 4) / Real.exp (2 * y))
      (fun t y ↦ y * (T (t + 1 / y) + X (t - 1 / y))) (univ ×ˢ (Real.log '' Ioi 1)) := by
    rw [himg]
    have hsub : (univ ×ˢ Ioi (0 : ℝ)) ⊆ {q : ℝ × ℝ | q.2 ≠ 0} :=
      fun ⟨_, y⟩ ⟨_, hy⟩ ↦ (mem_Ioi.mp hy).ne'
    rw [isOneDimWaveSolutionOn_iff] at hu ⊢
    refine ⟨hu.1.mono hsub, fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_⟩
    have hpde := hu.2 (t, y) (hsub ⟨ht, hy⟩)
    dsimp only at hpde ⊢
    rw [Real.log_exp, show Real.exp (2 * y) = Real.exp y ^ 2 by rw [two_mul, Real.exp_add, sq]]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 (Real.exp_pos y).ne')]
    exact hpde
  have hcyl : IsCylindricalWaveSolutionOn (fun r ↦ r ^ 2 * Real.log r ^ 4)
      (fun t r ↦ Real.log r * (T (t + 1 / Real.log r) + X (t - 1 / Real.log r)))
      (univ ×ˢ Ioi 1) :=
    (cylindrical_reduction_iff (cSq := fun r ↦ r ^ 2 * Real.log r ^ 4)
      (v := fun t y ↦ y * (T (t + 1 / y) + X (t - 1 / y))) isOpen_univ isOpen_Ioi hU_pos).mpr h1d
  exact ⟨hcyl, (radial2D_isAcousticWaveSolutionOn_iff isOpen_univ isOpen_Ioi hU_pos).mpr hcyl⟩

theorem radial2D_log_quartic_cylindrical_nonvacuous :
    let P : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
      Real.log ‖x‖ * (Real.sin (t + 1 / Real.log ‖x‖) + Real.cos (t - 1 / Real.log ‖x‖))
    IsAcousticWaveSolutionOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * Real.log ‖x‖ ^ 4) P
        (univ ×ˢ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioi 1}) ∧
      P 0 (Real.exp (1 / Real.pi) • EuclideanSpace.single 0 (1 : ℝ)) ≠
        P 0 (Real.exp (1 / (2 * Real.pi)) • EuclideanSpace.single 0 (1 : ℝ)) := by
  refine ⟨(radial2D_log_quartic_cylindrical_solution Real.sin Real.cos
    Real.contDiff_sin Real.contDiff_cos).2, ?_⟩
  have he₀ : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 (0 : Fin 2)]
  have hn1 : ‖Real.exp (1 / Real.pi) •
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = Real.exp (1 / Real.pi) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀, mul_one]
  have hn2 : ‖Real.exp (1 / (2 * Real.pi)) •
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ =
      Real.exp (1 / (2 * Real.pi)) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀, mul_one]
  dsimp only
  rw [hn1, hn2, Real.log_exp, Real.log_exp, one_div_one_div, one_div_one_div,
    zero_add, zero_sub, zero_add, zero_sub, Real.sin_pi, Real.cos_neg, Real.cos_pi,
    Real.sin_two_pi, Real.cos_neg, Real.cos_two_pi]
  linarith [one_div_pos.mpr Real.pi_pos,
    one_div_pos.mpr (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]

end SphericalAndCylindrical

end Papers.arxiv_2410_13197
