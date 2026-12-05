module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v1), https://arxiv.org/abs/2408.08625v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08625.Defs
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.ConjExponents
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Elliptic-Hyperbolic Approximation, Variational Coercivity, and Time Stepping

Elliptic-hyperbolic reformulation of the simplified geometrical Green-Naghdi equations,
variational coercivity and Lax-Milgram solvability on $H^1_0(\Omega)$, and multistage
explicit time stepping with shallow-water CFL bounds for `arXiv:2408.08625v1` (*A geometrical
Green-Naghdi type system for dispersive-like waves in prismatic channels*, Sergey Gavrilyuk and
Mario Ricchiuto), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.sq_mul_materialDeriv1D_sq_invDepth`,
  `Papers.arxiv_2408_08625.mul_partialX_sq_add_mul_materialDeriv1D_partialX`,
  `Papers.arxiv_2408_08625.partialX_materialDeriv1D_sub_materialDeriv1D_partialX`:
  acceleration identity $h^2 \ddot{\tau} = h u_x^2 + h \dot{u}_x = h (\dot{u})_x$ and commutator
  identity $(\dot{u})_x - \dot{u}_x = u_x^2$.
* `Papers.arxiv_2408_08625.IsEllipticHyperbolicGGNSolution`,
  `Papers.arxiv_2408_08625.isEllipticHyperbolicGGNSolution_of_isSimplifiedGGNSolution`,
  `Papers.arxiv_2408_08625.isSimplifiedGGNSolution_of_isEllipticHyperbolicGGNSolution`:
  elliptic-hyperbolic system and equivalence with smooth simplified GGN solutions.
* `Papers.arxiv_2408_08625.ehsVariationalIntegral`, `Papers.arxiv_2408_08625.ehsBilinearForm`,
  `Papers.arxiv_2408_08625.ehsRhsFunctional`,
  `Papers.arxiv_2408_08625.ehsVariationalIntegral_norm_equiv`,
  `Papers.arxiv_2408_08625.isCoercive_ehsBilinearForm`,
  `Papers.arxiv_2408_08625.existsUnique_ehsVariationalSolution`:
  $H^1_0(\Omega)$ variational problem, norm equivalence, coercivity, Lax-Milgram unique
  solvability, `ehsVariational_nonvacuity`, and `prop3_printed_cmax_bound_counterexample`.
* `Papers.arxiv_2408_08625.ehConsState`, `Papers.arxiv_2408_08625.ehHypResidual`,
  `Papers.arxiv_2408_08625.printedEqUEH1Residual`,
  `Papers.arxiv_2408_08625.printed_eqUEH1_counterexample`,
  `Papers.arxiv_2408_08625.ehMultistageUpdate`,
  `Papers.arxiv_2408_08625.ehShallowWaterMaxWaveSpeed`,
  `Papers.arxiv_2408_08625.ehCflTimeStep`:
  conservative state, repaired and printed residuals, multistage update, and CFL step.

## Source correspondence

* Section 4.1 (`\label{dispersion4}`–`\label{eq:HES}`, lines 880–930):
  `sq_mul_materialDeriv1D_sq_invDepth`, `mul_partialX_sq_add_mul_materialDeriv1D_partialX`,
  `partialX_materialDeriv1D_sub_materialDeriv1D_partialX`,
  `simplifiedGGN_momentum_iff_explicit_pressure`, `mul_phi_eq_momentum_flux_iff`,
  `IsEllipticHyperbolicGGNSolution`, and the smooth equivalence theorems.
* Section 4.1 (`\label{eq:EHS-variational}`, Proposition 3 `\label{prop:EHS-coercive}`,
  lines 931–953): `ehsVariationalIntegral`, `ehsBilinearForm`, `ehsRhsFunctional`,
  `ehsVariationalIntegral_norm_equiv`, `isCoercive_ehsBilinearForm`,
  `existsUnique_ehsVariationalSolution`, and `ehsVariational_nonvacuity`.
* Appendix C (`\label{eq:UEH}`,
  lines 1872–1896, 2005–2008): `ehConsState`, `ehHypResidual`, `printedEqUEH1Residual`,
  `printed_eqUEH1_counterexample`, `ehMultistageUpdate`, `ehMultistageUpdate_steady_state`,
  `ehShallowWaterMaxWaveSpeed`, `ehCflTimeStep`, and `ehCflTimeStep_shallowWater_pos`.

## Formalization Notes

* In `JFM_GavrilyukRicchiuto.tex:952` (proof of Proposition 3), the displayed condition
  `C_{\max} \ge \max(1, h_{\min} h_{\max} / \chi)` and
  `C_{\max} \le \min(1, h_{\min} h_{\max} / \chi)` contains a typographical error: the second
  constant is $0 < C_{\min} \le \min(1, h_{\min} h_{\max} / \chi)$ rather than $C_{\max}$.
  Whenever $h_{\min} h_{\max} \ne \chi$, no real $C_{\max}$ satisfies the printed inequalities
  simultaneously (`prop3_printed_cmax_bound_counterexample`).
* In `JFM_GavrilyukRicchiuto.tex:1881` (`\eqref{eq:UEH1}`, Appendix C.1), the displayed residual
  $\Psi_{\mathrm{SW}} = ((h u)_x, (h u^2 + g h^2 / 2)_x - \phi)^T$ omits the depth factor $h$
  multiplying $\phi$ present in `\eqref{eq:HES}` (`(hu)_t + (hu^2 + gh^2/2)_x = h\phi`).
  `ehHypResidual` uses the repaired `- h t x * φ t x` term, while
  `printed_eqUEH1_counterexample_of_solution` and `printed_eqUEH1_counterexample` disprove the
  printed `- \phi` formula.
-/

public section

namespace Papers.arxiv_2408_08625

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

/-! ### 1. Acceleration Identity and Elliptic-Hyperbolic PDE Splitting -/

section PdeSplitting

private theorem diffAt_t {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ f s x) t :=
  ((hf.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const x))) t

private theorem diffAt_x {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ f t y) x :=
  ((hf.differentiable (by norm_num)).comp ((differentiable_const t).prodMk differentiable_id)) x

private theorem deriv_fst_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {t x : ℝ} (hg : DifferentiableAt ℝ g (t, x)) :
    deriv (fun s ↦ g (s, x)) t = fderiv ℝ g (t, x) (1, 0) :=
  let h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  (hg.hasFDerivAt.comp_hasDerivAt t h1).deriv

private theorem deriv_snd_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {t x : ℝ} (hg : DifferentiableAt ℝ g (t, x)) :
    deriv (fun y ↦ g (t, y)) x = fderiv ℝ g (t, x) (0, 1) :=
  let h1 : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  (hg.hasFDerivAt.comp_hasDerivAt x h1).deriv

private theorem contDiff_uncurry_partialT {m n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (partialT f)) := by
  have hf1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le (le_trans (by simp) hmn)
  have heq : Function.uncurry (partialT f) = fun p : ℝ × ℝ ↦
      ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) (fderiv ℝ (Function.uncurry f) p) := by
    ext ⟨t, x⟩; simp only [Function.uncurry, partialT_apply, ContinuousLinearMap.apply_apply]
    exact deriv_fst_eq_fderiv (hf1.differentiable (by norm_num) (t, x))
  exact heq ▸ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hf.fderiv_right hmn)

private theorem contDiff_uncurry_partialX {m n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (partialX f)) := by
  have hf1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le (le_trans (by simp) hmn)
  have heq : Function.uncurry (partialX f) = fun p : ℝ × ℝ ↦
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) (fderiv ℝ (Function.uncurry f) p) := by
    ext ⟨t, x⟩; simp only [Function.uncurry, partialX_apply, ContinuousLinearMap.apply_apply]
    exact deriv_snd_eq_fderiv (hf1.differentiable (by norm_num) (t, x))
  exact heq ▸ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (hf.fderiv_right hmn)

private theorem contDiff_uncurry_materialDeriv1D {m n : WithTop ℕ∞} {u f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u))
    (hf : ContDiff ℝ n (Function.uncurry f)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (materialDeriv1D u f)) := by
  have heq : Function.uncurry (materialDeriv1D u f) = fun p : ℝ × ℝ ↦
      Function.uncurry (partialT f) p +
        Function.uncurry u p * Function.uncurry (partialX f) p := by
    ext ⟨t, x⟩; simp [materialDeriv1D_apply]
  exact heq ▸ (contDiff_uncurry_partialT hf hmn).add (hu.mul (contDiff_uncurry_partialX hf hmn))

private theorem partialX_partialT_eq_partialT_partialX {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (t x : ℝ) :
    partialX (partialT f) t x = partialT (partialX f) t x := by
  have hf1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le (by norm_num)
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))
  have hx : partialX (partialT f) t x =
      fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) (0, 1) := by
    have heq : (fun y ↦ partialT f t y) =
        fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0) := funext fun y ↦ by
      rw [partialT_apply]; exact deriv_fst_eq_fderiv (hf1.differentiable (by norm_num) (t, y))
    rw [partialX_apply, heq]; exact deriv_snd_eq_fderiv (h1.differentiable (by norm_num) (t, x))
  have ht : partialT (partialX f) t x =
      fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) (1, 0) := by
    have heq : (fun s ↦ partialX f s x) =
        fun s ↦ fderiv ℝ (Function.uncurry f) (s, x) (0, 1) := funext fun s ↦ by
      rw [partialX_apply]; exact deriv_snd_eq_fderiv (hf1.differentiable (by norm_num) (s, x))
    rw [partialT_apply, heq]; exact deriv_fst_eq_fderiv (h2.differentiable (by norm_num) (t, x))
  rw [hx, ht]; exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt (by norm_num) (1, 0) (0, 1)

private theorem materialDeriv1D_invDepth {u h : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) {t x : ℝ} (hh_pos : 0 < h t x) :
    materialDeriv1D u (invDepth h) t x = -(materialDeriv1D u h t x) / (h t x) ^ 2 := by
  have hdt : partialT (invDepth h) t x = -(partialT h t x) / (h t x) ^ 2 := by
    rw [partialT_apply, invDepth_def, partialT_apply]
    exact (HasDerivAt.inv (diffAt_t hh t x).hasDerivAt hh_pos.ne').deriv
  have hdx : partialX (invDepth h) t x = -(partialX h t x) / (h t x) ^ 2 := by
    rw [partialX_apply, invDepth_def, partialX_apply]
    exact (HasDerivAt.inv (diffAt_x hh t x).hasDerivAt hh_pos.ne').deriv
  rw [materialDeriv1D_apply, hdt, hdx, materialDeriv1D_apply]; ring

private theorem materialDeriv1D_div {u f h : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hh : ContDiff ℝ 1 (Function.uncurry h)) {t x : ℝ} (hh_pos : 0 < h t x) :
    materialDeriv1D u (fun s y ↦ f s y / h s y) t x =
      (materialDeriv1D u f t x * h t x - f t x * materialDeriv1D u h t x) / (h t x) ^ 2 := by
  have hdt : partialT (fun s y ↦ f s y / h s y) t x =
      (partialT f t x * h t x - f t x * partialT h t x) / (h t x) ^ 2 := by
    simp only [partialT_apply]
    exact ((diffAt_t hf t x).hasDerivAt.div (diffAt_t hh t x).hasDerivAt hh_pos.ne').deriv
  have hdx : partialX (fun s y ↦ f s y / h s y) t x =
      (partialX f t x * h t x - f t x * partialX h t x) / (h t x) ^ 2 := by
    simp only [partialX_apply]
    exact ((diffAt_x hf t x).hasDerivAt.div (diffAt_x hh t x).hasDerivAt hh_pos.ne').deriv
  rw [materialDeriv1D_apply, hdt, hdx, materialDeriv1D_apply, materialDeriv1D_apply]; ring

private theorem materialDeriv1D_h_of_mass_conservation {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    {t x : ℝ} (hmass : partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) :
    materialDeriv1D u h t x = -(h t x * partialX u t x) := by
  have hx : partialX (fun s y ↦ h s y * u s y) t x =
      partialX h t x * u t x + h t x * partialX u t x := by
    simp only [partialX_apply]
    exact ((diffAt_x hh t x).hasDerivAt.mul (diffAt_x hu t x).hasDerivAt).deriv
  rw [materialDeriv1D_apply]; linarith [hmass, hx]

/-- Material derivative of inverse depth $\dot{\tau} = u_x / h$ under mass conservation. -/
theorem materialDeriv1D_invDepth_eq_partialX_div {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    {t x : ℝ} (hh_pos : 0 < h t x)
    (hmass : partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) :
    materialDeriv1D u (invDepth h) t x = partialX u t x / h t x := by
  rw [materialDeriv1D_invDepth hh hh_pos, materialDeriv1D_h_of_mass_conservation hh hu hmass]
  have hne : h t x ≠ 0 := hh_pos.ne'; field_simp

/-- First acceleration identity $h^2 \ddot{\tau} = h (u_x)^2 + h \dot{u}_x$ for $C^2$ fields under
mass conservation, where $\tau = 1 / h$. -/
theorem sq_mul_materialDeriv1D_sq_invDepth {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hh_pos : ∀ s y, 0 < h s y)
    (hmass : ∀ s y, partialT h s y + partialX (fun r z ↦ h r z * u r z) s y = 0) (t x : ℝ) :
    (h t x) ^ 2 * materialDeriv1D u (materialDeriv1D u (invDepth h)) t x =
      h t x * (partialX u t x) ^ 2 + h t x * materialDeriv1D u (partialX u) t x := by
  have hh1 : ContDiff ℝ 1 (Function.uncurry h) := hh.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  have htau : materialDeriv1D u (invDepth h) = fun s y ↦ partialX u s y / h s y :=
    funext₂ fun s y ↦ materialDeriv1D_invDepth_eq_partialX_div hh1 hu1 (hh_pos s y) (hmass s y)
  rw [htau, materialDeriv1D_div (contDiff_uncurry_partialX hu (by norm_num)) hh1 (hh_pos t x),
    materialDeriv1D_h_of_mass_conservation hh1 hu1 (hmass t x)]
  have hne : h t x ≠ 0 := (hh_pos t x).ne'; field_simp; ring

/-- Second acceleration identity $h (u_x)^2 + h \dot{u}_x = h (\dot{u})_x$ for $C^2$ velocity. -/
theorem mul_partialX_sq_add_mul_materialDeriv1D_partialX {h u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    h t x * (partialX u t x) ^ 2 + h t x * materialDeriv1D u (partialX u) t x =
      h t x * partialX (materialDeriv1D u u) t x := by
  have hutx := diffAt_x (contDiff_uncurry_partialT hu (by norm_num)) t x
  have hux := diffAt_x (hu.of_le (by norm_num)) t x
  have huxx := diffAt_x (contDiff_uncurry_partialX hu (by norm_num)) t x
  have hadd : partialX (materialDeriv1D u u) t x = partialX (partialT u) t x +
      (partialX u t x * partialX u t x + u t x * partialX (partialX u) t x) := by
    rw [partialX_apply, show (fun y ↦ materialDeriv1D u u t y) =
        fun y ↦ partialT u t y + u t y * partialX u t y from
      funext fun _ ↦ materialDeriv1D_apply ..]
    have hd : HasDerivAt (fun y ↦ partialT u t y + u t y * partialX u t y)
        (deriv (fun y ↦ partialT u t y) x + (deriv (fun y ↦ u t y) x * partialX u t x +
          u t x * deriv (fun y ↦ partialX u t y) x)) x :=
      hutx.hasDerivAt.add (hux.hasDerivAt.mul huxx.hasDerivAt)
    simpa [partialX_apply] using hd.deriv
  rw [hadd, partialX_partialT_eq_partialT_partialX hu t x, materialDeriv1D_apply]; ring

/-- Combined acceleration identity $h^2 \ddot{\tau} = h (\dot{u})_x$ for $C^2$ fields under
mass conservation. -/
theorem sq_mul_materialDeriv1D_sq_invDepth_eq_mul_partialX_materialDeriv1D {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hh_pos : ∀ s y, 0 < h s y)
    (hmass : ∀ s y, partialT h s y + partialX (fun r z ↦ h r z * u r z) s y = 0) (t x : ℝ) :
    (h t x) ^ 2 * materialDeriv1D u (materialDeriv1D u (invDepth h)) t x =
      h t x * partialX (materialDeriv1D u u) t x :=
  (sq_mul_materialDeriv1D_sq_invDepth hh hu hh_pos hmass t x).trans
    (mul_partialX_sq_add_mul_materialDeriv1D_partialX hu t x)

/-- Non-commutation identity $(\dot{u})_x - \dot{u}_x = (u_x)^2$ for $C^2$ velocity fields. -/
theorem partialX_materialDeriv1D_sub_materialDeriv1D_partialX {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    partialX (materialDeriv1D u u) t x - materialDeriv1D u (partialX u) t x =
      (partialX u t x) ^ 2 := by
  linarith [mul_partialX_sq_add_mul_materialDeriv1D_partialX (h := fun _ _ ↦ (1 : ℝ)) hu t x]

/-- Whenever $u_x \ne 0$, spatial and material differentiation do not commute:
$\dot{u}_x \ne (\dot{u})_x$. -/
theorem materialDeriv1D_partialX_ne_partialX_materialDeriv1D {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) {t x : ℝ} (hux : partialX u t x ≠ 0) :
    materialDeriv1D u (partialX u) t x ≠ partialX (materialDeriv1D u u) t x := fun heq ↦
  hux <| sq_eq_zero_iff.mp <| by
    linarith [partialX_materialDeriv1D_sub_materialDeriv1D_partialX hu t x]

private theorem contDiff_momentumFlux {g : ℝ} {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) := by
  have heq : Function.uncurry (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) =
      fun p : ℝ × ℝ ↦ Function.uncurry h p * (Function.uncurry u p) ^ 2 +
        g * (Function.uncurry h p) ^ 2 / 2 := by ext ⟨s, y⟩; simp
  exact heq ▸ (hh.mul (hu.pow 2)).add ((contDiff_const.mul (hh.pow 2)).div_const 2)

/-- Equivalent momentum equation $(h u)_t + (h u^2 + g h^2 / 2)_x = (\chi h^{-1} (\dot{u})_x)_x$
for $C^2$ fields under positive depth and mass conservation. -/
theorem simplifiedGGN_momentum_iff_explicit_pressure (g χ : ℝ) {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hh_pos : ∀ s y, 0 < h s y)
    (hmass : ∀ s y, partialT h s y + partialX (fun r z ↦ h r z * u r z) s y = 0) {t x : ℝ}
    (hP_diff : DifferentiableAt ℝ
      (fun y ↦ (χ / h t y) * partialX (materialDeriv1D u u) t y) x) :
    partialT (fun s y ↦ h s y * u s y) t x +
        partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
          χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) t x = 0 ↔
      partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x =
        partialX (fun s y ↦ (χ / h s y) * partialX (materialDeriv1D u u) s y) t x := by
  have hdisp (s y : ℝ) : χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y =
      (χ / h s y) * partialX (materialDeriv1D u u) s y := by
    have hacc := sq_mul_materialDeriv1D_sq_invDepth_eq_mul_partialX_materialDeriv1D
      hh hu hh_pos hmass s y
    have hne : h s y ≠ 0 := (hh_pos s y).ne'
    calc χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y
        = (χ / (h s y) ^ 2) *
            ((h s y) ^ 2 * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) := by
          field_simp
      _ = (χ / h s y) * partialX (materialDeriv1D u u) s y := by rw [hacc]; field_simp
  have hF_diff := diffAt_x
    (contDiff_momentumFlux (g := g) (hh.of_le (by norm_num)) (hu.of_le (by norm_num))) t x
  have hsplit : partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
      χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) t x =
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x -
        partialX (fun s y ↦ (χ / h s y) * partialX (materialDeriv1D u u) s y) t x := by
    rw [partialX_apply, partialX_apply, partialX_apply]
    have hfun : (fun y ↦ h t y * (u t y) ^ 2 + g * (h t y) ^ 2 / 2 -
        χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) t y) =
        fun y ↦ (h t y * (u t y) ^ 2 + g * (h t y) ^ 2 / 2) -
          ((χ / h t y) * partialX (materialDeriv1D u u) t y) := funext fun y ↦ by rw [hdisp t y]
    rw [hfun]; exact (hF_diff.hasDerivAt.sub hP_diff.hasDerivAt).deriv
  rw [hsplit]; constructor <;> intro heq <;> linarith

private theorem contDiff1_inv_h_mul_partialX_mat {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 3 (Function.uncurry h)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hh_pos : ∀ s y, 0 < h s y) :
    ContDiff ℝ 1 (Function.uncurry fun s y ↦ (h s y)⁻¹ * partialX (materialDeriv1D u u) s y) := by
  have hmat2 := contDiff_uncurry_materialDeriv1D (hu.of_le (by norm_num)) hu
    (m := 2) (by norm_num)
  have hpx1 := contDiff_uncurry_partialX hmat2 (m := 1) (by norm_num)
  have heq : Function.uncurry (fun s y ↦ (h s y)⁻¹ * partialX (materialDeriv1D u u) s y) =
      fun p : ℝ × ℝ ↦ (Function.uncurry h p)⁻¹ *
        Function.uncurry (partialX (materialDeriv1D u u)) p := by ext ⟨s, y⟩; simp
  exact heq ▸ ((hh.of_le (by norm_num)).inv fun ⟨s, y⟩ ↦ (hh_pos s y).ne').mul hpx1

private theorem differentiableAt_explicit_pressure (χ : ℝ) {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 3 (Function.uncurry h)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hh_pos : ∀ s y, 0 < h s y) (t x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ (χ / h t y) * partialX (materialDeriv1D u u) t y) x := by
  have hfun : (fun y ↦ (χ / h t y) * partialX (materialDeriv1D u u) t y) =
      fun y ↦ χ * ((h t y)⁻¹ * partialX (materialDeriv1D u u) t y) :=
    funext fun y ↦ by rw [div_eq_mul_inv, mul_assoc]
  exact hfun ▸ (diffAt_x (contDiff1_inv_h_mul_partialX_mat hh hu hh_pos) t x).const_mul χ

private theorem partialX_chi_div_h_eq_chi_mul {χ g : ℝ} {h u φ : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 3 (Function.uncurry h)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hh_pos : ∀ s y, 0 < h s y)
    (hphi_sub : (fun r z ↦ φ r z - g * partialX h r z) = materialDeriv1D u u) (t x : ℝ) :
    χ * partialX (fun s y ↦ (h s y)⁻¹ *
        partialX (fun r z ↦ φ r z - g * partialX h r z) s y) t x =
      partialX (fun s y ↦ (χ / h s y) * partialX (materialDeriv1D u u) s y) t x := by
  have hdiff := diffAt_x (contDiff1_inv_h_mul_partialX_mat hh hu hh_pos) t x
  rw [hphi_sub, partialX_apply, partialX_apply,
    show (fun y ↦ (χ / h t y) * partialX (materialDeriv1D u u) t y) =
      fun y ↦ χ * ((h t y)⁻¹ * partialX (materialDeriv1D u u) t y) from
      funext fun y ↦ by rw [div_eq_mul_inv, mul_assoc]]
  exact ((hdiff.hasDerivAt.const_mul χ).deriv).symm

/-- Source-algebraic equivalence
$h \phi = (h u)_t + (h u^2 + g h^2 / 2)_x \iff \phi - g h_x = \dot{u}$ under $h > 0$ and
mass conservation. -/
theorem mul_phi_eq_momentum_flux_iff (g : ℝ) {h u φ : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    {t x : ℝ} (hh_pos : 0 < h t x)
    (hmass : partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) :
    h t x * φ t x = partialT (fun s y ↦ h s y * u s y) t x +
        partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x ↔
      φ t x - g * partialX h t x = materialDeriv1D u u t x := by
  have hhx' : HasDerivAt (fun y ↦ h t y) (partialX h t x) x := by
    rw [partialX_apply]; exact (diffAt_x hh t x).hasDerivAt
  have hux' : HasDerivAt (fun y ↦ u t y) (partialX u t x) x := by
    rw [partialX_apply]; exact (diffAt_x hu t x).hasDerivAt
  have hpt : partialT (fun s y ↦ h s y * u s y) t x =
      partialT h t x * u t x + h t x * partialT u t x := by
    simp only [partialT_apply]
    exact ((diffAt_t hh t x).hasDerivAt.mul (diffAt_t hu t x).hasDerivAt).deriv
  have hhu : partialX (fun s y ↦ h s y * u s y) t x =
      partialX h t x * u t x + h t x * partialX u t x := by
    rw [partialX_apply]; exact (hhx'.mul hux').deriv
  have hpx : partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x =
      partialX (fun s y ↦ h s y * u s y) t x * u t x +
        (h t x * u t x) * partialX u t x + g * h t x * partialX h t x := by
    have hd_all : HasDerivAt (fun y ↦ (h t y * u t y) * u t y + g * (h t y * h t y) / 2)
        (((partialX h t x * u t x + h t x * partialX u t x) * u t x +
          (h t x * u t x) * partialX u t x) +
          g * (partialX h t x * h t x + h t x * partialX h t x) / 2) x :=
      ((hhx'.mul hux').mul hux').add (((hhx'.mul hhx').const_mul g).div_const 2)
    have hfun : (fun y ↦ h t y * (u t y) ^ 2 + g * (h t y) ^ 2 / 2) =
        fun y ↦ (h t y * u t y) * u t y + g * (h t y * h t y) / 2 := funext fun y ↦ by ring
    rw [partialX_apply, hfun, hd_all.deriv, hhu]; ring
  have hrhs : partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x =
      h t x * (materialDeriv1D u u t x + g * partialX h t x) := by
    rw [hpt, hpx, materialDeriv1D_apply]; linear_combination u t x * hmass
  rw [hrhs]
  exact ⟨fun heq ↦ by linarith [mul_left_cancel₀ hh_pos.ne' heq],
    fun hsub ↦ by rw [show φ t x = materialDeriv1D u u t x + g * partialX h t x by linarith]⟩

/-- Elliptic-hyperbolic formulation of the simplified geometrical Green-Naghdi system:
$h > 0$, $h \phi - \chi (h^{-1} (\phi - g h_x)_x)_x = 0$, $h_t + (h u)_x = 0$, and
$(h u)_t + (h u^2 + g h^2 / 2)_x = h \phi$. -/
def IsEllipticHyperbolicGGNSolution (g χ : ℝ) (h u φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, 0 < h t x) ∧
    (∀ t x, h t x * φ t x - χ * partialX (fun s y ↦ (h s y)⁻¹ *
      partialX (fun r z ↦ φ r z - g * partialX h r z) s y) t x = 0) ∧
    (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
    (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x = h t x * φ t x)

@[simp]
theorem isEllipticHyperbolicGGNSolution_iff (g χ : ℝ) (h u φ : ℝ → ℝ → ℝ) :
    IsEllipticHyperbolicGGNSolution g χ h u φ ↔
      (∀ t x, 0 < h t x) ∧
        (∀ t x, h t x * φ t x - χ * partialX (fun s y ↦ (h s y)⁻¹ *
          partialX (fun r z ↦ φ r z - g * partialX h r z) s y) t x = 0) ∧
        (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
        (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x =
          h t x * φ t x) := by rfl

/-- Every $C^3$ solution $(h, u)$ of the simplified GGN system yields an elliptic-hyperbolic
solution $(h, u, \phi)$ with $\phi = \dot{u} + g h_x$. -/
theorem isEllipticHyperbolicGGNSolution_of_isSimplifiedGGNSolution {g χ : ℝ}
    {h u : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 3 (Function.uncurry h))
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hsol : IsSimplifiedGGNSolution g χ h u) :
    IsEllipticHyperbolicGGNSolution g χ h u
      (fun t x ↦ materialDeriv1D u u t x + g * partialX h t x) := by
  rcases isSimplifiedGGNSolution_iff g χ h u |>.mp hsol with ⟨hh_pos, hmass, hmom⟩
  set φ : ℝ → ℝ → ℝ := fun t x ↦ materialDeriv1D u u t x + g * partialX h t x
  have hphi_sub : (fun r z ↦ φ r z - g * partialX h r z) = materialDeriv1D u u := by
    ext r z; simp [φ]
  have hmom_exp (t x : ℝ) := (simplifiedGGN_momentum_iff_explicit_pressure g χ
    (hh.of_le (by norm_num)) (hu.of_le (by norm_num)) hh_pos hmass
    (differentiableAt_explicit_pressure χ hh hu hh_pos t x)).mp (hmom t x)
  have hhyper (t x : ℝ) := ((mul_phi_eq_momentum_flux_iff (φ := φ) g (hh.of_le (by norm_num))
    (hu.of_le (by norm_num)) (hh_pos t x) (hmass t x)).mpr (by simp [φ])).symm
  refine isEllipticHyperbolicGGNSolution_iff g χ h u φ |>.mpr
    ⟨hh_pos, fun t x ↦ ?_, hmass, hhyper⟩
  rw [partialX_chi_div_h_eq_chi_mul hh hu hh_pos hphi_sub t x, ← hmom_exp t x,
    hhyper t x, sub_self]

/-- Conversely, every $C^3$ solution $(h, u, \phi)$ of the elliptic-hyperbolic system gives a
solution $(h, u)$ of the simplified GGN system. -/
theorem isSimplifiedGGNSolution_of_isEllipticHyperbolicGGNSolution {g χ : ℝ}
    {h u φ : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 3 (Function.uncurry h))
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hsol : IsEllipticHyperbolicGGNSolution g χ h u φ) :
    IsSimplifiedGGNSolution g χ h u := by
  rcases isEllipticHyperbolicGGNSolution_iff g χ h u φ |>.mp hsol with
    ⟨hh_pos, hellip, hmass, hhyper⟩
  have hphi_sub : (fun r z ↦ φ r z - g * partialX h r z) = materialDeriv1D u u :=
    funext₂ fun r z ↦ (mul_phi_eq_momentum_flux_iff g (hh.of_le (by norm_num))
      (hu.of_le (by norm_num)) (hh_pos r z) (hmass r z)).mp (hhyper r z).symm
  refine isSimplifiedGGNSolution_iff g χ h u |>.mpr ⟨hh_pos, hmass, fun t x ↦ ?_⟩
  refine (simplifiedGGN_momentum_iff_explicit_pressure g χ (hh.of_le (by norm_num))
    (hu.of_le (by norm_num)) hh_pos hmass
    (differentiableAt_explicit_pressure χ hh hu hh_pos t x)).mpr ?_
  rw [← partialX_chi_div_h_eq_chi_mul hh hu hh_pos hphi_sub t x, hhyper t x]
  linarith [hellip t x]

end PdeSplitting

/-! ### 2. Sobolev $H^1_0(\Omega)$ Variational Formulation and Proposition 3 -/

section VariationalFormulation

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Elliptic-hyperbolic bilinear variational integral
$\int_\Omega v h \phi + \chi \int_\Omega v_x h^{-1} \phi_x$ on $H^1_0(\Omega)$. -/
noncomputable def ehsVariationalIntegral (Omega : TopologicalSpace.Opens ℝ) (χ : ℝ)
    (h : ℝ → ℝ) (φ v : TauCeti.W1p0 volume Omega 2) : ℝ :=
  (∫ x in (Omega : Set ℝ), TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x * h x *
      TauCeti.W1p.value (φ : TauCeti.W1p volume Omega 2) x) +
  χ * (∫ x in (Omega : Set ℝ),
    TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x * (h x)⁻¹ *
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x)

theorem ehsVariationalIntegral_def (Omega : TopologicalSpace.Opens ℝ) (χ : ℝ) (h : ℝ → ℝ)
    (φ v : TauCeti.W1p0 volume Omega 2) :
    ehsVariationalIntegral Omega χ h φ v =
      (∫ x in (Omega : Set ℝ), TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x * h x *
          TauCeti.W1p.value (φ : TauCeti.W1p volume Omega 2) x) +
      χ * (∫ x in (Omega : Set ℝ),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x * (h x)⁻¹ *
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x) := by rfl

private theorem memLp_top_of_Icc {Omega : TopologicalSpace.Opens ℝ} {h : ℝ → ℝ}
    {h_min h_max : ℝ} (hh_min : 0 < h_min)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Icc h_min h_max) :
    MemLp h ⊤ (volume.restrict (Omega : Set ℝ)) := by
  refine memLp_top_of_bound hh_meas h_max ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [Real.norm_of_nonneg (hh_min.le.trans (hh_bounds x hx).1)]; exact (hh_bounds x hx).2

private theorem memLp_top_inv_of_lower {Omega : TopologicalSpace.Opens ℝ} {h : ℝ → ℝ}
    {h_min : ℝ} (hh_min : 0 < h_min)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_lower : ∀ x ∈ (Omega : Set ℝ), h_min ≤ h x) :
    MemLp (fun x ↦ (h x)⁻¹) ⊤ (volume.restrict (Omega : Set ℝ)) := by
  refine memLp_top_of_bound hh_meas.aemeasurable.inv.aestronglyMeasurable h_min⁻¹ ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hh_min.le.trans (hh_lower x hx)))]
  exact inv_anti₀ hh_min (hh_lower x hx)

private theorem integrable_l2_weight_l2 {Omega : TopologicalSpace.Opens ℝ} {w : ℝ → ℝ}
    (hw : MemLp w ⊤ (volume.restrict (Omega : Set ℝ)))
    (u v : Lp ℝ 2 (volume.restrict (Omega : Set ℝ))) :
    Integrable (fun x ↦ v x * w x * u x) (volume.restrict (Omega : Set ℝ)) := by
  have hmul : MemLp (fun x ↦ w x * u x) 2 (volume.restrict (Omega : Set ℝ)) :=
    hw.mul (Lp.memLp u)
  exact ((Lp.memLp v).integrable_mul hmul).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [mul_assoc])

private theorem integral_mul_norm_le_lp_norm_mul {Omega : TopologicalSpace.Opens ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Omega : Set ℝ))) :
    ∫ x in (Omega : Set ℝ), ‖f x‖ * ‖g x‖ ≤ ‖f‖ * ‖g‖ := by
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  have hfn : √(∫ x in (Omega : Set ℝ), ‖f x‖ ^ 2) = ‖f‖ := by
    rw [Lp.integral_norm_sq_eq_norm_sq f, Real.sqrt_sq (norm_nonneg f)]
  have hgn : √(∫ x in (Omega : Set ℝ), ‖g x‖ ^ 2) = ‖g‖ := by
    rw [Lp.integral_norm_sq_eq_norm_sq g, Real.sqrt_sq (norm_nonneg g)]
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hfn, hgn] using hholder

private noncomputable def weightedL2Bilin (Omega : TopologicalSpace.Opens ℝ) (w : ℝ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hw : MemLp w ⊤ (volume.restrict (Omega : Set ℝ)))
    (hw_bound : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ), ‖w x‖ ≤ M) :
    Lp ℝ 2 (volume.restrict (Omega : Set ℝ)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set ℝ)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ ∫ x in (Omega : Set ℝ), v x * w x * u x)
      (fun u₁ u₂ v ↦ by
        rw [← integral_add (integrable_l2_weight_l2 hw u₁ v) (integrable_l2_weight_l2 hw u₂ v)]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
        simp only [Pi.add_apply] at hx; rw [hx]; ring)
      (fun c u v ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring)
      (fun u v₁ v₂ ↦ by
        rw [← integral_add (integrable_l2_weight_l2 hw u v₁) (integrable_l2_weight_l2 hw u v₂)]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
        simp only [Pi.add_apply] at hx; rw [hx]; ring)
      (fun c u v ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c v] with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring))
    M fun u v ↦ by
      have hint := ((Lp.memLp v).norm.integrable_mul (Lp.memLp u).norm).const_mul M
      calc ‖∫ x in (Omega : Set ℝ), v x * w x * u x‖
          ≤ ∫ x in (Omega : Set ℝ), M * (‖v x‖ * ‖u x‖) :=
            (norm_integral_le_integral_norm _).trans <|
              integral_mono_ae (integrable_l2_weight_l2 hw u v).norm hint <| by
                filter_upwards [hw_bound] with x hx; rw [norm_mul, norm_mul]
                exact (show ‖v x‖ * ‖w x‖ * ‖u x‖ = ‖w x‖ * (‖v x‖ * ‖u x‖) by ring).trans_le
                  (mul_le_mul_of_nonneg_right hx (by positivity))
        _ = M * ∫ x in (Omega : Set ℝ), ‖v x‖ * ‖u x‖ := integral_const_mul _ _
        _ ≤ M * (‖v‖ * ‖u‖) := mul_le_mul_of_nonneg_left (integral_mul_norm_le_lp_norm_mul v u) hM
        _ = M * ‖u‖ * ‖v‖ := by ring

/-- Bounded bilinear form on $H^1_0(\Omega)$ associated with the elliptic-hyperbolic variational
problem $\int_\Omega v h \phi + \chi \int_\Omega v_x h^{-1} \phi_x$. -/
noncomputable def ehsBilinearForm (Omega : TopologicalSpace.Opens ℝ) (χ : ℝ)
    (h : ℝ → ℝ) {h_min h_max : ℝ} (hh_min : 0 < h_min) (hh_le : h_min ≤ h_max)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Icc h_min h_max) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
  let gradL : TauCeti.W1p0 volume Omega 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set ℝ)) :=
    TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL
  let w₁ := weightedL2Bilin Omega h (hh_min.le.trans hh_le)
    (memLp_top_of_Icc hh_min hh_meas hh_bounds) (by
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [Real.norm_of_nonneg (hh_min.le.trans (hh_bounds x hx).1)]; exact (hh_bounds x hx).2)
  let w₂ := weightedL2Bilin Omega (fun x ↦ (h x)⁻¹) (inv_nonneg.mpr hh_min.le)
    (memLp_top_inv_of_lower hh_min hh_meas (fun x hx ↦ (hh_bounds x hx).1)) (by
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hh_min.le.trans (hh_bounds x hx).1))]
      exact inv_anti₀ hh_min (hh_bounds x hx).1)
  let b₁ : TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
    w₁.bilinearComp TauCeti.W1p0.valueL TauCeti.W1p0.valueL
  let b₂ : TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
    w₂.bilinearComp gradL gradL
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun φ v ↦ b₁ φ v + χ * b₂ φ v)
      (fun φ₁ φ₂ v ↦ by simp only [map_add, add_apply]; ring)
      (fun c φ v ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
      (fun φ v₁ v₂ ↦ by simp only [map_add]; ring)
      (fun c φ v ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (h_max + |χ| * h_min⁻¹) fun φ v ↦ by
      have hw₁ : ‖w₁‖ ≤ h_max := LinearMap.mkContinuous₂_norm_le _ (hh_min.le.trans hh_le) _
      have hw₂ : ‖w₂‖ ≤ h_min⁻¹ := LinearMap.mkContinuous₂_norm_le _ (inv_nonneg.mpr hh_min.le) _
      have hb₁ : ‖b₁ φ v‖ ≤ h_max * ‖φ‖ * ‖v‖ := by
        calc ‖b₁ φ v‖ = ‖w₁ (TauCeti.W1p0.valueL φ) (TauCeti.W1p0.valueL v)‖ := rfl
          _ ≤ h_max * ‖TauCeti.W1p0.valueL φ‖ * ‖TauCeti.W1p0.valueL v‖ :=
            w₁.le_of_opNorm₂_le_of_le hw₁ le_rfl le_rfl
          _ ≤ h_max * ‖φ‖ * ‖v‖ := by
            simp only [TauCeti.W1p0.valueL_apply, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (TauCeti.W1p.norm_value_le _) (TauCeti.W1p.norm_value_le _)
                (norm_nonneg _) (norm_nonneg _)) (hh_min.le.trans hh_le)
      have hb₂ : ‖b₂ φ v‖ ≤ h_min⁻¹ * ‖φ‖ * ‖v‖ := by
        calc ‖b₂ φ v‖ = ‖w₂ (gradL φ) (gradL v)‖ := rfl
          _ ≤ h_min⁻¹ * ‖gradL φ‖ * ‖gradL v‖ := w₂.le_of_opNorm₂_le_of_le hw₂ le_rfl le_rfl
          _ ≤ h_min⁻¹ * ‖φ‖ * ‖v‖ := by
            simp only [gradL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
              TauCeti.W1p.gradientL_apply, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (TauCeti.W1p.norm_gradient_le _) (TauCeti.W1p.norm_gradient_le _)
                (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hh_min.le)
      calc ‖b₁ φ v + χ * b₂ φ v‖
          ≤ ‖b₁ φ v‖ + |χ| * ‖b₂ φ v‖ := by
            simpa only [norm_mul, Real.norm_eq_abs] using norm_add_le (b₁ φ v) (χ * b₂ φ v)
        _ ≤ (h_max + |χ| * h_min⁻¹) * ‖φ‖ * ‖v‖ := by
          linarith [mul_le_mul_of_nonneg_left hb₂ (abs_nonneg χ)]

@[simp]
theorem ehsBilinearForm_apply (Omega : TopologicalSpace.Opens ℝ) (χ : ℝ) (h : ℝ → ℝ)
    {h_min h_max : ℝ} (hh_min : 0 < h_min) (hh_le : h_min ≤ h_max)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Icc h_min h_max)
    (φ v : TauCeti.W1p0 volume Omega 2) :
    ehsBilinearForm Omega χ h hh_min hh_le hh_meas hh_bounds φ v =
      ehsVariationalIntegral Omega χ h φ v := by
  dsimp only [ehsBilinearForm, weightedL2Bilin]
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, TauCeti.W1p0.valueL_apply, TauCeti.W1p.gradientL_apply,
    ehsVariationalIntegral_def]
  rfl

/-- Bounded right-hand side functional
$v \mapsto \chi \int_\Omega v_x h^{-1} \delta_x$ on $H^1_0(\Omega)$. -/
noncomputable def ehsRhsFunctional (Omega : TopologicalSpace.Opens ℝ) (χ : ℝ) (h : ℝ → ℝ)
    {h_min : ℝ} (hh_min : 0 < h_min)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_lower : ∀ x ∈ (Omega : Set ℝ), h_min ≤ h x)
    (δ_x : Lp ℝ 2 (volume.restrict (Omega : Set ℝ))) :
    StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  let hm : MemLp (fun x ↦ (h x)⁻¹ * δ_x x) 2 (volume.restrict (Omega : Set ℝ)) :=
    (memLp_top_inv_of_lower hh_min hh_meas hh_lower).mul (Lp.memLp δ_x)
  let g : Lp ℝ 2 (volume.restrict (Omega : Set ℝ)) := hm.toLp (fun x ↦ (h x)⁻¹ * δ_x x)
  χ • ((innerSL ℝ g).comp (TauCeti.W1p.gradientL.comp
    (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL))

@[simp]
theorem ehsRhsFunctional_apply (Omega : TopologicalSpace.Opens ℝ) (χ : ℝ) (h : ℝ → ℝ)
    {h_min : ℝ} (hh_min : 0 < h_min)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_lower : ∀ x ∈ (Omega : Set ℝ), h_min ≤ h x)
    (δ_x : Lp ℝ 2 (volume.restrict (Omega : Set ℝ))) (v : TauCeti.W1p0 volume Omega 2) :
    ehsRhsFunctional Omega χ h hh_min hh_meas hh_lower δ_x v =
      χ * ∫ x in (Omega : Set ℝ),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x * (h x)⁻¹ * δ_x x := by
  dsimp only [ehsRhsFunctional]
  set hm : MemLp (fun x ↦ (h x)⁻¹ * δ_x x) 2 (volume.restrict (Omega : Set ℝ)) :=
    (memLp_top_inv_of_lower hh_min hh_meas hh_lower).mul (Lp.memLp δ_x)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1; rw [L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hm.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]; ring

private theorem weighted_sq_bounds {Omega : TopologicalSpace.Opens ℝ} {w : ℝ → ℝ} {a b : ℝ}
    (hw : MemLp w ⊤ (volume.restrict (Omega : Set ℝ)))
    (hab : ∀ x ∈ (Omega : Set ℝ), w x ∈ Icc a b) (f : Lp ℝ 2 (volume.restrict (Omega : Set ℝ)))
    (hf_sq : ∫ x in (Omega : Set ℝ), (f x) ^ 2 = ‖f‖ ^ 2) :
    a * ‖f‖ ^ 2 ≤ ∫ x in (Omega : Set ℝ), f x * w x * f x ∧
      ∫ x in (Omega : Set ℝ), f x * w x * f x ≤ b * ‖f‖ ^ 2 := by
  have hf_int := (Lp.memLp f).integrable_sq
  have hw_int := integrable_l2_weight_l2 hw f f
  have hmem : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ), x ∈ (Omega : Set ℝ) :=
    ae_restrict_mem Omega.isOpen.measurableSet
  refine ⟨?_, ?_⟩ <;> rw [← hf_sq, ← integral_const_mul]
  · refine integral_mono_ae (hf_int.const_mul a) hw_int ?_
    filter_upwards [hmem] with x hx
    exact (mul_le_mul_of_nonneg_right (hab x hx).1 (sq_nonneg _)).trans_eq (by ring)
  · refine integral_mono_ae hw_int (hf_int.const_mul b) ?_
    filter_upwards [hmem] with x hx
    exact (show f x * w x * f x = w x * (f x) ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right (hab x hx).2 (sq_nonneg _))

/-- $H^1_0(\Omega)$ norm equivalence bounds for the elliptic-hyperbolic bilinear form on closed
depth intervals $h(x) \in [h_{\min}, h_{\max}]$. -/
theorem ehsVariationalIntegral_norm_equiv_Icc (Omega : TopologicalSpace.Opens ℝ) {χ : ℝ}
    (hχ : 0 < χ) {h : ℝ → ℝ} {h_min h_max : ℝ} (hh_min : 0 < h_min) (hh_le : h_min ≤ h_max)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Icc h_min h_max)
    {C_min C_max : ℝ} (hC_min : C_min ≤ min 1 (h_min * h_max / χ))
    (hC_max : max 1 (h_min * h_max / χ) ≤ C_max) (φ : TauCeti.W1p0 volume Omega 2) :
    (χ * C_min / h_max) * ‖φ‖ ^ 2 ≤ ehsVariationalIntegral Omega χ h φ φ ∧
      ehsVariationalIntegral Omega χ h φ φ ≤ (χ * C_max / h_min) * ‖φ‖ ^ 2 := by
  have hh_max : 0 < h_max := hh_min.trans_le hh_le
  set u := (φ : TauCeti.W1p volume Omega 2)
  have hnorm_sq : ‖φ‖ ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hg_sq : ∫ x in (Omega : Set ℝ), (TauCeti.W1p.gradient u x) ^ 2 =
      ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  rcases weighted_sq_bounds (memLp_top_of_Icc hh_min hh_meas hh_bounds) hh_bounds
    (TauCeti.W1p.value u) (TauCeti.W1p.integral_value_sq_eq_norm_value_sq u) with
    ⟨hval_lo, hval_hi⟩
  rcases weighted_sq_bounds
    (memLp_top_inv_of_lower hh_min hh_meas fun x hx ↦ (hh_bounds x hx).1)
    (fun x hx ↦ ⟨inv_anti₀ (hh_min.trans_le (hh_bounds x hx).1) (hh_bounds x hx).2,
      inv_anti₀ hh_min (hh_bounds x hx).1⟩)
    (TauCeti.W1p.gradient u) hg_sq with ⟨hgrad_lo, hgrad_hi⟩
  have hχne : χ ≠ 0 := hχ.ne'
  have hcmin_1 : χ * C_min / h_max ≤ χ / h_max := by
    simpa using (show χ * C_min / h_max ≤ χ * 1 / h_max by
      gcongr; exact hC_min.trans (min_le_left _ _))
  have hcmin_2 : χ * C_min / h_max ≤ h_min := by
    have hle : C_min ≤ h_min * h_max / χ := hC_min.trans (min_le_right _ _)
    have hhne : h_max ≠ 0 := hh_max.ne'
    exact (show χ * C_min / h_max ≤ χ * (h_min * h_max / χ) / h_max by gcongr).trans_eq
      (by field_simp)
  have hcmax_1 : χ / h_min ≤ χ * C_max / h_min := by
    simpa using (show χ * 1 / h_min ≤ χ * C_max / h_min by
      gcongr; exact (le_max_left _ _).trans hC_max)
  have hcmax_2 : h_max ≤ χ * C_max / h_min := by
    have hle : h_min * h_max / χ ≤ C_max := (le_max_right _ _).trans hC_max
    have hhne : h_min ≠ 0 := hh_min.ne'
    exact (show χ * (h_min * h_max / χ) / h_min = h_max by field_simp).symm.trans_le (by gcongr)
  rw [ehsVariationalIntegral_def, hnorm_sq]
  refine ⟨?_, ?_⟩
  · calc (χ * C_min / h_max) * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2)
        ≤ h_min * ‖TauCeti.W1p.value u‖ ^ 2 + (χ / h_max) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hcmin_2 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hcmin_1 (sq_nonneg _))
      _ = h_min * ‖TauCeti.W1p.value u‖ ^ 2 + χ * (h_max⁻¹ * ‖TauCeti.W1p.gradient u‖ ^ 2) := by
        ring
      _ ≤ _ := add_le_add hval_lo (mul_le_mul_of_nonneg_left hgrad_lo hχ.le)
  · calc _ ≤ h_max * ‖TauCeti.W1p.value u‖ ^ 2 + χ * (h_min⁻¹ * ‖TauCeti.W1p.gradient u‖ ^ 2) :=
          add_le_add hval_hi (mul_le_mul_of_nonneg_left hgrad_hi hχ.le)
      _ = h_max * ‖TauCeti.W1p.value u‖ ^ 2 + (χ / h_min) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
        ring
      _ ≤ (χ * C_max / h_min) * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2) := by
        rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hcmax_2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hcmax_1 (sq_nonneg _))

/-- $H^1_0(\Omega)$ norm equivalence bounds under open depth bounds
$h(x) \in (h_{\min}, h_{\max})$. -/
theorem ehsVariationalIntegral_norm_equiv (Omega : TopologicalSpace.Opens ℝ) {χ : ℝ}
    (hχ : 0 < χ) {h : ℝ → ℝ} {h_min h_max : ℝ} (hh_min : 0 < h_min) (hh_lt : h_min < h_max)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Ioo h_min h_max)
    {C_min C_max : ℝ} (hC_min : C_min ≤ min 1 (h_min * h_max / χ))
    (hC_max : max 1 (h_min * h_max / χ) ≤ C_max) (φ : TauCeti.W1p0 volume Omega 2) :
    (χ * C_min / h_max) * ‖φ‖ ^ 2 ≤ ehsVariationalIntegral Omega χ h φ φ ∧
      ehsVariationalIntegral Omega χ h φ φ ≤ (χ * C_max / h_min) * ‖φ‖ ^ 2 :=
  ehsVariationalIntegral_norm_equiv_Icc Omega hχ hh_min hh_lt.le hh_meas
    (fun x hx ↦ Ioo_subset_Icc_self (hh_bounds x hx)) hC_min hC_max φ

/-- Uniform coercivity of `ehsBilinearForm` under $h(x) \in [h_{\min}, h_{\max}]$. -/
theorem isCoercive_ehsBilinearForm_of_Icc (Omega : TopologicalSpace.Opens ℝ) {χ : ℝ}
    (hχ : 0 < χ) {h : ℝ → ℝ} {h_min h_max : ℝ} (hh_min : 0 < h_min) (hh_le : h_min ≤ h_max)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Icc h_min h_max) :
    IsCoercive (ehsBilinearForm Omega χ h hh_min hh_le hh_meas hh_bounds) := by
  have hh_max : 0 < h_max := hh_min.trans_le hh_le
  set C_min := min (1 : ℝ) (h_min * h_max / χ)
  have hC_min_pos : 0 < C_min := lt_min zero_lt_one (by positivity)
  refine ⟨χ * C_min / h_max, by positivity, fun φ ↦ ?_⟩
  rw [ehsBilinearForm_apply]
  simpa [mul_assoc, sq] using (ehsVariationalIntegral_norm_equiv_Icc Omega hχ hh_min hh_le
    hh_meas hh_bounds (C_min := C_min) (C_max := max 1 (h_min * h_max / χ)) le_rfl le_rfl φ).1

/-- Uniform coercivity of the elliptic-hyperbolic bilinear form on $H^1_0(\Omega)$ for
uniformly bounded positive depths $h \in (h_{\min}, h_{\max})$ and $\chi > 0$. -/
theorem isCoercive_ehsBilinearForm (Omega : TopologicalSpace.Opens ℝ) {χ : ℝ}
    (hχ : 0 < χ) {h : ℝ → ℝ} {h_min h_max : ℝ} (hh_min : 0 < h_min) (hh_lt : h_min < h_max)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Ioo h_min h_max) :
    IsCoercive (ehsBilinearForm Omega χ h hh_min hh_lt.le hh_meas
      (fun x hx ↦ Ioo_subset_Icc_self (hh_bounds x hx))) :=
  isCoercive_ehsBilinearForm_of_Icc Omega hχ hh_min hh_lt.le hh_meas
    (fun x hx ↦ Ioo_subset_Icc_self (hh_bounds x hx))

/-- Lax-Milgram existence and uniqueness of weak solutions $\phi \in H^1_0(\Omega)$ to the
elliptic-hyperbolic variational equation under $h \in (h_{\min}, h_{\max})$ and $\chi > 0$. -/
theorem existsUnique_ehsVariationalSolution (Omega : TopologicalSpace.Opens ℝ) {χ : ℝ}
    (hχ : 0 < χ) {h : ℝ → ℝ} {h_min h_max : ℝ} (hh_min : 0 < h_min) (hh_lt : h_min < h_max)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)))
    (hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Ioo h_min h_max)
    (δ_x : Lp ℝ 2 (volume.restrict (Omega : Set ℝ))) :
    ∃! φ : TauCeti.W1p0 volume Omega 2, ∀ v : TauCeti.W1p0 volume Omega 2,
      ehsVariationalIntegral Omega χ h φ v =
        χ * ∫ x in (Omega : Set ℝ),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x * (h x)⁻¹ * δ_x x := by
  simpa [ehsBilinearForm_apply, ehsRhsFunctional_apply] using
    (isCoercive_ehsBilinearForm Omega hχ hh_min hh_lt hh_meas hh_bounds).existsUnique_forall_eq
      (ehsRhsFunctional Omega χ h hh_min hh_meas (fun x hx ↦ (hh_bounds x hx).1.le) δ_x)

/-- Counterexample refuting the printed bound
$C_{\max} \ge \max(1, h_{\min} h_{\max} / \chi)$ and
$C_{\max} \le \min(1, h_{\min} h_{\max} / \chi)$ whenever $h_{\min} h_{\max} \ne \chi$. -/
theorem prop3_printed_cmax_bound_counterexample {χ h_min h_max : ℝ}
    (hχ : 0 < χ) (hne : h_min * h_max ≠ χ) :
    ¬ ∃ C_max : ℝ, max 1 (h_min * h_max / χ) ≤ C_max ∧
      C_max ≤ min 1 (h_min * h_max / χ) := by
  rintro ⟨C_max, hlo, hhi⟩
  exact hne <| (div_eq_one_iff_eq hχ.ne').mp <| by
    linarith [(le_max_left _ _).trans hlo, (le_max_right _ _).trans hlo,
      hhi.trans (min_le_left _ _), hhi.trans (min_le_right _ _)]

/-- Concrete parameter witness $(h_{\min}, h_{\max}, \chi) = (1, 2, 1)$ showing the printed
double bound on $C_{\max}$ is unsatisfiable. -/
theorem prop3_printed_cmax_bound_counterexample_concrete :
    ¬ ∃ C_max : ℝ, max 1 ((1 : ℝ) * 2 / 1) ≤ C_max ∧
      C_max ≤ min 1 ((1 : ℝ) * 2 / 1) :=
  prop3_printed_cmax_bound_counterexample one_pos (by norm_num)

/-- Intended-domain non-vacuity on $\Omega = (0, 1)$ with non-constant smooth depth
$h(x) = 2 + x / 2$, $h_{\min} = 1$, $h_{\max} = 3$, and $\chi = 1$, exhibiting a nonzero function
$v \in H^1_0((0, 1))$ with strictly positive energy. -/
theorem ehsVariational_nonvacuity :
    let Omega : TopologicalSpace.Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let h : ℝ → ℝ := fun x ↦ 2 + x / 2
    (∀ x ∈ (Omega : Set ℝ), h x ∈ Ioo (1 : ℝ) 3) ∧
      AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)) ∧
      (∃ v : TauCeti.W1p0 volume Omega 2, v ≠ 0 ∧
        0 < ehsVariationalIntegral Omega 1 h v v) := by
  let Omega : TopologicalSpace.Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let h : ℝ → ℝ := fun x ↦ 2 + x / 2
  have hh_bounds : ∀ x ∈ (Omega : Set ℝ), h x ∈ Ioo (1 : ℝ) 3 := fun x hx ↦ by
    change x ∈ Ioo (0 : ℝ) 1 at hx; change 2 + x / 2 ∈ Ioo (1 : ℝ) 3
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Omega : Set ℝ)) :=
    (continuous_const.add (continuous_id.div_const 2)).aestronglyMeasurable
  obtain ⟨v, hv_ne⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Omega) (p := 2)
    ⟨1 / 2, by change (1 / 2 : ℝ) ∈ Ioo 0 1; norm_num⟩
  refine ⟨hh_bounds, hh_meas, v, fun hv0 ↦ hv_ne ?_, ?_⟩
  · rw [hv0]; change TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  · have hval_pos : 0 < ‖TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)‖ :=
      norm_pos_iff.mpr hv_ne
    have hsq : ‖v‖ ^ 2 = ‖TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖ ^ 2 :=
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (v : TauCeti.W1p volume Omega 2)
    have hnorm_sq_pos : 0 < ‖v‖ ^ 2 := by rw [hsq]; positivity
    exact (show 0 < ((1 : ℝ) * 1 / 3) * ‖v‖ ^ 2 by positivity).trans_le
      (ehsVariationalIntegral_norm_equiv Omega one_pos one_pos (by norm_num : (1 : ℝ) < 3)
        hh_meas hh_bounds (C_min := 1) (C_max := 3) (by norm_num) (by norm_num) v).1

end VariationalFormulation

/-! ### 3. Appendix C: Elliptic-Hyperbolic Time Stepping and Shallow-Water CFL -/

section TimeStepping

/-- Conservative state vector $U_{\mathrm{EH}} = (h, h u)^T$ of the elliptic-hyperbolic
approximation. -/
def ehConsState (h u : ℝ) : Fin 2 → ℝ := ![h, h * u]
theorem ehConsState_def (h u : ℝ) : ehConsState h u = ![h, h * u] := by rfl
@[simp] theorem ehConsState_zero (h u : ℝ) : ehConsState h u 0 = h := by rfl
@[simp] theorem ehConsState_one (h u : ℝ) : ehConsState h u 1 = h * u := by rfl

/-- For nonzero depth $h$, the conservative state $(h, h u)$ uniquely recovers $(h, u)$. -/
theorem ehConsState_injective_on_pos {h₁ u₁ h₂ u₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (heq : ehConsState h₁ u₁ = ehConsState h₂ u₂) : h₁ = h₂ ∧ u₁ = u₂ := by
  have h0 : h₁ = h₂ := congrFun heq 0
  exact ⟨h0, mul_left_cancel₀ hh₁ (h0 ▸ congrFun heq 1)⟩

/-- Hyperbolic spatial residual vector
$\Psi_{\mathrm{SW}} = ((h u)_x, (h u^2 + g h^2 / 2)_x - h \phi)^T$ (repaired from the printed
$-\phi$ term in `\eqref{eq:UEH1}` to match `\eqref{eq:HES}`). -/
noncomputable def ehHypResidual (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) : Fin 2 → ℝ :=
  ![partialX (fun s y ↦ h s y * u s y) t x,
    partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x - h t x * φ t x]

theorem ehHypResidual_def (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    ehHypResidual g h u φ t x =
      ![partialX (fun s y ↦ h s y * u s y) t x,
        partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x - h t x * φ t x] := by
  rfl

@[simp] theorem ehHypResidual_zero (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    ehHypResidual g h u φ t x 0 = partialX (fun s y ↦ h s y * u s y) t x := by rfl

@[simp] theorem ehHypResidual_one (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    ehHypResidual g h u φ t x 1 =
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x - h t x * φ t x := by rfl

/-- Every solution of `IsEllipticHyperbolicGGNSolution` satisfies the conservative hyperbolic
evolution law $\partial_t U_{\mathrm{EH}} + \Psi_{\mathrm{SW}} = 0$ componentwise. -/
theorem ehConservativeLaw_of_isEllipticHyperbolicGGNSolution {g χ : ℝ} {h u φ : ℝ → ℝ → ℝ}
    (hsol : IsEllipticHyperbolicGGNSolution g χ h u φ) (t x : ℝ) (j : Fin 2) :
    partialT (fun s y ↦ ehConsState (h s y) (u s y) j) t x + ehHypResidual g h u φ t x j = 0 := by
  rcases isEllipticHyperbolicGGNSolution_iff g χ h u φ |>.mp hsol with ⟨_, _, hmass, hmom⟩
  match j with
  | ⟨0, _⟩ => exact hmass t x
  | ⟨1, _⟩ =>
    change partialT (fun s y ↦ h s y * u s y) t x +
      (partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x - h t x * φ t x) = 0
    linarith [hmom t x]

/-- Printed hyperbolic spatial residual vector from Appendix C.1 (`\eqref{eq:UEH1}`),
$\Psi_{\mathrm{SW}}^{\mathrm{printed}} = ((h u)_x, (h u^2 + g h^2 / 2)_x - \phi)^T$, omitting
the factor $h$ multiplying $\phi$ present in `(hu)_t + (hu^2 + gh^2/2)_x = h\phi`. -/
noncomputable def printedEqUEH1Residual (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) : Fin 2 → ℝ :=
  ![partialX (fun s y ↦ h s y * u s y) t x,
    partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x - φ t x]

theorem printedEqUEH1Residual_def (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    printedEqUEH1Residual g h u φ t x =
      ![partialX (fun s y ↦ h s y * u s y) t x,
        partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x - φ t x] := by
  rfl

@[simp] theorem printedEqUEH1Residual_zero (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    printedEqUEH1Residual g h u φ t x 0 = partialX (fun s y ↦ h s y * u s y) t x := by rfl

@[simp] theorem printedEqUEH1Residual_one (g : ℝ) (h u φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    printedEqUEH1Residual g h u φ t x 1 =
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2) t x - φ t x := by rfl

/-- For any solution of `IsEllipticHyperbolicGGNSolution`, the printed `\eqref{eq:UEH1}` residual
fails $\partial_t U_{\mathrm{EH}} + \Psi_{\mathrm{SW}}^{\mathrm{printed}} = 0$ wherever
$h(t, x) \ne 1$ and $\phi(t, x) \ne 0$. -/
theorem printed_eqUEH1_counterexample_of_solution {g χ : ℝ} {h u φ : ℝ → ℝ → ℝ}
    (hsol : IsEllipticHyperbolicGGNSolution g χ h u φ) {t x : ℝ}
    (hh : h t x ≠ 1) (hφ : φ t x ≠ 0) :
    partialT (fun s y ↦ ehConsState (h s y) (u s y) 1) t x +
      printedEqUEH1Residual g h u φ t x 1 ≠ 0 := by
  have hlaw := ehConservativeLaw_of_isEllipticHyperbolicGGNSolution hsol t x 1
  simp only [ehHypResidual_one, printedEqUEH1Residual_one] at hlaw ⊢
  intro hzero
  have hmul : (h t x - 1) * φ t x = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hh (sub_eq_zero.mp h1)
  · exact hφ h2

/-- Concrete counterexample for the printed Appendix C.1 residual `\eqref{eq:UEH1}`: on $g = 1$,
$\chi = 1$, $h(t, x) = 2$, $u(t, x) = t e^{2x}$, $\phi(t, x) = e^{2x}$, positivity and the
elliptic PDE hold everywhere on $\mathbb{R}^2$, $\phi - g h_x = \dot{u}$ and
$\partial_t U_{\mathrm{EH}} + \mathrm{ehHypResidual} = 0$ hold everywhere on $\{0\} \times
\mathbb{R}$, yet the printed second component fails to vanish at every $(0, x)$. -/
theorem printed_eqUEH1_counterexample :
    let g : ℝ := 1
    let χ : ℝ := 1
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let u : ℝ → ℝ → ℝ := fun t x ↦ t * Real.exp (2 * x)
    let φ : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (2 * x)
    (∀ t x, 0 < h t x) ∧
      (∀ t x, h t x * φ t x - χ * partialX (fun s y ↦ (h s y)⁻¹ *
        partialX (fun r z ↦ φ r z - g * partialX h r z) s y) t x = 0) ∧
      (∀ x, φ 0 x - g * partialX h 0 x = materialDeriv1D u u 0 x) ∧
      (∀ x j, partialT (fun s y ↦ ehConsState (h s y) (u s y) j) 0 x +
        ehHypResidual g h u φ 0 x j = 0) ∧
      (∀ x, partialT (fun s y ↦ ehConsState (h s y) (u s y) 1) 0 x +
        printedEqUEH1Residual g h u φ 0 x 1 ≠ 0) := by
  dsimp only
  have hexp (z : ℝ) :
      HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) (2 * Real.exp (2 * z)) z := by
    have hmul : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have hcomp : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) (Real.exp (2 * z) * 2) z :=
      (Real.hasDerivAt_exp (2 * z)).comp z hmul
    simpa [mul_comm] using hcomp
  have hx_h (s y : ℝ) : partialX (fun _ _ : ℝ ↦ (2 : ℝ)) s y = 0 := by
    rw [partialX_apply, deriv_const]
  have hx_phi (s y : ℝ) :
      partialX (fun r z ↦ Real.exp (2 * z) - 1 * partialX (fun _ _ : ℝ ↦ (2 : ℝ)) r z) s y =
        2 * Real.exp (2 * y) := by
    rw [partialX_apply]
    simp only [hx_h, mul_zero, sub_zero]
    exact (hexp y).deriv
  have ht_2u (x : ℝ) :
      partialT (fun s y ↦ (2 : ℝ) * (s * Real.exp (2 * y))) 0 x = 2 * Real.exp (2 * x) := by
    rw [partialT_apply]
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * (s * Real.exp (2 * x)))
        (2 * (1 * Real.exp (2 * x))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (2 * x))).const_mul 2
    rw [hlin.deriv]
    simp
  refine ⟨fun _ _ ↦ by norm_num, fun t x ↦ ?_, fun x ↦ ?_, fun x j ↦ ?_, fun x ↦ ?_⟩
  · have hinner : (fun s y ↦ (2 : ℝ)⁻¹ *
        partialX (fun r z ↦ Real.exp (2 * z) - 1 * partialX (fun _ _ : ℝ ↦ (2 : ℝ)) r z) s y) =
        fun _ y ↦ Real.exp (2 * y) := by
      ext s y; rw [hx_phi]; ring
    rw [hinner, partialX_apply, (hexp x).deriv]; ring
  · rw [hx_h, mul_zero, sub_zero, materialDeriv1D_apply, partialT_apply]
    have hu0 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (2 * x)) (1 * Real.exp (2 * x)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (2 * x))
    rw [hu0.deriv]
    simp
  · match j with
    | ⟨0, _⟩ =>
      change partialT (fun _ _ : ℝ ↦ (2 : ℝ)) 0 x +
        partialX (fun s y ↦ 2 * (s * Real.exp (2 * y))) 0 x = 0
      simp [partialT_apply, partialX_apply, deriv_const]
    | ⟨1, _⟩ =>
      change partialT (fun s y ↦ 2 * (s * Real.exp (2 * y))) 0 x +
        (partialX (fun s y ↦ 2 * (s * Real.exp (2 * y)) ^ 2 + 1 * (2 : ℝ) ^ 2 / 2) 0 x -
          2 * Real.exp (2 * x)) = 0
      rw [ht_2u x, partialX_apply]
      simp [deriv_const]
  · change partialT (fun s y ↦ 2 * (s * Real.exp (2 * y))) 0 x +
      (partialX (fun s y ↦ 2 * (s * Real.exp (2 * y)) ^ 2 + 1 * (2 : ℝ) ^ 2 / 2) 0 x -
        Real.exp (2 * x)) ≠ 0
    rw [ht_2u x, partialX_apply]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      one_mul, zero_add, deriv_const, zero_sub]
    linarith [Real.exp_pos (2 * x)]

/-- Explicit multistage update
$U_{\mathrm{EH}}^{k+1} = \sum_\ell \alpha_\ell U_{\mathrm{EH}}^{k+1-\ell}
  - \Delta t \sum_\ell \beta_\ell \Psi_{\mathrm{SW}}^{k+1-\ell}$. -/
def ehMultistageUpdate {s : ℕ} (α β : Fin s → ℝ) (Δt : ℝ)
    (U Ψ : Fin s → Fin 2 → ℝ) : Fin 2 → ℝ :=
  (∑ l : Fin s, α l • U l) - Δt • (∑ l : Fin s, β l • Ψ l)

theorem ehMultistageUpdate_def {s : ℕ} (α β : Fin s → ℝ) (Δt : ℝ)
    (U Ψ : Fin s → Fin 2 → ℝ) :
    ehMultistageUpdate α β Δt U Ψ =
      (∑ l : Fin s, α l • U l) - Δt • (∑ l : Fin s, β l • Ψ l) := by rfl

@[simp] theorem ehMultistageUpdate_apply {s : ℕ} (α β : Fin s → ℝ) (Δt : ℝ)
    (U Ψ : Fin s → Fin 2 → ℝ) (j : Fin 2) :
    ehMultistageUpdate α β Δt U Ψ j =
      (∑ l : Fin s, α l * U l j) - Δt * (∑ l : Fin s, β l * Ψ l j) := by
  simp [ehMultistageUpdate_def, Finset.sum_apply, smul_eq_mul]

/-- Consistency of the multistage update: if $\sum_\ell \alpha_\ell = 1$, all stage states equal
$U_0$, and all stage residuals $\Psi_{\mathrm{SW}}$ vanish, then the update preserves $U_0$. -/
theorem ehMultistageUpdate_steady_state {s : ℕ} (α β : Fin s → ℝ) (Δt : ℝ)
    (U Ψ : Fin s → Fin 2 → ℝ) (U₀ : Fin 2 → ℝ) (hα : ∑ l : Fin s, α l = 1)
    (hU : ∀ l : Fin s, U l = U₀) (hΨ : ∀ l : Fin s, Ψ l = 0) :
    ehMultistageUpdate α β Δt U Ψ = U₀ := by
  simp only [ehMultistageUpdate_def, hU, ← Finset.sum_smul, hα, one_smul, hΨ, smul_zero,
    Finset.sum_const_zero, sub_zero]

/-- Maximum shallow-water characteristic wave speed $\max_i (|u_i| + \sqrt{g h_i})$ over a
nonempty finite spatial mesh. -/
noncomputable def ehShallowWaterMaxWaveSpeed {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ℝ) (u h : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i| + Real.sqrt (g * h i)

theorem ehShallowWaterMaxWaveSpeed_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ℝ) (u h : ι → ℝ) :
    ehShallowWaterMaxWaveSpeed g u h =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i| + Real.sqrt (g * h i) := by rfl

/-- Each cell's shallow-water characteristic wave speed $|u_i| + \sqrt{g h_i}$ is bounded by
`ehShallowWaterMaxWaveSpeed g u h`. -/
theorem le_ehShallowWaterMaxWaveSpeed {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ℝ) (u h : ι → ℝ) (i : ι) :
    |u i| + Real.sqrt (g * h i) ≤ ehShallowWaterMaxWaveSpeed g u h :=
  Finset.le_sup' (fun j ↦ |u j| + Real.sqrt (g * h j)) (Finset.mem_univ i)

/-- Positivity of the shallow-water maximum wave speed whenever $g > 0$ and all cell depths
$h_i > 0$. -/
theorem ehShallowWaterMaxWaveSpeed_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ℝ} (hg : 0 < g) (u : ι → ℝ) {h : ι → ℝ} (hh : ∀ i, 0 < h i) :
    0 < ehShallowWaterMaxWaveSpeed g u h := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (add_pos_of_nonneg_of_pos (abs_nonneg _)
    (Real.sqrt_pos.mpr (mul_pos hg (hh i₀)))).trans_le (le_ehShallowWaterMaxWaveSpeed g u h i₀)

/-- Shallow-water CFL time step $\Delta t = \nu \Delta x / \mathrm{maxWaveSpeed}$. -/
noncomputable def ehCflTimeStep (ν Δx maxWaveSpeed : ℝ) : ℝ := ν * Δx / maxWaveSpeed

theorem ehCflTimeStep_def (ν Δx maxWaveSpeed : ℝ) :
    ehCflTimeStep ν Δx maxWaveSpeed = ν * Δx / maxWaveSpeed := by rfl

/-- Positivity of `ehCflTimeStep` for positive Courant number, mesh width, and wave speed. -/
theorem ehCflTimeStep_pos {ν Δx maxWaveSpeed : ℝ}
    (hν : 0 < ν) (hΔx : 0 < Δx) (hmax : 0 < maxWaveSpeed) :
    0 < ehCflTimeStep ν Δx maxWaveSpeed :=
  div_pos (mul_pos hν hΔx) hmax

/-- Positivity of the shallow-water CFL time step
$\Delta t = \nu \Delta x / \max_i (|u_i| + \sqrt{g h_i})$ under $\nu > 0$, $\Delta x > 0$,
$g > 0$, and $h_i > 0$. -/
theorem ehCflTimeStep_shallowWater_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν Δx g : ℝ} (hν : 0 < ν) (hΔx : 0 < Δx) (hg : 0 < g)
    (u : ι → ℝ) {h : ι → ℝ} (hh : ∀ i, 0 < h i) :
    0 < ehCflTimeStep ν Δx (ehShallowWaterMaxWaveSpeed g u h) :=
  ehCflTimeStep_pos hν hΔx (ehShallowWaterMaxWaveSpeed_pos hg u hh)

/-- Cellwise CFL bound $\Delta t (|u_i| + \sqrt{g h_i}) \le \nu \Delta x$. -/
theorem ehCflTimeStep_mul_waveSpeed_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν Δx g : ℝ} (hν : 0 ≤ ν) (hΔx : 0 ≤ Δx) (hg : 0 < g)
    (u : ι → ℝ) {h : ι → ℝ} (hh : ∀ i, 0 < h i) (i : ι) :
    ehCflTimeStep ν Δx (ehShallowWaterMaxWaveSpeed g u h) *
        (|u i| + Real.sqrt (g * h i)) ≤ ν * Δx := by
  have hmax : 0 < ehShallowWaterMaxWaveSpeed g u h := ehShallowWaterMaxWaveSpeed_pos hg u hh
  calc ehCflTimeStep ν Δx (ehShallowWaterMaxWaveSpeed g u h) * (|u i| + Real.sqrt (g * h i))
      ≤ ehCflTimeStep ν Δx (ehShallowWaterMaxWaveSpeed g u h) *
          ehShallowWaterMaxWaveSpeed g u h :=
        mul_le_mul_of_nonneg_left (le_ehShallowWaterMaxWaveSpeed g u h i)
          (div_nonneg (mul_nonneg hν hΔx) hmax.le)
    _ = ν * Δx := by rw [ehCflTimeStep_def, div_mul_cancel₀ _ hmax.ne']

end TimeStepping

end Papers.arxiv_2408_08625
