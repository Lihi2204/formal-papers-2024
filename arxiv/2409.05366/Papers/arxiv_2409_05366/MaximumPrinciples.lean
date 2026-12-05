module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Asymptotic and parabolic maximum principles

This module formalizes the parabolic maximum principles used in the method of moving planes in
elliptic geometry: the asymptotic narrow region principle on radial annuli, the strong parabolic
maximum principle (both on a finite time slab and on a semi-infinite ray), and the parabolic
Hopf boundary-point lemma, all proved under standard Lean axioms (`arXiv:2409.05366v1`) without
sign assumptions on the zeroth-order coefficient.

## Main declarations

* `Papers.arxiv_2409_05366.narrowAnnulusBarrier`: the radial sine barrier on a narrow spherical
  annulus, with positivity (`narrowAnnulusBarrier_pos`) and strict Laplacian quotient bound
  (`laplacian_narrowAnnulusBarrier_div_lt`).
* `Papers.arxiv_2409_05366.narrowWidthThreshold`: the explicit width threshold determined
  solely by an upper bound on the zeroth-order coefficient.
* `Papers.arxiv_2409_05366.liminf_nonneg_of_narrow_annulus`: the asymptotic narrow region
  principle, yielding both a uniform eventual lower bound and pointwise nonnegative `liminf`.
* `Papers.arxiv_2409_05366.eq_zero_on_of_parabolic_subsolution_min_slab` and
  `Papers.arxiv_2409_05366.eq_zero_on_of_parabolic_subsolution_min_ray`: the strong parabolic
  maximum principle on finite slabs and semi-infinite rays for bounded zeroth-order coefficients.
* `Papers.arxiv_2409_05366.derivWithin_neg_of_parabolic_subsolution_boundary_min` and
  `Papers.arxiv_2409_05366.derivWithin_neg_of_parabolic_subsolution_boundary_min_Icc_zero`:
  the parabolic Hopf lemma for boundary minima with an interior space-time sphere.

## Source correspondence

* `liminf_nonneg_of_narrow_annulus`: `\label{asymptotic_narrow_region_principle}` in
  `arXiv:2409.05366v1`.
* `eq_zero_on_of_parabolic_subsolution_min_slab` and
  `eq_zero_on_of_parabolic_subsolution_min_ray`: `\label{strong_parabolic_maximum_principle}` in
  `arXiv:2409.05366v1`.
* `derivWithin_neg_of_parabolic_subsolution_boundary_min` and
  `derivWithin_neg_of_parabolic_subsolution_boundary_min_Icc_zero`:
  `\label{parabolic_hopf_lemma}` in `arXiv:2409.05366v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Private analytic helpers -/

/-- A function differentiable at the right endpoint `t₀` of an interval `(t₁, t₀]` where it
attains a minimum has nonpositive derivative at `t₀`. -/
private lemma deriv_nonpos_of_min_on_Ioc {h : ℝ → ℝ} {t₁ t₀ : ℝ} (ht₁ : t₁ < t₀)
    (hd : DifferentiableAt ℝ h t₀) (hmin : ∀ t ∈ Ioc t₁ t₀, h t₀ ≤ h t) :
    deriv h t₀ ≤ 0 := by
  have hloc : IsLocalMinOn h (Iic t₀) t₀ :=
    Filter.mem_of_superset (Ioc_mem_nhdsLE ht₁) fun t ht ↦ hmin t ht
  exact hloc.hasDerivWithinAt_Iic_nonpos hd.hasDerivAt.hasDerivWithinAt

/-- Multiplying a lower semicontinuous function by a strictly positive continuous function
preserves lower semicontinuity on a set. -/
private lemma lowerSemicontinuousOn_pos_mul {α : Type*} [TopologicalSpace α] {s : Set α}
    {g f : α → ℝ} (hg : ContinuousOn g s) (hg_pos : ∀ x ∈ s, 0 < g x)
    (hf : LowerSemicontinuousOn f s) :
    LowerSemicontinuousOn (fun x ↦ g x * f x) s := by
  intro a ha y hy
  have hga : 0 < g a := hg_pos a ha
  set m : ℝ := (y / g a + f a) / 2
  have hya : y / g a < f a := (div_lt_iff₀ hga).2 (by linarith)
  have hm_lt : m < f a := by simp only [m]; linarith
  have hy_lt : y < g a * m := by
    have h1 : y / g a < m := by simp only [m]; linarith
    have h2 := (div_lt_iff₀ hga).1 h1
    linarith
  have hf_ev : ∀ᶠ x in 𝓝[s] a, m < f x := hf a ha m hm_lt
  have hg_ev : ∀ᶠ x in 𝓝[s] a, 0 < g x := (hg a ha).eventually (Ioi_mem_nhds hga)
  have hgm_ev : ∀ᶠ x in 𝓝[s] a, y < g x * m :=
    ((hg a ha).mul continuousWithinAt_const).eventually (Ioi_mem_nhds hy_lt)
  filter_upwards [hf_ev, hg_ev, hgm_ev] with x hfx hgx hgmx
  exact hgmx.trans (mul_lt_mul_of_pos_left hfx hgx)

/-- The shifted Gaussian `z ↦ exp (-α ‖z - y‖²)` is `C²` everywhere. -/
private lemma contDiff_exp_neg_mul_norm_sq_sub {N : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-α * ‖z - y‖ ^ 2)) := by
  have h1 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul h1)

/-- The Laplacian of `z ↦ exp (-α ‖z - y‖²)` at `x` is
`(4 α² ‖x - y‖² - 2 N α) exp (-α ‖x - y‖²)`. -/
private lemma laplacian_exp_neg_mul_norm_sq_sub {N : ℕ} (α : ℝ)
    (y x : EuclideanSpace ℝ (Fin N)) :
    Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-α * ‖z - y‖ ^ 2)) x =
      (4 * α ^ 2 * ‖x - y‖ ^ 2 - 2 * (N : ℝ) * α) * Real.exp (-α * ‖x - y‖ ^ 2) := by
  let ρ : ℝ → ℝ := fun r ↦ Real.exp (-α * r)
  have hρ : ContDiff ℝ 2 ρ :=
    (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hρ1 : deriv ρ = fun r ↦ -α * Real.exp (-α * r) := by
    funext r
    have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) r := by
      simpa using (hasDerivAt_id r).const_mul (-α)
    have hd : HasDerivAt ρ (Real.exp (-α * r) * (-α)) r :=
      (Real.hasDerivAt_exp (-α * r)).comp r hlin
    rw [hd.deriv]; ring
  have hρ2 : deriv (deriv ρ) = fun r ↦ α ^ 2 * Real.exp (-α * r) := by
    rw [hρ1]
    funext r
    have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) r := by
      simpa using (hasDerivAt_id r).const_mul (-α)
    have hd : HasDerivAt (fun s ↦ -α * Real.exp (-α * s))
        (-α * (Real.exp (-α * r) * (-α))) r :=
      ((Real.hasDerivAt_exp (-α * r)).comp r hlin).const_mul (-α)
    rw [hd.deriv]; ring
  have htrans :
      Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-α * ‖z - y‖ ^ 2)) x =
        Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ ρ (‖z‖ ^ 2)) (x - y) := by
    have h := congrFun (TauCeti.laplacian_comp_add_right
      (fun z : EuclideanSpace ℝ (Fin N) ↦ ρ (‖z‖ ^ 2)) (-y)) x
    simpa [ρ, sub_eq_add_neg] using h
  rw [htrans, hρ.laplacian_comp_norm_sq (x - y), hρ2, hρ1, finrank_euclideanSpace_fin]
  ring

/-- The Laplacian of `z ↦ A * (exp (-α ‖z - y‖²) - c)` at `x`. -/
private lemma laplacian_mul_exp_sub_const {N : ℕ} (A α c : ℝ)
    (y x : EuclideanSpace ℝ (Fin N)) :
    Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ A * (Real.exp (-α * ‖z - y‖ ^ 2) - c)) x =
      A * (4 * α ^ 2 * ‖x - y‖ ^ 2 - 2 * (N : ℝ) * α) * Real.exp (-α * ‖x - y‖ ^ 2) := by
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2)
  let h : EuclideanSpace ℝ (Fin N) → ℝ := g - fun _ ↦ c
  have hg : ContDiffAt ℝ 2 g x := (contDiff_exp_neg_mul_norm_sq_sub α y).contDiffAt
  have hh : ContDiffAt ℝ 2 h x := hg.sub contDiffAt_const
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ A * (Real.exp (-α * ‖z - y‖ ^ 2) - c)) =
      A • h := by
    funext z; simp [h, g, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hfun, laplacian_smul A hh, hg.laplacian_sub contDiffAt_const, laplacian_const,
    Pi.zero_apply, sub_zero, laplacian_exp_neg_mul_norm_sq_sub, smul_eq_mul]
  ring

/-! ### Part 1: Asymptotic narrow region principle -/

/-- Radial sine barrier on the spherical annulus `R₀ < ‖x - e₀‖ < R₀ + δ`:
`x ↦ sin ((‖x - e₀‖ - R₀) / δ + π / 2)`. -/
def narrowAnnulusBarrier {N : ℕ} (e₀ : EuclideanSpace ℝ (Fin N)) (R₀ δ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sin ((‖x - e₀‖ - R₀) / δ + Real.pi / 2)

/-- Definitional unfolding lemma for `narrowAnnulusBarrier`. -/
@[simp]
theorem narrowAnnulusBarrier_def {N : ℕ} (e₀ : EuclideanSpace ℝ (Fin N)) (R₀ δ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    narrowAnnulusBarrier e₀ R₀ δ x = Real.sin ((‖x - e₀‖ - R₀) / δ + Real.pi / 2) := by
  rfl

/-- On the closed annulus `R₀ ≤ ‖x - e₀‖ ≤ R₀ + δ`, the radial sine barrier is bounded below by
`cos 1 > 0`. -/
theorem narrowAnnulusBarrier_pos {N : ℕ} {e₀ : EuclideanSpace ℝ (Fin N)} {R₀ δ : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hδ : 0 < δ) (hlo : R₀ ≤ ‖x - e₀‖)
    (hhi : ‖x - e₀‖ ≤ R₀ + δ) :
    0 < Real.cos 1 ∧ Real.cos 1 ≤ narrowAnnulusBarrier e₀ R₀ δ x := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hcos1 : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨hcos1, ?_⟩
  rw [narrowAnnulusBarrier_def, Real.sin_add_pi_div_two]
  set θ : ℝ := (‖x - e₀‖ - R₀) / δ
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hlo) hδ.le
  have hθ1 : θ ≤ 1 := (div_le_one hδ).2 (by linarith)
  exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith⟩ ⟨by norm_num, by linarith⟩ hθ1

/-- On the open annulus `R₀ < ‖x - e₀‖ < R₀ + δ` in dimension `N ≥ 2` with `R₀ > 0`, the radial
sine barrier is `C²` and satisfies `Δ φ / φ < -1 / δ²`. -/
theorem laplacian_narrowAnnulusBarrier_div_lt {N : ℕ} (hN : 2 ≤ N)
    {e₀ : EuclideanSpace ℝ (Fin N)} {R₀ δ : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hR₀ : 0 < R₀) (hδ : 0 < δ) (hlo : R₀ < ‖x - e₀‖) (hhi : ‖x - e₀‖ < R₀ + δ) :
    ContDiffAt ℝ 2 (narrowAnnulusBarrier e₀ R₀ δ) x ∧
      Δ (narrowAnnulusBarrier e₀ R₀ δ) x / narrowAnnulusBarrier e₀ R₀ δ x < -(1 / δ ^ 2) := by
  have hne : x - e₀ ≠ 0 := norm_pos_iff.1 (hR₀.trans hlo)
  have hnorm_pos : 0 < ‖x - e₀‖ := hR₀.trans hlo
  let F : ℝ → ℝ := fun r ↦ Real.cos ((r - R₀) / δ)
  have hFeq : narrowAnnulusBarrier e₀ R₀ δ = fun y ↦ F ‖y - e₀‖ := by
    funext y
    simp only [narrowAnnulusBarrier_def, F, Real.sin_add_pi_div_two]
  have hF_cd : ContDiff ℝ 2 F :=
    (Real.contDiff_cos.of_le le_top).comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hcd : ContDiffAt ℝ 2 (narrowAnnulusBarrier e₀ R₀ δ) x := by
    rw [hFeq]
    exact hF_cd.contDiffAt.comp x ((contDiffAt_norm ℝ hne).comp x (by fun_prop))
  refine ⟨hcd, ?_⟩
  have hF1 : deriv F = fun r ↦ -(1 / δ) * Real.sin ((r - R₀) / δ) := by
    funext r
    have harg : HasDerivAt (fun s ↦ (s - R₀) / δ) (1 / δ) r := by
      simpa using ((hasDerivAt_id r).sub_const R₀).div_const δ
    have hd : HasDerivAt F (-Real.sin ((r - R₀) / δ) * (1 / δ)) r :=
      (Real.hasDerivAt_cos _).comp r harg
    rw [hd.deriv]; ring
  have hF2 : deriv (deriv F) = fun r ↦ -(1 / δ ^ 2) * Real.cos ((r - R₀) / δ) := by
    rw [hF1]
    funext r
    have harg : HasDerivAt (fun s ↦ (s - R₀) / δ) (1 / δ) r := by
      simpa using ((hasDerivAt_id r).sub_const R₀).div_const δ
    have hd : HasDerivAt (fun s ↦ -(1 / δ) * Real.sin ((s - R₀) / δ))
        (-(1 / δ) * (Real.cos ((r - R₀) / δ) * (1 / δ))) r :=
      ((Real.hasDerivAt_sin _).comp r harg).const_mul (-(1 / δ))
    rw [hd.deriv]; ring
  have htrans : Δ (narrowAnnulusBarrier e₀ R₀ δ) x =
      Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ F ‖z‖) (x - e₀) := by
    rw [hFeq]
    have h := congrFun (TauCeti.laplacian_comp_add_right
      (fun z : EuclideanSpace ℝ (Fin N) ↦ F ‖z‖) (-e₀)) x
    simpa [sub_eq_add_neg] using h
  have hlap : Δ (narrowAnnulusBarrier e₀ R₀ δ) x =
      -(1 / δ ^ 2) * narrowAnnulusBarrier e₀ R₀ δ x -
        ((N : ℝ) - 1) * Real.sin ((‖x - e₀‖ - R₀) / δ) / (δ * ‖x - e₀‖) := by
    rw [htrans, hF_cd.contDiffAt.laplacian_comp_norm hne, hF2, hF1,
      finrank_euclideanSpace_fin, narrowAnnulusBarrier_def, Real.sin_add_pi_div_two]
    ring
  have hθ_pos : 0 < (‖x - e₀‖ - R₀) / δ := div_pos (sub_pos.2 hlo) hδ
  have hθ_lt : (‖x - e₀‖ - R₀) / δ < Real.pi := by
    have h1 : (‖x - e₀‖ - R₀) / δ < 1 := (div_lt_one hδ).2 (by linarith)
    linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin ((‖x - e₀‖ - R₀) / δ) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcurv_pos : 0 < ((N : ℝ) - 1) * Real.sin ((‖x - e₀‖ - R₀) / δ) / (δ * ‖x - e₀‖) := by
    positivity
  have hφ_pos : 0 < narrowAnnulusBarrier e₀ R₀ δ x := by
    obtain ⟨hc1, hle⟩ := narrowAnnulusBarrier_pos hδ hlo.le hhi.le
    exact hc1.trans_le hle
  rw [div_lt_iff₀ hφ_pos]
  linarith

/-- Uniform narrow-region width threshold determined solely by an upper bound `C_upper` on the
zeroth-order coefficient. -/
def narrowWidthThreshold (C_upper : ℝ) : ℝ :=
  1 / Real.sqrt (2 * max 0 C_upper + 2)

/-- Definitional unfolding lemma for `narrowWidthThreshold`. -/
@[simp]
theorem narrowWidthThreshold_def (C_upper : ℝ) :
    narrowWidthThreshold C_upper = 1 / Real.sqrt (2 * max 0 C_upper + 2) := by
  rfl

/-- The narrow-region width threshold is strictly positive for every real upper bound. -/
theorem narrowWidthThreshold_pos (C_upper : ℝ) : 0 < narrowWidthThreshold C_upper := by
  rw [narrowWidthThreshold_def]
  have h : 0 < 2 * max 0 C_upper + 2 := by positivity
  exact div_pos one_pos (Real.sqrt_pos.2 h)

/-- **Asymptotic narrow region principle.** Let `Ω ⊂ ℝᴺ` (`N ≥ 2`) be an open set contained in
an annulus `R₀ < ‖x - e₀‖ < R₀ + δ` with `0 < δ < narrowWidthThreshold C_upper`. If `z` is
bounded on `Ω × [tBar, ∞)`, lower semicontinuous on `closure Ω × [tBar, ∞)`, `C²` in space and
differentiable in time on `Ω × (tBar, ∞)`, nonnegative on `frontier Ω × [tBar, ∞)`, and
satisfies `∂ₜz - Δz ≥ c z` with `c ≤ C_upper`, then `z` satisfies a uniform eventual lower
bound and has nonnegative `liminf` at every point of `Ω`. -/
theorem liminf_nonneg_of_narrow_annulus {N : ℕ} (hN : 2 ≤ N) (C_upper : ℝ)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 (narrowWidthThreshold C_upper))
    (e₀ : EuclideanSpace ℝ (Fin N)) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    (hΩ_ann : ∀ x ∈ Ω, R₀ < ‖x - e₀‖ ∧ ‖x - e₀‖ < R₀ + δ)
    (tBar : ℝ) {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_bdd : ∃ B : ℝ, ∀ x ∈ Ω, ∀ t ≥ tBar, |z x t| ≤ B)
    (hz_lsc : LowerSemicontinuousOn (Function.uncurry z) (closure Ω ×ˢ Ici tBar))
    (hz_x : ∀ x ∈ Ω, ∀ t > tBar, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ Ω, ∀ t > tBar, DifferentiableAt ℝ (z x) t)
    (hc_bdd : ∀ x ∈ Ω, ∀ t > tBar, c x t ≤ C_upper)
    (hpde : ∀ x ∈ Ω, ∀ t > tBar, deriv (z x) t - Δ (fun y ↦ z y t) x ≥ c x t * z x t)
    (hbdry : ∀ x ∈ frontier Ω, ∀ t ≥ tBar, 0 ≤ z x t) :
    (∀ ε > 0, ∃ T ≥ tBar, ∀ x ∈ Ω, ∀ t ≥ T, -ε ≤ z x t) ∧
      (∀ x ∈ Ω, IsBoundedUnder (· ≥ ·) atTop (z x) ∧
        IsCoboundedUnder (· ≥ ·) atTop (z x) ∧
        0 ≤ liminf (z x) atTop) := by
  obtain ⟨B₀, hB₀⟩ := hz_bdd
  set B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
  have hz_abs : ∀ x ∈ Ω, ∀ t ≥ tBar, |z x t| ≤ B :=
    fun x hx t ht ↦ (hB₀ x hx t ht).trans (le_max_left B₀ 0)
  have hδ_pos : 0 < δ := hδ.1
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := narrowAnnulusBarrier e₀ R₀ δ
  set m : ℝ := 1 / (2 * δ ^ 2)
  have hm_pos : 0 < m := by positivity
  -- Threshold arithmetic: `C_upper - 1 / δ² + m < 0`.
  have hcoeff_neg : C_upper - 1 / δ ^ 2 + m < 0 := by
    have hsq_pos : 0 < 2 * max 0 C_upper + 2 := by positivity
    have hδ_lt : δ < 1 / Real.sqrt (2 * max 0 C_upper + 2) := hδ.2
    have hmul : δ * Real.sqrt (2 * max 0 C_upper + 2) < 1 :=
      (lt_div_iff₀ (Real.sqrt_pos.2 hsq_pos)).1 hδ_lt
    have hsq : (δ * Real.sqrt (2 * max 0 C_upper + 2)) ^ 2 < 1 ^ 2 := by
      nlinarith [mul_nonneg hδ_pos.le (Real.sqrt_nonneg (2 * max 0 C_upper + 2))]
    rw [mul_pow, Real.sq_sqrt hsq_pos.le, one_pow] at hsq
    have hinv : 2 * max 0 C_upper + 2 < 1 / δ ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hδ_pos)]
      linarith
    have hC_le : C_upper ≤ max 0 C_upper := le_max_right 0 C_upper
    have hm_eq : 1 / δ ^ 2 - m = 1 / (2 * δ ^ 2) := by
      simp only [m]; field_simp; ring
    linarith
  -- Every point of `closure Ω` lies in the closed annulus `[R₀, R₀ + δ]`.
  have hcl_ann : ∀ y ∈ closure Ω, R₀ ≤ ‖y - e₀‖ ∧ ‖y - e₀‖ ≤ R₀ + δ := by
    have hclosed :
        IsClosed {y : EuclideanSpace ℝ (Fin N) | R₀ ≤ ‖y - e₀‖ ∧ ‖y - e₀‖ ≤ R₀ + δ} :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    have hsub : Ω ⊆ {y : EuclideanSpace ℝ (Fin N) | R₀ ≤ ‖y - e₀‖ ∧ ‖y - e₀‖ ≤ R₀ + δ} :=
      fun y hy ↦ ⟨(hΩ_ann y hy).1.le, (hΩ_ann y hy).2.le⟩
    exact closure_minimal hsub hclosed
  have hcl_compact : IsCompact (closure Ω) :=
    (isCompact_closedBall e₀ (R₀ + δ)).of_isClosed_subset isClosed_closure
      fun y hy ↦ by rw [mem_closedBall, dist_eq_norm]; exact (hcl_ann y hy).2
  have hφ_cont : Continuous φ :=
    Real.continuous_sin.comp
      ((((continuous_id.sub continuous_const).norm.sub continuous_const).div_const δ).add
        continuous_const)
  have hφ_pos_cl : ∀ y ∈ closure Ω, 0 < Real.cos 1 ∧ Real.cos 1 ≤ φ y :=
    fun y hy ↦ narrowAnnulusBarrier_pos hδ_pos (hcl_ann y hy).1 (hcl_ann y hy).2
  have hcos1_pos : 0 < Real.cos 1 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set M₀ : ℝ := Real.exp (m * tBar) * B / Real.cos 1
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  -- Exponential decay lower bound on `Ω × [tBar, ∞)`.
  have hexp_bound : ∀ x ∈ Ω, ∀ t ≥ tBar, -M₀ * Real.exp (-m * t) ≤ z x t := by
    intro x hx t ht
    set T : ℝ := t + 1
    have htT : t ≤ T := by linarith
    set K : Set (EuclideanSpace ℝ (Fin N) × ℝ) := closure Ω ×ˢ Icc tBar T
    have hK_compact : IsCompact K := hcl_compact.prod isCompact_Icc
    have hK_sub : K ⊆ closure Ω ×ˢ Ici tBar := prod_mono subset_rfl fun _ hs ↦ hs.1
    let zTilde : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
      fun y s ↦ (Real.exp (m * s) / φ y) * z y s
    have hweight_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        Real.exp (m * p.2) / φ p.1) K :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.div
        (hφ_cont.comp continuous_fst).continuousOn
        fun p hp ↦ ((hφ_pos_cl p.1 hp.1).1.trans_le (hφ_pos_cl p.1 hp.1).2).ne'
    have hweight_pos : ∀ p ∈ K, 0 < Real.exp (m * p.2) / φ p.1 := fun p hp ↦
      div_pos (Real.exp_pos _) ((hφ_pos_cl p.1 hp.1).1.trans_le (hφ_pos_cl p.1 hp.1).2)
    have hzT_lsc : LowerSemicontinuousOn (Function.uncurry zTilde) K :=
      lowerSemicontinuousOn_pos_mul hweight_cont hweight_pos (hz_lsc.mono hK_sub)
    have hxt_mem : (x, t) ∈ K := ⟨subset_closure hx, ht, htT⟩
    obtain ⟨⟨x₀, t₀⟩, hmem₀, hmin₀⟩ := hzT_lsc.exists_isMinOn ⟨(x, t), hxt_mem⟩ hK_compact
    have hmin_le : ∀ y s, (y, s) ∈ K → zTilde x₀ t₀ ≤ zTilde y s :=
      fun y s hys ↦ isMinOn_iff.1 hmin₀ (y, s) hys
    have hx₀_cl : x₀ ∈ closure Ω := hmem₀.1
    have ht₀_Icc : t₀ ∈ Icc tBar T := hmem₀.2
    have hmin_ge : -M₀ ≤ zTilde x₀ t₀ := by
      by_contra hlt
      push Not at hlt
      have hzT_neg : zTilde x₀ t₀ < 0 := hlt.trans_le (neg_nonpos.2 hM₀_nonneg)
      by_cases hfr : x₀ ∈ frontier Ω
      · have hz0 : 0 ≤ z x₀ t₀ := hbdry x₀ hfr t₀ ht₀_Icc.1
        have hw0 : 0 < Real.exp (m * t₀) / φ x₀ := hweight_pos (x₀, t₀) hmem₀
        linarith [mul_nonneg hw0.le hz0]
      have hx₀ : x₀ ∈ Ω := by
        have h := hΩ_open.frontier_eq
        have hmem_sdiff : x₀ ∉ closure Ω \ Ω := h ▸ hfr
        exact by_contra fun hnot ↦ hmem_sdiff ⟨hx₀_cl, hnot⟩
      rcases ht₀_Icc.1.eq_or_lt with ht₀_eq | ht₀_gt
      · have hleB : -B ≤ z x₀ tBar := (abs_le.1 (hz_abs x₀ hx₀ tBar le_rfl)).1
        have hφ_ge : Real.cos 1 ≤ φ x₀ := (hφ_pos_cl x₀ hx₀_cl).2
        have hinv_le : 1 / φ x₀ ≤ 1 / Real.cos 1 :=
          one_div_le_one_div_of_le hcos1_pos hφ_ge
        have hφx₀_pos : 0 < φ x₀ := hcos1_pos.trans_le hφ_ge
        have hstep : -M₀ ≤ zTilde x₀ tBar := by
          have h1 : (Real.exp (m * tBar) / φ x₀) * (-B) ≤ zTilde x₀ tBar :=
            mul_le_mul_of_nonneg_left hleB (div_nonneg (Real.exp_pos _).le hφx₀_pos.le)
          have h2 : -M₀ ≤ (Real.exp (m * tBar) / φ x₀) * (-B) := by
            have h3 : Real.exp (m * tBar) * B * (1 / φ x₀) ≤
                Real.exp (m * tBar) * B * (1 / Real.cos 1) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
            simp only [M₀]
            linarith [show Real.exp (m * tBar) * B * (1 / φ x₀) =
                -(Real.exp (m * tBar) / φ x₀ * -B) by ring,
              show Real.exp (m * tBar) * B * (1 / Real.cos 1) =
                Real.exp (m * tBar) * B / Real.cos 1 by ring]
          exact h2.trans h1
        rw [ht₀_eq] at hstep
        exact hlt.not_ge hstep
      -- Interior space-time point `(x₀, t₀) ∈ Ω × (tBar, T]`: derive PDE contradiction.
      obtain ⟨hφ_cd, hφ_lap⟩ :=
        laplacian_narrowAnnulusBarrier_div_lt hN hR₀ hδ_pos (hΩ_ann x₀ hx₀).1 (hΩ_ann x₀ hx₀).2
      have hφx₀_pos : 0 < φ x₀ := hcos1_pos.trans_le (hφ_pos_cl x₀ hx₀_cl).2
      have hzT_cd : ContDiffAt ℝ 2 (fun y ↦ zTilde y t₀) x₀ :=
        (contDiffAt_const.div hφ_cd hφx₀_pos.ne').mul (hz_x x₀ hx₀ t₀ ht₀_gt)
      have hzT_locmin : IsLocalMin (fun y ↦ zTilde y t₀) x₀ :=
        Filter.eventually_of_mem (hΩ_open.mem_nhds hx₀) fun y hy ↦
          hmin_le y t₀ ⟨subset_closure hy, ht₀_Icc⟩
      have hzT_grad : ∇ (fun y ↦ zTilde y t₀) x₀ = 0 :=
        TauCeti.gradient_eq_zero_iff.2 hzT_locmin.fderiv_eq_zero
      have hzT_lap : 0 ≤ Δ (fun y ↦ zTilde y t₀) x₀ :=
        TauCeti.laplacian_nonneg_of_isLocalMin hzT_cd hzT_locmin
      have hzT_tdiff : DifferentiableAt ℝ (zTilde x₀) t₀ :=
        (((Real.differentiableAt_exp.comp t₀
          ((differentiableAt_id).const_mul m)).div_const (φ x₀))).mul (hz_t x₀ hx₀ t₀ ht₀_gt)
      have hzT_tderiv : deriv (zTilde x₀) t₀ ≤ 0 :=
        deriv_nonpos_of_min_on_Ioc ht₀_gt hzT_tdiff fun s hs ↦
          hmin_le x₀ s ⟨hx₀_cl, hs.1.le, hs.2.trans ht₀_Icc.2⟩
      -- Express `z` as `exp (-m s) * φ y * zTilde y s` near `(x₀, t₀)`.
      have hz_time_eq : z x₀ = fun s ↦ Real.exp (-m * s) * φ x₀ * zTilde x₀ s := by
        funext s
        simp only [zTilde]
        have hexp : Real.exp (-m * s) * Real.exp (m * s) = 1 := by
          rw [← Real.exp_add]; simp
        have hne : φ x₀ ≠ 0 := hφx₀_pos.ne'
        calc z x₀ s = (Real.exp (-m * s) * Real.exp (m * s)) * (φ x₀ / φ x₀) * z x₀ s := by
              rw [hexp, div_self hne]; ring
          _ = Real.exp (-m * s) * φ x₀ * (Real.exp (m * s) / φ x₀ * z x₀ s) := by ring
      have hz_tderiv : deriv (z x₀) t₀ =
          Real.exp (-m * t₀) * φ x₀ * (deriv (zTilde x₀) t₀ - m * zTilde x₀ t₀) := by
        have h1 : HasDerivAt (fun s ↦ Real.exp (-m * s) * φ x₀)
            ((-m * Real.exp (-m * t₀)) * φ x₀) t₀ := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -m * s) (-m) t₀ := by
            simpa using (hasDerivAt_id t₀).const_mul (-m)
          have he : HasDerivAt (fun s ↦ Real.exp (-m * s)) (Real.exp (-m * t₀) * (-m)) t₀ :=
            (Real.hasDerivAt_exp (-m * t₀)).comp t₀ hlin
          simpa [mul_comm] using he.mul_const (φ x₀)
        have hd : HasDerivAt (fun s ↦ Real.exp (-m * s) * φ x₀ * zTilde x₀ s)
            ((-m * Real.exp (-m * t₀)) * φ x₀ * zTilde x₀ t₀ +
              Real.exp (-m * t₀) * φ x₀ * deriv (zTilde x₀) t₀) t₀ :=
          h1.mul hzT_tdiff.hasDerivAt
        rw [hz_time_eq, hd.deriv]; ring
      have hz_space_ev : (fun y ↦ z y t₀) =ᶠ[𝓝 x₀]
          (Real.exp (-m * t₀) • fun y ↦ φ y * zTilde y t₀) := by
        filter_upwards [hφ_cont.continuousAt.eventually (Ioi_mem_nhds hφx₀_pos)] with y hy
        simp only [zTilde, Pi.smul_apply, smul_eq_mul]
        have hexp : Real.exp (-m * t₀) * Real.exp (m * t₀) = 1 := by
          rw [← Real.exp_add]; simp
        have hne : φ y ≠ 0 := hy.ne'
        calc z y t₀ = (Real.exp (-m * t₀) * Real.exp (m * t₀)) * (φ y / φ y) * z y t₀ := by
              rw [hexp, div_self hne]; ring
          _ = Real.exp (-m * t₀) * (φ y * (Real.exp (m * t₀) / φ y * z y t₀)) := by ring
      have hz_lap : Δ (fun y ↦ z y t₀) x₀ =
          Real.exp (-m * t₀) * (φ x₀ * Δ (fun y ↦ zTilde y t₀) x₀ + zTilde x₀ t₀ * Δ φ x₀) := by
        change ContDiffAt ℝ 2 φ x₀ at hφ_cd
        rw [(laplacian_congr_nhds hz_space_ev).eq_of_nhds,
          laplacian_smul (Real.exp (-m * t₀)) (hφ_cd.mul hzT_cd),
          hφ_cd.laplacian_fun_mul hzT_cd, hzT_grad, inner_zero_right, mul_zero, add_zero,
          smul_eq_mul]
      have hz_val : z x₀ t₀ = Real.exp (-m * t₀) * φ x₀ * zTilde x₀ t₀ :=
        congrFun hz_time_eq t₀
      have hpde₀ := hpde x₀ hx₀ t₀ ht₀_gt
      rw [hz_tderiv, hz_lap, hz_val] at hpde₀
      have hfactor_pos : 0 < Real.exp (-m * t₀) * φ x₀ := mul_pos (Real.exp_pos _) hφx₀_pos
      have hdiv : (c x₀ t₀ + Δ φ x₀ / φ x₀ + m) * zTilde x₀ t₀ ≤
          deriv (zTilde x₀) t₀ - Δ (fun y ↦ zTilde y t₀) x₀ := by
        have hmul : Real.exp (-m * t₀) * φ x₀ * ((c x₀ t₀ + Δ φ x₀ / φ x₀ + m) * zTilde x₀ t₀) ≤
            Real.exp (-m * t₀) * φ x₀ * (deriv (zTilde x₀) t₀ - Δ (fun y ↦ zTilde y t₀) x₀) := by
          have hne : φ x₀ ≠ 0 := hφx₀_pos.ne'
          have hlhs : Real.exp (-m * t₀) * φ x₀ *
              ((c x₀ t₀ + Δ φ x₀ / φ x₀ + m) * zTilde x₀ t₀) =
              c x₀ t₀ * (Real.exp (-m * t₀) * φ x₀ * zTilde x₀ t₀) +
                Real.exp (-m * t₀) * (zTilde x₀ t₀ * Δ φ x₀) +
                m * Real.exp (-m * t₀) * φ x₀ * zTilde x₀ t₀ := by
            field_simp [hne]
          linarith
        exact le_of_mul_le_mul_left hmul hfactor_pos
      have hsum_neg : c x₀ t₀ + Δ φ x₀ / φ x₀ + m < 0 := by
        linarith [hc_bdd x₀ hx₀ t₀ ht₀_gt, hφ_lap, hcoeff_neg]
      have hrhs_pos : 0 < (c x₀ t₀ + Δ φ x₀ / φ x₀ + m) * zTilde x₀ t₀ :=
        mul_pos_of_neg_of_neg hsum_neg hzT_neg
      linarith
    have hxt_ge : -M₀ ≤ zTilde x t := hmin_ge.trans (hmin_le x t hxt_mem)
    have hφx_pos : 0 < φ x := hcos1_pos.trans_le (hφ_pos_cl x (subset_closure hx)).2
    have hφx_le : φ x ≤ 1 := Real.sin_le_one _
    have hmul : -M₀ * (Real.exp (-m * t) * φ x) ≤ z x t := by
      have h1 := mul_le_mul_of_nonneg_left hxt_ge
        (mul_nonneg (Real.exp_pos (-m * t)).le hφx_pos.le)
      have heq : Real.exp (-m * t) * φ x * zTilde x t = z x t := by
        simp only [zTilde]
        have hexp : Real.exp (-m * t) * Real.exp (m * t) = 1 := by
          rw [← Real.exp_add]; simp
        have hne : φ x ≠ 0 := hφx_pos.ne'
        calc Real.exp (-m * t) * φ x * (Real.exp (m * t) / φ x * z x t)
            = (Real.exp (-m * t) * Real.exp (m * t)) * (φ x / φ x) * z x t := by ring
          _ = z x t := by rw [hexp, div_self hne]; ring
      linarith
    have hstep2 : -M₀ * Real.exp (-m * t) ≤ -M₀ * (Real.exp (-m * t) * φ x) := by
      have : M₀ * Real.exp (-m * t) * φ x ≤ M₀ * Real.exp (-m * t) * 1 :=
        mul_le_mul_of_nonneg_left hφx_le (by positivity)
      linarith
    exact hstep2.trans hmul
  -- Part (a): uniform eventual lower bound.
  have hunif : ∀ ε > 0, ∃ T ≥ tBar, ∀ x ∈ Ω, ∀ t ≥ T, -ε ≤ z x t := by
    intro ε hε
    set T : ℝ := max tBar (Real.log ((M₀ + 1) / ε) / m)
    refine ⟨T, le_max_left _ _, fun x hx t ht ↦ ?_⟩
    have ht_ge_bar : t ≥ tBar := (le_max_left _ _).trans ht
    have ht_ge_log : Real.log ((M₀ + 1) / ε) / m ≤ t := (le_max_right _ _).trans ht
    have hmt : Real.log ((M₀ + 1) / ε) ≤ m * t := by
      have := (div_le_iff₀ hm_pos).1 ht_ge_log
      linarith
    have hexp_ge : (M₀ + 1) / ε ≤ Real.exp (m * t) := by
      rw [← Real.exp_log (div_pos (by linarith) hε)]
      exact Real.exp_le_exp.2 hmt
    have hM_le : M₀ * Real.exp (-m * t) ≤ ε := by
      rw [show -m * t = -(m * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have h1 : M₀ + 1 ≤ Real.exp (m * t) * ε := (div_le_iff₀ hε).1 hexp_ge
      linarith
    linarith [hexp_bound x hx t ht_ge_bar]
  refine ⟨hunif, fun x hx ↦ ?_⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (z x) :=
    ⟨-B, eventually_atTop.2 ⟨tBar, fun t ht ↦ (abs_le.1 (hz_abs x hx t ht)).1⟩⟩
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (z x) :=
    ⟨B, eventually_atTop.2 ⟨tBar, fun t ht ↦ (abs_le.1 (hz_abs x hx t ht)).2⟩⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (z x) := hbdd_le.isCoboundedUnder_ge
  refine ⟨hbdd_ge, hcobdd_ge, ?_⟩
  rw [le_liminf_iff hcobdd_ge hbdd_ge]
  intro b hb
  obtain ⟨T, -, hT⟩ := hunif (-b / 2) (by linarith)
  exact eventually_atTop.2 ⟨T, fun t ht ↦ by linarith [hT x hx t ht]⟩

/-! ### Part 2: Strong parabolic maximum principle -/

/-- Sliding Gaussian tube barrier used in the strong parabolic maximum principle. -/
private def tubeBarrier {N : ℕ} (M_c δ r s₁ : ℝ)
    (y₁ w x : EuclideanSpace ℝ (Fin N)) (s : ℝ) : ℝ :=
  let α : ℝ := (2 * r * ‖w‖ + 2 * (N : ℝ) + 1) / r ^ 2
  let γ : ℝ := Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * r ^ 2)
  let β : ℝ := 2 * α * r * ‖w‖ + 2 * (N : ℝ) * α
  let K : ℝ := M_c + (β + 1) / γ
  (δ / 2) * Real.exp (-K * (s - s₁)) *
    (Real.exp (-α * ‖x - y₁ - (s - s₁) • w‖ ^ 2) - Real.exp (-α * r ^ 2))

/-- Sliding Gaussian tube barrier: time derivative and strict subsolution inequality at an
interior tube point. -/
private lemma tubeBarrier_pde_neg {N : ℕ} {M_c δ r s₁ s₀ : ℝ}
    {y₁ w x₀ : EuclideanSpace ℝ (Fin N)} (hδ : 0 < δ) (hr : 0 < r)
    (hnorm_lt : ‖x₀ - y₁ - (s₀ - s₁) • w‖ < r) :
    ContDiffAt ℝ 2 (fun x ↦ tubeBarrier M_c δ r s₁ y₁ w x s₀) x₀ ∧
      DifferentiableAt ℝ (tubeBarrier M_c δ r s₁ y₁ w x₀) s₀ ∧
      deriv (tubeBarrier M_c δ r s₁ y₁ w x₀) s₀ -
        Δ (fun x ↦ tubeBarrier M_c δ r s₁ y₁ w x s₀) x₀ +
        M_c * tubeBarrier M_c δ r s₁ y₁ w x₀ s₀ < 0 := by
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := tubeBarrier M_c δ r s₁ y₁ w
  change ContDiffAt ℝ 2 (fun x ↦ ψ x s₀) x₀ ∧ DifferentiableAt ℝ (ψ x₀) s₀ ∧
    deriv (ψ x₀) s₀ - Δ (fun x ↦ ψ x s₀) x₀ + M_c * ψ x₀ s₀ < 0
  set α : ℝ := (2 * r * ‖w‖ + 2 * (N : ℝ) + 1) / r ^ 2
  set γ : ℝ := Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * r ^ 2)
  set β : ℝ := 2 * α * r * ‖w‖ + 2 * (N : ℝ) * α
  set K : ℝ := M_c + (β + 1) / γ
  have hα : 0 < α := by positivity
  have hγ : 0 < γ := by
    have hlt : -α * r ^ 2 < -α * (r / 2) ^ 2 := by nlinarith [sq_pos_of_pos hr]
    exact sub_pos.2 (Real.exp_lt_exp.2 hlt)
  have hβ : 0 ≤ β := by positivity
  have hMK : M_c - K = -((β + 1) / γ) := by simp only [K]; ring
  have hMK_neg : M_c - K < 0 := by rw [hMK]; exact neg_neg_of_pos (by positivity)
  set u : EuclideanSpace ℝ (Fin N) := x₀ - y₁ - (s₀ - s₁) • w
  set A : ℝ := (δ / 2) * Real.exp (-K * (s₀ - s₁))
  set E : ℝ := Real.exp (-α * ‖u‖ ^ 2)
  set Er : ℝ := Real.exp (-α * r ^ 2)
  have hA_pos : 0 < A := by positivity
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖u‖])
  have hE_gt : Er < E :=
    Real.exp_lt_exp.2 (by nlinarith [sq_lt_sq' (by linarith [norm_nonneg u]) hnorm_lt])
  have hψ_eq_x : (fun x ↦ ψ x s₀) = fun x ↦
      A * (Real.exp (-α * ‖x - (y₁ + (s₀ - s₁) • w)‖ ^ 2) - Er) := by
    funext x; simp only [ψ, tubeBarrier, α, γ, β, K, A, Er, sub_add_eq_sub_sub]
  have hψ_cd : ContDiffAt ℝ 2 (fun x ↦ ψ x s₀) x₀ := by
    rw [hψ_eq_x]
    exact (contDiff_const.mul
      ((contDiff_exp_neg_mul_norm_sq_sub α (y₁ + (s₀ - s₁) • w)).sub contDiff_const)).contDiffAt
  have hψ_lap : Δ (fun x ↦ ψ x s₀) x₀ =
      A * (4 * α ^ 2 * ‖u‖ ^ 2 - 2 * (N : ℝ) * α) * E := by
    rw [hψ_eq_x, laplacian_mul_exp_sub_const]
    simp only [u, E, sub_add_eq_sub_sub]
  have hψ_hasDeriv : HasDerivAt (ψ x₀) (A * (-K * (E - Er) + 2 * α * ⟪u, w⟫_ℝ * E)) s₀ := by
    have hA_d : HasDerivAt (fun s : ℝ ↦ (δ / 2) * Real.exp (-K * (s - s₁))) (-K * A) s₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -K * (s - s₁)) (-K) s₀ := by
        simpa using ((hasDerivAt_id s₀).sub_const s₁).const_mul (-K)
      refine (h1.exp.const_mul (δ / 2)).congr_deriv ?_
      dsimp only [A]; ring
    have hu_d : HasDerivAt (fun s : ℝ ↦ x₀ - y₁ - (s - s₁) • w) (-w) s₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - s₁) • w) w s₀ := by
        simpa using ((hasDerivAt_id s₀).sub_const s₁).smul_const w
      simpa only [zero_sub] using HasDerivAt.fun_sub (hasDerivAt_const s₀ (x₀ - y₁)) h1
    have hE_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * ‖x₀ - y₁ - (s - s₁) • w‖ ^ 2) - Er)
        (2 * α * ⟪u, w⟫_ℝ * E) s₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -α * ‖x₀ - y₁ - (s - s₁) • w‖ ^ 2)
          (-α * (2 * ⟪u, -w⟫_ℝ)) s₀ := (hu_d.norm_sq).const_mul (-α)
      refine (h1.exp.sub_const Er).congr_deriv ?_
      dsimp only [E, u]; rw [inner_neg_right]; ring
    have hprod : HasDerivAt (fun s : ℝ ↦ (δ / 2) * Real.exp (-K * (s - s₁)) *
          (Real.exp (-α * ‖x₀ - y₁ - (s - s₁) • w‖ ^ 2) - Er))
        ((-K * A) * (E - Er) + A * (2 * α * ⟪u, w⟫_ℝ * E)) s₀ := hA_d.mul hE_d
    have hψ_x₀ : ψ x₀ = fun s : ℝ ↦ (δ / 2) * Real.exp (-K * (s - s₁)) *
        (Real.exp (-α * ‖x₀ - y₁ - (s - s₁) • w‖ ^ 2) - Er) := by
      funext s; simp only [ψ, tubeBarrier, α, γ, β, K, Er]
    rw [hψ_x₀]; exact hprod.congr_deriv (by ring)
  refine ⟨hψ_cd, hψ_hasDeriv.differentiableAt, ?_⟩
  rw [hψ_hasDeriv.deriv, hψ_lap]
  have hψ_val : ψ x₀ s₀ = A * (E - Er) := by simp only [ψ, tubeBarrier, α, γ, β, K, A, E, Er, u]
  rw [hψ_val]
  have hrewrite :
      A * (-K * (E - Er) + 2 * α * ⟪u, w⟫_ℝ * E) -
        A * (4 * α ^ 2 * ‖u‖ ^ 2 - 2 * (N : ℝ) * α) * E + M_c * (A * (E - Er)) =
      A * ((M_c - K) * (E - Er) +
        (2 * α * ⟪u, w⟫_ℝ + 2 * (N : ℝ) * α - 4 * α ^ 2 * ‖u‖ ^ 2) * E) := by ring
  rw [hrewrite]; refine mul_neg_of_pos_of_neg hA_pos ?_
  have hinner : ⟪u, w⟫_ℝ ≤ r * ‖w‖ :=
    (real_inner_le_norm u w).trans (mul_le_mul_of_nonneg_right hnorm_lt.le (norm_nonneg w))
  have hlin : 2 * α * ⟪u, w⟫_ℝ + 2 * (N : ℝ) * α ≤ β := by
    have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * α)
    simp only [β]; linarith
  by_cases hmid : r / 2 ≤ ‖u‖
  · have hsq_ge : r ^ 2 ≤ 4 * ‖u‖ ^ 2 := by nlinarith
    have hquad : β + α ≤ 4 * α ^ 2 * ‖u‖ ^ 2 := by
      have hαr : α * r ^ 2 = 2 * r * ‖w‖ + 2 * (N : ℝ) + 1 := by simp only [α]; field_simp
      have h1 := mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg α)
      have h2 : α ^ 2 * r ^ 2 = β + α := by
        calc α ^ 2 * r ^ 2 = α * (α * r ^ 2) := by ring
          _ = α * (2 * r * ‖w‖ + 2 * (N : ℝ) + 1) := by rw [hαr]
          _ = β + α := by simp only [β]; ring
      linarith
    linarith [mul_neg_of_neg_of_pos hMK_neg (sub_pos.2 hE_gt),
      mul_neg_of_neg_of_pos (by linarith : 2 * α * ⟪u, w⟫_ℝ + 2 * (N : ℝ) * α -
        4 * α ^ 2 * ‖u‖ ^ 2 < 0) hE_pos]
  · push Not at hmid
    have hE_mid : Real.exp (-α * (r / 2) ^ 2) < E :=
      Real.exp_lt_exp.2 (by nlinarith [sq_lt_sq' (by linarith [norm_nonneg u]) hmid])
    have ht1 : (M_c - K) * (E - Er) < -(β + 1) := by
      have h1 := mul_lt_mul_of_neg_left (by simp only [γ]; linarith : γ < E - Er) hMK_neg
      have h2 : (M_c - K) * γ = -(β + 1) := by rw [hMK]; field_simp [hγ.ne']
      linarith
    have ht2 : (2 * α * ⟪u, w⟫_ℝ + 2 * (N : ℝ) * α - 4 * α ^ 2 * ‖u‖ ^ 2) * E ≤ β := by
      have h1 : 2 * α * ⟪u, w⟫_ℝ + 2 * (N : ℝ) * α - 4 * α ^ 2 * ‖u‖ ^ 2 ≤ β := by
        nlinarith [sq_nonneg α, sq_nonneg ‖u‖]
      linarith [mul_le_mul_of_nonneg_right h1 hE_pos.le, mul_le_mul_of_nonneg_left hE_le hβ]
    linarith

/-- Sliding Gaussian tube barrier: positivity of a nonnegative parabolic supersolution on a
closed ball propagates strictly along any straight tube contained in `Ω`. -/
private lemma pos_propagate_along_tube {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {t₁ t₂ : ℝ} {z : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M_c : ℝ}
    (hMc : 0 ≤ M_c)
    (hz_cont : ContinuousOn (Function.uncurry z) (closure Ω ×ˢ Icc t₁ t₂))
    (hz_x : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂, DifferentiableAt ℝ (z x) t)
    (hz_nonneg : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂, 0 ≤ z x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂,
      deriv (z x) t - Δ (fun y ↦ z y t) x + M_c * z x t ≥ 0)
    {s₁ s₂ : ℝ} (hs₁ : t₁ < s₁) (hs : s₁ < s₂) (hs₂ : s₂ ≤ t₂)
    (y₁ w : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (htube : ∀ s ∈ Icc s₁ s₂, closedBall (y₁ + (s - s₁) • w) r ⊆ Ω)
    {δ : ℝ} (hδ : 0 < δ) (hinit : ∀ y ∈ closedBall y₁ r, δ ≤ z y s₁) :
    0 < z (y₁ + (s₂ - s₁) • w) s₂ := by
  set ψ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := tubeBarrier M_c δ r s₁ y₁ w
  set α : ℝ := (2 * r * ‖w‖ + 2 * (N : ℝ) + 1) / r ^ 2
  have hα : 0 < α := by positivity
  set γ : ℝ := Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * r ^ 2)
  set β : ℝ := 2 * α * r * ‖w‖ + 2 * (N : ℝ) * α
  set K : ℝ := M_c + (β + 1) / γ
  let Φ : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) × ℝ :=
    fun p ↦ (y₁ + (p.2 - s₁) • w + p.1, p.2)
  set Tube : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
    Φ '' (closedBall (0 : EuclideanSpace ℝ (Fin N)) r ×ˢ Icc s₁ s₂)
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.add ((continuous_snd.sub continuous_const).smul continuous_const)).add
      continuous_fst).prodMk continuous_snd
  have hTube_compact : IsCompact Tube :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r).prod isCompact_Icc).image hΦ_cont
  have hmem_Tube : ∀ p : EuclideanSpace ℝ (Fin N) × ℝ,
      p ∈ Tube ↔ p.2 ∈ Icc s₁ s₂ ∧ ‖p.1 - y₁ - (p.2 - s₁) • w‖ ≤ r := by
    intro ⟨x, s⟩
    constructor
    · rintro ⟨⟨u, s'⟩, ⟨hu, hs'⟩, hEq⟩
      have hs_eq : s' = s := congrArg Prod.snd hEq
      have hx_eq : y₁ + (s' - s₁) • w + u = x := congrArg Prod.fst hEq
      subst hs_eq
      refine ⟨hs', ?_⟩
      have hu_eq : x - y₁ - (s' - s₁) • w = u := by rw [← hx_eq]; abel
      rw [hu_eq]
      simpa [mem_closedBall, dist_eq_norm] using hu
    · rintro ⟨hs', hnorm⟩
      refine ⟨(x - y₁ - (s - s₁) • w, s), ⟨?_, hs'⟩, ?_⟩
      · simpa [mem_closedBall, dist_eq_norm] using hnorm
      · ext <;> simp [Φ]
  have hTube_sub_open : ∀ p ∈ Tube, p.1 ∈ Ω ∧ p.2 ∈ Ioc t₁ t₂ := by
    intro p hp
    obtain ⟨hs', hnorm⟩ := (hmem_Tube p).1 hp
    refine ⟨htube p.2 hs' ?_, hs₁.trans_le hs'.1, hs'.2.trans hs₂⟩
    rw [mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub]
    exact hnorm
  have hTube_sub : Tube ⊆ closure Ω ×ˢ Icc t₁ t₂ := fun p hp ↦
    ⟨subset_closure (hTube_sub_open p hp).1, (hTube_sub_open p hp).2.1.le,
      (hTube_sub_open p hp).2.2⟩
  have hψ_eq_val : ∀ x s, ψ x s =
      (δ / 2) * Real.exp (-K * (s - s₁)) *
        (Real.exp (-α * ‖x - y₁ - (s - s₁) • w‖ ^ 2) - Real.exp (-α * r ^ 2)) :=
    fun _ _ ↦ rfl
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (δ / 2) * Real.exp (-K * (p.2 - s₁))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.sub continuous_const)))
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        Real.exp (-α * ‖p.1 - y₁ - (p.2 - s₁) • w‖ ^ 2) - Real.exp (-α * r ^ 2)) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_fst.sub continuous_const).sub
          ((continuous_snd.sub continuous_const).smul continuous_const)).norm.pow 2))).sub
        continuous_const
    exact h1.mul h2
  have hdiff_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Function.uncurry z p - Function.uncurry ψ p) Tube :=
    (hz_cont.mono hTube_sub).sub hψ_cont.continuousOn
  have hend_mem : (y₁ + (s₂ - s₁) • w, s₂) ∈ Tube :=
    (hmem_Tube _).2 ⟨⟨hs.le, le_rfl⟩, by simp [hr.le]⟩
  obtain ⟨⟨x₀, s₀⟩, hmem₀, hmin₀⟩ := hTube_compact.exists_isMinOn ⟨_, hend_mem⟩ hdiff_cont
  have hmin_le : ∀ x s, (x, s) ∈ Tube → z x₀ s₀ - ψ x₀ s₀ ≤ z x s - ψ x s :=
    fun x s hxs ↦ isMinOn_iff.1 hmin₀ (x, s) hxs
  have hmin_nonneg : 0 ≤ z x₀ s₀ - ψ x₀ s₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hs₀_Icc, hnorm₀⟩ := (hmem_Tube (x₀, s₀)).1 hmem₀
    obtain ⟨hx₀_Ω, hs₀_Ioc⟩ := hTube_sub_open (x₀, s₀) hmem₀
    -- Cannot lie on the initial cap `s₀ = s₁`.
    rcases hs₀_Icc.1.eq_or_lt with hs₀_eq | hs₀_gt
    · have hs₀_eq' : s₀ = s₁ := hs₀_eq.symm
      subst hs₀_eq'
      have hx₀_ball : x₀ ∈ closedBall y₁ r := by
        rw [mem_closedBall, dist_eq_norm]
        simpa using hnorm₀
      have hz_ge : δ ≤ z x₀ s₀ := hinit x₀ hx₀_ball
      have hψ_le : ψ x₀ s₀ ≤ δ / 2 := by
        have hψ_val : ψ x₀ s₀ =
            (δ / 2) * (Real.exp (-α * ‖x₀ - y₁‖ ^ 2) - Real.exp (-α * r ^ 2)) := by
          rw [hψ_eq_val]
          simp [α]
        rw [hψ_val]
        have he1 : Real.exp (-α * ‖x₀ - y₁‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x₀ - y₁‖])
        have he2 : 0 < Real.exp (-α * r ^ 2) := Real.exp_pos _
        nlinarith
      linarith
    -- Cannot lie on the lateral cylinder `‖x₀ - y₁ - (s₀ - s₁) • w‖ = r`.
    rcases hnorm₀.eq_or_lt with hnorm_eq | hnorm_lt
    · have hψ0 : ψ x₀ s₀ = 0 := by rw [hψ_eq_val, hnorm_eq]; simp [α]
      have hz0 : 0 ≤ z x₀ s₀ := hz_nonneg x₀ hx₀_Ω s₀ hs₀_Ioc
      linarith
    -- Interior point of the tube.
    obtain ⟨hψ_cd, hψ_diff, hψ_pde⟩ :=
      tubeBarrier_pde_neg (M_c := M_c) hδ hr hnorm_lt
    have hloc_x : IsLocalMin (fun x ↦ z x s₀ - ψ x s₀) x₀ := by
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin N) | ‖x - y₁ - (s₀ - s₁) • w‖ < r} :=
        isOpen_lt (((continuous_id.sub continuous_const).sub continuous_const).norm)
          continuous_const
      refine Filter.eventually_of_mem (hopen.mem_nhds hnorm_lt) fun x hx ↦
        hmin_le x s₀ ((hmem_Tube (x, s₀)).2 ⟨hs₀_Icc, hx.le⟩)
    have hlap_diff : 0 ≤ Δ (fun x ↦ z x s₀ - ψ x s₀) x₀ :=
      TauCeti.laplacian_nonneg_of_isLocalMin ((hz_x x₀ hx₀_Ω s₀ hs₀_Ioc).sub hψ_cd) hloc_x
    have hderiv_diff : deriv (fun s ↦ z x₀ s - ψ x₀ s) s₀ ≤ 0 := by
      have hcont_t : Continuous (fun s : ℝ ↦ ‖x₀ - y₁ - (s - s₁) • w‖) :=
        ((continuous_const.sub ((continuous_id.sub continuous_const).smul continuous_const))).norm
      have hev : ∀ᶠ s in 𝓝 s₀, ‖x₀ - y₁ - (s - s₁) • w‖ < r :=
        hcont_t.continuousAt.eventually (Iio_mem_nhds hnorm_lt)
      obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.1 hev
      set s' : ℝ := max s₁ (s₀ - η)
      have hs'_lt : s' < s₀ := max_lt hs₀_gt (by linarith)
      refine deriv_nonpos_of_min_on_Ioc hs'_lt
        ((hz_t x₀ hx₀_Ω s₀ hs₀_Ioc).sub hψ_diff) fun s hs_Ioc ↦ ?_
      have hs_Icc : s ∈ Icc s₁ s₂ :=
        ⟨(le_max_left _ _).trans hs_Ioc.1.le, hs_Ioc.2.trans hs₀_Icc.2⟩
      have hs_dist : dist s s₀ < η := by
        rw [Real.dist_eq, abs_lt]
        have h1 : s₀ - η < s := (le_max_right _ _).trans_lt hs_Ioc.1
        constructor <;> linarith [hs_Ioc.2]
      exact hmin_le x₀ s ((hmem_Tube (x₀, s)).2 ⟨hs_Icc, (hη hs_dist).le⟩)
    have hd_sub : deriv (fun s ↦ z x₀ s - ψ x₀ s) s₀ =
        deriv (z x₀) s₀ - deriv (ψ x₀) s₀ :=
      deriv_sub (hz_t x₀ hx₀_Ω s₀ hs₀_Ioc) hψ_diff
    have hlap_sub : Δ (fun x ↦ z x s₀ - ψ x s₀) x₀ =
        Δ (fun x ↦ z x s₀) x₀ - Δ (fun x ↦ ψ x s₀) x₀ :=
      (hz_x x₀ hx₀_Ω s₀ hs₀_Ioc).laplacian_sub hψ_cd
    have hpde₀ := hpde x₀ hx₀_Ω s₀ hs₀_Ioc
    have hMc_mul : M_c * (z x₀ s₀ - ψ x₀ s₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMc hlt.le
    linarith
  have hend_ge : 0 ≤ z (y₁ + (s₂ - s₁) • w) s₂ - ψ (y₁ + (s₂ - s₁) • w) s₂ :=
    hmin_nonneg.trans (hmin_le _ _ hend_mem)
  have hψ_end_pos : 0 < ψ (y₁ + (s₂ - s₁) • w) s₂ := by
    have hval : ψ (y₁ + (s₂ - s₁) • w) s₂ =
        (δ / 2) * Real.exp (-K * (s₂ - s₁)) * (1 - Real.exp (-α * r ^ 2)) := by
      rw [hψ_eq_val]
      simp [α, γ, β, K]
    rw [hval]
    have hlt : Real.exp (-α * r ^ 2) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [sq_pos_of_pos hr])
    exact mul_pos (mul_pos (half_pos hδ) (Real.exp_pos _)) (sub_pos.2 hlt)
  linarith

/-- **Strong parabolic maximum principle (finite-slab form).** Let `Ω ⊂ ℝᴺ` be open and
connected, and let `z` be continuous on `closure Ω × [t₁, t₂]`, `C²` in space and
differentiable in time on `Ω × (t₁, t₂]`, nonnegative on `Ω × (t₁, t₂]`, and satisfy
`∂ₜz - Δz - c z ≥ 0` with `c` bounded on `Ω × (t₁, t₂]`. If `z` vanishes at an interior
point `(x₀, t₀) ∈ Ω × (t₁, t₂]`, then `z ≡ 0` on `Ω × [t₁, t₀]`. -/
theorem eq_zero_on_of_parabolic_subsolution_min_slab {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {t₁ t₂ : ℝ} {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure Ω ×ˢ Icc t₁ t₂))
    (hz_x : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂, DifferentiableAt ℝ (z x) t)
    (hz_nonneg : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂, 0 ≤ z x t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂,
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc t₁ t₂)
    (hz₀ : z x₀ t₀ = 0) :
    ∀ x ∈ Ω, ∀ t ∈ Icc t₁ t₀, z x t = 0 := by
  obtain ⟨M_c, hMc, hcb⟩ := hc_bdd
  have hpdeM : ∀ x ∈ Ω, ∀ t ∈ Ioc t₁ t₂,
      deriv (z x) t - Δ (fun y ↦ z y t) x + M_c * z x t ≥ 0 := by
    intro x hx t ht
    have hc_ge : -M_c ≤ c x t := (abs_le.1 (hcb x hx t ht)).1
    have hmul : 0 ≤ (c x t + M_c) * z x t :=
      mul_nonneg (by linarith) (hz_nonneg x hx t ht)
    linarith [hpde x hx t ht]
  have hslice_cont : ∀ τ ∈ Icc t₁ t₂, ContinuousOn (fun y ↦ z y τ) Ω := fun τ hτ ↦
    hz_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨subset_closure hy, hτ⟩
  set Z : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | ∀ τ ∈ Ioo t₁ t₀, z x τ = 0}
  -- `x₀ ∈ Z`: otherwise a vertical tube (`w = 0`) propagates positivity to `(x₀, t₀)`.
  have hx₀_Z : x₀ ∈ Z := by
    refine ⟨hx₀, fun τ hτ ↦ ?_⟩
    by_contra hne
    have hpos : 0 < z x₀ τ := lt_of_le_of_ne (hz_nonneg x₀ hx₀ τ ⟨hτ.1, hτ.2.le.trans ht₀.2⟩)
      (Ne.symm hne)
    have hcont_at : ContinuousAt (fun y ↦ z y τ) x₀ :=
      (hslice_cont τ ⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩).continuousAt (hΩ_open.mem_nhds hx₀)
    have hev : ∀ᶠ y in 𝓝 x₀, y ∈ Ω ∧ z x₀ τ / 2 < z y τ :=
      Filter.Eventually.and (hΩ_open.mem_nhds hx₀)
        (hcont_at.eventually (Ioi_mem_nhds (half_lt_self hpos)))
    obtain ⟨r, hr_pos, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
    have hgt : 0 < z (x₀ + (t₀ - τ) • (0 : EuclideanSpace ℝ (Fin N))) t₀ :=
      pos_propagate_along_tube hMc hz_cont hz_x hz_t hz_nonneg hpdeM hτ.1 hτ.2 ht₀.2
        x₀ 0 hr_pos
        (fun s _ y hy ↦ by simp only [smul_zero, add_zero] at hy; exact (hr hy).1)
        (half_pos hpos) (fun y hy ↦ (hr hy).2.le)
    simp only [smul_zero, add_zero, hz₀, lt_self_iff_false] at hgt
  -- `Ω \ Z` is open by continuity of spatial slices.
  have hΩZ_open : IsOpen (Ω \ Z) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxΩ, hxZ⟩
    have hex : ∃ τ ∈ Ioo t₁ t₀, z x τ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hxZ ⟨hxΩ, hall⟩
    obtain ⟨τ, hτ, hne⟩ := hex
    have hcont_at : ContinuousAt (fun y ↦ z y τ) x :=
      (hslice_cont τ ⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩).continuousAt (hΩ_open.mem_nhds hxΩ)
    filter_upwards [hΩ_open.mem_nhds hxΩ,
      hcont_at.eventually (isOpen_ne.mem_nhds hne)] with y hyΩ hyne
    exact ⟨hyΩ, fun hyZ ↦ hyne (hyZ.2 τ hτ)⟩
  -- `Z` is open via slanted sliding tubes from nearby points into `x₁ ∈ Z`.
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x₁ hx₁Z
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (hΩ_open.mem_nhds hx₁Z.1)
    set r₁ : ℝ := r₂ / 2
    have hr₁_pos : 0 < r₁ := half_pos hr₂_pos
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x₁ hr₁_pos) fun y₁ hy₁ ↦ ?_
    have hy₁_Ω : y₁ ∈ Ω := hr₂_sub (by
      rw [mem_closedBall]
      exact (mem_ball.1 hy₁).le.trans (by simp only [r₁]; linarith))
    refine ⟨hy₁_Ω, fun τ₁ hτ₁ ↦ ?_⟩
    by_contra hne
    have hpos : 0 < z y₁ τ₁ :=
      lt_of_le_of_ne (hz_nonneg y₁ hy₁_Ω τ₁ ⟨hτ₁.1, hτ₁.2.le.trans ht₀.2⟩) (Ne.symm hne)
    have hcont_at : ContinuousAt (fun y ↦ z y τ₁) y₁ :=
      (hslice_cont τ₁ ⟨hτ₁.1.le, hτ₁.2.le.trans ht₀.2⟩).continuousAt (hΩ_open.mem_nhds hy₁_Ω)
    obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1
        (hcont_at.eventually (Ioi_mem_nhds (half_lt_self hpos)))
    set r : ℝ := min r₀ r₁
    have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
    set τ₂ : ℝ := (τ₁ + t₀) / 2
    have hτ₁₂ : τ₁ < τ₂ := by simp only [τ₂]; linarith [hτ₁.2]
    have hτ₂_lt : τ₂ < t₀ := by simp only [τ₂]; linarith [hτ₁.2]
    set w : EuclideanSpace ℝ (Fin N) := (τ₂ - τ₁)⁻¹ • (x₁ - y₁)
    have htube_sub : ∀ s ∈ Icc τ₁ τ₂, closedBall (y₁ + (s - τ₁) • w) r ⊆ Ω := by
      intro s hs y hy
      apply hr₂_sub
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      set θ : ℝ := (s - τ₁) / (τ₂ - τ₁)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 hτ₁₂).le
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.2 hτ₁₂)).2 (sub_le_sub_right hs.2 τ₁)
      have hcenter : y₁ + (s - τ₁) • w - x₁ = (1 - θ) • (y₁ - x₁) := by
        have hθw : (s - τ₁) • w = θ • (x₁ - y₁) := by
          simp only [w, θ, smul_smul, div_eq_mul_inv]
        rw [hθw, sub_smul, one_smul, smul_sub, smul_sub]
        abel
      have hdist_c : ‖y₁ + (s - τ₁) • w - x₁‖ ≤ r₁ := by
        rw [hcenter, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ1)]
        have hy₁_d : ‖y₁ - x₁‖ ≤ r₁ := (mem_ball.1 hy₁).le
        nlinarith [norm_nonneg (y₁ - x₁)]
      calc ‖y - x₁‖ = ‖(y - (y₁ + (s - τ₁) • w)) + (y₁ + (s - τ₁) • w - x₁)‖ := by abel_nf
        _ ≤ ‖y - (y₁ + (s - τ₁) • w)‖ + ‖y₁ + (s - τ₁) • w - x₁‖ := norm_add_le _ _
        _ ≤ r + r₁ := add_le_add hy hdist_c
        _ ≤ r₂ := by simp only [r, r₁]; linarith [min_le_right r₀ (r₂ / 2)]
    have hprop := pos_propagate_along_tube hMc hz_cont hz_x hz_t hz_nonneg hpdeM hτ₁.1 hτ₁₂
      (hτ₂_lt.le.trans ht₀.2) y₁ w hr_pos htube_sub (half_pos hpos)
      fun y hy ↦ (hr₀ (closedBall_subset_closedBall (min_le_left _ _) hy)).le
    have hend : y₁ + (τ₂ - τ₁) • w = x₁ := by
      simp only [w, smul_smul, mul_inv_cancel₀ (sub_pos.2 hτ₁₂).ne', one_smul, add_sub_cancel]
    rw [hend] at hprop
    have hx₁_zero : z x₁ τ₂ = 0 := hx₁Z.2 τ₂ ⟨hτ₁.1.trans hτ₁₂, hτ₂_lt⟩
    linarith
  -- Connectedness forces `Ω ⊆ Z`.
  have hΩ_sub_Z : Ω ⊆ Z :=
    hΩ_conn.isPreconnected.subset_left_of_subset_union hZ_open hΩZ_open
      disjoint_sdiff_self_right (fun x hx ↦ by by_cases hxZ : x ∈ Z <;> simp [hx, hxZ])
      ⟨x₀, hx₀, hx₀_Z⟩
  -- Extend from `Ioo t₁ t₀` to `Icc t₁ t₀` by continuity in time.
  intro x hx t ht
  have htcont : ContinuousOn (z x) (Icc t₁ t₀) :=
    hz_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨subset_closure hx, hs.1, hs.2.trans ht₀.2⟩
  have hdense : t ∈ closure (Ioo t₁ t₀) := by
    rw [closure_Ioo ht₀.1.ne]
    exact ht
  have hneBot : (𝓝[Ioo t₁ t₀] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hdense
  have htend_z : Tendsto (z x) (𝓝[Ioo t₁ t₀] t) (𝓝 (z x t)) :=
    (htcont t ht).mono Ioo_subset_Icc_self
  have htend_zero : Tendsto (z x) (𝓝[Ioo t₁ t₀] t) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ((hΩ_sub_Z hx).2 s hs).symm)
  exact tendsto_nhds_unique htend_z htend_zero

/-- **Strong parabolic maximum principle (semi-infinite ray form).** Let `Ω ⊂ ℝᴺ` be open and
connected, and let `z` be continuous on `closure Ω × [0, ∞)`, `C²` in space and differentiable
in time on `Ω × (0, ∞)`, nonnegative on `Ω × (0, ∞)`, and satisfy `∂ₜz - Δz - c z ≥ 0` with `c`
bounded on `Ω × (0, ∞)`. If `z x₀ t₀ = 0` for some `x₀ ∈ Ω` and `t₀ > 0`, then `z ≡ 0` on
`Ω × (0, t₀]`. -/
theorem eq_zero_on_of_parabolic_subsolution_min_ray {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure Ω ×ˢ Ici 0))
    (hz_x : ∀ x ∈ Ω, ∀ t > 0, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ Ω, ∀ t > 0, DifferentiableAt ℝ (z x) t)
    (hz_nonneg : ∀ x ∈ Ω, ∀ t > 0, 0 ≤ z x t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ Ω, ∀ t > 0, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ Ω, ∀ t > 0, deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hz₀ : z x₀ t₀ = 0) :
    ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₀, z x t = 0 := by
  obtain ⟨M_c, hMc, hcb⟩ := hc_bdd
  have hslab := eq_zero_on_of_parabolic_subsolution_min_slab hΩ_open hΩ_conn
    (hz_cont.mono (prod_mono subset_rfl fun _ ht ↦ ht.1))
    (fun x hx t ht ↦ hz_x x hx t ht.1)
    (fun x hx t ht ↦ hz_t x hx t ht.1)
    (fun x hx t ht ↦ hz_nonneg x hx t ht.1)
    ⟨M_c, hMc, fun x hx t ht ↦ hcb x hx t ht.1⟩
    (fun x hx t ht ↦ hpde x hx t ht.1)
    hx₀ ⟨ht₀, le_rfl⟩ hz₀
  exact fun x hx t ht ↦ hslab x hx t ⟨ht.1.le, ht.2⟩

/-! ### Part 3: Parabolic Hopf lemma -/

/-- Algebraic shrinking lemma for an interior touching space-time sphere: for `0 < θ < 1`, the
homothetic closed ball of radius `θ √R` tangent at `(x₀, t₀)` lies inside the original open ball
except at `(x₀, t₀)`. -/
private lemma shrunken_spacetime_sphere_subset {N : ℕ}
    {x₀ x' x : EuclideanSpace ℝ (Fin N)} {t₀ t' t R θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hpass : ‖x₀ - x'‖ ^ 2 + (t₀ - t') ^ 2 = R)
    (hD₁ : ‖x - (x₀ + θ • (x' - x₀))‖ ^ 2 + (t - (t₀ + θ * (t' - t₀))) ^ 2 ≤ θ ^ 2 * R)
    (hne : (x, t) ≠ (x₀, t₀)) :
    ‖x - x'‖ ^ 2 + (t - t') ^ 2 < R := by
  set v : EuclideanSpace ℝ (Fin N) := x - x₀
  set u : ℝ := t - t₀
  set a : EuclideanSpace ℝ (Fin N) := x' - x₀
  set b : ℝ := t' - t₀
  have ha_norm : ‖a‖ ^ 2 + b ^ 2 = R := by
    have : ‖a‖ = ‖x₀ - x'‖ := norm_sub_rev x' x₀
    rw [this]; nlinarith [hpass]
  have hD₀_pos : 0 < ‖v‖ ^ 2 + u ^ 2 := by
    by_contra hle
    push Not at hle
    have hv0 : ‖v‖ = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg u]
    have hu0 : u = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg u]
    exact hne (Prod.ext (sub_eq_zero.1 (norm_eq_zero.1 hv0)) (sub_eq_zero.1 hu0))
  have hx_y₁ : x - (x₀ + θ • (x' - x₀)) = v - θ • a := by simp only [v, a]; abel
  have ht_s₁ : t - (t₀ + θ * (t' - t₀)) = u - θ * b := by simp only [u, b]; ring
  have hx_x' : x - x' = v - a := by simp only [v, a]; abel
  have ht_t' : t - t' = u - b := by simp only [u, b]; ring
  have hexp₁ : ‖v - θ • a‖ ^ 2 + (u - θ * b) ^ 2 =
      (‖v‖ ^ 2 + u ^ 2) - 2 * θ * (⟪v, a⟫_ℝ + u * b) + θ ^ 2 * R := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hθ_pos.le, inner_smul_right]
    calc ‖v‖ ^ 2 - 2 * (θ * ⟪v, a⟫_ℝ) + (θ * ‖a‖) ^ 2 + (u - θ * b) ^ 2
        = (‖v‖ ^ 2 + u ^ 2) - 2 * θ * (⟪v, a⟫_ℝ + u * b) + θ ^ 2 * (‖a‖ ^ 2 + b ^ 2) := by ring
      _ = (‖v‖ ^ 2 + u ^ 2) - 2 * θ * (⟪v, a⟫_ℝ + u * b) + θ ^ 2 * R := by rw [ha_norm]
  have hexp : ‖v - a‖ ^ 2 + (u - b) ^ 2 =
      (‖v‖ ^ 2 + u ^ 2) - 2 * (⟪v, a⟫_ℝ + u * b) + R := by
    rw [norm_sub_sq_real]; linarith [ha_norm]
  rw [hx_y₁, ht_s₁, hexp₁] at hD₁
  rw [hx_x', ht_t', hexp]
  have hcomb : θ * ((‖v‖ ^ 2 + u ^ 2) - 2 * (⟪v, a⟫_ℝ + u * b) + R) =
      θ * R - (1 - θ) * (‖v‖ ^ 2 + u ^ 2) -
        (θ ^ 2 * R - ((‖v‖ ^ 2 + u ^ 2) - 2 * θ * (⟪v, a⟫_ℝ + u * b) + θ ^ 2 * R)) := by ring
  nlinarith [mul_pos (sub_pos.2 hθ_lt) hD₀_pos]

/-- Friedman's Gaussian barrier function used in the parabolic Hopf lemma. -/
private def hopfBarrier {N : ℕ} (M_c R₁ ρ s₁ : ℝ) (y₁ : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin N)) (s : ℝ) : ℝ :=
  let α : ℝ := (2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) / (4 * ρ ^ 2) + 1
  Real.exp (-α * (‖z - y₁‖ ^ 2 + (s - s₁) ^ 2)) - Real.exp (-α * R₁)

/-- Friedman's Gaussian barrier `w(x, t) = exp(-α (‖x - y₁‖² + (t - s₁)²)) - exp(-α R₁)` is
regular and satisfies the strict parabolic subsolution inequality `∂ₜw - Δₓw + M_c w < 0`
wherever `‖x - y₁‖² + (t - s₁)² ≤ R₁` and `‖x - y₁‖ ≥ ρ > 0`. -/
private lemma hopfBarrier_pde_neg {N : ℕ} {M_c R₁ ρ s₁ t : ℝ}
    {y₁ x : EuclideanSpace ℝ (Fin N)} (hMc : 0 ≤ M_c) (hR₁ : 0 < R₁) (hρ : 0 < ρ)
    (hball : ‖x - y₁‖ ^ 2 + (t - s₁) ^ 2 ≤ R₁) (hnorm : ρ ≤ ‖x - y₁‖) :
    ContDiffAt ℝ 2 (fun z ↦ hopfBarrier M_c R₁ ρ s₁ y₁ z t) x ∧
      DifferentiableAt ℝ (hopfBarrier M_c R₁ ρ s₁ y₁ x) t ∧
      deriv (hopfBarrier M_c R₁ ρ s₁ y₁ x) t -
        Δ (fun z ↦ hopfBarrier M_c R₁ ρ s₁ y₁ z t) x +
        M_c * hopfBarrier M_c R₁ ρ s₁ y₁ x t < 0 := by
  set α : ℝ := (2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) / (4 * ρ ^ 2) + 1
  have hα_ge : 1 ≤ α := by
    have : 0 ≤ (2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) / (4 * ρ ^ 2) := by positivity
    linarith
  have hα_pos : 0 < α := by linarith
  set E : ℝ := Real.exp (-α * (‖x - y₁‖ ^ 2 + (t - s₁) ^ 2))
  have hE_pos : 0 < E := Real.exp_pos _
  have hw_eq_x : (fun z ↦ hopfBarrier M_c R₁ ρ s₁ y₁ z t) = fun z ↦
      Real.exp (-α * (t - s₁) ^ 2) *
        (Real.exp (-α * ‖z - y₁‖ ^ 2) - Real.exp (-α * (R₁ - (t - s₁) ^ 2))) := by
    funext z
    simp only [hopfBarrier, α, mul_sub, ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring
  have hw_cd : ContDiffAt ℝ 2 (fun z ↦ hopfBarrier M_c R₁ ρ s₁ y₁ z t) x := by
    rw [hw_eq_x]
    exact (contDiff_const.mul
      ((contDiff_exp_neg_mul_norm_sq_sub α y₁).sub contDiff_const)).contDiffAt
  have hw_lap : Δ (fun z ↦ hopfBarrier M_c R₁ ρ s₁ y₁ z t) x =
      (4 * α ^ 2 * ‖x - y₁‖ ^ 2 - 2 * (N : ℝ) * α) * E := by
    rw [hw_eq_x, laplacian_mul_exp_sub_const]
    have hE_split : Real.exp (-α * (t - s₁) ^ 2) * Real.exp (-α * ‖x - y₁‖ ^ 2) = E := by
      simp only [E, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-α * (t - s₁) ^ 2) * (4 * α ^ 2 * ‖x - y₁‖ ^ 2 - 2 * (N : ℝ) * α) *
          Real.exp (-α * ‖x - y₁‖ ^ 2)
        = (4 * α ^ 2 * ‖x - y₁‖ ^ 2 - 2 * (N : ℝ) * α) *
            (Real.exp (-α * (t - s₁) ^ 2) * Real.exp (-α * ‖x - y₁‖ ^ 2)) := by ring
      _ = (4 * α ^ 2 * ‖x - y₁‖ ^ 2 - 2 * (N : ℝ) * α) * E := by rw [hE_split]
  have hw_hasDeriv : HasDerivAt (hopfBarrier M_c R₁ ρ s₁ y₁ x) (-2 * α * (t - s₁) * E) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - s₁) 1 t := (hasDerivAt_id t).sub_const s₁
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - s₁) ^ 2) (2 * (t - s₁)) t := by
      have h := hsub.fun_pow 2
      refine h.congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun s : ℝ ↦ -α * (‖x - y₁‖ ^ 2 + (s - s₁) ^ 2))
        (-2 * α * (t - s₁)) t := by
      have h := ((hasDerivAt_const t (‖x - y₁‖ ^ 2)).fun_add hsq).const_mul (-α)
      refine h.congr_deriv ?_
      ring
    have h2 : HasDerivAt (hopfBarrier M_c R₁ ρ s₁ y₁ x)
        (Real.exp (-α * (‖x - y₁‖ ^ 2 + (t - s₁) ^ 2)) * (-2 * α * (t - s₁))) t :=
      ((Real.hasDerivAt_exp _).comp t h1).sub_const (Real.exp (-α * R₁))
    refine h2.congr_deriv ?_
    simp only [E]; ring
  refine ⟨hw_cd, hw_hasDeriv.differentiableAt, ?_⟩
  rw [hw_hasDeriv.deriv, hw_lap]
  have hts_le : |t - s₁| ≤ Real.sqrt R₁ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hR₁.le]
    nlinarith [sq_nonneg ‖x - y₁‖, hball]
  have hneg_ts : -(t - s₁) ≤ Real.sqrt R₁ := by linarith [(abs_le.1 hts_le).1]
  have hnorm_sq : ρ ^ 2 ≤ ‖x - y₁‖ ^ 2 := pow_le_pow_left₀ hρ.le hnorm 2
  have hα_quad : 2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1 ≤ 4 * α * ρ ^ 2 := by
    have h1 : 4 * α * ρ ^ 2 = (2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) + 4 * ρ ^ 2 := by
      simp only [α]; field_simp [hρ.ne']
    nlinarith [sq_pos_of_pos hρ]
  have hbracket :
      -2 * α * (t - s₁) - (4 * α ^ 2 * ‖x - y₁‖ ^ 2 - 2 * (N : ℝ) * α) + M_c < 0 := by
    have h1 : -2 * α * (t - s₁) ≤ 2 * α * Real.sqrt R₁ := by nlinarith
    have h2 : 4 * α ^ 2 * ρ ^ 2 ≤ 4 * α ^ 2 * ‖x - y₁‖ ^ 2 := by nlinarith [sq_nonneg α]
    have h3 : α * (2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) ≤ 4 * α ^ 2 * ρ ^ 2 := by nlinarith
    have h4 : M_c + 1 ≤ α * (M_c + 1) := by nlinarith
    linarith
  have hE₁_pos : 0 < Real.exp (-α * R₁) := Real.exp_pos _
  have hmain :
      (-2 * α * (t - s₁) - (4 * α ^ 2 * ‖x - y₁‖ ^ 2 - 2 * (N : ℝ) * α) + M_c) * E < 0 :=
    mul_neg_of_neg_of_pos hbracket hE_pos
  have hw_eq : hopfBarrier M_c R₁ ρ s₁ y₁ x t = E - Real.exp (-α * R₁) := rfl
  rw [hw_eq]
  nlinarith [mul_nonneg hMc hE₁_pos.le]

/-- **Parabolic Hopf lemma.** Let `Ω ⊂ ℝᴺ` be an open set with `interior (closure Ω) = Ω`,
`x₀ ∈ frontier Ω`, and `z` be continuous on `closure Ω × [t₁, t₂]`, nonnegative there, with
`z x₀ t₀ = 0`. Suppose that on the intersection of `Ω × (t₁, t₂)` with the space-time
neighborhood `‖x - x₀‖² + (t - t₀)² < R₀²`, `z` is strictly positive, `C²` in space,
differentiable in time, and satisfies `∂ₜz - Δz - c z ≥ 0` with `c` bounded on `Ω × (t₁, t₂)`.
If there is a space-time sphere `‖x - x'‖² + (t - t')² < R` contained in
`closure Ω × [t₁, t₂]` whose boundary passes through `(x₀, t₀)`, and the one-sided derivative
of `z` at `(x₀, t₀)` along the outward unit normal `n = ‖x₀ - x'‖⁻¹ • (x₀ - x')` exists, then
`x₀ ≠ x'`, `t₀ ∈ (t₁, t₂)`, and this outward normal derivative is strictly negative. -/
theorem derivWithin_neg_of_parabolic_subsolution_boundary_min {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    (h_int_cl : interior (closure Ω) = Ω)
    {t₁ t₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω)
    {t₀ R₀ : ℝ} (hR₀ : 0 < R₀) {x' : EuclideanSpace ℝ (Fin N)} {t' R : ℝ} (hR : 0 < R)
    {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure Ω ×ˢ Icc t₁ t₂))
    (hz_zero : z x₀ t₀ = 0)
    (hz_nonneg : ∀ x ∈ closure Ω, ∀ t ∈ Icc t₁ t₂, 0 ≤ z x t)
    (hz_pos : ∀ x ∈ Ω, ∀ t ∈ Ioo t₁ t₂, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 → 0 < z x t)
    (hz_x : ∀ x ∈ Ω, ∀ t ∈ Ioo t₁ t₂, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 →
      ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ Ω, ∀ t ∈ Ioo t₁ t₂, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 →
      DifferentiableAt ℝ (z x) t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ Ω, ∀ t ∈ Ioo t₁ t₂, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioo t₁ t₂, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 →
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    (hpass : ‖x₀ - x'‖ ^ 2 + (t₀ - t') ^ 2 = R)
    (hS : ∀ x t, ‖x - x'‖ ^ 2 + (t - t') ^ 2 < R → x ∈ closure Ω ∧ t ∈ Icc t₁ t₂)
    (hz_ndiff : DifferentiableWithinAt ℝ
      (fun s : ℝ ↦ z (x₀ + s • (‖x₀ - x'‖⁻¹ • (x₀ - x'))) t₀) (Iic 0) 0) :
    x₀ ≠ x' ∧ t₀ ∈ Ioo t₁ t₂ ∧
      derivWithin (fun s : ℝ ↦ z (x₀ + s • (‖x₀ - x'‖⁻¹ • (x₀ - x'))) t₀) (Iic 0) 0 < 0 := by
  obtain ⟨M_c, hMc, hcb⟩ := hc_bdd
  -- The open space-time ball `S` lies in `interior (closure Ω ×ˢ Icc t₁ t₂) = Ω ×ˢ Ioo t₁ t₂`.
  let S : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
    {p | ‖p.1 - x'‖ ^ 2 + (p.2 - t') ^ 2 < R}
  have hS_open : IsOpen S :=
    isOpen_lt (((continuous_fst.sub continuous_const).norm.pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const
  have hS_sub : S ⊆ interior (closure Ω ×ˢ Icc t₁ t₂) :=
    interior_maximal (fun p hp ↦ hS p.1 p.2 hp) hS_open
  have hS_int : ∀ x t, ‖x - x'‖ ^ 2 + (t - t') ^ 2 < R → x ∈ Ω ∧ t ∈ Ioo t₁ t₂ := by
    intro x t hxt
    have hmem : (x, t) ∈ interior (closure Ω ×ˢ Icc t₁ t₂) := hS_sub hxt
    rw [interior_prod_eq, h_int_cl, interior_Icc] at hmem
    exact hmem
  have hx'_Ω : x' ∈ Ω := (hS_int x' t' (by simpa using hR)).1
  have hx₀_not_Ω : x₀ ∉ Ω := by
    have h := hΩ_open.frontier_eq
    rw [h] at hx₀
    exact hx₀.2
  have hx₀_ne : x₀ ≠ x' := fun h ↦ hx₀_not_Ω (h ▸ hx'_Ω)
  have hx₀_norm_pos : 0 < ‖x₀ - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hx₀_ne)
  have ht₀_Ioo : t₀ ∈ Ioo t₁ t₂ := by
    have hlt : (t₀ - t') ^ 2 < R := by nlinarith [sq_pos_of_pos hx₀_norm_pos]
    exact (hS_int x' t₀ (by simpa using hlt)).2
  refine ⟨hx₀_ne, ht₀_Ioo, ?_⟩
  -- Shrink the touching sphere around `(x₀, t₀)` so it lies inside the neighborhood `V`.
  set θ : ℝ := min (1 / 2) (R₀ / (4 * Real.sqrt R))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hR₀ (by positivity))
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set y₁ : EuclideanSpace ℝ (Fin N) := x₀ + θ • (x' - x₀)
  set s₁ : ℝ := t₀ + θ * (t' - t₀)
  set R₁ : ℝ := θ ^ 2 * R
  have hR₁_pos : 0 < R₁ := by positivity
  have hx₀_sub_y₁ : x₀ - y₁ = θ • (x₀ - x') := by
    simp only [y₁]; rw [smul_sub, smul_sub]; abel
  have ht₀_sub_s₁ : t₀ - s₁ = θ * (t₀ - t') := by simp only [s₁]; ring
  have hpass₁ : ‖x₀ - y₁‖ ^ 2 + (t₀ - s₁) ^ 2 = R₁ := by
    rw [hx₀_sub_y₁, ht₀_sub_s₁, norm_smul, Real.norm_of_nonneg hθ_pos.le, mul_pow, mul_pow,
      ← mul_add, hpass]
  -- Define the compact lens `A` around `(x₀, t₀)` where `‖x - y₁‖ ≥ ρ > 0`.
  set d : ℝ := ‖x₀ - y₁‖
  have hd_eq : d = θ * ‖x₀ - x'‖ := by
    simp only [d, hx₀_sub_y₁, norm_smul, Real.norm_of_nonneg hθ_pos.le]
  have hd_pos : 0 < d := by rw [hd_eq]; exact mul_pos hθ_pos hx₀_norm_pos
  set r₂ : ℝ := min (R₀ / 2) (d / 2)
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hR₀) (half_pos hd_pos)
  set ρ : ℝ := d / 2
  have hρ_pos : 0 < ρ := half_pos hd_pos
  set A : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
    {p | ‖p.1 - y₁‖ ^ 2 + (p.2 - s₁) ^ 2 ≤ R₁ ∧ ‖p.1 - x₀‖ ^ 2 + (p.2 - t₀) ^ 2 ≤ r₂ ^ 2}
  have hA_closed : IsClosed A :=
    (isClosed_le (((continuous_fst.sub continuous_const).norm.pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const).inter
      (isClosed_le (((continuous_fst.sub continuous_const).norm.pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)) continuous_const)
  have hA_compact : IsCompact A :=
    ((isCompact_closedBall x₀ r₂).prod
      (isCompact_Icc (a := t₀ - r₂) (b := t₀ + r₂))).of_isClosed_subset
      hA_closed fun p hp ↦ by
        have h1 : ‖p.1 - x₀‖ ≤ r₂ := by
          nlinarith [sq_nonneg ‖p.1 - x₀‖, sq_nonneg (p.2 - t₀), norm_nonneg (p.1 - x₀), hp.2]
        have h2 : |p.2 - t₀| ≤ r₂ := by
          rw [← sq_le_sq₀ (abs_nonneg _) hr₂_pos.le, sq_abs]
          nlinarith [sq_nonneg ‖p.1 - x₀‖, hp.2]
        exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact h1,
          by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
  have hA_sub_cl : A ⊆ closure Ω ×ˢ Icc t₁ t₂ := by
    intro ⟨x, t⟩ hp
    by_cases heq : (x, t) = (x₀, t₀)
    · cases heq
      exact ⟨frontier_subset_closure hx₀, ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩
    · exact hS x t (shrunken_spacetime_sphere_subset hθ_pos hθ_lt_one hpass hp.1 heq)
  have hA_in_V : ∀ p ∈ A, ‖p.1 - x₀‖ ^ 2 + (p.2 - t₀) ^ 2 < R₀ ^ 2 := by
    intro p hp
    have hr₂_le : r₂ ≤ R₀ / 2 := min_le_left _ _
    have hsq : r₂ ^ 2 ≤ (R₀ / 2) ^ 2 := pow_le_pow_left₀ hr₂_pos.le hr₂_le 2
    have hlt : (R₀ / 2) ^ 2 < R₀ ^ 2 := by nlinarith [sq_pos_of_pos hR₀]
    exact hp.2.trans_lt (hsq.trans_lt hlt)
  have hA_sub_SV : ∀ p ∈ A, p ≠ (x₀, t₀) →
      p.1 ∈ Ω ∧ p.2 ∈ Ioo t₁ t₂ ∧ ‖p.1 - x₀‖ ^ 2 + (p.2 - t₀) ^ 2 < R₀ ^ 2 := by
    intro p hp hne
    obtain ⟨hxΩ, htIoo⟩ :=
      hS_int p.1 p.2 (shrunken_spacetime_sphere_subset hθ_pos hθ_lt_one hpass hp.1 hne)
    exact ⟨hxΩ, htIoo, hA_in_V p hp⟩
  have hA_norm_ge : ∀ p ∈ A, ρ ≤ ‖p.1 - y₁‖ := by
    intro p hp
    have hx_le : ‖p.1 - x₀‖ ≤ ρ := by
      have h1 : ‖p.1 - x₀‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith [sq_nonneg (p.2 - t₀), hp.2]
      have h2 : ‖p.1 - x₀‖ ≤ r₂ := by nlinarith [norm_nonneg (p.1 - x₀)]
      exact h2.trans (min_le_right _ _)
    have htri : d ≤ ‖p.1 - y₁‖ + ‖p.1 - x₀‖ := by
      calc d = ‖(p.1 - y₁) - (p.1 - x₀)‖ := by simp only [d]; congr 1; abel
        _ ≤ ‖p.1 - y₁‖ + ‖p.1 - x₀‖ := norm_sub_le _ _
    simp only [ρ] at hx_le ⊢
    linarith
  -- Construct Friedman's Gaussian barrier `w`.
  set α : ℝ := (2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) / (4 * ρ ^ 2) + 1
  have hα_pos : 0 < α := by
    have : 0 ≤ (2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) / (4 * ρ ^ 2) := by positivity
    linarith
  set w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := hopfBarrier M_c R₁ ρ s₁ y₁
  have hw_cont : Continuous (Function.uncurry w) := by
    have heq : Function.uncurry w = fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        Real.exp (-α * (‖p.1 - y₁‖ ^ 2 + (p.2 - s₁) ^ 2)) - Real.exp (-α * R₁) := by
      funext p; simp only [Function.uncurry, w, hopfBarrier, α]
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_fst.sub continuous_const).norm.pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)))).sub continuous_const
  have hw_le_one : ∀ x t, w x t ≤ 1 := by
    intro x t
    dsimp only [w, hopfBarrier]
    have h1 : Real.exp (-((2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) / (4 * ρ ^ 2) + 1) *
        (‖x - y₁‖ ^ 2 + (t - s₁) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x - y₁‖, sq_nonneg (t - s₁)])
    linarith [Real.exp_pos (-((2 * Real.sqrt R₁ + 2 * (N : ℝ) + M_c + 1) / (4 * ρ ^ 2) + 1) * R₁)]
  -- Choose `ε > 0` so `z ≥ ε w` on the cap `K₂ = A ∩ {D₀ = r₂²}`.
  set K₂ : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
    {p ∈ A | ‖p.1 - x₀‖ ^ 2 + (p.2 - t₀) ^ 2 = r₂ ^ 2}
  have hK₂_closed : IsClosed K₂ :=
    hA_closed.inter (isClosed_eq (((continuous_fst.sub continuous_const).norm.pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const)
  have hK₂_compact : IsCompact K₂ := hA_compact.of_isClosed_subset hK₂_closed fun _ hp ↦ hp.1
  have hε_exists : ∃ ε > 0, ∀ p ∈ K₂, ε * w p.1 p.2 ≤ z p.1 p.2 := by
    by_cases hne : K₂.Nonempty
    · obtain ⟨p₂, hp₂, hmin₂⟩ :=
        hK₂_compact.exists_isMinOn hne (hz_cont.mono (fun _ hp ↦ hA_sub_cl hp.1))
      have hp₂_ne : p₂ ≠ (x₀, t₀) := by
        intro heq
        have hD := hp₂.2
        rw [heq] at hD
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] at hD
        linarith [sq_pos_of_pos hr₂_pos]
      obtain ⟨hx₂, ht₂, hV₂⟩ := hA_sub_SV p₂ hp₂.1 hp₂_ne
      have hm₂_pos : 0 < z p₂.1 p₂.2 := hz_pos p₂.1 hx₂ p₂.2 ht₂ hV₂
      refine ⟨z p₂.1 p₂.2 / 2, half_pos hm₂_pos, fun p hp ↦ ?_⟩
      have hz_ge : z p₂.1 p₂.2 ≤ z p.1 p.2 := isMinOn_iff.1 hmin₂ p hp
      have hw_le : w p.1 p.2 ≤ 1 := hw_le_one p.1 p.2
      nlinarith
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun p hp ↦ by rw [hne] at hp; exact hp.elim⟩
  obtain ⟨ε, hε_pos, hε_K₂⟩ := hε_exists
  -- Prove `ε * w ≤ z` on all of `A` by testing a minimizer of `z - ε w`.
  have hcomp_A : ∀ p ∈ A, ε * w p.1 p.2 ≤ z p.1 p.2 := by
    have hdiff_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        Function.uncurry z p - ε * Function.uncurry w p) A :=
      (hz_cont.mono hA_sub_cl).sub (continuousOn_const.mul hw_cont.continuousOn)
    have hx₀_mem_A : (x₀, t₀) ∈ A := ⟨hpass₁.le, by simp [sq_nonneg]⟩
    obtain ⟨⟨x, t⟩, hpA, hminA⟩ := hA_compact.exists_isMinOn ⟨(x₀, t₀), hx₀_mem_A⟩ hdiff_cont
    have hmin_le : ∀ p ∈ A, z x t - ε * w x t ≤ z p.1 p.2 - ε * w p.1 p.2 :=
      fun p hp ↦ isMinOn_iff.1 hminA p hp
    have hmin_nonneg : 0 ≤ z x t - ε * w x t := by
      by_contra hlt
      push Not at hlt
      rcases hpA.1.eq_or_lt with hD₁_eq | hD₁_lt
      · have hw0 : w x t = 0 := by
          dsimp only [w, hopfBarrier]
          change Real.exp (-α * (‖(x, t).1 - y₁‖ ^ 2 + ((x, t).2 - s₁) ^ 2)) -
              Real.exp (-α * R₁) = 0
          rw [hD₁_eq, sub_self]
        have hcl := hA_sub_cl hpA
        have hz0 : 0 ≤ z x t := hz_nonneg x hcl.1 t hcl.2
        rw [hw0, mul_zero, sub_zero] at hlt
        linarith
      rcases hpA.2.eq_or_lt with hD₀_eq | hD₀_lt
      · linarith [hε_K₂ (x, t) ⟨hpA, hD₀_eq⟩]
      -- Interior point of `A`: `D₁ < R₁` and `D₀ < r₂²`.
      have hp_ne : (x, t) ≠ (x₀, t₀) := by
        intro heq; rw [heq] at hD₁_lt; exact hD₁_lt.ne hpass₁
      obtain ⟨hxΩ, htIoo, hV⟩ := hA_sub_SV (x, t) hpA hp_ne
      obtain ⟨hw_cd, hw_diff, hw_pde⟩ :=
        hopfBarrier_pde_neg hMc hR₁_pos hρ_pos hpA.1 (hA_norm_ge (x, t) hpA)
      change ContDiffAt ℝ 2 (fun y ↦ w y t) x at hw_cd
      change DifferentiableAt ℝ (w x) t at hw_diff
      change deriv (w x) t - Δ (fun y ↦ w y t) x + M_c * w x t < 0 at hw_pde
      have hA_nhds : A ∈ 𝓝 (x, t) := by
        have hopen : IsOpen {p : EuclideanSpace ℝ (Fin N) × ℝ |
            ‖p.1 - y₁‖ ^ 2 + (p.2 - s₁) ^ 2 < R₁ ∧ ‖p.1 - x₀‖ ^ 2 + (p.2 - t₀) ^ 2 < r₂ ^ 2} :=
          (isOpen_lt (((continuous_fst.sub continuous_const).norm.pow 2).add
            ((continuous_snd.sub continuous_const).pow 2)) continuous_const).inter
            (isOpen_lt (((continuous_fst.sub continuous_const).norm.pow 2).add
              ((continuous_snd.sub continuous_const).pow 2)) continuous_const)
        exact Filter.mem_of_superset (hopen.mem_nhds ⟨hD₁_lt, hD₀_lt⟩) fun p hp ↦ ⟨hp.1.le, hp.2.le⟩
      have hloc_x : IsLocalMin (fun y ↦ z y t - ε * w y t) x := by
        have hx_nhds : {y | (y, t) ∈ A} ∈ 𝓝 x :=
          (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hA_nhds
        exact Filter.eventually_of_mem hx_nhds fun y hy ↦ hmin_le (y, t) hy
      have hloc_t : IsLocalMin (fun s ↦ z x s - ε * w x s) t := by
        have ht_nhds : {s | (x, s) ∈ A} ∈ 𝓝 t :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hA_nhds
        exact Filter.eventually_of_mem ht_nhds fun s hs ↦ hmin_le (x, s) hs
      have hderiv_zero : deriv (fun s ↦ z x s - ε * w x s) t = 0 := hloc_t.deriv_eq_zero
      have hlap_nonneg : 0 ≤ Δ (fun y ↦ z y t - ε * w y t) x :=
        TauCeti.laplacian_nonneg_of_isLocalMin
          ((hz_x x hxΩ t htIoo hV).sub (contDiffAt_const.mul hw_cd)) hloc_x
      have hd_sub : deriv (fun s ↦ z x s - ε * w x s) t =
          deriv (z x) t - ε * deriv (w x) t := by
        have h := ((hz_t x hxΩ t htIoo hV).hasDerivAt.fun_sub
          (hw_diff.hasDerivAt.const_mul ε)).deriv
        simpa only [smul_eq_mul] using h
      have hlap_sub : Δ (fun y ↦ z y t - ε * w y t) x =
          Δ (fun y ↦ z y t) x - ε * Δ (fun y ↦ w y t) x := by
        let fz : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ z y t
        let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ w y t
        have hfz : ContDiffAt ℝ 2 fz x := hz_x x hxΩ t htIoo hV
        have hfw : ContDiffAt ℝ 2 fw x := hw_cd
        have hsub_eq : (fun y ↦ z y t - ε * w y t) = fz - (ε • fw) := by
          funext y; simp [fz, fw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hsm_cd : ContDiffAt ℝ 2 (ε • fw) x := contDiffAt_const.smul hfw
        rw [hsub_eq, hfz.laplacian_sub hsm_cd, laplacian_smul ε hfw, smul_eq_mul]
      have hz_pos_pt : 0 < z x t := hz_pos x hxΩ t htIoo hV
      have hc_ge : -M_c ≤ c x t := (abs_le.1 (hcb x hxΩ t htIoo)).1
      have hpde_z : deriv (z x) t - Δ (fun y ↦ z y t) x + M_c * z x t ≥ 0 := by
        have hmul : 0 ≤ (c x t + M_c) * z x t := mul_nonneg (by linarith) hz_pos_pt.le
        linarith [hpde x hxΩ t htIoo hV]
      have hMc_mul : M_c * (z x t - ε * w x t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMc hlt.le
      have hε_pde : ε * (deriv (w x) t - Δ (fun y ↦ w y t) x + M_c * w x t) < 0 :=
        mul_neg_of_pos_of_neg hε_pos hw_pde
      linarith
    intro p hp
    linarith [hmin_nonneg.trans (hmin_le p hp)]
  -- Differentiate the inequality `ε * w(x₀ + s n, t₀) ≤ z(x₀ + s n, t₀)` from the left at `s = 0`.
  set n : EuclideanSpace ℝ (Fin N) := ‖x₀ - x'‖⁻¹ • (x₀ - x')
  have hn_norm : ‖n‖ = 1 := by
    simp only [n, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx₀_norm_pos.le),
      inv_mul_cancel₀ hx₀_norm_pos.ne']
  have hx₀_y₁_eq : x₀ - y₁ = d • n := by
    rw [hx₀_sub_y₁, hd_eq]
    simp only [n, smul_smul, mul_assoc, mul_inv_cancel₀ hx₀_norm_pos.ne', mul_one]
  set δ₀ : ℝ := min r₂ d
  have hδ₀_pos : 0 < δ₀ := lt_min hr₂_pos hd_pos
  have hray_w : ∀ s : ℝ,
      w (x₀ + s • n) t₀ = Real.exp (-α * (R₁ + 2 * d * s + s ^ 2)) - Real.exp (-α * R₁) := by
    intro s
    have h1 : ‖x₀ + s • n - y₁‖ ^ 2 = (d + s) ^ 2 := by
      have hsub : x₀ + s • n - y₁ = (d + s) • n := by
        rw [add_smul, ← hx₀_y₁_eq]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, hn_norm, mul_one, sq_abs]
    have h2 : (d + s) ^ 2 + (t₀ - s₁) ^ 2 = R₁ + 2 * d * s + s ^ 2 := by
      have hp : d ^ 2 + (t₀ - s₁) ^ 2 = R₁ := hpass₁
      linarith [show (d + s) ^ 2 = d ^ 2 + 2 * d * s + s ^ 2 by ring]
    simp only [w, hopfBarrier, h1, h2]
    rfl
  have hray_mem : ∀ s ∈ Icc (-δ₀) 0, (x₀ + s • n, t₀) ∈ A := by
    intro s hs
    have hs_nonpos : s ≤ 0 := hs.2
    have h1 : ‖x₀ + s • n - y₁‖ ^ 2 + (t₀ - s₁) ^ 2 ≤ R₁ := by
      have hsub : x₀ + s • n - y₁ = (d + s) • n := by
        rw [add_smul, ← hx₀_y₁_eq]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, hn_norm, mul_one, sq_abs]
      have h2 : d ^ 2 + (t₀ - s₁) ^ 2 = R₁ := hpass₁
      have h3 : -d ≤ s := by linarith [hs.1, min_le_right r₂ d]
      nlinarith
    have h2 : ‖x₀ + s • n - x₀‖ ^ 2 + (t₀ - t₀) ^ 2 ≤ r₂ ^ 2 := by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hn_norm, mul_one, sq_abs,
        sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have h3 : -r₂ ≤ s := by linarith [hs.1, min_le_left r₂ d]
      nlinarith
    exact ⟨h1, h2⟩
  have hw_ray_deriv : HasDerivAt (fun s : ℝ ↦ w (x₀ + s • n) t₀)
      (-2 * α * d * Real.exp (-α * R₁)) 0 := by
    rw [funext hray_w]
    have hpoly : HasDerivAt (fun s : ℝ ↦ -α * (R₁ + 2 * d * s + s ^ 2)) (-2 * α * d) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ R₁ + 2 * d * s) (2 * d) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) R₁).fun_add
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * d))
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
      exact ((hlin.fun_add hsq).const_mul (-α)).congr_deriv (by ring)
    refine (hpoly.exp.sub_const (Real.exp (-α * R₁))).congr_deriv ?_
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring
  have hg_locmin : IsLocalMinOn (fun s : ℝ ↦ z (x₀ + s • n) t₀ - ε * w (x₀ + s • n) t₀)
      (Iic 0) 0 := by
    have hw0 : w x₀ t₀ = 0 := by simp only [w, hopfBarrier, d] at hpass₁ ⊢; rw [hpass₁, sub_self]
    refine Filter.mem_of_superset (Icc_mem_nhdsLE (neg_lt_zero.2 hδ₀_pos)) fun s hs ↦ ?_
    change z (x₀ + (0 : ℝ) • n) t₀ - ε * w (x₀ + (0 : ℝ) • n) t₀ ≤
      z (x₀ + s • n) t₀ - ε * w (x₀ + s • n) t₀
    simp only [zero_smul, add_zero, hz_zero, hw0, mul_zero, sub_self]
    linarith [hcomp_A (x₀ + s • n, t₀) (hray_mem s hs)]
  have hg_deriv : HasDerivWithinAt (fun s : ℝ ↦ z (x₀ + s • n) t₀ - ε * w (x₀ + s • n) t₀)
      (derivWithin (fun s : ℝ ↦ z (x₀ + s • n) t₀) (Iic 0) 0 -
        ε * (-2 * α * d * Real.exp (-α * R₁))) (Iic 0) 0 :=
    hz_ndiff.hasDerivWithinAt.sub (hw_ray_deriv.const_mul ε).hasDerivWithinAt
  linarith [hg_locmin.hasDerivWithinAt_Iic_nonpos hg_deriv,
    (by positivity : 0 < 2 * ε * α * d * Real.exp (-α * R₁))]

/-- **Parabolic Hopf lemma on `[0, T]`.** Specialization of
`derivWithin_neg_of_parabolic_subsolution_boundary_min` to a time cylinder `closure Ω × [0, T]`. -/
theorem derivWithin_neg_of_parabolic_subsolution_boundary_min_Icc_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    (h_int_cl : interior (closure Ω) = Ω)
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω)
    {t₀ R₀ : ℝ} (hR₀ : 0 < R₀) {x' : EuclideanSpace ℝ (Fin N)} {t' R : ℝ} (hR : 0 < R)
    {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure Ω ×ˢ Icc 0 T))
    (hz_zero : z x₀ t₀ = 0)
    (hz_nonneg : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ z x t)
    (hz_pos : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 → 0 < z x t)
    (hz_x : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 →
      ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 →
      DifferentiableAt ℝ (z x) t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 →
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    (hpass : ‖x₀ - x'‖ ^ 2 + (t₀ - t') ^ 2 = R)
    (hS : ∀ x t, ‖x - x'‖ ^ 2 + (t - t') ^ 2 < R → x ∈ closure Ω ∧ t ∈ Icc 0 T)
    (hz_ndiff : DifferentiableWithinAt ℝ
      (fun s : ℝ ↦ z (x₀ + s • (‖x₀ - x'‖⁻¹ • (x₀ - x'))) t₀) (Iic 0) 0) :
    x₀ ≠ x' ∧ t₀ ∈ Ioo 0 T ∧
      derivWithin (fun s : ℝ ↦ z (x₀ + s • (‖x₀ - x'‖⁻¹ • (x₀ - x'))) t₀) (Iic 0) 0 < 0 :=
  derivWithin_neg_of_parabolic_subsolution_boundary_min hΩ_open h_int_cl hx₀ hR₀ hR
    hz_cont hz_zero hz_nonneg hz_pos hz_x hz_t hc_bdd hpde hpass hS hz_ndiff

end Papers.arxiv_2409_05366
