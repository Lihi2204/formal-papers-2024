module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Potts, "Aggregation-diffusion
   in heterogeneous environments", arXiv:2409.10147 (v1), https://arxiv.org/abs/2409.10147v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10147.Model

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Energy Functionals, Dissipation Laws, and Mass Conservation

Formalizes the Lyapunov energy functionals, energy dissipation identities, non-increasing energy
properties, steady-state zero-dissipation properties, and total population mass conservation for
the non-dimensionalised 1D aggregation-diffusion PDEs from Sections 2 and 3 of Jonathan R. Potts,
"Aggregation-diffusion in heterogeneous environments" (`arXiv:2409.10147v1`).

## Main declarations

- `laplaceEnergy`: corrected energy functional $E_1[u]$ for the Laplace aggregation-diffusion
  equation (`eq:aggdiffnd`), replacing the misprinted $(1 - \gamma) u$ coefficient in
  Equation (`eq:energy`) with $u$.
- `laplaceEnergyPrinted`: printed energy functional $E_1^{\mathrm{print}}[u]$ from
  Equation (`eq:energy`), with `laplaceEnergyPrinted_sub_laplaceEnergy` quantifying the difference.
- `fourthOrderEnergy`: energy functional $E_2[u]$ for the fourth-order equation (`eq:adfond`) from
  Equation (`eq:energy2`).
- `integral_mul_deriv_eq_neg_integral_deriv_mul`, `integral_mul_nonlocalConv_symm`, and
  `integral_mul_iteratedDeriv_two_symm`: integration-by-parts and kernel/operator symmetry lemmas on
  compactly supported smooth functions.
- `laplaceEnergy_hasDerivAt`, `laplaceEnergy_deriv`, `laplaceEnergy_deriv_nonpos`, and
  `laplaceEnergy_deriv_eq_zero_of_steadyState`: dissipation law (`eq:energy_change`) for $E_1$.
- `fourthOrderEnergy_hasDerivAt`, `fourthOrderEnergy_deriv`, `fourthOrderEnergy_deriv_nonpos`, and
  `fourthOrderEnergy_deriv_eq_zero_of_steadyState`: dissipation law (`eq:energy_change2`) for $E_2$.
- `totalMass_deriv_zero_laplace` and `totalMass_deriv_zero_fourthOrder`: conservation of total mass
  (`eq:p`) along compactly supported smooth solutions.

## Source correspondence

- `adh_potts.tex`, Section 2 (`sec:model`, lines 196–200):
  Equation (`eq:p`).
- Section 3 (`sec:ssem`, lines 297–320): Equations (`eq:energy`), (`eq:energy_change`),
  (`eq:energy2`), and (`eq:energy_change2`).

## Formalization Notes

- In Section 3 (`eq:energy`, line 300), $E_1[u]$ is printed with leading term $(1 - \gamma) u$
  inside the bracket rather than $u$. Under the printed formula, $\mathrm{d}E_1/\mathrm{d}t$ would
  acquire an extra $-2\gamma \int u u_t\,\mathrm{d}x$ term instead of Equation (`eq:energy_change`).
  `laplaceEnergy` formalizes the corrected functional $E_1[u]$ satisfying Equation
  (`eq:energy_change`) and Appendix A (line 612), while `laplaceEnergyPrinted` records the printed
  expression.
-/

namespace Papers.arxiv_2409_10147

open MeasureTheory Set

public section

/-! ### Energy Functionals (`eq:energy` and `eq:energy2`) -/

/-- Repaired energy functional
$E_1[u] = \int_{-\infty}^\infty u(x)[u(x) - 2A(x) - \gamma(K_m \ast u)(x)]\,\mathrm{d}x$
for the non-dimensionalised Laplace aggregation-diffusion equation (`eq:aggdiffnd`), correcting
the $(1 - \gamma) u$ coefficient printed in Equation (`eq:energy`). -/
noncomputable def laplaceEnergy (γ m : ℝ) (A u : ℝ → ℝ) : ℝ :=
  ∫ x, u x * (u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x)

theorem laplaceEnergy_def (γ m : ℝ) (A u : ℝ → ℝ) :
    laplaceEnergy γ m A u =
      ∫ x, u x * (u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x) := by
  unfold laplaceEnergy; rfl

/-- Printed energy functional
$E_1^{\mathrm{print}}[u] = \int_{-\infty}^\infty u(x)[(1 - \gamma)u(x) - 2A(x) -
\gamma(K_m \ast u)(x)]\,\mathrm{d}x$
as written in Equation (`eq:energy`). -/
noncomputable def laplaceEnergyPrinted (γ m : ℝ) (A u : ℝ → ℝ) : ℝ :=
  ∫ x, u x * ((1 - γ) * u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x)

theorem laplaceEnergyPrinted_def (γ m : ℝ) (A u : ℝ → ℝ) :
    laplaceEnergyPrinted γ m A u =
      ∫ x, u x * ((1 - γ) * u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x) := by
  unfold laplaceEnergyPrinted; rfl

/-- Energy functional
$E_2[u] = \int_{-\infty}^\infty u(x)[(1 - \gamma)u(x) - 2A(x) -
\frac{\gamma\sigma^2}{2}\partial_x^2 u(x)]\,\mathrm{d}x$
for the non-dimensionalised fourth-order equation (`eq:adfond`), from Equation (`eq:energy2`). -/
noncomputable def fourthOrderEnergy (γ sigma : ℝ) (A u : ℝ → ℝ) : ℝ :=
  ∫ x, u x * ((1 - γ) * u x - 2 * A x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x)

theorem fourthOrderEnergy_def (γ sigma : ℝ) (A u : ℝ → ℝ) :
    fourthOrderEnergy γ sigma A u =
      ∫ x, u x * ((1 - γ) * u x - 2 * A x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x) := by
  unfold fourthOrderEnergy; rfl

/-- Difference between the printed functional (`eq:energy`) and the corrected energy functional:
$E_1^{\mathrm{print}}[u] - E_1[u] = -\gamma \int_{-\infty}^\infty u(x)^2\,\mathrm{d}x$. -/
theorem laplaceEnergyPrinted_sub_laplaceEnergy {γ m : ℝ} {A u : ℝ → ℝ}
    (hu_sq : Integrable (fun x ↦ u x ^ 2)) (huA : Integrable (fun x ↦ u x * A x))
    (huK : Integrable (fun x ↦ u x * nonlocalConv (laplaceKernel m) u x)) :
    laplaceEnergyPrinted γ m A u - laplaceEnergy γ m A u = -γ * ∫ x, u x ^ 2 := by
  rw [laplaceEnergyPrinted_def, laplaceEnergy_def]
  have hint1 : Integrable (fun x ↦
      u x * ((1 - γ) * u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x)) := by
    rw [show (fun x ↦ u x * ((1 - γ) * u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x)) =
      fun x ↦ (1 - γ) * u x ^ 2 - 2 * (u x * A x) -
        γ * (u x * nonlocalConv (laplaceKernel m) u x) from funext fun x ↦ by ring]
    exact ((hu_sq.const_mul (1 - γ)).sub (huA.const_mul 2)).sub (huK.const_mul γ)
  have hint2 : Integrable (fun x ↦
      u x * (u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x)) := by
    rw [show (fun x ↦ u x * (u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x)) =
      fun x ↦ u x ^ 2 - 2 * (u x * A x) -
        γ * (u x * nonlocalConv (laplaceKernel m) u x) from funext fun x ↦ by ring]
    exact (hu_sq.sub (huA.const_mul 2)).sub (huK.const_mul γ)
  rw [← integral_sub hint1 hint2,
    show (fun x ↦ u x * ((1 - γ) * u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x) -
      u x * (u x - 2 * A x - γ * nonlocalConv (laplaceKernel m) u x)) =
      fun x ↦ (-γ) * u x ^ 2 from funext fun x ↦ by ring, integral_const_mul]

/-! ### Integration by Parts and Symmetry Helpers -/

private lemma exists_radius_tsupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Icc (-R) R := by
  rcases hf.isBounded.subset_closedBall (0 : ℝ) with ⟨r, hr⟩
  refine ⟨max r 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have hmem := hr hx; rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
  exact ⟨by linarith [hmem.1, le_max_left r 0], by linarith [hmem.2, le_max_left r 0]⟩

private lemma hasCompactSupport_of_tsupport_subset_Icc {f : ℝ → ℝ} {R : ℝ}
    (hsub : tsupport f ⊆ Icc (-R) R) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hsub

private lemma notMem_tsupport_Icc {f : ℝ → ℝ} {R x : ℝ}
    (hsupp : tsupport f ⊆ Icc (-R) R) (hx : x ∉ Icc (-R) R) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)

private lemma deriv_eq_zero_of_notMem_Icc {f : ℝ → ℝ} {R x : ℝ}
    (hsupp : tsupport f ⊆ Icc (-R) R) (hx : x ∉ Icc (-R) R) : deriv f x = 0 := by
  have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hx] with y hy
    exact notMem_tsupport_Icc hsupp hy
  exact ((Filter.EventuallyEq.hasDerivAt_iff hev).mpr (hasDerivAt_const x (0 : ℝ))).deriv

private lemma integral_eq_intervalIntegral_of_vanish {h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hvan : ∀ x ∉ Ioc (-R) R, h x = 0) : ∫ x, h x = ∫ x in (-R)..R, h x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  congr 1; ext x; rw [Set.indicator_apply]; split_ifs with hx
  · rfl
  · exact hvan x hx

/-- Integration by parts on $\mathbb{R}$ for $C^1$ functions when at least one has compact
support:
$\int_{-\infty}^\infty f(x) g'(x)\,\mathrm{d}x = -\int_{-\infty}^\infty f'(x) g(x)\,\mathrm{d}x$. -/
theorem integral_mul_deriv_eq_neg_integral_deriv_mul {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport f ∨ HasCompactSupport g) :
    ∫ x, f x * deriv g x = -∫ x, deriv f x * g x := by
  have hvan_of : ∀ {h : ℝ → ℝ}, HasCompactSupport h →
      ∃ R : ℝ, 0 < R ∧ ∀ x ∉ Ioo (-R) R, h x = 0 ∧ deriv h x = 0 := by
    intro h hh; rcases exists_radius_tsupport hh with ⟨R₀, _, hsub⟩
    refine ⟨R₀ + 1, by linarith, fun x hx ↦ ?_⟩
    have hx' : x ∉ Icc (-R₀) R₀ := fun hm ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
    exact ⟨notMem_tsupport_Icc hsub hx', deriv_eq_zero_of_notMem_Icc hsub hx'⟩
  obtain ⟨R, hR, hvan⟩ : ∃ R : ℝ, 0 < R ∧
      ((∀ x ∉ Ioo (-R) R, f x = 0 ∧ deriv f x = 0) ∨
       (∀ x ∉ Ioo (-R) R, g x = 0 ∧ deriv g x = 0)) := by
    rcases hsupp with hf_s | hg_s
    · obtain ⟨R, hR, h⟩ := hvan_of hf_s; exact ⟨R, hR, Or.inl h⟩
    · obtain ⟨R, hR, h⟩ := hvan_of hg_s; exact ⟨R, hR, Or.inr h⟩
  have hvan1 : ∀ x ∉ Ioc (-R) R, f x * deriv g x = 0 := fun x hx ↦ by
    have hxoo : x ∉ Ioo (-R) R := fun hm ↦ hx ⟨hm.1, hm.2.le⟩
    rcases hvan with h1 | h2
    · simp [(h1 x hxoo).1]
    · simp [(h2 x hxoo).2]
  have hvan2 : ∀ x ∉ Ioc (-R) R, deriv f x * g x = 0 := fun x hx ↦ by
    have hxoo : x ∉ Ioo (-R) R := fun hm ↦ hx ⟨hm.1, hm.2.le⟩
    rcases hvan with h1 | h2
    · simp [(h1 x hxoo).2]
    · simp [(h2 x hxoo).1]
  have hendR : f R * g R = 0 := by
    rcases hvan with h1 | h2
    · simp [(h1 R fun hm ↦ lt_irrefl R hm.2).1]
    · simp [(h2 R fun hm ↦ lt_irrefl R hm.2).1]
  have hendL : f (-R) * g (-R) = 0 := by
    rcases hvan with h1 | h2
    · simp [(h1 (-R) fun hm ↦ lt_irrefl (-R) hm.1).1]
    · simp [(h2 (-R) fun hm ↦ lt_irrefl (-R) hm.1).1]
  have hf1 : ContDiff ℝ (0 + 1) f := hf
  have hg1 : ContDiff ℝ (0 + 1) g := hg
  rw [integral_eq_intervalIntegral_of_vanish hR hvan1,
    integral_eq_intervalIntegral_of_vanish hR hvan2,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ ((hf.differentiable (by decide)) x).hasDerivAt)
      (fun x _ ↦ ((hg.differentiable (by decide)) x).hasDerivAt)
      ((contDiff_succ_iff_deriv.mp hf1).2.2.continuous.intervalIntegrable _ _)
      ((contDiff_succ_iff_deriv.mp hg1).2.2.continuous.intervalIntegrable _ _),
    hendR, hendL]
  ring

private lemma integrable_prod_mul_shift {a b c : ℝ → ℝ} {s : ℝ} (_hs : s = 1 ∨ s = -1)
    (ha : Integrable a) (hb : Integrable b) (hc : Continuous c) {Mc : ℝ} (hMc : ∀ x, |c x| ≤ Mc) :
    Integrable (Function.uncurry fun x y : ℝ ↦ a x * (b y * c (x + s * y)))
      (volume.prod volume) := by
  have hcs : Continuous (fun p : ℝ × ℝ ↦ c (p.1 + s * p.2)) :=
    hc.comp (continuous_fst.add (continuous_const.mul continuous_snd))
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x y : ℝ ↦ a x * (b y * c (x + s * y))) (volume.prod volume) :=
    ha.aestronglyMeasurable.comp_fst.mul
      (hb.aestronglyMeasurable.comp_snd.mul hcs.aestronglyMeasurable)
  have hbound : ∀ x y, ‖a x * (b y * c (x + s * y))‖ ≤ (|a x| * Mc) * ‖b y‖ := fun x y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    have hcy : |c (x + s * y)| ≤ Mc := hMc _
    have hm : |b y| * |c (x + s * y)| ≤ Mc * |b y| := by nlinarith [abs_nonneg (b y)]
    nlinarith [abs_nonneg (a x), hm]
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · refine (hb.norm.const_mul (|a x| * Mc)).mono'
      ((MeasureTheory.aestronglyMeasurable_const (b := a x)).mul (hb.aestronglyMeasurable.mul
        (hc.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun y ↦ hbound x y)
  · refine (ha.norm.const_mul (Mc * ∫ y, ‖b y‖)).mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Real.norm_eq_abs]
    calc ∫ y, ‖a x * (b y * c (x + s * y))‖
        ≤ ∫ y, (|a x| * Mc) * ‖b y‖ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hb.norm.const_mul _) (Filter.Eventually.of_forall fun y ↦ hbound x y)
      _ = (Mc * ∫ y, ‖b y‖) * |a x| := by rw [integral_const_mul]; ring

/-- Symmetry of the bilinear form $\int_{-\infty}^\infty f(x)(K \ast g)(x)\,\mathrm{d}x$ for an
even integrable kernel $K(-z) = K(z)$ and compactly supported continuous functions $f, g$. -/
theorem integral_mul_nonlocalConv_symm {K f g : ℝ → ℝ}
    (hK_symm : ∀ z, K (-z) = K z) (hK_int : Integrable K)
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∫ x, f x * nonlocalConv K g x = ∫ x, nonlocalConv K f x * g x := by
  simp_rw [nonlocalConv_eq_integral_add hK_symm, ← integral_const_mul]
  obtain ⟨Mg, hMg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hp1 : Integrable (Function.uncurry fun x z : ℝ ↦ f x * (K z * g (x + z)))
      (volume.prod volume) := by
    simpa [one_mul] using integrable_prod_mul_shift (Or.inl rfl) hf_int hK_int hg_cont
      (fun z ↦ by simpa [Real.norm_eq_abs] using hMg z)
  rw [integral_integral_swap hp1]
  have hshift : (fun z ↦ ∫ x, f x * (K z * g (x + z))) =
      fun z ↦ ∫ x, K z * (g x * f (x + (-1) * z)) := by
    ext z
    have h1 := (integral_add_right_eq_self (fun x ↦ f (x - z) * (K z * g x)) (μ := volume) z).symm
    have h2 : (fun x ↦ f (x - z) * (K z * g x)) = fun x ↦ K z * (g x * f (x + (-1) * z)) := by
      ext x; rw [show x + (-1 : ℝ) * z = x - z by ring]; ring
    simpa [add_sub_cancel_right, h2] using h1.symm
  rw [hshift]
  have hp2 : Integrable (Function.uncurry fun z x : ℝ ↦ K z * (g x * f (x + (-1) * z)))
      (volume.prod volume) := by
    have h := integrable_prod_mul_shift (Or.inr rfl)
      (hg_cont.integrable_of_hasCompactSupport hg_supp) hK_int hf_cont
      (fun z ↦ by simpa [Real.norm_eq_abs] using
        (hf_supp.exists_bound_of_continuous hf_cont).choose_spec z)
    exact h.swap.congr (Filter.Eventually.of_forall fun ⟨z, x⟩ ↦ by
      simp only [Function.comp_apply, Function.uncurry, Prod.swap]; ring)
  rw [integral_integral_swap hp2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hrw : (fun z ↦ K z * (g x * f (x + (-1) * z))) = fun z ↦ (K z * f (x - z)) * g x := by
    ext z; rw [show x + (-1 : ℝ) * z = x - z by ring]; ring
  rw [hrw, integral_mul_const]; congr 1
  rw [← nonlocalConv_eq_integral_add hK_symm, nonlocalConv_eq_integral]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z ↦ K z * f (x - z)) (μ := volume) x).symm

/-- Symmetry of the second-derivative bilinear form
$\int_{-\infty}^\infty f(x) g''(x)\,\mathrm{d}x = \int_{-\infty}^\infty f''(x) g(x)\,\mathrm{d}x$
for compactly supported $C^2$ functions $f, g$. -/
theorem integral_mul_iteratedDeriv_two_symm {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_supp : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) :
    ∫ x, f x * iteratedDeriv 2 g x = ∫ x, iteratedDeriv 2 f x * g x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    integral_mul_deriv_eq_neg_integral_deriv_mul (hf.of_le (by decide))
      (contDiff_succ_iff_deriv.mp hg).2.2 (Or.inl hf_supp),
    integral_mul_deriv_eq_neg_integral_deriv_mul (contDiff_succ_iff_deriv.mp hf).2.2
      (hg.of_le (by decide)) (Or.inr hg_supp), neg_neg]

/-! ### Space-Time Regularity and Parametric Integral Helpers -/

private lemma continuous_nonlocalConv_of_bounded {K w : ℝ → ℝ}
    (hK_symm : ∀ z, K (-z) = K z) (hK_int : Integrable K)
    (hw_cont : Continuous w) {Mw : ℝ} (hMw : ∀ z, |w z| ≤ Mw) :
    Continuous (nonlocalConv K w) := by
  rw [show nonlocalConv K w = fun x ↦ ∫ z, K z * w (x + z) from
    funext fun x ↦ nonlocalConv_eq_integral_add hK_symm w x]
  refine continuous_of_dominated (bound := fun z ↦ Mw * ‖K z‖)
    (fun x ↦ hK_int.aestronglyMeasurable.mul
      (hw_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun z ↦ ?_) (hK_int.norm.const_mul Mw)
    (Filter.Eventually.of_forall fun z ↦
      continuous_const.mul (hw_cont.comp (continuous_id.add continuous_const)))
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hwz : |w (x + z)| ≤ Mw := hMw (x + z)
  nlinarith [abs_nonneg (K z)]

private lemma hasDerivAt_nonlocalConv_of_bounded {K w : ℝ → ℝ}
    (hK_symm : ∀ z, K (-z) = K z) (hK_int : Integrable K)
    (hw : ContDiff ℝ 1 w) {Mw Mw' : ℝ}
    (hMw : ∀ z, |w z| ≤ Mw) (hMw' : ∀ z, |deriv w z| ≤ Mw') (x : ℝ) :
    HasDerivAt (nonlocalConv K w) (nonlocalConv K (deriv w) x) x := by
  rw [show nonlocalConv K w = fun y ↦ ∫ z, K z * w (y + z) from
      funext fun y ↦ nonlocalConv_eq_integral_add hK_symm w y,
    nonlocalConv_eq_integral_add hK_symm (deriv w) x]
  have hw_diff : Differentiable ℝ w := hw.differentiable (by decide)
  have hw1 : ContDiff ℝ (0 + 1) w := hw
  have hw'_cont : Continuous (deriv w) := (contDiff_succ_iff_deriv.mp hw1).2.2.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y z ↦ K z * w (y + z)) (F' := fun y z ↦ K z * deriv w (y + z))
    (s := univ) (bound := fun z ↦ Mw' * ‖K z‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦ hK_int.aestronglyMeasurable.mul
      (hw.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    ((hK_int.norm.const_mul Mw).mono'
      (hK_int.aestronglyMeasurable.mul
        (hw.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hwz : |w (x + z)| ≤ Mw := hMw (x + z)
        nlinarith [abs_nonneg (K z)]))
    (hK_int.aestronglyMeasurable.mul
      (hw'_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z y _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hw'z : |deriv w (y + z)| ≤ Mw' := hMw' (y + z)
      nlinarith [abs_nonneg (K z)])
    (hK_int.norm.const_mul Mw')
    (Filter.Eventually.of_forall fun z y _ ↦ by
      have hcomp : HasDerivAt (fun r ↦ w (r + z)) (deriv w (y + z)) y := by
        simpa [Function.comp_def] using
          (hw_diff (y + z)).hasDerivAt.comp y ((hasDerivAt_id y).add_const z)
      exact hcomp.const_mul (K z))).2

private lemma contDiff_two_nonlocalConv {K v : ℝ → ℝ}
    (hK_symm : ∀ z, K (-z) = K z) (hK_int : Integrable K)
    (hv : ContDiff ℝ 2 v) (hv_supp : HasCompactSupport v) :
    ContDiff ℝ 2 (nonlocalConv K v) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by decide)
  have hv'1 : ContDiff ℝ (0 + 1) (deriv v) := (contDiff_succ_iff_deriv.mp hv).2.2
  have hv''_cont : Continuous (deriv (deriv v)) := (contDiff_succ_iff_deriv.mp hv'1).2.2.continuous
  obtain ⟨Mv, hMv⟩ := hv_supp.exists_bound_of_continuous hv.continuous
  obtain ⟨Mv', hMv'⟩ := hv_supp.deriv.exists_bound_of_continuous hv'1.continuous
  obtain ⟨Mv'', hMv''⟩ := hv_supp.deriv.deriv.exists_bound_of_continuous hv''_cont
  have hd1 : ∀ x, HasDerivAt (nonlocalConv K v) (nonlocalConv K (deriv v) x) x :=
    hasDerivAt_nonlocalConv_of_bounded hK_symm hK_int hv1
      (fun z ↦ by simpa [Real.norm_eq_abs] using hMv z)
      (fun z ↦ by simpa [Real.norm_eq_abs] using hMv' z)
  have hd2 : ∀ x, HasDerivAt (nonlocalConv K (deriv v))
      (nonlocalConv K (deriv (deriv v)) x) x :=
    hasDerivAt_nonlocalConv_of_bounded hK_symm hK_int hv'1
      (fun z ↦ by simpa [Real.norm_eq_abs] using hMv' z)
      (fun z ↦ by simpa [Real.norm_eq_abs] using hMv'' z)
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (nonlocalConv K v) = nonlocalConv K (deriv v) from funext fun x ↦ (hd1 x).deriv]
  refine (contDiff_one_iff_deriv (𝕜 := ℝ)).mpr ⟨fun x ↦ (hd2 x).differentiableAt, ?_⟩
  rw [show deriv (nonlocalConv K (deriv v)) = nonlocalConv K (deriv (deriv v)) from
    funext fun x ↦ (hd2 x).deriv]
  exact continuous_nonlocalConv_of_bounded hK_symm hK_int hv''_cont
    (fun z ↦ by simpa [Real.norm_eq_abs] using hMv'' z)

private lemma contDiff_iteratedDeriv_two {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (iteratedDeriv 2 f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (contDiff_succ_iff_deriv.mp (contDiff_succ_iff_deriv.mp hf).2.2).2.2

private lemma hasDerivAt_integral_of_compact_box {F F' : ℝ → ℝ → ℝ} {t R δ : ℝ} (hδ : 0 < δ)
    (hF_cont : ContinuousOn (Function.uncurry F) (Ioo (t - δ) (t + δ) ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Ioo (t - δ) (t + δ) ×ˢ univ))
    (hF_supp : ∀ s ∈ Ioo (t - δ) (t + δ), ∀ x ∉ Icc (-R) R, F s x = 0)
    (hF'_supp : ∀ x ∉ Icc (-R) R, F' t x = 0)
    (hdiff : ∀ x ∈ Icc (-R) R, ∀ s ∈ Ioo (t - δ) (t + δ), HasDerivAt (fun r ↦ F r x) (F' s x) s) :
    HasDerivAt (fun s ↦ ∫ x, F s x) (∫ x, F' t x) t := by
  let I : Set ℝ := Icc (-R) R
  let J : Set ℝ := Icc (t - δ / 2) (t + δ / 2)
  let μ : Measure ℝ := volume.restrict I
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hF'_swap : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.2 p.1) (I ×ˢ J) :=
    hF'_cont.comp continuous_swap.continuousOn fun ⟨_, _⟩ ⟨_, hs⟩ ↦
      ⟨⟨by simp only [Prod.fst_swap]; linarith [hs.1],
        by simp only [Prod.fst_swap]; linarith [hs.2]⟩, trivial⟩
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_swap
  have hnhds : Ioo (t - δ / 2) (t + δ / 2) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have ht' : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hnhds
    (by
      filter_upwards [hnhds] with s hs
      exact (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦
        ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩).aestronglyMeasurable measurableSet_Icc)
    (ContinuousOn.integrableOn_compact isCompact_Icc (f := F t)
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨ht', trivial⟩))
    ((hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨ht', trivial⟩).aestronglyMeasurable measurableSet_Icc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx s hs
      exact (hC₀ (x, s) ⟨hx, ⟨hs.1.le, hs.2.le⟩⟩).trans (le_max_left C₀ 0))
    (integrable_const (max C₀ 0))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx s hs
      exact hdiff x hx s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF'_supp] at hmain
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with s hs
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hF_supp s hs)).symm

private lemma hasDerivAt_space_eq_fderiv {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x s : ℝ) :
    HasDerivAt (fun y ↦ u y s) (fderiv ℝ (Function.uncurry u) (x, s) (1, 0)) x := by
  have hp : HasFDerivAt (fun y : ℝ ↦ (y, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
  simpa [Function.comp_def, ContinuousLinearMap.inl_apply] using
    (((hu.differentiable (by decide)) (x, s)).hasFDerivAt.comp x hp).hasDerivAt

private lemma hasDerivAt_time_eq_fderiv {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x s : ℝ) :
    HasDerivAt (fun r ↦ u x r) (fderiv ℝ (Function.uncurry u) (x, s) (0, 1)) s := by
  have hp : HasFDerivAt (fun r : ℝ ↦ (x, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) s :=
    (hasFDerivAt_const x s).prodMk (hasFDerivAt_id s)
  simpa [Function.comp_def, ContinuousLinearMap.inr_apply] using
    (((hu.differentiable (by decide)) (x, s)).hasFDerivAt.comp s hp).hasDerivAt

private lemma hasDerivAt_time_deriv {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x s : ℝ) :
    HasDerivAt (fun r ↦ u x r) (deriv (fun r ↦ u x r) s) s := by
  have hd := hasDerivAt_time_eq_fderiv hu x s; rwa [← hd.deriv] at hd

private lemma continuous_time_deriv {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (Function.uncurry fun s x ↦ deriv (fun r ↦ u x r) s) := by
  rw [show (Function.uncurry fun s x ↦ deriv (fun r ↦ u x r) s) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) (p.2, p.1) (0, 1) from
    funext fun ⟨s, x⟩ ↦ (hasDerivAt_time_eq_fderiv hu x s).deriv]
  exact (((hu.fderiv_right (m := 0) le_rfl).continuous).comp continuous_swap).clm_apply
    continuous_const

private lemma contDiff_space_of_uncurry {u : ℝ → ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (s : ℝ) : ContDiff ℝ n (fun x ↦ u x s) := by
  simpa [Function.comp_def] using hu.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_time_deriv_space {u : ℝ → ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ deriv (fun r ↦ u x r) t) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  rw [show (fun x ↦ deriv (fun r ↦ u x r) t) = fun x ↦ fderiv ℝ (Function.uncurry u) (x, t) (0, 1)
    from funext fun x ↦ (hasDerivAt_time_eq_fderiv h1 x t).deriv]
  exact ((hu.fderiv_right (m := n) le_rfl).comp (contDiff_id.prodMk contDiff_const)).clm_apply
    contDiff_const

private lemma tsupport_time_deriv_subset {u : ℝ → ℝ → ℝ} {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) :
    tsupport (fun x ↦ deriv (fun r ↦ u x r) t) ⊆ Icc (-R) R := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hx_not; apply hx
  have hev : (fun r ↦ u x r) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with s hs
    exact notMem_tsupport_Icc (f := fun y ↦ u y s) (hsupp s hs) hx_not
  exact ((Filter.EventuallyEq.hasDerivAt_iff hev).mpr (hasDerivAt_const t (0 : ℝ))).deriv

private lemma hasDerivAt_nonlocalConv_laplace_time {m : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) (x : ℝ) :
    HasDerivAt (fun s ↦ nonlocalConv (laplaceKernel m) (fun w ↦ u w s) x)
      (nonlocalConv (laplaceKernel m) (fun w ↦ deriv (fun r ↦ u w r) t) x) t := by
  simp_rw [nonlocalConv_eq_integral]
  have hK_cont : Continuous (fun y ↦ laplaceKernel m (x - y)) := by
    rw [show (fun y ↦ laplaceKernel m (x - y)) =
        fun y ↦ TauCeti.Probability.laplacePDFReal 0 m⁻¹ (x - y) from
      funext fun y ↦ laplaceKernel_def m (x - y)]
    by_cases hm : 0 < m
    · rw [show (fun y ↦ TauCeti.Probability.laplacePDFReal 0 m⁻¹ (x - y)) =
          fun y ↦ (2 * m⁻¹)⁻¹ * Real.exp (-|x - y - 0| / m⁻¹) from
        funext fun y ↦ TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hm) 0 (x - y)]
      fun_prop
    · rw [show (fun y ↦ TauCeti.Probability.laplacePDFReal 0 m⁻¹ (x - y)) = fun _ ↦ 0 from
        funext fun y ↦
          TauCeti.Probability.laplacePDFReal_of_nonpos (inv_nonpos.mpr (not_lt.mp hm)) 0 _]
      exact continuous_const
  refine hasDerivAt_integral_of_compact_box
    (F := fun s y ↦ laplaceKernel m (x - y) * u y s)
    (F' := fun s y ↦ laplaceKernel m (x - y) * deriv (fun r ↦ u y r) s) (R := R) hδ
    ((hK_cont.comp continuous_snd).mul (hu.continuous.comp continuous_swap)).continuousOn
    ((hK_cont.comp continuous_snd).mul (continuous_time_deriv hu)).continuousOn
    (fun s hs y hy ↦ by simp [notMem_tsupport_Icc (hsupp s hs) hy])
    (fun y hy ↦ by simp [notMem_tsupport_Icc (tsupport_time_deriv_subset hδ hsupp) hy])
    (fun y _ s _ ↦ (hasDerivAt_time_deriv hu y s).const_mul (laplaceKernel m (x - y)))

private lemma continuousOn_nonlocalConv_laplace_family {m : ℝ} (hm : 0 < m)
    {v : ℝ → ℝ → ℝ} (hv_cont : Continuous (Function.uncurry v)) {t R δ : ℝ}
    (hv_supp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ v x s) ⊆ Icc (-R) R) :
    ContinuousOn (Function.uncurry fun s x ↦
      nonlocalConv (laplaceKernel m) (fun w ↦ v w s) x) (Ioo (t - δ) (t + δ) ×ˢ univ) := by
  rw [show (Function.uncurry fun s x ↦ nonlocalConv (laplaceKernel m) (fun w ↦ v w s) x) =
      fun p : ℝ × ℝ ↦ ∫ y, laplaceKernel m (p.2 - y) * v y p.1 from
    funext fun p ↦ nonlocalConv_eq_integral (laplaceKernel m) (fun w ↦ v w p.1) p.2]
  have hK_cont : Continuous (laplaceKernel m) := by
    rw [show laplaceKernel m = fun z ↦ (m / 2) * Real.exp (-m * |z|) from
      funext fun z ↦ laplaceKernel_eq_of_pos hm z]
    fun_prop
  intro ⟨s₀, x₀⟩ ⟨hs₀, _⟩
  obtain ⟨ε, hε, hsub_ε⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hs₀)
  obtain ⟨Mv₀, hMv₀⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-R) R ×ˢ Icc (s₀ - ε / 2) (s₀ + ε / 2))).exists_bound_of_continuousOn
    hv_cont.continuousOn
  have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y, laplaceKernel m (p.2 - y) * v y p.1)
      (Ioo (s₀ - ε / 2) (s₀ + ε / 2) ×ˢ univ) := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_of_dominated
      (bound := fun y ↦ (Icc (-R) R).indicator (fun _ ↦ (m / 2) * max Mv₀ 0) y)
      (fun ⟨⟨s, x⟩, _⟩ ↦ ((hK_cont.comp (continuous_const.sub continuous_id)).mul
        (hv_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (fun ⟨⟨s, x⟩, hp⟩ ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc)
      (Filter.Eventually.of_forall fun y ↦
        (hK_cont.comp ((continuous_snd.comp continuous_subtype_val).sub continuous_const)).mul
          (hv_cont.comp
            (continuous_const.prodMk (continuous_fst.comp continuous_subtype_val)))))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceKernel_nonneg m _), Set.indicator_apply]
    by_cases hy : y ∈ Icc (-R) R
    · simp only [hy, ↓reduceIte]
      have hK_le : laplaceKernel m (x - y) ≤ m / 2 := by
        rw [laplaceKernel_eq_of_pos hm]
        have hexp : Real.exp (-m * |x - y|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - y)])
        nlinarith
      exact mul_le_mul hK_le ((hMv₀ (y, s) ⟨hy, ⟨hp.1.1.le, hp.1.2.le⟩⟩).trans
        (le_max_left Mv₀ 0)) (abs_nonneg _) (by linarith)
    · simp only [hy, ↓reduceIte]
      have hs_ball : s ∈ Metric.ball s₀ ε := by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      simp [notMem_tsupport_Icc (hv_supp s (hsub_ε hs_ball)) hy]
  exact (hcont_on.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨by linarith, by linarith⟩, trivial⟩)).continuousWithinAt

private lemma fderiv_clm_apply {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (v p : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ G q v) p =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) p) :=
  (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp p
    (((hG.fderiv_right (m := 1) le_rfl).differentiable (by decide)) p).hasFDerivAt).fderiv

private lemma hasDerivAt_iteratedDeriv_two_time {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x)
      (iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ u y s) t) x) t ∧
    Continuous (Function.uncurry fun s y ↦
      iteratedDeriv 2 (fun z ↦ deriv (fun r ↦ u z r) s) y) := by
  let U := Function.uncurry u
  let Ux : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ U p (1, 0)
  let Ut : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ U p (0, 1)
  have hUx_cd : ContDiff ℝ 2 Ux := (hu.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
  have hUt_cd : ContDiff ℝ 2 Ut := (hu.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
  have hUxx_eq : ∀ y s, iteratedDeriv 2 (fun z ↦ u z s) y = fderiv ℝ Ux (y, s) (1, 0) := by
    intro y s
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun z ↦ u z s) = fun z ↦ Function.curry Ux z s from
        funext fun z ↦ (hasDerivAt_space_eq_fderiv (hu.of_le (by decide)) z s).deriv]
    exact (hasDerivAt_space_eq_fderiv (u := Function.curry Ux)
      (hUx_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) y s).deriv
  let Utx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Ut p (1, 0)
  have hUtx_cd : ContDiff ℝ 1 Utx := (hUt_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hUtt_x_eq : ∀ y s,
      iteratedDeriv 2 (fun z ↦ deriv (fun r ↦ u z r) s) y = fderiv ℝ Utx (y, s) (1, 0) := by
    intro y s
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (fun z ↦ deriv (fun r ↦ u z r) s) = fun z ↦ Function.curry Ut z s from
        funext fun z ↦ (hasDerivAt_time_eq_fderiv (hu.of_le (by decide)) z s).deriv,
      show deriv (fun z ↦ Function.curry Ut z s) = fun z ↦ Function.curry Utx z s from
        funext fun z ↦ (hasDerivAt_space_eq_fderiv (u := Function.curry Ut)
          (hUt_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) z s).deriv]
    exact (hasDerivAt_space_eq_fderiv (u := Function.curry Utx) hUtx_cd y s).deriv
  have hsymm1 : ∀ p : ℝ × ℝ, fderiv ℝ Ux p (0, 1) = Utx p := fun p ↦ by
    have hs := ((hu.contDiffAt (x := p)).isSymmSndFDerivAt
      (n := 3) (by norm_num : minSmoothness ℝ 2 ≤ 3)) (1, 0) (0, 1)
    dsimp only [Utx]
    rw [fderiv_clm_apply (hu.of_le (by decide)) (1, 0) p,
      fderiv_clm_apply (hu.of_le (by decide)) (0, 1) p]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; exact hs.symm
  let Uxx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Ux p (1, 0)
  have hUxx_cd : ContDiff ℝ 1 Uxx := (hUx_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hsymm2 : fderiv ℝ Uxx (x, t) (0, 1) = fderiv ℝ Utx (x, t) (1, 0) := by
    rw [fderiv_clm_apply hUx_cd (1, 0) (x, t)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h4 : fderiv ℝ (fun p ↦ fderiv ℝ Ux p (0, 1)) (x, t) (1, 0) =
        fderiv ℝ (fderiv ℝ Ux) (x, t) (0, 1) (1, 0) := by
      rw [fderiv_clm_apply hUx_cd (0, 1) (x, t)]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      exact ((hUx_cd.contDiffAt (x := (x, t))).isSymmSndFDerivAt
        (n := 2) (by norm_num : minSmoothness ℝ 2 ≤ 2)) (1, 0) (0, 1)
    rw [← h4, show (fun p ↦ fderiv ℝ Ux p (0, 1)) = Utx from funext hsymm1]
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) = fun s ↦ Uxx (x, s) from
      funext fun s ↦ hUxx_eq x s, hUtt_x_eq x t, ← hsymm2]
    exact hasDerivAt_time_eq_fderiv (u := Function.curry Uxx) hUxx_cd x t
  · rw [show (Function.uncurry fun s y ↦ iteratedDeriv 2 (fun z ↦ deriv (fun r ↦ u z r) s) y) =
        fun p : ℝ × ℝ ↦ fderiv ℝ Utx (p.2, p.1) (1, 0) from
      funext fun ⟨s, y⟩ ↦ hUtt_x_eq y s]
    exact (((hUtx_cd.fderiv_right (m := 0) le_rfl).continuous).comp
      continuous_swap).clm_apply continuous_const

private lemma continuous_iteratedDeriv_two_space {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (Function.uncurry fun s y ↦ iteratedDeriv 2 (fun z ↦ u z s) y) := by
  let Ux : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0)
  have hUx_cd : ContDiff ℝ 1 Ux := (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  rw [show (Function.uncurry fun s y ↦ iteratedDeriv 2 (fun z ↦ u z s) y) =
      fun p : ℝ × ℝ ↦ fderiv ℝ Ux (p.2, p.1) (1, 0) from by
    ext ⟨s, y⟩; dsimp only [Function.uncurry]
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun z ↦ u z s) = fun z ↦ Function.curry Ux z s from
        funext fun z ↦ (hasDerivAt_space_eq_fderiv (hu.of_le (by decide)) z s).deriv]
    exact (hasDerivAt_space_eq_fderiv (u := Function.curry Ux) hUx_cd y s).deriv]
  exact (((hUx_cd.fderiv_right (m := 0) le_rfl).continuous).comp continuous_swap).clm_apply
    continuous_const

private lemma energy_dissipation_ibp {α β : ℝ} {A u_t ut Lu Lut : ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) (hu_cd2 : ContDiff ℝ 2 u_t) (hu_supp : HasCompactSupport u_t)
    (hut_cd1 : ContDiff ℝ 1 ut) (hut_supp : HasCompactSupport ut)
    (hLu_cd2 : ContDiff ℝ 2 Lu) (hLut_cont : Continuous Lut)
    (hsymm : (∫ x, u_t x * Lut x) = ∫ x, Lu x * ut x)
    (hpde : ut = deriv (fun y ↦ u_t y * deriv (fun z ↦ α * u_t z - β * Lu z - A z) y)) :
    (∫ x, (ut x * (α * u_t x - 2 * A x - β * Lu x) + u_t x * (α * ut x - β * Lut x))) =
      -∫ x, 2 * u_t x * (deriv (fun z ↦ α * u_t z - A z - β * Lu z) x) ^ 2 := by
  let Φ : ℝ → ℝ := fun z ↦ α * u_t z - A z - β * Lu z
  have hsplit :
      (fun x ↦ ut x * (α * u_t x - 2 * A x - β * Lu x) + u_t x * (α * ut x - β * Lut x)) =
      fun x ↦ (ut x * (α * u_t x - 2 * A x - β * Lu x) + α * (u_t x * ut x)) -
        β * (u_t x * Lut x) := by ext x; ring
  have hint1 : Integrable (fun x ↦
      ut x * (α * u_t x - 2 * A x - β * Lu x) + α * (u_t x * ut x)) :=
    ((hut_cd1.continuous.mul (((continuous_const.mul hu_cd2.continuous).sub
      (continuous_const.mul hA.continuous)).sub (continuous_const.mul hLu_cd2.continuous))).add
      (continuous_const.mul
        (hu_cd2.continuous.mul hut_cd1.continuous))).integrable_of_hasCompactSupport
      (hut_supp.mul_right.add hut_supp.mul_left.mul_left)
  have hint2 : Integrable (fun x ↦ β * (u_t x * Lut x)) :=
    ((hu_cd2.continuous.mul hLut_cont).integrable_of_hasCompactSupport
      hu_supp.mul_right).const_mul β
  have hint3 : Integrable (fun x ↦ β * (Lu x * ut x)) :=
    ((hLu_cd2.continuous.mul hut_cd1.continuous).integrable_of_hasCompactSupport
      hut_supp.mul_left).const_mul β
  have hsymm_step :
      (∫ x, (ut x * (α * u_t x - 2 * A x - β * Lu x) + u_t x * (α * ut x - β * Lut x))) =
        ∫ x, 2 * ut x * Φ x := by
    rw [hsplit, integral_sub hint1 hint2, integral_const_mul, hsymm, ← integral_const_mul,
      ← integral_sub hint1 hint3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp [Φ]; ring
  have hΦ_cd2 : ContDiff ℝ 2 Φ :=
    ((contDiff_const.mul hu_cd2).sub hA).sub (contDiff_const.mul hLu_cd2)
  have hΦ'_cd1 : ContDiff ℝ 1 (deriv Φ) := (contDiff_succ_iff_deriv.mp hΦ_cd2).2.2
  have hut_eq : ut = deriv (fun y ↦ u_t y * deriv Φ y) := by
    have hΦ_eq : (fun z ↦ α * u_t z - β * Lu z - A z) = Φ := by ext z; dsimp [Φ]; ring
    rwa [hΦ_eq] at hpde
  have hmul : (fun x ↦ 2 * ut x * Φ x) =
      fun x ↦ deriv (fun y ↦ 2 * (u_t y * deriv Φ y)) x * Φ x := by
    ext x
    have hd : DifferentiableAt ℝ (fun y ↦ u_t y * deriv Φ y) x :=
      (hu_cd2.differentiable (by decide) x).mul (hΦ'_cd1.differentiable (by decide) x)
    rw [hut_eq, deriv_const_mul _ hd]
  have hibp0 := integral_mul_deriv_eq_neg_integral_deriv_mul
    (contDiff_const.mul ((hu_cd2.of_le (by decide)).mul hΦ'_cd1))
    (hΦ_cd2.of_le (by decide)) (Or.inl (hu_supp.mul_right.comp_left (mul_zero 2)))
  have hibp1 : (∫ x, deriv (fun y ↦ 2 * (u_t y * deriv Φ y)) x * Φ x) =
      -∫ x, 2 * (u_t x * deriv Φ x) * deriv Φ x := by linarith
  rw [hsymm_step, hmul, hibp1]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring

private lemma integral_two_mul_sq_eq_zero_of_flux_const {u_t Ψ : ℝ → ℝ} {R : ℝ}
    (hsupp : tsupport u_t ⊆ Icc (-R) R) (hss : ∃ C : ℝ, ∀ x : ℝ, u_t x * deriv Ψ x = C) :
    -∫ x, 2 * u_t x * (deriv Ψ x) ^ 2 = 0 := by
  rcases hss with ⟨C, hC⟩
  have hC_zero : C = 0 := by
    let x₀ := max R 0 + 1
    have hx₀ : x₀ ∉ Icc (-R) R := fun hm' ↦ by linarith [hm'.2, le_max_left R 0]
    have h := hC x₀; rw [notMem_tsupport_Icc hsupp hx₀, zero_mul] at h; exact h.symm
  have hzero : (fun x ↦ 2 * u_t x * (deriv Ψ x) ^ 2) = fun _ ↦ 0 := by
    ext x; have hx := hC x; rw [hC_zero] at hx
    calc 2 * u_t x * (deriv Ψ x) ^ 2 = 2 * (u_t x * deriv Ψ x) * deriv Ψ x := by ring
      _ = 0 := by rw [hx]; ring
  rw [hzero, integral_zero, neg_zero]

/-! ### Energy Dissipation Laws (`eq:energy_change` and `eq:energy_change2`) -/

/-- Exact time derivative (`eq:energy_change`) of the repaired Laplace energy functional
$E_1[u(\cdot, t)]$ along a compactly supported smooth solution of Equation (`eq:aggdiffnd`):
$$\frac{\mathrm{d}}{\mathrm{d}t} E_1[u(\cdot, t)] =
-\int_{-\infty}^\infty 2 u(x, t)
\left(\frac{\partial}{\partial x}[u(x, t) - A(x) - \gamma(K_m \ast u(\cdot, t))(x)]\right)^2
\,\mathrm{d}x.$$ -/
theorem laplaceEnergy_hasDerivAt {γ m : ℝ} (hm : 0 < m) {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s *
      deriv (fun z ↦ u z s - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) :
    HasDerivAt (fun s ↦ laplaceEnergy γ m A (fun x ↦ u x s))
      (-∫ x, 2 * u x t *
        (deriv (fun z ↦ u z t - A z - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z) x) ^ 2)
      t := by
  let ut : ℝ → ℝ := fun x ↦ deriv (fun r ↦ u x r) t
  have ht_mem : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hut_supp : tsupport ut ⊆ Icc (-R) R := tsupport_time_deriv_subset hδ hsupp
  let F : ℝ → ℝ → ℝ := fun s x ↦
    u x s * (1 * u x s - 2 * A x - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) x)
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    deriv (fun r ↦ u x r) s *
      (1 * u x s - 2 * A x - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) x) +
    u x s * (1 * deriv (fun r ↦ u x r) s -
      γ * nonlocalConv (laplaceKernel m) (fun w ↦ deriv (fun r ↦ u w r) s) x)
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hK_cont := continuousOn_nonlocalConv_laplace_family hm hu.continuous hsupp
  have hut_supp_all : ∀ s ∈ Ioo (t - δ) (t + δ),
      tsupport (fun x ↦ deriv (fun r ↦ u x r) s) ⊆ Icc (-R) R := fun s hs ↦ by
    obtain ⟨ε, hε, hsub_ε⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hs)
    exact tsupport_time_deriv_subset hε
      fun r hr ↦ hsupp r (hsub_ε (by rw [Real.ball_eq_Ioo]; exact hr))
  have hut_uncurry : Continuous (Function.uncurry fun x s ↦ deriv (fun r ↦ u x r) s) := by
    change Continuous ((Function.uncurry fun s x ↦ deriv (fun r ↦ u x r) s) ∘ Prod.swap)
    exact (continuous_time_deriv hu1).comp continuous_swap
  have hKt_cont := continuousOn_nonlocalConv_laplace_family hm hut_uncurry hut_supp_all
  have hu_swap_cont : Continuous (Function.uncurry fun s x ↦ u x s) :=
    hu.continuous.comp continuous_swap
  have hbr_cont : ContinuousOn (Function.uncurry fun s x ↦
      1 * u x s - 2 * A x - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) x)
      (Ioo (t - δ) (t + δ) ×ˢ univ) :=
    ((continuous_const.mul hu_swap_cont).sub
      (continuous_const.mul (hA.continuous.comp continuous_snd))).continuousOn.sub
      (continuousOn_const.mul hK_cont)
  have hstep1 : HasDerivAt (fun s ↦ laplaceEnergy γ m A (fun x ↦ u x s)) (∫ x, F' t x) t := by
    rw [show (fun s ↦ laplaceEnergy γ m A (fun x ↦ u x s)) = fun s ↦ ∫ x, F s x from
      funext fun s ↦ by simp [F, laplaceEnergy_def]]
    refine hasDerivAt_integral_of_compact_box (F := F) (F' := F') (R := R) hδ
      (hu_swap_cont.continuousOn.mul hbr_cont)
      (((continuous_time_deriv hu1).continuousOn.mul hbr_cont).add
        (hu_swap_cont.continuousOn.mul
          ((continuous_const.mul (continuous_time_deriv hu1)).continuousOn.sub
            (continuousOn_const.mul hKt_cont))))
      (fun s hs x hx ↦ by simp [F, notMem_tsupport_Icc (hsupp s hs) hx])
      (fun x hx ↦ by
        have h1 : u x t = 0 := notMem_tsupport_Icc (f := fun y ↦ u y t) (hsupp t ht_mem) hx
        have h2 : deriv (fun r ↦ u x r) t = 0 :=
          notMem_tsupport_Icc (f := fun y ↦ deriv (fun r ↦ u y r) t) hut_supp hx
        dsimp only [F']
        rw [h1, h2]
        ring)
      (fun x _ s hs ↦ ?_)
    obtain ⟨ε, hε, hsub_ε⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hs)
    have hdu := hasDerivAt_time_deriv hu1 x s
    have hdK := hasDerivAt_nonlocalConv_laplace_time (m := m) hu1 hε
      (fun r hr ↦ hsupp r (hsub_ε (by rw [Real.ball_eq_Ioo]; exact hr))) x
    have hbr : HasDerivAt
        (fun r ↦ 1 * u x r - 2 * A x - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w r) x)
        (1 * deriv (fun r ↦ u x r) s -
          γ * nonlocalConv (laplaceKernel m) (fun w ↦ deriv (fun r ↦ u w r) s) x) s := by
      convert ((hdu.const_mul 1).sub_const (2 * A x)).sub (hdK.const_mul γ) using 1
    exact hdu.mul hbr
  have hu_t_cd2 := contDiff_space_of_uncurry hu t
  have hu_t_supp := hasCompactSupport_of_tsupport_subset_Icc (hsupp t ht_mem)
  have hut_cd1 := contDiff_time_deriv_space hu t
  have hut_supp' := hasCompactSupport_of_tsupport_subset_Icc hut_supp
  obtain ⟨M, hM⟩ := hut_supp'.exists_bound_of_continuous hut_cd1.continuous
  have hibp := energy_dissipation_ibp (α := 1) (β := γ) hA hu_t_cd2 hu_t_supp hut_cd1 hut_supp'
    (contDiff_two_nonlocalConv (laplaceKernel_neg m) (integrable_laplaceKernel m)
      hu_t_cd2 hu_t_supp)
    (continuous_nonlocalConv_of_bounded (laplaceKernel_neg m) (integrable_laplaceKernel m)
      hut_cd1.continuous (Mw := M) fun z ↦ by simpa [Real.norm_eq_abs] using hM z)
    (integral_mul_nonlocalConv_symm (laplaceKernel_neg m) (integrable_laplaceKernel m)
      hu_t_cd2.continuous hu_t_supp hut_cd1.continuous hut_supp')
    (by ext x; simpa [ut] using hsol x t)
  simpa only [one_mul] using hstep1.congr_deriv hibp

/-- Derivative form of `laplaceEnergy_hasDerivAt` (`eq:energy_change`). -/
theorem laplaceEnergy_deriv {γ m : ℝ} (hm : 0 < m) {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s *
      deriv (fun z ↦ u z s - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) :
    deriv (fun s ↦ laplaceEnergy γ m A (fun x ↦ u x s)) t =
      -∫ x, 2 * u x t * (deriv (fun z ↦
        u z t - A z - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z) x) ^ 2 :=
  (laplaceEnergy_hasDerivAt hm hA hu hsol hδ hsupp).deriv

/-- Non-positivity of the time derivative of $E_1[u(\cdot, t)]$ when $u(\cdot, t) \ge 0$
(Section 3, line 307). -/
theorem laplaceEnergy_deriv_nonpos {γ m : ℝ} (hm : 0 < m) {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s *
      deriv (fun z ↦ u z s - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R)
    (hnonneg : ∀ x, 0 ≤ u x t) :
    deriv (fun s ↦ laplaceEnergy γ m A (fun x ↦ u x s)) t ≤ 0 := by
  rw [laplaceEnergy_deriv hm hA hu hsol hδ hsupp]
  refine neg_nonpos.mpr (integral_nonneg fun x ↦ ?_); have hx := hnonneg x; positivity

/-- Vanishing of the time derivative of $E_1[u(\cdot, t)]$ at a compactly supported steady state
(Section 3, line 307). -/
theorem laplaceEnergy_deriv_eq_zero_of_steadyState {γ m : ℝ} (hm : 0 < m) {A : ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s *
      deriv (fun z ↦ u z s - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R)
    (hss : ∃ C : ℝ, ∀ x : ℝ, u x t *
      deriv (fun z ↦ u z t - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z - A z) x = C) :
    deriv (fun s ↦ laplaceEnergy γ m A (fun x ↦ u x s)) t = 0 := by
  rw [laplaceEnergy_deriv hm hA hu hsol hδ hsupp,
    show (fun z ↦ u z t - A z - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z) =
      fun z ↦ u z t - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z - A z from
      funext fun z ↦ by ring]
  exact integral_two_mul_sq_eq_zero_of_flux_const (hsupp t ⟨by linarith, by linarith⟩) hss

/-- Exact time derivative (`eq:energy_change2`) of the fourth-order energy functional
$E_2[u(\cdot, t)]$ along a compactly supported smooth solution of Equation (`eq:adfond`):
$$\frac{\mathrm{d}}{\mathrm{d}t} E_2[u(\cdot, t)] =
-\int_{-\infty}^\infty 2 u(x, t)
\left(\frac{\partial}{\partial x}[(1 - \gamma)u(x, t) - A(x) -
\frac{\gamma\sigma^2}{2}\partial_x^2 u(x, t)]\right)^2\,\mathrm{d}x.$$ -/
theorem fourthOrderEnergy_hasDerivAt {γ sigma : ℝ} {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s * deriv (fun z ↦
      (1 - γ) * u z s - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) :
    HasDerivAt (fun s ↦ fourthOrderEnergy γ sigma A (fun x ↦ u x s))
      (-∫ x, 2 * u x t * (deriv (fun z ↦ (1 - γ) * u z t - A z -
        (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z) x) ^ 2) t := by
  let ut : ℝ → ℝ := fun x ↦ deriv (fun r ↦ u x r) t
  have ht_mem : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hut_supp : tsupport ut ⊆ Icc (-R) R := tsupport_time_deriv_subset hδ hsupp
  let F : ℝ → ℝ → ℝ := fun s x ↦
    u x s * ((1 - γ) * u x s - 2 * A x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) x)
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    deriv (fun r ↦ u x r) s * ((1 - γ) * u x s - 2 * A x -
      (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) x) +
    u x s * ((1 - γ) * deriv (fun r ↦ u x r) s -
      (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ deriv (fun r ↦ u w r) s) x)
  have hu3 : ContDiff ℝ 3 (Function.uncurry u) := hu.of_le (by decide)
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hu_swap_cont : Continuous (Function.uncurry fun s x ↦ u x s) :=
    hu.continuous.comp continuous_swap
  have hbr_cont : Continuous (Function.uncurry fun s x ↦
      (1 - γ) * u x s - 2 * A x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) x) :=
    ((continuous_const.mul hu_swap_cont).sub
      (continuous_const.mul (hA.continuous.comp continuous_snd))).sub
      (continuous_const.mul (continuous_iteratedDeriv_two_space (hu.of_le (by decide))))
  have hstep1 : HasDerivAt (fun s ↦ fourthOrderEnergy γ sigma A (fun x ↦ u x s))
      (∫ x, F' t x) t := by
    rw [show (fun s ↦ fourthOrderEnergy γ sigma A (fun x ↦ u x s)) = fun s ↦ ∫ x, F s x from
      funext fun s ↦ fourthOrderEnergy_def γ sigma A (fun x ↦ u x s)]
    refine hasDerivAt_integral_of_compact_box (F := F) (F' := F') (R := R) hδ
      (hu_swap_cont.mul hbr_cont).continuousOn
      (((continuous_time_deriv hu1).mul hbr_cont).add
        (hu_swap_cont.mul ((continuous_const.mul (continuous_time_deriv hu1)).sub
          (continuous_const.mul (hasDerivAt_iteratedDeriv_two_time hu3 0 t).2)))).continuousOn
      (fun s hs x hx ↦ by simp [F, notMem_tsupport_Icc (hsupp s hs) hx])
      (fun x hx ↦ by
        have h1 : u x t = 0 := notMem_tsupport_Icc (f := fun y ↦ u y t) (hsupp t ht_mem) hx
        have h2 : deriv (fun r ↦ u x r) t = 0 :=
          notMem_tsupport_Icc (f := fun y ↦ deriv (fun r ↦ u y r) t) hut_supp hx
        dsimp only [F']
        rw [h1, h2]
        ring)
      (fun x _ s _ ↦ ?_)
    have hdu := hasDerivAt_time_deriv hu1 x s
    have hdu2 := (hasDerivAt_iteratedDeriv_two_time hu3 x s).1
    have hbr : HasDerivAt
        (fun r ↦ (1 - γ) * u x r - 2 * A x -
          (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w r) x)
        ((1 - γ) * deriv (fun r ↦ u x r) s -
          (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ deriv (fun r ↦ u w r) s) x) s := by
      convert ((hdu.const_mul (1 - γ)).sub_const (2 * A x)).sub
        (hdu2.const_mul (γ * sigma ^ 2 / 2)) using 1
    exact hdu.mul hbr
  have hu_t_cd4 := contDiff_space_of_uncurry hu t
  have hu_t_cd2 : ContDiff ℝ 2 (fun x ↦ u x t) := hu_t_cd4.of_le (by decide)
  have hu_t_supp := hasCompactSupport_of_tsupport_subset_Icc (hsupp t ht_mem)
  have hut_cd2 := contDiff_time_deriv_space hu3 t
  have hut_supp' := hasCompactSupport_of_tsupport_subset_Icc hut_supp
  exact hstep1.congr_deriv (energy_dissipation_ibp (α := 1 - γ) (β := γ * sigma ^ 2 / 2) hA
    hu_t_cd2 hu_t_supp (hut_cd2.of_le (by decide)) hut_supp'
    (contDiff_iteratedDeriv_two hu_t_cd4) (contDiff_iteratedDeriv_two hut_cd2).continuous
    (integral_mul_iteratedDeriv_two_symm hu_t_cd2 hu_t_supp hut_cd2 hut_supp')
    (by ext x; exact hsol x t))

/-- Derivative form of `fourthOrderEnergy_hasDerivAt` (`eq:energy_change2`). -/
theorem fourthOrderEnergy_deriv {γ sigma : ℝ} {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s * deriv (fun z ↦
      (1 - γ) * u z s - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) :
    deriv (fun s ↦ fourthOrderEnergy γ sigma A (fun x ↦ u x s)) t =
      -∫ x, 2 * u x t * (deriv (fun z ↦ (1 - γ) * u z t - A z -
        (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z) x) ^ 2 :=
  (fourthOrderEnergy_hasDerivAt hA hu hsol hδ hsupp).deriv

/-- Non-positivity of the time derivative of $E_2[u(\cdot, t)]$ when $u(\cdot, t) \ge 0$
(Section 3, line 320). -/
theorem fourthOrderEnergy_deriv_nonpos {γ sigma : ℝ} {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s * deriv (fun z ↦
      (1 - γ) * u z s - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R)
    (hnonneg : ∀ x, 0 ≤ u x t) :
    deriv (fun s ↦ fourthOrderEnergy γ sigma A (fun x ↦ u x s)) t ≤ 0 := by
  rw [fourthOrderEnergy_deriv hA hu hsol hδ hsupp]
  refine neg_nonpos.mpr (integral_nonneg fun x ↦ ?_); have hx := hnonneg x; positivity

/-- Vanishing of the time derivative of $E_2[u(\cdot, t)]$ at a compactly supported steady state
(Section 3, line 320). -/
theorem fourthOrderEnergy_deriv_eq_zero_of_steadyState {γ sigma : ℝ} {A : ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s * deriv (fun z ↦
      (1 - γ) * u z s - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R)
    (hss : ∃ C : ℝ, ∀ x : ℝ, u x t * deriv (fun z ↦
      (1 - γ) * u z t - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z - A z) x = C) :
    deriv (fun s ↦ fourthOrderEnergy γ sigma A (fun x ↦ u x s)) t = 0 := by
  rw [fourthOrderEnergy_deriv hA hu hsol hδ hsupp,
    show (fun z ↦ (1 - γ) * u z t - A z -
        (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z) =
      fun z ↦ (1 - γ) * u z t -
        (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z - A z from
      funext fun z ↦ by ring]
  exact integral_two_mul_sq_eq_zero_of_flux_const (hsupp t ⟨by linarith, by linarith⟩) hss

/-! ### Conservation of Total Population Mass (`eq:p`) -/

private lemma totalMass_deriv_zero_of_flux {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R)
    {flux : ℝ → ℝ} (hflux : ContDiff ℝ 1 flux)
    (hflux_van : ∀ x ∉ Icc (-R) R, flux x = 0)
    (hpde : ∀ x, deriv (fun s ↦ u x s) t = deriv flux x) :
    deriv (fun s ↦ totalMass (fun x ↦ u x s)) t = 0 := by
  have hd : HasDerivAt (fun s ↦ totalMass (fun x ↦ u x s)) (∫ x, deriv (fun r ↦ u x r) t) t := by
    rw [show (fun s ↦ totalMass (fun x ↦ u x s)) = fun s ↦ ∫ x, u x s from
      funext fun s ↦ totalMass_def (fun x ↦ u x s)]
    exact hasDerivAt_integral_of_compact_box
      (F := fun s x ↦ u x s) (F' := fun s x ↦ deriv (fun r ↦ u x r) s) (R := R) hδ
      (hu.continuous.comp continuous_swap).continuousOn (continuous_time_deriv hu).continuousOn
      (fun s hs x hx ↦ notMem_tsupport_Icc (f := fun y ↦ u y s) (hsupp s hs) hx)
      (fun x hx ↦ notMem_tsupport_Icc (f := fun y ↦ deriv (fun r ↦ u y r) t)
        (tsupport_time_deriv_subset hδ hsupp) hx)
      (fun x _ s _ ↦ hasDerivAt_time_deriv hu x s)
  rw [hd.deriv]; simp_rw [hpde]
  let R' := max R 0 + 1
  have hvan : ∀ x ∉ Ioc (-R') R', deriv flux x = 0 := fun x hx ↦ by
    have hx_not : x ∉ Icc (-R) R := fun hm ↦ hx
      ⟨by linarith [hm.1, le_max_left R 0], by linarith [hm.2, le_max_left R 0]⟩
    have hev : flux =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hx_not] with y hy
      exact hflux_van y hy
    exact ((Filter.EventuallyEq.hasDerivAt_iff hev).mpr (hasDerivAt_const x (0 : ℝ))).deriv
  have hflux1 : ContDiff ℝ (0 + 1) flux := hflux
  rw [integral_eq_intervalIntegral_of_vanish (by positivity : 0 < R') hvan,
    intervalIntegral.integral_deriv_eq_sub (f := flux)
      (fun x _ ↦ (hflux.differentiable (by decide)) x)
      ((contDiff_succ_iff_deriv.mp hflux1).2.2.continuous.intervalIntegrable _ _),
    hflux_van R' (fun hm ↦ by linarith [hm.2, le_max_left R 0]),
    hflux_van (-R') (fun hm ↦ by linarith [hm.1, le_max_left R 0]), sub_self]

/-- Conservation of total population mass (`eq:p`) along compactly supported smooth solutions of
the non-dimensionalised Laplace aggregation-diffusion PDE (`eq:aggdiffnd`). -/
theorem totalMass_deriv_zero_laplace {γ m : ℝ} {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s *
      deriv (fun z ↦ u z s - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) :
    deriv (fun s ↦ totalMass (fun x ↦ u x s)) t = 0 := by
  have ht_mem : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hu_t_cd2 := contDiff_space_of_uncurry hu t
  have hu_t_supp := hasCompactSupport_of_tsupport_subset_Icc (hsupp t ht_mem)
  let Ψ : ℝ → ℝ := fun z ↦ u z t - γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z - A z
  have hΨ_cd2 : ContDiff ℝ 2 Ψ := (hu_t_cd2.sub (contDiff_const.mul
    (contDiff_two_nonlocalConv (laplaceKernel_neg m) (integrable_laplaceKernel m)
      hu_t_cd2 hu_t_supp))).sub hA
  exact totalMass_deriv_zero_of_flux (hu.of_le (by decide)) hδ hsupp
    ((hu_t_cd2.of_le (by decide)).mul (contDiff_succ_iff_deriv.mp hΨ_cd2).2.2)
    (fun x hx ↦ by simp [notMem_tsupport_Icc (hsupp t ht_mem) hx]) (fun x ↦ hsol x t)

/-- Conservation of total population mass (`eq:p`) along compactly supported smooth solutions of
the non-dimensionalised fourth-order aggregation-diffusion PDE (`eq:adfond`). -/
theorem totalMass_deriv_zero_fourthOrder {γ sigma : ℝ} {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hsol : ∀ x s : ℝ, deriv (fun r ↦ u x r) s = deriv (fun y ↦ u y s * deriv (fun z ↦
      (1 - γ) * u z s - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w s) z - A z) y) x)
    {t R δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ s ∈ Ioo (t - δ) (t + δ), tsupport (fun x ↦ u x s) ⊆ Icc (-R) R) :
    deriv (fun s ↦ totalMass (fun x ↦ u x s)) t = 0 := by
  have ht_mem : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hu_t_cd4 := contDiff_space_of_uncurry hu t
  have hu_t_cd2 : ContDiff ℝ 2 (fun x ↦ u x t) := hu_t_cd4.of_le (by decide)
  let Ψ : ℝ → ℝ := fun z ↦
    (1 - γ) * u z t - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z - A z
  have hΨ_cd2 : ContDiff ℝ 2 Ψ :=
    ((contDiff_const.mul hu_t_cd2).sub
      (contDiff_const.mul (contDiff_iteratedDeriv_two hu_t_cd4))).sub hA
  exact totalMass_deriv_zero_of_flux (hu.of_le (by decide)) hδ hsupp
    ((hu_t_cd2.of_le (by decide)).mul (contDiff_succ_iff_deriv.mp hΨ_cd2).2.2)
    (fun x hx ↦ by simp [notMem_tsupport_Icc (hsupp t ht_mem) hx]) (fun x ↦ hsol x t)

end

end Papers.arxiv_2409_10147
