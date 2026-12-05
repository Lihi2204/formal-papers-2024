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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_07973.Defs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Conservation Laws of the Gardner, KdV, and mKdV Equations

This module formalizes Section 5 (together with the KdV and mKdV specializations in Sections 11
and 12) of Hereman and Göktaş (*Using Symmetries to Investigate the Complete Integrability,
Solitary Wave Solutions and Solitons of the Gardner Equation*, `arXiv:2408.07973v1`).

## Main declarations

- Conservation law predicate & linearity (`\ref{conslawscalarpde}`): `IsConservationLaw`,
  `IsConservationLaw.zero`, `IsConservationLaw.add`, `IsConservationLaw.neg`,
  `IsConservationLaw.smul`, `IsConservationLaw.eulerOp_evolutionDeriv`.
- Analytic pointwise and integral conservation (`\ref{conservedquantity}`, `\ref{constantmotion}`):
  `hasDerivAt_jetEval_rho_add_flux`, `hasDerivAt_integral_jetEval_eq_zero`, `integral_jetEval_eq`,
  `hasDerivAt_intervalIntegral_jetEval_eq_zero`, `intervalIntegral_jetEval_eq`, the concrete
  periodic witness `conservationLaw_airy_periodic_witness`, and the concrete full-line
  transport-PDE Lorentzian witness `conservationLaw_fullLine_witness`.
- Explicit Gardner densities, fluxes, conservation laws, and weighted homogeneity
  (`\ref{gardnerconslaw1}`–`\ref{gardnerconslaw3}`): `gardnerRho1`, `gardnerFlux1`,
  `gardnerRho2`, `gardnerFlux2`, `gardnerRho3`, `gardnerFlux3`, `isConservationLaw_gardner1`,
  `isConservationLaw_gardner2`, `isConservationLaw_gardner3`, weighted-homogeneity theorems of
  ranks 1, 2, 4 (densities) and 3, 4, 6 (fluxes), and ranks 4, 5, 7 for the full conservation
  laws (`isWeightedHomogeneous_evolutionDeriv_gardnerRho1`–`3` and flux derivatives).
- Step-by-step scaling/Euler/homotopy derivation of $\rho^{(3)}$ and $J^{(3)}$
  (`\ref{gardnercandidaterho3}`–`\ref{gardnerJ3}`): `candidateRho3`,
  `evolutionDeriv_candidateRho3`, `eulerOp_evolutionDeriv_candidateRho3`,
  `eulerOp_evolutionDeriv_candidateRho3_eq_zero_iff`, `candidateRho3_unique_solution`,
  `evolutionDeriv_gardnerRho3`, `homotopyIntegrand_evolutionDeriv_gardnerRho3`,
  `neg_homotopyOp_evolutionDeriv_gardnerRho3`, and
  `neg_intervalIntegral_homotopyIntegrand_gardnerRho3`.
- KdV ($\beta = 0$, Section 11) and mKdV ($\alpha = 0$, Section 12) specializations:
  `isConservationLaw_kdv1`–`3` and `isConservationLaw_mkdv1`–`3`.
- Source discrepancy witness: `errata_euler_rho3_sign_counterexample`.

## Source correspondence

- `arXiv:2408.07973v1`, Section 5 (`\ref{conslawscalarpde}`–`\ref{constantmotion}`),
  Section 11 (KdV specialization, L2819–2824), and Section 12 (mKdV specialization, L2901–2904).

## Formalization notes

- In `\ref{gardnereulerux}` (L1121–1126), the right-hand side carries an overall minus sign
  $-4(6c_1 + \beta c_3)(u_x^3 + 3 u u_x u_{xx}) - 6\alpha(3c_2 + c_3) u_x u_{xx}$, whereas the
  exact variational derivative $\mathcal{L}_{u(x)}(E)$ of $E$ in `\ref{gardnerDtrho3evaluated}`
  has the opposite (positive) sign (`eulerOp_evolutionDeriv_candidateRho3`,
  `errata_euler_rho3_sign_counterexample`). The resulting linear system $6 c_1 + \beta c_3 = 0$,
  $3 c_2 + c_3 = 0$ and the final density $\rho^{(3)}$ and flux $J^{(3)}$ are unaffected.
-/

public section

namespace Papers.arxiv_2408_07973

open MvPolynomial PaperLib.MvPolynomial MeasureTheory Filter
open scoped Topology

/-! ### 1. Differential-algebraic conservation laws and analytic conserved quantities -/

section ConservationLawFramework

/-- Differential-algebraic conservation law predicate: $D_F(\rho) + D_x(J) = 0$ in the scalar
differential polynomial ring $R[X_n : n \in \mathbb{N}]$. -/
def IsConservationLaw {R : Type*} [CommRing R] (F ρ J : MvPolynomial ℕ R) : Prop :=
  evolutionDeriv F ρ + natShiftDerivation R J = 0

/-- Definitional characterization of `IsConservationLaw`. -/
lemma isConservationLaw_def {R : Type*} [CommRing R] (F ρ J : MvPolynomial ℕ R) :
    IsConservationLaw F ρ J = (evolutionDeriv F ρ + natShiftDerivation R J = 0) := by
  rfl

/-- Logical characterization of `IsConservationLaw`. -/
@[simp, grind =]
lemma isConservationLaw_iff {R : Type*} [CommRing R] {F ρ J : MvPolynomial ℕ R} :
    IsConservationLaw F ρ J ↔ evolutionDeriv F ρ + natShiftDerivation R J = 0 := by
  rfl

/-- The trivial pair $(0, 0)$ is a conservation law of every evolution PDE. -/
theorem IsConservationLaw.zero {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) :
    IsConservationLaw F 0 0 := by
  simp

/-- Sum of two conservation laws is a conservation law. -/
theorem IsConservationLaw.add {R : Type*} [CommRing R] {F ρ₁ J₁ ρ₂ J₂ : MvPolynomial ℕ R}
    (h₁ : IsConservationLaw F ρ₁ J₁) (h₂ : IsConservationLaw F ρ₂ J₂) :
    IsConservationLaw F (ρ₁ + ρ₂) (J₁ + J₂) := by
  rw [isConservationLaw_iff] at h₁ h₂ ⊢
  rw [map_add, map_add]
  linear_combination h₁ + h₂

/-- Negation of a conservation law is a conservation law. -/
theorem IsConservationLaw.neg {R : Type*} [CommRing R] {F ρ J : MvPolynomial ℕ R}
    (h : IsConservationLaw F ρ J) :
    IsConservationLaw F (-ρ) (-J) := by
  rw [isConservationLaw_iff] at h ⊢
  rw [map_neg, map_neg]
  linear_combination -h

/-- Constant scalar multiple of a conservation law is a conservation law. -/
theorem IsConservationLaw.smul {R : Type*} [CommRing R] {F ρ J : MvPolynomial ℕ R}
    (c : R) (h : IsConservationLaw F ρ J) :
    IsConservationLaw F (c • ρ) (c • J) := by
  rw [isConservationLaw_iff] at h ⊢
  rw [Derivation.map_smul, Derivation.map_smul, ← smul_add, h, smul_zero]

/-- Necessary exactness condition: for any conservation law $(F, \rho, J)$, the Euler operator
annihilates $D_F(\rho)$. -/
theorem IsConservationLaw.eulerOp_evolutionDeriv {R : Type*} [CommRing R]
    {F ρ J : MvPolynomial ℕ R} (h : IsConservationLaw F ρ J) :
    eulerOp (evolutionDeriv F ρ) = 0 := by
  have heq : evolutionDeriv F ρ = -natShiftDerivation R J :=
    eq_neg_of_add_eq_zero_left (isConservationLaw_iff.mp h)
  rw [heq, eulerOp_neg, eulerOp_natShiftDerivation, neg_zero]

/-- **Analytic pointwise conservation law**: along any jointly smooth solution $u$ of the
evolution PDE $u_t = F(u, u_x, \dots)$, a differential-algebraic conservation law $(F, \rho, J)$
yields $\partial_t (\rho[u]) + \partial_x (J[u]) = 0$ at every $(t, x) \in \mathbb{R}^2$. -/
theorem hasDerivAt_jetEval_rho_add_flux
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {u : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {F ρ J : MvPolynomial ℕ 𝕜}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (hcl : IsConservationLaw F ρ J) (t x : ℝ) :
    deriv (fun s ↦ jetEval u s x ρ) t + deriv (fun y ↦ jetEval u t y J) x = 0 := by
  have hspatial : ContDiff ℝ ⊤ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have ht := (hasDerivAt_jetEval_t hu hevo ρ t x).deriv
  have hx := (hasDerivAt_jetEval_x hspatial J x).deriv
  rw [ht, hx, ← map_add, isConservationLaw_iff.mp hcl, map_zero]

/-- Specialization of `hasDerivAt_jetEval_rho_add_flux` to jointly smooth Gardner solutions. -/
theorem IsGardnerSolution.hasDerivAt_jetEval_rho_add_flux
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α β : 𝕜} {u : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    (hsol : IsGardnerSolution α β u) {ρ J : MvPolynomial ℕ 𝕜}
    (hcl : IsConservationLaw (gardnerF α β) ρ J) (t x : ℝ) :
    deriv (fun s ↦ jetEval u s x ρ) t + deriv (fun y ↦ jetEval u t y J) x = 0 :=
  Papers.arxiv_2408_07973.hasDerivAt_jetEval_rho_add_flux hu hsol.evolution_eq hcl t x

/-- **Full-line conserved quantity**: along a jointly smooth evolution PDE solution $u$, under
dominated differentiation of $\rho[u]$ and decay of the flux $J[u]$ to $0$ as $x \to \pm\infty$,
$\frac{d}{dt}\int_{-\infty}^\infty \rho[u]\,dx = 0$. -/
theorem hasDerivAt_integral_jetEval_eq_zero
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {F ρ J : MvPolynomial ℕ ℝ}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (hcl : IsConservationLaw F ρ J) {t : ℝ}
    (hρ_int : Integrable (fun x ↦ jetEval u t x ρ))
    {bound : ℝ → ℝ} (hbound_int : Integrable bound)
    (hdom : ∃ ε > 0, ∀ s ∈ Metric.ball t ε, ∀ x : ℝ,
      ‖jetEval u s x (evolutionDeriv F ρ)‖ ≤ bound x)
    (hJ_bot : Tendsto (fun x ↦ jetEval u t x J) atBot (𝓝 0))
    (hJ_top : Tendsto (fun x ↦ jetEval u t x J) atTop (𝓝 0)) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, jetEval u s x ρ) 0 t := by
  obtain ⟨ε, hε, hle⟩ := hdom
  have hspatial : ∀ s : ℝ, ContDiff ℝ ⊤ (u s) := fun s ↦
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ jetEval u s x ρ) volume :=
    Filter.Eventually.of_forall fun s ↦
      (contDiff_jetEval_x (hspatial s) ρ).continuous.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun x ↦ jetEval u t x (evolutionDeriv F ρ)) volume :=
    (contDiff_jetEval_x (hspatial t) (evolutionDeriv F ρ)).continuous.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t ε,
      ‖jetEval u s x (evolutionDeriv F ρ)‖ ≤ bound x :=
    Filter.Eventually.of_forall fun x s hs ↦ hle s hs x
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun τ ↦ jetEval u τ x ρ) (jetEval u s x (evolutionDeriv F ρ)) s :=
    Filter.Eventually.of_forall fun x s _ ↦ hasDerivAt_jetEval_t hu hevo ρ s x
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hε)
    hF_meas hρ_int hF'_meas hbound hbound_int hdiff).2
  have hF'_int : Integrable (fun x ↦ jetEval u t x (evolutionDeriv F ρ)) :=
    hbound_int.mono' hF'_meas
      (Filter.Eventually.of_forall fun x ↦ hle t (Metric.mem_ball_self hε) x)
  have hflux_eq : ∀ x : ℝ,
      HasDerivAt (fun y ↦ -jetEval u t y J) (jetEval u t x (evolutionDeriv F ρ)) x := by
    intro x
    have hcl_eq : evolutionDeriv F ρ = -natShiftDerivation ℝ J :=
      eq_neg_of_add_eq_zero_left (isConservationLaw_iff.mp hcl)
    have hdx := (hasDerivAt_jetEval_x (hspatial t) J x).neg
    rwa [← map_neg, ← hcl_eq] at hdx
  have hint_zero : (∫ x : ℝ, jetEval u t x (evolutionDeriv F ρ)) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hflux_eq hF'_int
      (by simpa using hJ_bot.neg) (by simpa using hJ_top.neg)
    simpa using h
  rwa [hint_zero] at hd

/-- **Global full-line constant of motion**: if the hypotheses of
`hasDerivAt_integral_jetEval_eq_zero` hold at every time $t \in \mathbb{R}$, then
$\int_{-\infty}^\infty \rho[u(t_1)]\,dx = \int_{-\infty}^\infty \rho[u(t_2)]\,dx$. -/
theorem integral_jetEval_eq
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {F ρ J : MvPolynomial ℕ ℝ}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (hcl : IsConservationLaw F ρ J)
    (hρ_int : ∀ t : ℝ, Integrable (fun x ↦ jetEval u t x ρ))
    (hdom : ∀ t : ℝ, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∃ ε > 0, ∀ s ∈ Metric.ball t ε, ∀ x : ℝ,
        ‖jetEval u s x (evolutionDeriv F ρ)‖ ≤ bound x)
    (hJ_bot : ∀ t : ℝ, Tendsto (fun x ↦ jetEval u t x J) atBot (𝓝 0))
    (hJ_top : ∀ t : ℝ, Tendsto (fun x ↦ jetEval u t x J) atTop (𝓝 0))
    (t₁ t₂ : ℝ) :
    (∫ x : ℝ, jetEval u t₁ x ρ) = ∫ x : ℝ, jetEval u t₂ x ρ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ x : ℝ, jetEval u s x ρ) 0 t := fun t ↦ by
    obtain ⟨bound, hbi, hε⟩ := hdom t
    exact hasDerivAt_integral_jetEval_eq_zero hu hevo hcl (hρ_int t) hbi hε (hJ_bot t) (hJ_top t)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

private lemma contDiff_uncurry_iteratedDeriv_real {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ (Function.uncurry u)) (k : ℕ) :
    ContDiff ℝ ⊤ (Function.uncurry fun t x ↦ iteratedDeriv k (u t) x) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hu
  | succ k ih =>
    have hfun : (Function.uncurry fun t x ↦ iteratedDeriv (k + 1) (u t) x) =
        fun p : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry fun t x ↦ iteratedDeriv k (u t) x) p (0, 1) := by
      funext ⟨t, x⟩
      rw [Function.uncurry_apply_pair, iteratedDeriv_succ]
      have hf := (ih.differentiable (by norm_num) (t, x)).hasFDerivAt
      exact (hf.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv
    rw [hfun]
    exact (ih.fderiv_right (m := ⊤) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_uncurry_jetEval {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ (Function.uncurry u)) (P : MvPolynomial ℕ ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ jetEval u p.1 p.2 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [jetEval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, jetEval_X]
    exact hp.mul (contDiff_uncurry_iteratedDeriv_real hu k)

private lemma periodic_jetEval {u : ℝ → ℝ → ℝ} {t T : ℝ}
    (hper : Function.Periodic (u t) T) (P : MvPolynomial ℕ ℝ) :
    Function.Periodic (fun x ↦ jetEval u t x P) T := by
  induction P using MvPolynomial.induction_on with
  | C c => intro x; simp
  | add p q hp hq => intro x; simp only [map_add, hp x, hq x]
  | mul_X p k hp => intro x; simp only [map_mul, jetEval_X, hp x, (hper.iteratedDeriv k) x]

/-- **Periodic conserved quantity on `[0, T]`**: for any jointly smooth, spatially $T$-periodic
solution $u$ of $u_t = F(u, u_x, \dots)$ and any conservation law $(F, \rho, J)$,
$\frac{d}{dt}\int_0^T \rho[u]\,dx = 0$. -/
theorem hasDerivAt_intervalIntegral_jetEval_eq_zero
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {T : ℝ} (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    {F ρ J : MvPolynomial ℕ ℝ}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (hcl : IsConservationLaw F ρ J) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, jetEval u s x ρ) 0 t := by
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ jetEval u p.1 p.2 ρ) :=
    (contDiff_uncurry_jetEval hu ρ).of_le le_top
  obtain ⟨hint, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hG.contDiffOn (x₀ := t) (a := 0) (b := T) (Set.subset_univ _)
  have hfeq : ∀ x : ℝ,
      fderiv ℝ (fun p : ℝ × ℝ ↦ jetEval u p.1 p.2 ρ) (t, x) (1, 0) =
        jetEval u t x (evolutionDeriv F ρ) := by
    intro x
    have h1 : HasDerivAt (fun s ↦ jetEval u s x ρ)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ jetEval u p.1 p.2 ρ) (t, x) (1, 0)) t :=
      ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h1.unique (hasDerivAt_jetEval_t hu hevo ρ t x)
  have hspatial : ContDiff ℝ ⊤ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hflux : ∀ x : ℝ,
      HasDerivAt (fun y ↦ -jetEval u t y J) (jetEval u t x (evolutionDeriv F ρ)) x := by
    intro x
    have hcl_eq : evolutionDeriv F ρ = -natShiftDerivation ℝ J :=
      eq_neg_of_add_eq_zero_left (isConservationLaw_iff.mp hcl)
    have hdx := (hasDerivAt_jetEval_x hspatial J x).neg
    rwa [← map_neg, ← hcl_eq] at hdx
  have hint_eq : (∫ x in (0 : ℝ)..T,
      fderiv ℝ (fun p : ℝ × ℝ ↦ jetEval u p.1 p.2 ρ) (t, x) (1, 0)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hfeq x).symm ▸ hflux x) hint]
    have hp := periodic_jetEval (hper t) J 0
    simp only [zero_add] at hp
    simp [hp]
  rwa [hint_eq] at hd

/-- **Global periodic constant of motion on `[0, T]`**:
$\int_0^T \rho[u(t_1)]\,dx = \int_0^T \rho[u(t_2)]\,dx$. -/
theorem intervalIntegral_jetEval_eq
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {T : ℝ} (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    {F ρ J : MvPolynomial ℕ ℝ}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (hcl : IsConservationLaw F ρ J) (t₁ t₂ : ℝ) :
    (∫ x in (0 : ℝ)..T, jetEval u t₁ x ρ) = ∫ x in (0 : ℝ)..T, jetEval u t₂ x ρ := by
  have hd := hasDerivAt_intervalIntegral_jetEval_eq_zero hu hper hevo hcl
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

end ConservationLawFramework

/-! ### 2. Explicit Gardner densities, fluxes, and scaling homogeneity -/

section GardnerLaws

/-- First Gardner conserved density $\rho^{(1)} = u$. -/
noncomputable def gardnerRho1 {R : Type*} [CommRing R] : MvPolynomial ℕ R := X 0

/-- Definitional characterization of `gardnerRho1`. -/
lemma gardnerRho1_def {R : Type*} [CommRing R] :
    (gardnerRho1 : MvPolynomial ℕ R) = X 0 := by rfl

/-- Second Gardner conserved density $\rho^{(2)} = u^2$. -/
noncomputable def gardnerRho2 {R : Type*} [CommRing R] : MvPolynomial ℕ R := X 0 ^ 2

/-- Definitional characterization of `gardnerRho2`. -/
lemma gardnerRho2_def {R : Type*} [CommRing R] :
    (gardnerRho2 : MvPolynomial ℕ R) = X 0 ^ 2 := by rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- First Gardner flux $J^{(1)} = \tfrac{1}{2}\alpha u^2 + \tfrac{1}{3}\beta u^3 + u_{xx}$. -/
noncomputable def gardnerFlux1 (α β : R) : MvPolynomial ℕ R :=
  C (algebraMap ℚ R (1 / 2) * α) * X 0 ^ 2 +
    C (algebraMap ℚ R (1 / 3) * β) * X 0 ^ 3 + X 2

/-- Definitional characterization of `gardnerFlux1`. -/
lemma gardnerFlux1_def (α β : R) :
    gardnerFlux1 α β =
      C (algebraMap ℚ R (1 / 2) * α) * X 0 ^ 2 +
        C (algebraMap ℚ R (1 / 3) * β) * X 0 ^ 3 + X 2 := by
  rfl

/-- Second Gardner flux
$J^{(2)} = \tfrac{2}{3}\alpha u^3 + \tfrac{1}{2}\beta u^4 - u_x^2 + 2 u u_{xx}$. -/
noncomputable def gardnerFlux2 (α β : R) : MvPolynomial ℕ R :=
  C (algebraMap ℚ R (2 / 3) * α) * X 0 ^ 3 +
    C (algebraMap ℚ R (1 / 2) * β) * X 0 ^ 4 - X 1 ^ 2 + 2 * X 0 * X 2

/-- Definitional characterization of `gardnerFlux2`. -/
lemma gardnerFlux2_def (α β : R) :
    gardnerFlux2 α β =
      C (algebraMap ℚ R (2 / 3) * α) * X 0 ^ 3 +
        C (algebraMap ℚ R (1 / 2) * β) * X 0 ^ 4 - X 1 ^ 2 + 2 * X 0 * X 2 := by
  rfl

/-- Third Gardner conserved density $\rho^{(3)} = \alpha u^3 + \tfrac{1}{2}\beta u^4 - 3 u_x^2$. -/
noncomputable def gardnerRho3 (α β : R) : MvPolynomial ℕ R :=
  C α * X 0 ^ 3 + C (algebraMap ℚ R (1 / 2) * β) * X 0 ^ 4 - 3 * X 1 ^ 2

/-- Definitional characterization of `gardnerRho3`. -/
lemma gardnerRho3_def (α β : R) :
    gardnerRho3 α β =
      C α * X 0 ^ 3 + C (algebraMap ℚ R (1 / 2) * β) * X 0 ^ 4 - 3 * X 1 ^ 2 := by
  rfl

/-- Third Gardner flux $J^{(3)}$. -/
noncomputable def gardnerFlux3 (α β : R) : MvPolynomial ℕ R :=
  C (algebraMap ℚ R (3 / 4) * α ^ 2) * X 0 ^ 4 + C (α * β) * X 0 ^ 5 +
    C (algebraMap ℚ R (1 / 3) * β ^ 2) * X 0 ^ 6 - 6 * C α * X 0 * X 1 ^ 2 -
    6 * C β * X 0 ^ 2 * X 1 ^ 2 + 3 * C α * X 0 ^ 2 * X 2 + 2 * C β * X 0 ^ 3 * X 2 +
    3 * X 2 ^ 2 - 6 * X 1 * X 3

/-- Definitional characterization of `gardnerFlux3`. -/
lemma gardnerFlux3_def (α β : R) :
    gardnerFlux3 α β =
      C (algebraMap ℚ R (3 / 4) * α ^ 2) * X 0 ^ 4 + C (α * β) * X 0 ^ 5 +
        C (algebraMap ℚ R (1 / 3) * β ^ 2) * X 0 ^ 6 - 6 * C α * X 0 * X 1 ^ 2 -
        6 * C β * X 0 ^ 2 * X 1 ^ 2 + 3 * C α * X 0 ^ 2 * X 2 + 2 * C β * X 0 ^ 3 * X 2 +
        3 * X 2 ^ 2 - 6 * X 1 * X 3 := by
  rfl

private lemma ratMap_mul_nat_eq (q : ℚ) (n m : ℕ) (h : q * n = m) :
    algebraMap ℚ R q * (n : R) = (m : R) := by
  rw [← map_natCast (algebraMap ℚ R) n, ← map_mul, h, map_natCast]

private lemma deriv_C_zero {S : Type*} [CommRing S]
    (d : Derivation S (MvPolynomial ℕ S) (MvPolynomial ℕ S)) (r : S) : d (C r) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma deriv_ofNat_zero {S : Type*} [CommRing S]
    (d : Derivation S (MvPolynomial ℕ S) (MvPolynomial ℕ S)) (n : ℕ) [n.AtLeastTwo] :
    d (no_index (OfNat.ofNat n)) = 0 := by
  rw [← map_ofNat C n, deriv_C_zero]

/-- Verification of the first Gardner conservation law. -/
theorem isConservationLaw_gardner1 (α β : R) :
    IsConservationLaw (gardnerF α β) gardnerRho1 (gardnerFlux1 α β) := by
  rw [isConservationLaw_iff, gardnerRho1_def, gardnerFlux1_def, evolutionDeriv_X,
    Function.iterate_zero, id_eq, gardnerF_def]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
    natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : (C (algebraMap ℚ R (1 / 2) * α) * 2 : MvPolynomial ℕ R) = C α := by
    rw [← map_ofNat C 2, ← map_mul]
    congr 1; linear_combination α * ratMap_mul_nat_eq (R := R) (1 / 2) 2 1 (by norm_num)
  have h3 : (C (algebraMap ℚ R (1 / 3) * β) * 3 : MvPolynomial ℕ R) = C β := by
    rw [← map_ofNat C 3, ← map_mul]
    congr 1; linear_combination β * ratMap_mul_nat_eq (R := R) (1 / 3) 3 1 (by norm_num)
  linear_combination (X 0 * X 1) * h2 + (X 0 ^ 2 * X 1) * h3

/-- Verification of the second Gardner conservation law. -/
theorem isConservationLaw_gardner2 (α β : R) :
    IsConservationLaw (gardnerF α β) gardnerRho2 (gardnerFlux2 α β) := by
  rw [isConservationLaw_iff, gardnerRho2_def, gardnerFlux2_def]
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
    deriv_ofNat_zero, evolutionDeriv_X, natShiftDerivation_X, Function.iterate_zero, id_eq,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, gardnerF_def]
  have h2 : (C (algebraMap ℚ R (2 / 3) * α) * 3 : MvPolynomial ℕ R) = 2 * C α := by
    rw [← map_ofNat C 3, ← map_mul, ← map_ofNat C 2, ← map_mul]
    congr 1; linear_combination α * ratMap_mul_nat_eq (R := R) (2 / 3) 3 2 (by norm_num)
  have h4 : (C (algebraMap ℚ R (1 / 2) * β) * 4 : MvPolynomial ℕ R) = 2 * C β := by
    rw [← map_ofNat C 4, ← map_mul, ← map_ofNat C 2, ← map_mul]
    congr 1; linear_combination 2 * β * ratMap_mul_nat_eq (R := R) (1 / 2) 2 1 (by norm_num)
  linear_combination (X 0 ^ 2 * X 1) * h2 + (X 0 ^ 3 * X 1) * h4

/-- Verification of the third Gardner conservation law. -/
theorem isConservationLaw_gardner3 (α β : R) :
    IsConservationLaw (gardnerF α β) (gardnerRho3 α β) (gardnerFlux3 α β) := by
  rw [isConservationLaw_iff, gardnerRho3_def, gardnerFlux3_def]
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
    deriv_ofNat_zero, evolutionDeriv_X, natShiftDerivation_X, Function.iterate_zero,
    Function.iterate_one, id_eq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, gardnerF_def]
  have h12 : (C (algebraMap ℚ R (1 / 2) * β) * 4 : MvPolynomial ℕ R) = 2 * C β := by
    rw [← map_ofNat C 4, ← map_mul, ← map_ofNat C 2, ← map_mul]
    congr 1; linear_combination 2 * β * ratMap_mul_nat_eq (R := R) (1 / 2) 2 1 (by norm_num)
  have h34 : (C (algebraMap ℚ R (3 / 4) * α ^ 2) * 4 : MvPolynomial ℕ R) = 3 * C α ^ 2 := by
    rw [← map_ofNat C 4, ← map_mul, ← map_pow, ← map_ofNat C 3, ← map_mul]
    congr 1; linear_combination α ^ 2 * ratMap_mul_nat_eq (R := R) (3 / 4) 4 3 (by norm_num)
  have h13 : (C (algebraMap ℚ R (1 / 3) * β ^ 2) * 6 : MvPolynomial ℕ R) = 2 * C β ^ 2 := by
    rw [← map_ofNat C 6, ← map_mul, ← map_pow, ← map_ofNat C 2, ← map_mul]
    congr 1; linear_combination 2 * β ^ 2 * ratMap_mul_nat_eq (R := R) (1 / 3) 3 1 (by norm_num)
  rw [map_mul C α β]
  linear_combination
    (-(X 0 ^ 3 * (C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3))) * h12 +
    (X 0 ^ 3 * X 1) * h34 + (X 0 ^ 5 * X 1) * h13

private lemma isWH_C_mul {S : Type*} [CommRing S] {P : MvPolynomial (Option ℕ) S} {d : ℕ}
    (r : S) (hP : IsWeightedHomogeneous gardnerJetWeight P d) :
    IsWeightedHomogeneous gardnerJetWeight (C r * P) d := by
  simpa using (isWeightedHomogeneous_C gardnerJetWeight r).mul hP

private lemma isWH_nat_mul {S : Type*} [CommRing S] {P : MvPolynomial (Option ℕ) S} {d : ℕ}
    (n : ℕ) (hP : IsWeightedHomogeneous gardnerJetWeight P d) :
    IsWeightedHomogeneous gardnerJetWeight ((n : MvPolynomial (Option ℕ) S) * P) d := by
  simpa [map_natCast] using isWH_C_mul (n : S) hP

private lemma isWH_alpha {S : Type*} [CommRing S] :
    IsWeightedHomogeneous gardnerJetWeight (X none : MvPolynomial (Option ℕ) S) 1 := by
  simpa [gardnerJetWeight_none] using isWeightedHomogeneous_X (R := S) gardnerJetWeight none

private lemma isWH_u {S : Type*} [CommRing S] (k : ℕ) :
    IsWeightedHomogeneous gardnerJetWeight (X (some k) : MvPolynomial (Option ℕ) S) (k + 1) := by
  simpa [gardnerJetWeight_some] using isWeightedHomogeneous_X (R := S) gardnerJetWeight (some k)

/-- Rank-1 weighted homogeneity of $\rho^{(1)} = u$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerRho1 {S : Type*} [CommRing S] :
    IsWeightedHomogeneous gardnerJetWeight (X (some 0) : MvPolynomial (Option ℕ) S) 1 :=
  isWH_u 0

/-- Rank-3 weighted homogeneity of $J^{(1)}$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerFlux1 (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (1 / 2)) * X none * X (some 0) ^ 2 +
        C (algebraMap ℚ R (1 / 3) * β) * X (some 0) ^ 3 +
        X (some 2) : MvPolynomial (Option ℕ) R) 3 := by
  have t1 : IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (1 / 2)) * X none * X (some 0) ^ 2 : MvPolynomial (Option ℕ) R) 3 := by
    rw [mul_assoc]; exact isWH_C_mul _ (by simpa using isWH_alpha.mul ((isWH_u 0).pow 2))
  have t2 : IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (1 / 3) * β) * X (some 0) ^ 3 : MvPolynomial (Option ℕ) R) 3 :=
    isWH_C_mul _ (by simpa using (isWH_u 0).pow 3)
  exact (t1.add t2).add (isWH_u 2)

/-- Rank-2 weighted homogeneity of $\rho^{(2)} = u^2$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerRho2 {S : Type*} [CommRing S] :
    IsWeightedHomogeneous gardnerJetWeight ((X (some 0) : MvPolynomial (Option ℕ) S) ^ 2) 2 := by
  simpa using (isWH_u (S := S) 0).pow 2

/-- Rank-4 weighted homogeneity of $J^{(2)}$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerFlux2 (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (2 / 3)) * X none * X (some 0) ^ 3 +
        C (algebraMap ℚ R (1 / 2) * β) * X (some 0) ^ 4 -
        X (some 1) ^ 2 + 2 * X (some 0) * X (some 2) : MvPolynomial (Option ℕ) R) 4 := by
  have t1 : IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (2 / 3)) * X none * X (some 0) ^ 3 : MvPolynomial (Option ℕ) R) 4 := by
    rw [mul_assoc]; exact isWH_C_mul _ (by simpa using isWH_alpha.mul ((isWH_u 0).pow 3))
  have t2 : IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (1 / 2) * β) * X (some 0) ^ 4 : MvPolynomial (Option ℕ) R) 4 :=
    isWH_C_mul _ (by simpa using (isWH_u 0).pow 4)
  have t3 : IsWeightedHomogeneous gardnerJetWeight
      ((X (some 1) : MvPolynomial (Option ℕ) R) ^ 2) 4 := by simpa using (isWH_u 1).pow 2
  have t4 : IsWeightedHomogeneous gardnerJetWeight
      (2 * X (some 0) * X (some 2) : MvPolynomial (Option ℕ) R) 4 := by
    rw [mul_assoc]; exact isWH_nat_mul 2 (by simpa using (isWH_u 0).mul (isWH_u 2))
  exact ((t1.add t2).sub t3).add t4

/-- Rank-4 weighted homogeneity of $\rho^{(3)}$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerRho3 (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (X none * X (some 0) ^ 3 + C (algebraMap ℚ R (1 / 2) * β) * X (some 0) ^ 4 -
        3 * X (some 1) ^ 2 : MvPolynomial (Option ℕ) R) 4 := by
  have t1 : IsWeightedHomogeneous gardnerJetWeight
      (X none * X (some 0) ^ 3 : MvPolynomial (Option ℕ) R) 4 := by
    simpa using isWH_alpha.mul ((isWH_u 0).pow 3)
  have t2 : IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (1 / 2) * β) * X (some 0) ^ 4 : MvPolynomial (Option ℕ) R) 4 :=
    isWH_C_mul _ (by simpa using (isWH_u 0).pow 4)
  have t3 : IsWeightedHomogeneous gardnerJetWeight
      (3 * (X (some 1) : MvPolynomial (Option ℕ) R) ^ 2) 4 :=
    isWH_nat_mul 3 (by simpa using (isWH_u 1).pow 2)
  exact (t1.add t2).sub t3

/-- Rank-6 weighted homogeneity of $J^{(3)}$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerFlux3 (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (3 / 4)) * X none ^ 2 * X (some 0) ^ 4 +
        C β * X none * X (some 0) ^ 5 +
        C (algebraMap ℚ R (1 / 3) * β ^ 2) * X (some 0) ^ 6 -
        6 * X none * X (some 0) * X (some 1) ^ 2 -
        6 * C β * X (some 0) ^ 2 * X (some 1) ^ 2 +
        3 * X none * X (some 0) ^ 2 * X (some 2) +
        2 * C β * X (some 0) ^ 3 * X (some 2) +
        3 * X (some 2) ^ 2 - 6 * X (some 1) * X (some 3) : MvPolynomial (Option ℕ) R) 6 := by
  have t1 : IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (3 / 4)) * X none ^ 2 * X (some 0) ^ 4 : MvPolynomial (Option ℕ) R) 6 := by
    rw [mul_assoc]; exact isWH_C_mul _ (by simpa using (isWH_alpha.pow 2).mul ((isWH_u 0).pow 4))
  have t2 : IsWeightedHomogeneous gardnerJetWeight
      (C β * X none * X (some 0) ^ 5 : MvPolynomial (Option ℕ) R) 6 := by
    rw [mul_assoc]; exact isWH_C_mul _ (by simpa using isWH_alpha.mul ((isWH_u 0).pow 5))
  have t3 : IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (1 / 3) * β ^ 2) * X (some 0) ^ 6 : MvPolynomial (Option ℕ) R) 6 :=
    isWH_C_mul _ (by simpa using (isWH_u 0).pow 6)
  have t4 : IsWeightedHomogeneous gardnerJetWeight
      (6 * X none * X (some 0) * X (some 1) ^ 2 : MvPolynomial (Option ℕ) R) 6 := by
    rw [mul_assoc, mul_assoc]
    exact isWH_nat_mul 6 (by simpa using isWH_alpha.mul ((isWH_u 0).mul ((isWH_u 1).pow 2)))
  have t5 : IsWeightedHomogeneous gardnerJetWeight
      (6 * C β * X (some 0) ^ 2 * X (some 1) ^ 2 : MvPolynomial (Option ℕ) R) 6 := by
    rw [mul_assoc, mul_assoc]
    exact isWH_nat_mul 6 (isWH_C_mul β (by simpa using ((isWH_u 0).pow 2).mul ((isWH_u 1).pow 2)))
  have t6 : IsWeightedHomogeneous gardnerJetWeight
      (3 * X none * X (some 0) ^ 2 * X (some 2) : MvPolynomial (Option ℕ) R) 6 := by
    rw [mul_assoc, mul_assoc]
    exact isWH_nat_mul 3 (by simpa using isWH_alpha.mul (((isWH_u 0).pow 2).mul (isWH_u 2)))
  have t7 : IsWeightedHomogeneous gardnerJetWeight
      (2 * C β * X (some 0) ^ 3 * X (some 2) : MvPolynomial (Option ℕ) R) 6 := by
    rw [mul_assoc, mul_assoc]
    exact isWH_nat_mul 2 (isWH_C_mul β (by simpa using ((isWH_u 0).pow 3).mul (isWH_u 2)))
  have t8 : IsWeightedHomogeneous gardnerJetWeight
      (3 * (X (some 2) : MvPolynomial (Option ℕ) R) ^ 2) 6 :=
    isWH_nat_mul 3 (by simpa using (isWH_u 2).pow 2)
  have t9 : IsWeightedHomogeneous gardnerJetWeight
      (6 * X (some 1) * X (some 3) : MvPolynomial (Option ℕ) R) 6 := by
    rw [mul_assoc]; exact isWH_nat_mul 6 (by simpa using (isWH_u 1).mul (isWH_u 3))
  exact (((((((t1.add t2).add t3).sub t4).sub t5).add t6).add t7).add t8).sub t9

/-- Rank-4 weighted homogeneity of $D_t(\rho^{(1)}) = -(\alpha u u_x + \beta u^2 u_x + u_{3x})$
under `gardnerJetWeight` (with `X none = α` of weight 1 and `X (some k) = u_{kx}` of weight
`k + 1`). -/
theorem isWeightedHomogeneous_evolutionDeriv_gardnerRho1 {S : Type*} [CommRing S] (β : S) :
    IsWeightedHomogeneous gardnerJetWeight
      (MvPolynomial.aeval (fun k : ℕ ↦ (X (some k) : MvPolynomial (Option ℕ) S))
        (evolutionDeriv (gardnerF (X none : MvPolynomial (Option ℕ) S) (C β))
          gardnerRho1)) 4 := by
  rw [gardnerRho1_def, evolutionDeriv_X, Function.iterate_zero, id_eq, gardnerF_def]
  simp only [map_neg, map_add, map_mul, map_pow, aeval_C, aeval_X]
  exact (isWeightedHomogeneous_gardner_rhs β).neg

/-- Rank-4 weighted homogeneity of $D_x(J^{(1)})$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_natShiftDerivation_gardnerFlux1 (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (MvPolynomial.aeval (fun k : ℕ ↦ (X (some k) : MvPolynomial (Option ℕ) R))
        (natShiftDerivation (MvPolynomial (Option ℕ) R)
          (gardnerFlux1 (X none : MvPolynomial (Option ℕ) R) (C β)))) 4 := by
  have hcl := eq_neg_of_add_eq_zero_right
    (isConservationLaw_iff.mp
      (isConservationLaw_gardner1 (X none : MvPolynomial (Option ℕ) R) (C β)))
  rw [hcl, map_neg]
  exact (isWeightedHomogeneous_evolutionDeriv_gardnerRho1 β).neg

/-- Rank-5 weighted homogeneity of $D_t(\rho^{(2)}) = D_t(u^2)$ under `gardnerJetWeight` (with
`X none = α` of weight 1 and `X (some k) = u_{kx}` of weight `k + 1`). -/
theorem isWeightedHomogeneous_evolutionDeriv_gardnerRho2 {S : Type*} [CommRing S] (β : S) :
    IsWeightedHomogeneous gardnerJetWeight
      (MvPolynomial.aeval (fun k : ℕ ↦ (X (some k) : MvPolynomial (Option ℕ) S))
        (evolutionDeriv (gardnerF (X none : MvPolynomial (Option ℕ) S) (C β))
          gardnerRho2)) 5 := by
  rw [gardnerRho2_def, Derivation.leibniz_pow, evolutionDeriv_X, Function.iterate_zero, id_eq,
    gardnerF_def]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_neg, map_add,
    map_mul, map_pow, map_ofNat, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  have h2u : IsWeightedHomogeneous gardnerJetWeight
      (2 * X (some 0) : MvPolynomial (Option ℕ) S) 1 :=
    isWH_nat_mul 2 (isWH_u 0)
  convert (h2u.mul (isWeightedHomogeneous_gardner_rhs β)).neg using 1
  ring

/-- Rank-5 weighted homogeneity of $D_x(J^{(2)})$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_natShiftDerivation_gardnerFlux2 (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (MvPolynomial.aeval (fun k : ℕ ↦ (X (some k) : MvPolynomial (Option ℕ) R))
        (natShiftDerivation (MvPolynomial (Option ℕ) R)
          (gardnerFlux2 (X none : MvPolynomial (Option ℕ) R) (C β)))) 5 := by
  have hcl := eq_neg_of_add_eq_zero_right
    (isConservationLaw_iff.mp
      (isConservationLaw_gardner2 (X none : MvPolynomial (Option ℕ) R) (C β)))
  rw [hcl, map_neg]
  exact (isWeightedHomogeneous_evolutionDeriv_gardnerRho2 β).neg

end GardnerLaws

/-! ### 3. Step-by-step derivation of $\rho^{(3)}$ and $J^{(3)}$ via Euler & homotopy operators -/

section DerivationRho3

private lemma vars_sub_add {S : Type*} [CommRing S] {p q : MvPolynomial ℕ S} {s : Finset ℕ}
    (hp : p.vars ⊆ s) (hq : q.vars ⊆ s) : (p + q).vars ⊆ s :=
  (vars_add_subset p q).trans (Finset.union_subset hp hq)

private lemma vars_sub_mul {S : Type*} [CommRing S] {p q : MvPolynomial ℕ S} {s : Finset ℕ}
    (hp : p.vars ⊆ s) (hq : q.vars ⊆ s) : (p * q).vars ⊆ s :=
  (vars_mul p q).trans (Finset.union_subset hp hq)

private lemma vars_sub_pow {S : Type*} [CommRing S] {p : MvPolynomial ℕ S} {s : Finset ℕ}
    {n : ℕ} (hp : p.vars ⊆ s) : (p ^ n).vars ⊆ s :=
  (vars_pow p n).trans hp

private lemma vars_sub_C {S : Type*} [CommRing S] {r : S} {s : Finset ℕ} :
    (C r : MvPolynomial ℕ S).vars ⊆ s := by simp

private lemma vars_sub_neg {S : Type*} [CommRing S] {p : MvPolynomial ℕ S} {s : Finset ℕ}
    (hp : p.vars ⊆ s) : (-p).vars ⊆ s := by
  rw [neg_eq_neg_one_mul]
  exact vars_sub_mul (by rw [← map_one C, ← map_neg C]; exact vars_sub_C) hp

private lemma vars_sub_sub {S : Type*} [CommRing S] {p q : MvPolynomial ℕ S} {s : Finset ℕ}
    (hp : p.vars ⊆ s) (hq : q.vars ⊆ s) : (p - q).vars ⊆ s := by
  rw [sub_eq_add_neg]; exact vars_sub_add hp (vars_sub_neg hq)

private lemma vars_sub_nat {S : Type*} [CommRing S] {n : ℕ} {s : Finset ℕ} :
    (n : MvPolynomial ℕ S).vars ⊆ s := by
  rw [← map_natCast C n]; exact vars_sub_C

private lemma vars_sub_X {S : Type*} [CommRing S] {k : ℕ} {s : Finset ℕ} (hk : k ∈ s) :
    (X k : MvPolynomial ℕ S).vars ⊆ s := by
  by_cases hnt : Nontrivial S
  · rw [vars_X]; exact Finset.singleton_subset_iff.mpr hk
  · have := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim (X k : MvPolynomial ℕ S) 0]; simp

/-- Candidate rank-4 conserved density $\rho = c_1 u^4 + c_2 \alpha u^3 + c_3 u_x^2$. -/
noncomputable def candidateRho3 {R : Type*} [CommRing R] (c₁ c₂ c₃ α : R) : MvPolynomial ℕ R :=
  C c₁ * X 0 ^ 4 + C (c₂ * α) * X 0 ^ 3 + C c₃ * X 1 ^ 2

/-- Definitional characterization of `candidateRho3`. -/
lemma candidateRho3_def {R : Type*} [CommRing R] (c₁ c₂ c₃ α : R) :
    candidateRho3 c₁ c₂ c₃ α = C c₁ * X 0 ^ 4 + C (c₂ * α) * X 0 ^ 3 + C c₃ * X 1 ^ 2 := by
  rfl

/-- Exact expanded term-for-term formula for $E = D_t(\rho)$ on `candidateRho3`. -/
theorem evolutionDeriv_candidateRho3 {R : Type*} [CommRing R] (c₁ c₂ c₃ α β : R) :
    evolutionDeriv (gardnerF α β) (candidateRho3 c₁ c₂ c₃ α) =
      -(C (α * (4 * c₁ + 3 * β * c₂)) * X 0 ^ 4 * X 1 +
        C (4 * β * c₁) * X 0 ^ 5 * X 1 +
        C (4 * c₁) * X 0 ^ 3 * X 3 +
        C (3 * α ^ 2 * c₂) * X 0 ^ 3 * X 1 +
        C (3 * α * c₂) * X 0 ^ 2 * X 3 +
        C (2 * α * c₃) * X 1 ^ 3 +
        C (2 * α * c₃) * X 0 * X 1 * X 2 +
        C (4 * β * c₃) * X 0 * X 1 ^ 3 +
        C (2 * β * c₃) * X 0 ^ 2 * X 1 * X 2 +
        C (2 * c₃) * X 1 * X 4) := by
  rw [candidateRho3_def]
  simp only [map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
    evolutionDeriv_X, natShiftDerivation_X, Function.iterate_zero, Function.iterate_one, id_eq,
    gardnerF_def, smul_eq_mul, nsmul_eq_mul, map_mul, map_pow, map_ofNat]
  ring

/-- **Euler operator identity for `candidateRho3`**:
$\mathcal{L}_{u(x)}(E) = +4(6 c_1 + \beta c_3)(u_x^3 + 3 u u_x u_{xx})
+ 6\alpha(3 c_2 + c_3) u_x u_{xx}$ (note the positive sign on the RHS). -/
theorem eulerOp_evolutionDeriv_candidateRho3 {R : Type*} [CommRing R] (c₁ c₂ c₃ α β : R) :
    eulerOp (evolutionDeriv (gardnerF α β) (candidateRho3 c₁ c₂ c₃ α)) =
      4 * C (6 * c₁ + β * c₃) * (X 1 ^ 3 + 3 * X 0 * X 1 * X 2) +
        6 * C (α * (3 * c₂ + c₃)) * X 1 * X 2 := by
  set E := evolutionDeriv (gardnerF α β) (candidateRho3 c₁ c₂ c₃ α)
  have hE := evolutionDeriv_candidateRho3 c₁ c₂ c₃ α β
  have hvars : E.vars ⊆ Finset.range 5 := by
    rw [show E = _ from hE]
    have h0 : (X 0 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h1 : (X 1 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h2 : (X 2 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h3 : (X 3 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h4 : (X 4 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    refine vars_sub_neg (vars_sub_add (vars_sub_add (vars_sub_add (vars_sub_add
      (vars_sub_add (vars_sub_add (vars_sub_add (vars_sub_add (vars_sub_add ?_ ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_)
    · exact vars_sub_mul (vars_sub_mul vars_sub_C (vars_sub_pow h0)) h1
    · exact vars_sub_mul (vars_sub_mul vars_sub_C (vars_sub_pow h0)) h1
    · exact vars_sub_mul (vars_sub_mul vars_sub_C (vars_sub_pow h0)) h3
    · exact vars_sub_mul (vars_sub_mul vars_sub_C (vars_sub_pow h0)) h1
    · exact vars_sub_mul (vars_sub_mul vars_sub_C (vars_sub_pow h0)) h3
    · exact vars_sub_mul vars_sub_C (vars_sub_pow h1)
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_C h0) h1) h2
    · exact vars_sub_mul (vars_sub_mul vars_sub_C h0) (vars_sub_pow h1)
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_C (vars_sub_pow h0)) h1) h2
    · exact vars_sub_mul (vars_sub_mul vars_sub_C h1) h4
  rw [eulerOp_eq_sum hvars, show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    pow_zero, pow_one, one_smul, Function.iterate_zero, Function.iterate_one, id_eq]
  have hp4 : pderiv 4 E = -(C (2 * c₃) * X 1) := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 4),
      pderiv_X_of_ne (by decide : (1 : ℕ) ≠ 4), pderiv_X_of_ne (by decide : (2 : ℕ) ≠ 4),
      pderiv_X_of_ne (by decide : (3 : ℕ) ≠ 4), smul_eq_mul, nsmul_eq_mul]
    ring
  have hd4 : (⇑(natShiftDerivation R))^[4] (pderiv 4 E) = -(C (2 * c₃) * X 5) := by
    have hstep : ∀ k : ℕ,
        natShiftDerivation R (-(C (2 * c₃) * X k)) = -(C (2 * c₃) * X (k + 1)) := fun k ↦ by
      rw [map_neg, Derivation.leibniz, deriv_C_zero, natShiftDerivation_X, smul_eq_mul, smul_zero,
        add_zero]
    rw [show (⇑(natShiftDerivation R))^[4] (pderiv 4 E) =
        natShiftDerivation R (natShiftDerivation R
          (natShiftDerivation R (natShiftDerivation R (pderiv 4 E)))) from rfl,
      hp4, hstep 1, hstep 2, hstep 3, hstep 4]
  have hp3 : pderiv 3 E = -(C (4 * c₁) * X 0 ^ 3 + C (3 * α * c₂) * X 0 ^ 2) := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 3),
      pderiv_X_of_ne (by decide : (1 : ℕ) ≠ 3), pderiv_X_of_ne (by decide : (2 : ℕ) ≠ 3),
      pderiv_X_of_ne (by decide : (4 : ℕ) ≠ 3), smul_eq_mul, nsmul_eq_mul]
    ring
  have hd3_1 : natShiftDerivation R (pderiv 3 E) =
      -(C (4 * c₁) * (3 * X 0 ^ 2 * X 1) + C (3 * α * c₂) * (2 * X 0 * X 1)) := by
    rw [hp3]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hd3_2 : natShiftDerivation R (natShiftDerivation R (pderiv 3 E)) =
      -(C (4 * c₁) * (6 * X 0 * X 1 ^ 2 + 3 * X 0 ^ 2 * X 2) +
        C (3 * α * c₂) * (2 * X 1 ^ 2 + 2 * X 0 * X 2)) := by
    rw [hd3_1]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hd3 : (⇑(natShiftDerivation R))^[3] (pderiv 3 E) =
      -(C (4 * c₁) * (6 * X 1 ^ 3 + 18 * X 0 * X 1 * X 2 + 3 * X 0 ^ 2 * X 3) +
        C (3 * α * c₂) * (6 * X 1 * X 2 + 2 * X 0 * X 3)) := by
    rw [show (⇑(natShiftDerivation R))^[3] (pderiv 3 E) =
        natShiftDerivation R (natShiftDerivation R (natShiftDerivation R (pderiv 3 E))) from rfl,
      hd3_2]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hp2 : pderiv 2 E = -(C (2 * α * c₃) * X 0 * X 1 + C (2 * β * c₃) * X 0 ^ 2 * X 1) := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : ℕ) ≠ 2), pderiv_X_of_ne (by decide : (3 : ℕ) ≠ 2),
      pderiv_X_of_ne (by decide : (4 : ℕ) ≠ 2), smul_eq_mul, nsmul_eq_mul]
    ring
  have hd2_1 : natShiftDerivation R (pderiv 2 E) =
      -(C (2 * α * c₃) * (X 1 ^ 2 + X 0 * X 2) +
        C (2 * β * c₃) * (2 * X 0 * X 1 ^ 2 + X 0 ^ 2 * X 2)) := by
    rw [hp2]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hd2 : (⇑(natShiftDerivation R))^[2] (pderiv 2 E) =
      -(C (2 * α * c₃) * (3 * X 1 * X 2 + X 0 * X 3) +
        C (2 * β * c₃) * (2 * X 1 ^ 3 + 6 * X 0 * X 1 * X 2 + X 0 ^ 2 * X 3)) := by
    rw [show (⇑(natShiftDerivation R))^[2] (pderiv 2 E) =
        natShiftDerivation R (natShiftDerivation R (pderiv 2 E)) from rfl, hd2_1]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hp1 : pderiv 1 E =
      -(C (α * (4 * c₁ + 3 * β * c₂)) * X 0 ^ 4 + C (4 * β * c₁) * X 0 ^ 5 +
        C (3 * α ^ 2 * c₂) * X 0 ^ 3 + 3 * C (2 * α * c₃) * X 1 ^ 2 +
        C (2 * α * c₃) * X 0 * X 2 + 3 * C (4 * β * c₃) * X 0 * X 1 ^ 2 +
        C (2 * β * c₃) * X 0 ^ 2 * X 2 + C (2 * c₃) * X 4) := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : ℕ) ≠ 1), pderiv_X_of_ne (by decide : (3 : ℕ) ≠ 1),
      pderiv_X_of_ne (by decide : (4 : ℕ) ≠ 1), smul_eq_mul, nsmul_eq_mul]
    ring
  have hd1 : natShiftDerivation R (pderiv 1 E) =
      -(C (α * (4 * c₁ + 3 * β * c₂)) * (4 * X 0 ^ 3 * X 1) +
        C (4 * β * c₁) * (5 * X 0 ^ 4 * X 1) + C (3 * α ^ 2 * c₂) * (3 * X 0 ^ 2 * X 1) +
        C (2 * α * c₃) * (7 * X 1 * X 2 + X 0 * X 3) +
        C (4 * β * c₃) * (3 * X 1 ^ 3 + 6 * X 0 * X 1 * X 2) +
        C (2 * β * c₃) * (2 * X 0 * X 1 * X 2 + X 0 ^ 2 * X 3) + C (2 * c₃) * X 5) := by
    rw [hp1]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hp0 : pderiv 0 E =
      -(C (α * (4 * c₁ + 3 * β * c₂)) * (4 * X 0 ^ 3 * X 1) +
        C (4 * β * c₁) * (5 * X 0 ^ 4 * X 1) + C (4 * c₁) * (3 * X 0 ^ 2 * X 3) +
        C (3 * α ^ 2 * c₂) * (3 * X 0 ^ 2 * X 1) + C (3 * α * c₂) * (2 * X 0 * X 3) +
        C (2 * α * c₃) * (X 1 * X 2) + C (4 * β * c₃) * X 1 ^ 3 +
        C (2 * β * c₃) * (2 * X 0 * X 1 * X 2)) := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : ℕ) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : ℕ) ≠ 0), pderiv_X_of_ne (by decide : (3 : ℕ) ≠ 0),
      pderiv_X_of_ne (by decide : (4 : ℕ) ≠ 0), smul_eq_mul, nsmul_eq_mul]
    ring
  rw [hp0, hd1, hd2, hd3, hd4]
  simp only [show (-1 : R) ^ 2 = 1 by ring, show (-1 : R) ^ 3 = -1 by ring,
    show (-1 : R) ^ 4 = 1 by ring, one_smul, neg_smul, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- **Counterexample showing the Euler operator on $E = D_t(\rho)$ has a positive leading sign**:
for nonzero Gardner parameters $\alpha = 1, \beta = 1$ and $(c_1, c_2, c_3) = (1, 1, 0)$ over
$\mathbb{Q}$, $\mathcal{L}_{u(x)}(E) = +24(u_x^3 + 3 u u_x u_{xx}) + 18 u_x u_{xx}$ rather than
its negation (evaluating to $24 \ne -24$ at $u_x = 1, u = u_{xx} = 0$). -/
theorem errata_euler_rho3_sign_counterexample :
    let E := evolutionDeriv (gardnerF (1 : ℚ) 1) (candidateRho3 1 1 0 1)
    eulerOp E = 24 * (X 1 ^ 3 + 3 * X 0 * X 1 * X 2) + 18 * X 1 * X 2 ∧
      eulerOp E ≠ -(4 * C (6 * (1 : ℚ) + 1 * 0) * (X 1 ^ 3 + 3 * X 0 * X 1 * X 2) +
        6 * C ((1 : ℚ) * (3 * 1 + 0)) * X 1 * X 2) := by
  dsimp only
  have heq : eulerOp (evolutionDeriv (gardnerF (1 : ℚ) 1) (candidateRho3 1 1 0 1)) =
      24 * (X 1 ^ 3 + 3 * X 0 * X 1 * X 2) + 18 * X 1 * X 2 := by
    rw [eulerOp_evolutionDeriv_candidateRho3]
    simp only [mul_zero, add_zero, mul_one, one_mul, map_ofNat]
    ring
  refine ⟨heq, ?_⟩
  intro hcontra
  rw [heq] at hcontra
  have heval := congr_arg (MvPolynomial.eval (fun k : ℕ ↦ if k = 1 then (1 : ℚ) else 0)) hcontra
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat, eval_C, eval_X] at heval
  norm_num at heval

/-- Exactness equivalence for `candidateRho3` over any integral domain of characteristic zero:
$\mathcal{L}_u(D_t \rho) = 0 \iff 6 c_1 + \beta c_3 = 0 \wedge \alpha (3 c_2 + c_3) = 0$. -/
theorem eulerOp_evolutionDeriv_candidateRho3_eq_zero_iff
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (c₁ c₂ c₃ α β : R) :
    eulerOp (evolutionDeriv (gardnerF α β) (candidateRho3 c₁ c₂ c₃ α)) = 0 ↔
      6 * c₁ + β * c₃ = 0 ∧ α * (3 * c₂ + c₃) = 0 := by
  rw [eulerOp_evolutionDeriv_candidateRho3]
  constructor
  · intro h
    have hv1 := congr_arg (MvPolynomial.eval (fun k : ℕ ↦ if k = 1 then (1 : R) else 0)) h
    have hv2 := congr_arg
      (MvPolynomial.eval (fun k : ℕ ↦ if k = 1 ∨ k = 2 then (1 : R) else 0)) h
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, eval_C, eval_X] at hv1 hv2
    norm_num at hv1 hv2
    rw [hv1, mul_zero, zero_add] at hv2
    have h2 : α * (3 * c₂ + c₃) = 0 := (mul_eq_zero.mp hv2).resolve_left (by norm_num)
    exact ⟨hv1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- Unique determination of $(c_1, c_2) = (\beta / 2, 1)$ once $c_3 = -3$ and $\alpha \ne 0$,
recovering `gardnerRho3`. -/
theorem candidateRho3_unique_solution {K : Type*} [Field K] [CharZero K]
    {α β c₁ c₂ : K} (hα : α ≠ 0) :
    (eulerOp (evolutionDeriv (gardnerF α β) (candidateRho3 c₁ c₂ (-3) α)) = 0 ↔
        c₁ = β / 2 ∧ c₂ = 1) ∧
      candidateRho3 (β / 2) 1 (-3) α = gardnerRho3 α β := by
  constructor
  · rw [eulerOp_evolutionDeriv_candidateRho3_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : 3 * c₂ + -3 = 0 := (mul_eq_zero.mp h2).resolve_left hα
      have h6ne : (6 : K) ≠ 0 := by norm_num
      have h3ne : (3 : K) ≠ 0 := by norm_num
      refine ⟨?_, ?_⟩
      · apply mul_left_cancel₀ h6ne
        have hb : (6 : K) * (β / 2) = 3 * β := by
          have h2ne : (2 : K) ≠ 0 := by norm_num
          field_simp [h2ne]; ring
        rw [hb]
        linear_combination h1
      · apply mul_left_cancel₀ h3ne
        linear_combination h2'
    · rintro ⟨rfl, rfl⟩
      have h2ne : (2 : K) ≠ 0 := by norm_num
      constructor
      · field_simp [h2ne]; ring
      · ring
  · rw [candidateRho3_def, gardnerRho3_def]
    have hhalf : algebraMap ℚ K (1 / 2) * β = β / 2 := by
      rw [map_div₀, map_one, map_ofNat]; ring
    rw [hhalf, one_mul, map_neg, map_ofNat]
    ring

/-- Exact expanded form of $E = D_t(\rho^{(3)})$. -/
theorem evolutionDeriv_gardnerRho3 {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    evolutionDeriv (gardnerF α β) (gardnerRho3 α β) =
      -(5 * C (α * β) * X 0 ^ 4 * X 1 + 2 * C (β ^ 2) * X 0 ^ 5 * X 1 +
        2 * C β * X 0 ^ 3 * X 3 + 3 * C (α ^ 2) * X 0 ^ 3 * X 1 +
        3 * C α * X 0 ^ 2 * X 3 - 6 * C α * X 1 ^ 3 - 12 * C β * X 0 * X 1 ^ 3 -
        6 * C α * X 0 * X 1 * X 2 - 6 * C β * X 0 ^ 2 * X 1 * X 2 - 6 * X 1 * X 4) := by
  have hcand : gardnerRho3 α β = candidateRho3 (algebraMap ℚ R (1 / 2) * β) 1 (-3) α := by
    rw [gardnerRho3_def, candidateRho3_def, one_mul, map_neg, map_ofNat]
    ring
  rw [hcand, evolutionDeriv_candidateRho3]
  have hhalf := ratMap_mul_nat_eq (R := R) (1 / 2) 2 1 (by norm_num)
  have h12 : 4 * (algebraMap ℚ R (1 / 2) * β) = 2 * β := by linear_combination 2 * β * hhalf
  have h4b : 4 * β * (algebraMap ℚ R (1 / 2) * β) = 2 * β ^ 2 := by
    linear_combination 2 * β ^ 2 * hhalf
  have h5ab : α * (4 * (algebraMap ℚ R (1 / 2) * β) + 3 * β * 1) = 5 * (α * β) := by
    linear_combination α * h12
  rw [h5ab, h4b, h12]
  simp only [map_mul, map_neg, map_ofNat, mul_one]
  ring

/-- Rank-7 weighted homogeneity of $D_t(\rho^{(3)})$ under `gardnerJetWeight` (with `X none = α`
of weight 1 and `X (some k) = u_{kx}` of weight `k + 1`). -/
theorem isWeightedHomogeneous_evolutionDeriv_gardnerRho3 {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (MvPolynomial.aeval (fun k : ℕ ↦ (X (some k) : MvPolynomial (Option ℕ) R))
        (evolutionDeriv (gardnerF (X none : MvPolynomial (Option ℕ) R) (C β))
          (gardnerRho3 (X none) (C β)))) 7 := by
  rw [evolutionDeriv_gardnerRho3]
  simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_C, aeval_X]
  have t1 : IsWeightedHomogeneous gardnerJetWeight
      (5 * (X none * C β) * X (some 0) ^ 4 * X (some 1) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 5
      (isWH_C_mul β ((isWH_alpha.mul ((isWH_u 0).pow 4)).mul (isWH_u 1))) using 1
    ring
  have t2 : IsWeightedHomogeneous gardnerJetWeight
      (2 * C β ^ 2 * X (some 0) ^ 5 * X (some 1) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 2
      (isWH_C_mul (β ^ 2) (((isWH_u 0).pow 5).mul (isWH_u 1))) using 1
    rw [map_pow]; ring
  have t3 : IsWeightedHomogeneous gardnerJetWeight
      (2 * C β * X (some 0) ^ 3 * X (some 3) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 2 (isWH_C_mul β (((isWH_u 0).pow 3).mul (isWH_u 3))) using 1
    ring
  have t4 : IsWeightedHomogeneous gardnerJetWeight
      (3 * X none ^ 2 * X (some 0) ^ 3 * X (some 1) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 3 (((isWH_alpha.pow 2).mul ((isWH_u 0).pow 3)).mul (isWH_u 1)) using 1
    ring
  have t5 : IsWeightedHomogeneous gardnerJetWeight
      (3 * X none * X (some 0) ^ 2 * X (some 3) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 3 ((isWH_alpha.mul ((isWH_u 0).pow 2)).mul (isWH_u 3)) using 1
    ring
  have t6 : IsWeightedHomogeneous gardnerJetWeight
      (6 * X none * X (some 1) ^ 3 : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 6 (isWH_alpha.mul ((isWH_u 1).pow 3)) using 1
    ring
  have t7 : IsWeightedHomogeneous gardnerJetWeight
      (12 * C β * X (some 0) * X (some 1) ^ 3 : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 12 (isWH_C_mul β ((isWH_u 0).mul ((isWH_u 1).pow 3))) using 1
    ring
  have t8 : IsWeightedHomogeneous gardnerJetWeight
      (6 * X none * X (some 0) * X (some 1) * X (some 2) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 6 (((isWH_alpha.mul (isWH_u 0)).mul (isWH_u 1)).mul (isWH_u 2)) using 1
    ring
  have t9 : IsWeightedHomogeneous gardnerJetWeight
      (6 * C β * X (some 0) ^ 2 * X (some 1) * X (some 2) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 6
      (isWH_C_mul β ((((isWH_u 0).pow 2).mul (isWH_u 1)).mul (isWH_u 2))) using 1
    ring
  have t10 : IsWeightedHomogeneous gardnerJetWeight
      (6 * X (some 1) * X (some 4) : MvPolynomial (Option ℕ) R) 7 := by
    convert isWH_nat_mul 6 ((isWH_u 1).mul (isWH_u 4)) using 1
    ring
  exact (((((((((t1.add t2).add t3).add t4).add t5).sub t6).sub t7).sub t8).sub t9).sub t10).neg

/-- Rank-7 weighted homogeneity of $D_x(J^{(3)})$ under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_natShiftDerivation_gardnerFlux3 {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (MvPolynomial.aeval (fun k : ℕ ↦ (X (some k) : MvPolynomial (Option ℕ) R))
        (natShiftDerivation (MvPolynomial (Option ℕ) R)
          (gardnerFlux3 (X none : MvPolynomial (Option ℕ) R) (C β)))) 7 := by
  have hcl := eq_neg_of_add_eq_zero_right
    (isConservationLaw_iff.mp
      (isConservationLaw_gardner3 (X none : MvPolynomial (Option ℕ) R) (C β)))
  rw [hcl, map_neg]
  exact (isWeightedHomogeneous_evolutionDeriv_gardnerRho3 β).neg

/-- Exact homotopy integrand $I_u(E)$ for $E = D_t(\rho^{(3)})$. -/
theorem homotopyIntegrand_evolutionDeriv_gardnerRho3 {R : Type*} [CommRing R] [Algebra ℚ R]
    (α β : R) :
    homotopyIntegrand (evolutionDeriv (gardnerF α β) (gardnerRho3 α β)) =
      -(3 * C (α ^ 2) * X 0 ^ 4 + 5 * C (α * β) * X 0 ^ 5 + 2 * C (β ^ 2) * X 0 ^ 6 -
        18 * C α * X 0 * X 1 ^ 2 - 24 * C β * X 0 ^ 2 * X 1 ^ 2 +
        9 * C α * X 0 ^ 2 * X 2 + 8 * C β * X 0 ^ 3 * X 2 +
        6 * X 2 ^ 2 - 12 * X 1 * X 3) := by
  set E := evolutionDeriv (gardnerF α β) (gardnerRho3 α β)
  have hE := evolutionDeriv_gardnerRho3 α β
  have hvars : E.vars ⊆ Finset.range 5 := by
    rw [show E = _ from hE]
    have h0 : (X 0 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h1 : (X 1 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h2 : (X 2 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h3 : (X 3 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    have h4 : (X 4 : MvPolynomial ℕ R).vars ⊆ Finset.range 5 := vars_sub_X (by decide)
    refine vars_sub_neg (vars_sub_sub (vars_sub_sub (vars_sub_sub (vars_sub_sub (vars_sub_sub
      (vars_sub_add (vars_sub_add (vars_sub_add (vars_sub_add ?_ ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_)
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) (vars_sub_pow h0)) h1
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) (vars_sub_pow h0)) h1
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) (vars_sub_pow h0)) h3
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) (vars_sub_pow h0)) h1
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) (vars_sub_pow h0)) h3
    · exact vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) (vars_sub_pow h1)
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) h0) (vars_sub_pow h1)
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C) h0) h1)
        h2
    · exact vars_sub_mul (vars_sub_mul (vars_sub_mul (vars_sub_mul vars_sub_nat vars_sub_C)
        (vars_sub_pow h0)) h1) h2
    · exact vars_sub_mul (vars_sub_mul vars_sub_nat h1) h4
  rw [homotopyIntegrand_eq_sum hvars, show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show Finset.range 1 = {0} by decide, show Finset.range 2 = {0, 1} by decide,
    show Finset.range 3 = {0, 1, 2} by decide, show Finset.range 4 = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Nat.sub_self, Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, show (-1 : R) ^ 2 = 1 by ring,
    show (-1 : R) ^ 3 = -1 by ring, one_smul, neg_smul, Function.iterate_zero,
    Function.iterate_one, id_eq]
  have hp1 : pderiv 1 E =
      -(5 * C (α * β) * X 0 ^ 4 + 2 * C (β ^ 2) * X 0 ^ 5 + 3 * C (α ^ 2) * X 0 ^ 3 -
        18 * C α * X 1 ^ 2 - 36 * C β * X 0 * X 1 ^ 2 - 6 * C α * X 0 * X 2 -
        6 * C β * X 0 ^ 2 * X 2 - 6 * X 4) := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : ℕ) ≠ 1), pderiv_X_of_ne (by decide : (3 : ℕ) ≠ 1),
      pderiv_X_of_ne (by decide : (4 : ℕ) ≠ 1), smul_eq_mul, nsmul_eq_mul]
    ring
  have hp2 : pderiv 2 E = 6 * C α * X 0 * X 1 + 6 * C β * X 0 ^ 2 * X 1 := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : ℕ) ≠ 2), pderiv_X_of_ne (by decide : (3 : ℕ) ≠ 2),
      pderiv_X_of_ne (by decide : (4 : ℕ) ≠ 2), smul_eq_mul, nsmul_eq_mul]
    ring
  have hp3 : pderiv 3 E = -(3 * C α * X 0 ^ 2 + 2 * C β * X 0 ^ 3) := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 3),
      pderiv_X_of_ne (by decide : (1 : ℕ) ≠ 3), pderiv_X_of_ne (by decide : (2 : ℕ) ≠ 3),
      pderiv_X_of_ne (by decide : (4 : ℕ) ≠ 3), smul_eq_mul, nsmul_eq_mul]
    ring
  have hp4 : pderiv 4 E = 6 * X 1 := by
    rw [show E = _ from hE]
    simp only [map_neg, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : ℕ) ≠ 4),
      pderiv_X_of_ne (by decide : (1 : ℕ) ≠ 4), pderiv_X_of_ne (by decide : (2 : ℕ) ≠ 4),
      pderiv_X_of_ne (by decide : (3 : ℕ) ≠ 4), smul_eq_mul, nsmul_eq_mul]
    ring
  have hd2_1 : natShiftDerivation R (pderiv 2 E) =
      6 * C α * (X 1 ^ 2 + X 0 * X 2) + 6 * C β * (2 * X 0 * X 1 ^ 2 + X 0 ^ 2 * X 2) := by
    rw [hp2]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hd3_1 : natShiftDerivation R (pderiv 3 E) =
      -(6 * C α * X 0 * X 1 + 6 * C β * X 0 ^ 2 * X 1) := by
    rw [hp3]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hd3_2 : (⇑(natShiftDerivation R))^[2] (pderiv 3 E) =
      -(6 * C α * (X 1 ^ 2 + X 0 * X 2) + 6 * C β * (2 * X 0 * X 1 ^ 2 + X 0 ^ 2 * X 2)) := by
    rw [show (⇑(natShiftDerivation R))^[2] (pderiv 3 E) =
        natShiftDerivation R (natShiftDerivation R (pderiv 3 E)) from rfl, hd3_1]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, deriv_C_zero,
      deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hd4_1 : natShiftDerivation R (pderiv 4 E) = 6 * X 2 := by
    rw [hp4, Derivation.leibniz, deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, smul_zero,
      add_zero]
  have hd4_2 : (⇑(natShiftDerivation R))^[2] (pderiv 4 E) = 6 * X 3 := by
    rw [show (⇑(natShiftDerivation R))^[2] (pderiv 4 E) =
        natShiftDerivation R (natShiftDerivation R (pderiv 4 E)) from rfl,
      hd4_1, Derivation.leibniz, deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, smul_zero,
      add_zero]
  have hd4_3 : (⇑(natShiftDerivation R))^[3] (pderiv 4 E) = 6 * X 4 := by
    rw [show (⇑(natShiftDerivation R))^[3] (pderiv 4 E) =
        natShiftDerivation R ((⇑(natShiftDerivation R))^[2] (pderiv 4 E)) from rfl,
      hd4_2, Derivation.leibniz, deriv_ofNat_zero, natShiftDerivation_X, smul_eq_mul, smul_zero,
      add_zero]
  rw [hd4_3, hd4_2, hd4_1, hd3_2, hd3_1, hd2_1, hp1, hp2, hp3, hp4]
  ring

private lemma invDegreeScale_neg {R : Type*} [CommRing R] [Algebra ℚ R] (P : MvPolynomial ℕ R) :
    invDegreeScale (-P) = -invDegreeScale P := by
  rw [← neg_one_smul R P, invDegreeScale_smul, neg_one_smul]

private lemma invDegreeScale_C_mul_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : R) (k n : ℕ) :
    invDegreeScale (C a * (X k : MvPolynomial ℕ R) ^ n) =
      C (algebraMap ℚ R (n : ℚ)⁻¹ * a) * X k ^ n := by
  have hm : ∀ r : R, C r * (X k : MvPolynomial ℕ R) ^ n = monomial (Finsupp.single k n) r :=
    fun r ↦ by rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hm a, hm _, invDegreeScale_monomial]
  simp [Finsupp.sum_single_index]

private lemma invDegreeScale_C_mul_pow_mul_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : R) (i j m n : ℕ) :
    invDegreeScale (C a * (X i : MvPolynomial ℕ R) ^ m * X j ^ n) =
      C (algebraMap ℚ R ((m + n : ℕ) : ℚ)⁻¹ * a) * X i ^ m * X j ^ n := by
  have hm : ∀ r : R, C r * (X i : MvPolynomial ℕ R) ^ m * X j ^ n =
      monomial (Finsupp.single i m + Finsupp.single j n) r := fun r ↦ by
    rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  rw [hm a, hm _, invDegreeScale_monomial]
  have hsum : ((Finsupp.single i m + Finsupp.single j n).sum fun _ e ↦ (e : ℚ)) =
      ((m + n : ℕ) : ℚ) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ by push_cast; rfl)]
    simp [Finsupp.sum_single_index]
  rw [hsum]

private lemma ratMap_inv_mul_int {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (m : ℤ) (a : R) :
    algebraMap ℚ R (n : ℚ)⁻¹ * ((m : R) * a) = algebraMap ℚ R ((m : ℚ) / n) * a := by
  rw [← mul_assoc, ← map_intCast (algebraMap ℚ R) m, ← map_mul, div_eq_inv_mul]

/-- **Homotopy operator flux inversion**:
$-\mathcal{H}_u(D_t \rho^{(3)}) = J^{(3)}$ over every $\mathbb{Q}$-algebra. -/
theorem neg_homotopyOp_evolutionDeriv_gardnerRho3 {R : Type*} [CommRing R] [Algebra ℚ R]
    (α β : R) :
    -homotopyOp (evolutionDeriv (gardnerF α β) (gardnerRho3 α β)) = gardnerFlux3 α β := by
  rw [homotopyOp_def, homotopyIntegrand_evolutionDeriv_gardnerRho3, invDegreeScale_neg, neg_neg]
  have hrew :
      (3 * C (α ^ 2) * X 0 ^ 4 + 5 * C (α * β) * X 0 ^ 5 + 2 * C (β ^ 2) * X 0 ^ 6 -
        18 * C α * X 0 * X 1 ^ 2 - 24 * C β * X 0 ^ 2 * X 1 ^ 2 +
        9 * C α * X 0 ^ 2 * X 2 + 8 * C β * X 0 ^ 3 * X 2 + 6 * X 2 ^ 2 - 12 * X 1 * X 3 :
        MvPolynomial ℕ R) =
      C (((3 : ℤ) : R) * α ^ 2) * X 0 ^ 4 + C (((5 : ℤ) : R) * (α * β)) * X 0 ^ 5 +
        C (((2 : ℤ) : R) * β ^ 2) * X 0 ^ 6 + C (((-18 : ℤ) : R) * α) * X 0 ^ 1 * X 1 ^ 2 +
        C (((-24 : ℤ) : R) * β) * X 0 ^ 2 * X 1 ^ 2 +
        C (((9 : ℤ) : R) * α) * X 0 ^ 2 * X 2 ^ 1 +
        C (((8 : ℤ) : R) * β) * X 0 ^ 3 * X 2 ^ 1 + C (((6 : ℤ) : R) * (1 : R)) * X 2 ^ 2 +
        C (((-12 : ℤ) : R) * (1 : R)) * X 1 ^ 1 * X 3 ^ 1 := by
    simp only [map_mul, map_neg, map_ofNat, Int.cast_neg, Int.cast_ofNat, pow_one, mul_one]
    ring
  rw [hrew]
  simp only [invDegreeScale_add, invDegreeScale_C_mul_pow, invDegreeScale_C_mul_pow_mul_pow,
    ratMap_inv_mul_int]
  rw [show ((3 : ℤ) : ℚ) / (4 : ℕ) = 3 / 4 by norm_num,
    show ((5 : ℤ) : ℚ) / (5 : ℕ) = 1 by norm_num,
    show ((2 : ℤ) : ℚ) / (6 : ℕ) = 1 / 3 by norm_num,
    show ((-18 : ℤ) : ℚ) / ((1 + 2 : ℕ) : ℚ) = -6 by norm_num,
    show ((-24 : ℤ) : ℚ) / ((2 + 2 : ℕ) : ℚ) = -6 by norm_num,
    show ((9 : ℤ) : ℚ) / ((2 + 1 : ℕ) : ℚ) = 3 by norm_num,
    show ((8 : ℤ) : ℚ) / ((3 + 1 : ℕ) : ℚ) = 2 by norm_num,
    show ((6 : ℤ) : ℚ) / (2 : ℕ) = 3 by norm_num,
    show ((-12 : ℤ) : ℚ) / ((1 + 1 : ℕ) : ℚ) = -6 by norm_num]
  rw [map_one (algebraMap ℚ R),
    show algebraMap ℚ R (-6) = -6 by rw [map_neg, map_ofNat],
    show algebraMap ℚ R 3 = 3 by rw [map_ofNat],
    show algebraMap ℚ R 2 = 2 by rw [map_ofNat],
    gardnerFlux3_def]
  simp only [map_neg, map_ofNat, map_mul, one_mul, mul_one, pow_one]
  ring

/-- **Real one-dimensional integral representation of $J^{(3)}$**:
$-\int_0^1 (I_u E)[\lambda v]\,\frac{d\lambda}{\lambda} = J^{(3)}[v]$ for every jet vector
$v : \mathbb{N} \to \mathbb{R}$. -/
theorem neg_intervalIntegral_homotopyIntegrand_gardnerRho3 (α β : ℝ) (v : ℕ → ℝ) :
    -(∫ lam in (0 : ℝ)..1,
      MvPolynomial.eval (fun k ↦ lam * v k)
        (homotopyIntegrand (evolutionDeriv (gardnerF α β) (gardnerRho3 α β))) / lam) =
      MvPolynomial.eval v (gardnerFlux3 α β) := by
  rw [intervalIntegral_homotopyIntegrand_eq_homotopyOp, ← map_neg,
    neg_homotopyOp_evolutionDeriv_gardnerRho3]

end DerivationRho3

/-! ### 4. Specializations to KdV ($\beta = 0$, Section 11) and mKdV ($\alpha = 0$, Section 12) -/

section Specializations

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- First KdV conservation law ($\beta = 0$):
$D_t(u) + D_x(\tfrac{1}{2}\alpha u^2 + u_{xx}) = 0$. -/
theorem isConservationLaw_kdv1 (α : R) :
    IsConservationLaw (gardnerF α 0) (X 0) (C (algebraMap ℚ R (1 / 2) * α) * X 0 ^ 2 + X 2) := by
  have h := isConservationLaw_gardner1 α (0 : R)
  rw [gardnerRho1_def, gardnerFlux1_def] at h
  simp only [mul_zero, map_zero, zero_mul, add_zero] at h
  exact h

/-- Second KdV conservation law ($\beta = 0$):
$D_t(u^2) + D_x(\tfrac{2}{3}\alpha u^3 - u_x^2 + 2 u u_{xx}) = 0$. -/
theorem isConservationLaw_kdv2 (α : R) :
    IsConservationLaw (gardnerF α 0) (X 0 ^ 2)
      (C (algebraMap ℚ R (2 / 3) * α) * X 0 ^ 3 - X 1 ^ 2 + 2 * X 0 * X 2) := by
  have h := isConservationLaw_gardner2 α (0 : R)
  rw [gardnerRho2_def, gardnerFlux2_def] at h
  simp only [mul_zero, map_zero, zero_mul, add_zero] at h
  exact h

/-- Third KdV conservation law ($\beta = 0$):
$D_t(\alpha u^3 - 3 u_x^2) + D_x(\tfrac{3}{4}\alpha^2 u^4 - 6\alpha u u_x^2 + 3\alpha u^2 u_{xx}
+ 3 u_{xx}^2 - 6 u_x u_{3x}) = 0$. -/
theorem isConservationLaw_kdv3 (α : R) :
    IsConservationLaw (gardnerF α 0) (C α * X 0 ^ 3 - 3 * X 1 ^ 2)
      (C (algebraMap ℚ R (3 / 4) * α ^ 2) * X 0 ^ 4 - 6 * C α * X 0 * X 1 ^ 2 +
        3 * C α * X 0 ^ 2 * X 2 + 3 * X 2 ^ 2 - 6 * X 1 * X 3) := by
  have h := isConservationLaw_gardner3 α (0 : R)
  rw [gardnerRho3_def, gardnerFlux3_def] at h
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), map_zero, zero_mul, mul_zero,
    add_zero, sub_zero] at h
  exact h

/-- First mKdV conservation law ($\alpha = 0$):
$D_t(u) + D_x(\tfrac{1}{3}\beta u^3 + u_{xx}) = 0$. -/
theorem isConservationLaw_mkdv1 (β : R) :
    IsConservationLaw (gardnerF 0 β) (X 0) (C (algebraMap ℚ R (1 / 3) * β) * X 0 ^ 3 + X 2) := by
  have h := isConservationLaw_gardner1 (0 : R) β
  rw [gardnerRho1_def, gardnerFlux1_def] at h
  simp only [mul_zero, map_zero, zero_mul, zero_add] at h
  exact h

/-- Second mKdV conservation law ($\alpha = 0$):
$D_t(u^2) + D_x(\tfrac{1}{2}\beta u^4 - u_x^2 + 2 u u_{xx}) = 0$. -/
theorem isConservationLaw_mkdv2 (β : R) :
    IsConservationLaw (gardnerF 0 β) (X 0 ^ 2)
      (C (algebraMap ℚ R (1 / 2) * β) * X 0 ^ 4 - X 1 ^ 2 + 2 * X 0 * X 2) := by
  have h := isConservationLaw_gardner2 (0 : R) β
  rw [gardnerRho2_def, gardnerFlux2_def] at h
  simp only [mul_zero, map_zero, zero_mul, zero_add] at h
  exact h

/-- Third mKdV conservation law ($\alpha = 0$):
$D_t(\tfrac{1}{2}\beta u^4 - 3 u_x^2) + D_x(\tfrac{1}{3}\beta^2 u^6 - 6\beta u^2 u_x^2
+ 2\beta u^3 u_{xx} + 3 u_{xx}^2 - 6 u_x u_{3x}) = 0$. -/
theorem isConservationLaw_mkdv3 (β : R) :
    IsConservationLaw (gardnerF 0 β)
      (C (algebraMap ℚ R (1 / 2) * β) * X 0 ^ 4 - 3 * X 1 ^ 2)
      (C (algebraMap ℚ R (1 / 3) * β ^ 2) * X 0 ^ 6 - 6 * C β * X 0 ^ 2 * X 1 ^ 2 +
        2 * C β * X 0 ^ 3 * X 2 + 3 * X 2 ^ 2 - 6 * X 1 * X 3) := by
  have h := isConservationLaw_gardner3 (0 : R) β
  rw [gardnerRho3_def, gardnerFlux3_def] at h
  simp only [mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), map_zero,
    zero_add, add_zero, sub_zero] at h
  exact h

end Specializations

section NonVacuityWitness

/-- Non-vacuity witness for `hasDerivAt_intervalIntegral_jetEval_eq_zero` and
`intervalIntegral_jetEval_eq`: the non-constant jointly smooth spatially $2\pi$-periodic
traveling wave $u(t, x) = \sin(x + t)$ solves the linear Airy equation $u_t = -u_{3x}$
(`F = -X 3`), which admits the conservation law `IsConservationLaw (-X 3) (X 0) (X 2)`. -/
theorem conservationLaw_airy_periodic_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ Real.sin (x + t)
    ContDiff ℝ ⊤ (Function.uncurry u) ∧
      (∀ t : ℝ, Function.Periodic (u t) (2 * Real.pi)) ∧
      (∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y (-X 3)) ∧
      IsConservationLaw (-X 3) (X 0 : MvPolynomial ℕ ℝ) (X 2) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..2 * Real.pi, jetEval u s x (X 0)) 0 t) ∧
      (∀ t₁ t₂ : ℝ,
        (∫ x in (0 : ℝ)..2 * Real.pi, jetEval u t₁ x (X 0)) =
          ∫ x in (0 : ℝ)..2 * Real.pi, jetEval u t₂ x (X 0)) ∧
      u 0 (Real.pi / 2) = 1 ∧ u 0 0 = 0 ∧ u 0 (Real.pi / 2) ≠ u 0 0 := by
  intro u
  have hu : ContDiff ℝ ⊤ (Function.uncurry u) :=
    Real.contDiff_sin.comp (contDiff_snd.add contDiff_fst)
  have hper : ∀ t : ℝ, Function.Periodic (u t) (2 * Real.pi) := fun t x ↦ by
    dsimp only [u]
    rw [show x + 2 * Real.pi + t = (x + t) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hevo : ∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y (-X 3) := by
    intro s y
    have hdt : HasDerivAt (fun τ ↦ Real.sin (y + τ)) (Real.cos (y + s)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (y + s)).comp s ((hasDerivAt_id s).const_add y)
    have hx1 : ∀ x : ℝ, deriv (fun z ↦ Real.sin (z + s)) x = Real.cos (x + s) := fun x ↦ by
      simp
    have hx2 : ∀ x : ℝ, iteratedDeriv 2 (fun z ↦ Real.sin (z + s)) x = -Real.sin (x + s) :=
      fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, funext hx1]; simp
    have hx3 : iteratedDeriv 3 (fun z ↦ Real.sin (z + s)) y = -Real.cos (y + s) := by
      rw [iteratedDeriv_succ, funext hx2]; simp
    rw [map_neg, jetEval_X]
    change deriv (fun τ ↦ Real.sin (y + τ)) s = -iteratedDeriv 3 (fun z ↦ Real.sin (z + s)) y
    rw [hdt.deriv, hx3, neg_neg]
  have hcl : IsConservationLaw (-X 3) (X 0 : MvPolynomial ℕ ℝ) (X 2) := by
    rw [isConservationLaw_iff, evolutionDeriv_X, Function.iterate_zero, id_eq,
      natShiftDerivation_X, neg_add_cancel]
  refine ⟨hu, hper, hevo, hcl,
    fun t ↦ hasDerivAt_intervalIntegral_jetEval_eq_zero hu hper hevo hcl t,
    fun t₁ t₂ ↦ intervalIntegral_jetEval_eq hu hper hevo hcl t₁ t₂,
    by simp [u, Real.sin_pi_div_two], by simp [u, Real.sin_zero],
    by simp [u, Real.sin_pi_div_two, Real.sin_zero]⟩

private lemma fullLine_lorentz_hasDerivAt_x (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 + (y - t) ^ 2)⁻¹)
      (-2 * (x - t) * (1 + (x - t) ^ 2)⁻¹ ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + (y - t) ^ 2) (2 * (x - t)) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - t) * (y - t)) (2 * (x - t)) x := by
      convert hlin.mul hlin using 1; ring
    exact (show (fun y : ℝ ↦ 1 + (y - t) ^ 2) = fun y ↦ 1 + (y - t) * (y - t) from
      funext fun y ↦ by ring) ▸ hsq.const_add (1 : ℝ)
  exact (h1.inv (by positivity)).congr_deriv (by rw [div_eq_mul_inv, inv_pow]; ring)

private lemma fullLine_lorentz_hasDerivAt_t (t x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (1 + (x - τ) ^ 2)⁻¹)
      (2 * (x - t) * (1 + (x - t) ^ 2)⁻¹ ^ 2) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) t := (hasDerivAt_id t).const_sub x
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 + (x - τ) ^ 2) (-2 * (x - t)) t := by
    have hsq : HasDerivAt (fun τ : ℝ ↦ (x - τ) * (x - τ)) (-2 * (x - t)) t := by
      convert hlin.mul hlin using 1; ring
    exact (show (fun τ : ℝ ↦ 1 + (x - τ) ^ 2) = fun τ ↦ 1 + (x - τ) * (x - τ) from
      funext fun τ ↦ by ring) ▸ hsq.const_add (1 : ℝ)
  exact (h1.inv (by positivity)).congr_deriv (by rw [div_eq_mul_inv, inv_pow]; ring)

private lemma fullLine_lorentz_integrable (t : ℝ) :
    Integrable (fun x : ℝ ↦ (1 + (x - t) ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.comp_sub_right t

private lemma fullLine_lorentz_dom (t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun t x ↦ (1 + (x - t) ^ 2)⁻¹
    ∃ bound : ℝ → ℝ, Integrable bound ∧ ∀ s ∈ Metric.ball t 1, ∀ x : ℝ,
      ‖jetEval u s x (evolutionDeriv (-X 1) (X 0))‖ ≤ bound x ∧
      ‖deriv (fun τ ↦ jetEval u τ x (X 0)) s‖ ≤ bound x := by
  dsimp only
  let u : ℝ → ℝ → ℝ := fun t x ↦ (1 + (x - t) ^ 2)⁻¹
  have hu : ContDiff ℝ ⊤ (Function.uncurry u) :=
    (contDiff_const.add ((contDiff_snd.sub contDiff_fst).pow 2)).inv fun _ ↦ by positivity
  have hevo : ∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y (-X 1) := fun s y ↦ by
    rw [map_neg, jetEval_X, iteratedDeriv_one, (fullLine_lorentz_hasDerivAt_t s y).deriv,
      (fullLine_lorentz_hasDerivAt_x s y).deriv]; ring
  let bound : ℝ → ℝ := fun x ↦ (8 : ℝ) * (1 + (x - t) ^ 2)⁻¹
  refine ⟨bound, (fullLine_lorentz_integrable t).const_mul 8, fun s hs x ↦ ?_⟩
  have hdt : HasDerivAt (fun τ ↦ jetEval u τ x (X 0))
      (2 * (x - s) * (1 + (x - s) ^ 2)⁻¹ ^ 2) s :=
    (show (fun τ ↦ jetEval u τ x (X 0)) = fun τ ↦ u τ x from
      funext fun τ ↦ by simp [jetEval_X]) ▸ fullLine_lorentz_hasDerivAt_t s x
  have hst : |s - t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
  have hcmp : 1 + (x - t) ^ 2 ≤ 4 * (1 + (x - s) ^ 2) := by
    nlinarith [(abs_lt.mp hst).1, (abs_lt.mp hst).2, sq_nonneg (x - s),
      sq_nonneg (x - s + 1), sq_nonneg (x - s - 1)]
  have hnorm : ‖2 * (x - s) * (1 + (x - s) ^ 2)⁻¹ ^ 2‖ ≤ bound x := by
    have hpos : 0 < 1 + (x - s) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) 2)]
    have hxs : |x - s| ≤ 1 + (x - s) ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x - s + 1 / 2)],
      by nlinarith [sq_nonneg (x - s - 1 / 2)]⟩
    calc 2 * |x - s| * (1 + (x - s) ^ 2)⁻¹ ^ 2
        ≤ 2 * (1 + (x - s) ^ 2) * (1 + (x - s) ^ 2)⁻¹ ^ 2 := by gcongr
      _ = 2 * (1 + (x - s) ^ 2)⁻¹ := by field_simp [hpos.ne']
      _ ≤ 2 * (4 * (1 + (x - t) ^ 2)⁻¹) := by
        gcongr; rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + (x - t) ^ 2),
          inv_mul_eq_div, div_le_iff₀ hpos]; exact hcmp
      _ = bound x := by dsimp [bound]; ring
  rw [(hasDerivAt_jetEval_t hu hevo (X 0) s x).unique hdt, hdt.deriv]; exact ⟨hnorm, hnorm⟩

/-- Non-vacuity witness for `hasDerivAt_integral_jetEval_eq_zero` and `integral_jetEval_eq`:
the smooth Lorentzian traveling wave $u(t, x) = (1 + (x - t)^2)^{-1}$ solves the transport PDE
$u_t = -u_x$ (`F = -X 1`) and satisfies `IsConservationLaw (-X 1) (X 0) (X 0)` with global
integrability, dominated differentiation, and spatial flux decay on $\mathbb{R}$. -/
theorem conservationLaw_fullLine_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ (1 + (x - t) ^ 2)⁻¹
    let F : MvPolynomial ℕ ℝ := -X 1
    let ρ : MvPolynomial ℕ ℝ := X 0
    let J : MvPolynomial ℕ ℝ := X 0
    ContDiff ℝ ⊤ (Function.uncurry u) ∧
      (∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y F) ∧
      IsConservationLaw F ρ J ∧ (∀ t : ℝ, Integrable (fun x ↦ jetEval u t x ρ)) ∧
      (∀ t : ℝ, ∃ bound : ℝ → ℝ, Integrable bound ∧ ∀ s ∈ Metric.ball t 1, ∀ x : ℝ,
        ‖jetEval u s x (evolutionDeriv F ρ)‖ ≤ bound x ∧
        ‖deriv (fun τ ↦ jetEval u τ x ρ) s‖ ≤ bound x) ∧
      (∀ t : ℝ, Tendsto (fun x ↦ jetEval u t x J) atBot (𝓝 0) ∧
        Tendsto (fun x ↦ jetEval u t x J) atTop (𝓝 0)) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ ∫ x : ℝ, jetEval u s x ρ) 0 t) ∧
      (∀ t₁ t₂ : ℝ, (∫ x : ℝ, jetEval u t₁ x ρ) = ∫ x : ℝ, jetEval u t₂ x ρ) ∧
      u 0 0 = 1 ∧ u 0 1 ≠ 1 ∧ u 0 0 ≠ u 0 1 := by
  dsimp only
  let u : ℝ → ℝ → ℝ := fun t x ↦ (1 + (x - t) ^ 2)⁻¹
  have hu : ContDiff ℝ ⊤ (Function.uncurry u) :=
    (contDiff_const.add ((contDiff_snd.sub contDiff_fst).pow 2)).inv fun _ ↦ by positivity
  have hevo : ∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y (-X 1) := fun s y ↦ by
    rw [map_neg, jetEval_X, iteratedDeriv_one, (fullLine_lorentz_hasDerivAt_t s y).deriv,
      (fullLine_lorentz_hasDerivAt_x s y).deriv]; ring
  have hcl : IsConservationLaw (-X 1) (X 0 : MvPolynomial ℕ ℝ) (X 0) := by
    rw [isConservationLaw_iff, evolutionDeriv_X, Function.iterate_zero, id_eq,
      natShiftDerivation_X, neg_add_cancel]
  have hρ_int : ∀ t : ℝ, Integrable (fun x ↦ jetEval u t x (X 0)) := fun t ↦ by
    simpa [jetEval_X, u] using fullLine_lorentz_integrable t
  have hJ : ∀ t : ℝ, Tendsto (fun x ↦ jetEval u t x (X 0)) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ jetEval u t x (X 0)) atTop (𝓝 0) := fun t ↦ by
    simp only [jetEval_X, iteratedDeriv_zero, u]
    have hid_top : Tendsto (fun x : ℝ ↦ x - t) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t) tendsto_id
    have hid_bot : Tendsto (fun x : ℝ ↦ -(x - t)) atBot atTop := by
      simpa [neg_sub, sub_eq_add_neg, add_comm] using
        tendsto_atTop_add_const_right atBot t tendsto_neg_atBot_atTop
    have hsq_top : Tendsto (fun x : ℝ ↦ 1 + (x - t) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by norm_num)).comp hid_top)
    have hsq_bot : Tendsto (fun x : ℝ ↦ 1 + (x - t) ^ 2) atBot atTop :=
      tendsto_atTop_add_const_left _ 1 ((show (fun x : ℝ ↦ (x - t) ^ 2) = fun x ↦ (-(x - t)) ^ 2
        from funext fun x ↦ by ring) ▸ (tendsto_pow_atTop (by norm_num)).comp hid_bot)
    exact ⟨tendsto_inv_atTop_zero.comp hsq_bot, tendsto_inv_atTop_zero.comp hsq_top⟩
  refine ⟨hu, hevo, hcl, hρ_int, fullLine_lorentz_dom, hJ,
    fun t ↦ let ⟨b, hbi, hb⟩ := fullLine_lorentz_dom t; hasDerivAt_integral_jetEval_eq_zero hu
      hevo hcl (hρ_int t) hbi ⟨1, zero_lt_one, fun s hs x ↦ (hb s hs x).1⟩
      (hJ t).1 (hJ t).2,
    fun t₁ t₂ ↦ integral_jetEval_eq hu hevo hcl hρ_int (fun t ↦
      let ⟨b, hbi, hb⟩ := fullLine_lorentz_dom t
      ⟨b, hbi, 1, zero_lt_one, fun s hs x ↦ (hb s hs x).1⟩)
      (fun t ↦ (hJ t).1) (fun t ↦ (hJ t).2) t₁ t₂,
    by norm_num [u], by norm_num [u], by norm_num [u]⟩

end NonVacuityWitness

end Papers.arxiv_2408_07973
