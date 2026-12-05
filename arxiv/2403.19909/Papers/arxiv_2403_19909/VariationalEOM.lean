module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v1),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19909.EquationsOfMotion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End WZN Variational Principle and Global Non-Vacuity (`arXiv:2403.19909v1`)

Under standard Lean axioms, this module formalizes the end-to-end variational derivation of the
charged Wess–Zumino–Novikov hydrodynamic equations of motion (`main.tex:669, 684–717`, `\la{G}`,
`\la{28}`, `\eq{C}`, `\la{46}`, `\la{47}`):
- `covariantVariationIntegrand`, `covariantVariationIntegrand_eq_eulerLagrange_add_div4`, and
  `carter_equation_of_covariant_diffeo_invariance`: gauge-covariant diffeomorphism variation under
  `G = U(1) ⋊ Diff(M^4)` holding the background gauge potential `A` fixed.
- `wzn_eom_of_variational_principle` (and neutral `A = 0` corollary
  `wzn_eom_of_variational_principle_zeroA`): derives `𝒥 = flowFieldWZN`, `div4 I = 0`,
  `div4 n = -(k/4) Ω⋅{}^*Ω`, `\la{46}`, and `\la{47}` (`∂_μ T^μ_ν = F_{νλ} n^λ`) from
  stationarity of `∫ wznActionDensity` under `Θ`-, `π`-, and `ε`-variations.
- `wzn_variational_invariance_of_eom` and `wzn_eom_nonvacuous`: global converse and concrete
  smooth, globally timelike, non-homentropic, electromagnetically coupled (`A ≠ 0`, `k ≠ 0`,
  `Ω⋅{}^*Ω ≠ 0`, `𝒥 ≠ n`) solution witnessing **every** global variational hypothesis and PDE
  conclusion across all of `Fin 4 → ℝ`.
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib PaperLib.Dynamics MeasureTheory
open scoped ContDiff

/-! ### 1. Gauge-covariant diffeomorphism variation (`\la{G}`, `\la{28}`) -/

section CovariantVariation

/-- Gauge-covariant diffeomorphism variation integrand under `G = U(1) ⋊ Diff(M^4)` holding
the external electromagnetic gauge potential `A` fixed:
`J^μ (covectorLieDeriv4 ε π_μ - ∂_μ (A_λ ε^λ)) + π_S δ_ε S` (`\la{G}`, `\la{28}`). -/
noncomputable def covariantVariationIntegrand
    (J π A : (Fin 4 → ℝ) → Fin 4 → ℝ) (S πS : (Fin 4 → ℝ) → ℝ)
    (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pair4 (J x) (covectorLieDeriv4 ε π x - Dynamics.grad (fun y ↦ pair4 (A y) (ε y)) x) +
    πS x * scalarLieDeriv4 ε S x

theorem covariantVariationIntegrand_def (J π A : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (S πS : (Fin 4 → ℝ) → ℝ) (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    covariantVariationIntegrand J π A S πS ε = fun x ↦
      pair4 (J x) (covectorLieDeriv4 ε π x - Dynamics.grad (fun y ↦ pair4 (A y) (ε y)) x) +
        πS x * scalarLieDeriv4 ε S x := by
  rfl

@[simp] theorem covariantVariationIntegrand_apply (J π A : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (S πS : (Fin 4 → ℝ) → ℝ) (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    covariantVariationIntegrand J π A S πS ε x =
      pair4 (J x) (covectorLieDeriv4 ε π x - Dynamics.grad (fun y ↦ pair4 (A y) (ε y)) x) +
        πS x * scalarLieDeriv4 ε S x := by
  rfl

@[simp] theorem covariantVariationIntegrand_zeroA (J π : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (S πS : (Fin 4 → ℝ) → ℝ) (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    covariantVariationIntegrand J π 0 S πS ε = variationIntegrand J π S πS ε := by
  ext x
  simp only [covariantVariationIntegrand_apply, variationIntegrand_apply, Pi.zero_apply,
    pair4_def, zero_mul, Finset.sum_const_zero, Dynamics.grad_const, sub_zero]

private lemma contDiffAt_proj_comp' {m : WithTop ℕ∞} {v : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hv : ContDiffAt ℝ m v x) (μ : Fin 4) :
    ContDiffAt ℝ m (fun y ↦ v y μ) x :=
  contDiffAt_pi.mp hv μ

private lemma contDiffAt_partialDeriv_order' {m : ℕ} {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (μ : Fin 4) :
    ContDiffAt ℝ m (partialDeriv μ f) x := by
  have hfn : partialDeriv μ f = fun y ↦ fderiv ℝ f y (Pi.single μ (1 : ℝ)) :=
    funext fun y ↦ partialDeriv_apply μ f y
  rw [hfn]
  exact ((hf.fderiv_right (m := (m : ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const)

private lemma contDiffAt_particleDensity_two' {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hn : ContDiffAt ℝ 2 nVec x) (htime : IsTimelikeCurrent (nVec x)) :
    ContDiffAt ℝ 2 (fun y ↦ particleDensity (nVec y)) x := by
  simp_rw [particleDensity_apply, minkowskiDot_def]
  have hsum : ContDiffAt ℝ 2
      (fun y ↦ -∑ μ : Fin 4, minkowskiSign μ * (nVec y μ * nVec y μ)) x :=
    (ContDiffAt.sum fun μ _ ↦ contDiffAt_const.mul
      ((contDiffAt_proj_comp' hn μ).mul (contDiffAt_proj_comp' hn μ))).neg
  exact hsum.sqrt
    (by simpa only [minkowskiDot_def] using ((isTimelikeCurrent_iff _).mp htime).ne')

private lemma contDiffAt_isoEnthalpy_two' {eps : ℝ → ℝ → ℝ} {r₀ s₀ : ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (r₀, s₀)) :
    ContDiffAt ℝ 2 (Function.uncurry (isoEnthalpy eps)) (r₀, s₀) := by
  have hcongr : Function.uncurry (isoEnthalpy eps) =ᶠ[nhds (r₀, s₀)]
      fun q ↦ fderiv ℝ (Function.uncurry eps) q (1, 0) :=
    (heps.eventually (by norm_num)).mono fun q hq ↦ by
      have hl : HasDerivAt (fun r : ℝ ↦ (r, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
      rw [Function.uncurry_apply_pair, isoEnthalpy_apply]
      exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 hl).deriv
  have hd : ContDiffAt ℝ 2 (fun q ↦ fderiv ℝ (Function.uncurry eps) q (1, 0)) (r₀, s₀) :=
    (heps.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact hd.congr_of_eventuallyEq hcongr

private lemma continuous_isoTemperature' {eps : ℝ → ℝ → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) :
    Continuous (Function.uncurry (isoTemperature eps)) := by
  have hcongr : Function.uncurry (isoTemperature eps) =
      fun q ↦ fderiv ℝ (Function.uncurry eps) q (0, 1) := by
    ext ⟨r, s⟩
    have hl : HasDerivAt (fun t : ℝ ↦ (r, t)) (0, 1) s :=
      (hasDerivAt_const s r).prodMk (hasDerivAt_id' s)
    rw [Function.uncurry_apply_pair, isoTemperature_apply]
    exact (((heps.differentiable (by norm_num)) (r, s)).hasFDerivAt.comp_hasDerivAt s hl).deriv
  rw [hcongr]
  exact (heps.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma contDiffAt_isoMomentum_two' {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : ContDiffAt ℝ 2 nVec x) (hS : ContDiffAt ℝ 2 S x)
    (htime : IsTimelikeCurrent (nVec x)) :
    ContDiffAt ℝ 2 (fun y ↦ isoMomentum eps (S y) (nVec y)) x := by
  have hr := contDiffAt_particleDensity_two' hn htime
  have hw : ContDiffAt ℝ 2 (fun y ↦ isoEnthalpy eps (particleDensity (nVec y)) (S y)) x := by
    change ContDiffAt ℝ 2
      (Function.uncurry (isoEnthalpy eps) ∘ fun y ↦ (particleDensity (nVec y), S y)) x
    exact (contDiffAt_isoEnthalpy_two' heps).comp x (hr.prodMk hS)
  refine contDiffAt_pi.mpr fun μ ↦ ?_
  simp_rw [isoMomentum_apply, lowerIndex_apply, fourVelocity_apply, div_eq_mul_inv]
  exact hw.mul (contDiffAt_const.mul
    ((contDiffAt_proj_comp' hn μ).mul (hr.inv (particleDensity_ne_zero htime))))

private lemma contDiffAt_curl4_one' {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (μ ν : Fin 4) :
    ContDiffAt ℝ 1 (fun y ↦ curl4 p y μ ν) x := by
  simp_rw [curl4_apply]
  exact (contDiffAt_partialDeriv_order' (m := 1) (contDiffAt_proj_comp' hp ν) μ).sub
    (contDiffAt_partialDeriv_order' (m := 1) (contDiffAt_proj_comp' hp μ) ν)

private lemma contDiff_flowFieldWZN_one' {n p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) (hn : ContDiff ℝ 1 n) (hp : ContDiff ℝ 2 p)
    (hΘ : ContDiff ℝ 2 Θ) :
    ContDiff ℝ 1 (flowFieldWZN n (curl4 p) Θ k) := by
  rw [contDiff_iff_contDiffAt]; intro x
  refine contDiffAt_pi.mpr fun μ ↦ ?_
  simp_rw [flowFieldWZN_apply, dualTensor_apply]
  refine (contDiffAt_proj_comp' hn.contDiffAt μ).add (contDiffAt_const.mul
    (ContDiffAt.sum fun ν _ ↦ (contDiffAt_const.mul (ContDiffAt.sum fun l _ ↦
      ContDiffAt.sum fun s _ ↦ contDiffAt_const.mul
        (contDiffAt_curl4_one' hp.contDiffAt l s))).mul
      (contDiffAt_partialDeriv_order' (m := 1) hΘ.contDiffAt ν)))

private lemma continuous_pair4_of_continuous {a b : (Fin 4 → ℝ) → Fin 4 → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (fun x ↦ pair4 (a x) (b x)) := by
  simp_rw [pair4_def]
  exact continuous_finsetSum Finset.univ fun μ _ ↦
    ((continuous_apply μ).comp ha).mul ((continuous_apply μ).comp hb)

private lemma continuous_div4_local {v : (Fin 4 → ℝ) → Fin 4 → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (div4 v) :=
  (continuous_finsetSum Finset.univ fun μ _ ↦
    (((contDiff_pi.mp hv μ).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).congr fun x ↦ (partialDeriv_apply μ (fun y ↦ v y μ) x).symm).congr
    fun x ↦ (div4_apply v x).symm

private lemma hasCompactSupport_div4_local {v : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hs : HasCompactSupport v) : HasCompactSupport (div4 v) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact fun x hx ↦ by
    by_contra hnot
    have hev : v =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h0 : div4 v x = 0 := by rw [div4_def, divergence_congr_eventuallyEq hev, divergence_zero]
    exact hx h0

private lemma integral_neg_pair4_grad_eq {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hn : ContDiff ℝ 1 nVec) {δΘ : (Fin 4 → ℝ) → ℝ} (hδ : ContDiff ℝ ∞ δΘ)
    (hcs : HasCompactSupport δΘ) :
    ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x)) = ∫ x, δΘ x * div4 nVec x := by
  let w : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y μ ↦ δΘ y * nVec y μ
  have hw_cd : ContDiff ℝ 1 w := contDiff_pi.mpr fun μ ↦
    (hδ.of_le (by simp)).mul (contDiff_pi.mp hn μ)
  have hw_supp : HasCompactSupport w := hcs.mono fun y hy hδy ↦ hy <| funext fun μ ↦ by
    simp only [w, hδy, zero_mul, Pi.zero_apply]
  have hpt : ∀ x, -pair4 (nVec x) (Dynamics.grad δΘ x) = δΘ x * div4 nVec x - div4 w x := by
    intro x
    rw [div4_apply, pair4_def, div4_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [partialDeriv_mul μ (hδ.differentiable (by norm_num) x)
        ((contDiff_pi.mp hn μ).differentiable (by norm_num) x), Dynamics.grad_apply]
      ring
  simp_rw [hpt]
  have hi1 : Integrable (fun x ↦ δΘ x * div4 nVec x) :=
    (hδ.continuous.mul (continuous_div4_local hn)).integrable_of_hasCompactSupport hcs.mul_right
  have hi2 : Integrable (div4 w) :=
    (continuous_div4_local hw_cd).integrable_of_hasCompactSupport (hasCompactSupport_div4_local
      hw_supp)
  rw [integral_sub hi1 hi2, integral_div4_eq_zero_of_hasCompactSupport hw_cd hw_supp, sub_zero]

private lemma hasCompactSupport_wzn_pi_div {q : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) (hq : ContDiff ℝ 2 q) (hΘ : ContDiff ℝ 2 Θ)
    {δp : (Fin 4 → ℝ) → Fin 4 → ℝ} (hδ : ContDiff ℝ ∞ δp) (hcs : HasCompactSupport δp) :
    let w : (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun y μ ↦ k * ∑ ν : Fin 4, Θ y * dualTensor (curl4 q y) μ ν * δp y ν
    ContDiff ℝ 1 w ∧ HasCompactSupport w := by
  intro w
  have hw_cd : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]; intro x
    refine contDiffAt_pi.mpr fun μ ↦ contDiffAt_const.mul (ContDiffAt.sum fun ν _ ↦ ?_)
    refine ((hΘ.contDiffAt.of_le (by norm_num)).mul ?_).mul
      (contDiffAt_proj_comp' (hδ.contDiffAt.of_le (by simp)) ν)
    simp_rw [dualTensor_apply]
    exact contDiffAt_const.mul (ContDiffAt.sum fun l _ ↦ ContDiffAt.sum fun s _ ↦
      contDiffAt_const.mul (contDiffAt_curl4_one' hq.contDiffAt l s))
  have hw_supp : HasCompactSupport w := hcs.mono fun y hy hδy ↦ hy <| funext fun μ ↦ by
    simp only [w, hδy, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact ⟨hw_cd, hw_supp⟩

private lemma pair4_bump_eq_zero_of_forall {g : (Fin 4 → ℝ) → Fin 4 → ℝ} (hg : Continuous g)
    (hint : ∀ δp : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ δp → HasCompactSupport δp →
      ∫ x, pair4 (g x) (δp x) = 0) :
    ∀ x μ, g x μ = 0 := by
  intro x μ
  refine eq_zero_of_integral_bump_mul_eq_zero ((continuous_apply μ).comp hg)
    (fun φ hφ hcs ↦ ?_) x
  have h := hint (fun y ↦ φ y • Pi.single μ (1 : ℝ)) (hφ.smul contDiff_const) hcs.smul_right
  have hpt : (fun y ↦ pair4 (g y) ((φ y • Pi.single μ (1 : ℝ)))) = fun y ↦ φ y * g y μ :=
    funext fun y ↦ by
      simp only [pair4_def, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rwa [hpt] at h

/-- Pointwise integration-by-parts identity for the gauge-covariant diffeomorphism variation
(`A` held fixed):
`covariantVariationIntegrand J π A S πS ε x = ε^ν (π_S ∂_ν S - (J^μ ∂_{[μ} π_{ν]} +`
`(π_ν - A_ν) ∂_μ J^μ)) + ∂_ν(((π - A) · ε) J^ν)`. -/
theorem covariantVariationIntegrand_eq_eulerLagrange_add_div4
    {J π A : (Fin 4 → ℝ) → Fin 4 → ℝ} {S πS : (Fin 4 → ℝ) → ℝ}
    {ε : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hJ : ∀ μ, DifferentiableAt ℝ (fun y ↦ J y μ) x)
    (hπ : ∀ μ, DifferentiableAt ℝ (fun y ↦ π y μ) x)
    (hA : ∀ μ, DifferentiableAt ℝ (fun y ↦ A y μ) x)
    (hε : ∀ μ, DifferentiableAt ℝ (fun y ↦ ε y μ) x) :
    covariantVariationIntegrand J π A S πS ε x =
      ∑ ν : Fin 4, ε x ν * (πS x * Dynamics.partialDeriv ν S x -
        (∑ μ : Fin 4, J x μ * curl4 π x μ ν + (π x ν - A x ν) * div4 J x)) +
      div4 (fun y ν ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y) * J y ν) x := by
  have hπA : ∀ μ, DifferentiableAt ℝ (fun y ↦ π y μ - A y μ) x := fun μ ↦ (hπ μ).sub (hA μ)
  have hpe : DifferentiableAt ℝ (fun y ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y)) x := by
    simp_rw [pair4_def]; exact DifferentiableAt.fun_sum fun μ _ ↦ (hπA μ).fun_mul (hε μ)
  have hpe_sub : ∀ y, pair4 (fun μ ↦ π y μ - A y μ) (ε y) =
      pair4 (π y) (ε y) - pair4 (A y) (ε y) := fun y ↦ by
    simp only [pair4_def, sub_mul, Finset.sum_sub_distrib]
  have hpair_diff_A : DifferentiableAt ℝ (fun y ↦ pair4 (A y) (ε y)) x := by
    simp_rw [pair4_def]; exact DifferentiableAt.fun_sum fun μ _ ↦ (hA μ).fun_mul (hε μ)
  have hpair_diff_π : DifferentiableAt ℝ (fun y ↦ pair4 (π y) (ε y)) x := by
    simp_rw [pair4_def]; exact DifferentiableAt.fun_sum fun μ _ ↦ (hπ μ).fun_mul (hε μ)
  have hgrad_sub : ∀ ν : Fin 4,
      Dynamics.partialDeriv ν (fun y ↦ pair4 (π y) (ε y)) x -
        Dynamics.partialDeriv ν (fun y ↦ pair4 (A y) (ε y)) x =
      Dynamics.partialDeriv ν (fun y ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y)) x := fun ν ↦ by
    rw [← Dynamics.partialDeriv_sub ν hpair_diff_π hpair_diff_A]
    exact congrArg (fun f ↦ Dynamics.partialDeriv ν f x) (funext fun y ↦ (hpe_sub y).symm)
  have hdiv : div4 (fun y ν ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y) * J y ν) x =
      (∑ ν : Fin 4, J x ν *
        Dynamics.partialDeriv ν (fun y ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y)) x) +
      pair4 (fun μ ↦ π x μ - A x μ) (ε x) * div4 J x := by
    rw [div4_apply, div4_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [Dynamics.partialDeriv_mul ν hpe (hJ ν)]; ring
  have hcurl : (∑ ν : Fin 4, J x ν * ∑ μ : Fin 4, ε x μ * curl4 π x μ ν) =
      -∑ ν : Fin 4, ε x ν * ∑ μ : Fin 4, J x μ * curl4 π x μ ν := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [curl4_antisymm π x ν μ]; ring
  rw [covariantVariationIntegrand_apply, pair4_def]
  simp_rw [Pi.sub_apply, covectorLieDeriv4_eq_curl_add_grad hπ hε, Dynamics.grad_apply,
    add_sub_assoc, hgrad_sub, mul_add]
  rw [Finset.sum_add_distrib, hcurl, hdiv]
  simp only [scalarLieDeriv4_apply, pair4_def, Finset.mul_sum, Finset.sum_mul]
  rw [show (∑ ν : Fin 4, πS x * (ε x ν * Dynamics.partialDeriv ν S x)) =
      ∑ ν : Fin 4, ε x ν * (πS x * Dynamics.partialDeriv ν S x) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hrhs :
      (∑ ν : Fin 4, ε x ν * (πS x * Dynamics.partialDeriv ν S x -
        (∑ μ : Fin 4, J x μ * curl4 π x μ ν + (π x ν - A x ν) * div4 J x))) +
      ∑ ν : Fin 4, (π x ν - A x ν) * ε x ν * div4 J x =
      (∑ ν : Fin 4, ε x ν * (πS x * Dynamics.partialDeriv ν S x)) -
      ∑ ν : Fin 4, ∑ μ : Fin 4, ε x ν * (J x μ * curl4 π x μ ν) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [mul_sub, mul_add, Finset.mul_sum]; ring
  linarith [hrhs]

/-- **Gauge-covariant Carter equation (`\la{G}`, `\la{1111}`)**: vanishing gauge-covariant
diffeomorphism variation under compactly supported `C^∞` `ε` implies
`J^μ (∂_μ π_ν - ∂_ν π_μ) + (π_ν - A_ν) ∂_μ J^μ = π_S ∂_ν S`. -/
theorem carter_equation_of_covariant_diffeo_invariance
    {J π A : (Fin 4 → ℝ) → Fin 4 → ℝ} {S πS : (Fin 4 → ℝ) → ℝ}
    (hJ : ContDiff ℝ 1 J) (hπ : ContDiff ℝ 1 π) (hA : ContDiff ℝ 1 A) (hS : ContDiff ℝ 1 S)
    (hπS : Continuous πS)
    (hinv : ∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      ∫ x, covariantVariationIntegrand J π A S πS ε x = 0) :
    ∀ (x : Fin 4 → ℝ) (ν : Fin 4),
      ∑ μ : Fin 4, J x μ * curl4 π x μ ν + (π x ν - A x ν) * div4 J x =
        πS x * Dynamics.partialDeriv ν S x := by
  intro x₀ ν₀
  let E_ν : (Fin 4 → ℝ) → ℝ := fun x ↦ πS x * Dynamics.partialDeriv ν₀ S x -
    (∑ μ : Fin 4, J x μ * curl4 π x μ ν₀ + (π x ν₀ - A x ν₀) * div4 J x)
  have hE_cont : Continuous E_ν := by
    refine (hπS.mul (continuous_iff_continuousAt.mpr fun _ ↦
      ((hS.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousAt.congr
        (Filter.Eventually.of_forall fun y ↦ (partialDeriv_apply ν₀ S y).symm))).sub ?_
    refine (continuous_finsetSum Finset.univ fun μ _ ↦
        ((continuous_apply μ).comp hJ.continuous).mul ?_).add
      ((((continuous_apply ν₀).comp hπ.continuous).sub
        ((continuous_apply ν₀).comp hA.continuous)).mul (continuous_div4_local hJ))
    exact (continuous_iff_continuousAt.mpr fun _ ↦ by
      have h1 := ((contDiff_pi.mp hπ ν₀).continuous_fderiv (by norm_num)).clm_apply
        (continuous_const : Continuous (fun _ : Fin 4 → ℝ ↦ Pi.single μ (1 : ℝ)))
      have h2 := ((contDiff_pi.mp hπ μ).continuous_fderiv (by norm_num)).clm_apply
        (continuous_const : Continuous (fun _ : Fin 4 → ℝ ↦ Pi.single ν₀ (1 : ℝ)))
      exact (h1.sub h2).continuousAt.congr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Pi.sub_apply]
        rw [curl4_apply, partialDeriv_apply, partialDeriv_apply])).congr fun _ ↦ rfl
  have hE_zero : ∀ x, E_ν x = 0 := eq_zero_of_integral_bump_mul_eq_zero hE_cont fun φ hφ hcs ↦ by
    let ε : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ φ y • Pi.single ν₀ (1 : ℝ)
    have hε_cd : ContDiff ℝ ∞ ε := hφ.smul contDiff_const
    have hε_c1 : ContDiff ℝ 1 ε := hε_cd.of_le (by simp)
    have hε_cs : HasCompactSupport ε := hcs.smul_right
    let w : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ν ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y) * J y ν
    have hw_cd : ContDiff ℝ 1 w := contDiff_pi.mpr fun ν ↦ by
      have hp4 : ContDiff ℝ 1 (fun y ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y)) := by
        simp_rw [pair4_def]
        exact ContDiff.sum fun μ _ ↦ ((contDiff_pi.mp hπ μ).sub
          (contDiff_pi.mp hA μ)).mul (contDiff_pi.mp hε_c1 μ)
      exact hp4.mul (contDiff_pi.mp hJ ν)
    have hw_supp : HasCompactSupport w := hε_cs.mono fun y hy hεy ↦ hy <| funext fun ν ↦ by
      simp only [w, hεy, pair4_apply, mul_zero, add_zero, zero_mul, Pi.zero_apply]
    have hpt : ∀ x, covariantVariationIntegrand J π A S πS ε x =
        φ x * E_ν x + div4 w x := fun x ↦ by
      rw [covariantVariationIntegrand_eq_eulerLagrange_add_div4
        (fun μ ↦ (contDiff_pi.mp hJ μ).differentiable (by norm_num) x)
        (fun μ ↦ (contDiff_pi.mp hπ μ).differentiable (by norm_num) x)
        (fun μ ↦ (contDiff_pi.mp hA μ).differentiable (by norm_num) x)
        (fun μ ↦ (contDiff_pi.mp hε_c1 μ).differentiable (by norm_num) x)]
      congr 1
      simp only [ε, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, E_ν]
    have hi1 : Integrable (fun x ↦ φ x * E_ν x) :=
      (hφ.continuous.mul hE_cont).integrable_of_hasCompactSupport hcs.mul_right
    have hi2 : Integrable (div4 w) :=
      (continuous_div4_local hw_cd).integrable_of_hasCompactSupport (hasCompactSupport_div4_local
        hw_supp)
    have h0 := hinv ε hε_cd hε_cs
    simp_rw [hpt] at h0
    rw [integral_add hi1 hi2, integral_div4_eq_zero_of_hasCompactSupport hw_cd hw_supp,
      add_zero] at h0
    exact h0
  linarith [show πS x₀ * Dynamics.partialDeriv ν₀ S x₀ -
      (∑ μ : Fin 4, J x₀ μ * curl4 π x₀ μ ν₀ + (π x₀ ν₀ - A x₀ ν₀) * div4 J x₀) = 0 from
    hE_zero x₀]

end CovariantVariation

/-! ### 2. End-to-end WZN equations of motion, converse, and global non-vacuity -/

section VariationalEquationsOfMotion

/-- **End-to-end charged WZN equations of motion from the variational principle
(`main.tex:669, 684-717`)**: stationarity of `∫ wznActionDensity` under `Θ`-variations,
`π`-variations (`𝒥 = δΛ/δπ`), and gauge-covariant spacetime diffeomorphisms (`ε`) with background
gauge potential `A` yields `𝒥 = flowFieldWZN`, `div4 I = 0`, `div4 n = -(k/4) Ω⋅{}^*Ω`, `\la{46}`,
and `\la{47}` (`∂_μ T^μ_ν = F_{νλ} n^λ`). -/
theorem wzn_eom_of_variational_principle {eps : ℝ → ℝ → ℝ}
    {nVec A J : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ)
    (heps : ContDiff ℝ 3 (Function.uncurry eps)) (hn : ContDiff ℝ 2 nVec) (hS : ContDiff ℝ 2 S)
    (hA : ContDiff ℝ 2 A) (hΘ : ContDiff ℝ 2 Θ) (htime : ∀ x, IsTimelikeCurrent (nVec x))
    (hJcont : Continuous J)
    (hvar_theta : ∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      let Ω := vorticityTensor p (curl4 A)
      ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x) +
        deriv (fun s ↦ wznActionDensity P (fun y ↦ Θ y + s * δΘ y) Ω k x) 0) = 0)
    (hvar_pi : ∀ δp : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ δp → HasCompactSupport δp →
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
      ∫ x, pair4 (J x) (δp x) = ∫ x, (pair4 (nVec x) (δp x) +
        deriv (fun s ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ π y μ + s * δp y μ)) k x) 0))
    (hvar_diffeo : ∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
      let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
      ∫ x, covariantVariationIntegrand J π A S πS ε x = 0) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
    let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
    let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
    let Ω := vorticityTensor p (curl4 A)
    (∀ x μ, J x μ = flowFieldWZN nVec Ω Θ k x μ) ∧
    (∀ x, div4 (noetherCurrent nVec π k) x = 0) ∧
    (∀ x, div4 nVec x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x)) ∧
    (∀ x ν, ∑ μ : Fin 4, nVec x μ * Ω x μ ν + p x ν * div4 nVec x =
      πS x * partialDeriv ν S x) ∧
    (∀ x ν, tensorDiv4 (stressTensor nVec p P) x ν =
      ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam) := by
  intro p P π πS Ω
  have hp2 : ContDiff ℝ 2 p := contDiff_iff_contDiffAt.mpr fun x ↦
    contDiffAt_isoMomentum_two' heps.contDiffAt hn.contDiffAt hS.contDiffAt (htime x)
  have hq2 : ContDiff ℝ 2 (fun y μ ↦ p y μ + A y μ) := hp2.add hA
  have hΘ_grad_cd : ContDiff ℝ 1 (fun y μ ↦ partialDeriv μ Θ y) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact contDiffAt_pi.mpr fun μ ↦ contDiffAt_partialDeriv_order' (m := 1) hΘ.contDiffAt μ
  have hπ_cd : ContDiff ℝ 1 π := (hq2.of_le (by norm_num)).add hΘ_grad_cd
  have hΩ_eq : Ω = curl4 (fun y μ ↦ p y μ + A y μ) := funext fun y ↦ funext fun μ ↦ funext fun ν ↦
    vorticityTensor_canonical (hp2.differentiable (by norm_num) y)
      (hA.differentiable (by norm_num) y) μ ν
  have hdivn : ∀ x, div4 nVec x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x) := by
    have hcurl_cont (μ ν : Fin 4) : Continuous (fun x ↦ Ω x μ ν) := by
      rw [hΩ_eq]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (contDiffAt_curl4_one' hq2.contDiffAt μ ν).continuousAt
    have hdc_cont : Continuous (fun x ↦ dualContract (Ω x) (Ω x)) := by
      simp_rw [dualContract_apply, dualTensor_apply]
      exact continuous_finsetSum Finset.univ fun μ _ ↦ continuous_finsetSum Finset.univ fun ν _ ↦
        (hcurl_cont μ ν).mul (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ ↦
          continuous_finsetSum Finset.univ fun s _ ↦ continuous_const.mul (hcurl_cont l s)))
    let g : (Fin 4 → ℝ) → ℝ := fun x ↦ div4 nVec x + (k / 4 : ℝ) * dualContract (Ω x) (Ω x)
    have hg_cont : Continuous g :=
      (continuous_div4_local (hn.of_le (by norm_num))).add (continuous_const.mul hdc_cont)
    have hg_zero : ∀ x, g x = 0 := eq_zero_of_integral_bump_mul_eq_zero hg_cont fun φ hφ hcs ↦ by
      have h1 : ∫ x, (-pair4 (nVec x) (Dynamics.grad φ x) +
          deriv (fun s ↦ wznActionDensity P (fun y ↦ Θ y + s * φ y) Ω k x) 0) = 0 :=
        hvar_theta φ hφ hcs
      have hpt (x : Fin 4 → ℝ) :
          deriv (fun s ↦ wznActionDensity P (fun y ↦ Θ y + s * φ y) Ω k x) 0 =
            (k / 4 : ℝ) * dualContract (Ω x) (Ω x) * φ x :=
        (wznActionDensity_theta_variation_coeff P Θ φ Ω k x).deriv
      simp_rw [hpt] at h1
      have hi1 : Integrable (fun x ↦ -pair4 (nVec x) (Dynamics.grad φ x)) := by
        have hc : Continuous (fun x ↦ -pair4 (nVec x) (Dynamics.grad φ x)) := by
          simp_rw [pair4_def, Dynamics.grad_apply]
          exact (continuous_finsetSum Finset.univ fun μ _ ↦
            ((continuous_apply μ).comp hn.continuous).mul (continuous_iff_continuousAt.mpr fun x ↦
              (contDiffAt_partialDeriv_order' (m := 1) (hφ.contDiffAt.of_le (by simp))
                μ).continuousAt)).neg
        exact hc.integrable_of_hasCompactSupport <|
          HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
            by_contra hnot
            refine hx ?_
            simp only [neg_eq_zero, pair4_def, Dynamics.grad_apply]
            refine Finset.sum_eq_zero fun μ _ ↦ ?_
            have h0 : partialDeriv μ φ x = 0 := by
              rw [partialDeriv_congr_eventuallyEq μ (notMem_tsupport_iff_eventuallyEq.mp hnot)]
              change partialDeriv μ (fun _ ↦ (0 : ℝ)) x = 0
              rw [partialDeriv_const]
            rw [h0, mul_zero]
      have hi2 :
          Integrable (fun x ↦ (k / 4 : ℝ) * dualContract (Ω x) (Ω x) * φ x) :=
        ((continuous_const.mul hdc_cont).mul hφ.continuous).integrable_of_hasCompactSupport
          hcs.mul_left
      have hi3 : Integrable (fun x ↦ φ x * div4 nVec x) :=
        (hφ.continuous.mul (continuous_div4_local (hn.of_le (by norm_num))))
          |>.integrable_of_hasCompactSupport hcs.mul_right
      rw [integral_add hi1 hi2, integral_neg_pair4_grad_eq (hn.of_le (by norm_num)) hφ hcs] at h1
      rw [show (fun x ↦ (k / 4 : ℝ) * dualContract (Ω x) (Ω x) * φ x) =
          fun x ↦ φ x * ((k / 4 : ℝ) * dualContract (Ω x) (Ω x)) from
          funext fun x ↦ mul_comm _ _,
        ← integral_add hi3 (hi2.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _))] at h1
      dsimp only [g]
      simpa only [mul_add] using h1
    intro x
    have hx := hg_zero x
    dsimp only [g] at hx
    linarith
  have hJeq : ∀ x μ, J x μ = flowFieldWZN nVec Ω Θ k x μ := by
    let F := flowFieldWZN nVec (curl4 (fun y μ ↦ p y μ + A y μ)) Θ k
    have hF_eq : F = flowFieldWZN nVec Ω Θ k := by simp only [F, ← hΩ_eq]
    have hF_cd : ContDiff ℝ 1 F := contDiff_flowFieldWZN_one' k (hn.of_le (by norm_num)) hq2 hΘ
    have hdiff : ∀ x μ, (J - F) x μ = 0 :=
      pair4_bump_eq_zero_of_forall (hJcont.sub hF_cd.continuous) fun δp hδ hcs ↦ by
        have h1 : ∫ x, pair4 (J x) (δp x) = ∫ x, (pair4 (nVec x) (δp x) +
            deriv (fun s ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ π y μ + s * δp y μ)) k x) 0) :=
          hvar_pi δp hδ hcs
        have hpt (x : Fin 4 → ℝ) :
            deriv (fun s ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ π y μ + s * δp y μ)) k x) 0 =
              (k / 2 : ℝ) * Θ x *
                dualContract (curl4 (fun y μ ↦ p y μ + A y μ) x) (curl4 δp x) := by
          rw [(hasDerivAt_wznActionDensity_pi P Θ π δp k x
            (hπ_cd.differentiable (by norm_num) x) (hδ.differentiable (by simp) x)).deriv]
          congr 2; ext a b
          exact curl4_add_partialDeriv (hq2.differentiable (by norm_num) x) hΘ.contDiffAt a b
        simp_rw [hpt] at h1
        have hibp (x : Fin 4 → ℝ) : pair4 (nVec x) (δp x) +
            (k / 2 : ℝ) * Θ x * dualContract (curl4 (fun y μ ↦ p y μ + A y μ) x) (curl4 δp x) =
            pair4 (F x) (δp x) + div4 (fun y μ ↦ k * ∑ ν : Fin 4,
              Θ y * dualTensor (curl4 (fun z a ↦ p z a + A z a) y) μ ν * δp y ν) x :=
          wznActionDensity_pi_variation_flowFieldWZN nVec (fun y μ ↦ p y μ + A y μ) δp Θ k x
            hq2.contDiffAt (hδ.differentiable (by simp) x) (hΘ.differentiable (by norm_num) x)
        simp_rw [hibp] at h1
        obtain ⟨hw_cd, hw_supp⟩ := hasCompactSupport_wzn_pi_div k hq2 hΘ hδ hcs
        have hiF : Integrable (fun x ↦ pair4 (F x) (δp x)) :=
          (continuous_pair4_of_continuous hF_cd.continuous
            hδ.continuous).integrable_of_hasCompactSupport <| hcs.mono fun x hx hδx ↦ hx <| by
            simp only [pair4_def, hδx, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        have hiw : Integrable (div4 fun y μ ↦ k * ∑ ν : Fin 4,
            Θ y * dualTensor (curl4 (fun z a ↦ p z a + A z a) y) μ ν * δp y ν) :=
          (continuous_div4_local hw_cd).integrable_of_hasCompactSupport
            (hasCompactSupport_div4_local hw_supp)
        have hiJ : Integrable (fun x ↦ pair4 (J x) (δp x)) :=
          (continuous_pair4_of_continuous hJcont hδ.continuous).integrable_of_hasCompactSupport <|
            hcs.mono fun x hx hδx ↦ hx <| by
              simp only [pair4_def, hδx, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        rw [integral_add hiF hiw, integral_div4_eq_zero_of_hasCompactSupport hw_cd hw_supp,
          add_zero] at h1
        rw [show (fun x ↦ pair4 ((J - F) x) (δp x)) = fun x ↦ pair4 (J x) (δp x) -
            pair4 (F x) (δp x) from funext fun x ↦ by simp only [pair4_def, Pi.sub_apply, sub_mul,
            Finset.sum_sub_distrib], integral_sub hiJ hiF, h1, sub_self]
    intro x μ
    rw [← hF_eq]
    exact sub_eq_zero.mp (hdiff x μ)
  have hJ_cd : ContDiff ℝ 1 J := by
    have hJe : J = flowFieldWZN nVec (curl4 (fun y μ ↦ p y μ + A y μ)) Θ k :=
      funext fun x ↦ funext fun μ ↦ (hJeq x μ).trans (by rw [← hΩ_eq])
    exact hJe ▸ contDiff_flowFieldWZN_one' k (hn.of_le (by norm_num)) hq2 hΘ
  have hdens_cont : Continuous (fun y ↦ particleDensity (nVec y)) := by
    simp_rw [particleDensity_apply, minkowskiDot_def]
    exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun μ _ ↦
      continuous_const.mul (((continuous_apply μ).comp hn.continuous).mul
        ((continuous_apply μ).comp hn.continuous))).neg
  have hπS_cont : Continuous πS :=
    (continuous_isoTemperature' (heps.of_le (by norm_num))).comp (hdens_cont.prodMk hS.continuous)
  have hcarter := carter_equation_of_covariant_diffeo_invariance hJ_cd hπ_cd
    (hA.of_le (by norm_num)) (hS.of_le (by norm_num)) hπS_cont hvar_diffeo
  have hnoet (x : Fin 4 → ℝ) : div4 (noetherCurrent nVec π k) x = 0 := by
    let G : (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun y μ ↦ (k / 2 : ℝ) * ∑ ν : Fin 4, partialDeriv ν Θ y * dualTensor (curl4 (fun z a ↦
        p z a + A z a) y) μ ν
    have hqd := (hq2.contDiffAt (x := x).eventually (by norm_num)).mono fun y hy ↦
      hy.differentiableAt (by norm_num)
    have hΘd := hΘ.contDiffAt (x := x).eventually (by norm_num)
    have hev : noetherCurrent nVec π k =ᶠ[nhds x]
        fun y μ ↦ noetherCurrent nVec (fun z a ↦ p z a + A z a) k y μ + G y μ := by
      filter_upwards [hqd, hΘd] with y hyq hyΘ
      ext μ
      exact noetherCurrent_gauge_shift nVec k hyq hyΘ μ
    have hI_diff : DifferentiableAt ℝ (noetherCurrent nVec (fun z a ↦ p z a + A z a) k) x := by
      simp_rw [noetherCurrent_def, helicityCurrent_apply]
      rw [differentiableAt_pi]
      intro μ; refine (differentiableAt_pi.mp (hn.differentiable (by norm_num) x) μ).add
        ((DifferentiableAt.fun_sum fun ν _ ↦ DifferentiableAt.fun_sum fun l _ ↦
          DifferentiableAt.fun_sum fun s _ ↦
          (((contDiffAt_proj_comp' hq2.contDiffAt ν).differentiableAt (by norm_num)).fun_mul
            ((contDiffAt_partialDeriv_order' (m := 1) (contDiffAt_proj_comp' hq2.contDiffAt s)
              l).differentiableAt (by norm_num))).const_mul _).const_mul _)
    have hG_diff : DifferentiableAt ℝ G x := by
      rw [differentiableAt_pi]
      intro μ; refine (DifferentiableAt.fun_sum fun ν _ ↦
        ((contDiffAt_partialDeriv_order' (m := 1) hΘ.contDiffAt ν).differentiableAt
          (by norm_num)).fun_mul ?_).const_mul _
      simp_rw [dualTensor_apply, curl4_apply]
      exact (DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun s _ ↦
        (((contDiffAt_partialDeriv_order' (m := 1) (contDiffAt_proj_comp' hq2.contDiffAt s)
          l).differentiableAt (by norm_num)).sub
          ((contDiffAt_partialDeriv_order' (m := 1) (contDiffAt_proj_comp' hq2.contDiffAt l)
          s).differentiableAt (by norm_num))).const_mul _).const_mul _
    rw [div4_def, divergence_congr_eventuallyEq hev,
      show (fun y μ ↦ noetherCurrent nVec (fun z a ↦ p z a + A z a) k y μ + G y μ) =
        fun y ↦ noetherCurrent nVec (fun z a ↦ p z a + A z a) k y + G y from rfl,
      divergence_add hI_diff hG_diff, ← div4_def, ← div4_def,
      div4_gauge_shift_eq_zero_at k hq2.contDiffAt hΘ.contDiffAt, add_zero,
      div4_noetherCurrent_eq k (hn.differentiable (by norm_num) x) hq2.contDiffAt,
      ← hΩ_eq, hdivn x]
    ring
  have hwzn (x : Fin 4 → ℝ) := wzn_euler_of_carter k heps.contDiffAt hn.contDiffAt
    hS.contDiffAt hA.contDiffAt hΘ.contDiffAt (htime x) (hnoet x) hJeq (hcarter x)
  exact ⟨hJeq, hnoet, hdivn, fun x ↦ (hwzn x).2.1, fun x ↦ (hwzn x).2.2⟩

/-- Neutral specialization (`A = 0`) of `wzn_eom_of_variational_principle`, yielding
`∂_μ T^μ_ν = 0`. -/
theorem wzn_eom_of_variational_principle_zeroA {eps : ℝ → ℝ → ℝ}
    {nVec J : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ)
    (heps : ContDiff ℝ 3 (Function.uncurry eps)) (hn : ContDiff ℝ 2 nVec) (hS : ContDiff ℝ 2 S)
    (hΘ : ContDiff ℝ 2 Θ) (htime : ∀ x, IsTimelikeCurrent (nVec x)) (hJcont : Continuous J)
    (hvar_theta : ∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x) +
        deriv (fun s ↦ wznActionDensity P (fun y ↦ Θ y + s * δΘ y) (curl4 p) k x) 0) = 0)
    (hvar_pi : ∀ δp : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ δp → HasCompactSupport δp →
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      let π := fun y μ ↦ p y μ + partialDeriv μ Θ y
      ∫ x, pair4 (J x) (δp x) = ∫ x, (pair4 (nVec x) (δp x) +
        deriv (fun s ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ π y μ + s * δp y μ)) k x) 0))
    (hvar_diffeo : ∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let π := fun y μ ↦ p y μ + partialDeriv μ Θ y
      let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
      ∫ x, variationIntegrand J π S πS ε x = 0) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
    let π := fun y μ ↦ p y μ + partialDeriv μ Θ y
    let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
    (∀ x μ, J x μ = flowFieldWZN nVec (curl4 p) Θ k x μ) ∧
    (∀ x, div4 (noetherCurrent nVec π k) x = 0) ∧
    (∀ x, div4 nVec x = -(k / 4 : ℝ) * dualContract (curl4 p x) (curl4 p x)) ∧
    (∀ x ν, ∑ μ : Fin 4, nVec x μ * curl4 p x μ ν + p x ν * div4 nVec x =
      πS x * partialDeriv ν S x) ∧
    (∀ x ν, tensorDiv4 (stressTensor nVec p P) x ν = 0) := by
  have hvort0 : vorticityTensor (fun z ↦ isoMomentum eps (S z) (nVec z)) (curl4 0) =
      curl4 (fun z ↦ isoMomentum eps (S z) (nVec z)) := by
    ext y μ ν
    simp only [vorticityTensor_apply, curl4_apply, Pi.zero_apply, partialDeriv_const, sub_self,
      add_zero]
  have hres := wzn_eom_of_variational_principle (A := 0) k heps hn hS contDiff_const hΘ htime
    hJcont (by simpa only [hvort0] using hvar_theta)
    (by simpa only [Pi.zero_apply, add_zero] using hvar_pi)
    (by simpa only [Pi.zero_apply, add_zero, covariantVariationIntegrand_zeroA] using hvar_diffeo)
  dsimp only at hres
  rw [hvort0] at hres
  refine ⟨hres.1, by simpa only [Pi.zero_apply, add_zero] using hres.2.1, hres.2.2.1,
    hres.2.2.2.1, fun x ν ↦ ?_⟩
  simpa only [curl4_apply, Pi.zero_apply, partialDeriv_const, sub_self, zero_mul,
    Finset.sum_const_zero] using hres.2.2.2.2 x ν

/-- **Global converse to `wzn_eom_of_variational_principle`**: any smooth timelike solution to
`𝒥 = flowFieldWZN`, `\eq{C}`, and `\la{47}` satisfies all three global variational stationarity
identities (`hvar_theta`, `hvar_pi`, `hvar_diffeo`) for every compactly supported `C^∞`
variation. -/
theorem wzn_variational_invariance_of_eom {eps : ℝ → ℝ → ℝ}
    {nVec A J : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ)
    (heps : ContDiff ℝ 3 (Function.uncurry eps)) (hn : ContDiff ℝ 2 nVec) (hS : ContDiff ℝ 2 S)
    (hA : ContDiff ℝ 2 A) (hΘ : ContDiff ℝ 2 Θ) (htime : ∀ x, IsTimelikeCurrent (nVec x))
    (hJ : ∀ x μ,
      J x μ = flowFieldWZN nVec (vorticityTensor (fun z ↦ isoMomentum eps (S z) (nVec z))
        (curl4 A)) Θ k x μ)
    (hdivn : ∀ x,
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let Ω := vorticityTensor p (curl4 A)
      div4 nVec x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x))
    (htensor : ∀ x ν,
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      tensorDiv4 (stressTensor nVec p P) x ν = ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let Ω := vorticityTensor p (curl4 A)
    let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
    let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
    let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
    (∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
      ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x) +
        deriv (fun s ↦ wznActionDensity P (fun y ↦ Θ y + s * δΘ y) Ω k x) 0) = 0) ∧
    (∀ δp : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ δp → HasCompactSupport δp →
      ∫ x, pair4 (J x) (δp x) = ∫ x, (pair4 (nVec x) (δp x) +
        deriv (fun s ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ π y μ + s * δp y μ)) k x) 0)) ∧
    (∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      ∫ x, covariantVariationIntegrand J π A S πS ε x = 0) := by
  intro p Ω P π πS
  have hp2 : ContDiff ℝ 2 p := contDiff_iff_contDiffAt.mpr fun x ↦
    contDiffAt_isoMomentum_two' heps.contDiffAt hn.contDiffAt hS.contDiffAt (htime x)
  have hq2 : ContDiff ℝ 2 (fun y μ ↦ p y μ + A y μ) := hp2.add hA
  have hΘ_grad_cd : ContDiff ℝ 1 (fun y μ ↦ partialDeriv μ Θ y) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact contDiffAt_pi.mpr fun μ ↦ contDiffAt_partialDeriv_order' (m := 1) hΘ.contDiffAt μ
  have hπ_cd : ContDiff ℝ 1 π := (hq2.of_le (by norm_num)).add hΘ_grad_cd
  have hΩ_eq : Ω = curl4 (fun y μ ↦ p y μ + A y μ) := funext fun y ↦ funext fun μ ↦ funext fun ν ↦
    vorticityTensor_canonical (hp2.differentiable (by norm_num) y)
      (hA.differentiable (by norm_num) y) μ ν
  have hJ_cd : ContDiff ℝ 1 J := by
    have hJe : J = flowFieldWZN nVec (curl4 (fun y μ ↦ p y μ + A y μ)) Θ k :=
      funext fun x ↦ funext fun μ ↦ (hJ x μ).trans (by rw [← hΩ_eq])
    exact hJe ▸ contDiff_flowFieldWZN_one' k (hn.of_le (by norm_num)) hq2 hΘ
  refine ⟨fun δΘ hδ hcs ↦ ?_, fun δp hδ hcs ↦ ?_, fun ε hε hcs ↦ ?_⟩
  · have hcurl_cont (μ ν : Fin 4) : Continuous (fun x ↦ Ω x μ ν) := by
      rw [hΩ_eq]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (contDiffAt_curl4_one' hq2.contDiffAt μ ν).continuousAt
    have hdc_cont : Continuous (fun x ↦ dualContract (Ω x) (Ω x)) := by
      simp_rw [dualContract_apply, dualTensor_apply]
      exact continuous_finsetSum Finset.univ fun μ _ ↦ continuous_finsetSum Finset.univ fun ν _ ↦
        (hcurl_cont μ ν).mul (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ ↦
          continuous_finsetSum Finset.univ fun s _ ↦ continuous_const.mul (hcurl_cont l s)))
    have hpt (x : Fin 4 → ℝ) :
        deriv (fun s ↦ wznActionDensity P (fun y ↦ Θ y + s * δΘ y) Ω k x) 0 =
          (k / 4 : ℝ) * dualContract (Ω x) (Ω x) * δΘ x :=
      (wznActionDensity_theta_variation_coeff P Θ δΘ Ω k x).deriv
    simp_rw [hpt]
    have hi1 : Integrable (fun x ↦ -pair4 (nVec x) (Dynamics.grad δΘ x)) := by
      have hc : Continuous (fun x ↦ -pair4 (nVec x) (Dynamics.grad δΘ x)) := by
        simp_rw [pair4_def, Dynamics.grad_apply]
        exact (continuous_finsetSum Finset.univ fun μ _ ↦
          ((continuous_apply μ).comp hn.continuous).mul (continuous_iff_continuousAt.mpr fun x ↦
            (contDiffAt_partialDeriv_order' (m := 1) (hδ.contDiffAt.of_le (by simp))
              μ).continuousAt)).neg
      exact hc.integrable_of_hasCompactSupport <|
        HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
          by_contra hnot
          refine hx ?_
          simp only [neg_eq_zero, pair4_def, Dynamics.grad_apply]
          refine Finset.sum_eq_zero fun μ _ ↦ ?_
          have h0 : partialDeriv μ δΘ x = 0 := by
            rw [partialDeriv_congr_eventuallyEq μ (notMem_tsupport_iff_eventuallyEq.mp hnot)]
            change partialDeriv μ (fun _ ↦ (0 : ℝ)) x = 0
            rw [partialDeriv_const]
          rw [h0, mul_zero]
    have hi2 : Integrable (fun x ↦ (k / 4 : ℝ) * dualContract (Ω x) (Ω x) * δΘ x) :=
      ((continuous_const.mul hdc_cont).mul hδ.continuous).integrable_of_hasCompactSupport
        hcs.mul_left
    have heq_neg (x : Fin 4 → ℝ) :
        (k / 4 : ℝ) * dualContract (Ω x) (Ω x) * δΘ x = -(δΘ x * div4 nVec x) := by
      rw [hdivn x]; ring
    rw [integral_add hi1 hi2, integral_neg_pair4_grad_eq (hn.of_le (by norm_num)) hδ hcs]
    simp_rw [heq_neg, integral_neg, add_neg_cancel]
  · have hpt (x : Fin 4 → ℝ) :
        deriv (fun s ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ π y μ + s * δp y μ)) k x) 0 =
          (k / 2 : ℝ) * Θ x * dualContract (curl4 (fun y μ ↦ p y μ + A y μ) x) (curl4 δp x) := by
      rw [(hasDerivAt_wznActionDensity_pi P Θ π δp k x
        (hπ_cd.differentiable (by norm_num) x) (hδ.differentiable (by simp) x)).deriv]
      congr 2; ext a b
      exact curl4_add_partialDeriv (hq2.differentiable (by norm_num) x) hΘ.contDiffAt a b
    have hibp (x : Fin 4 → ℝ) :
        pair4 (nVec x) (δp x) +
          (k / 2 : ℝ) * Θ x * dualContract (curl4 (fun y μ ↦ p y μ + A y μ) x) (curl4 δp x) =
        pair4 (J x) (δp x) + div4 (fun y μ ↦ k * ∑ ν : Fin 4,
          Θ y * dualTensor (curl4 (fun z a ↦ p z a + A z a) y) μ ν * δp y ν) x := by
      rw [wznActionDensity_pi_variation_flowFieldWZN nVec (fun y μ ↦ p y μ + A y μ) δp Θ k x
        hq2.contDiffAt (hδ.differentiable (by simp) x) (hΘ.differentiable (by norm_num) x)]
      congr 1; congr 1
      ext μ; exact (hJ x μ).trans (by rw [← hΩ_eq]) |>.symm
    simp_rw [hpt, hibp]
    obtain ⟨hw_cd, hw_supp⟩ := hasCompactSupport_wzn_pi_div k hq2 hΘ hδ hcs
    have hiJ : Integrable (fun x ↦ pair4 (J x) (δp x)) :=
      (continuous_pair4_of_continuous hJ_cd.continuous
          hδ.continuous).integrable_of_hasCompactSupport <|
        hcs.mono fun x hx hδx ↦ hx <| by
          simp only [pair4_def, hδx, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hiw : Integrable (div4 fun y μ ↦ k * ∑ ν : Fin 4,
        Θ y * dualTensor (curl4 (fun z a ↦ p z a + A z a) y) μ ν * δp y ν) :=
      (continuous_div4_local hw_cd).integrable_of_hasCompactSupport
        (hasCompactSupport_div4_local hw_supp)
    rw [integral_add hiJ hiw, integral_div4_eq_zero_of_hasCompactSupport hw_cd hw_supp, add_zero]
  · have hε_c1 : ContDiff ℝ 1 ε := hε.of_le (by simp)
    let w : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ν ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y) * J y ν
    have hpt : covariantVariationIntegrand J π A S πS ε = div4 w := funext fun x ↦ by
      have hcar := (carter_of_wzn_euler k heps.contDiffAt hn.contDiffAt hS.contDiffAt
        hA.contDiffAt hΘ.contDiffAt (htime x) hJ (hdivn x) (htensor x)).2.2
      rw [covariantVariationIntegrand_eq_eulerLagrange_add_div4
          (fun μ ↦ (contDiff_pi.mp hJ_cd μ).differentiable (by norm_num) x)
          (fun μ ↦ (contDiff_pi.mp hπ_cd μ).differentiable (by norm_num) x)
          (fun μ ↦ (contDiff_pi.mp hA μ).differentiable (by norm_num) x)
          (fun μ ↦ (contDiff_pi.mp hε_c1 μ).differentiable (by norm_num) x),
        Finset.sum_eq_zero fun ν _ ↦ by dsimp only at hcar; rw [hcar ν, sub_self, mul_zero],
        zero_add]
    have hw_cd : ContDiff ℝ 1 w := contDiff_pi.mpr fun ν ↦ by
      have hp4 : ContDiff ℝ 1 (fun y ↦ pair4 (fun μ ↦ π y μ - A y μ) (ε y)) := by
        simp_rw [pair4_def]
        exact ContDiff.sum fun μ _ ↦ ((contDiff_pi.mp hπ_cd μ).sub
          ((contDiff_pi.mp hA μ).of_le (by norm_num))).mul (contDiff_pi.mp hε_c1 μ)
      exact hp4.mul (contDiff_pi.mp hJ_cd ν)
    have hw_supp : HasCompactSupport w := hcs.mono fun y hy hεy ↦ hy <| funext fun ν ↦ by
      simp only [w, hεy, pair4_apply, mul_zero, add_zero, zero_mul, Pi.zero_apply]
    rw [hpt, integral_div4_eq_zero_of_hasCompactSupport hw_cd hw_supp]

/-- **Global non-vacuity witness (`wzn_eom_nonvacuous`)**: concrete globally `C^∞`, globally
timelike, non-homentropic, electromagnetically coupled (`A ≠ 0`, `F ≠ 0`, `k = 1 ≠ 0`) solution on
`Fin 4 → ℝ` satisfying **every** hypothesis (`htime`, `hvar_theta`, `hvar_pi`, `hvar_diffeo`) and
**every** PDE conclusion (`𝒥 = flowFieldWZN`, `div4 I = 0`, `div4 n = -(k/4) Ω⋅{}^*Ω`, `\la{46}`,
`\la{47}`) globally across all `x : Fin 4 → ℝ`, with `Ω⋅{}^*Ω ≠ 0`, `div4 n ≠ 0`, and `𝒥 ≠ n`. -/
theorem wzn_eom_nonvacuous :
    ∃ (eps : ℝ → ℝ → ℝ) (nVec A J : (Fin 4 → ℝ) → Fin 4 → ℝ) (S Θ : (Fin 4 → ℝ) → ℝ)
      (k : ℝ),
      ContDiff ℝ 3 (Function.uncurry eps) ∧ ContDiff ℝ 2 nVec ∧ ContDiff ℝ 2 S ∧
      ContDiff ℝ 2 A ∧ ContDiff ℝ 2 Θ ∧ (∀ x, IsTimelikeCurrent (nVec x)) ∧
      Continuous J ∧ k ≠ 0 ∧ A 0 ≠ 0 ∧ curl4 A 0 ≠ 0 ∧
      partialDeriv 0 S 0 ≠ 0 ∧ partialDeriv 3 S 0 ≠ 0 ∧ partialDeriv 0 Θ 0 ≠ 0 ∧
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
      let Ω := vorticityTensor p (curl4 A)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
      dualContract (Ω 0) (Ω 0) ≠ 0 ∧ div4 nVec 0 ≠ 0 ∧ J 0 ≠ nVec 0 ∧
      (∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
        ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x) +
          deriv (fun s ↦ wznActionDensity P (fun y ↦ Θ y + s * δΘ y) Ω k x) 0) = 0) ∧
      (∀ δp : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ δp → HasCompactSupport δp →
        ∫ x, pair4 (J x) (δp x) = ∫ x, (pair4 (nVec x) (δp x) +
          deriv (fun s ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ π y μ + s * δp y μ)) k x)
            0)) ∧
      (∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
        ∫ x, covariantVariationIntegrand J π A S πS ε x = 0) ∧
      (∀ x μ, J x μ = flowFieldWZN nVec Ω Θ k x μ) ∧
      (∀ x, div4 (noetherCurrent nVec π k) x = 0) ∧
      (∀ x, div4 nVec x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x)) ∧
      (∀ x ν, ∑ μ : Fin 4, nVec x μ * Ω x μ ν + p x ν * div4 nVec x =
        πS x * partialDeriv ν S x) ∧
      (∀ x ν, tensorDiv4 (stressTensor nVec p P) x ν =
        ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam) := by
  let eps : ℝ → ℝ → ℝ := fun r s ↦ r ^ 2 + s
  let N : (Fin 4 → ℝ) → ℝ := fun y ↦ 10 + Real.sin (y 3 + 2 * y 0)
  let C : (Fin 4 → ℝ) → ℝ := fun y ↦ Real.cos (y 3 + 2 * y 0)
  let nVec : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![N y, 0, 0, 0]
  let A : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![4 * N y, 0, y 1, 0]
  let S : (Fin 4 → ℝ) → ℝ := fun y ↦ -(N y * N y)
  let Θ : (Fin 4 → ℝ) → ℝ := fun y ↦ y 0
  let p := fun y ↦ isoMomentum eps (S y) (nVec y)
  let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
  let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
  let Ω := vorticityTensor p (curl4 A)
  let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
  let J := flowFieldWZN nVec Ω Θ 1
  have heps : ContDiff ℝ ∞ (Function.uncurry eps) :=
    (contDiff_fst.pow 2).add contDiff_snd (E := ℝ × ℝ)
  have hcoord (j : Fin 4) : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ ↦ y j) :=
    (contDiff_pi.mp contDiff_id) j
  have hN_cd : ContDiff ℝ ∞ N :=
    contDiff_const.add (Real.contDiff_sin.comp ((hcoord 3).add (contDiff_const.mul (hcoord 0))))
  have hn : ContDiff ℝ ∞ nVec := contDiff_pi.mpr fun μ ↦ by
    fin_cases μ; exacts [hN_cd, contDiff_const, contDiff_const, contDiff_const]
  have hA : ContDiff ℝ ∞ A := contDiff_pi.mpr fun μ ↦ by
    fin_cases μ
    · exact contDiff_const.mul hN_cd
    · exact contDiff_const
    · exact hcoord 1
    · exact contDiff_const
  have hS : ContDiff ℝ ∞ S := (hN_cd.mul hN_cd).neg
  have hΘ : ContDiff ℝ ∞ Θ := hcoord 0
  have hN_ge (y : Fin 4 → ℝ) : 9 ≤ N y := by
    dsimp only [N]; linarith [Real.neg_one_le_sin (y 3 + 2 * y 0)]
  have hdens_eq (y : Fin 4 → ℝ) : particleDensity (nVec y) = N y := by
    rw [particleDensity_apply, minkowskiDot_apply]
    simp only [nVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero, neg_neg]
    exact Real.sqrt_mul_self (by linarith [hN_ge y])
  have htime (y : Fin 4 → ℝ) : IsTimelikeCurrent (nVec y) := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply]
    simp only [nVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero, neg_neg]
    nlinarith [hN_ge y]
  have hp_eq (y : Fin 4 → ℝ) (μ : Fin 4) : p y μ = if μ = 0 then -(2 * N y) else 0 := by
    have hr : particleDensity (nVec y) = N y := hdens_eq y
    have hw :
        isoEnthalpy eps (particleDensity (nVec y)) (S y) = 2 * N y := by
      rw [isoEnthalpy_apply, hr]
      change deriv (fun r : ℝ ↦ r ^ 2 + S y) (N y) = 2 * N y
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        ((hasDerivAt_pow 2 (N y)).add_const (S y)).deriv
    have hN0 : N y ≠ 0 := by linarith [hN_ge y]
    rw [show p y μ = isoMomentum eps (S y) (nVec y) μ from rfl, isoMomentum_apply, hw,
      lowerIndex_apply, fourVelocity_apply, hr]
    fin_cases μ <;> simp [nVec]
    field_simp [hN0]
  have hN_pd (a : Fin 4) (y : Fin 4 → ℝ) :
      partialDeriv a N y = if a = 0 then 2 * C y else if a = 3 then C y else 0 := by
    let g : (Fin 4 → ℝ) → ℝ := fun z ↦ z 3 + 2 * z 0
    let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (0 : Fin 4)
    let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)
    have h0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 0) p0 y :=
      hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 0 y
    have h3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3) p3 y :=
      hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 3 y
    have hg : HasFDerivAt g (p3 + (2 : ℝ) • p0) y :=
      h3.add (h0.const_mul 2)
    have hcomp := (Real.hasDerivAt_sin (g y)).comp_hasFDerivAt y hg
    have hN_fd : HasFDerivAt N (C y • (p3 + (2 : ℝ) • p0)) y := by
      simpa only [N, C, Function.comp_def, g] using hcomp.const_add 10
    rw [partialDeriv_apply, hN_fd.fderiv]
    simp only [p0, p3, smul_apply, add_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul]
    fin_cases a <;> norm_num; ring
  have hA_pd (a b : Fin 4) (y : Fin 4 → ℝ) : partialDeriv a (fun z ↦ A z b) y =
      if b = 0 then 4 * partialDeriv a N y else if b = 2 ∧ a = 1 then 1 else 0 := by
    by_cases hb0 : b = 0
    · subst hb0
      change partialDeriv a (fun z ↦ 4 * N z) y = _
      rw [partialDeriv_const_mul a 4 N y]; simp only [↓reduceIte]
    · by_cases hb2 : b = 2
      · subst hb2
        change partialDeriv a (fun z ↦ z 1) y = _
        by_cases ha : a = 1
        · subst ha; rw [partialDeriv_coord_self]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self]
        · rw [partialDeriv_coord_of_ne ha]; simp only [hb0, ha, and_false, ↓reduceIte]
      · have hfn : (fun z ↦ A z b) = fun _ ↦ (0 : ℝ) := funext fun z ↦ by
          fin_cases b <;> first | exact absurd rfl hb0 | exact absurd rfl hb2 | rfl
        rw [hfn, partialDeriv_const]; simp only [hb0, hb2, false_and, ↓reduceIte]
  have hp_pd (a b : Fin 4) (y : Fin 4 → ℝ) : partialDeriv a (fun z ↦ p z b) y =
      if b = 0 then -(2 * partialDeriv a N y) else 0 := by
    by_cases hb : b = 0
    · subst hb
      have hfn : (fun z ↦ p z 0) = fun z ↦ (-2 : ℝ) * N z :=
        funext fun z ↦ by rw [hp_eq z 0]; simp only [↓reduceIte]; ring
      rw [hfn, partialDeriv_const_mul]; simp only [↓reduceIte]; ring
    · have hfn : (fun z ↦ p z b) = fun _ ↦ (0 : ℝ) :=
        funext fun z ↦ by rw [hp_eq z b]; simp only [hb, ↓reduceIte]
      rw [hfn, partialDeriv_const]; simp only [hb, ↓reduceIte]
  have hΩ_val (y : Fin 4 → ℝ) (a b : Fin 4) : Ω y a b =
      if a = 0 ∧ b = 3 then -2 * C y else if a = 3 ∧ b = 0 then 2 * C y else
      if a = 1 ∧ b = 2 then 1 else if a = 2 ∧ b = 1 then -1 else 0 := by
    rw [show Ω y a b = vorticityTensor p (curl4 A) y a b from rfl, vorticityTensor_apply,
      curl4_apply, curl4_apply, hp_pd, hp_pd, hA_pd, hA_pd, hN_pd, hN_pd]
    fin_cases a <;> fin_cases b <;> norm_num <;> ring
  have h0132 : leviCivita4 0 1 3 2 = -1 := by rw [leviCivita4_swap23, leviCivita4_0123]
  have h1023 : leviCivita4 1 0 2 3 = -1 := by rw [leviCivita4_swap01, leviCivita4_0123]
  have h1032 : leviCivita4 1 0 3 2 = 1 := by rw [leviCivita4_swap01, h0132, neg_neg]
  have h2301 : leviCivita4 2 3 0 1 = 1 := by rw [leviCivita4_swap_pairs, leviCivita4_0123]
  have h2310 : leviCivita4 2 3 1 0 = -1 := by rw [leviCivita4_swap_pairs, h1023]
  have h3201 : leviCivita4 3 2 0 1 = -1 := by rw [leviCivita4_swap_pairs, h0132]
  have h3210 : leviCivita4 3 2 1 0 = 1 := by rw [leviCivita4_swap_pairs, h1032]
  have h0312 : leviCivita4 0 3 1 2 = 1 := by rw [leviCivita4_swap12, h0132, neg_neg]
  have h0321 : leviCivita4 0 3 2 1 = -1 := by rw [leviCivita4_swap23, h0312]
  have h1203 : leviCivita4 1 2 0 3 = 1 := by rw [leviCivita4_swap12, h1023, neg_neg]
  have h1230 : leviCivita4 1 2 3 0 = -1 := by rw [leviCivita4_cycle4, leviCivita4_0123]
  have h2103 : leviCivita4 2 1 0 3 = -1 := by rw [leviCivita4_swap01, h1203]
  have h2130 : leviCivita4 2 1 3 0 = 1 := by rw [leviCivita4_swap01, h1230, neg_neg]
  have h3012 : leviCivita4 3 0 1 2 = -1 := by rw [leviCivita4_swap_pairs, h1230]
  have h3021 : leviCivita4 3 0 2 1 = 1 := by rw [leviCivita4_swap_pairs, h2130]
  have hdc_val (y : Fin 4 → ℝ) : dualContract (Ω y) (Ω y) = -8 * C y := by
    rw [dualContract_apply, Fin.sum_univ_four]
    simp_rw [dualTensor_apply, Fin.sum_univ_four, hΩ_val]
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte,
      leviCivita4_eq_zero_01, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
      leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23, leviCivita4_0123,
      h0132, h1023, h1032, h2301, h2310, h3201, h3210, h0312, h0321, h1203, h1230, h2103, h2130,
      h3012, h3021]
    ring
  have hn_pd (a b : Fin 4) (y : Fin 4 → ℝ) : partialDeriv a (fun z ↦ nVec z b) y =
      if b = 0 then partialDeriv a N y else 0 := by
    fin_cases b
    · rfl
    · change partialDeriv a (fun _ ↦ (0 : ℝ)) y = _; rw [partialDeriv_const]; rfl
    · change partialDeriv a (fun _ ↦ (0 : ℝ)) y = _; rw [partialDeriv_const]; rfl
    · change partialDeriv a (fun _ ↦ (0 : ℝ)) y = _; rw [partialDeriv_const]; rfl
  have hdivn_val (y : Fin 4 → ℝ) : div4 nVec y = 2 * C y := by
    rw [div4_apply, Fin.sum_univ_four]
    simp_rw [hn_pd, hN_pd]; norm_num
  have hdivn (y : Fin 4 → ℝ) : div4 nVec y = -(1 / 4 : ℝ) * dualContract (Ω y) (Ω y) := by
    rw [hdivn_val, hdc_val]; ring
  have hS_pd (ν : Fin 4) (y : Fin 4 → ℝ) :
      partialDeriv ν S y = -(2 * N y * partialDeriv ν N y) := by
    have hNd := (hN_cd.differentiable (by simp) y)
    have hfn : S = fun z ↦ -(N z * N z) := rfl
    rw [hfn, partialDeriv_neg, partialDeriv_mul ν hNd hNd]; ring
  have hπS_val (y : Fin 4 → ℝ) : πS y = 1 := by
    dsimp only [πS]; rw [isoTemperature_apply]
    exact ((hasDerivAt_id (S y)).const_add _).deriv
  have heuler (y : Fin 4 → ℝ) (ν : Fin 4) :
      ∑ μ : Fin 4, nVec y μ * Ω y μ ν + p y ν * div4 nVec y = πS y * partialDeriv ν S y := by
    rw [Fin.sum_univ_four, hπS_val, hS_pd, hdivn_val, hp_eq, hΩ_val, hN_pd]
    fin_cases ν <;> simp [nVec]; ring
  have htensor (y : Fin 4 → ℝ) (ν : Fin 4) :
      tensorDiv4 (stressTensor nVec p P) y ν = ∑ lam : Fin 4, curl4 A y ν lam * nVec y lam :=
    (thermo_euler_equiv_stress_divergence (heps.contDiffAt.of_le (by norm_num))
      (hn.differentiable (by simp) y) (hS.differentiable (by simp) y) (htime y)
      (fun μ lam ↦ curl4_antisymm A y lam μ)).mp (heuler y ν)
  have hC0 : C 0 = 1 := by simp [C, Real.cos_zero]
  have hN0 : N 0 = 10 := by simp [N, Real.sin_zero]
  have hΘ_pd (ν : Fin 4) (y : Fin 4 → ℝ) :
      partialDeriv ν Θ y = if ν = 0 then 1 else 0 := by
    dsimp only [Θ]; split_ifs with h
    · subst h; exact partialDeriv_coord_self _ _
    · exact partialDeriv_coord_of_ne h y
  have hJ3 : J 0 3 = -1 := by
    dsimp only [J]; rw [flowFieldWZN_apply, Fin.sum_univ_four]
    simp_rw [hΘ_pd, dualTensor_apply, Fin.sum_univ_four, hΩ_val]
    simp only [nVec, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq, and_self, and_true,
      and_false, mul_one, mul_zero, add_zero, zero_add, h3012, h3021, leviCivita4_eq_zero_01,
      leviCivita4_eq_zero_02, leviCivita4_eq_zero_03, leviCivita4_eq_zero_12,
      leviCivita4_eq_zero_13, leviCivita4_eq_zero_23]
    norm_num
  have hinv := wzn_variational_invariance_of_eom 1 (heps.of_le (by simp))
    (hn.of_le (by simp)) (hS.of_le (by simp)) (hA.of_le (by simp)) (hΘ.of_le (by simp))
    htime (fun _ _ ↦ rfl) hdivn htensor
  have hp2_cd : ContDiff ℝ 2 p := contDiff_iff_contDiffAt.mpr fun x ↦
    contDiffAt_isoMomentum_two' (heps.of_le (by simp)).contDiffAt
      (hn.of_le (by simp)).contDiffAt (hS.of_le (by simp)).contDiffAt (htime x)
  have hq2_cd : ContDiff ℝ 2 (fun y μ ↦ p y μ + A y μ) :=
    hp2_cd.add (hA.of_le (by simp))
  have hΩ_curl : Ω = curl4 (fun y μ ↦ p y μ + A y μ) :=
    funext fun y ↦ funext fun μ ↦ funext fun ν ↦
      vorticityTensor_canonical (hp2_cd.differentiable (by norm_num) y)
        (hA.differentiable (by simp) y) μ ν
  have hJ_cont : Continuous J :=
    (show J = flowFieldWZN nVec (curl4 (fun y μ ↦ p y μ + A y μ)) Θ 1 by
      simp only [J, hΩ_curl]).symm ▸
      (contDiff_flowFieldWZN_one' 1 (hn.of_le (by simp)) hq2_cd
        (hΘ.of_le (by simp))).continuous
  have hnoet (y : Fin 4 → ℝ) : div4 (noetherCurrent nVec π 1) y = 0 :=
    (carter_of_wzn_euler 1 (heps.of_le (by simp)).contDiffAt (hn.of_le (by simp)).contDiffAt
      (hS.of_le (by simp)).contDiffAt (hA.of_le (by simp)).contDiffAt
      (hΘ.of_le (by simp)).contDiffAt (htime y) (fun _ _ ↦ rfl) (hdivn y) (htensor y)).1
  have hA0_ne : A 0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp only [A, Matrix.cons_val_zero, Pi.zero_apply, hN0] at h0
    norm_num at h0
  have hcurlA0_ne : curl4 A 0 ≠ 0 := fun h ↦ by
    have h12 := congrFun (congrFun h 1) 2
    rw [curl4_apply, hA_pd, hA_pd] at h12
    norm_num at h12
  have hJ0_ne : J 0 ≠ nVec 0 := fun h ↦ by
    have h3 := congrFun h 3; rw [hJ3] at h3
    simp only [nVec, Matrix.cons_val] at h3; norm_num at h3
  refine ⟨eps, nVec, A, J, S, Θ, 1, heps.of_le (by simp), hn.of_le (by simp),
    hS.of_le (by simp), hA.of_le (by simp), hΘ.of_le (by simp), htime, hJ_cont, one_ne_zero,
    hA0_ne, hcurlA0_ne, ?_, ?_, ?_, ?_, ?_, hJ0_ne, hinv.1, hinv.2.1, hinv.2.2,
    fun _ _ ↦ rfl, hnoet, hdivn, heuler, htensor⟩
  · rw [hS_pd, hN_pd, hN0, hC0]; norm_num
  · rw [hS_pd, hN_pd, hN0, hC0]; norm_num
  · rw [hΘ_pd]; norm_num
  · rw [hdc_val, hC0]; norm_num
  · rw [hdivn_val, hC0]; norm_num

end VariationalEquationsOfMotion

end Papers.arxiv_2403_19909
