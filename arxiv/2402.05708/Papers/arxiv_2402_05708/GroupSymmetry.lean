module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2402_05708.Defs
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Group Symmetry and Induced Antisymmetry (§1.3, Appendix A.3)

This module formalizes the general group-symmetry and induced-antisymmetry theory of Section 1.3
and Appendix A.3 of Battey and Reid (2024), *"On the role of parametrization in models with a
misspecified nuisance component"* (`arXiv:2402.05708`).

## Main declarations

- `integral_prod_antisym_eq_zero`, `integral_prod_antisym_mul_sym_eq_zero`: integral cancellation
  for antisymmetric functions against symmetric product measures `ν.prod ν`.
- `alpha₁`, `alpha₁_def`, `alpha₀`, `alpha₀_def`, `groupSymmA`, `groupSymmC`, `logLik`,
  `logLikDeriv`, `scoreCovector`, `scoreDeriv1D`: coordinate derivatives, log-likelihood score,
  and baseline score covectors in standardized coordinates.
- `propGroup_sufficient`, `propGroup_sufficient_on`: sufficient conditions (`a` and `c`
  antisymmetric) for a `ψ`-symmetric parametrization to induce antisymmetry on the score
  derivative (`Proposition 1.4`, sufficient direction).
- `propGroup_iff_universal_covector`, `propGroup_iff_universal`: universal necessity and
  sufficiency across all baseline score covectors or smooth positive baseline densities.
- `propGroup_iff_oneDim`, `propGroup_iff_oneDim_dense`: 1D equivalence when the baseline score
  is nonvanishing everywhere or on a dense set.

## Source correspondence

- `main.tex:335-367`, `741-775`:
  all declarations above.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory

public section

section IntegralCancellation

/-- The product integral of an antisymmetric integrable function over `ν.prod ν` vanishes. -/
theorem integral_prod_antisym_eq_zero {𝒴 : Type*} [MeasurableSpace 𝒴]
    (ν : Measure 𝒴) [SFinite ν] {A : 𝒴 → 𝒴 → ℝ}
    (hA : ∀ u₁ u₀, A u₁ u₀ = -A u₀ u₁)
    (hInt : Integrable (fun p : 𝒴 × 𝒴 ↦ A p.1 p.2) (ν.prod ν)) :
    ∫ p : 𝒴 × 𝒴, A p.1 p.2 ∂(ν.prod ν) = 0 := by
  have h1 : ∫ p : 𝒴 × 𝒴, A p.1 p.2 ∂(ν.prod ν) = ∫ u₁, ∫ u₀, A u₁ u₀ ∂ν ∂ν :=
    integral_prod (fun p : 𝒴 × 𝒴 ↦ A p.1 p.2) hInt
  have h2 : ∫ p : 𝒴 × 𝒴, A p.1 p.2 ∂(ν.prod ν) = ∫ u₀, ∫ u₁, A u₁ u₀ ∂ν ∂ν :=
    integral_prod_symm (fun p : 𝒴 × 𝒴 ↦ A p.1 p.2) hInt
  have h3 : (∫ u₀, ∫ u₁, A u₁ u₀ ∂ν ∂ν) = -∫ u₀, ∫ u₁, A u₀ u₁ ∂ν ∂ν := by
    have h_inner : ∀ u₀, (∫ u₁, A u₁ u₀ ∂ν) = -∫ u₁, A u₀ u₁ ∂ν := fun u₀ ↦ by
      have hfun : (fun u₁ ↦ A u₁ u₀) = fun u₁ ↦ -A u₀ u₁ := funext fun u₁ ↦ hA u₁ u₀
      rw [hfun, integral_neg]
    have hfun2 : (fun u₀ ↦ ∫ u₁, A u₁ u₀ ∂ν) = fun u₀ ↦ -∫ u₁, A u₀ u₁ ∂ν :=
      funext h_inner
    rw [hfun2, integral_neg]
  linarith

/-- The product integral of an antisymmetric function times a symmetric function over `ν.prod ν`
vanishes. -/
theorem integral_prod_antisym_mul_sym_eq_zero {𝒴 : Type*} [MeasurableSpace 𝒴]
    (ν : Measure 𝒴) [SFinite ν] {A S : 𝒴 → 𝒴 → ℝ}
    (hA : ∀ u₁ u₀, A u₁ u₀ = -A u₀ u₁)
    (hS : ∀ u₁ u₀, S u₁ u₀ = S u₀ u₁)
    (hInt : Integrable (fun p : 𝒴 × 𝒴 ↦ A p.1 p.2 * S p.1 p.2) (ν.prod ν)) :
    ∫ p : 𝒴 × 𝒴, A p.1 p.2 * S p.1 p.2 ∂(ν.prod ν) = 0 := by
  refine integral_prod_antisym_eq_zero ν (A := fun u₁ u₀ ↦ A u₁ u₀ * S u₁ u₀) ?_ hInt
  intro u₁ u₀
  rw [hA u₁ u₀, hS u₁ u₀]
  ring

end IntegralCancellation

section GroupDerivatives

variable {G 𝒴 : Type*}
variable [Group G] [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] [MulAction G 𝒴]

/-- Partial derivative `(∂((g ψ')⁻¹ • y₁)/∂ψ')|_{ψ'=ψ, y₁ = g ψ • u}` in standardized
coordinates. -/
noncomputable def alpha₁ (g : ℝ → G) (ψ : ℝ) (u : 𝒴) : 𝒴 :=
  deriv (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u)) ψ

/-- Definition lemma for `alpha₁`. -/
theorem alpha₁_def (g : ℝ → G) (ψ : ℝ) (u : 𝒴) :
    alpha₁ g ψ u = deriv (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u)) ψ := by rfl

/-- Partial derivative `(∂(g ψ' • y₀)/∂ψ')|_{ψ'=ψ, y₀ = (g ψ)⁻¹ • u}` in standardized
coordinates. -/
noncomputable def alpha₀ (g : ℝ → G) (ψ : ℝ) (u : 𝒴) : 𝒴 :=
  deriv (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u)) ψ

/-- Definition lemma for `alpha₀`. -/
theorem alpha₀_def (g : ℝ → G) (ψ : ℝ) (u : 𝒴) :
    alpha₀ g ψ u = deriv (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u)) ψ := by rfl

/-- The sum of transformation-coordinate derivatives `a(ψ, u₁, u₀) = α₁(ψ, u₁) + α₀(ψ, u₀)`. -/
noncomputable def groupSymmA (g : ℝ → G) (ψ : ℝ) (u₁ u₀ : 𝒴) : 𝒴 :=
  alpha₁ g ψ u₁ + alpha₀ g ψ u₀

/-- Definition lemma for `groupSymmA`. -/
theorem groupSymmA_def (g : ℝ → G) (ψ : ℝ) (u₁ u₀ : 𝒴) :
    groupSymmA g ψ u₁ u₀ = alpha₁ g ψ u₁ + alpha₀ g ψ u₀ := by rfl

omit [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] in
/-- The Jacobian derivative combination `c(ψ, u₁, u₀)` for group-symmetric log-likelihoods. -/
noncomputable def groupSymmC (g : ℝ → G) (J₁ J₀ : ℝ → 𝒴 → ℝ)
    (ψ : ℝ) (u₁ u₀ : 𝒴) : ℝ :=
  deriv (fun ψ' ↦ J₁ ψ' (g ψ • u₁)) ψ * J₀ ψ ((g ψ)⁻¹ • u₀) +
    deriv (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u₀)) ψ * J₁ ψ (g ψ • u₁)

omit [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] in
/-- Definition lemma for `groupSymmC`. -/
theorem groupSymmC_def (g : ℝ → G) (J₁ J₀ : ℝ → 𝒴 → ℝ)
    (ψ : ℝ) (u₁ u₀ : 𝒴) :
    groupSymmC g J₁ J₀ ψ u₁ u₀ =
      deriv (fun ψ' ↦ J₁ ψ' (g ψ • u₁)) ψ * J₀ ψ ((g ψ)⁻¹ • u₀) +
        deriv (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u₀)) ψ * J₁ ψ (g ψ • u₁) := by rfl

private lemma eq_zero_of_eq_neg_real_space {x : 𝒴} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Characterization of antisymmetry for `groupSymmA`: `a(u₁, u₀) = -a(u₀, u₁)` for all
`u₁, u₀ ∈ s` iff `α₁(u) + α₀(u) = 0` for all `u ∈ s`. -/
theorem groupSymmA_antisym_iff_add_eq_zero {g : ℝ → G} {ψ : ℝ} {s : Set 𝒴} :
    (∀ u₁ ∈ s, ∀ u₀ ∈ s, groupSymmA g ψ u₁ u₀ = -groupSymmA g ψ u₀ u₁) ↔
      ∀ u ∈ s, alpha₁ g ψ u + alpha₀ g ψ u = 0 := by
  constructor
  · intro h u hu
    have hself := h u hu u hu
    rw [groupSymmA_def] at hself
    exact eq_zero_of_eq_neg_real_space hself
  · intro h u₁ hu₁ u₀ hu₀
    have h1 := add_eq_zero_iff_eq_neg.mp (h u₁ hu₁)
    have h0 := add_eq_zero_iff_eq_neg.mp (h u₀ hu₀)
    rw [groupSymmA_def, groupSymmA_def, h1, h0]
    abel

end GroupDerivatives

section LogLikelihood

variable {G 𝒴 Γ : Type*} [Group G] [MulAction G Γ]

/-- The joint log-likelihood `ℓ(ψ; γ, y₁, y₀) = log (f₁(y₁; g_ψ γ) * f₀(y₀; g_ψ⁻¹ γ))`. -/
noncomputable def logLik (g : ℝ → G) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : ℝ) (γ : Γ) (y₁ y₀ : 𝒴) : ℝ :=
  Real.log (f₁ (g ψ • γ) y₁ * f₀ ((g ψ)⁻¹ • γ) y₀)

/-- Definition lemma for `logLik`. -/
theorem logLik_def (g : ℝ → G) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : ℝ) (γ : Γ) (y₁ y₀ : 𝒴) :
    logLik g f₁ f₀ ψ γ y₁ y₀ = Real.log (f₁ (g ψ • γ) y₁ * f₀ ((g ψ)⁻¹ • γ) y₀) := by rfl

/-- The `ψ`-score `∇_ψ ℓ(ψ; γ, y₁, y₀)` of the joint log-likelihood. -/
noncomputable def logLikDeriv (g : ℝ → G) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : ℝ) (γ : Γ) (y₁ y₀ : 𝒴) : ℝ :=
  deriv (fun ψ' ↦ logLik g f₁ f₀ ψ' γ y₁ y₀) ψ

/-- Definition lemma for `logLikDeriv`. -/
theorem logLikDeriv_def (g : ℝ → G) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : ℝ) (γ : Γ) (y₁ y₀ : 𝒴) :
    logLikDeriv g f₁ f₀ ψ γ y₁ y₀ = deriv (fun ψ' ↦ logLik g f₁ f₀ ψ' γ y₁ y₀) ψ := by rfl

omit [Group G] [MulAction G Γ] in
/-- The baseline score covector `b(u; γ) = (fU(u; γ))⁻¹ • D_u fU(u; γ)`. -/
noncomputable def scoreCovector [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (fU : Γ → 𝒴 → ℝ) (γ : Γ) (u : 𝒴) : 𝒴 →L[ℝ] ℝ :=
  (fU γ u)⁻¹ • fderiv ℝ (fU γ) u

omit [Group G] [MulAction G Γ] in
/-- Definition lemma for `scoreCovector`. -/
theorem scoreCovector_def [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (fU : Γ → 𝒴 → ℝ) (γ : Γ) (u : 𝒴) :
    scoreCovector fU γ u = (fU γ u)⁻¹ • fderiv ℝ (fU γ) u := by rfl

end LogLikelihood

section PropositionGroup

variable {G 𝒴 Γ : Type*}
variable [Group G] [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
variable [MulAction G 𝒴] [MulAction G Γ]

/-- Pointwise formula for the log-likelihood derivative in standardized coordinates, decomposing
into baseline score covectors `scoreCovector` along `alpha₁`, `alpha₀` plus `groupSymmC`. -/
theorem logLikDeriv_eq_scoreCovector_add_groupSymmC
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    {Ψs : Set ℝ} {ψ : ℝ} {γ : Γ} {u₁ u₀ : 𝒴}
    (hΨ : Ψs ∈ nhds ψ)
    (hf₁_eq : ∀ ψ' ∈ Ψs,
      f₁ (g ψ' • γ) (g ψ • u₁) = fU γ ((g ψ')⁻¹ • (g ψ • u₁)) * J₁ ψ' (g ψ • u₁))
    (hf₀_eq : ∀ ψ' ∈ Ψs,
      f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀) =
        fU γ (g ψ' • ((g ψ)⁻¹ • u₀)) * J₀ ψ' ((g ψ)⁻¹ • u₀))
    (hJ₁_pos : 0 < J₁ ψ (g ψ • u₁))
    (hJ₀_pos : 0 < J₀ ψ ((g ψ)⁻¹ • u₀))
    (hJ_prod : J₁ ψ (g ψ • u₁) * J₀ ψ ((g ψ)⁻¹ • u₀) = 1)
    (hfU₁_pos : 0 < fU γ u₁)
    (hfU₀_pos : 0 < fU γ u₀)
    (hfU₁_diff : DifferentiableAt ℝ (fU γ) u₁)
    (hfU₀_diff : DifferentiableAt ℝ (fU γ) u₀)
    (hg₁_diff : DifferentiableAt ℝ (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u₁)) ψ)
    (hg₀_diff : DifferentiableAt ℝ (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u₀)) ψ)
    (hJ₁_diff : DifferentiableAt ℝ (fun ψ' ↦ J₁ ψ' (g ψ • u₁)) ψ)
    (hJ₀_diff : DifferentiableAt ℝ (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u₀)) ψ) :
    logLikDeriv g f₁ f₀ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
      scoreCovector fU γ u₁ (alpha₁ g ψ u₁) +
      scoreCovector fU γ u₀ (alpha₀ g ψ u₀) +
      groupSymmC g J₁ J₀ ψ u₁ u₀ := by
  set y₁ := g ψ • u₁
  set y₀ := (g ψ)⁻¹ • u₀
  have hy₁_inv : (g ψ)⁻¹ • y₁ = u₁ := inv_smul_smul (g ψ) u₁
  have hy₀_inv : g ψ • y₀ = u₀ := smul_inv_smul (g ψ) u₀
  have hcomp₁ : HasDerivAt (fun ψ' ↦ fU γ ((g ψ')⁻¹ • y₁))
      ((fderiv ℝ (fU γ) u₁) (alpha₁ g ψ u₁)) ψ := by
    have hfU₁' : HasFDerivAt (fU γ) (fderiv ℝ (fU γ) u₁) ((g ψ)⁻¹ • y₁) := by
      simpa [hy₁_inv] using hfU₁_diff.hasFDerivAt
    exact hfU₁'.comp_hasDerivAt ψ hg₁_diff.hasDerivAt
  have hcomp₀ : HasDerivAt (fun ψ' ↦ fU γ (g ψ' • y₀))
      ((fderiv ℝ (fU γ) u₀) (alpha₀ g ψ u₀)) ψ := by
    have hfU₀' : HasFDerivAt (fU γ) (fderiv ℝ (fU γ) u₀) (g ψ • y₀) := by
      simpa [hy₀_inv] using hfU₀_diff.hasFDerivAt
    exact hfU₀'.comp_hasDerivAt ψ hg₀_diff.hasDerivAt
  have hprod₁ : HasDerivAt (fun ψ' ↦ f₁ (g ψ' • γ) y₁)
      ((fderiv ℝ (fU γ) u₁) (alpha₁ g ψ u₁) * J₁ ψ y₁ +
        fU γ u₁ * deriv (fun ψ' ↦ J₁ ψ' y₁) ψ) ψ := by
    have hm : HasDerivAt (fun ψ' ↦ fU γ ((g ψ')⁻¹ • y₁) * J₁ ψ' y₁)
        ((fderiv ℝ (fU γ) u₁) (alpha₁ g ψ u₁) * J₁ ψ y₁ +
          fU γ u₁ * deriv (fun ψ' ↦ J₁ ψ' y₁) ψ) ψ := by
      convert hcomp₁.mul hJ₁_diff.hasDerivAt using 1
      simp [hy₁_inv]
    refine hm.congr_of_eventuallyEq ?_
    filter_upwards [hΨ] with ψ' hψ'
    exact hf₁_eq ψ' hψ'
  have hprod₀ : HasDerivAt (fun ψ' ↦ f₀ ((g ψ')⁻¹ • γ) y₀)
      ((fderiv ℝ (fU γ) u₀) (alpha₀ g ψ u₀) * J₀ ψ y₀ +
        fU γ u₀ * deriv (fun ψ' ↦ J₀ ψ' y₀) ψ) ψ := by
    have hm : HasDerivAt (fun ψ' ↦ fU γ (g ψ' • y₀) * J₀ ψ' y₀)
        ((fderiv ℝ (fU γ) u₀) (alpha₀ g ψ u₀) * J₀ ψ y₀ +
          fU γ u₀ * deriv (fun ψ' ↦ J₀ ψ' y₀) ψ) ψ := by
      convert hcomp₀.mul hJ₀_diff.hasDerivAt using 1
      simp [hy₀_inv]
    refine hm.congr_of_eventuallyEq ?_
    filter_upwards [hΨ] with ψ' hψ'
    exact hf₀_eq ψ' hψ'
  have hψ_mem : ψ ∈ Ψs := mem_of_mem_nhds hΨ
  have hval₁ : f₁ (g ψ • γ) y₁ = fU γ u₁ * J₁ ψ y₁ := by
    simpa [hy₁_inv] using hf₁_eq ψ hψ_mem
  have hval₀ : f₀ ((g ψ)⁻¹ • γ) y₀ = fU γ u₀ * J₀ ψ y₀ := by
    simpa [hy₀_inv] using hf₀_eq ψ hψ_mem
  have hL : HasDerivAt (fun ψ' ↦ f₁ (g ψ' • γ) y₁ * f₀ ((g ψ')⁻¹ • γ) y₀)
      (((fderiv ℝ (fU γ) u₁) (alpha₁ g ψ u₁) * J₁ ψ y₁ +
          fU γ u₁ * deriv (fun ψ' ↦ J₁ ψ' y₁) ψ) * (fU γ u₀ * J₀ ψ y₀) +
        (fU γ u₁ * J₁ ψ y₁) *
          ((fderiv ℝ (fU γ) u₀) (alpha₀ g ψ u₀) * J₀ ψ y₀ +
            fU γ u₀ * deriv (fun ψ' ↦ J₀ ψ' y₀) ψ)) ψ := by
    convert hprod₁.mul hprod₀ using 1
    simp [hval₁, hval₀]
  have hL_val : f₁ (g ψ • γ) y₁ * f₀ ((g ψ)⁻¹ • γ) y₀ = fU γ u₁ * fU γ u₀ := by
    rw [hval₁, hval₀]
    calc
      (fU γ u₁ * J₁ ψ y₁) * (fU γ u₀ * J₀ ψ y₀)
          = (fU γ u₁ * fU γ u₀) * (J₁ ψ y₁ * J₀ ψ y₀) := by ring
      _ = fU γ u₁ * fU γ u₀ := by rw [hJ_prod, mul_one]
  have hL_ne : f₁ (g ψ • γ) y₁ * f₀ ((g ψ)⁻¹ • γ) y₀ ≠ 0 := by
    rw [hL_val]
    exact (mul_pos hfU₁_pos hfU₀_pos).ne'
  have hlog := hL.log hL_ne
  rw [logLikDeriv_def]
  change deriv (fun ψ' ↦ Real.log (f₁ (g ψ' • γ) y₁ * f₀ ((g ψ')⁻¹ • γ) y₀)) ψ = _
  rw [hlog.deriv, hL_val, scoreCovector_def, scoreCovector_def, groupSymmC_def]
  simp only [smul_apply, smul_eq_mul]
  have hfU₁_ne : fU γ u₁ ≠ 0 := hfU₁_pos.ne'
  have hfU₀_ne : fU γ u₀ ≠ 0 := hfU₀_pos.ne'
  have hJ₁_ne : J₁ ψ y₁ ≠ 0 := hJ₁_pos.ne'
  have hJ₀_ne : J₀ ψ y₀ ≠ 0 := hJ₀_pos.ne'
  have hJ₁_inv : J₁ ψ (g ψ • u₁) = (J₀ ψ ((g ψ)⁻¹ • u₀))⁻¹ :=
    eq_inv_of_mul_eq_one_left hJ_prod
  dsimp only [y₁, y₀] at hJ₁_ne hJ₀_ne ⊢
  rw [hJ₁_inv]
  field_simp
  ring

omit [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] in
/-- When `IsPsiSymmetricParam` holds on a neighborhood `Ψs` of `ψ` and `J₁, J₀` are differentiable
at `ψ`, `groupSymmC` vanishes identically (since `J₁(ψ', y₁) * J₀(ψ', y₀) = 1` for all `ψ'`). -/
theorem groupSymmC_eq_zero_of_isPsiSymmetricParam
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    {Ψs : Set ℝ} {ψ : ℝ} {u₁ u₀ : 𝒴}
    (hΨ : Ψs ∈ nhds ψ)
    (hsym : IsPsiSymmetricParam (fun x : Ψs ↦ g x.1) f₁ f₀ fU
      (fun x : Ψs ↦ J₁ x.1) (fun x : Ψs ↦ J₀ x.1))
    (hJ₁_diff : DifferentiableAt ℝ (fun ψ' ↦ J₁ ψ' (g ψ • u₁)) ψ)
    (hJ₀_diff : DifferentiableAt ℝ (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u₀)) ψ) :
    groupSymmC g J₁ J₀ ψ u₁ u₀ = 0 := by
  rw [isPsiSymmetricParam_iff] at hsym
  have hprod : HasDerivAt (fun ψ' ↦ J₁ ψ' (g ψ • u₁) * J₀ ψ' ((g ψ)⁻¹ • u₀))
      (deriv (fun ψ' ↦ J₁ ψ' (g ψ • u₁)) ψ * J₀ ψ ((g ψ)⁻¹ • u₀) +
        J₁ ψ (g ψ • u₁) * deriv (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u₀)) ψ) ψ := by
    convert hJ₁_diff.hasDerivAt.mul hJ₀_diff.hasDerivAt using 1
  have hconst : (fun ψ' ↦ J₁ ψ' (g ψ • u₁) * J₀ ψ' ((g ψ)⁻¹ • u₀)) =ᶠ[nhds ψ]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [hΨ] with ψ' hψ'
    exact hsym.2.2.1 ⟨ψ', hψ'⟩ (g ψ • u₁) ((g ψ)⁻¹ • u₀)
  have hzero : HasDerivAt (fun ψ' ↦ J₁ ψ' (g ψ • u₁) * J₀ ψ' ((g ψ)⁻¹ • u₀)) 0 ψ :=
    (hasDerivAt_const ψ (1 : ℝ)).congr_of_eventuallyEq hconst
  have heq := hprod.unique hzero
  rw [groupSymmC_def]
  linarith

/-- Sufficient conditions (`propGroup`, open-domain form):
if `IsPsiSymmetricParam` holds on an open set `Ψs`, `fU` is positive and differentiable on a
`G`-invariant set `𝒴s`, the transformation maps and Jacobians are differentiable on `Ψs`, and
both `groupSymmA` and `groupSymmC` are antisymmetric on `Ψs × 𝒴s × 𝒴s`, then the conditional
log-likelihood derivative `logLikDeriv` is antisymmetric on `Ψs × Γ × 𝒴s × 𝒴s`. -/
theorem propGroup_sufficient_on
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    {Ψs : Set ℝ} {𝒴s : Set 𝒴}
    (hΨ : IsOpen Ψs)
    (hsym : IsPsiSymmetricParam (fun ψ : Ψs ↦ g ψ.1) f₁ f₀ fU
      (fun ψ : Ψs ↦ J₁ ψ.1) (fun ψ : Ψs ↦ J₀ ψ.1))
    (hfU_pos : ∀ γ : Γ, ∀ u ∈ 𝒴s, 0 < fU γ u)
    (hfU_diff : ∀ γ : Γ, ∀ u ∈ 𝒴s, DifferentiableAt ℝ (fU γ) u)
    (hg₁_diff : ∀ ψ ∈ Ψs, ∀ u ∈ 𝒴s,
      DifferentiableAt ℝ (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u)) ψ)
    (hg₀_diff : ∀ ψ ∈ Ψs, ∀ u ∈ 𝒴s,
      DifferentiableAt ℝ (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u)) ψ)
    (hJ₁_diff : ∀ ψ ∈ Ψs, ∀ u ∈ 𝒴s, DifferentiableAt ℝ (fun ψ' ↦ J₁ ψ' (g ψ • u)) ψ)
    (hJ₀_diff : ∀ ψ ∈ Ψs, ∀ u ∈ 𝒴s, DifferentiableAt ℝ (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u)) ψ)
    (ha : ∀ ψ ∈ Ψs, ∀ u₁ ∈ 𝒴s, ∀ u₀ ∈ 𝒴s,
      groupSymmA g ψ u₁ u₀ = -groupSymmA g ψ u₀ u₁)
    (hc : ∀ ψ ∈ Ψs, ∀ u₁ ∈ 𝒴s, ∀ u₀ ∈ 𝒴s,
      groupSymmC g J₁ J₀ ψ u₁ u₀ = -groupSymmC g J₁ J₀ ψ u₀ u₁) :
    ∀ ψ ∈ Ψs, ∀ γ : Γ, ∀ u₁ ∈ 𝒴s, ∀ u₀ ∈ 𝒴s,
      logLikDeriv g f₁ f₀ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
        -logLikDeriv g f₁ f₀ ψ γ (g ψ • u₀) ((g ψ)⁻¹ • u₁) := by
  rw [isPsiSymmetricParam_iff] at hsym
  intro ψ hψ γ u₁ hu₁ u₀ hu₀
  have hnhds : Ψs ∈ nhds ψ := hΨ.mem_nhds hψ
  have h12 := logLikDeriv_eq_scoreCovector_add_groupSymmC hnhds
    (fun ψ' hψ' ↦ hsym.2.2.2.1 ⟨ψ', hψ'⟩ γ (g ψ • u₁))
    (fun ψ' hψ' ↦ hsym.2.2.2.2 ⟨ψ', hψ'⟩ γ ((g ψ)⁻¹ • u₀))
    (hsym.1 ⟨ψ, hψ⟩ (g ψ • u₁))
    (hsym.2.1 ⟨ψ, hψ⟩ ((g ψ)⁻¹ • u₀))
    (hsym.2.2.1 ⟨ψ, hψ⟩ (g ψ • u₁) ((g ψ)⁻¹ • u₀))
    (hfU_pos γ u₁ hu₁) (hfU_pos γ u₀ hu₀)
    (hfU_diff γ u₁ hu₁) (hfU_diff γ u₀ hu₀)
    (hg₁_diff ψ hψ u₁ hu₁) (hg₀_diff ψ hψ u₀ hu₀)
    (hJ₁_diff ψ hψ u₁ hu₁) (hJ₀_diff ψ hψ u₀ hu₀)
  have h21 := logLikDeriv_eq_scoreCovector_add_groupSymmC hnhds
    (fun ψ' hψ' ↦ hsym.2.2.2.1 ⟨ψ', hψ'⟩ γ (g ψ • u₀))
    (fun ψ' hψ' ↦ hsym.2.2.2.2 ⟨ψ', hψ'⟩ γ ((g ψ)⁻¹ • u₁))
    (hsym.1 ⟨ψ, hψ⟩ (g ψ • u₀))
    (hsym.2.1 ⟨ψ, hψ⟩ ((g ψ)⁻¹ • u₁))
    (hsym.2.2.1 ⟨ψ, hψ⟩ (g ψ • u₀) ((g ψ)⁻¹ • u₁))
    (hfU_pos γ u₀ hu₀) (hfU_pos γ u₁ hu₁)
    (hfU_diff γ u₀ hu₀) (hfU_diff γ u₁ hu₁)
    (hg₁_diff ψ hψ u₀ hu₀) (hg₀_diff ψ hψ u₁ hu₁)
    (hJ₁_diff ψ hψ u₀ hu₀) (hJ₀_diff ψ hψ u₁ hu₁)
  have ha_eq := groupSymmA_antisym_iff_add_eq_zero.mp (ha ψ hψ)
  have ha₁ : alpha₀ g ψ u₁ = -alpha₁ g ψ u₁ := eq_neg_of_add_eq_zero_right (ha_eq u₁ hu₁)
  have ha₀ : alpha₀ g ψ u₀ = -alpha₁ g ψ u₀ := eq_neg_of_add_eq_zero_right (ha_eq u₀ hu₀)
  have hc_eq := hc ψ hψ u₁ hu₁ u₀ hu₀
  rw [h12, h21, ha₁, ha₀, hc_eq]
  simp only [map_neg]
  ring

/-- Sufficient conditions (`propGroup`, global form): if `IsPsiSymmetricParam` holds on
`Ψ = ℝ` and `𝒴`, `fU` is positive and differentiable, the group paths and Jacobians are
differentiable, and `groupSymmA` and `groupSymmC` are antisymmetric, then
`IsAntisymmetricScore g (logLikDeriv g f₁ f₀)`. -/
theorem propGroup_sufficient
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_pos : ∀ γ u, 0 < fU γ u)
    (hfU_diff : ∀ γ u, DifferentiableAt ℝ (fU γ) u)
    (hg₁_diff : ∀ ψ (u : 𝒴), DifferentiableAt ℝ (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u)) ψ)
    (hg₀_diff : ∀ ψ (u : 𝒴), DifferentiableAt ℝ (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u)) ψ)
    (hJ₁_diff : ∀ ψ (u : 𝒴), DifferentiableAt ℝ (fun ψ' ↦ J₁ ψ' (g ψ • u)) ψ)
    (hJ₀_diff : ∀ ψ (u : 𝒴), DifferentiableAt ℝ (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u)) ψ)
    (ha : ∀ ψ (u₁ u₀ : 𝒴), groupSymmA g ψ u₁ u₀ = -groupSymmA g ψ u₀ u₁)
    (hc : ∀ ψ (u₁ u₀ : 𝒴), groupSymmC g J₁ J₀ ψ u₁ u₀ = -groupSymmC g J₁ J₀ ψ u₀ u₁) :
    IsAntisymmetricScore g (logLikDeriv g f₁ f₀) := by
  rw [isPsiSymmetricParam_iff] at hsym
  have hsym' : IsPsiSymmetricParam (fun ψ : (Set.univ : Set ℝ) ↦ g ψ.1) f₁ f₀ fU
      (fun ψ : (Set.univ : Set ℝ) ↦ J₁ ψ.1) (fun ψ : (Set.univ : Set ℝ) ↦ J₀ ψ.1) := by
    rw [isPsiSymmetricParam_iff]
    exact ⟨fun ψ y₁ ↦ hsym.1 ψ.1 y₁, fun ψ y₀ ↦ hsym.2.1 ψ.1 y₀,
      fun ψ y₁ y₀ ↦ hsym.2.2.1 ψ.1 y₁ y₀, fun ψ γ y₁ ↦ hsym.2.2.2.1 ψ.1 γ y₁,
      fun ψ γ y₀ ↦ hsym.2.2.2.2 ψ.1 γ y₀⟩
  have hmain := propGroup_sufficient_on (Ψs := Set.univ) (𝒴s := Set.univ) isOpen_univ hsym'
    (fun γ u _ ↦ hfU_pos γ u) (fun γ u _ ↦ hfU_diff γ u)
    (fun ψ _ u _ ↦ hg₁_diff ψ u) (fun ψ _ u _ ↦ hg₀_diff ψ u)
    (fun ψ _ u _ ↦ hJ₁_diff ψ u) (fun ψ _ u _ ↦ hJ₀_diff ψ u)
    (fun ψ _ u₁ _ u₀ _ ↦ ha ψ u₁ u₀) (fun ψ _ u₁ _ u₀ _ ↦ hc ψ u₁ u₀)
  rw [isAntisymmetricScore_iff]
  intro ψ γ u₁ u₀
  exact hmain ψ trivial γ u₁ trivial u₀ trivial

private lemma eq_zero_of_forall_dual_eq_zero {x : 𝒴}
    (h : ∀ ℓ : 𝒴 →L[ℝ] ℝ, ℓ x = 0) : x = 0 := by
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector'' (𝕜 := ℝ) x
  exact norm_eq_zero.mp (hℓ.symm.trans (h ℓ))

omit [Group G] [MulAction G 𝒴] [MulAction G Γ] in
/-- Universal covector characterization of score antisymmetry (`propGroup`): requiring
antisymmetry of `b u₁ (α₁ u₁) + b u₀ (α₀ u₀) + c u₁ u₀` across all baseline score covector
fields `b : 𝒴 → (𝒴 →L[ℝ] ℝ)` is equivalent to antisymmetry of `a(u₁, u₀) = α₁ u₁ + α₀ u₀`
and `c`. -/
theorem propGroup_iff_universal_covector
    (α₁ α₀ : 𝒴 → 𝒴) (c : 𝒴 → 𝒴 → ℝ) :
    (∀ (b : 𝒴 → (𝒴 →L[ℝ] ℝ)) (u₁ u₀ : 𝒴),
      b u₁ (α₁ u₁) + b u₀ (α₀ u₀) + c u₁ u₀ =
        -(b u₀ (α₁ u₀) + b u₁ (α₀ u₁) + c u₀ u₁)) ↔
      (∀ u₁ u₀, α₁ u₁ + α₀ u₀ = -(α₁ u₀ + α₀ u₁)) ∧
      (∀ u₁ u₀, c u₁ u₀ = -c u₀ u₁) := by
  constructor
  · intro h
    have hc : ∀ u₁ u₀, c u₁ u₀ = -c u₀ u₁ := by
      intro u₁ u₀
      simpa using h (fun _ ↦ 0) u₁ u₀
    refine ⟨?_, hc⟩
    have hdiag : ∀ u, α₁ u + α₀ u = 0 := by
      intro u
      apply eq_zero_of_forall_dual_eq_zero
      intro ℓ
      have hℓ := h (fun _ ↦ ℓ) u u
      have hcuu : c u u = 0 := by linarith [hc u u]
      simp only [hcuu, add_zero, ← map_add] at hℓ
      linarith
    intro u₁ u₀
    have h1 := add_eq_zero_iff_eq_neg.mp (hdiag u₁)
    have h0 := add_eq_zero_iff_eq_neg.mp (hdiag u₀)
    rw [h1, h0]
    abel
  · rintro ⟨ha, hc⟩ b u₁ u₀
    have ha' : ∀ u, α₁ u + α₀ u = 0 := by
      intro u
      exact eq_zero_of_eq_neg_real_space (ha u u)
    have h1 : α₀ u₁ = -α₁ u₁ := eq_neg_of_add_eq_zero_right (ha' u₁)
    have h0 : α₀ u₀ = -α₁ u₀ := eq_neg_of_add_eq_zero_right (ha' u₀)
    rw [h1, h0, hc u₁ u₀]
    simp only [map_neg]
    ring

omit [MulAction G Γ] in
/-- Universal positive smooth density characterization of score antisymmetry (`propGroup`): for a
transformation model on `Γ = G` with positive Jacobian character `J : G →* ℝˣ`,
`IsAntisymmetricScore` holds for all smooth positive baseline densities `φ : 𝒴 → ℝ` iff
`groupSymmA` (and `groupSymmC`) are antisymmetric. -/
theorem propGroup_iff_universal
    (g : ℝ → G) (J : G →* ℝˣ) (hJ_pos : ∀ h : G, 0 < (J h : ℝ))
    (hsmul_diff : ∀ h : G, Differentiable ℝ (fun u : 𝒴 ↦ h • u))
    (hg₁_diff : ∀ ψ (u : 𝒴), DifferentiableAt ℝ (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u)) ψ)
    (hg₀_diff : ∀ ψ (u : 𝒴), DifferentiableAt ℝ (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u)) ψ)
    (hJ₁_diff : ∀ ψ : ℝ, DifferentiableAt ℝ (fun ψ' ↦ (J (g ψ')⁻¹ : ℝ)) ψ)
    (hJ₀_diff : ∀ ψ : ℝ, DifferentiableAt ℝ (fun ψ' ↦ (J (g ψ') : ℝ)) ψ) :
    (∀ (φ : 𝒴 → ℝ), (∀ u, 0 < φ u) → ContDiff ℝ ⊤ φ →
      IsAntisymmetricScore g
        (logLikDeriv g
          (fun γ u ↦ φ (γ⁻¹ • u) * (J γ⁻¹ : ℝ))
          (fun γ u ↦ φ (γ⁻¹ • u) * (J γ⁻¹ : ℝ)))) ↔
      (∀ ψ (u₁ u₀ : 𝒴), groupSymmA g ψ u₁ u₀ = -groupSymmA g ψ u₀ u₁) ∧
      (∀ ψ (u₁ u₀ : 𝒴),
        groupSymmC g (fun ψ' _ ↦ (J (g ψ')⁻¹ : ℝ)) (fun ψ' _ ↦ (J (g ψ') : ℝ)) ψ u₁ u₀ =
          -groupSymmC g (fun ψ' _ ↦ (J (g ψ')⁻¹ : ℝ)) (fun ψ' _ ↦ (J (g ψ') : ℝ)) ψ u₀ u₁) := by
  let J₁ : ℝ → 𝒴 → ℝ := fun ψ _ ↦ (J (g ψ)⁻¹ : ℝ)
  let J₀ : ℝ → 𝒴 → ℝ := fun ψ _ ↦ (J (g ψ) : ℝ)
  have hsym_of : ∀ φ : 𝒴 → ℝ, IsPsiSymmetricParam g
      (fun γ u ↦ φ (γ⁻¹ • u) * (J γ⁻¹ : ℝ))
      (fun γ u ↦ φ (γ⁻¹ • u) * (J γ⁻¹ : ℝ))
      (fun γ u ↦ φ (γ⁻¹ • u) * (J γ⁻¹ : ℝ)) J₁ J₀ := by
    intro φ
    rw [isPsiSymmetricParam_iff]
    refine ⟨fun ψ _ ↦ hJ_pos _, fun ψ _ ↦ hJ_pos _, ?_, ?_, ?_⟩
    · intro ψ _ _
      simp only [J₁, J₀, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    · intro ψ γ y₁
      simp only [J₁, smul_eq_mul, mul_inv_rev, mul_smul, map_mul, Units.val_mul]
      ring
    · intro ψ γ y₀
      simp only [J₀, smul_eq_mul, mul_inv_rev, inv_inv, mul_smul, map_mul, Units.val_mul]
      ring
  have hsym_univ : IsPsiSymmetricParam (fun x : (Set.univ : Set ℝ) ↦ g x.1)
      (fun γ _ ↦ (J γ⁻¹ : ℝ)) (fun γ _ ↦ (J γ⁻¹ : ℝ)) (fun γ _ ↦ (J γ⁻¹ : ℝ))
      (fun x ↦ J₁ x.1) (fun x ↦ J₀ x.1) := by
    have h1 := (isPsiSymmetricParam_iff _ _ _ _ _ _).mp (hsym_of (fun _ ↦ 1))
    rw [isPsiSymmetricParam_iff]
    refine ⟨fun x y₁ ↦ h1.1 x.1 y₁, fun x y₀ ↦ h1.2.1 x.1 y₀,
      fun x y₁ y₀ ↦ h1.2.2.1 x.1 y₁ y₀, ?_, ?_⟩
    · intro x γ y₁
      simpa using h1.2.2.2.1 x.1 γ y₁
    · intro x γ y₀
      simpa using h1.2.2.2.2 x.1 γ y₀
  have hc : ∀ ψ (u₁ u₀ : 𝒴), groupSymmC g J₁ J₀ ψ u₁ u₀ = -groupSymmC g J₁ J₀ ψ u₀ u₁ := by
    intro ψ u₁ u₀
    have hc0 : groupSymmC g J₁ J₀ ψ u₁ u₀ = 0 :=
      groupSymmC_eq_zero_of_isPsiSymmetricParam Filter.univ_mem
        hsym_univ (hJ₁_diff ψ) (hJ₀_diff ψ)
    have hc0' : groupSymmC g J₁ J₀ ψ u₀ u₁ = 0 :=
      groupSymmC_eq_zero_of_isPsiSymmetricParam Filter.univ_mem
        hsym_univ (hJ₁_diff ψ) (hJ₀_diff ψ)
    rw [hc0, hc0', neg_zero]
  constructor
  · intro h
    refine ⟨?_, hc⟩
    have hdiag : ∀ ψ (u : 𝒴), alpha₁ g ψ u + alpha₀ g ψ u = 0 := by
      intro ψ u
      apply eq_zero_of_forall_dual_eq_zero
      intro ℓ
      let φ : 𝒴 → ℝ := fun x ↦ Real.exp (ℓ x)
      have hφ_pos : ∀ x, 0 < φ x := fun x ↦ Real.exp_pos (ℓ x)
      have hφ_cd : ContDiff ℝ ⊤ φ := Real.contDiff_exp.comp ℓ.contDiff
      let f : G → 𝒴 → ℝ := fun γ x ↦ φ (γ⁻¹ • x) * (J γ⁻¹ : ℝ)
      have hf1 : f (1 : G) = φ := by
        ext x
        simp [f]
      have hf1_pos : ∀ x, 0 < f (1 : G) x := by
        intro x
        rw [hf1]
        exact hφ_pos x
      have hf1_diff : ∀ x, DifferentiableAt ℝ (f (1 : G)) x := by
        intro x
        rw [hf1]
        exact (hφ_cd.differentiable (by simp)).differentiableAt
      have hsc : scoreCovector f (1 : G) u = ℓ := by
        ext v
        rw [scoreCovector_def, hf1]
        have hfd : HasFDerivAt φ (φ u • ℓ) u := by
          have h1 : HasDerivAt Real.exp (Real.exp (ℓ u)) (ℓ u) := Real.hasDerivAt_exp (ℓ u)
          have h2 : HasFDerivAt ℓ ℓ u := ℓ.hasFDerivAt
          convert h1.comp_hasFDerivAt u h2 using 1
          rfl
        rw [hfd.fderiv]
        simp only [smul_apply, smul_eq_mul]
        have hne : φ u ≠ 0 := (hφ_pos u).ne'
        field_simp
      have hanti := (isAntisymmetricScore_iff _ _).mp (h φ hφ_pos hφ_cd) ψ (1 : G) u u
      have hsf := (isPsiSymmetricParam_iff _ _ _ _ _ _).mp (hsym_of φ)
      have hval := logLikDeriv_eq_scoreCovector_add_groupSymmC Filter.univ_mem
        (f₁ := f) (f₀ := f) (fU := f)
        (fun ψ' _ ↦ hsf.2.2.2.1 ψ' 1 (g ψ • u))
        (fun ψ' _ ↦ hsf.2.2.2.2 ψ' 1 ((g ψ)⁻¹ • u))
        (hsf.1 ψ (g ψ • u))
        (hsf.2.1 ψ ((g ψ)⁻¹ • u))
        (hsf.2.2.1 ψ (g ψ • u) ((g ψ)⁻¹ • u))
        (hf1_pos u) (hf1_pos u) (hf1_diff u) (hf1_diff u)
        (hg₁_diff ψ u) (hg₀_diff ψ u) (hJ₁_diff ψ) (hJ₀_diff ψ)
      have hval' : logLikDeriv g f f ψ 1 (g ψ • u) ((g ψ)⁻¹ • u) =
          ℓ (alpha₁ g ψ u) + ℓ (alpha₀ g ψ u) + groupSymmC g J₁ J₀ ψ u u := by
        rw [hval, hsc]
      have hc0 : groupSymmC g J₁ J₀ ψ u u = 0 := by linarith [hc ψ u u]
      rw [hval', hc0, add_zero] at hanti
      rw [← map_add] at hanti
      linarith
    intro ψ u₁ u₀
    have h1 := add_eq_zero_iff_eq_neg.mp (hdiag ψ u₁)
    have h0 := add_eq_zero_iff_eq_neg.mp (hdiag ψ u₀)
    rw [groupSymmA_def, groupSymmA_def, h1, h0]
    abel
  · rintro ⟨ha, _⟩ φ hφ_pos hφ_cd
    let f : G → 𝒴 → ℝ := fun γ x ↦ φ (γ⁻¹ • x) * (J γ⁻¹ : ℝ)
    refine propGroup_sufficient (hsym_of φ)
      (fun γ u ↦ mul_pos (hφ_pos _) (hJ_pos _))
      (fun γ u ↦ (((hφ_cd.differentiable (by simp)).differentiableAt.comp u
        (hsmul_diff γ⁻¹ u)).mul_const _))
      hg₁_diff hg₀_diff (fun ψ _ ↦ hJ₁_diff ψ) (fun ψ _ ↦ hJ₀_diff ψ) ha hc

end PropositionGroup

section PropositionGroupOneDim

/-- The 1D baseline score `b(u; γ) = f_U'(u; γ) / f_U(u; γ)`. -/
noncomputable def scoreDeriv1D {Γ : Type*} (fU : Γ → ℝ → ℝ) (γ : Γ) (u : ℝ) : ℝ :=
  deriv (fU γ) u / fU γ u

/-- Definition lemma for `scoreDeriv1D`. -/
theorem scoreDeriv1D_def {Γ : Type*} (fU : Γ → ℝ → ℝ) (γ : Γ) (u : ℝ) :
    scoreDeriv1D fU γ u = deriv (fU γ) u / fU γ u := by rfl

private lemma scoreCovector_real_apply {Γ : Type*} (fU : Γ → ℝ → ℝ) (γ : Γ) (u v : ℝ) :
    scoreCovector fU γ u v = scoreDeriv1D fU γ u * v := by
  rw [scoreCovector_def, scoreDeriv1D_def, smul_apply, smul_eq_mul, fderiv_eq_smul_deriv,
    smul_eq_mul]
  ring

variable {G Γ : Type*} [Group G] [MulAction G ℝ] [MulAction G Γ]

/-- One-dimensional characterization of score antisymmetry (`propGroup`, everywhere nonvanishing
baseline score): on `𝒴 = ℝ`, if `c` is antisymmetric and `b(u; γ) ≠ 0` for all `u`, then
antisymmetry of the log-likelihood score at `(ψ, γ)` holds iff `a(ψ, u₁, u₀) = -a(ψ, u₀, u₁)`
for all `u₁, u₀`. -/
theorem propGroup_iff_oneDim
    {g : ℝ → G} {f₁ f₀ fU : Γ → ℝ → ℝ} {J₁ J₀ : ℝ → ℝ → ℝ}
    {Ψs : Set ℝ} {ψ : ℝ} {γ : Γ}
    (hΨ : Ψs ∈ nhds ψ)
    (hsym : IsPsiSymmetricParam (fun x : Ψs ↦ g x.1) f₁ f₀ fU
      (fun x : Ψs ↦ J₁ x.1) (fun x : Ψs ↦ J₀ x.1))
    (hfU_pos : ∀ u : ℝ, 0 < fU γ u)
    (hfU_diff : ∀ u : ℝ, DifferentiableAt ℝ (fU γ) u)
    (hg₁_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u)) ψ)
    (hg₀_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u)) ψ)
    (hJ₁_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ J₁ ψ' (g ψ • u)) ψ)
    (hJ₀_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u)) ψ)
    (hc : ∀ u₁ u₀ : ℝ, groupSymmC g J₁ J₀ ψ u₁ u₀ = -groupSymmC g J₁ J₀ ψ u₀ u₁)
    (hb : ∀ u : ℝ, scoreDeriv1D fU γ u ≠ 0) :
    (∀ u₁ u₀ : ℝ, logLikDeriv g f₁ f₀ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
      -logLikDeriv g f₁ f₀ ψ γ (g ψ • u₀) ((g ψ)⁻¹ • u₁)) ↔
      ∀ u₁ u₀ : ℝ, groupSymmA g ψ u₁ u₀ = -groupSymmA g ψ u₀ u₁ := by
  rw [isPsiSymmetricParam_iff] at hsym
  have hformula : ∀ u₁ u₀ : ℝ, logLikDeriv g f₁ f₀ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
      scoreDeriv1D fU γ u₁ * alpha₁ g ψ u₁ +
      scoreDeriv1D fU γ u₀ * alpha₀ g ψ u₀ +
      groupSymmC g J₁ J₀ ψ u₁ u₀ := by
    intro u₁ u₀
    rw [logLikDeriv_eq_scoreCovector_add_groupSymmC hΨ
      (fun ψ' hψ' ↦ hsym.2.2.2.1 ⟨ψ', hψ'⟩ γ (g ψ • u₁))
      (fun ψ' hψ' ↦ hsym.2.2.2.2 ⟨ψ', hψ'⟩ γ ((g ψ)⁻¹ • u₀))
      (hsym.1 ⟨ψ, mem_of_mem_nhds hΨ⟩ (g ψ • u₁))
      (hsym.2.1 ⟨ψ, mem_of_mem_nhds hΨ⟩ ((g ψ)⁻¹ • u₀))
      (hsym.2.2.1 ⟨ψ, mem_of_mem_nhds hΨ⟩ (g ψ • u₁) ((g ψ)⁻¹ • u₀))
      (hfU_pos u₁) (hfU_pos u₀) (hfU_diff u₁) (hfU_diff u₀)
      (hg₁_diff u₁) (hg₀_diff u₀) (hJ₁_diff u₁) (hJ₀_diff u₀),
      scoreCovector_real_apply, scoreCovector_real_apply]
  constructor
  · intro hanti
    have hdiag : ∀ u : ℝ, alpha₁ g ψ u + alpha₀ g ψ u = 0 := by
      intro u
      have hu := hanti u u
      rw [hformula u u] at hu
      have hc0 : groupSymmC g J₁ J₀ ψ u u = 0 := by linarith [hc u u]
      rw [hc0, add_zero] at hu
      have hmul : 2 * scoreDeriv1D fU γ u * (alpha₁ g ψ u + alpha₀ g ψ u) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h2b | ha0
      · exfalso
        exact hb u ((mul_eq_zero.mp h2b).resolve_left two_ne_zero)
      · exact ha0
    intro u₁ u₀
    have h1 := add_eq_zero_iff_eq_neg.mp (hdiag u₁)
    have h0 := add_eq_zero_iff_eq_neg.mp (hdiag u₀)
    rw [groupSymmA_def, groupSymmA_def, h1, h0]
    ring
  · intro ha u₁ u₀
    have hdiag : ∀ u : ℝ, alpha₁ g ψ u + alpha₀ g ψ u = 0 := fun u ↦ by
      have hself := ha u u
      rw [groupSymmA_def] at hself
      linarith
    have h1 := eq_neg_of_add_eq_zero_right (hdiag u₁)
    have h0 := eq_neg_of_add_eq_zero_right (hdiag u₀)
    rw [hformula u₁ u₀, hformula u₀ u₁, h1, h0, hc u₁ u₀]
    ring

/-- One-dimensional characterization of score antisymmetry (`propGroup`, dense nonvanishing
baseline score): if `b(u; γ) ≠ 0` on a dense set and `α₁, α₀` are continuous at fixed `ψ`, then
antisymmetry of the log-likelihood score holds iff `a(ψ, u₁, u₀) = -a(ψ, u₀, u₁)`. -/
theorem propGroup_iff_oneDim_dense
    {g : ℝ → G} {f₁ f₀ fU : Γ → ℝ → ℝ} {J₁ J₀ : ℝ → ℝ → ℝ}
    {Ψs : Set ℝ} {ψ : ℝ} {γ : Γ}
    (hΨ : Ψs ∈ nhds ψ)
    (hsym : IsPsiSymmetricParam (fun x : Ψs ↦ g x.1) f₁ f₀ fU
      (fun x : Ψs ↦ J₁ x.1) (fun x : Ψs ↦ J₀ x.1))
    (hfU_pos : ∀ u : ℝ, 0 < fU γ u)
    (hfU_diff : ∀ u : ℝ, DifferentiableAt ℝ (fU γ) u)
    (hg₁_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ (g ψ')⁻¹ • (g ψ • u)) ψ)
    (hg₀_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ g ψ' • ((g ψ)⁻¹ • u)) ψ)
    (hJ₁_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ J₁ ψ' (g ψ • u)) ψ)
    (hJ₀_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun ψ' ↦ J₀ ψ' ((g ψ)⁻¹ • u)) ψ)
    (hα₁_cont : Continuous (alpha₁ g ψ : ℝ → ℝ))
    (hα₀_cont : Continuous (alpha₀ g ψ : ℝ → ℝ))
    (hc : ∀ u₁ u₀ : ℝ, groupSymmC g J₁ J₀ ψ u₁ u₀ = -groupSymmC g J₁ J₀ ψ u₀ u₁)
    (hb : Dense {u : ℝ | scoreDeriv1D fU γ u ≠ 0}) :
    (∀ u₁ u₀ : ℝ, logLikDeriv g f₁ f₀ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
      -logLikDeriv g f₁ f₀ ψ γ (g ψ • u₀) ((g ψ)⁻¹ • u₁)) ↔
      ∀ u₁ u₀ : ℝ, groupSymmA g ψ u₁ u₀ = -groupSymmA g ψ u₀ u₁ := by
  rw [isPsiSymmetricParam_iff] at hsym
  have hformula : ∀ u₁ u₀ : ℝ, logLikDeriv g f₁ f₀ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
      scoreDeriv1D fU γ u₁ * alpha₁ g ψ u₁ +
      scoreDeriv1D fU γ u₀ * alpha₀ g ψ u₀ +
      groupSymmC g J₁ J₀ ψ u₁ u₀ := by
    intro u₁ u₀
    rw [logLikDeriv_eq_scoreCovector_add_groupSymmC hΨ
      (fun ψ' hψ' ↦ hsym.2.2.2.1 ⟨ψ', hψ'⟩ γ (g ψ • u₁))
      (fun ψ' hψ' ↦ hsym.2.2.2.2 ⟨ψ', hψ'⟩ γ ((g ψ)⁻¹ • u₀))
      (hsym.1 ⟨ψ, mem_of_mem_nhds hΨ⟩ (g ψ • u₁))
      (hsym.2.1 ⟨ψ, mem_of_mem_nhds hΨ⟩ ((g ψ)⁻¹ • u₀))
      (hsym.2.2.1 ⟨ψ, mem_of_mem_nhds hΨ⟩ (g ψ • u₁) ((g ψ)⁻¹ • u₀))
      (hfU_pos u₁) (hfU_pos u₀) (hfU_diff u₁) (hfU_diff u₀)
      (hg₁_diff u₁) (hg₀_diff u₀) (hJ₁_diff u₁) (hJ₀_diff u₀),
      scoreCovector_real_apply, scoreCovector_real_apply]
  constructor
  · intro hanti
    have hdiag_on : Set.EqOn (fun u ↦ alpha₁ g ψ u + alpha₀ g ψ u) (fun _ ↦ 0)
        {u : ℝ | scoreDeriv1D fU γ u ≠ 0} := by
      intro u hu
      have hu' := hanti u u
      rw [hformula u u] at hu'
      have hc0 : groupSymmC g J₁ J₀ ψ u u = 0 := by linarith [hc u u]
      rw [hc0, add_zero] at hu'
      have hmul : 2 * scoreDeriv1D fU γ u * (alpha₁ g ψ u + alpha₀ g ψ u) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h2b | ha0
      · exfalso
        exact hu ((mul_eq_zero.mp h2b).resolve_left two_ne_zero)
      · exact ha0
    have hdiag_eq : (fun u : ℝ ↦ alpha₁ g ψ u + alpha₀ g ψ u) = fun _ ↦ 0 :=
      (hα₁_cont.add hα₀_cont).ext_on hb continuous_const hdiag_on
    intro u₁ u₀
    have h1 := add_eq_zero_iff_eq_neg.mp (congrFun hdiag_eq u₁)
    have h0 := add_eq_zero_iff_eq_neg.mp (congrFun hdiag_eq u₀)
    rw [groupSymmA_def, groupSymmA_def, h1, h0]
    ring
  · intro ha u₁ u₀
    have hdiag : ∀ u : ℝ, alpha₁ g ψ u + alpha₀ g ψ u = 0 := fun u ↦ by
      have hself := ha u u
      rw [groupSymmA_def] at hself
      linarith
    have h1 := eq_neg_of_add_eq_zero_right (hdiag u₁)
    have h0 := eq_neg_of_add_eq_zero_right (hdiag u₀)
    rw [hformula u₁ u₀, hformula u₀ u₁, h1, h0, hc u₁ u₀]
    ring

end PropositionGroupOneDim

end

end Papers.arxiv_2402_05708
