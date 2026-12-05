module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11116.Defs

/-!
# Noncanonical Lie–Poisson Bracket and Integration by Parts

This module formalizes the noncanonical Lie–Poisson bracket structure in Section 2.2
(`\label{ssec:SIPbkt}`, lines 484–516) of `arXiv:2402.11116v1` under standard Lean
axioms:

1. **Noncanonical Lie–Poisson bracket**: `geBracketDensity`, `geBracketFromDerivs`, and
   `gePoissonBracket` for multi-component fluid observables on `PhaseSpace`, with skew-symmetry,
   congruence under `HasVariationalDerivOn`, bilinearity, and Leibniz derivation rules.
2. **Semidirect-product Lie bracket and Hamiltonian vector field**: `lieTestBracket`, the exact
   Kirillov–Kostant–Souriau pairing identity `geBracketFromDerivs_eq_neg_l2Pairing`, the
   integration-by-parts operator `geHamiltonianField`, weak test-variation integration by parts
   `geBracketFromDerivs_eq_l2Pairing`, and Gauss–Green smooth-boundary integration by parts
   `geBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain`.

## Main declarations

- `Papers.arxiv_2402_11116.geBracketDensity`, `Papers.arxiv_2402_11116.geBracketFromDerivs`,
  `Papers.arxiv_2402_11116.gePoissonBracket`, `Papers.arxiv_2402_11116.geHamiltonianField`
- `Papers.arxiv_2402_11116.lieTestBracket`,
  `Papers.arxiv_2402_11116.geBracketFromDerivs_eq_neg_l2Pairing`,
  `Papers.arxiv_2402_11116.geBracketFromDerivs_eq_l2Pairing`,
  `Papers.arxiv_2402_11116.geBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:SIPbkt}`
  (lines 484–516): `\label{PB1}`, Leibniz rules, and integration by parts.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### 1. Differential and Pairing Helpers, Noncanonical Lie–Poisson Bracket, and Leibniz Rules -/

/-- Local congruence of Euclidean gradients under filter eventual equality at `x`. -/
theorem gradient_congr_eventuallyEq {f₁ f₂ : Space3 → ℝ} {x : Space3}
    (h : f₁ =ᶠ[𝓝 x] f₂) : ∇ f₁ x = ∇ f₂ x := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradient_left, inner_gradient_left, h.fderiv_eq]

/-- Local congruence of Euclidean vector-field divergence under filter eventual equality at `x`. -/
theorem divVec_congr_eventuallyEq3 {F₁ F₂ : Space3 → Space3} {x : Space3}
    (h : F₁ =ᶠ[𝓝 x] F₂) : TauCeti.PDE.divVec F₁ x = TauCeti.PDE.divVec F₂ x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ), h.fderiv_eq]

private lemma divVec_zero_apply (x : Space3) :
    TauCeti.PDE.divVec (0 : Space3 → Space3) x = 0 := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp

/-- Symmetry of the spatial `L²(Ω)` pairing on `PhaseSpace`. -/
theorem l2Pairing_comm (Ω : Set Space3) (ξ η : PhaseSpace) :
    l2Pairing Ω ξ η = l2Pairing Ω η ξ := by
  rw [l2Pairing_def, l2Pairing_def]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x)
    (funext fun x ↦ by rw [real_inner_comm]; ring)

/-- Right additivity of `l2Pairing Ω ξ` on compactly supported smooth test variations when `ξ` is
continuous on open `Ω`. -/
theorem l2Pairing_add_right {Ω : Set Space3} (hΩ : IsOpen Ω) {ξ δ₁ δ₂ : PhaseSpace}
    (hξ : ContinuousPhaseFieldOn Ω ξ) (h₁ : IsTestVariation Ω δ₁) (h₂ : IsTestVariation Ω δ₂) :
    l2Pairing Ω ξ (δ₁ + δ₂) = l2Pairing Ω ξ δ₁ + l2Pairing Ω ξ δ₂ := by
  rw [l2Pairing_def, l2Pairing_def, l2Pairing_def,
    ← integral_add (integrableOn_l2Pairing_integrand hΩ hξ h₁)
      (integrableOn_l2Pairing_integrand hΩ hξ h₂)]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right]; ring

/-- Right scalar homogeneity of `l2Pairing Ω`. -/
theorem l2Pairing_smul_right (Ω : Set Space3) (c : ℝ) (ξ δψ : PhaseSpace) :
    l2Pairing Ω ξ (c • δψ) = c * l2Pairing Ω ξ δψ := by
  rw [l2Pairing_comm, l2Pairing_smul_left, l2Pairing_comm]

/-- Pointwise integrand density of the Gibbs–Euler noncanonical Lie–Poisson bracket. -/
def geBracketDensity (ψ ξF ξG : PhaseSpace) (x : Space3) : ℝ :=
  -(⟪ψ.1 x, fderiv ℝ ξG.1 x (ξF.1 x) - fderiv ℝ ξF.1 x (ξG.1 x)⟫ +
    ψ.2.1 x * (⟪ξF.1 x, ∇ ξG.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.1 x⟫) +
    ψ.2.2.2 x * (⟪ξF.1 x, ∇ ξG.2.2.2 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.2 x⟫) +
    ψ.2.2.1 x * (⟪ξF.1 x, ∇ ξG.2.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.1 x⟫))

theorem geBracketDensity_def (ψ ξF ξG : PhaseSpace) (x : Space3) :
    geBracketDensity ψ ξF ξG x =
      -(⟪ψ.1 x, fderiv ℝ ξG.1 x (ξF.1 x) - fderiv ℝ ξF.1 x (ξG.1 x)⟫ +
        ψ.2.1 x * (⟪ξF.1 x, ∇ ξG.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.1 x⟫) +
        ψ.2.2.2 x * (⟪ξF.1 x, ∇ ξG.2.2.2 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.2 x⟫) +
        ψ.2.2.1 x * (⟪ξF.1 x, ∇ ξG.2.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.1 x⟫)) := by
  rfl

theorem geBracketDensity_apply (ψ ξF ξG : PhaseSpace) (x : Space3) :
    geBracketDensity ψ ξF ξG x =
      -(⟪ψ.1 x, fderiv ℝ ξG.1 x (ξF.1 x) - fderiv ℝ ξF.1 x (ξG.1 x)⟫ +
        ψ.2.1 x * (⟪ξF.1 x, ∇ ξG.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.1 x⟫) +
        ψ.2.2.2 x * (⟪ξF.1 x, ∇ ξG.2.2.2 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.2 x⟫) +
        ψ.2.2.1 x * (⟪ξF.1 x, ∇ ξG.2.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.1 x⟫)) := by
  rfl

/-- Pointwise skew-symmetry of `geBracketDensity`. -/
theorem geBracketDensity_skew (ψ ξF ξG : PhaseSpace) (x : Space3) :
    geBracketDensity ψ ξF ξG x = -geBracketDensity ψ ξG ξF x := by
  simp only [geBracketDensity_apply, inner_sub_right]; ring

@[simp, grind =]
theorem geBracketDensity_self (ψ ξF : PhaseSpace) (x : Space3) :
    geBracketDensity ψ ξF ξF x = 0 := by simp [geBracketDensity_apply]

/-- Gibbs–Euler Lie–Poisson bracket evaluated directly from variational derivative fields `ξF`
and `ξG` on `Ω`. -/
def geBracketFromDerivs (Ω : Set Space3) (ψ ξF ξG : PhaseSpace) : ℝ :=
  ∫ x in Ω, geBracketDensity ψ ξF ξG x

theorem geBracketFromDerivs_def (Ω : Set Space3) (ψ ξF ξG : PhaseSpace) :
    geBracketFromDerivs Ω ψ ξF ξG = ∫ x in Ω, geBracketDensity ψ ξF ξG x := by
  rfl

/-- Skew-symmetry of `geBracketFromDerivs`. -/
theorem geBracketFromDerivs_skew (Ω : Set Space3) (ψ ξF ξG : PhaseSpace) :
    geBracketFromDerivs Ω ψ ξF ξG = -geBracketFromDerivs Ω ψ ξG ξF := by
  rw [geBracketFromDerivs_def, geBracketFromDerivs_def, ← integral_neg]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x)
    (funext fun x ↦ geBracketDensity_skew ψ ξF ξG x)

@[simp, grind =]
theorem geBracketFromDerivs_self (Ω : Set Space3) (ψ ξF : PhaseSpace) :
    geBracketFromDerivs Ω ψ ξF ξF = 0 := by simp [geBracketFromDerivs_def]

/-- Congruence of `geBracketFromDerivs` on an open domain `Ω` when derivative fields agree on
`Ω`. -/
theorem geBracketFromDerivs_congr_on {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ ξF₁ ξF₂ ξG₁ ξG₂ : PhaseSpace}
    (hF : ∀ x ∈ Ω, ξF₁.1 x = ξF₂.1 x ∧ ξF₁.2.1 x = ξF₂.2.1 x ∧
      ξF₁.2.2.1 x = ξF₂.2.2.1 x ∧ ξF₁.2.2.2 x = ξF₂.2.2.2 x)
    (hG : ∀ x ∈ Ω, ξG₁.1 x = ξG₂.1 x ∧ ξG₁.2.1 x = ξG₂.2.1 x ∧
      ξG₁.2.2.1 x = ξG₂.2.2.1 x ∧ ξG₁.2.2.2 x = ξG₂.2.2.2 x) :
    geBracketFromDerivs Ω ψ ξF₁ ξG₁ = geBracketFromDerivs Ω ψ ξF₂ ξG₂ := by
  rw [geBracketFromDerivs_def, geBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hU := hΩ.mem_nhds hx
  have hf1 : ξF₁.1 =ᶠ[𝓝 x] ξF₂.1 := eventually_of_mem hU fun y hy ↦ (hF y hy).1
  have hf2 : ξF₁.2.1 =ᶠ[𝓝 x] ξF₂.2.1 := eventually_of_mem hU fun y hy ↦ (hF y hy).2.1
  have hf3 : ξF₁.2.2.1 =ᶠ[𝓝 x] ξF₂.2.2.1 := eventually_of_mem hU fun y hy ↦ (hF y hy).2.2.1
  have hf4 : ξF₁.2.2.2 =ᶠ[𝓝 x] ξF₂.2.2.2 := eventually_of_mem hU fun y hy ↦ (hF y hy).2.2.2
  have hg1 : ξG₁.1 =ᶠ[𝓝 x] ξG₂.1 := eventually_of_mem hU fun y hy ↦ (hG y hy).1
  have hg2 : ξG₁.2.1 =ᶠ[𝓝 x] ξG₂.2.1 := eventually_of_mem hU fun y hy ↦ (hG y hy).2.1
  have hg3 : ξG₁.2.2.1 =ᶠ[𝓝 x] ξG₂.2.2.1 := eventually_of_mem hU fun y hy ↦ (hG y hy).2.2.1
  have hg4 : ξG₁.2.2.2 =ᶠ[𝓝 x] ξG₂.2.2.2 := eventually_of_mem hU fun y hy ↦ (hG y hy).2.2.2
  simp only [geBracketDensity_apply, (hF x hx).1, (hG x hx).1, hf1.fderiv_eq, hg1.fderiv_eq,
    gradient_congr_eventuallyEq hf2, gradient_congr_eventuallyEq hg2,
    gradient_congr_eventuallyEq hf3, gradient_congr_eventuallyEq hg3,
    gradient_congr_eventuallyEq hf4, gradient_congr_eventuallyEq hg4]

/-- Noncanonical Lie–Poisson bracket `{F, G}` of two fluid observables `F, G : PhaseSpace → ℝ` on
`Ω ⊆ Space3`. -/
def gePoissonBracket (Ω : Set Space3) (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) : ℝ :=
  geBracketFromDerivs Ω ψ (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ)

theorem gePoissonBracket_def (Ω : Set Space3) (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gePoissonBracket Ω F G ψ =
      geBracketFromDerivs Ω ψ (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ) := by
  rfl

/-- Antisymmetry `{F, G} = -{G, F}` of the Gibbs–Euler Poisson bracket. -/
theorem gePoissonBracket_skew (Ω : Set Space3) (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gePoissonBracket Ω F G ψ = -gePoissonBracket Ω G F ψ :=
  geBracketFromDerivs_skew Ω ψ _ _

@[simp, grind =]
theorem gePoissonBracket_self (Ω : Set Space3) (F : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gePoissonBracket Ω F F ψ = 0 :=
  geBracketFromDerivs_self Ω ψ _

/-- On an open domain `Ω`, `gePoissonBracket Ω F G ψ` agrees with `geBracketFromDerivs Ω ψ ξF ξG`
for any genuine variational derivatives `ξF` of `F` and `ξG` of `G` at `ψ`. -/
theorem gePoissonBracket_eq_of_hasVariationalDerivOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F G : PhaseSpace → ℝ} {ψ ξF ξG : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hG : HasVariationalDerivOn Ω G ψ ξG) :
    gePoissonBracket Ω F G ψ = geBracketFromDerivs Ω ψ ξF ξG :=
  geBracketFromDerivs_congr_on hΩ (hF.variationalDeriv_eq_on hΩ) (hG.variationalDeriv_eq_on hΩ)

/-- Scalar homogeneity `∇(c • f)(x) = c • ∇f(x)` of the Euclidean gradient. -/
theorem gradient_const_smul (c : ℝ) (f : Space3 → ℝ) (x : Space3) :
    ∇ (c • f) x = c • ∇ f x := by
  have hfd : fderiv ℝ (c • f) x = c • fderiv ℝ f x := by
    by_cases hc : c = 0
    · subst hc; simp
    · by_cases hf : DifferentiableAt ℝ f x
      · exact (hf.hasFDerivAt.const_smul c).fderiv
      · have hcf : ¬ DifferentiableAt ℝ (c • f) x := fun h ↦
          hf (by simpa [inv_smul_smul₀ hc] using h.const_smul c⁻¹)
        rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
          smul_zero]
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, hfd, smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]

/-- Additivity `∇(f + g)(x) = ∇f(x) + ∇g(x)` of the Euclidean gradient for differentiable scalar
fields at `x`. -/
theorem gradient_add_of_diff {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (f + g) x = ∇ f x + ∇ g x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply,
    inner_add_left, inner_gradient_left, inner_gradient_left]

/-- Pointwise differentiability of all four components of a `C¹` fluid field on an open domain
`Ω`. -/
theorem smoothPhaseFieldOn_one_differentiableAt {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ξ : PhaseSpace} (hξ : SmoothPhaseFieldOn 1 Ω ξ) {x : Space3} (hx : x ∈ Ω) :
    DifferentiableAt ℝ ξ.1 x ∧ DifferentiableAt ℝ ξ.2.1 x ∧
      DifferentiableAt ℝ ξ.2.2.1 x ∧ DifferentiableAt ℝ ξ.2.2.2 x := by
  rw [smoothPhaseFieldOn_iff] at hξ
  have hU := hΩ.mem_nhds hx
  exact ⟨(hξ.1.contDiffAt hU).differentiableAt one_ne_zero,
    (hξ.2.1.contDiffAt hU).differentiableAt one_ne_zero,
    (hξ.2.2.1.contDiffAt hU).differentiableAt one_ne_zero,
    (hξ.2.2.2.contDiffAt hU).differentiableAt one_ne_zero⟩

/-- Left scalar homogeneity of `geBracketFromDerivs`. -/
theorem geBracketFromDerivs_smul_left {Ω : Set Space3} (hΩ : IsOpen Ω) (c : ℝ)
    (ψ : PhaseSpace) {ξF : PhaseSpace} (hξF : SmoothPhaseFieldOn 1 Ω ξF) (ξG : PhaseSpace) :
    geBracketFromDerivs Ω ψ (c • ξF) ξG = c * geBracketFromDerivs Ω ψ ξF ξG := by
  rw [geBracketFromDerivs_def, geBracketFromDerivs_def, ← integral_const_mul]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξF hx with ⟨hd1, _, _, _⟩
  have hsmul : fderiv ℝ (c • ξF.1) x = c • fderiv ℝ ξF.1 x :=
    (hd1.hasFDerivAt.const_smul c).fderiv
  simp only [geBracketDensity_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hsmul,
    ContinuousLinearMap.map_smul, smul_apply, gradient_const_smul, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Right scalar homogeneity of `geBracketFromDerivs`. -/
theorem geBracketFromDerivs_smul_right {Ω : Set Space3} (hΩ : IsOpen Ω) (c : ℝ)
    (ψ ξF : PhaseSpace) {ξG : PhaseSpace} (hξG : SmoothPhaseFieldOn 1 Ω ξG) :
    geBracketFromDerivs Ω ψ ξF (c • ξG) = c * geBracketFromDerivs Ω ψ ξF ξG := by
  rw [geBracketFromDerivs_skew, geBracketFromDerivs_smul_left hΩ c ψ hξG ξF,
    geBracketFromDerivs_skew]
  ring

/-- Left additivity of `geBracketFromDerivs` for `C¹` derivative fields with integrable bracket
densities on open `Ω`. -/
theorem geBracketFromDerivs_add_left {Ω : Set Space3} (hΩ : IsOpen Ω) (ψ : PhaseSpace)
    {ξF₁ ξF₂ ξG : PhaseSpace} (h₁ : SmoothPhaseFieldOn 1 Ω ξF₁)
    (h₂ : SmoothPhaseFieldOn 1 Ω ξF₂)
    (hi₁ : IntegrableOn (geBracketDensity ψ ξF₁ ξG) Ω volume)
    (hi₂ : IntegrableOn (geBracketDensity ψ ξF₂ ξG) Ω volume) :
    geBracketFromDerivs Ω ψ (ξF₁ + ξF₂) ξG =
      geBracketFromDerivs Ω ψ ξF₁ ξG + geBracketFromDerivs Ω ψ ξF₂ ξG := by
  rw [geBracketFromDerivs_def, geBracketFromDerivs_def, geBracketFromDerivs_def,
    ← integral_add hi₁ hi₂]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ h₁ hx with ⟨d11, d12, d13, d14⟩
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ h₂ hx with ⟨d21, d22, d23, d24⟩
  have hfd : fderiv ℝ (ξF₁.1 + ξF₂.1) x = fderiv ℝ ξF₁.1 x + fderiv ℝ ξF₂.1 x :=
    (d11.hasFDerivAt.add d21.hasFDerivAt).fderiv
  have hg2 := gradient_add_of_diff d12 d22
  have hg3 := gradient_add_of_diff d13 d23
  have hg4 := gradient_add_of_diff d14 d24
  simp only [geBracketDensity_apply, Prod.fst_add, Prod.snd_add, hfd, hg2, hg3, hg4,
    Pi.add_apply, map_add, add_apply, inner_add_left, inner_add_right, inner_sub_right]
  ring

/-- Right additivity of `geBracketFromDerivs` for `C¹` derivative fields with integrable bracket
densities on open `Ω`. -/
theorem geBracketFromDerivs_add_right {Ω : Set Space3} (hΩ : IsOpen Ω) (ψ ξF : PhaseSpace)
    {ξG₁ ξG₂ : PhaseSpace} (h₁ : SmoothPhaseFieldOn 1 Ω ξG₁)
    (h₂ : SmoothPhaseFieldOn 1 Ω ξG₂)
    (hi₁ : IntegrableOn (geBracketDensity ψ ξF ξG₁) Ω volume)
    (hi₂ : IntegrableOn (geBracketDensity ψ ξF ξG₂) Ω volume) :
    geBracketFromDerivs Ω ψ ξF (ξG₁ + ξG₂) =
      geBracketFromDerivs Ω ψ ξF ξG₁ + geBracketFromDerivs Ω ψ ξF ξG₂ := by
  have hi₁' : IntegrableOn (geBracketDensity ψ ξG₁ ξF) Ω volume :=
    hi₁.neg.congr_fun (fun x _ ↦ (geBracketDensity_skew ψ ξG₁ ξF x).symm) hΩ.measurableSet
  have hi₂' : IntegrableOn (geBracketDensity ψ ξG₂ ξF) Ω volume :=
    hi₂.neg.congr_fun (fun x _ ↦ (geBracketDensity_skew ψ ξG₂ ξF x).symm) hΩ.measurableSet
  rw [geBracketFromDerivs_skew, geBracketFromDerivs_add_left hΩ ψ h₁ h₂ hi₁' hi₂',
    geBracketFromDerivs_skew Ω ψ ξG₁ ξF, geBracketFromDerivs_skew Ω ψ ξG₂ ξF]
  ring

/-- Left scalar linearity of `gePoissonBracket` for functionals with `C¹` variational
derivatives. -/
theorem gePoissonBracket_smul_left {Ω : Set Space3} (hΩ : IsOpen Ω) (c : ℝ)
    {F G : PhaseSpace → ℝ} {ψ ξF ξG : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hG : HasVariationalDerivOn Ω G ψ ξG)
    (hξF : SmoothPhaseFieldOn 1 Ω ξF) :
    gePoissonBracket Ω (fun φ ↦ c * F φ) G ψ = c * gePoissonBracket Ω F G ψ := by
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ (hF.const_smul Ω c) hG,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hG,
    geBracketFromDerivs_smul_left hΩ c ψ hξF ξG]

/-- Right scalar linearity of `gePoissonBracket` for functionals with `C¹` variational
derivatives. -/
theorem gePoissonBracket_smul_right {Ω : Set Space3} (hΩ : IsOpen Ω) (c : ℝ)
    {F G : PhaseSpace → ℝ} {ψ ξF ξG : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hG : HasVariationalDerivOn Ω G ψ ξG)
    (hξG : SmoothPhaseFieldOn 1 Ω ξG) :
    gePoissonBracket Ω F (fun φ ↦ c * G φ) ψ = c * gePoissonBracket Ω F G ψ := by
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF (hG.const_smul Ω c),
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hG,
    geBracketFromDerivs_smul_right hΩ c ψ ξF hξG]

/-- Left additivity of `gePoissonBracket` for functionals with `C¹` variational derivatives. -/
theorem gePoissonBracket_add_left {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F₁ F₂ G : PhaseSpace → ℝ} {ψ ξF₁ ξF₂ ξG : PhaseSpace}
    (hF₁ : HasVariationalDerivOn Ω F₁ ψ ξF₁) (hF₂ : HasVariationalDerivOn Ω F₂ ψ ξF₂)
    (hG : HasVariationalDerivOn Ω G ψ ξG)
    (hs₁ : SmoothPhaseFieldOn 1 Ω ξF₁) (hs₂ : SmoothPhaseFieldOn 1 Ω ξF₂)
    (hi₁ : IntegrableOn (geBracketDensity ψ ξF₁ ξG) Ω volume)
    (hi₂ : IntegrableOn (geBracketDensity ψ ξF₂ ξG) Ω volume) :
    gePoissonBracket Ω (fun φ ↦ F₁ φ + F₂ φ) G ψ =
      gePoissonBracket Ω F₁ G ψ + gePoissonBracket Ω F₂ G ψ := by
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ (hF₁.add hΩ hF₂) hG,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF₁ hG,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF₂ hG,
    geBracketFromDerivs_add_left hΩ ψ hs₁ hs₂ hi₁ hi₂]

/-- Right additivity of `gePoissonBracket` for functionals with `C¹` variational derivatives. -/
theorem gePoissonBracket_add_right {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F G₁ G₂ : PhaseSpace → ℝ} {ψ ξF ξG₁ ξG₂ : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF)
    (hG₁ : HasVariationalDerivOn Ω G₁ ψ ξG₁) (hG₂ : HasVariationalDerivOn Ω G₂ ψ ξG₂)
    (hs₁ : SmoothPhaseFieldOn 1 Ω ξG₁) (hs₂ : SmoothPhaseFieldOn 1 Ω ξG₂)
    (hi₁ : IntegrableOn (geBracketDensity ψ ξF ξG₁) Ω volume)
    (hi₂ : IntegrableOn (geBracketDensity ψ ξF ξG₂) Ω volume) :
    gePoissonBracket Ω F (fun φ ↦ G₁ φ + G₂ φ) ψ =
      gePoissonBracket Ω F G₁ ψ + gePoissonBracket Ω F G₂ ψ := by
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF (hG₁.add hΩ hG₂),
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hG₁,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hG₂,
    geBracketFromDerivs_add_right hΩ ψ ξF hs₁ hs₂ hi₁ hi₂]

private lemma smoothPhaseFieldOn_smul (c : ℝ) {k : WithTop ℕ∞} {Ω : Set Space3} {ξ : PhaseSpace}
    (hξ : SmoothPhaseFieldOn k Ω ξ) : SmoothPhaseFieldOn k Ω (c • ξ) := by
  rw [smoothPhaseFieldOn_iff] at hξ ⊢
  exact ⟨hξ.1.const_smul c, hξ.2.1.const_smul c, hξ.2.2.1.const_smul c, hξ.2.2.2.const_smul c⟩

private lemma integrableOn_geBracketDensity_smul_left {Ω : Set Space3} (hΩ : IsOpen Ω)
    (c : ℝ) (ψ : PhaseSpace) {ξF ξG : PhaseSpace} (hξF : SmoothPhaseFieldOn 1 Ω ξF)
    (hi : IntegrableOn (geBracketDensity ψ ξF ξG) Ω volume) :
    IntegrableOn (geBracketDensity ψ (c • ξF) ξG) Ω volume := by
  refine IntegrableOn.congr_fun (hi.const_mul c) (fun x hx ↦ ?_) hΩ.measurableSet
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξF hx with ⟨hd1, _, _, _⟩
  have hsmul : fderiv ℝ (c • ξF.1) x = c • fderiv ℝ ξF.1 x :=
    (hd1.hasFDerivAt.const_smul c).fderiv
  simp only [geBracketDensity_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hsmul,
    ContinuousLinearMap.map_smul, smul_apply, gradient_const_smul, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Left Leibniz derivation rule `{F * G, H}(ψ) = F(ψ) {G, H}(ψ) + G(ψ) {F, H}(ψ)` for functionals
with `C¹` variational derivatives. -/
theorem gePoissonBracket_mul_left {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F G H : PhaseSpace → ℝ} {ψ ξF ξG ξH : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hG : HasVariationalDerivOn Ω G ψ ξG)
    (hH : HasVariationalDerivOn Ω H ψ ξH)
    (hsF : SmoothPhaseFieldOn 1 Ω ξF) (hsG : SmoothPhaseFieldOn 1 Ω ξG)
    (hiF : IntegrableOn (geBracketDensity ψ ξF ξH) Ω volume)
    (hiG : IntegrableOn (geBracketDensity ψ ξG ξH) Ω volume) :
    gePoissonBracket Ω (fun φ ↦ F φ * G φ) H ψ =
      F ψ * gePoissonBracket Ω G H ψ + G ψ * gePoissonBracket Ω F H ψ := by
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ (hF.mul hΩ hG) hH,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hH,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hG hH,
    geBracketFromDerivs_add_left hΩ ψ (smoothPhaseFieldOn_smul (G ψ) hsF)
      (smoothPhaseFieldOn_smul (F ψ) hsG)
      (integrableOn_geBracketDensity_smul_left hΩ (G ψ) ψ hsF hiF)
      (integrableOn_geBracketDensity_smul_left hΩ (F ψ) ψ hsG hiG),
    geBracketFromDerivs_smul_left hΩ (G ψ) ψ hsF ξH,
    geBracketFromDerivs_smul_left hΩ (F ψ) ψ hsG ξH, add_comm]

/-- Right Leibniz derivation rule `{F, G * H}(ψ) = G(ψ) {F, H}(ψ) + H(ψ) {F, G}(ψ)` for functionals
with `C¹` variational derivatives. -/
theorem gePoissonBracket_mul_right {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F G H : PhaseSpace → ℝ} {ψ ξF ξG ξH : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hG : HasVariationalDerivOn Ω G ψ ξG)
    (hH : HasVariationalDerivOn Ω H ψ ξH)
    (hsG : SmoothPhaseFieldOn 1 Ω ξG) (hsH : SmoothPhaseFieldOn 1 Ω ξH)
    (hiG : IntegrableOn (geBracketDensity ψ ξF ξG) Ω volume)
    (hiH : IntegrableOn (geBracketDensity ψ ξF ξH) Ω volume) :
    gePoissonBracket Ω F (fun φ ↦ G φ * H φ) ψ =
      G ψ * gePoissonBracket Ω F H ψ + H ψ * gePoissonBracket Ω F G ψ := by
  have hiG' : IntegrableOn (geBracketDensity ψ ξG ξF) Ω volume :=
    hiG.neg.congr_fun (fun x _ ↦ (geBracketDensity_skew ψ ξG ξF x).symm) hΩ.measurableSet
  have hiH' : IntegrableOn (geBracketDensity ψ ξH ξF) Ω volume :=
    hiH.neg.congr_fun (fun x _ ↦ (geBracketDensity_skew ψ ξH ξF x).symm) hΩ.measurableSet
  rw [gePoissonBracket_skew, gePoissonBracket_mul_left hΩ hG hH hF hsG hsH hiG' hiH',
    gePoissonBracket_skew Ω H F ψ, gePoissonBracket_skew Ω G F ψ]
  ring

/-! ### 2. Semidirect-Product Lie Bracket, Hamiltonian Vector Field, and Integration by Parts -/

/-- Semidirect-product Lie bracket on variational derivative / test fields underlying the
Gibbs–Euler Lie–Poisson bracket. -/
def lieTestBracket (ξ η : PhaseSpace) : PhaseSpace :=
  (fun x ↦ fderiv ℝ η.1 x (ξ.1 x) - fderiv ℝ ξ.1 x (η.1 x),
   fun x ↦ ⟪ξ.1 x, ∇ η.2.1 x⟫ - ⟪η.1 x, ∇ ξ.2.1 x⟫,
   fun x ↦ ⟪ξ.1 x, ∇ η.2.2.1 x⟫ - ⟪η.1 x, ∇ ξ.2.2.1 x⟫,
   fun x ↦ ⟪ξ.1 x, ∇ η.2.2.2 x⟫ - ⟪η.1 x, ∇ ξ.2.2.2 x⟫)

theorem lieTestBracket_def (ξ η : PhaseSpace) :
    lieTestBracket ξ η =
      (fun x ↦ fderiv ℝ η.1 x (ξ.1 x) - fderiv ℝ ξ.1 x (η.1 x),
       fun x ↦ ⟪ξ.1 x, ∇ η.2.1 x⟫ - ⟪η.1 x, ∇ ξ.2.1 x⟫,
       fun x ↦ ⟪ξ.1 x, ∇ η.2.2.1 x⟫ - ⟪η.1 x, ∇ ξ.2.2.1 x⟫,
       fun x ↦ ⟪ξ.1 x, ∇ η.2.2.2 x⟫ - ⟪η.1 x, ∇ ξ.2.2.2 x⟫) := by
  rfl

@[simp, grind =]
theorem lieTestBracket_fst (ξ η : PhaseSpace) (x : Space3) :
    (lieTestBracket ξ η).1 x = fderiv ℝ η.1 x (ξ.1 x) - fderiv ℝ ξ.1 x (η.1 x) := by
  rfl

@[simp, grind =]
theorem lieTestBracket_snd_fst (ξ η : PhaseSpace) (x : Space3) :
    (lieTestBracket ξ η).2.1 x = ⟪ξ.1 x, ∇ η.2.1 x⟫ - ⟪η.1 x, ∇ ξ.2.1 x⟫ := by
  rfl

@[simp, grind =]
theorem lieTestBracket_snd_snd_fst (ξ η : PhaseSpace) (x : Space3) :
    (lieTestBracket ξ η).2.2.1 x = ⟪ξ.1 x, ∇ η.2.2.1 x⟫ - ⟪η.1 x, ∇ ξ.2.2.1 x⟫ := by
  rfl

@[simp, grind =]
theorem lieTestBracket_snd_snd_snd (ξ η : PhaseSpace) (x : Space3) :
    (lieTestBracket ξ η).2.2.2 x = ⟪ξ.1 x, ∇ η.2.2.2 x⟫ - ⟪η.1 x, ∇ ξ.2.2.2 x⟫ := by
  rfl

/-- Skew-symmetry of `lieTestBracket`. -/
theorem lieTestBracket_skew (ξ η : PhaseSpace) :
    lieTestBracket ξ η = -lieTestBracket η ξ := by
  refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))) <;> simp

@[simp, grind =]
theorem lieTestBracket_self (ξ : PhaseSpace) : lieTestBracket ξ ξ = 0 := by
  refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))) <;> simp

/-- Exact Kirillov–Kostant–Souriau / Lie–Poisson duality identity
`geBracketFromDerivs Ω ψ ξF ξG = -l2Pairing Ω ψ (lieTestBracket ξF ξG)`. -/
theorem geBracketFromDerivs_eq_neg_l2Pairing (Ω : Set Space3) (ψ ξF ξG : PhaseSpace) :
    geBracketFromDerivs Ω ψ ξF ξG = -l2Pairing Ω ψ (lieTestBracket ξF ξG) := by
  rw [geBracketFromDerivs_def, l2Pairing_def, ← integral_neg]
  refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
  simp only [geBracketDensity_apply, lieTestBracket_fst, lieTestBracket_snd_fst,
    lieTestBracket_snd_snd_fst, lieTestBracket_snd_snd_snd]; ring

/-- Lie–Poisson Hamiltonian vector field `J(ψ) ξH` generated by integrating `geBracketFromDerivs`
by parts. -/
def geHamiltonianField (ψ ξH : PhaseSpace) : PhaseSpace :=
  (fun x ↦ -(∑ j : Fin 3, ψ.1 x j • ∇ (fun y ↦ ξH.1 y j) x +
      divTensor (fun y ↦ outerProd (ξH.1 y) (ψ.1 y)) x +
      ψ.2.1 x • ∇ ξH.2.1 x +
      ψ.2.2.2 x • ∇ ξH.2.2.2 x +
      ψ.2.2.1 x • ∇ ξH.2.2.1 x),
   fun x ↦ -TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • ξH.1 y) x,
   fun x ↦ -TauCeti.PDE.divVec (fun y ↦ ψ.2.2.1 y • ξH.1 y) x,
   fun x ↦ -TauCeti.PDE.divVec (fun y ↦ ψ.2.2.2 y • ξH.1 y) x)

theorem geHamiltonianField_def (ψ ξH : PhaseSpace) :
    geHamiltonianField ψ ξH =
      (fun x ↦ -(∑ j : Fin 3, ψ.1 x j • ∇ (fun y ↦ ξH.1 y j) x +
          divTensor (fun y ↦ outerProd (ξH.1 y) (ψ.1 y)) x +
          ψ.2.1 x • ∇ ξH.2.1 x +
          ψ.2.2.2 x • ∇ ξH.2.2.2 x +
          ψ.2.2.1 x • ∇ ξH.2.2.1 x),
       fun x ↦ -TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • ξH.1 y) x,
       fun x ↦ -TauCeti.PDE.divVec (fun y ↦ ψ.2.2.1 y • ξH.1 y) x,
       fun x ↦ -TauCeti.PDE.divVec (fun y ↦ ψ.2.2.2 y • ξH.1 y) x) := by
  rfl

@[simp, grind =]
theorem geHamiltonianField_fst (ψ ξH : PhaseSpace) (x : Space3) :
    (geHamiltonianField ψ ξH).1 x =
      -(∑ j : Fin 3, ψ.1 x j • ∇ (fun y ↦ ξH.1 y j) x +
        divTensor (fun y ↦ outerProd (ξH.1 y) (ψ.1 y)) x +
        ψ.2.1 x • ∇ ξH.2.1 x +
        ψ.2.2.2 x • ∇ ξH.2.2.2 x +
        ψ.2.2.1 x • ∇ ξH.2.2.1 x) := by
  rfl

@[simp, grind =]
theorem geHamiltonianField_snd_fst (ψ ξH : PhaseSpace) (x : Space3) :
    (geHamiltonianField ψ ξH).2.1 x = -TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • ξH.1 y) x := by
  rfl

@[simp, grind =]
theorem geHamiltonianField_snd_snd_fst (ψ ξH : PhaseSpace) (x : Space3) :
    (geHamiltonianField ψ ξH).2.2.1 x = -TauCeti.PDE.divVec (fun y ↦ ψ.2.2.1 y • ξH.1 y) x := by
  rfl

@[simp, grind =]
theorem geHamiltonianField_snd_snd_snd (ψ ξH : PhaseSpace) (x : Space3) :
    (geHamiltonianField ψ ξH).2.2.2 x = -TauCeti.PDE.divVec (fun y ↦ ψ.2.2.2 y • ξH.1 y) x := by
  rfl

private lemma inner_fderiv_vec_eq_sum_grad {v : Space3 → Space3} {x : Space3}
    (hv : DifferentiableAt ℝ v x) (m w : Space3) :
    ⟪m, fderiv ℝ v x w⟫ = ⟪∑ j : Fin 3, m j • ∇ (fun y ↦ v y j) x, w⟫ := by
  conv_lhs => rw [← sum_stdBasis3_smul m]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ v y j) = fun y ↦ innerSL ℝ (stdBasis3 j) (v y) := by ext y; simp
  have hfd : HasFDerivAt (fun y ↦ v y j) ((innerSL ℝ (stdBasis3 j)).comp (fderiv ℝ v x)) x := by
    rw [hj]; exact (innerSL ℝ (stdBasis3 j)).hasFDerivAt.comp x hv.hasFDerivAt
  rw [real_inner_smul_left, real_inner_smul_left, inner_gradient_left, hfd.fderiv]; simp

private lemma geBracketDensity_ibp_pointwise {ψ δψ ξH : PhaseSpace} {x : Space3}
    (hψ : DifferentiableAt ℝ ψ.1 x ∧ DifferentiableAt ℝ ψ.2.1 x ∧
      DifferentiableAt ℝ ψ.2.2.1 x ∧ DifferentiableAt ℝ ψ.2.2.2 x)
    (hδ : DifferentiableAt ℝ δψ.1 x ∧ DifferentiableAt ℝ δψ.2.1 x ∧
      DifferentiableAt ℝ δψ.2.2.1 x ∧ DifferentiableAt ℝ δψ.2.2.2 x)
    (hξ : DifferentiableAt ℝ ξH.1 x) :
    geBracketDensity ψ δψ ξH x =
      (⟪(geHamiltonianField ψ ξH).1 x, δψ.1 x⟫ +
        (geHamiltonianField ψ ξH).2.1 x * δψ.2.1 x +
        (geHamiltonianField ψ ξH).2.2.1 x * δψ.2.2.1 x +
        (geHamiltonianField ψ ξH).2.2.2 x * δψ.2.2.2 x) +
      TauCeti.PDE.divVec (fun y ↦ (⟪ψ.1 y, δψ.1 y⟫ + ψ.2.1 y * δψ.2.1 y +
        ψ.2.2.1 y * δψ.2.2.1 y + ψ.2.2.2 y * δψ.2.2.2 y) • ξH.1 y) x := by
  rcases hψ with ⟨hm, hρ, hc, hσ⟩
  rcases hδ with ⟨hδm, hδρ, hδc, hδσ⟩
  let φ : Space3 → ℝ := fun y ↦
    ⟪ψ.1 y, δψ.1 y⟫ + ψ.2.1 y * δψ.2.1 y + ψ.2.2.1 y * δψ.2.2.1 y + ψ.2.2.2 y * δψ.2.2.2 y
  have hφ_eq : φ = (fun t ↦ ⟪ψ.1 t, δψ.1 t⟫) + ψ.2.1 * δψ.2.1 + ψ.2.2.1 * δψ.2.2.1 +
      ψ.2.2.2 * δψ.2.2.2 := by ext y; simp [φ]
  have hφ_fd := hφ_eq ▸ ((((hm.hasFDerivAt.inner ℝ hδm.hasFDerivAt).add
    (hρ.hasFDerivAt.mul hδρ.hasFDerivAt)).add
    (hc.hasFDerivAt.mul hδc.hasFDerivAt)).add
    (hσ.hasFDerivAt.mul hδσ.hasFDerivAt))
  have hdiv_φ : TauCeti.PDE.divVec (fun y ↦ φ y • ξH.1 y) x =
      fderiv ℝ φ x (ξH.1 x) + φ x * TauCeti.PDE.divVec ξH.1 x := by
    rw [TauCeti.PDE.divVec_smul_fun hφ_fd.differentiableAt hξ, inner_gradient_left]
  change geBracketDensity ψ δψ ξH x = _ + TauCeti.PDE.divVec (fun y ↦ φ y • ξH.1 y) x
  rw [geBracketDensity_apply, geHamiltonianField_fst, geHamiltonianField_snd_fst,
    geHamiltonianField_snd_snd_fst, geHamiltonianField_snd_snd_snd, hdiv_φ, hφ_fd.fderiv,
    TauCeti.PDE.divVec_smul_fun hρ hξ, TauCeti.PDE.divVec_smul_fun hc hξ,
    TauCeti.PDE.divVec_smul_fun hσ hξ, divTensor_outerProd hξ hm, inner_sub_right,
    inner_fderiv_vec_eq_sum_grad hξ (ψ.1 x) (δψ.1 x)]
  simp only [add_apply, comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_eq_mul, inner_neg_left, inner_add_left, real_inner_smul_left,
    ← inner_gradient_left, real_inner_comm (∇ _ x) (ξH.1 x),
    real_inner_comm (∇ _ x) (δψ.1 x), φ]
  ring

private lemma continuousOn_sum_fin3 {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set Space3} {f : Fin 3 → Space3 → E}
    (hf : ∀ i : Fin 3, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) s := by
  refine (((hf 0).add (hf 1)).add (hf 2)).congr fun x _ ↦ ?_
  simp [Fin.sum_univ_three]

/-- Continuity of the Euclidean gradient `∇f` on an open domain `Ω` when `f` is `C¹` on `Ω`. -/
theorem continuousOn_gradient_of_contDiffOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    {f : Space3 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) : ContinuousOn (∇ f) Ω := by
  have heq : ∀ x ∈ Ω, ∇ f x = ∑ i : Fin 3, fderiv ℝ f x (stdBasis3 i) • stdBasis3 i := fun x _ ↦ by
    conv_lhs => rw [← sum_stdBasis3_smul (∇ f x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← inner_stdBasis3_right (∇ f x) i, inner_gradient_left]
  refine ContinuousOn.congr (continuousOn_sum_fin3 fun i ↦ ?_) heq
  have hfd : ContinuousOn (fun x ↦ fderivWithin ℝ f Ω x (stdBasis3 i)) Ω :=
    (hf.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).clm_apply continuousOn_const
  exact (hfd.congr fun x hx ↦ by rw [fderivWithin_of_isOpen hΩ hx]).smul continuousOn_const

/-- Continuity of Euclidean vector-field divergence `divVec F` on an open domain `Ω` when `F` is
`C¹` on `Ω`. -/
theorem continuousOn_divVec_of_contDiffOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F : Space3 → Space3} (hF : ContDiffOn ℝ 1 F Ω) : ContinuousOn (TauCeti.PDE.divVec F) Ω := by
  have heq : ∀ x ∈ Ω, TauCeti.PDE.divVec F x =
      ∑ i : Fin 3, ⟪fderivWithin ℝ F Ω x (stdBasis3 i), stdBasis3 i⟫ := fun x hx ↦ by
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
      fderivWithin_of_isOpen hΩ hx]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← stdBasis3_def]
  refine ContinuousOn.congr (continuousOn_sum_fin3 fun i ↦ ?_) heq
  exact ((hF.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).clm_apply continuousOn_const).inner
    continuousOn_const

/-- Continuity of `geHamiltonianField ψ ξH` on an open domain `Ω` when `ψ` and `ξH` are `C¹`. -/
theorem continuousPhaseFieldOn_geHamiltonianField {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ ξH : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hξH : SmoothPhaseFieldOn 1 Ω ξH) :
    ContinuousPhaseFieldOn Ω (geHamiltonianField ψ ξH) := by
  rw [smoothPhaseFieldOn_iff] at hψ hξH; rw [continuousPhaseFieldOn_iff]
  rcases hψ with ⟨hψ1, hψ2, hψ3, hψ4⟩
  rcases hξH with ⟨hξ1, hξ2, hξ3, hξ4⟩
  have hproj : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun y : Space3 ↦ ξH.1 y j) Ω := fun j ↦ by
    have hj : (fun y : Space3 ↦ ξH.1 y j) = fun y ↦ innerSL ℝ (stdBasis3 j) (ξH.1 y) := by
      ext y; simp
    rw [hj]; exact (innerSL ℝ (stdBasis3 j)).contDiff.comp_contDiffOn hξ1
  have hsum : ContinuousOn (fun x ↦ ∑ j : Fin 3, ψ.1 x j • ∇ (fun y ↦ ξH.1 y j) x) Ω := by
    refine continuousOn_sum_fin3 fun j ↦ ?_
    have hψj : ContinuousOn (fun x : Space3 ↦ ψ.1 x j) Ω := by
      have hj : (fun x : Space3 ↦ ψ.1 x j) = fun x ↦ ⟪stdBasis3 j, ψ.1 x⟫ := by ext x; simp
      rw [hj]; exact continuousOn_const.inner hψ1.continuousOn
    exact hψj.smul (continuousOn_gradient_of_contDiffOn hΩ (hproj j))
  have hdivT : ContinuousOn (divTensor (fun y ↦ outerProd (ξH.1 y) (ψ.1 y))) Ω := by
    have heq : ∀ x ∈ Ω, divTensor (fun y ↦ outerProd (ξH.1 y) (ψ.1 y)) x =
        ∑ i : Fin 3, fderivWithin ℝ (fun y ↦ ⟪ξH.1 y, stdBasis3 i⟫ • ψ.1 y) Ω x (stdBasis3 i) :=
      fun x hx ↦ by
        rw [divTensor_def]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [fderivWithin_of_isOpen hΩ hx]; simp only [outerProd_apply]
    refine ContinuousOn.congr (continuousOn_sum_fin3 fun i ↦ ?_) heq
    have hcd : ContDiffOn ℝ 1 (fun y ↦ ⟪ξH.1 y, stdBasis3 i⟫ • ψ.1 y) Ω :=
      (hξ1.inner ℝ contDiffOn_const).smul hψ1
    exact (hcd.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).clm_apply continuousOn_const
  refine ⟨?_, (continuousOn_divVec_of_contDiffOn hΩ (hψ2.smul hξ1)).neg,
    (continuousOn_divVec_of_contDiffOn hΩ (hψ3.smul hξ1)).neg,
    (continuousOn_divVec_of_contDiffOn hΩ (hψ4.smul hξ1)).neg⟩
  exact ((((hsum.add hdivT).add
    (hψ2.continuousOn.smul (continuousOn_gradient_of_contDiffOn hΩ hξ2))).add
    (hψ4.continuousOn.smul (continuousOn_gradient_of_contDiffOn hΩ hξ4))).add
    (hψ3.continuousOn.smul (continuousOn_gradient_of_contDiffOn hΩ hξ3))).neg

/-- Weak integration-by-parts identity `geBracketFromDerivs Ω ψ δψ ξH = l2Pairing Ω
(geHamiltonianField ψ ξH) δψ` for any smooth compactly supported test variation `δψ` in `Ω`. -/
theorem geBracketFromDerivs_eq_l2Pairing {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ δψ ξH : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hξH : SmoothPhaseFieldOn 1 Ω ξH)
    (hδ : IsTestVariation Ω δψ) :
    geBracketFromDerivs Ω ψ δψ ξH = l2Pairing Ω (geHamiltonianField ψ ξH) δψ := by
  have hδ_c := hδ
  rcases (isTestVariation_iff Ω δψ).mp hδ with
    ⟨hd1, hd2, hd3, hd4, hk1, hk2, hk3, hk4, hs1, hs2, hs3, hs4⟩
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hψ1, hψ2, hψ3, hψ4⟩
  rcases (smoothPhaseFieldOn_iff 1 Ω ξH).mp hξH with ⟨hξ1, _, _, _⟩
  let K : Set Space3 := tsupport δψ.1 ∪ tsupport δψ.2.1 ∪ tsupport δψ.2.2.1 ∪ tsupport δψ.2.2.2
  have hK_comp : IsCompact K :=
    ((hk1.isCompact.union hk2.isCompact).union hk3.isCompact).union hk4.isCompact
  have hK_closed : IsClosed K :=
    (((isClosed_tsupport _).union (isClosed_tsupport _)).union (isClosed_tsupport _)).union
      (isClosed_tsupport _)
  have hK_sub : K ⊆ Ω := Set.union_subset (Set.union_subset (Set.union_subset hs1 hs2) hs3) hs4
  let φ : Space3 → ℝ := fun y ↦
    ⟪ψ.1 y, δψ.1 y⟫ + ψ.2.1 y * δψ.2.1 y + ψ.2.2.1 y * δψ.2.2.1 y + ψ.2.2.2 y * δψ.2.2.2 y
  have hφ_zero : ∀ x ∉ K, φ x = 0 := fun x hx ↦ by
    have h1 := image_eq_zero_of_notMem_tsupport (f := δψ.1) fun h ↦ hx (Or.inl (Or.inl (Or.inl h)))
    have h2 := image_eq_zero_of_notMem_tsupport (f := δψ.2.1)
      fun h ↦ hx (Or.inl (Or.inl (Or.inr h)))
    have h3 := image_eq_zero_of_notMem_tsupport (f := δψ.2.2.1) fun h ↦ hx (Or.inl (Or.inr h))
    have h4 := image_eq_zero_of_notMem_tsupport (f := δψ.2.2.2) fun h ↦ hx (Or.inr h)
    simp [φ, h1, h2, h3, h4]
  have hd1' : ContDiffOn ℝ 1 δψ.1 Ω := (hd1.of_le (by simp)).contDiffOn
  have hd2' : ContDiffOn ℝ 1 δψ.2.1 Ω := (hd2.of_le (by simp)).contDiffOn
  have hd3' : ContDiffOn ℝ 1 δψ.2.2.1 Ω := (hd3.of_le (by simp)).contDiffOn
  have hd4' : ContDiffOn ℝ 1 δψ.2.2.2 Ω := (hd4.of_le (by simp)).contDiffOn
  have hδ_cd : SmoothPhaseFieldOn 1 Ω δψ :=
    (smoothPhaseFieldOn_iff 1 Ω δψ).mpr ⟨hd1', hd2', hd3', hd4'⟩
  have hφ_cd : ContDiffOn ℝ 1 φ Ω :=
    (((hψ1.inner ℝ hd1').add (hψ2.mul hd2')).add (hψ3.mul hd3')).add (hψ4.mul hd4')
  let F : Space3 → Space3 := fun y ↦ φ y • ξH.1 y
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxK : x ∈ K
    · have hU := hΩ.mem_nhds (hK_sub hxK)
      exact (hφ_cd.contDiffAt hU).smul (hξ1.contDiffAt hU)
    · refine (contDiffAt_const (c := (0 : Space3))).congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with y hy; simp [F, hφ_zero y hy]
  have hF_supp : tsupport F ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK_closed
    by_contra hxK
    exact hx (by simp [F, hφ_zero x hxK])
  have hF_cs : HasCompactSupport F := hK_comp.of_isClosed_subset (isClosed_tsupport F) hF_supp
  have hdiv_cs : HasCompactSupport (TauCeti.PDE.divVec F) := by
    refine hF_cs.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport F))
    by_contra hnx
    have hev : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (by rw [divVec_congr_eventuallyEq3 hev, divVec_zero_apply])
  have hg1_int := integrableOn_l2Pairing_integrand hΩ
    (continuousPhaseFieldOn_geHamiltonianField hΩ hψ hξH) hδ_c
  have hdiv_int : IntegrableOn (TauCeti.PDE.divVec F) Ω volume :=
    ((TauCeti.PDE.continuous_divVec hF_cd).integrable_of_hasCompactSupport hdiv_cs).integrableOn
  have hdiv_zero : ∫ x in Ω, TauCeti.PDE.divVec F x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_]
    · exact TauCeti.PDE.integral_divVec_eq_zero hF_cd hF_cs
    · have hev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds fun h ↦ hxΩ (hK_sub h)] with y hy
        simp [F, hφ_zero y hy]
      rw [divVec_congr_eventuallyEq3 hev, divVec_zero_apply]
  have heq : ∀ x ∈ Ω, geBracketDensity ψ δψ ξH x =
      (⟪(geHamiltonianField ψ ξH).1 x, δψ.1 x⟫ +
        (geHamiltonianField ψ ξH).2.1 x * δψ.2.1 x +
        (geHamiltonianField ψ ξH).2.2.1 x * δψ.2.2.1 x +
        (geHamiltonianField ψ ξH).2.2.2 x * δψ.2.2.2 x) +
      TauCeti.PDE.divVec F x := fun x hx ↦
    geBracketDensity_ibp_pointwise
      (smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx)
      (smoothPhaseFieldOn_one_differentiableAt hΩ hδ_cd hx)
      (smoothPhaseFieldOn_one_differentiableAt hΩ hξH hx).1
  rw [geBracketFromDerivs_def, setIntegral_congr_fun hΩ.measurableSet heq,
    integral_add hg1_int hdiv_int, hdiv_zero, add_zero, l2Pairing_def]

/-- Gauss–Green integration-by-parts identity on a compact smooth-boundary domain `Ω ⊆ Space3`:
when `ξG.1` is tangent to `frontier Ω` (`⟪ξG.1 x, n x⟫ = 0`), all boundary surface terms vanish and
`geBracketFromDerivs Ω ψ ξF ξG = l2Pairing Ω (geHamiltonianField ψ ξG) ξF`. -/
theorem geBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain
    {Ω W : Set Space3} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {ψ ξF ξG : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 W ψ)
    (hξF : SmoothPhaseFieldOn 1 W ξF) (hξG : SmoothPhaseFieldOn 1 W ξG)
    (hbc : ∀ x ∈ frontier Ω, ⟪ξG.1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    geBracketFromDerivs Ω ψ ξF ξG = l2Pairing Ω (geHamiltonianField ψ ξG) ξF := by
  rcases (smoothPhaseFieldOn_iff 1 W ψ).mp hψ with ⟨hψ1, hψ2, hψ3, hψ4⟩
  rcases (smoothPhaseFieldOn_iff 1 W ξF).mp hξF with ⟨hξF1, hξF2, hξF3, hξF4⟩
  rcases (smoothPhaseFieldOn_iff 1 W ξG).mp hξG with ⟨hξG1, _, _, _⟩
  let φ : Space3 → ℝ := fun y ↦
    ⟪ψ.1 y, ξF.1 y⟫ + ψ.2.1 y * ξF.2.1 y + ψ.2.2.1 y * ξF.2.2.1 y + ψ.2.2.2 y * ξF.2.2.2 y
  have hφ_cd : ContDiffOn ℝ 1 φ W :=
    (((hψ1.inner ℝ hξF1).add (hψ2.mul hξF2)).add (hψ3.mul hξF3)).add (hψ4.mul hξF4)
  rcases (continuousPhaseFieldOn_iff W _).mp (continuousPhaseFieldOn_geHamiltonianField hW hψ hξG)
    with ⟨hH1, hH2, hH3, hH4⟩
  let g1 : Space3 → ℝ := fun x ↦
    ⟪(geHamiltonianField ψ ξG).1 x, ξF.1 x⟫ +
      (geHamiltonianField ψ ξG).2.1 x * ξF.2.1 x +
      (geHamiltonianField ψ ξG).2.2.1 x * ξF.2.2.1 x +
      (geHamiltonianField ψ ξG).2.2.2 x * ξF.2.2.2 x
  have hg1_int : IntegrableOn g1 Ω volume :=
    ((((hH1.inner hξF1.continuousOn).add (hH2.mul hξF2.continuousOn)).add
      (hH3.mul hξF3.continuousOn)).add
      (hH4.mul hξF4.continuousOn)).mono hsub |>.integrableOn_compact hΩ.isCompact
  have hdiv_int : IntegrableOn (fun x ↦ TauCeti.PDE.divVec (φ • ξG.1) x) Ω volume :=
    ((continuousOn_divVec_of_contDiffOn hW (hφ_cd.smul hξG1)).mono hsub).integrableOn_compact
      hΩ.isCompact
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub (hφ_cd.smul hξG1)
  have hsurf : ∫ x, ⟪(φ • ξG.1) x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
      ∂TauCeti.PDE.surfaceMeasure Ω = 0 := by
    have hzero : ∀ x : Space3,
        ⟪(φ • ξG.1) x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0 := fun x ↦ by
      change ⟪φ x • ξG.1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0
      by_cases hx : x ∈ frontier Ω
      · rw [real_inner_smul_left, hbc x hx, mul_zero]
      · have hx' : x ∉ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
        rw [TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier hx', inner_zero_right]
    rw [integral_congr_ae (Filter.Eventually.of_forall hzero)]; simp
  have hsmul_eq : (fun y ↦ φ y • ξG.1 y) = φ • ξG.1 := by ext y; rfl
  have heq : ∀ x ∈ Ω, geBracketDensity ψ ξF ξG x =
      g1 x + TauCeti.PDE.divVec (φ • ξG.1) x := fun x hx ↦ by
    rw [← hsmul_eq]
    exact geBracketDensity_ibp_pointwise
      (smoothPhaseFieldOn_one_differentiableAt hW hψ (hsub hx))
      (smoothPhaseFieldOn_one_differentiableAt hW hξF (hsub hx))
      (smoothPhaseFieldOn_one_differentiableAt hW hξG (hsub hx)).1
  rw [geBracketFromDerivs_def, setIntegral_congr_fun hΩ.isClosed.measurableSet heq,
    integral_add hg1_int hdiv_int, hgg, hsurf, add_zero, l2Pairing_def]

end

end Papers.arxiv_2402_11116
