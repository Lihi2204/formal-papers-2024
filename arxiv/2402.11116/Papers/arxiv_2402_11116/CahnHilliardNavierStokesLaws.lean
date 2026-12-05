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

public import Papers.arxiv_2402_11116.CahnHilliardNavierStokes

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# CHNS Metriplectic 2-Bracket, Thermodynamic Laws, and Joint Non-Vacuity Witness

Sections 3.3–3.4 (`\label{ssec:chns4MB}`, lines 1573–1610) of
`arXiv:2402.11116v1` under standard Lean axioms:

1. **CHNS metriplectic 2-bracket** (`\eqref{4BDICHNSS}`): `chnsTwoBracketDensity`,
   `chnsTwoBracketFromDerivs`, `chnsTwoBracket`, its reduction to the 4-bracket
   `chnsTwoBracket_eq_fourBracket`, `chnsTwoBracket_eq_fourBracket_chnsHamiltonian`, symmetry
   `chnsTwoBracket_symm`, Hamiltonian degeneracy `chnsTwoBracket_hamiltonian_right`, and diagonal
   nonnegativity `chnsTwoBracket_self_nonneg`.
2. **Thermodynamic laws & Helmholtz evolution** (`\eqref{dots3}`, `\eqref{4BDICHNSS}`):
   `chns_first_law`, `chns_second_law_fromDerivs`, `chns_second_law`,
   `chns_twoBracket_evolution_eq`, `chns_helmholtz_first_law`, and `chns_helmholtz_second_law`.
3. **Joint intended-domain non-vacuity witness** on `closedBall 0 1 ⊆ ball 0 2`:
   `chnsWitnessDomain`, `chnsWitnessCompact`, `chnsWitnessAniso`, `chnsWitnessInternalEnergy`,
   `chnsWitnessState`, and `chnsWitness_regularity` establishing `IsCompactSmoothDomain`, `C⁵`
   regularity, positive density and temperature, no-penetration boundary condition, variational
   derivatives, First Law, Casimir invariance, and strict Second Law positivity for `a ∈ {0, 1}`.

## Main declarations

- `Papers.arxiv_2402_11116.chnsTwoBracket`,
  `Papers.arxiv_2402_11116.chnsTwoBracket_eq_fourBracket`,
  `Papers.arxiv_2402_11116.chnsTwoBracket_eq_fourBracket_chnsHamiltonian`,
  `Papers.arxiv_2402_11116.chnsTwoBracket_symm`,
  `Papers.arxiv_2402_11116.chnsTwoBracket_hamiltonian_right`,
  `Papers.arxiv_2402_11116.chnsTwoBracket_self_nonneg`
- `Papers.arxiv_2402_11116.chns_first_law`,
  `Papers.arxiv_2402_11116.chns_second_law_fromDerivs`,
  `Papers.arxiv_2402_11116.chns_second_law`,
  `Papers.arxiv_2402_11116.chns_twoBracket_evolution_eq`,
  `Papers.arxiv_2402_11116.chns_helmholtz_first_law`,
  `Papers.arxiv_2402_11116.chns_helmholtz_second_law`
- `Papers.arxiv_2402_11116.chnsWitnessDomain`,
  `Papers.arxiv_2402_11116.chnsWitnessCompact`,
  `Papers.arxiv_2402_11116.chnsWitnessAniso`,
  `Papers.arxiv_2402_11116.chnsWitnessInternalEnergy`,
  `Papers.arxiv_2402_11116.chnsWitnessState`,
  `Papers.arxiv_2402_11116.chnsWitness_regularity`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`):
  - `\label{dots3}` (lines 1573–1582).
  - `\label{ssec:chns2MB}`, `\label{4BDICHNSS}` (lines 1587–1610).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

private lemma inner_clm_comm_of_adjoint_eq {A : Space3 →L[ℝ] Space3} (hA : A.adjoint = A)
    (u w : Space3) : ⟪u, A w⟫ = ⟪w, A u⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, hA, real_inner_comm]

private lemma gradient_const_apply (c : ℝ) (x : Space3) : ∇ (fun _ : Space3 ↦ c) x = 0 :=
  ext_inner_right ℝ fun _ ↦ by rw [inner_gradient_left]; simp

private lemma chnsChainRuleDeriv_eqOn_of_eqOn {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (ψHat : PhaseSpace) {ξ₁ ξ₂ : PhaseSpace}
    (hξ : ∀ x ∈ Ω, ξ₁.1 x = ξ₂.1 x ∧ ξ₁.2.1 x = ξ₂.2.1 x ∧
      ξ₁.2.2.1 x = ξ₂.2.2.1 x ∧ ξ₁.2.2.2 x = ξ₂.2.2.2 x) :
    ∀ x ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).1 x = (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).1 x
      ∧ (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).2.1 x = (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).2.1 x
      ∧ (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).2.2.1 x =
          (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).2.2.1 x
      ∧ (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).2.2.2 x =
          (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).2.2.2 x := fun x hx ↦ by
  have hdiv := divVec_congr_eventuallyEq3 (F₁ := chnsCapFlux a lam_s Γ ψHat ξ₁.2.2.2)
    (F₂ := chnsCapFlux a lam_s Γ ψHat ξ₂.2.2.2) (eventually_of_mem (hΩ.mem_nhds hx)
      fun y hy ↦ by simp only [chnsCapFlux_apply, (hξ y hy).2.2.2])
  rcases hξ x hx with ⟨e1, e2, e3, e4⟩
  simp only [chnsChainRuleDeriv_eq_flux]; exact ⟨e1, by rw [e2, e4, hdiv], by rw [e3, hdiv], e4⟩

/-! ### 1. CHNS Metriplectic 2-Bracket (`\eqref{4BDICHNSS}`, `main.tex:1590–1609`) -/

/-- Pointwise integrand density of the CHNS metriplectic 2-bracket `(F, G)^a_{H^a}`
(`\eqref{4BDICHNSS}`). -/
def chnsTwoBracketDensity (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat : PhaseSpace) (x : Space3) (ξF ξG : PhaseSpace) : ℝ :=
  (1 / T x) * (
    frobeniusInner (T x • fderiv ℝ ξF.1 x - ξF.2.2.2 x • fderiv ℝ v x)
      (viscousStress (η x) (ζ x) (T x • fderiv ℝ ξG.1 x - ξG.2.2.2 x • fderiv ℝ v x)) +
    (1 / T x) * ⟪T x • ∇ ξF.2.2.2 x - ξF.2.2.2 x • ∇ T x,
      κ x (T x • ∇ ξG.2.2.2 x - ξG.2.2.2 x • ∇ T x)⟫ +
    ⟪T x • chnsChemOp a lam_s Γ ψHat ξF x - ξF.2.2.2 x • ∇ μ x,
      D x (T x • chnsChemOp a lam_s Γ ψHat ξG x - ξG.2.2.2 x • ∇ μ x)⟫)

theorem chnsTwoBracketDensity_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat : PhaseSpace) (x : Space3) (ξF ξG : PhaseSpace) :
    chnsTwoBracketDensity η ζ κ D T v μ a lam_s Γ ψHat x ξF ξG =
      (1 / T x) * (
        frobeniusInner (T x • fderiv ℝ ξF.1 x - ξF.2.2.2 x • fderiv ℝ v x)
          (viscousStress (η x) (ζ x) (T x • fderiv ℝ ξG.1 x - ξG.2.2.2 x • fderiv ℝ v x)) +
        (1 / T x) * ⟪T x • ∇ ξF.2.2.2 x - ξF.2.2.2 x • ∇ T x,
          κ x (T x • ∇ ξG.2.2.2 x - ξG.2.2.2 x • ∇ T x)⟫ +
        ⟪T x • chnsChemOp a lam_s Γ ψHat ξF x - ξF.2.2.2 x • ∇ μ x,
          D x (T x • chnsChemOp a lam_s Γ ψHat ξG x - ξG.2.2.2 x • ∇ μ x)⟫) := by rfl

/-- CHNS metriplectic 2-bracket evaluated on two variational derivative fields. -/
def chnsTwoBracketFromDerivs (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ)
    (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξF ξG : PhaseSpace) : ℝ :=
  ∫ x in Ω, chnsTwoBracketDensity η ζ κ D T v μ a lam_s Γ ψHat x ξF ξG

theorem chnsTwoBracketFromDerivs_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ)
    (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξF ξG : PhaseSpace) :
    chnsTwoBracketFromDerivs Ω η ζ κ D T v μ a lam_s Γ ψHat ξF ξG =
      ∫ x in Ω, chnsTwoBracketDensity η ζ κ D T v μ a lam_s Γ ψHat x ξF ξG := by rfl

/-- CHNS metriplectic 2-bracket `(F, G)^a_{H^a}` (`\eqref{4BDICHNSS}`). -/
def chnsTwoBracket (Ω : Set Space3) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (F G : PhaseSpace → ℝ) (ψHat : PhaseSpace) : ℝ :=
  chnsTwoBracketFromDerivs Ω η ζ κ D T v μ a lam_s Γ ψHat
    (variationalDeriv Ω F ψHat) (variationalDeriv Ω G ψHat)

theorem chnsTwoBracket_def (Ω : Set Space3) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (F G : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ F G ψHat =
      chnsTwoBracketFromDerivs Ω η ζ κ D T v μ a lam_s Γ ψHat
        (variationalDeriv Ω F ψHat) (variationalDeriv Ω G ψHat) := by rfl

/-- Reduction `(F, G)^a_{H^a} = (F, H^a; G, H^a)^a` (`\eqref{4BDICHNSS}`) on open `Ω` whenever
`H` has variational derivative `ξH` whose chain-rule derivative has components `(v, _, μ, T)`. -/
theorem chnsTwoBracket_eq_fourBracket {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ)
    {a lam_s : ℝ} {Γ : Space3 → ℝ} {H : PhaseSpace → ℝ} {ψHat ξH : PhaseSpace}
    (hH : HasVariationalDerivOn Ω H ψHat ξH)
    (hξH : ∀ x ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x = T x)
    (F G : PhaseSpace → ℝ) :
    chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ F G ψHat =
      chnsFourBracket Ω η ζ κ D T a lam_s Γ F H G H ψHat := by
  have hHcr := chnsChainRuleDeriv_eqOn_of_eqOn (a := a) (lam_s := lam_s) (Γ := Γ) hΩ ψHat
    (hH.variationalDeriv_eq_on hΩ)
  rw [chnsTwoBracket_def, chnsTwoBracketFromDerivs_def, chnsFourBracket_def,
    chnsFourBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hnh := hΩ.mem_nhds hx
  have hv_eq : (variationalDeriv Ω H ψHat).1 =ᶠ[𝓝 x] v := eventually_of_mem hnh fun y hy ↦ by
    have h1 := (hHcr y hy).1; rw [chnsChainRuleDeriv_apply] at h1
    exact h1.trans (hξH y hy).1
  have hT_eq : (variationalDeriv Ω H ψHat).2.2.2 =ᶠ[𝓝 x] T := eventually_of_mem hnh fun y hy ↦ by
    have h4 := (hHcr y hy).2.2.2; rw [chnsChainRuleDeriv_apply] at h4
    exact h4.trans (hξH y hy).2.2
  have hμ_eq : (chnsChainRuleDeriv a lam_s Γ ψHat (variationalDeriv Ω H ψHat)).2.2.1 =ᶠ[𝓝 x] μ :=
    eventually_of_mem hnh fun y hy ↦ (hHcr y hy).2.2.1.trans (hξH y hy).2.1
  rw [chnsTwoBracketDensity_def, chnsFourBracketDensity_def, chnsChemOp_eq_grad_chainRuleDeriv
    (ξF := variationalDeriv Ω H ψHat), hT_eq.eq_of_nhds, hv_eq.fderiv_eq,
    gradient_congr_eventuallyEq hT_eq, gradient_congr_eventuallyEq hμ_eq]

/-- Specialization of `chnsTwoBracket_eq_fourBracket` to `H^a = chnsHamiltonian a λ_u Γ u Ω` with
`v = (δH^a/δψ̂)_m`, `T = (δH^a/δψ̂)_{σ̂}`, and
`μ^a_Γ = chnsChemPot a Γ (chnsLamF λ_u λ_s) T u ψ̂`. -/
theorem chnsTwoBracket_eq_fourBracket_chnsHamiltonian {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (F G : PhaseSpace → ℝ) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ F G ψHat =
      chnsFourBracket Ω η ζ κ D T a lam_s Γ F H G H ψHat := by
  intro H v T μ
  have hH := hasVariationalDerivOn_chnsHamiltonian hΩ hψ hρ (hu.of_le (by norm_num)) hΓ he_int
    hcap_int
  have hμ := chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ hρ hu hΓ
  exact chnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH (fun x hx ↦
    ⟨by rw [chnsChainRuleDeriv_apply], hμ x hx, by rw [chnsChainRuleDeriv_apply]⟩) F G

/-- Symmetry `(F, G)^a_{H^a} = (G, F)^a_{H^a}` for self-adjoint `κ, D`. -/
theorem chnsTwoBracket_symm {Ω : Set Space3} (hΩ : MeasurableSet Ω) (η ζ : Space3 → ℝ)
    {κ D : Space3 → Space3 →L[ℝ] Space3} (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ)
    (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (hκ : ∀ x ∈ Ω, (κ x).adjoint = κ x) (hD : ∀ x ∈ Ω, (D x).adjoint = D x)
    (F G : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ F G ψHat =
      chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ G F ψHat := by
  rw [chnsTwoBracket_def, chnsTwoBracketFromDerivs_def, chnsTwoBracket_def,
    chnsTwoBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  simp only [chnsTwoBracketDensity_def, frobeniusInner_viscousStress_comm,
    inner_clm_comm_of_adjoint_eq (hκ x hx), inner_clm_comm_of_adjoint_eq (hD x hx)]

/-- Hamiltonian degeneracy `(F, H)^a_H = 0` on open `Ω`. -/
theorem chnsTwoBracket_hamiltonian_right {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ)
    {a lam_s : ℝ} {Γ : Space3 → ℝ} {H : PhaseSpace → ℝ} {ψHat ξH : PhaseSpace}
    (hH : HasVariationalDerivOn Ω H ψHat ξH)
    (hξH : ∀ x ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x = T x)
    (F : PhaseSpace → ℝ) :
    chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ F H ψHat = 0 := by
  rw [chnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH hξH]
  linarith [chnsFourBracket_antisymm_second Ω η ζ κ D T a lam_s Γ F H H H ψHat]

/-- Diagonal nonnegativity `0 ≤ (F, F)^a_{H^a}`. -/
theorem chnsTwoBracket_self_nonneg {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {T : Space3 → ℝ}
    (v : Space3 → Space3) (μ : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (hT : ∀ x ∈ Ω, 0 < T x) (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, κ x w⟫) (hD : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, D x w⟫)
    (F : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    0 ≤ chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ F F ψHat := by
  rw [chnsTwoBracket_def, chnsTwoBracketFromDerivs_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ ?_
  rw [chnsTwoBracketDensity_def]
  exact mul_nonneg (one_div_nonneg.mpr (hT x hx).le) (add_nonneg (add_nonneg
    (frobeniusInner_viscousStress_nonneg (hη x hx) (hζ x hx) _)
    (mul_nonneg (one_div_nonneg.mpr (hT x hx).le) (hκ x hx _))) (hD x hx _))

/-! ### 2. CHNS First Law, Second Law (`\eqref{dots3}`), and Helmholtz Laws -/

/-- First Law of thermodynamics for the CHNS metriplectic system:
`{H^a, H^a}^a + (H^a, H^a; S^a, H^a)^a = 0`. -/
theorem chns_first_law (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set Space3) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (ψHat : PhaseSpace) :
    chnsPoissonBracket a lam_s Γ Ω (chnsHamiltonian a lam_u Γ u Ω)
        (chnsHamiltonian a lam_u Γ u Ω) ψHat +
      chnsFourBracket Ω η ζ κ D T a lam_s Γ (chnsHamiltonian a lam_u Γ u Ω)
        (chnsHamiltonian a lam_u Γ u Ω) (chnsEntropy a lam_s Γ Ω)
        (chnsHamiltonian a lam_u Γ u Ω) ψHat = 0 := by
  rw [chnsPoissonBracket_self, chnsFourBracket_first_law, add_zero]

/-- Derivative-level CHNS Second Law (`\eqref{dots3}`): evaluating the 4-bracket on
`chnsEntropyDeriv` and `ξH` with `(chnsChainRuleDeriv ... ξH) = (v, _, μ, T)` yields the
nonnegative entropy production integral `∫_Ω gnsEntropyProd η ζ κ D T v μ`. -/
theorem chns_second_law_fromDerivs {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {T : Space3 → ℝ}
    {v : Space3 → Space3} {μ : Space3 → ℝ} {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {ψHat ξH : PhaseSpace}
    (hξH : ∀ x ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x = T x)
    (hT : ∀ x ∈ Ω, 0 < T x) (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, κ x w⟫) (hD : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, D x w⟫) :
    chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat
        (chnsEntropyDeriv a lam_s Γ ψHat) ξH (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
        ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x ∧
      0 ≤ ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x := by
  have heq : chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat
        (chnsEntropyDeriv a lam_s Γ ψHat) ξH (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
      ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x := by
    rw [chnsFourBracketFromDerivs_eq_gns, gnsFourBracketFromDerivs_def,
      chnsChainRuleDeriv_chnsEntropyDeriv]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hU := hΩ.mem_nhds hx
    rw [gnsFourBracketDensity_def, gnsEntropyProd_apply,
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem hU fun y hy ↦ (hξH y hy).1),
      gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hξH y hy).2.1),
      gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hξH y hy).2.2)]
    dsimp only
    have hfd0 : fderiv ℝ (0 : Space3 → Space3) x = 0 := by simp
    rw [hfd0, show ∇ (0 : Space3 → ℝ) x = 0 from gradient_const_apply 0 x,
      show ∇ (1 : Space3 → ℝ) x = 0 from gradient_const_apply 1 x, Pi.one_apply]
    simp only [smul_zero, zero_sub, one_smul, (neg_one_smul ℝ (fderiv ℝ v x)).symm,
      viscousStress_smul, frobeniusInner_smul_left, frobeniusInner_smul_right, map_neg,
      inner_neg_left, inner_neg_right]; ring
  exact ⟨heq, setIntegral_nonneg hΩ.measurableSet fun x hx ↦
    gnsEntropyProd_nonneg (hT x hx) (hη x hx) (hζ x hx) (hκ x hx) (hD x hx)⟩

/-- CHNS Second Law (`\eqref{dots3}`, `main.tex:1573–1582`):
`{S^a, H^a}^a + (S^a, H^a; S^a, H^a)^a = (S^a, S^a)^a_{H^a} = ∫_Ω ṡ^{prod} ≥ 0`. -/
theorem chns_second_law {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    (hT : ∀ x ∈ Ω, 0 < (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x)
    (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, κ x w⟫) (hD : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, D x w⟫) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let S := chnsEntropy a lam_s Γ Ω
    let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    (chnsPoissonBracket a lam_s Γ Ω S H ψHat +
        chnsFourBracket Ω η ζ κ D T a lam_s Γ S H S H ψHat =
      chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ S S ψHat) ∧
      (chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ S S ψHat =
        ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x) ∧
      0 ≤ ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x := by
  intro H S v T μ
  have hH := hasVariationalDerivOn_chnsHamiltonian hΩ hψ hρ (hu.of_le (by norm_num)) hΓ he_int
    hcap_u_int
  have hS := hasVariationalDerivOn_chnsEntropy hΩ hψ hρ hΓ hσ_int hcap_s_int
  have hμ := chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ hρ hu hΓ
  have hξH : ∀ x ∈ Ω,
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.2 x = T x :=
    fun x hx ↦ ⟨by rw [chnsChainRuleDeriv_apply], hμ x hx, by rw [chnsChainRuleDeriv_apply]⟩
  have hSH : chnsPoissonBracket a lam_s Γ Ω S H ψHat = 0 := by
    rw [chnsPoissonBracket_skew, chnsPoissonBracket_chnsEntropy_right hΩ hψ hρ hΓ hσ_int
      hcap_s_int hH, neg_zero]
  have h1 : chnsPoissonBracket a lam_s Γ Ω S H ψHat +
      chnsFourBracket Ω η ζ κ D T a lam_s Γ S H S H ψHat =
      chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ S S ψHat := by
    rw [hSH, zero_add, chnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH hξH]
  rcases chns_second_law_fromDerivs hΩ hξH hT hη hζ hκ hD with ⟨h2', h3⟩
  have h2 : chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ S S ψHat =
      ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x := by
    rw [chnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH hξH,
      chnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T a lam_s Γ hS hH hS hH, h2']
  exact ⟨h1, h2, h3⟩

private lemma chns_helmholtz_evolution_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    (𝒯 : ℝ) {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψHat ξo) :
    chnsPoissonBracket a lam_s Γ Ω o
        (helmholtzFunctional (chnsHamiltonian a lam_u Γ u Ω) (chnsEntropy a lam_s Γ Ω) 𝒯) ψHat -
      chnsTwoBracket Ω η ζ κ D (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
        (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
        (chnsChemPot a Γ (chnsLamF lam_u lam_s)
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 u ψHat)
        a lam_s Γ o
        (helmholtzFunctional (chnsHamiltonian a lam_u Γ u Ω) (chnsEntropy a lam_s Γ Ω) 𝒯) ψHat =
      chnsPoissonBracket a lam_s Γ Ω o (chnsHamiltonian a lam_u Γ u Ω) ψHat +
        𝒯 * chnsFourBracket Ω η ζ κ D (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 a lam_s Γ
          o (chnsHamiltonian a lam_u Γ u Ω) (chnsEntropy a lam_s Γ Ω)
          (chnsHamiltonian a lam_u Γ u Ω) ψHat := by
  set H := chnsHamiltonian a lam_u Γ u Ω
  set S := chnsEntropy a lam_s Γ Ω
  set ℱ := helmholtzFunctional H S 𝒯
  set v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
  set T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
  set μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
  let ξH := chnsHamiltonianDeriv a lam_u Γ u ψHat
  let ξS := chnsEntropyDeriv a lam_s Γ ψHat
  have hH := hasVariationalDerivOn_chnsHamiltonian hΩ hψ hρ (hu.of_le (by norm_num)) hΓ he_int
    hcap_u_int
  have hS := hasVariationalDerivOn_chnsEntropy hΩ hψ hρ hΓ hσ_int hcap_s_int
  have hℱ_fun : ℱ = fun φ ↦ H φ + (-𝒯) * S φ := by
    ext φ; simp [ℱ, S, helmholtzFunctional_apply, sub_eq_add_neg]
  have hℱ : HasVariationalDerivOn Ω ℱ ψHat (ξH + (-𝒯) • ξS) := by
    rw [hℱ_fun]; exact hH.add hΩ (hS.const_smul Ω (-𝒯))
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hT_cd : ContDiffOn ℝ 1 ξH.2.2.2 Ω :=
    ((smoothPhaseFieldOn_iff 1 Ω _).mp (smoothPhaseFieldOn_geHamiltonianDeriv
      (smoothPhaseFieldOn_of_le (by norm_num) hψ) hρ hu)).2.2.2.congr fun x _ ↦ by
      rw [chnsHamiltonianDeriv_snd_snd_snd, geHamiltonianDeriv_snd_snd_snd]
  have hFH := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq hT_cd
  have hFS := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq (contDiffOn_const (c := (1 : ℝ)))
  have hξS_1 : ξS.1 = 0 := funext fun x ↦ by simp [ξS, chnsEntropyDeriv_apply]
  have hξS_4 : ξS.2.2.2 = fun _ ↦ (1 : ℝ) := funext fun x ↦ by simp [ξS, chnsEntropyDeriv_apply]
  have hfc : chnsCapFlux a lam_s Γ ψHat (ξH + (-𝒯) • ξS).2.2.2 = fun y ↦
      chnsCapFlux a lam_s Γ ψHat ξH.2.2.2 y + (-𝒯) • chnsCapFlux a lam_s Γ ψHat (fun _ ↦ 1) y :=
    funext fun y ↦ by
      simp only [chnsCapFlux_apply, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hξS_4, smul_smul, ← add_smul]
      exact congr_arg (· • _) (by ring)
  have hcrℱ : ∀ x ∈ Ω,
      (chnsChainRuleDeriv a lam_s Γ ψHat (ξH + (-𝒯) • ξS)).1 x =
        (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat (ξH + (-𝒯) • ξS)).2.1 x =
        (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.1 x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat (ξH + (-𝒯) • ξS)).2.2.1 x =
        (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat (ξH + (-𝒯) • ξS)).2.2.2 x =
        (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x + (-𝒯) := fun x hx ↦ by
    have hU := hΩ.mem_nhds hx
    have hFHd := (hFH.contDiffAt hU).differentiableAt one_ne_zero
    have hFSd := (hFS.contDiffAt hU).differentiableAt one_ne_zero
    have hFSs : DifferentiableAt ℝ (fun y ↦ (-𝒯) • chnsCapFlux a lam_s Γ ψHat (fun _ ↦ 1) y) x :=
      hFSd.const_smul (-𝒯)
    have hdiv : TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat (ξH + (-𝒯) • ξS).2.2.2) x =
        TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξH.2.2.2) x +
        (-𝒯) * TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat (fun _ ↦ 1)) x := by
      rw [hfc, TauCeti.PDE.divVec_add hFHd hFSs, divVec_const_smul_apply (-𝒯) hFSd]
    have hS0 := chnsChainRuleDeriv_chnsEntropyDeriv a lam_s Γ ψHat
    have hS2 : (chnsChainRuleDeriv a lam_s Γ ψHat ξS).2.1 x = 0 := by rw [hS0]; rfl
    have hS3 : (chnsChainRuleDeriv a lam_s Γ ψHat ξS).2.2.1 x = 0 := by rw [hS0]; rfl
    rw [chnsChainRuleDeriv_eq_flux] at hS2 hS3; dsimp only at hS2 hS3
    rw [hξS_4] at hS2 hS3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [chnsChainRuleDeriv_eq_flux, Prod.fst_add, Prod.smul_fst, hξS_1, smul_zero,
        add_zero]
    · simp only [chnsChainRuleDeriv_eq_flux, hdiv]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hξS_4]
      linear_combination (-𝒯) * hS2
    · simp only [chnsChainRuleDeriv_eq_flux, hdiv]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination (-𝒯) * hS3
    · simp only [chnsChainRuleDeriv_eq_flux, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hξS_4]; ring
  have hPB : chnsPoissonBracket a lam_s Γ Ω o ℱ ψHat = chnsPoissonBracket a lam_s Γ Ω o H ψHat := by
    rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ ho hℱ,
      chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ ho hH,
      chnsBracketFromDerivs_eq_geBracketFromDerivs, chnsBracketFromDerivs_eq_geBracketFromDerivs,
      geBracketFromDerivs_def, geBracketFromDerivs_def]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hU := hΩ.mem_nhds hx
    have hgrad4 : ∇ (chnsChainRuleDeriv a lam_s Γ ψHat (ξH + (-𝒯) • ξS)).2.2.2 x =
        ∇ (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x := by
      rw [gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcrℱ y hy).2.2.2)]
      exact ext_inner_right ℝ fun w ↦ by rw [inner_gradient_left, inner_gradient_left,
        fderiv_add_const]
    rw [geBracketDensity_apply, geBracketDensity_apply, (hcrℱ x hx).1,
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem hU fun y hy ↦ (hcrℱ y hy).1),
      gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcrℱ y hy).2.1),
      gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcrℱ y hy).2.2.1), hgrad4]
  have hμ := chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ hρ hu hΓ
  have hξH : ∀ x ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x = T x :=
    fun x hx ↦ ⟨by rw [chnsChainRuleDeriv_apply], hμ x hx, by rw [chnsChainRuleDeriv_apply]⟩
  have hTB : -chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ o ℱ ψHat =
      𝒯 * chnsFourBracket Ω η ζ κ D T a lam_s Γ o H S H ψHat := by
    rw [chnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH hξH,
      chnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T a lam_s Γ ho hH hℱ hH,
      chnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T a lam_s Γ ho hH hS hH,
      chnsFourBracketFromDerivs_eq_gns, chnsFourBracketFromDerivs_eq_gns,
      chnsChainRuleDeriv_chnsEntropyDeriv, gnsFourBracketFromDerivs_def,
      gnsFourBracketFromDerivs_def, ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hU := hΩ.mem_nhds hx
    have hgrad4 : ∇ (chnsChainRuleDeriv a lam_s Γ ψHat (ξH + (-𝒯) • ξS)).2.2.2 x =
        ∇ (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x := by
      rw [gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcrℱ y hy).2.2.2)]
      exact ext_inner_right ℝ fun w ↦ by rw [inner_gradient_left, inner_gradient_left,
        fderiv_add_const]
    rw [gnsFourBracketDensity_def, gnsFourBracketDensity_def, (hcrℱ x hx).2.2.2,
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem hU fun y hy ↦ (hcrℱ y hy).1),
      gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcrℱ y hy).2.2.1), hgrad4]
    dsimp only
    rw [show fderiv ℝ (0 : Space3 → Space3) x = 0 by simp,
      show ∇ (0 : Space3 → ℝ) x = 0 from gradient_const_apply 0 x,
      show ∇ (1 : Space3 → ℝ) x = 0 from gradient_const_apply 1 x, Pi.one_apply]
    set A := fderiv ℝ (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x
    set b := ∇ (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x
    set c := ∇ (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x
    set t := (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x
    rw [show t • A - (t + -𝒯) • A = 𝒯 • A by rw [← sub_smul]; congr 1; ring,
      show t • b - (t + -𝒯) • b = 𝒯 • b by rw [← sub_smul]; congr 1; ring,
      show t • c - (t + -𝒯) • c = 𝒯 • c by rw [← sub_smul]; congr 1; ring,
      show t • (0 : Space3 →L[ℝ] Space3) - (1 : ℝ) • A = (-1 : ℝ) • A by simp,
      show t • (0 : Space3) - (1 : ℝ) • b = (-1 : ℝ) • b by simp,
      show t • (0 : Space3) - (1 : ℝ) • c = (-1 : ℝ) • c by simp]
    simp only [viscousStress_smul, frobeniusInner_smul_right, map_smul, real_inner_smul_right]; ring
  linarith

/-- Equivalence between the CHNS metriplectic 2-bracket evolution `{o, ℱ}^a - (o, ℱ)^a_{H^a}` at
unit global temperature `𝒯 = 1` and the 4-bracket evolution `{o, H^a}^a + (o, H^a; S^a, H^a)^a`. -/
theorem chns_twoBracket_evolution_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψHat ξo) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let S := chnsEntropy a lam_s Γ Ω
    let ℱ := helmholtzFunctional H S 1
    let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    chnsPoissonBracket a lam_s Γ Ω o ℱ ψHat - chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ o ℱ ψHat =
      chnsPoissonBracket a lam_s Γ Ω o H ψHat +
        chnsFourBracket Ω η ζ κ D T a lam_s Γ o H S H ψHat := by
  simpa only [one_mul] using chns_helmholtz_evolution_eq hΩ η ζ κ D hψ hρ hu hΓ he_int hcap_u_int
    hσ_int hcap_s_int 1 ho

/-- CHNS Helmholtz binary-bracket First Law: `{H^a, ℱ}^a - (H^a, ℱ)^a_{H^a} = 0` for
`ℱ = H^a - 𝒯 S^a`. -/
theorem chns_helmholtz_first_law {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume) (𝒯 : ℝ) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let S := chnsEntropy a lam_s Γ Ω
    let ℱ := helmholtzFunctional H S 𝒯
    let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    chnsPoissonBracket a lam_s Γ Ω H ℱ ψHat -
      chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ H ℱ ψHat = 0 := by
  intro H S ℱ v T μ
  have hH := hasVariationalDerivOn_chnsHamiltonian hΩ hψ hρ (hu.of_le (by norm_num)) hΓ he_int
    hcap_u_int
  rw [chns_helmholtz_evolution_eq hΩ η ζ κ D hψ hρ hu hΓ he_int hcap_u_int hσ_int hcap_s_int 𝒯 hH,
    chnsPoissonBracket_self, chnsFourBracket_first_law, mul_zero, add_zero]

/-- CHNS Helmholtz binary-bracket Second Law: `{S^a, ℱ}^a - (S^a, ℱ)^a_{H^a} = 𝒯 (S^a, S^a)^a_{H^a}
≥ 0` for `ℱ = H^a - 𝒯 S^a` when `0 ≤ 𝒯`, `0 < T`, `0 ≤ η, ζ`, and `κ, D` are PSD. -/
theorem chns_helmholtz_second_law {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯)
    (hT : ∀ x ∈ Ω, 0 < (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x)
    (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, κ x w⟫) (hD : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, D x w⟫) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let S := chnsEntropy a lam_s Γ Ω
    let ℱ := helmholtzFunctional H S 𝒯
    let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    chnsPoissonBracket a lam_s Γ Ω S ℱ ψHat - chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ S ℱ ψHat =
        𝒯 * chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ S S ψHat ∧
      0 ≤ 𝒯 * chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ S S ψHat := by
  intro H S ℱ v T μ
  have hH := hasVariationalDerivOn_chnsHamiltonian hΩ hψ hρ (hu.of_le (by norm_num)) hΓ he_int
    hcap_u_int
  have hS := hasVariationalDerivOn_chnsEntropy hΩ hψ hρ hΓ hσ_int hcap_s_int
  have hμ := chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ hρ hu hΓ
  have hξH : ∀ x ∈ Ω,
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.2 x = T x :=
    fun x hx ↦ ⟨by rw [chnsChainRuleDeriv_apply], hμ x hx, by rw [chnsChainRuleDeriv_apply]⟩
  have hSH : chnsPoissonBracket a lam_s Γ Ω S H ψHat = 0 := by
    rw [chnsPoissonBracket_skew, chnsPoissonBracket_chnsEntropy_right hΩ hψ hρ hΓ hσ_int
      hcap_s_int hH, neg_zero]
  refine ⟨?_, mul_nonneg h𝒯 (chnsTwoBracket_self_nonneg hΩ.measurableSet v μ a lam_s Γ hT hη hζ hκ
    hD S ψHat)⟩
  rw [chns_helmholtz_evolution_eq hΩ η ζ κ D hψ hρ hu hΓ he_int hcap_u_int hσ_int hcap_s_int 𝒯 hS,
    hSH, zero_add, chnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH hξH]

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness (`closedBall 0 1 ⊆ ball 0 2`) -/

/-- Open ambient ball `B(0, 2) ⊂ ℝ³` for the CHNS non-vacuity witness. -/
def chnsWitnessDomain : Set Space3 := Metric.ball (0 : Space3) 2

theorem chnsWitnessDomain_def : chnsWitnessDomain = Metric.ball (0 : Space3) 2 := by rfl

/-- Compact smooth-boundary unit ball `B̄(0, 1) ⊂ B(0, 2)` for the CHNS witness. -/
def chnsWitnessCompact : Set Space3 := Metric.closedBall (0 : Space3) 1

theorem chnsWitnessCompact_def : chnsWitnessCompact = Metric.closedBall (0 : Space3) 1 := by rfl

/-- Anisotropic quadratic norm `Γ(p) = √(p₀² + 4 p₁² + p₂²)` for the CHNS witness. -/
def chnsWitnessAniso : Space3 → ℝ :=
  fun p ↦ Real.sqrt (p 0 ^ 2 + 4 * p 1 ^ 2 + p 2 ^ 2)

@[simp, grind =]
theorem chnsWitnessAniso_apply (p : Space3) :
    chnsWitnessAniso p = Real.sqrt (p 0 ^ 2 + 4 * p 1 ^ 2 + p 2 ^ 2) := by rfl

/-- Smooth internal energy `u(ρ, s, c) = s² + ¼(c² - 1)² + 1/ρ` for the CHNS witness. -/
def chnsWitnessInternalEnergy (ρ s c : ℝ) : ℝ :=
  s ^ 2 + (1 / 4 : ℝ) * (c ^ 2 - 1) ^ 2 + 1 / ρ

@[simp, grind =]
theorem chnsWitnessInternalEnergy_apply (ρ s c : ℝ) :
    chnsWitnessInternalEnergy ρ s c = s ^ 2 + (1 / 4 : ℝ) * (c ^ 2 - 1) ^ 2 + 1 / ρ := by rfl

/-- Explicit `C^∞` non-constant CHNS fluid state on `B(0, 2)` with no-penetration velocity on
`∂B̄(0, 1)` and strictly positive density, temperature, and entropy production. -/
def chnsWitnessState : PhaseSpace :=
  (fun x ↦ (2 + x 0 / 4) • ((1 - ⟪x, x⟫) • stdBasis3 0),
   fun x ↦ 2 + x 0 / 4,
   fun x ↦ (2 + x 0 / 4) * (x 0 + x 1 ^ 2 / 4),
   fun x ↦ (2 + x 0 / 4) * (2 + x 2 / 4))

theorem chnsWitnessState_def :
    chnsWitnessState =
      (fun x ↦ (2 + x 0 / 4) • ((1 - ⟪x, x⟫) • stdBasis3 0),
       fun x ↦ 2 + x 0 / 4,
       fun x ↦ (2 + x 0 / 4) * (x 0 + x 1 ^ 2 / 4),
       fun x ↦ (2 + x 0 / 4) * (2 + x 2 / 4)) := by rfl

private lemma witness_coord_abs_le_norm (x : Space3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma witness_rho_gt_on_ball3 {x : Space3} (hx : x ∈ Metric.ball (0 : Space3) 3) :
    (5 / 4 : ℝ) < chnsWitnessState.2.1 x := by
  have h0 : |x 0| < 3 := (witness_coord_abs_le_norm x 0).trans_lt (by simpa using hx)
  have hl : -3 < x 0 := (abs_lt.mp h0).1
  rw [chnsWitnessState_def]; dsimp only; linarith

private lemma witness_temp_eq (ρ s c : ℝ) (hρ : 0 < ρ) :
    tempFromU chnsWitnessInternalEnergy ρ s c = 2 * s := by
  let g : ℝ × ℝ × ℝ → ℝ := fun q ↦ chnsWitnessInternalEnergy q.1 q.2.1 q.2.2
  have hg : HasFDerivAt g
      ((2 * s) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (c * (c ^ 2 - 1)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (-(1 / ρ ^ 2)) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
      (ρ, s, c) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (ρ, s, c) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (ρ, s, c) :=
      hasFDerivAt_snd.fst
    have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (ρ, s, c) :=
      hasFDerivAt_snd.snd
    have hs2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2)
        ((2 * s) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (ρ, s, c) := by
      simpa [pow_one, mul_comm] using h2.pow 2
    have hc4 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (1 / 4 : ℝ) * (q.2.2 ^ 2 - 1) ^ 2)
        ((c * (c ^ 2 - 1)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (ρ, s, c) := by
      have hsq : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2 - 1)
          ((2 * c) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
          (ρ, s, c) := by
        simpa [pow_one, mul_comm] using (h3.pow 2).sub_const 1
      have hp := (hsq.pow 2).const_mul (1 / 4 : ℝ)
      refine hp.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      simp only [smul_apply, comp_apply, coe_snd', smul_eq_mul]; ring
    have hinv : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ 1 / q.1)
        ((-(1 / ρ ^ 2)) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (ρ, s, c) := by
      have hi := (hasDerivAt_inv hρ.ne').comp_hasFDerivAt (ρ, s, c) h1
      refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
        simp [one_div])).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      simp [one_div]
    exact (hs2.add hc4).add hinv
  have hfd := fderiv_internalEnergy_apply (u := chnsWitnessInternalEnergy) hρ.ne'
    hg.differentiableAt (0, 1, 0)
  rw [hg.fderiv] at hfd
  simp only [add_apply, smul_apply, comp_apply, coe_fst', coe_snd', smul_eq_mul, mul_zero, mul_one,
    zero_add, add_zero] at hfd
  exact hfd.symm

private lemma witness_aniso_props :
    IsAnisotropyFunction chnsWitnessAniso ∧ ContDiff ℝ 5 (fun q ↦ chnsWitnessAniso q ^ 2) := by
  let A : Space3 →L[ℝ] Space3 :=
    (innerSL ℝ (stdBasis3 0)).smulRight (stdBasis3 0) +
    (4 : ℝ) • (innerSL ℝ (stdBasis3 1)).smulRight (stdBasis3 1) +
    (innerSL ℝ (stdBasis3 2)).smulRight (stdBasis3 2)
  have hA : ∀ p : Space3, ⟪p, A p⟫ = p 0 ^ 2 + 4 * p 1 ^ 2 + p 2 ^ 2 := fun p ↦ by
    simp only [A, add_apply, smul_apply, smulRight_apply, innerSL_apply_apply, inner_add_right,
      real_inner_smul_right, inner_stdBasis3_left, inner_stdBasis3_right]; ring
  have hpos : ∀ p : Space3, p ≠ 0 → 0 < ⟪p, A p⟫ := fun p hp ↦ by
    rw [hA p]
    by_contra hle; push Not at hle
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    exact hp (by ext i; fin_cases i <;> assumption)
  have hΓeq : chnsWitnessAniso = fun p : Space3 ↦ Real.sqrt ⟪p, A p⟫ :=
    funext fun p ↦ by rw [chnsWitnessAniso_apply, hA p]
  refine ⟨hΓeq ▸ isAnisotropyFunction_quadNorm hpos, ?_⟩
  have hsq : (fun q : Space3 ↦ chnsWitnessAniso q ^ 2) = fun q ↦ q 0 ^ 2 + 4 * q 1 ^ 2 + q 2 ^ 2 :=
    funext fun q ↦ by
      rw [chnsWitnessAniso_apply, Real.sq_sqrt (by positivity)]
  rw [hsq]
  have hc (i : Fin 3) : ContDiff ℝ 5 (fun q : Space3 ↦ q i) := by
    have heq : (fun q : Space3 ↦ q i) = fun q ↦ innerSL ℝ (stdBasis3 i) q :=
      funext fun q ↦ by simp [inner_stdBasis3_left]
    rw [heq]; exact (innerSL ℝ (stdBasis3 i)).contDiff.of_le le_top
  exact (((hc 0).pow 2).add (contDiff_const.mul ((hc 1).pow 2))).add ((hc 2).pow 2)

/-- Joint intended-domain non-vacuity witness on `B̄(0, 1) ⊆ B(0, 2)`: establishes smooth compact
domain geometry, `C⁵` regularity of the fluid state, anisotropy, and internal energy, strict
positivity of density and temperature, no-penetration boundary condition on `∂B̄(0, 1)`, variational
derivatives of `H^a` and `S^a`, Casimir invariance `{H^a, S^a}^a = 0`, First Law
`(H^a, H^a; S^a, H^a)^a = 0`, and strict Second Law positivity `0 < (S^a, H^a; S^a, H^a)^a` for
both `a = 0` and `a = 1`. -/
theorem chnsWitness_regularity :
    (TauCeti.PDE.IsCompactSmoothDomain chnsWitnessCompact ∧
      chnsWitnessCompact ⊆ chnsWitnessDomain) ∧
    SmoothPhaseFieldOn 5 chnsWitnessDomain chnsWitnessState ∧
    (∀ x ∈ chnsWitnessDomain, (3 / 2 : ℝ) < chnsWitnessState.2.1 x) ∧
    (IsAnisotropyFunction chnsWitnessAniso ∧ ContDiff ℝ 5 (fun q ↦ chnsWitnessAniso q ^ 2)) ∧
    ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ chnsWitnessInternalEnergy q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
    (∀ a : ℝ, ∀ x ∈ chnsWitnessDomain,
      (3 : ℝ) < (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
        chnsWitnessState).2.2.2 x) ∧
    (∀ a : ℝ, ∀ x ∈ frontier chnsWitnessCompact,
      (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
        chnsWitnessState).1 x = 0) ∧
    (∀ a ∈ ({(0 : ℝ), 1} : Set ℝ),
      let H := chnsHamiltonian a 1 chnsWitnessAniso chnsWitnessInternalEnergy chnsWitnessDomain
      let S := chnsEntropy a (1 / 2) chnsWitnessAniso chnsWitnessDomain
      let T := (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
        chnsWitnessState).2.2.2
      HasVariationalDerivOn chnsWitnessDomain H chnsWitnessState
        (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy chnsWitnessState) ∧
      HasVariationalDerivOn chnsWitnessDomain S chnsWitnessState
        (chnsEntropyDeriv a (1 / 2) chnsWitnessAniso chnsWitnessState) ∧
      chnsPoissonBracket a (1 / 2) chnsWitnessAniso chnsWitnessDomain H S chnsWitnessState = 0 ∧
      chnsFourBracket chnsWitnessDomain (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ ContinuousLinearMap.id ℝ Space3) (fun _ ↦ ContinuousLinearMap.id ℝ Space3)
        T a (1 / 2) chnsWitnessAniso H H S H chnsWitnessState = 0 ∧
      0 < chnsFourBracket chnsWitnessDomain (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ ContinuousLinearMap.id ℝ Space3) (fun _ ↦ ContinuousLinearMap.id ℝ Space3)
        T a (1 / 2) chnsWitnessAniso S H S H chnsWitnessState) := by
  have hdom_open : IsOpen chnsWitnessDomain := Metric.isOpen_ball
  have hW_open : IsOpen (Metric.ball (0 : Space3) 3) := Metric.isOpen_ball
  have hsub23 : Metric.closedBall (0 : Space3) 2 ⊆ Metric.ball (0 : Space3) 3 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hdom_sub : chnsWitnessDomain ⊆ Metric.closedBall (0 : Space3) 2 :=
    Metric.ball_subset_closedBall
  have hcd_coord (i : Fin 3) : ContDiff ℝ 5 (fun x : Space3 ↦ x i) := by
    have heq : (fun x : Space3 ↦ x i) = fun x ↦ innerSL ℝ (stdBasis3 i) x :=
      funext fun x ↦ by simp [inner_stdBasis3_left]
    rw [heq]; exact (innerSL ℝ (stdBasis3 i)).contDiff.of_le le_top
  have hψ_cd : SmoothPhaseFieldOn 5 (Metric.ball (0 : Space3) 3) chnsWitnessState := by
    rw [smoothPhaseFieldOn_iff, chnsWitnessState_def]
    have hρ : ContDiff ℝ 5 (fun x : Space3 ↦ 2 + x 0 / 4) :=
      contDiff_const.add ((hcd_coord 0).div_const 4)
    have hinner : ContDiff ℝ 5 (fun x : Space3 ↦ ⟪x, x⟫) :=
      (contDiff_id.inner ℝ contDiff_id).of_le le_top
    refine ⟨(hρ.smul ((contDiff_const.sub hinner).smul contDiff_const)).contDiffOn, hρ.contDiffOn,
      (hρ.mul ((hcd_coord 0).add (((hcd_coord 1).pow 2).div_const 4))).contDiffOn,
      (hρ.mul (contDiff_const.add ((hcd_coord 2).div_const 4))).contDiffOn⟩
  have hψ_dom : SmoothPhaseFieldOn 5 chnsWitnessDomain chnsWitnessState := by
    rcases (smoothPhaseFieldOn_iff 5 _ _).mp hψ_cd with ⟨h1, h2, h3, h4⟩
    exact (smoothPhaseFieldOn_iff 5 _ _).mpr ⟨h1.mono (hdom_sub.trans hsub23),
      h2.mono (hdom_sub.trans hsub23), h3.mono (hdom_sub.trans hsub23),
      h4.mono (hdom_sub.trans hsub23)⟩
  have hρ_dom : ∀ x ∈ chnsWitnessDomain, (3 / 2 : ℝ) < chnsWitnessState.2.1 x := fun x hx ↦ by
    have h0 : |x 0| < 2 := (witness_coord_abs_le_norm x 0).trans_lt
      (by simpa [chnsWitnessDomain_def] using hx)
    have hl : -2 < x 0 := (abs_lt.mp h0).1
    rw [chnsWitnessState_def]; dsimp only; linarith
  have hρ_pos_dom : ∀ x ∈ chnsWitnessDomain, 0 < chnsWitnessState.2.1 x := fun x hx ↦ by
    linarith [hρ_dom x hx]
  have hρ_pos3 : ∀ x ∈ Metric.ball (0 : Space3) 3, 0 < chnsWitnessState.2.1 x := fun x hx ↦ by
    linarith [witness_rho_gt_on_ball3 hx]
  have hu_cd : ContDiffOn ℝ 5
      (fun q : ℝ × ℝ × ℝ ↦ chnsWitnessInternalEnergy q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
    have h1 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ q.1) {q | 0 < q.1} := contDiffOn_fst
    have h2 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) {q | 0 < q.1} :=
      contDiffOn_fst.comp contDiffOn_snd fun _ _ ↦ Set.mem_univ _
    have h3 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) {q | 0 < q.1} :=
      contDiffOn_snd.comp contDiffOn_snd fun _ _ ↦ Set.mem_univ _
    refine ((h2.pow 2).add (contDiffOn_const.mul (((h3.pow 2).sub contDiffOn_const).pow 2))).add
      (contDiffOn_const.div h1 fun q hq ↦ (Set.mem_ofPred_eq.mp hq).ne')
  have hT_eq3 : ∀ a : ℝ, ∀ x ∈ Metric.ball (0 : Space3) 3,
      (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
        chnsWitnessState).2.2.2 x = 4 + x 2 / 2 := fun a x hx ↦ by
    rw [chnsHamiltonianDeriv_snd_snd_snd, witness_temp_eq _ _ _ (hρ_pos3 x hx)]
    have hρne : chnsWitnessState.2.1 x ≠ 0 := (hρ_pos3 x hx).ne'
    rw [chnsWitnessState_def] at hρne ⊢; dsimp only at hρne ⊢
    rw [mul_div_cancel_left₀ _ hρne]; ring
  have hT_gt : ∀ a : ℝ, ∀ x ∈ chnsWitnessDomain,
      (3 : ℝ) < (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
        chnsWitnessState).2.2.2 x := fun a x hx ↦ by
    rw [hT_eq3 a x (hsub23 (hdom_sub hx))]
    have h2 : |x 2| < 2 := (witness_coord_abs_le_norm x 2).trans_lt
      (by simpa [chnsWitnessDomain_def] using hx)
    linarith [(abs_lt.mp h2).1]
  have hv_bdry : ∀ a : ℝ, ∀ x ∈ frontier chnsWitnessCompact,
      (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
        chnsWitnessState).1 x = 0 := fun a x hx ↦ by
    have hnorm : ‖x‖ = 1 := by
      have hs : x ∈ Metric.sphere (0 : Space3) 1 := by
        rwa [chnsWitnessCompact_def, frontier_closedBall (0 : Space3) one_ne_zero] at hx
      simpa using hs
    rw [chnsHamiltonianDeriv_fst, chnsWitnessState_def]; dsimp only
    rw [real_inner_self_eq_norm_sq, hnorm]; simp
  refine ⟨⟨TauCeti.PDE.isCompactSmoothDomain_closedBall 0 one_pos,
      Metric.closedBall_subset_ball (by norm_num)⟩,
    hψ_dom, hρ_dom, witness_aniso_props, hu_cd, hT_gt, hv_bdry, fun a _ ↦ ?_⟩
  intro H S T
  have hΓ := witness_aniso_props.1
  have hΓ5 := witness_aniso_props.2
  have hψ2_dom := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ_dom
  have hψ3_W := smoothPhaseFieldOn_of_le (by norm_num : (3 : ℕ∞ω) ≤ 5) hψ_cd
  have hψ2_W := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ_cd
  rcases (smoothPhaseFieldOn_iff 2 _ _).mp hψ2_W with ⟨hm_W, hρ_W, hc_W, hσ_W⟩
  have hρne_W : ∀ x ∈ Metric.ball (0 : Space3) 3, chnsWitnessState.2.1 x ≠ 0 :=
    fun x hx ↦ (hρ_pos3 x hx).ne'
  have hK2 : IsCompact (Metric.closedBall (0 : Space3) 2) := isCompact_closedBall 0 2
  have hcap_cont (lam : ℝ) : ContinuousOn (chnsCapillaryDensity a lam chnsWitnessAniso
      chnsWitnessState) (Metric.ball (0 : Space3) 3) := by
    have hgradc := continuousOn_gradient_of_contDiffOn hW_open
      ((hc_W.div hρ_W hρne_W).of_le (by norm_num))
    have hΓsq_cont : Continuous (fun p ↦ chnsWitnessAniso p ^ 2) := hΓ5.continuous
    refine ((((hρ_W.continuousOn.rpow_const (p := a) fun x hx ↦ Or.inl (hρne_W x hx)).div_const
      2).mul (continuousOn_const (c := lam))).mul (hΓsq_cont.comp_continuousOn hgradc)).congr
      fun x _ ↦ ?_
    have hd : (fun y ↦ chnsWitnessState.2.2.1 y / chnsWitnessState.2.1 y) =
        chnsWitnessState.2.2.1 / chnsWitnessState.2.1 := rfl
    rw [chnsCapillaryDensity_apply, hd]; simp only [Pi.mul_apply, Function.comp_apply]
  have he_cont : ContinuousOn (fun x ↦ energyDensity chnsWitnessInternalEnergy
      (chnsWitnessState.1 x) (chnsWitnessState.2.1 x) (chnsWitnessState.2.2.1 x)
      (chnsWitnessState.2.2.2 x)) (Metric.ball (0 : Space3) 3) := by
    refine (((hm_W.continuousOn.norm.pow 2).div (continuousOn_const.mul hρ_W.continuousOn)
      (fun x hx ↦ mul_ne_zero two_ne_zero (hρne_W x hx))).add (hρ_W.continuousOn.mul
      (hu_cd.continuousOn.comp (hρ_W.continuousOn.prodMk ((hσ_W.continuousOn.div hρ_W.continuousOn
        hρne_W).prodMk (hc_W.continuousOn.div hρ_W.continuousOn hρne_W)))
        fun x hx ↦ hρ_pos3 x hx))).congr fun x _ ↦ by simp [energyDensity_def]
  have he_int : IntegrableOn (fun x ↦ energyDensity chnsWitnessInternalEnergy
      (chnsWitnessState.1 x) (chnsWitnessState.2.1 x) (chnsWitnessState.2.2.1 x)
      (chnsWitnessState.2.2.2 x)) chnsWitnessDomain volume :=
    ((he_cont.mono hsub23).integrableOn_compact hK2).mono_set hdom_sub
  have hcap_u_int : IntegrableOn (chnsCapillaryDensity a 1 chnsWitnessAniso chnsWitnessState)
      chnsWitnessDomain volume :=
    (((hcap_cont 1).mono hsub23).integrableOn_compact hK2).mono_set hdom_sub
  have hcap_s_int : IntegrableOn (chnsCapillaryDensity a (1 / 2) chnsWitnessAniso chnsWitnessState)
      chnsWitnessDomain volume :=
    (((hcap_cont (1 / 2)).mono hsub23).integrableOn_compact hK2).mono_set hdom_sub
  have hσ_int : IntegrableOn chnsWitnessState.2.2.2 chnsWitnessDomain volume :=
    ((hσ_W.continuousOn.mono hsub23).integrableOn_compact hK2).mono_set hdom_sub
  have hH := hasVariationalDerivOn_chnsHamiltonian hdom_open hψ2_dom hρ_pos_dom
    (hu_cd.of_le (by norm_num)) hΓ he_int hcap_u_int
  have hS := hasVariationalDerivOn_chnsEntropy hdom_open hψ2_dom hρ_pos_dom hΓ hσ_int hcap_s_int
  refine ⟨hH, hS, chnsPoissonBracket_chnsEntropy_right hdom_open hψ2_dom hρ_pos_dom hΓ hσ_int
    hcap_s_int hH, chnsFourBracket_first_law .., ?_⟩
  let v := (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy chnsWitnessState).1
  let μ := chnsChemPot a chnsWitnessAniso (chnsLamF 1 (1 / 2)) T chnsWitnessInternalEnergy
    chnsWitnessState
  have h2law := chns_second_law (a := a) (lam_u := 1) (lam_s := 1 / 2) hdom_open
    (η := fun _ ↦ 1) (ζ := fun _ ↦ 1) (κ := fun _ ↦ ContinuousLinearMap.id ℝ Space3)
    (D := fun _ ↦ ContinuousLinearMap.id ℝ Space3) hψ2_dom hρ_pos_dom (hu_cd.of_le (by norm_num))
    hΓ he_int hcap_u_int hσ_int hcap_s_int (fun x hx ↦ by linarith [hT_gt a x hx])
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ w ↦ real_inner_self_nonneg)
    (fun _ _ w ↦ real_inner_self_nonneg)
  have h4eq : chnsFourBracket chnsWitnessDomain (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ ContinuousLinearMap.id ℝ Space3) (fun _ ↦ ContinuousLinearMap.id ℝ Space3)
        T a (1 / 2) chnsWitnessAniso S H S H chnsWitnessState =
      ∫ x in chnsWitnessDomain, gnsEntropyProd (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ ContinuousLinearMap.id ℝ Space3) (fun _ ↦ ContinuousLinearMap.id ℝ Space3)
        T v μ x := by
    have hSH : chnsPoissonBracket a (1 / 2) chnsWitnessAniso chnsWitnessDomain S H
        chnsWitnessState = 0 := by
      rw [chnsPoissonBracket_skew, chnsPoissonBracket_chnsEntropy_right hdom_open hψ2_dom
        hρ_pos_dom hΓ hσ_int hcap_s_int hH, neg_zero]
    have h12 := h2law.1.trans h2law.2.1
    rw [hSH, zero_add] at h12; exact h12
  rw [h4eq]
  have hT_cd3 : ContDiffOn ℝ 2 T (Metric.ball (0 : Space3) 3) :=
    ((contDiffOn_const (c := (4 : ℝ))).add
      ((hcd_coord 2).of_le (by norm_num) |>.contDiffOn.div_const 2)).congr fun x hx ↦
      hT_eq3 a x hx
  have hv_cd3 : ContDiffOn ℝ 2 v (Metric.ball (0 : Space3) 3) := by
    have hinner : ContDiff ℝ 2 (fun x : Space3 ↦ ⟪x, x⟫) :=
      (contDiff_id.inner ℝ contDiff_id).of_le le_top
    refine (((contDiff_const (c := (1 : ℝ))).sub hinner).smul
      (contDiff_const (c := stdBasis3 0))).contDiffOn.congr fun x hx ↦ ?_
    have hρne := hρne_W x hx
    dsimp only [v]; rw [chnsHamiltonianDeriv_fst]; rw [chnsWitnessState_def] at hρne ⊢
    dsimp only at hρne ⊢; rw [smul_smul, one_div_mul_cancel hρne, one_smul]; rfl
  have hμ_cd3 : ContDiffOn ℝ 1 μ (Metric.ball (0 : Space3) 3) := by
    have hμ_bulk := ((smoothPhaseFieldOn_iff 1 _ _).mp (smoothPhaseFieldOn_geHamiltonianDeriv
      (smoothPhaseFieldOn_of_le (by norm_num) hψ2_W) hρ_pos3 (hu_cd.of_le (by norm_num)))).2.2.1
    rcases (smoothPhaseFieldOn_iff 3 _ _).mp hψ3_W with ⟨_, hρ3, hc3, _⟩
    have hF1 := chnsCapFlux_contDiffOn (k := 2) (a := a) (lam_s := 1) (by norm_num) hW_open hρ3
      hc3 hρ_pos3 hΓ (hΓ5.of_le (by norm_num)) (contDiffOn_const (c := (1 : ℝ)))
    have hF2 := chnsCapFlux_contDiffOn (k := 2) (a := a) (lam_s := 1 / 2) (by norm_num) hW_open hρ3
      hc3 hρ_pos3 hΓ (hΓ5.of_le (by norm_num)) hT_cd3
    have hdiv := contDiffOn_divVec (k := 1) hW_open (hF1.sub hF2)
    refine (hμ_bulk.sub (((contDiffOn_const (c := (1 : ℝ))).div (hρ_W.of_le (by norm_num))
      hρne_W).mul hdiv)).congr fun x _ ↦ ?_
    dsimp only [μ]; rw [chnsChemPot_apply, geHamiltonianDeriv_snd_snd_fst]
    congr 2; exact congr_arg (fun F ↦ TauCeti.PDE.divVec F x) (funext fun z ↦ by
      simp only [chnsCapFlux_apply, chnsLamF_apply, ← sub_smul]
      exact congr_arg (· • _) (by ring))
  have hprod_cont : ContinuousOn (gnsEntropyProd (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ ContinuousLinearMap.id ℝ Space3) (fun _ ↦ ContinuousLinearMap.id ℝ Space3)
      T v μ) (Metric.ball (0 : Space3) 3) := by
    have hTne : ∀ x ∈ Metric.ball (0 : Space3) 3, T x ≠ 0 := fun x hx ↦ by
      dsimp only [T]; rw [hT_eq3 a x hx]
      have h2 : |x 2| < 3 := (witness_coord_abs_le_norm x 2).trans_lt (by simpa using hx)
      linarith [(abs_lt.mp h2).1]
    have hfv := hv_cd3.continuousOn_fderiv_of_isOpen hW_open (by norm_num)
    have hΛ := (contDiffOn_viscousStress_of_contDiffOn hW_open (contDiffOn_const (c := (1 : ℝ)))
      (contDiffOn_const (c := (1 : ℝ))) hv_cd3).continuousOn
    have hgT := continuousOn_gradient_of_contDiffOn hW_open (hT_cd3.of_le (by norm_num))
    have hgμ := continuousOn_gradient_of_contDiffOn hW_open hμ_cd3
    have hfrob : ContinuousOn (fun x ↦ frobeniusInner (fderiv ℝ v x)
        (viscousStress 1 1 (fderiv ℝ v x))) (Metric.ball (0 : Space3) 3) := by
      have ht (i : Fin 3) : ContinuousOn (fun x ↦
          ⟪fderiv ℝ v x (stdBasis3 i), viscousStress 1 1 (fderiv ℝ v x) (stdBasis3 i)⟫)
          (Metric.ball (0 : Space3) 3) :=
        (hfv.clm_apply (continuousOn_const (c := stdBasis3 i))).inner
          (hΛ.clm_apply (continuousOn_const (c := stdBasis3 i)))
      refine (((ht 0).add (ht 1)).add (ht 2)).congr fun x _ ↦ ?_
      rw [frobeniusInner_def, Fin.sum_univ_three]; rfl
    refine (((continuousOn_const (c := (1 : ℝ))).div hT_cd3.continuousOn hTne).mul
      ((hfrob.add (((continuousOn_const (c := (1 : ℝ))).div hT_cd3.continuousOn hTne).mul
        (hgT.inner hgT))).add (hgμ.inner hgμ))).congr fun x _ ↦ by
      simp [gnsEntropyProd_apply]
  have hprod_int : IntegrableOn (gnsEntropyProd (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ ContinuousLinearMap.id ℝ Space3) (fun _ ↦ ContinuousLinearMap.id ℝ Space3)
      T v μ) chnsWitnessDomain volume :=
    ((hprod_cont.mono hsub23).integrableOn_compact hK2).mono_set hdom_sub
  have hlb : ∀ x ∈ chnsWitnessDomain, (1 / 100 : ℝ) ≤ gnsEntropyProd (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ ContinuousLinearMap.id ℝ Space3) (fun _ ↦ ContinuousLinearMap.id ℝ Space3)
      T v μ x := fun x hx ↦ by
    have hT_pos : 0 < T x := by linarith [hT_gt a x hx]
    have hT_lt5 : T x < 5 := by
      dsimp only [T]; rw [hT_eq3 a x (hsub23 (hdom_sub hx))]
      have h2 : |x 2| < 2 := (witness_coord_abs_le_norm x 2).trans_lt
        (by simpa [chnsWitnessDomain_def] using hx)
      linarith [(abs_lt.mp h2).2]
    have hgradT : ∇ T x = (1 / 2 : ℝ) • stdBasis3 2 := by
      have hev : T =ᶠ[𝓝 x] fun y ↦ 4 + (1 / 2 : ℝ) * ⟪stdBasis3 2, y⟫ :=
        eventually_of_mem (hdom_open.mem_nhds hx) fun y hy ↦ by
          dsimp only [T]; rw [hT_eq3 a y (hsub23 (hdom_sub hy)), inner_stdBasis3_left]; ring
      rw [gradient_congr_eventuallyEq hev]
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, real_inner_smul_left]
      have hfd : HasFDerivAt (fun y : Space3 ↦ 4 + (1 / 2 : ℝ) * ⟪stdBasis3 2, y⟫)
          ((1 / 2 : ℝ) • innerSL ℝ (stdBasis3 2)) x := by
        simpa [add_comm] using (((innerSL ℝ (stdBasis3 2)).hasFDerivAt.const_mul
          (1 / 2 : ℝ)).add_const (4 : ℝ))
      rw [hfd.fderiv]; simp
    have hgt_sq : ⟪∇ T x, ∇ T x⟫ = 1 / 4 := by
      rw [hgradT, real_inner_smul_left, real_inner_smul_right, inner_stdBasis3_left,
        stdBasis3_apply]; norm_num
    rw [gnsEntropyProd_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hgt_sq]
    have h1 : 0 ≤ frobeniusInner (fderiv ℝ v x) (viscousStress 1 1 (fderiv ℝ v x)) :=
      frobeniusInner_viscousStress_nonneg zero_le_one zero_le_one _
    have h2 : 0 ≤ ⟪∇ μ x, ∇ μ x⟫ := real_inner_self_nonneg
    have hinv : (1 / 5 : ℝ) ≤ 1 / T x :=
      one_div_le_one_div_of_le hT_pos hT_lt5.le
    have hinv_sq : (1 / 25 : ℝ) ≤ (1 / T x) * (1 / T x) := by nlinarith
    nlinarith
  have hconst_int : IntegrableOn (fun _ : Space3 ↦ (1 / 100 : ℝ)) chnsWitnessDomain volume :=
    integrableOn_const (by rw [chnsWitnessDomain_def]; exact measure_ball_lt_top.ne)
  have hvol_pos : 0 < volume.real chnsWitnessDomain := by
    rw [chnsWitnessDomain_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 two_pos).ne' measure_ball_lt_top.ne
  have hle := setIntegral_mono_on hconst_int hprod_int hdom_open.measurableSet hlb
  rw [setIntegral_const, smul_eq_mul] at hle
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 100) hvol_pos]

end

end Papers.arxiv_2402_11116
