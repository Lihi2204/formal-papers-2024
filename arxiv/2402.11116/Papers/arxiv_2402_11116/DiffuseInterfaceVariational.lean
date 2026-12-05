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

public import Papers.arxiv_2402_11116.DiffuseInterfaceCoord

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Variational Derivatives of CHNS Entropy, Hamiltonian, and Pullback Functionals

Section 3.2 (`\label{ssec:chnsPB}`, lines 1330–1365) of `arXiv:2402.11116v1` under standard Lean
axioms: the variational derivative of total entropy `\eqref{crule}` (`chnsEntropyDeriv`,
`hasVariationalDerivOn_chnsEntropy`), the variational derivative of the CHNS Hamiltonian
`\eqref{Hover}` (`chnsHamiltonianDeriv`, `hasVariationalDerivOn_chnsHamiltonian`), the Fréchet
chain rule on `BoundedPhaseSpace` (`hasVariationalDerivOn_comp_chnsCoordEquiv`), and its local
integral corollary (`localFunctionalDeriv`, `hasVariationalDerivOn_integral_comp_chnsCoordEquiv`).

## Main declarations

- `Papers.arxiv_2402_11116.chnsEntropyDeriv`,
  `Papers.arxiv_2402_11116.chnsChainRuleDeriv_chnsEntropyDeriv`,
  `Papers.arxiv_2402_11116.hasVariationalDerivOn_chnsEntropy`
- `Papers.arxiv_2402_11116.chnsHamiltonianDeriv`,
  `Papers.arxiv_2402_11116.hasVariationalDerivOn_chnsHamiltonian`
- `Papers.arxiv_2402_11116.BoundedPhaseSpace`,
  `Papers.arxiv_2402_11116.boundedToPhaseSpace`,
  `Papers.arxiv_2402_11116.hasVariationalDerivOn_comp_chnsCoordEquiv`
- `Papers.arxiv_2402_11116.localFunctionalDeriv`,
  `Papers.arxiv_2402_11116.hasVariationalDerivOn_integral_comp_chnsCoordEquiv`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:chnsPB}`
  (lines 1330–1365): `\eqref{crule}` and `\eqref{Hover}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace BoundedContinuousFunction

noncomputable section

/-! ### 1. Variational Derivatives of CHNS Entropy and Hamiltonian -/

/-- Variational derivative `δS^a / δψ̂` (`\eqref{crule}`, `main.tex:1335`–`1341`). -/
def chnsEntropyDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) : PhaseSpace :=
  (0, fun x ↦ (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
      Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 + (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) *
      TauCeti.PDE.divVec (fun y ↦ (ψHat.2.1 y ^ a * lam_s *
        Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
        ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x,
   fun x ↦ -(1 / ψHat.2.1 x) * TauCeti.PDE.divVec (fun y ↦ (ψHat.2.1 y ^ a * lam_s *
     Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
     ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x, 1)

theorem chnsEntropyDeriv_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) :
    chnsEntropyDeriv a lam_s Γ ψHat = chnsPullbackDeriv a lam_s Γ ψHat (0, 0, 0, 1) := by
  ext x <;> simp [chnsEntropyDeriv, chnsPullbackDeriv_apply]

@[simp, grind =]
theorem chnsEntropyDeriv_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) :
    chnsEntropyDeriv a lam_s Γ ψHat = (0, fun x ↦ (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
        Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 + (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) *
        TauCeti.PDE.divVec (fun y ↦ (ψHat.2.1 y ^ a * lam_s *
          Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
          ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x,
      fun x ↦ -(1 / ψHat.2.1 x) * TauCeti.PDE.divVec (fun y ↦ (ψHat.2.1 y ^ a * lam_s *
        Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
        ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x, 1) := by rfl

/-- Inverse chain rule maps `chnsEntropyDeriv` back to `(0, 0, 0, 1)`. -/
theorem chnsChainRuleDeriv_chnsEntropyDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) :
    chnsChainRuleDeriv a lam_s Γ ψHat (chnsEntropyDeriv a lam_s Γ ψHat) = (0, 0, 0, 1) := by
  rw [chnsEntropyDeriv_def, chnsChainRuleDeriv_chnsPullbackDeriv]

private lemma integrableOn_chnsCapillary_perturbation {a lam : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat δψHat : PhaseSpace}
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam Γ ψHat) Ω volume)
    (hδ : IsTestVariation Ω δψHat) {ε₀ : ℝ} (hcont_ball : ContinuousOn (fun p : ℝ × Space3 ↦
      chnsCapillaryDensity a lam Γ (ψHat + p.1 • δψHat) p.2) (Metric.ball (0 : ℝ) ε₀ ×ˢ Ω))
    (hsupp : ∀ ε : ℝ, ∀ x ∉ testSupp δψHat,
      chnsCapillaryDensity a lam Γ (ψHat + ε • δψHat) x = chnsCapillaryDensity a lam Γ ψHat x)
    {ε : ℝ} (hε : ε ∈ Metric.ball (0 : ℝ) ε₀) (hε₀ : 0 < ε₀) :
    IntegrableOn (chnsCapillaryDensity a lam Γ (ψHat + ε • δψHat)) Ω volume := by
  rcases testSupp_spec hδ with ⟨hK, hKc, hK_sub, _⟩
  exact (hcap_int.add (integrableOn_of_compact_subset hΩ hK hKc hK_sub ((continuousOn_slice
    hcont_ball hε).sub ((continuousOn_slice hcont_ball (Metric.mem_ball_self hε₀)).congr fun _ _ ↦
    by simp)) (fun x hx ↦ sub_eq_zero.mpr (hsupp ε x hx)))).congr_fun
    (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring) hΩ.measurableSet

private lemma hasVariationalDerivOn_add_capillary {a lam : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {F F₀ : PhaseSpace → ℝ} {ψ ξ ξ₀ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hF₀ : HasVariationalDerivOn Ω F₀ ψ ξ₀)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam Γ ψ) Ω volume)
    (hξ : ξ = ξ₀ + chnsCapillaryDeriv a lam Γ ψ)
    (hsum : ∀ {δψ}, IsTestVariation Ω δψ → ∃ r > 0, ∀ ε ∈ Metric.ball (0 : ℝ) r,
      F (ψ + ε • δψ) = F₀ (ψ + ε • δψ) + chnsCapillaryFunctional a lam Γ Ω (ψ + ε • δψ)) :
    HasVariationalDerivOn Ω F ψ ξ := by
  rcases (hasVariationalDerivOn_iff Ω F₀ ψ ξ₀).mp hF₀ with ⟨h0_cont, h0_deriv⟩
  rcases (hasVariationalDerivOn_iff Ω _ ψ _).mp (hasVariationalDerivOn_chnsCapillaryFunctional
    (a := a) (lam := lam) hΩ hψ hρ hΓ hcap_int) with ⟨hcap_cont, hcap_deriv⟩
  rw [hξ, hasVariationalDerivOn_iff]
  refine ⟨continuousPhaseFieldOn_add h0_cont hcap_cont, fun δψ hδ ↦ ?_⟩
  rcases hsum hδ with ⟨r, hr, heq⟩
  have hderiv := (h0_deriv δψ hδ).add (hcap_deriv δψ hδ)
  rw [← l2Pairing_add_left hΩ h0_cont hcap_cont hδ] at hderiv
  exact hderiv.congr_of_eventuallyEq (eventually_of_mem (Metric.ball_mem_nhds 0 hr) heq)

/-- Variational derivative `δS^a / δψ̂ = chnsEntropyDeriv a λ_s Γ ψ̂` (`\eqref{crule}`). -/
theorem hasVariationalDerivOn_chnsEntropy {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume) :
    HasVariationalDerivOn Ω (chnsEntropy a lam_s Γ Ω) ψHat (chnsEntropyDeriv a lam_s Γ ψHat) := by
  refine hasVariationalDerivOn_add_capillary hΩ hψ hρ hΓ (hasVariationalDerivOn_geEntropy hσ_int)
    hcap_int (by ext x <;> simp [chnsEntropyDeriv_apply, chnsCapillaryDeriv_apply]) fun hδ ↦ ?_
  rcases chnsCapillary_perturbation_data (a := a) (lam := lam_s) hΩ hψ hρ hΓ hδ with
    ⟨ε₀, hε₀, _, _, hsupp, _, hcont_ball, _, _⟩
  rcases (isTestVariation_iff Ω _).mp hδ with ⟨_, _, _, hd4, _, _, _, hk4, _, _, _, _⟩
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rw [chnsEntropy_def, geEntropy_def, chnsCapillaryFunctional_def, ← integral_add
    ((hσ_int.add ((hd4.continuous.integrable_of_hasCompactSupport hk4).integrableOn.const_mul
      ε)).congr_fun (fun _ _ ↦ by simp) hΩ.measurableSet)
    (integrableOn_chnsCapillary_perturbation hΩ hcap_int hδ hcont_ball hsupp hε hε₀)]
  exact setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by
    simp [chnsTotalEntropyDensity_apply, chnsCapillaryDensity_apply]

/-- Variational derivative `δH^a / δψ̂` (`\eqref{Hover}`, `main.tex:1356`–`1363`). -/
def chnsHamiltonianDeriv (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) : PhaseSpace :=
  (fun x ↦ (1 / ψHat.2.1 x) • ψHat.1 x,
   fun x ↦ modifiedGibbs u ((1 / ψHat.2.1 x) • ψHat.1 x) (ψHat.2.1 x)
       (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x) +
     (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_u *
       Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 +
     (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) * TauCeti.PDE.divVec (fun y ↦
       (ψHat.2.1 y ^ a * lam_u * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
         ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x,
   fun x ↦ chemPotFromU u (ψHat.2.1 x) (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x) -
     (1 / ψHat.2.1 x) * TauCeti.PDE.divVec (fun y ↦
       (ψHat.2.1 y ^ a * lam_u * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
         ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x,
   fun x ↦ tempFromU u (ψHat.2.1 x) (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x))

/-- Decomposition of `chnsHamiltonianDeriv` into `geHamiltonianDeriv` and `chnsCapillaryDeriv`. -/
theorem chnsHamiltonianDeriv_eq_add (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) : chnsHamiltonianDeriv a lam_u Γ u ψHat =
      geHamiltonianDeriv u ψHat + chnsCapillaryDeriv a lam_u Γ ψHat := by
  ext x <;> simp [chnsHamiltonianDeriv, geHamiltonianDeriv_def, chnsCapillaryDeriv_apply,
    sub_eq_add_neg, add_assoc]

@[simp, grind =]
theorem chnsHamiltonianDeriv_fst (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) (x : Space3) :
    (chnsHamiltonianDeriv a lam_u Γ u ψHat).1 x = (1 / ψHat.2.1 x) • ψHat.1 x := by rfl

@[simp, grind =]
theorem chnsHamiltonianDeriv_snd_snd_snd (a lam_u : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) (x : Space3) : (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x =
      tempFromU u (ψHat.2.1 x) (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x) := by rfl

/-- The `c̃`-component of `chnsHamiltonianDeriv` reduces to `chnsChemPot` with `λ_s = 0`. -/
theorem chnsHamiltonianDeriv_snd_snd_fst_eq_chnsChemPot (a lam_u : ℝ) (Γ : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψHat : PhaseSpace) (x : Space3) :
    (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.1 x =
      chnsChemPot a Γ (fun _ ↦ lam_u) (fun _ ↦ 0) u ψHat x := by
  rw [chnsChemPot_apply]; rfl

private lemma continuousOn_energyDensity {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} {φ : PhaseSpace}
    (hφ : ContinuousPhaseFieldOn Ω φ) (hρ : ∀ x ∈ Ω, 0 < φ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContinuousOn (fun x ↦ energyDensity u (φ.1 x) (φ.2.1 x) (φ.2.2.1 x) (φ.2.2.2 x)) Ω := by
  rcases (continuousPhaseFieldOn_iff Ω φ).mp hφ with ⟨h1, h2, h3, h4⟩
  have hρne : ∀ x ∈ Ω, φ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  exact ((h1.norm.pow 2).div (continuousOn_const.mul h2) (fun x hx ↦ mul_ne_zero two_ne_zero
    (hρne x hx)) |>.add (h2.mul (hu.continuousOn.comp (h2.prodMk ((h4.div h2 hρne).prodMk
    (h3.div h2 hρne))) fun x hx ↦ hρ x hx))).congr fun _ _ ↦ by simp [energyDensity_def]

/-- Variational derivative `δH^a / δψ̂ = chnsHamiltonianDeriv a λ_u Γ u ψ̂` (`\eqref{Hover}`). -/
theorem hasVariationalDerivOn_chnsHamiltonian {a lam_u : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume) :
    HasVariationalDerivOn Ω (chnsHamiltonian a lam_u Γ u Ω) ψHat
      (chnsHamiltonianDeriv a lam_u Γ u ψHat) := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨hm1, hρ2, hc3, hσ4⟩
  have hψ_cont : ContinuousPhaseFieldOn Ω ψHat := (continuousPhaseFieldOn_iff Ω ψHat).mpr
    ⟨hm1.continuousOn, hρ2.continuousOn, hc3.continuousOn, hσ4.continuousOn⟩
  refine hasVariationalDerivOn_add_capillary hΩ hψ hρ hΓ (hasVariationalDerivOn_geHamiltonian hΩ
    hψ_cont hρ hu he_int) hcap_int (chnsHamiltonianDeriv_eq_add a lam_u Γ u ψHat) fun hδ ↦ ?_
  rcases chnsCapillary_perturbation_data (a := a) (lam := lam_u) hΩ hψ hρ hΓ hδ with
    ⟨ε₀, hε₀, hpos_eps, _, hsupp, _, hcont_ball, _, _⟩
  rcases testSupp_spec hδ with ⟨hK, hKc, hK_sub, hδ_zero⟩
  rcases (isTestVariation_iff Ω _).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hδ_cont : ContinuousPhaseFieldOn Ω (ε • _) := (continuousPhaseFieldOn_iff Ω _).mpr
    ⟨hd1.continuous.continuousOn.const_smul ε, hd2.continuous.continuousOn.const_smul ε,
     hd3.continuous.continuousOn.const_smul ε, hd4.continuous.continuousOn.const_smul ε⟩
  have hD_int := integrableOn_of_compact_subset hΩ hK hKc hK_sub ((continuousOn_energyDensity
    (continuousPhaseFieldOn_add hψ_cont hδ_cont) (hpos_eps ε hε) hu).sub
    (continuousOn_energyDensity hψ_cont hρ hu))
    (fun x hx ↦ by have hz := hδ_zero x hx; simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2])
  rw [chnsHamiltonian_def, geHamiltonian_def, chnsCapillaryFunctional_def, ← integral_add
    ((he_int.add hD_int).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
      hΩ.measurableSet)
    (integrableOn_chnsCapillary_perturbation hΩ hcap_int hδ hcont_ball hsupp hε hε₀)]
  exact setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by
    simp [chnsTotalEnergyDensity_apply, chnsCapillaryDensity_apply]

/-! ### 2. Fréchet Chain Rule on `BoundedPhaseSpace` and Local Integral Functionals -/

/-- Bounded continuous phase-space perturbation space `(Space3 →ᵇ Space3) × (Space3 →ᵇ ℝ)^3`
for Fréchet-differentiable functionals on `PhaseSpace`. -/
abbrev BoundedPhaseSpace : Type :=
  (Space3 →ᵇ Space3) × (Space3 →ᵇ ℝ) × (Space3 →ᵇ ℝ) × (Space3 →ᵇ ℝ)

/-- Canonical inclusion `BoundedPhaseSpace → PhaseSpace`. -/
def boundedToPhaseSpace (b : BoundedPhaseSpace) : PhaseSpace :=
  (⇑b.1, ⇑b.2.1, ⇑b.2.2.1, ⇑b.2.2.2)

@[simp, grind =]
theorem boundedToPhaseSpace_apply (b : BoundedPhaseSpace) :
    boundedToPhaseSpace b = (⇑b.1, ⇑b.2.1, ⇑b.2.2.1, ⇑b.2.2.2) := by rfl

private def bcfOfCompactSupport {β : Type*} [NormedAddCommGroup β] {K : Set Space3}
    (hK : IsCompact K) (f : Space3 → β) (hf : Continuous f) (hzero : ∀ x ∉ K, f x = 0) :
    Space3 →ᵇ β := by
  classical
  exact BoundedContinuousFunction.ofNormedAddCommGroup f hf
    (if _ : K.Nonempty then max (sSup ((fun x ↦ ‖f x‖) '' K)) 0 else 0) fun x ↦ by
      by_cases hx : x ∈ K
      · have hKne : K.Nonempty := ⟨x, hx⟩; simp only [hKne, ↓reduceDIte]
        exact (le_csSup (hK.image hf.norm).bddAbove ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      · simp only [hzero x hx, norm_zero]; split_ifs <;> positivity

private lemma abs_mvt_remainder_le {g g' : ℝ → ℝ} {r c : ℝ}
    (hdiff : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Metric.ball (0 : ℝ) r, |g' t - g' 0| ≤ c)
    {ε : ℝ} (hε : ε ∈ Metric.ball (0 : ℝ) r) : |g ε - g 0 - ε * g' 0| ≤ c * |ε| := by
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - t * g' 0
  have hh0 : h 0 = 0 := by simp [h]
  have hε_abs : |ε| < r := by simpa [Real.dist_eq] using hε
  have seg {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Metric.ball (0 : ℝ) r) :
      ‖h b - h a‖ ≤ c * (b - a) := norm_image_sub_le_of_norm_deriv_le_segment' (f := h)
    (f' := fun t ↦ g' t - g' 0) (fun t ht ↦ (((hdiff t (hsub ht)).sub_const _).sub
      (by simpa using (hasDerivAt_id t).mul_const (g' 0))).hasDerivWithinAt)
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hbound t (hsub (Set.Ico_subset_Icc_self ht)))
    b (Set.right_mem_Icc.mpr hab)
  rcases le_total 0 ε with h0ε | hε0
  · simpa [h, hh0, Real.norm_eq_abs, abs_of_nonneg h0ε] using seg h0ε fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((le_abs_self ε).trans_lt hε_abs)
  · have hmv := seg hε0 fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
      linarith [abs_of_nonpos hε0, ht.1]
    rw [norm_sub_rev] at hmv; simpa [h, hh0, Real.norm_eq_abs, abs_of_nonpos hε0] using hmv

/-- General Fréchet-curve chain rule for `F ∘ chnsCoordEquiv a λ_s Γ`. -/
theorem hasVariationalDerivOn_comp_chnsCoordEquiv {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {F : PhaseSpace → ℝ} {ψHat ξ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hξ : ContinuousPhaseFieldOn Ω ξ) (hξ4 : ContDiffOn ℝ 1 ξ.2.2.2 Ω)
    (hΓ : IsAnisotropyFunction Γ) {L : BoundedPhaseSpace →L[ℝ] ℝ}
    (hF : HasFDerivAt
      (fun b : BoundedPhaseSpace ↦ F (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b)) L 0)
    (hL : ∀ b : BoundedPhaseSpace, (∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∉ K,
        (boundedToPhaseSpace b).1 x = 0 ∧ (boundedToPhaseSpace b).2.1 x = 0 ∧
        (boundedToPhaseSpace b).2.2.1 x = 0 ∧ (boundedToPhaseSpace b).2.2.2 x = 0) →
      L b = l2Pairing Ω ξ (boundedToPhaseSpace b)) :
    HasVariationalDerivOn Ω (fun φ ↦ F (chnsCoordEquiv a lam_s Γ φ)) ψHat
      (chnsPullbackDeriv a lam_s Γ ψHat ξ) := by
  classical
  rw [hasVariationalDerivOn_iff]
  refine ⟨continuousPhaseFieldOn_chnsPullbackDeriv hΩ hψ hρ hξ hξ4 hΓ, fun δψHat hδ ↦ ?_⟩
  rcases chnsCapillary_perturbation_data (a := a) (lam := lam_s) hΩ hψ hρ hΓ hδ with
    ⟨ε₀, hε₀, _, h0_eq, hsupp, hsupp', hcont_ball, hcont'_ball, hderiv⟩
  rcases testSupp_spec hδ with ⟨hK, hKc, hK_sub, hδ_zero⟩
  rcases (isTestVariation_iff Ω δψHat).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  let b1 := bcfOfCompactSupport hK δψHat.1 hd1.continuous fun x hx ↦ (hδ_zero x hx).1
  let b2 := bcfOfCompactSupport hK δψHat.2.1 hd2.continuous fun x hx ↦ (hδ_zero x hx).2.1
  let b3 := bcfOfCompactSupport hK δψHat.2.2.1 hd3.continuous fun x hx ↦ (hδ_zero x hx).2.2.1
  let b4 := bcfOfCompactSupport hK δψHat.2.2.2 hd4.continuous fun x hx ↦ (hδ_zero x hx).2.2.2
  let bΦ'0 := bcfOfCompactSupport hK _ (continuous_of_compact_subset hΩ hKc hK_sub
    (continuousOn_slice hcont'_ball (Metric.mem_ball_self hε₀)) hsupp') hsupp'
  let rem : ℝ → (Space3 →ᵇ ℝ) := fun ε ↦ if hε : ε ∈ Metric.ball (0 : ℝ) (ε₀ / 2) then
    bcfOfCompactSupport hK _ (continuous_of_compact_subset hΩ hKc hK_sub ((continuousOn_slice
      hcont_ball (Metric.ball_subset_ball (by linarith) hε)).sub ((continuousOn_slice hcont_ball
      (Metric.mem_ball_self hε₀)).congr fun _ _ ↦ by simp))
      fun x hx ↦ sub_eq_zero.mpr (hsupp ε x hx)) (fun x hx ↦ sub_eq_zero.mpr (hsupp ε x hx))
    else 0
  have hrem0 : rem 0 = 0 := by ext x; simp [rem, half_pos hε₀, bcfOfCompactSupport]
  have hrem_deriv : HasDerivAt rem bΦ'0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    rcases Metric.uniformContinuousOn_iff.mp (((isCompact_closedBall (0 : ℝ) (ε₀ / 2)).prod
      hK).uniformContinuousOn_of_continuous (hcont'_ball.mono (Set.prod_mono
      (Metric.closedBall_subset_ball (by linarith)) hK_sub))) c hc with ⟨δu, hδu, hdist⟩
    let r := min δu (ε₀ / 2); have hr : 0 < r := lt_min hδu (half_pos hε₀)
    have hbound : ∀ ε ∈ Metric.ball (0 : ℝ) r, ∀ x ∈ testSupp δψHat,
        |chnsCapillaryPerturbDeriv a lam_s Γ ψHat δψHat ε x -
          chnsCapillaryPerturbDeriv a lam_s Γ ψHat δψHat 0 x| ≤ c := fun ε hε x hx ↦ by
      have hε_lt : |ε| < r := by simpa [Real.dist_eq] using hε
      refine (hdist (ε, x) ⟨Metric.mem_closedBall.mpr ?_, hx⟩ (0, x)
        ⟨Metric.mem_closedBall_self (by positivity), hx⟩ ?_).le
      · simpa [Real.dist_eq] using hε_lt.le.trans (min_le_right _ _)
      · rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hε_lt.trans_le (min_le_left _ _), by simp [hδu]⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε
    rw [hrem0, sub_zero, zero_add]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg ε))).mpr fun x ↦ ?_
    have hrem_x : (rem ε) x = chnsCapillaryDensity a lam_s Γ (ψHat + ε • δψHat) x -
        chnsCapillaryDensity a lam_s Γ ψHat x := by
      simp only [rem, Metric.ball_subset_ball (min_le_right _ _) hε, ↓reduceDIte,
        bcfOfCompactSupport, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.sub_apply]
    rw [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrem_x]
    change |_ - ε * _| ≤ _
    by_cases hx : x ∈ testSupp δψHat
    · simpa [Real.norm_eq_abs, bΦ'0, bcfOfCompactSupport] using abs_mvt_remainder_le (fun t ht ↦
        hderiv x hx t (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith)) ht))
        (fun t ht ↦ hbound t ht x hx) hε
    · simp only [hsupp ε x hx, sub_self, bΦ'0, bcfOfCompactSupport,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup, hsupp' x hx, mul_zero, abs_zero]
      exact mul_nonneg hc.le (norm_nonneg ε)
  let Δ_bcf : ℝ → BoundedPhaseSpace := fun ε ↦ (ε • b1, ε • b2, ε • b3, ε • b4 + rem ε)
  let w_bcf : BoundedPhaseSpace := (b1, b2, b3, b4 + bΦ'0)
  have hΔ_deriv : HasDerivAt Δ_bcf w_bcf 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const b1).congr_deriv (one_smul _ _)).prodMk
      ((((hasDerivAt_id (0 : ℝ)).smul_const b2).congr_deriv (one_smul _ _)).prodMk
        ((((hasDerivAt_id (0 : ℝ)).smul_const b3).congr_deriv (one_smul _ _)).prodMk
          ((((hasDerivAt_id (0 : ℝ)).smul_const b4).congr_deriv (one_smul _ _)).add
            hrem_deriv)))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [Δ_bcf])
  have hcomp := (show HasFDerivAt (fun b : BoundedPhaseSpace ↦
      F (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b)) L (Δ_bcf 0) by
    rwa [show Δ_bcf 0 = 0 by simp [Δ_bcf, hrem0]]).comp_hasDerivAt (0 : ℝ) hΔ_deriv
  have hw_eq : L w_bcf = l2Pairing Ω ξ (chnsCoordPushforwardVariation a lam_s Γ ψHat δψHat) := by
    rw [hL w_bcf ⟨testSupp δψHat, hK_sub, hK, fun x hx ↦ by
      simp [boundedToPhaseSpace_apply, w_bcf, b1, b2, b3, b4, bΦ'0, bcfOfCompactSupport,
        (hδ_zero x hx).1, (hδ_zero x hx).2.1, (hδ_zero x hx).2.2.1, (hδ_zero x hx).2.2.2,
        hsupp' x hx]⟩, l2Pairing_comm Ω ξ _, l2Pairing_congr_on hΩ
      (ξ₂ := chnsCoordPushforwardVariation a lam_s Γ ψHat δψHat)
      (fun _ _ ↦ by simp [w_bcf, b1, bcfOfCompactSupport])
      (fun _ _ ↦ by simp [w_bcf, b2, bcfOfCompactSupport])
      (fun _ _ ↦ by simp [w_bcf, b3, bcfOfCompactSupport]) (fun x hx ↦ by
        simp only [boundedToPhaseSpace_apply, w_bcf, FunLike.coe_add, Pi.add_apply, b4, bΦ'0,
          bcfOfCompactSupport, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        rw [h0_eq x hx, chnsCoordPushforwardVariation_apply]; dsimp only; ring) ξ,
      l2Pairing_comm Ω _ ξ]
  rw [hw_eq, ← l2Pairing_chnsPullbackDeriv_eq hΩ hψ hρ hξ hξ4 hΓ hδ] at hcomp
  refine hcomp.congr_of_eventuallyEq (eventually_of_mem (Metric.ball_mem_nhds 0 (half_pos hε₀))
    fun ε hε ↦ congr_arg F ?_)
  simp only [chnsCoordEquiv_apply, boundedToPhaseSpace_apply, Δ_bcf]
  refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)))
  · simp [b1, bcfOfCompactSupport]
  · simp [b2, bcfOfCompactSupport]
  · simp [b3, bcfOfCompactSupport]
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, rem, hε, ↓reduceDIte, b4, bcfOfCompactSupport,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, chnsCapillaryDensity_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]; ring

/-- Variational derivative of a local `C¹` integral functional `e(m, ρ, c̃, σ)` on `Ω`. -/
def localFunctionalDeriv (e : Space3 × ℝ × ℝ × ℝ → ℝ) (ψ : PhaseSpace) : PhaseSpace :=
  (fun x ↦ (InnerProductSpace.toDual ℝ Space3).symm
      ((fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x)).comp (inl ℝ Space3 (ℝ × ℝ × ℝ))),
   fun x ↦ fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x) (0, 1, 0, 0),
   fun x ↦ fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x) (0, 0, 1, 0),
   fun x ↦ fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x) (0, 0, 0, 1))

@[simp, grind =]
theorem localFunctionalDeriv_apply (e : Space3 × ℝ × ℝ × ℝ → ℝ) (ψ : PhaseSpace) :
    localFunctionalDeriv e ψ =
      (fun x ↦ (InnerProductSpace.toDual ℝ Space3).symm
          ((fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x)).comp (inl ℝ Space3 (ℝ × ℝ × ℝ))),
       fun x ↦ fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x) (0, 1, 0, 0),
       fun x ↦ fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x) (0, 0, 1, 0),
       fun x ↦ fderiv ℝ e (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x) (0, 0, 0, 1)) := by rfl

private noncomputable def dualInvVar : (Space3 →L[ℝ] ℝ) →L[ℝ] Space3 :=
  (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma continuousPhaseFieldOn_localFunctionalDeriv {e : Space3 × ℝ × ℝ × ℝ → ℝ}
    {Ω : Set Space3} {ψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ)
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x) (he : ContDiffOn ℝ 1 e {q | 0 < q.2.1}) :
    ContinuousPhaseFieldOn Ω (localFunctionalDeriv e ψ) := by
  rcases (continuousPhaseFieldOn_iff Ω ψ).mp hψ with ⟨hc1, hc2, hc3, hc4⟩
  have hfd := (he.continuousOn_fderiv_of_isOpen (isOpen_Ioi.preimage
    (continuous_fst.comp continuous_snd)) le_rfl).comp
    (hc1.prodMk (hc2.prodMk (hc3.prodMk hc4))) fun x hx ↦ hρ x hx
  let preInl : ((Space3 × ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (Space3 →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun L ↦ L.comp (inl ℝ Space3 (ℝ × ℝ × ℝ))
        map_add' := fun L₁ L₂ ↦ add_comp L₁ L₂ _
        map_smul' := fun r L ↦ smul_comp r L _ }
      ‖inl ℝ Space3 (ℝ × ℝ × ℝ)‖ fun L ↦ by simpa [mul_comm] using L.opNorm_comp_le _
  exact (continuousPhaseFieldOn_iff Ω _).mpr
    ⟨(dualInvVar.comp preInl).continuous.comp_continuousOn hfd,
     hfd.clm_apply continuousOn_const, hfd.clm_apply continuousOn_const,
     hfd.clm_apply continuousOn_const⟩

private lemma clm_prod4_decomp (L : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (dm : Space3) (dρ dc dσ : ℝ) :
    L (dm, dρ, dc, dσ) = ⟪(InnerProductSpace.toDual ℝ Space3).symm
        (L.comp (inl ℝ Space3 (ℝ × ℝ × ℝ))), dm⟫ +
      L (0, 1, 0, 0) * dρ + L (0, 0, 1, 0) * dc + L (0, 0, 0, 1) * dσ := by
  have hdec : (dm, dρ, dc, dσ) = inl ℝ Space3 (ℝ × ℝ × ℝ) dm +
      dρ • ((0 : Space3), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      dc • ((0 : Space3), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      dσ • ((0 : Space3), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hinl : L (inl ℝ Space3 (ℝ × ℝ × ℝ) dm) = ⟪(InnerProductSpace.toDual ℝ Space3).symm
      (L.comp (inl ℝ Space3 (ℝ × ℝ × ℝ))), dm⟫ := by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  rw [hdec, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hinl]; ring

/-- Local integral functional corollary of the coordinate chain rule (`\eqref{var2}`). -/
theorem hasVariationalDerivOn_integral_comp_chnsCoordEquiv {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {e : Space3 × ℝ × ℝ × ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (he : ContDiffOn ℝ 1 e {q | 0 < q.2.1}) (hΓ : IsAnisotropyFunction Γ)
    (hξ4 : ContDiffOn ℝ 1 (localFunctionalDeriv e (chnsCoordEquiv a lam_s Γ ψHat)).2.2.2 Ω)
    (hint : IntegrableOn (fun x ↦ e ((chnsCoordEquiv a lam_s Γ ψHat).1 x,
      (chnsCoordEquiv a lam_s Γ ψHat).2.1 x, (chnsCoordEquiv a lam_s Γ ψHat).2.2.1 x,
      (chnsCoordEquiv a lam_s Γ ψHat).2.2.2 x)) Ω volume) :
    HasVariationalDerivOn Ω (fun φ ↦ ∫ x in Ω, e ((chnsCoordEquiv a lam_s Γ φ).1 x,
        (chnsCoordEquiv a lam_s Γ φ).2.1 x, (chnsCoordEquiv a lam_s Γ φ).2.2.1 x,
        (chnsCoordEquiv a lam_s Γ φ).2.2.2 x)) ψHat
      (chnsPullbackDeriv a lam_s Γ ψHat
        (localFunctionalDeriv e (chnsCoordEquiv a lam_s Γ ψHat))) := by
  let ψ := chnsCoordEquiv a lam_s Γ ψHat; let ξ := localFunctionalDeriv e ψ
  have hS : IsOpen {q : Space3 × ℝ × ℝ × ℝ | 0 < q.2.1} :=
    isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨hm1, hρ2, hc3, hσ4⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hψ_cont : ContinuousPhaseFieldOn Ω ψ := by
    rw [continuousPhaseFieldOn_iff]
    simp only [ψ, chnsCoordEquiv_apply]
    exact ⟨hm1.continuousOn, hρ2.continuousOn, hc3.continuousOn, hσ4.continuousOn.add
      ((((hρ2.continuousOn.rpow_const fun x hx ↦ Or.inl (hρne x hx)).div_const 2).mul
        continuousOn_const).mul
        (((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1).continuous.comp_continuousOn
          (contDiffOn_gradient (k := 1) hΩ (hc3.div hρ2 hρne)).continuousOn))⟩
  have hξ_cont := continuousPhaseFieldOn_localFunctionalDeriv hψ_cont
    (fun x hx ↦ by simpa [ψ, chnsCoordEquiv_apply] using hρ x hx) he
  rw [hasVariationalDerivOn_iff]
  refine ⟨continuousPhaseFieldOn_chnsPullbackDeriv hΩ hψ hρ hξ_cont hξ4 hΓ, fun δψHat hδ ↦ ?_⟩
  rcases chnsCapillary_perturbation_data (a := a) (lam := lam_s) hΩ hψ hρ hΓ hδ with
    ⟨ε₀, hε₀, hpos_eps, h0_eq, hsupp, hsupp', hcont_ball, hcont'_ball, hderiv⟩
  rcases testSupp_spec hδ with ⟨hK, hKc, hK_sub, hδ_zero⟩
  rcases (isTestVariation_iff Ω δψHat).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  let q_eps : ℝ → Space3 → Space3 × ℝ × ℝ × ℝ := fun ε x ↦ ((ψHat + ε • δψHat).1 x,
    (ψHat + ε • δψHat).2.1 x, (ψHat + ε • δψHat).2.2.1 x,
    (ψHat + ε • δψHat).2.2.2 x + chnsCapillaryDensity a lam_s Γ (ψHat + ε • δψHat) x)
  let Φ : ℝ → Space3 → ℝ := fun ε x ↦ e (q_eps ε x)
  let Φ' : ℝ → Space3 → ℝ := fun ε x ↦ fderiv ℝ e (q_eps ε x) (δψHat.1 x, δψHat.2.1 x,
    δψHat.2.2.1 x, δψHat.2.2.2 x + chnsCapillaryPerturbDeriv a lam_s Γ ψHat δψHat ε x)
  have hΦ_cont : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ContinuousOn (Φ ε) Ω := fun ε hε ↦
    he.continuousOn.comp ((hm1.continuousOn.add (hd1.continuous.continuousOn.const_smul ε)).prodMk
      ((hρ2.continuousOn.add (hd2.continuous.continuousOn.const_smul ε)).prodMk
        ((hc3.continuousOn.add (hd3.continuous.continuousOn.const_smul ε)).prodMk
          ((hσ4.continuousOn.add (hd4.continuous.continuousOn.const_smul ε)).add
            (continuousOn_slice hcont_ball hε))))) fun x hx ↦ hpos_eps ε hε x hx
  let S := Metric.closedBall (0 : ℝ) (ε₀ / 2) ×ˢ testSupp δψHat
  have hS_sub : S ⊆ Metric.ball (0 : ℝ) ε₀ ×ˢ Ω :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) hK_sub
  have hsnd : Set.MapsTo Prod.snd S Ω := fun _ hp ↦ hK_sub hp.2
  have hlin {f g : Space3 → ℝ} (hf : ContinuousOn f Ω) (hg : ContDiff ℝ ∞ g) :
      ContinuousOn (fun p : ℝ × Space3 ↦ f p.2 + p.1 * g p.2) S := (hf.comp continuousOn_snd
    hsnd).add (continuousOn_fst.mul (hg.continuous.comp continuous_snd).continuousOn)
  have hqS : ContinuousOn (fun p : ℝ × Space3 ↦ q_eps p.1 p.2) S :=
    (((hm1.continuousOn.comp continuousOn_snd hsnd).add (continuousOn_fst.smul
      (hd1.continuous.comp continuous_snd).continuousOn)).prodMk
      ((hlin hρ2.continuousOn hd2).prodMk ((hlin hc3.continuousOn hd3).prodMk
      ((hlin hσ4.continuousOn hd4).add (hcont_ball.mono hS_sub))))).congr
      fun _ _ ↦ by simp [q_eps]
  have hΦ_cont' : ContinuousOn (fun p : ℝ × Space3 ↦ Φ' p.1 p.2) S :=
    ((he.continuousOn_fderiv_of_isOpen hS le_rfl).comp hqS fun p hp ↦ hpos_eps p.1 (hS_sub hp).1
      p.2 (hS_sub hp).2).clm_apply ((hd1.continuous.comp continuous_snd).continuousOn.prodMk
      ((hd2.continuous.comp continuous_snd).continuousOn.prodMk
      ((hd3.continuous.comp continuous_snd).continuousOn.prodMk
      ((hd4.continuous.comp continuous_snd).continuousOn.add (hcont'_ball.mono hS_sub)))))
  have hΦ_deriv : ∀ x ∈ testSupp δψHat, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      HasDerivAt (fun t ↦ Φ t x) (Φ' ε x) ε := fun x hx ε hε ↦ by
    have hmem : q_eps ε x ∈ {q : Space3 × ℝ × ℝ × ℝ | 0 < q.2.1} :=
      hpos_eps ε hε x (hK_sub hx)
    have he_diff := (he.contDiffAt (hS.mem_nhds hmem)).differentiableAt one_ne_zero
    have hdm : HasDerivAt (fun t ↦ ψHat.1 x + t • δψHat.1 x) (δψHat.1 x) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (δψHat.1 x)).const_add (ψHat.1 x)
    have ds (a b : ℝ) : HasDerivAt (fun t ↦ a + t * b) b ε := by
      simpa using ((hasDerivAt_id ε).mul_const b).const_add a
    exact he_diff.hasFDerivAt.comp_hasDerivAt ε
      (hdm.prodMk ((ds _ _).prodMk ((ds _ _).prodMk ((ds _ _).add (hderiv x hx ε hε)))))
  have hda := hasDerivAt_integral_sub_of_compact_support hΩ hK hKc hK_sub
    (by simpa [Φ, q_eps, chnsCoordEquiv_apply, chnsCapillaryDensity_apply] using hint)
    (fun ε x hx ↦ by
      have hz := hδ_zero x hx.2; dsimp only [Φ, q_eps]
      rw [hsupp ε x hx.2]; simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2])
    (fun x hx ↦ by
      have hz := hδ_zero x hx.2
      simp only [Φ', hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hsupp' x hx.2, add_zero]
      rw [show ((0 : Space3), (0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero])
    hε₀ hΦ_cont hΦ_cont' hΦ_deriv
  rw [show ∫ x in Ω, Φ' 0 x = l2Pairing Ω (chnsPullbackDeriv a lam_s Γ ψHat ξ) δψHat from by
    rw [l2Pairing_chnsPullbackDeriv_eq hΩ hψ hρ hξ_cont hξ4 hΓ hδ, l2Pairing_def]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_; dsimp only [Φ', ξ]
    rw [show q_eps 0 x = (ψ.1 x, ψ.2.1 x, ψ.2.2.1 x, ψ.2.2.2 x) by simp [q_eps, ψ,
      chnsCoordEquiv_apply, chnsCapillaryDensity_apply], clm_prod4_decomp, h0_eq x hx]
    simp only [localFunctionalDeriv_apply, chnsCoordPushforwardVariation_apply]; ring] at hda
  have hfn : (fun ε ↦ ∫ x in Ω, e ((chnsCoordEquiv a lam_s Γ (ψHat + ε • δψHat)).1 x,
      (chnsCoordEquiv a lam_s Γ (ψHat + ε • δψHat)).2.1 x,
      (chnsCoordEquiv a lam_s Γ (ψHat + ε • δψHat)).2.2.1 x,
      (chnsCoordEquiv a lam_s Γ (ψHat + ε • δψHat)).2.2.2 x)) = fun ε ↦ ∫ x in Ω, Φ ε x := by
    ext ε; simp only [Φ, q_eps, chnsCoordEquiv_apply, chnsCapillaryDensity_apply]
  exact hfn ▸ hda

end

end Papers.arxiv_2402_11116
