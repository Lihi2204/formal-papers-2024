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

public import Papers.arxiv_2402_11116.DiffuseInterfaceVariational
public import Papers.arxiv_2402_11116.LiePoissonAlgebra

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Transformed CHNS Lie–Poisson Bracket, Casimir, and Jacobi Identity

Section 3.2 (`\label{ssec:chnsPB}`, lines 1300–1365) of `arXiv:2402.11116v1` under standard Lean
axioms: the transformed CHNS Lie–Poisson bracket `\eqref{GenBkt}` (`chnsBracketDensity`,
`chnsBracketFromDerivs`, `chnsPoissonBracket`), skew-symmetry, congruence, bilinearity, Leibniz
rules, exact pullback equivalence with `gePoissonBracket`, Casimir invariance
`{F̂, S^a}^a = 0` (`chnsPoissonBracket_chnsEntropy_right`), and the functional Jacobi identity on
pullback polynomial observables (`chnsPoissonBracket_jacobi_geObservableEval`).

## Main declarations

- `Papers.arxiv_2402_11116.chnsBracketDensity`,
  `Papers.arxiv_2402_11116.chnsBracketDensity_eq_expanded`
- `Papers.arxiv_2402_11116.chnsBracketFromDerivs`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket`
- `Papers.arxiv_2402_11116.chnsPoissonBracket_smul_left`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_add_left`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_mul_left`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_eq_gePoissonBracket`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_comp_chnsCoordEquiv_eq`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_chnsEntropy_right`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_geObservableEval`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_jacobi_geObservableEval`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:chnsPB}`
  (lines 1300–1365): `\eqref{GenBkt}`, entropy Casimir, and Jacobi identity via `\eqref{hattrans}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace BoundedContinuousFunction

noncomputable section

/-! ### 1. Transformed Lie–Poisson Bracket, Bilinearity, and Leibniz Rules -/

/-- Transformed Lie–Poisson bracket integrand density (`\eqref{GenBkt}`, `main.tex:1300`–`1324`). -/
def chnsBracketDensity (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξHatF ξHatG : PhaseSpace)
    (x : Space3) : ℝ := geBracketDensity (chnsCoordEquiv a lam_s Γ ψHat)
  (chnsChainRuleDeriv a lam_s Γ ψHat ξHatF) (chnsChainRuleDeriv a lam_s Γ ψHat ξHatG) x

theorem chnsBracketDensity_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξHatF ξHatG : PhaseSpace)
    (x : Space3) : chnsBracketDensity a lam_s Γ ψHat ξHatF ξHatG x = geBracketDensity
      (chnsCoordEquiv a lam_s Γ ψHat) (chnsChainRuleDeriv a lam_s Γ ψHat ξHatF)
      (chnsChainRuleDeriv a lam_s Γ ψHat ξHatG) x := by rfl

/-- Explicit expanded coordinate expression matching `\eqref{GenBkt}` (`main.tex:1300`–`1324`). -/
theorem chnsBracketDensity_eq_expanded (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat ξHatF ξHatG : PhaseSpace) (x : Space3) :
    chnsBracketDensity a lam_s Γ ψHat ξHatF ξHatG x =
      -(⟪ψHat.1 x, fderiv ℝ ξHatG.1 x (ξHatF.1 x) - fderiv ℝ ξHatF.1 x (ξHatG.1 x)⟫ +
        ψHat.2.1 x * (⟪ξHatF.1 x, ∇ (fun y ↦ ξHatG.2.1 y - (a / 2) * ψHat.2.1 y ^ (a - 1) *
          lam_s * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) ^ 2 * ξHatG.2.2.2 y -
          (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * TauCeti.PDE.divVec (fun z ↦ (ψHat.2.1 z ^ a *
            lam_s * Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z) * ξHatG.2.2.2 z) •
            ∇ Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) y) x⟫ -
          ⟪ξHatG.1 x, ∇ (fun y ↦ ξHatF.2.1 y - (a / 2) * ψHat.2.1 y ^ (a - 1) * lam_s *
            Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) ^ 2 * ξHatF.2.2.2 y -
            (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * TauCeti.PDE.divVec (fun z ↦ (ψHat.2.1 z ^ a *
              lam_s * Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z) * ξHatF.2.2.2 z) •
              ∇ Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) y) x⟫) +
        (ψHat.2.2.2 x + (ψHat.2.1 x ^ a / 2) * lam_s *
          Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2) *
          (⟪ξHatF.1 x, ∇ ξHatG.2.2.2 x⟫ - ⟪ξHatG.1 x, ∇ ξHatF.2.2.2 x⟫) +
        ψHat.2.2.1 x * (⟪ξHatF.1 x, ∇ (fun y ↦ ξHatG.2.2.1 y + (1 / ψHat.2.1 y) *
          TauCeti.PDE.divVec (fun z ↦ (ψHat.2.1 z ^ a * lam_s * Γ (∇ (fun w ↦
            ψHat.2.2.1 w / ψHat.2.1 w) z) * ξHatG.2.2.2 z) •
            ∇ Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) y) x⟫ -
          ⟪ξHatG.1 x, ∇ (fun y ↦ ξHatF.2.2.1 y + (1 / ψHat.2.1 y) * TauCeti.PDE.divVec (fun z ↦
            (ψHat.2.1 z ^ a * lam_s * Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z) *
              ξHatF.2.2.2 z) • ∇ Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) y) x⟫)) := by
  simp only [chnsBracketDensity_def, geBracketDensity_apply, chnsCoordEquiv_apply,
    chnsChainRuleDeriv_apply]

/-- Pointwise skew-symmetry of `chnsBracketDensity`. -/
theorem chnsBracketDensity_skew (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξHatF ξHatG : PhaseSpace)
    (x : Space3) : chnsBracketDensity a lam_s Γ ψHat ξHatF ξHatG x =
      -chnsBracketDensity a lam_s Γ ψHat ξHatG ξHatF x := geBracketDensity_skew _ _ _ x

@[simp, grind =]
theorem chnsBracketDensity_self (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξHat : PhaseSpace)
    (x : Space3) : chnsBracketDensity a lam_s Γ ψHat ξHat ξHat x = 0 :=
  geBracketDensity_self _ _ x

/-- Transformed CHNS Lie–Poisson bracket evaluated from derivative fields (`\eqref{GenBkt}`). -/
def chnsBracketFromDerivs (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (ψHat ξHatF ξHatG : PhaseSpace) : ℝ :=
  ∫ x in Ω, chnsBracketDensity a lam_s Γ ψHat ξHatF ξHatG x

theorem chnsBracketFromDerivs_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (ψHat ξHatF ξHatG : PhaseSpace) : chnsBracketFromDerivs a lam_s Γ Ω ψHat ξHatF ξHatG =
      ∫ x in Ω, chnsBracketDensity a lam_s Γ ψHat ξHatF ξHatG x := by rfl

/-- Exact rewrite of `chnsBracketFromDerivs` as `geBracketFromDerivs` via `chnsCoordEquiv` and
`chnsChainRuleDeriv`. -/
theorem chnsBracketFromDerivs_eq_geBracketFromDerivs (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (Ω : Set Space3) (ψHat ξHatF ξHatG : PhaseSpace) :
    chnsBracketFromDerivs a lam_s Γ Ω ψHat ξHatF ξHatG =
      geBracketFromDerivs Ω (chnsCoordEquiv a lam_s Γ ψHat)
        (chnsChainRuleDeriv a lam_s Γ ψHat ξHatF)
        (chnsChainRuleDeriv a lam_s Γ ψHat ξHatG) := by
  rw [chnsBracketFromDerivs_def, geBracketFromDerivs_def]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun _ ↦ rfl)

/-- Antisymmetry `{F, G}^a = -{G, F}^a` for `chnsBracketFromDerivs`. -/
theorem chnsBracketFromDerivs_skew (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (ψHat ξHatF ξHatG : PhaseSpace) : chnsBracketFromDerivs a lam_s Γ Ω ψHat ξHatF ξHatG =
      -chnsBracketFromDerivs a lam_s Γ Ω ψHat ξHatG ξHatF := by
  simp only [chnsBracketFromDerivs_eq_geBracketFromDerivs]; exact geBracketFromDerivs_skew Ω _ _ _

@[simp, grind =]
theorem chnsBracketFromDerivs_self (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (ψHat ξHat : PhaseSpace) : chnsBracketFromDerivs a lam_s Γ Ω ψHat ξHat ξHat = 0 := by
  rw [chnsBracketFromDerivs_eq_geBracketFromDerivs]; exact geBracketFromDerivs_self Ω _ _

private abbrev EqOn4 (Ω : Set Space3) (ξ₁ ξ₂ : PhaseSpace) : Prop := ∀ x ∈ Ω,
  ξ₁.1 x = ξ₂.1 x ∧ ξ₁.2.1 x = ξ₂.2.1 x ∧ ξ₁.2.2.1 x = ξ₂.2.2.1 x ∧ ξ₁.2.2.2 x = ξ₂.2.2.2 x

private lemma chnsChainRuleDeriv_congr_on {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (ψHat : PhaseSpace) {ζ₁ ζ₂ : PhaseSpace} (hζ : EqOn4 Ω ζ₁ ζ₂) :
    EqOn4 Ω (chnsChainRuleDeriv a lam_s Γ ψHat ζ₁) (chnsChainRuleDeriv a lam_s Γ ψHat ζ₂) := by
  intro x hx
  have hdiv := divVec_congr_eventuallyEq3 (F₁ := chnsCapFlux a lam_s Γ ψHat ζ₁.2.2.2)
    (F₂ := chnsCapFlux a lam_s Γ ψHat ζ₂.2.2.2) (eventually_of_mem (hΩ.mem_nhds hx)
      fun y hy ↦ by simp only [chnsCapFlux_apply, (hζ y hy).2.2.2])
  rcases hζ x hx with ⟨e1, e2, e3, e4⟩
  simp only [chnsChainRuleDeriv_eq_flux]
  exact ⟨e1, by rw [e2, e4, hdiv], by rw [e3, hdiv], e4⟩

/-- Congruence of `chnsBracketFromDerivs` on open `Ω` when derivative fields agree on `Ω`. -/
theorem chnsBracketFromDerivs_congr_on {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξF₁ ξF₂ ξG₁ ξG₂ : PhaseSpace}
    (hF : ∀ x ∈ Ω, ξF₁.1 x = ξF₂.1 x ∧ ξF₁.2.1 x = ξF₂.2.1 x ∧
      ξF₁.2.2.1 x = ξF₂.2.2.1 x ∧ ξF₁.2.2.2 x = ξF₂.2.2.2 x)
    (hG : ∀ x ∈ Ω, ξG₁.1 x = ξG₂.1 x ∧ ξG₁.2.1 x = ξG₂.2.1 x ∧
      ξG₁.2.2.1 x = ξG₂.2.2.1 x ∧ ξG₁.2.2.2 x = ξG₂.2.2.2 x) :
    chnsBracketFromDerivs a lam_s Γ Ω ψHat ξF₁ ξG₁ =
      chnsBracketFromDerivs a lam_s Γ Ω ψHat ξF₂ ξG₂ := by
  simp only [chnsBracketFromDerivs_eq_geBracketFromDerivs]
  exact geBracketFromDerivs_congr_on hΩ
    (chnsChainRuleDeriv_congr_on hΩ ψHat hF) (chnsChainRuleDeriv_congr_on hΩ ψHat hG)

/-- Transformed CHNS Lie–Poisson bracket `{F̂, Ĝ}^a` on `Ω` (`\eqref{GenBkt}`). -/
def chnsPoissonBracket (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (FHat GHat : PhaseSpace → ℝ) (ψHat : PhaseSpace) : ℝ := chnsBracketFromDerivs a lam_s Γ Ω
  ψHat (variationalDeriv Ω FHat ψHat) (variationalDeriv Ω GHat ψHat)

theorem chnsPoissonBracket_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (FHat GHat : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsPoissonBracket a lam_s Γ Ω FHat GHat ψHat = chnsBracketFromDerivs a lam_s Γ Ω ψHat
      (variationalDeriv Ω FHat ψHat) (variationalDeriv Ω GHat ψHat) := by rfl

/-- Antisymmetry `{F̂, Ĝ}^a = -{Ĝ, F̂}^a` of `chnsPoissonBracket`. -/
theorem chnsPoissonBracket_skew (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (FHat GHat : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsPoissonBracket a lam_s Γ Ω FHat GHat ψHat =
      -chnsPoissonBracket a lam_s Γ Ω GHat FHat ψHat := chnsBracketFromDerivs_skew _ _ _ _ _ _ _

@[simp, grind =]
theorem chnsPoissonBracket_self (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (FHat : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsPoissonBracket a lam_s Γ Ω FHat FHat ψHat = 0 := chnsBracketFromDerivs_self _ _ _ _ _ _

/-- On open `Ω`, `chnsPoissonBracket` equals `chnsBracketFromDerivs` for any genuine variational
derivatives `ξHatF`, `ξHatG`. -/
theorem chnsPoissonBracket_eq_of_hasVariationalDerivOn {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {FHat GHat : PhaseSpace → ℝ} {ψHat ξHatF ξHatG : PhaseSpace}
    (hF : HasVariationalDerivOn Ω FHat ψHat ξHatF)
    (hG : HasVariationalDerivOn Ω GHat ψHat ξHatG) :
    chnsPoissonBracket a lam_s Γ Ω FHat GHat ψHat =
      chnsBracketFromDerivs a lam_s Γ Ω ψHat ξHatF ξHatG :=
  chnsBracketFromDerivs_congr_on hΩ (hF.variationalDeriv_eq_on hΩ) (hG.variationalDeriv_eq_on hΩ)

private lemma smoothPhaseFieldOn_chnsChainRuleDeriv {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat ξHat : PhaseSpace} (hρ_cd : ContDiffOn ℝ 3 ψHat.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 3 ψHat.2.2.1 Ω) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hξ : SmoothPhaseFieldOn 1 Ω ξHat) (hξ4 : ContDiffOn ℝ 2 ξHat.2.2.2 Ω)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) :
    SmoothPhaseFieldOn 1 Ω (chnsChainRuleDeriv a lam_s Γ ψHat ξHat) := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ξHat).mp hξ with ⟨hξ1, hξ2, hξ3, hξ4_1⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hdiv := contDiffOn_divVec (k := 1) hΩ (chnsCapFlux_contDiffOn (k := 2) (a := a)
    (lam_s := lam_s) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ3 hξ4)
  have hΓ_sq := (hΓ3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn.comp (contDiffOn_gradient
    (k := 1) hΩ ((hc_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).div (hρ_cd.of_le (by norm_num :
    (2 : ℕ∞ω) ≤ 3)) hρne)) fun _ _ ↦ Set.mem_univ _
  rw [smoothPhaseFieldOn_iff, chnsChainRuleDeriv_eq_flux]
  refine ⟨hξ1, (hξ2.sub ((((contDiffOn_const.mul ((fun x hx ↦ ((hρ_cd x hx).rpow_const_of_ne
    (hρne x hx) (p := a - 1)).of_le (by norm_num)) : ContDiffOn ℝ 1 _ Ω)).mul
    contDiffOn_const).mul hΓ_sq).mul hξ4_1)).sub
    (((hc_cd.of_le (by norm_num)).div (hρ1.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul
    hdiv), hξ3.add ((contDiffOn_const.div hρ1 hρne).mul hdiv), hξ4_1⟩

private lemma chnsChainRuleDeriv_smul_on {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (c : ℝ) {ψHat ξHat : PhaseSpace} (hρ_cd : ContDiffOn ℝ 2 ψHat.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 2 ψHat.2.2.1 Ω) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (hξ4 : ContDiffOn ℝ 1 ξHat.2.2.2 Ω) : EqOn4 Ω
      (chnsChainRuleDeriv a lam_s Γ ψHat (c • ξHat))
      (c • chnsChainRuleDeriv a lam_s Γ ψHat ξHat) := fun x hx ↦ by
  have hF := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1) hξ4
  have hfc : chnsCapFlux a lam_s Γ ψHat (c • ξHat).2.2.2 =
      fun y ↦ c • chnsCapFlux a lam_s Γ ψHat ξHat.2.2.2 y := by
    funext y; simp only [chnsCapFlux_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_smul]
    exact congr_arg (· • _) (by ring)
  have hdiv := (congr_arg (fun F ↦ TauCeti.PDE.divVec F x) hfc).trans
    (divVec_const_smul_apply c ((hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero))
  simp only [chnsChainRuleDeriv_eq_flux]
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> · rw [hdiv]
                                  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
                                    smul_eq_mul]
                                  ring

private lemma chnsChainRuleDeriv_add_on {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξ₁ ξ₂ : PhaseSpace} (hρ_cd : ContDiffOn ℝ 2 ψHat.2.1 Ω)
    (hc_cd : ContDiffOn ℝ 2 ψHat.2.2.1 Ω) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (h14 : ContDiffOn ℝ 1 ξ₁.2.2.2 Ω)
    (h24 : ContDiffOn ℝ 1 ξ₂.2.2.2 Ω) : EqOn4 Ω (chnsChainRuleDeriv a lam_s Γ ψHat (ξ₁ + ξ₂))
      (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁ + chnsChainRuleDeriv a lam_s Γ ψHat ξ₂) := by
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hF1 := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq h14
  have hF2 := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq h24
  intro x hx
  have hfa : chnsCapFlux a lam_s Γ ψHat (ξ₁ + ξ₂).2.2.2 =
      chnsCapFlux a lam_s Γ ψHat ξ₁.2.2.2 + chnsCapFlux a lam_s Γ ψHat ξ₂.2.2.2 := by
    ext y; simp only [chnsCapFlux_apply, Prod.snd_add, Pi.add_apply, mul_add, add_smul]
  have hdiv := (congr_arg (fun F ↦ TauCeti.PDE.divVec F x) hfa).trans (TauCeti.PDE.divVec_add
    ((hF1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    ((hF2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero))
  simp only [chnsChainRuleDeriv_eq_flux]
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> · rw [hdiv]; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
                                  ring

private lemma chnsBracketFromDerivs_smul_left {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (c : ℝ) {ψHat ξF ξG : PhaseSpace} (hρc : ContDiffOn ℝ 3 ψHat.2.1 Ω)
    (hcc : ContDiffOn ℝ 3 ψHat.2.2.1 Ω) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (hsF : SmoothPhaseFieldOn 1 Ω ξF) (hξF4 : ContDiffOn ℝ 2 ξF.2.2.2 Ω) :
    chnsBracketFromDerivs a lam_s Γ Ω ψHat (c • ξF) ξG =
      c * chnsBracketFromDerivs a lam_s Γ Ω ψHat ξF ξG := by
  rw [chnsBracketFromDerivs_eq_geBracketFromDerivs, geBracketFromDerivs_congr_on hΩ
    (chnsChainRuleDeriv_smul_on hΩ c (hρc.of_le (by norm_num)) (hcc.of_le (by norm_num)) hρ hΓ
      (hξF4.of_le (by norm_num))) fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
    geBracketFromDerivs_smul_left hΩ c _ (smoothPhaseFieldOn_chnsChainRuleDeriv hΩ hρc hcc hρ hsF
      hξF4 hΓ hΓ3) _, ← chnsBracketFromDerivs_eq_geBracketFromDerivs]

private lemma chnsBracketFromDerivs_add_left {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξF₁ ξF₂ ξG : PhaseSpace} (hρc : ContDiffOn ℝ 3 ψHat.2.1 Ω)
    (hcc : ContDiffOn ℝ 3 ψHat.2.2.1 Ω) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (hs₁ : SmoothPhaseFieldOn 1 Ω ξF₁) (hs₂ : SmoothPhaseFieldOn 1 Ω ξF₂)
    (h₁4 : ContDiffOn ℝ 2 ξF₁.2.2.2 Ω) (h₂4 : ContDiffOn ℝ 2 ξF₂.2.2.2 Ω)
    (hi₁ : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF₁ ξG) Ω volume)
    (hi₂ : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF₂ ξG) Ω volume) :
    chnsBracketFromDerivs a lam_s Γ Ω ψHat (ξF₁ + ξF₂) ξG =
      chnsBracketFromDerivs a lam_s Γ Ω ψHat ξF₁ ξG +
        chnsBracketFromDerivs a lam_s Γ Ω ψHat ξF₂ ξG := by
  rw [chnsBracketFromDerivs_eq_geBracketFromDerivs, geBracketFromDerivs_congr_on hΩ
    (chnsChainRuleDeriv_add_on hΩ (hρc.of_le (by norm_num)) (hcc.of_le (by norm_num)) hρ hΓ
      (h₁4.of_le (by norm_num)) (h₂4.of_le (by norm_num))) fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
    geBracketFromDerivs_add_left hΩ _ (smoothPhaseFieldOn_chnsChainRuleDeriv hΩ hρc hcc hρ hs₁
      h₁4 hΓ hΓ3) (smoothPhaseFieldOn_chnsChainRuleDeriv hΩ hρc hcc hρ hs₂ h₂4 hΓ hΓ3)
      (hi₁.congr_fun (fun _ _ ↦ rfl) hΩ.measurableSet) (hi₂.congr_fun (fun _ _ ↦ rfl)
      hΩ.measurableSet), ← chnsBracketFromDerivs_eq_geBracketFromDerivs,
    ← chnsBracketFromDerivs_eq_geBracketFromDerivs]

/-- Left scalar linearity of `chnsPoissonBracket`. -/
theorem chnsPoissonBracket_smul_left {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (c : ℝ) {FHat GHat : PhaseSpace → ℝ} {ψHat ξHatF ξHatG : PhaseSpace}
    (hρ_cd : ContDiffOn ℝ 3 ψHat.2.1 Ω) (hc_cd : ContDiffOn ℝ 3 ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hF : HasVariationalDerivOn Ω FHat ψHat ξHatF)
    (hG : HasVariationalDerivOn Ω GHat ψHat ξHatG) (hsF : SmoothPhaseFieldOn 1 Ω ξHatF)
    (hξF4 : ContDiffOn ℝ 2 ξHatF.2.2.2 Ω) : chnsPoissonBracket a lam_s Γ Ω
      (fun φ ↦ c * FHat φ) GHat ψHat = c * chnsPoissonBracket a lam_s Γ Ω FHat GHat ψHat := by
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ (hF.const_smul Ω c) hG,
    chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hG,
    chnsBracketFromDerivs_smul_left hΩ c hρ_cd hc_cd hρ hΓ hΓ3 hsF hξF4]

/-- Right scalar linearity of `chnsPoissonBracket`. -/
theorem chnsPoissonBracket_smul_right {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (c : ℝ) {FHat GHat : PhaseSpace → ℝ} {ψHat ξHatF ξHatG : PhaseSpace}
    (hρ_cd : ContDiffOn ℝ 3 ψHat.2.1 Ω) (hc_cd : ContDiffOn ℝ 3 ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hF : HasVariationalDerivOn Ω FHat ψHat ξHatF)
    (hG : HasVariationalDerivOn Ω GHat ψHat ξHatG) (hsG : SmoothPhaseFieldOn 1 Ω ξHatG)
    (hξG4 : ContDiffOn ℝ 2 ξHatG.2.2.2 Ω) : chnsPoissonBracket a lam_s Γ Ω FHat
      (fun φ ↦ c * GHat φ) ψHat = c * chnsPoissonBracket a lam_s Γ Ω FHat GHat ψHat := by
  rw [chnsPoissonBracket_skew, chnsPoissonBracket_smul_left hΩ c hρ_cd hc_cd hρ hΓ hΓ3 hG hF hsG
    hξG4, chnsPoissonBracket_skew]; ring

/-- Left additivity of `chnsPoissonBracket`. -/
theorem chnsPoissonBracket_add_left {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {F₁ F₂ GHat : PhaseSpace → ℝ} {ψHat ξF₁ ξF₂ ξG : PhaseSpace}
    (hρ_cd : ContDiffOn ℝ 3 ψHat.2.1 Ω) (hc_cd : ContDiffOn ℝ 3 ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hF₁ : HasVariationalDerivOn Ω F₁ ψHat ξF₁)
    (hF₂ : HasVariationalDerivOn Ω F₂ ψHat ξF₂) (hG : HasVariationalDerivOn Ω GHat ψHat ξG)
    (hs₁ : SmoothPhaseFieldOn 1 Ω ξF₁) (hs₂ : SmoothPhaseFieldOn 1 Ω ξF₂)
    (h₁4 : ContDiffOn ℝ 2 ξF₁.2.2.2 Ω) (h₂4 : ContDiffOn ℝ 2 ξF₂.2.2.2 Ω)
    (hi₁ : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF₁ ξG) Ω volume)
    (hi₂ : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF₂ ξG) Ω volume) :
    chnsPoissonBracket a lam_s Γ Ω (fun φ ↦ F₁ φ + F₂ φ) GHat ψHat =
      chnsPoissonBracket a lam_s Γ Ω F₁ GHat ψHat +
        chnsPoissonBracket a lam_s Γ Ω F₂ GHat ψHat := by
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ (hF₁.add hΩ hF₂) hG,
    chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hF₁ hG,
    chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hF₂ hG,
    chnsBracketFromDerivs_add_left hΩ hρ_cd hc_cd hρ hΓ hΓ3 hs₁ hs₂ h₁4 h₂4 hi₁ hi₂]

/-- Right additivity of `chnsPoissonBracket`. -/
theorem chnsPoissonBracket_add_right {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {FHat G₁ G₂ : PhaseSpace → ℝ} {ψHat ξF ξG₁ ξG₂ : PhaseSpace}
    (hρ_cd : ContDiffOn ℝ 3 ψHat.2.1 Ω) (hc_cd : ContDiffOn ℝ 3 ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hF : HasVariationalDerivOn Ω FHat ψHat ξF)
    (hG₁ : HasVariationalDerivOn Ω G₁ ψHat ξG₁) (hG₂ : HasVariationalDerivOn Ω G₂ ψHat ξG₂)
    (hs₁ : SmoothPhaseFieldOn 1 Ω ξG₁) (hs₂ : SmoothPhaseFieldOn 1 Ω ξG₂)
    (h₁4 : ContDiffOn ℝ 2 ξG₁.2.2.2 Ω) (h₂4 : ContDiffOn ℝ 2 ξG₂.2.2.2 Ω)
    (hi₁ : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF ξG₁) Ω volume)
    (hi₂ : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF ξG₂) Ω volume) :
    chnsPoissonBracket a lam_s Γ Ω FHat (fun φ ↦ G₁ φ + G₂ φ) ψHat =
      chnsPoissonBracket a lam_s Γ Ω FHat G₁ ψHat +
        chnsPoissonBracket a lam_s Γ Ω FHat G₂ ψHat := by
  have sk {ζ₁ ζ₂} (h : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ζ₁ ζ₂) Ω volume) :=
    h.neg.congr_fun (fun x _ ↦ (chnsBracketDensity_skew _ _ _ _ _ _ x).symm) hΩ.measurableSet
  rw [chnsPoissonBracket_skew, chnsPoissonBracket_add_left hΩ hρ_cd hc_cd hρ hΓ hΓ3 hG₁ hG₂ hF hs₁
    hs₂ h₁4 h₂4 (sk hi₁) (sk hi₂), chnsPoissonBracket_skew a lam_s Γ Ω G₁ FHat ψHat,
    chnsPoissonBracket_skew a lam_s Γ Ω G₂ FHat ψHat]; ring

private lemma integrableOn_chnsBracketDensity_smul_left {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (c : ℝ) {ψHat ξF ξG : PhaseSpace}
    (hρc : ContDiffOn ℝ 3 ψHat.2.1 Ω) (hcc : ContDiffOn ℝ 3 ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hξF : SmoothPhaseFieldOn 1 Ω ξF)
    (hξF4 : ContDiffOn ℝ 2 ξF.2.2.2 Ω)
    (hi : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF ξG) Ω volume) :
    IntegrableOn (chnsBracketDensity a lam_s Γ ψHat (c • ξF) ξG) Ω volume := by
  have hcr := chnsChainRuleDeriv_smul_on (a := a) (lam_s := lam_s) hΩ c (hρc.of_le (by norm_num))
    (hcc.of_le (by norm_num)) hρ hΓ (hξF4.of_le (by norm_num))
  have hs_cr := smoothPhaseFieldOn_chnsChainRuleDeriv (a := a) (lam_s := lam_s) hΩ hρc hcc hρ hξF
    hξF4 hΓ hΓ3
  refine IntegrableOn.congr_fun (hi.const_mul c) (fun x hx ↦ ?_) hΩ.measurableSet
  have hU := hΩ.mem_nhds hx
  have ev1 : (chnsChainRuleDeriv a lam_s Γ ψHat (c • ξF)).1 =ᶠ[𝓝 x]
      (c • chnsChainRuleDeriv a lam_s Γ ψHat ξF).1 := eventually_of_mem hU fun y hy ↦ (hcr y hy).1
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hs_cr hx with ⟨hd1, _, _, _⟩
  rw [chnsBracketDensity_def, chnsBracketDensity_def]
  simp only [geBracketDensity_apply, (hcr x hx).1, ev1.fderiv_eq,
    gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcr y hy).2.1),
    gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcr y hy).2.2.1),
    gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hcr y hy).2.2.2),
    Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, (hd1.hasFDerivAt.const_smul c).fderiv,
    ContinuousLinearMap.map_smul, smul_apply, gradient_const_smul, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]; ring

/-- Left Leibniz derivation rule `{F̂ * Ĝ, Ĥ}^a = F̂ {Ĝ, Ĥ}^a + Ĝ {F̂, Ĥ}^a`. -/
theorem chnsPoissonBracket_mul_left {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {FHat GHat HHat : PhaseSpace → ℝ} {ψHat ξF ξG ξH : PhaseSpace}
    (hρ_cd : ContDiffOn ℝ 3 ψHat.2.1 Ω) (hc_cd : ContDiffOn ℝ 3 ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hF : HasVariationalDerivOn Ω FHat ψHat ξF)
    (hG : HasVariationalDerivOn Ω GHat ψHat ξG) (hH : HasVariationalDerivOn Ω HHat ψHat ξH)
    (hsF : SmoothPhaseFieldOn 1 Ω ξF) (hsG : SmoothPhaseFieldOn 1 Ω ξG)
    (hξF4 : ContDiffOn ℝ 2 ξF.2.2.2 Ω) (hξG4 : ContDiffOn ℝ 2 ξG.2.2.2 Ω)
    (hiF : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF ξH) Ω volume)
    (hiG : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξG ξH) Ω volume) :
    chnsPoissonBracket a lam_s Γ Ω (fun φ ↦ FHat φ * GHat φ) HHat ψHat =
      FHat ψHat * chnsPoissonBracket a lam_s Γ Ω GHat HHat ψHat +
        GHat ψHat * chnsPoissonBracket a lam_s Γ Ω FHat HHat ψHat := by
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ (hF.mul hΩ hG) hH,
    chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hH,
    chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hG hH,
    chnsBracketFromDerivs_add_left hΩ hρ_cd hc_cd hρ hΓ hΓ3 (smoothPhaseFieldOn_smul (GHat ψHat)
      hsF) (smoothPhaseFieldOn_smul (FHat ψHat) hsG) (hξF4.const_smul (GHat ψHat))
      (hξG4.const_smul (FHat ψHat))
      (integrableOn_chnsBracketDensity_smul_left hΩ _ hρ_cd hc_cd hρ hΓ hΓ3 hsF hξF4 hiF)
      (integrableOn_chnsBracketDensity_smul_left hΩ _ hρ_cd hc_cd hρ hΓ hΓ3 hsG hξG4 hiG),
    chnsBracketFromDerivs_smul_left hΩ _ hρ_cd hc_cd hρ hΓ hΓ3 hsF hξF4,
    chnsBracketFromDerivs_smul_left hΩ _ hρ_cd hc_cd hρ hΓ hΓ3 hsG hξG4, add_comm]

/-- Right Leibniz derivation rule `{F̂, Ĝ * Ĥ}^a = Ĝ {F̂, Ĥ}^a + Ĥ {F̂, Ĝ}^a`. -/
theorem chnsPoissonBracket_mul_right {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {FHat GHat HHat : PhaseSpace → ℝ} {ψHat ξF ξG ξH : PhaseSpace}
    (hρ_cd : ContDiffOn ℝ 3 ψHat.2.1 Ω) (hc_cd : ContDiffOn ℝ 3 ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hF : HasVariationalDerivOn Ω FHat ψHat ξF)
    (hG : HasVariationalDerivOn Ω GHat ψHat ξG) (hH : HasVariationalDerivOn Ω HHat ψHat ξH)
    (hsG : SmoothPhaseFieldOn 1 Ω ξG) (hsH : SmoothPhaseFieldOn 1 Ω ξH)
    (hξG4 : ContDiffOn ℝ 2 ξG.2.2.2 Ω) (hξH4 : ContDiffOn ℝ 2 ξH.2.2.2 Ω)
    (hiG : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF ξG) Ω volume)
    (hiH : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ξF ξH) Ω volume) :
    chnsPoissonBracket a lam_s Γ Ω FHat (fun φ ↦ GHat φ * HHat φ) ψHat =
      GHat ψHat * chnsPoissonBracket a lam_s Γ Ω FHat HHat ψHat +
        HHat ψHat * chnsPoissonBracket a lam_s Γ Ω FHat GHat ψHat := by
  have sk {ζ₁ ζ₂} (h : IntegrableOn (chnsBracketDensity a lam_s Γ ψHat ζ₁ ζ₂) Ω volume) :=
    h.neg.congr_fun (fun x _ ↦ (chnsBracketDensity_skew _ _ _ _ _ _ x).symm) hΩ.measurableSet
  rw [chnsPoissonBracket_skew, chnsPoissonBracket_mul_left hΩ hρ_cd hc_cd hρ hΓ hΓ3 hG hH hF hsG
    hsH hξG4 hξH4 (sk hiG) (sk hiH), chnsPoissonBracket_skew a lam_s Γ Ω HHat FHat ψHat,
    chnsPoissonBracket_skew a lam_s Γ Ω GHat FHat ψHat]; ring

/-! ### 2. Pullback Equivalence, Entropy Casimir, and Pullback Jacobi Identity -/

/-- Exact equivalence `{F̂, Ĝ}^a(ψ̂) = {F, G}(chnsCoordEquiv a λ_s Γ ψ̂)` between
`\eqref{GenBkt}` and the Gibbs–Euler bracket `\eqref{PB1}`. -/
theorem chnsPoissonBracket_eq_gePoissonBracket {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {F G FHat GHat : PhaseSpace → ℝ} {ψHat ξF ξG : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F (chnsCoordEquiv a lam_s Γ ψHat) ξF)
    (hG : HasVariationalDerivOn Ω G (chnsCoordEquiv a lam_s Γ ψHat) ξG)
    (hFHat : HasVariationalDerivOn Ω FHat ψHat (chnsPullbackDeriv a lam_s Γ ψHat ξF))
    (hGHat : HasVariationalDerivOn Ω GHat ψHat (chnsPullbackDeriv a lam_s Γ ψHat ξG)) :
    chnsPoissonBracket a lam_s Γ Ω FHat GHat ψHat =
      gePoissonBracket Ω F G (chnsCoordEquiv a lam_s Γ ψHat) := by
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hFHat hGHat,
    chnsBracketFromDerivs_eq_geBracketFromDerivs, chnsChainRuleDeriv_chnsPullbackDeriv,
    chnsChainRuleDeriv_chnsPullbackDeriv, gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hG]

/-- Pullback equivalence directly for compositions `F ∘ Φ` and `G ∘ Φ` under
`hasVariationalDerivOn_comp_chnsCoordEquiv`. -/
theorem chnsPoissonBracket_comp_chnsCoordEquiv_eq {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {F G : PhaseSpace → ℝ} {ψHat ξF ξG : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hξF : ContinuousPhaseFieldOn Ω ξF) (hξG : ContinuousPhaseFieldOn Ω ξG)
    (hξF4 : ContDiffOn ℝ 1 ξF.2.2.2 Ω) (hξG4 : ContDiffOn ℝ 1 ξG.2.2.2 Ω)
    (hΓ : IsAnisotropyFunction Γ) {LF LG : BoundedPhaseSpace →L[ℝ] ℝ}
    (hLF : HasFDerivAt (fun b ↦ F (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b)) LF 0)
    (hLG : HasFDerivAt (fun b ↦ G (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b)) LG 0)
    (hLF_eq : ∀ b : BoundedPhaseSpace, (∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∉ K,
        (boundedToPhaseSpace b).1 x = 0 ∧ (boundedToPhaseSpace b).2.1 x = 0 ∧
        (boundedToPhaseSpace b).2.2.1 x = 0 ∧ (boundedToPhaseSpace b).2.2.2 x = 0) →
      LF b = l2Pairing Ω ξF (boundedToPhaseSpace b))
    (hLG_eq : ∀ b : BoundedPhaseSpace, (∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∉ K,
        (boundedToPhaseSpace b).1 x = 0 ∧ (boundedToPhaseSpace b).2.1 x = 0 ∧
        (boundedToPhaseSpace b).2.2.1 x = 0 ∧ (boundedToPhaseSpace b).2.2.2 x = 0) →
      LG b = l2Pairing Ω ξG (boundedToPhaseSpace b))
    (hF : HasVariationalDerivOn Ω F (chnsCoordEquiv a lam_s Γ ψHat) ξF)
    (hG : HasVariationalDerivOn Ω G (chnsCoordEquiv a lam_s Γ ψHat) ξG) :
    chnsPoissonBracket a lam_s Γ Ω (fun φ ↦ F (chnsCoordEquiv a lam_s Γ φ))
        (fun φ ↦ G (chnsCoordEquiv a lam_s Γ φ)) ψHat =
      gePoissonBracket Ω F G (chnsCoordEquiv a lam_s Γ ψHat) :=
  chnsPoissonBracket_eq_gePoissonBracket hΩ hF hG
    (hasVariationalDerivOn_comp_chnsCoordEquiv hΩ hψ hρ hξF hξF4 hΓ hLF hLF_eq)
    (hasVariationalDerivOn_comp_chnsCoordEquiv hΩ hψ hρ hξG hξG4 hΓ hLG hLG_eq)

/-- Casimir invariance `{F̂, S^a}^a(ψ̂) = 0` (`main.tex:1343`). -/
theorem chnsPoissonBracket_chnsEntropy_right {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    {FHat : PhaseSpace → ℝ} {ξHatF : PhaseSpace} (hF : HasVariationalDerivOn Ω FHat ψHat ξHatF) :
    chnsPoissonBracket a lam_s Γ Ω FHat (chnsEntropy a lam_s Γ Ω) ψHat = 0 := by
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hF
    (hasVariationalDerivOn_chnsEntropy hΩ hψ hρ hΓ hσ_int hcap_int),
    chnsBracketFromDerivs_eq_geBracketFromDerivs, chnsChainRuleDeriv_chnsEntropyDeriv]
  exact geBracketFromDerivs_geEntropy_right_of_isCompactSmoothDomain Ω _ _

/-- Continuity of `chnsCoordEquiv a λ_s Γ ψHat` on open `Ω` from `C²` regularity of `ψHat` and
positive density. -/
theorem continuousPhaseFieldOn_chnsCoordEquiv {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ) :
    ContinuousPhaseFieldOn Ω (chnsCoordEquiv a lam_s Γ ψHat) := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨hm1, hρ2, hc3, hσ4⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  rw [chnsCoordEquiv_apply, continuousPhaseFieldOn_iff]
  exact ⟨hm1.continuousOn, hρ2.continuousOn, hc3.continuousOn, hσ4.continuousOn.add
    ((((hρ2.continuousOn.rpow_const fun x hx ↦ Or.inl (hρne x hx)).div_const 2).mul
      continuousOn_const).mul
      (((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1).continuous.comp_continuousOn
        (contDiffOn_gradient (k := 1) hΩ (hc3.div hρ2 hρne)).continuousOn))⟩

private lemma continuousPhaseFieldOn_boundedToPhaseSpace (Ω : Set Space3) (b : BoundedPhaseSpace) :
    ContinuousPhaseFieldOn Ω (boundedToPhaseSpace b) := by
  rw [continuousPhaseFieldOn_iff, boundedToPhaseSpace_apply]
  exact ⟨b.1.continuous.continuousOn, b.2.1.continuous.continuousOn,
    b.2.2.1.continuous.continuousOn, b.2.2.2.continuous.continuousOn⟩

private lemma extendContObservable_eq_of {Ω : Set Space3} (f : ContPhaseSpace Ω → ℝ)
    {ψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) :
    extendContObservable Ω f ψ = f ⟨ψ, hψ⟩ := extendContObservable_of_cont f ⟨ψ, hψ⟩

private noncomputable def l2PairingBoundedCLM {Ω : Set Space3} (hΩ : IsOpen Ω)
    (ξ : ↥(TestLieAlgebra Ω)) : BoundedPhaseSpace →L[ℝ] ℝ :=
  let hξt : IsTestVariation Ω ξ.1 := (mem_testLieAlgebra_iff Ω ξ.1).mp ξ.2
  let w : Space3 → ℝ := fun x ↦ ‖ξ.1.1 x‖ + ‖ξ.1.2.1 x‖ + ‖ξ.1.2.2.1 x‖ + ‖ξ.1.2.2.2 x‖
  have hts := testSupp_spec hξt
  have hd := (isTestVariation_iff Ω ξ.1).mp hξt
  have hw_cont : ContinuousOn w Ω := (((hd.1.continuous.norm.add hd.2.1.continuous.norm).add
    hd.2.2.1.continuous.norm).add hd.2.2.2.1.continuous.norm).continuousOn
  have hw_zero : ∀ x ∉ testSupp ξ.1, w x = 0 := fun x hx ↦ by
    have hz := hts.2.2.2 x hx; simp [w, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  have hw_int : IntegrableOn w Ω volume :=
    integrableOn_of_compact_subset hΩ hts.1 hts.2.1 hts.2.2.1 hw_cont hw_zero
  LinearMap.mkContinuous
    { toFun := fun b ↦ l2Pairing Ω (boundedToPhaseSpace b) ξ.1
      map_add' := fun b₁ b₂ ↦ by
        rw [show boundedToPhaseSpace (b₁ + b₂) = boundedToPhaseSpace b₁ + boundedToPhaseSpace b₂
          from by ext x <;> simp [boundedToPhaseSpace_apply]]
        exact l2Pairing_add_left hΩ (continuousPhaseFieldOn_boundedToPhaseSpace Ω b₁)
          (continuousPhaseFieldOn_boundedToPhaseSpace Ω b₂) hξt
      map_smul' := fun c b ↦ by
        rw [show boundedToPhaseSpace (c • b) = c • boundedToPhaseSpace b from by
          ext x <;> simp [boundedToPhaseSpace_apply]]
        exact l2Pairing_smul_left Ω c _ _ }
    (∫ x in Ω, w x) fun b ↦ by
      have hint := integrableOn_l2Pairing_integrand hΩ
        (continuousPhaseFieldOn_boundedToPhaseSpace Ω b) hξt
      simp only [boundedToPhaseSpace_apply] at hint
      have hbd : ∀ x ∈ Ω, ‖⟪b.1 x, ξ.1.1 x⟫ + b.2.1 x * ξ.1.2.1 x + b.2.2.1 x * ξ.1.2.2.1 x +
          b.2.2.2 x * ξ.1.2.2.2 x‖ ≤ ‖b‖ * w x := fun x _ ↦ by
        have h1 : ‖b.1 x‖ ≤ ‖b‖ := (b.1.norm_coe_le_norm x).trans (norm_fst_le b)
        have h2 : ‖b.2.1 x‖ ≤ ‖b‖ :=
          (b.2.1.norm_coe_le_norm x).trans ((norm_fst_le b.2).trans (norm_snd_le b))
        have h3 : ‖b.2.2.1 x‖ ≤ ‖b‖ := (b.2.2.1.norm_coe_le_norm x).trans
          ((norm_fst_le b.2.2).trans ((norm_snd_le b.2).trans (norm_snd_le b)))
        have h4 : ‖b.2.2.2 x‖ ≤ ‖b‖ := (b.2.2.2.norm_coe_le_norm x).trans
          ((norm_snd_le b.2.2).trans ((norm_snd_le b.2).trans (norm_snd_le b)))
        have hn1 := norm_add_le (⟪b.1 x, ξ.1.1 x⟫ + b.2.1 x * ξ.1.2.1 x +
          b.2.2.1 x * ξ.1.2.2.1 x) (b.2.2.2 x * ξ.1.2.2.2 x)
        have hn2 := norm_add_le (⟪b.1 x, ξ.1.1 x⟫ + b.2.1 x * ξ.1.2.1 x)
          (b.2.2.1 x * ξ.1.2.2.1 x)
        have hn3 := norm_add_le (⟪b.1 x, ξ.1.1 x⟫) (b.2.1 x * ξ.1.2.1 x)
        calc ‖⟪b.1 x, ξ.1.1 x⟫ + b.2.1 x * ξ.1.2.1 x + b.2.2.1 x * ξ.1.2.2.1 x +
              b.2.2.2 x * ξ.1.2.2.2 x‖
            ≤ ‖⟪b.1 x, ξ.1.1 x⟫‖ + ‖b.2.1 x * ξ.1.2.1 x‖ + ‖b.2.2.1 x * ξ.1.2.2.1 x‖ +
                ‖b.2.2.2 x * ξ.1.2.2.2 x‖ := by linarith
          _ ≤ ‖b.1 x‖ * ‖ξ.1.1 x‖ + ‖b.2.1 x‖ * ‖ξ.1.2.1 x‖ +
                ‖b.2.2.1 x‖ * ‖ξ.1.2.2.1 x‖ + ‖b.2.2.2 x‖ * ‖ξ.1.2.2.2 x‖ := by
              gcongr <;> first | exact norm_inner_le_norm _ _ | exact (norm_mul _ _).le
          _ ≤ ‖b‖ * ‖ξ.1.1 x‖ + ‖b‖ * ‖ξ.1.2.1 x‖ + ‖b‖ * ‖ξ.1.2.2.1 x‖ + ‖b‖ * ‖ξ.1.2.2.2 x‖ := by
              gcongr
          _ = ‖b‖ * w x := by dsimp only [w]; ring
      rw [LinearMap.coe_mk, AddHom.coe_mk, l2Pairing_def, boundedToPhaseSpace_apply]
      calc ‖∫ x in Ω, ⟪b.1 x, ξ.1.1 x⟫ + b.2.1 x * ξ.1.2.1 x + b.2.2.1 x * ξ.1.2.2.1 x +
              b.2.2.2 x * ξ.1.2.2.2 x‖
          ≤ ∫ x in Ω, ‖⟪b.1 x, ξ.1.1 x⟫ + b.2.1 x * ξ.1.2.1 x + b.2.2.1 x * ξ.1.2.2.1 x +
              b.2.2.2 x * ξ.1.2.2.2 x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, ‖b‖ * w x := setIntegral_mono_on hint.norm (hw_int.const_mul ‖b‖)
            hΩ.measurableSet hbd
        _ = (∫ x in Ω, w x) * ‖b‖ := by rw [integral_const_mul, mul_comm]

private lemma geObservableEval_fderiv_data {Ω : Set Space3} (hΩ : IsOpen Ω)
    (P : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω) :
    ∃ (ξP : ↥(TestLieAlgebra Ω)) (LP : BoundedPhaseSpace →L[ℝ] ℝ),
      HasVariationalDerivOn Ω (extendContObservable Ω (geObservableEval hΩ P)) ψ.1 ξP.1 ∧
      HasFDerivAt (fun b : BoundedPhaseSpace ↦
        extendContObservable Ω (geObservableEval hΩ P) (ψ.1 + boundedToPhaseSpace b)) LP 0 ∧
      (∀ b : BoundedPhaseSpace, LP b = l2Pairing Ω ξP.1 (boundedToPhaseSpace b)) := by
  have hcont (b : BoundedPhaseSpace) : ContinuousPhaseFieldOn Ω (ψ.1 + boundedToPhaseSpace b) :=
    continuousPhaseFieldOn_add ψ.2 (continuousPhaseFieldOn_boundedToPhaseSpace Ω b)
  have hcont_test {ε : ℝ} {δψ : PhaseSpace} (hδ : IsTestVariation Ω δψ) :
      ContinuousPhaseFieldOn Ω (ψ.1 + ε • δψ) := by
    rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨d1, d2, d3, d4, _⟩
    exact continuousPhaseFieldOn_add ψ.2 ((continuousPhaseFieldOn_iff Ω _).mpr
      ⟨d1.continuous.continuousOn.const_smul ε, d2.continuous.continuousOn.const_smul ε,
       d3.continuous.continuousOn.const_smul ε, d4.continuous.continuousOn.const_smul ε⟩)
  have hcont_mem (ζ : ↥(TestLieAlgebra Ω)) : ContinuousPhaseFieldOn Ω ζ.1 := by
    rcases (isTestVariation_iff Ω ζ.1).mp ((mem_testLieAlgebra_iff Ω ζ.1).mp ζ.2) with
      ⟨d1, d2, d3, d4, _⟩
    exact (continuousPhaseFieldOn_iff Ω _).mpr ⟨d1.continuous.continuousOn,
      d2.continuous.continuousOn, d3.continuous.continuousOn, d4.continuous.continuousOn⟩
  induction P using SymmetricAlgebra.induction with
  | algebraMap r =>
    refine ⟨0, 0, ?_, ?_, fun _ ↦ by simp⟩
    · refine (hasVariationalDerivOn_iff _ _ _ _).mpr ⟨hcont_mem 0, fun δψ hδ ↦ ?_⟩
      simpa [l2Pairing_zero_left] using (hasDerivAt_const (0 : ℝ) r).congr_of_eventuallyEq
        (Eventually.of_forall fun ε ↦ by
          rw [extendContObservable_eq_of _ (hcont_test (ε := ε) hδ)]; rfl)
    · rw [show (fun b : BoundedPhaseSpace ↦ extendContObservable Ω
          (geObservableEval hΩ (algebraMap ℝ _ r)) (ψ.1 + boundedToPhaseSpace b)) = fun _ ↦ r from
        funext fun b ↦ by
          rw [extendContObservable_eq_of _ (hcont b)]; simp only [AlgHom.commutes]; rfl]
      exact hasFDerivAt_const r 0
  | ι ζ =>
    refine ⟨ζ, l2PairingBoundedCLM hΩ ζ, ?_, ?_, fun b ↦ l2Pairing_comm Ω _ _⟩
    · have hvd := (hasVariationalDerivOn_l2Pairing hΩ ψ.2
        ((mem_testLieAlgebra_iff Ω ζ.1).mp ζ.2))
      rw [hasVariationalDerivOn_iff] at hvd ⊢
      refine ⟨hvd.1, fun δψ hδ ↦ (hvd.2 δψ hδ).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦
        by
          dsimp only; rw [extendContObservable_eq_of _ (hcont_test (ε := ε) hδ),
            geObservableEval_ι])⟩
    · have heq : (fun b : BoundedPhaseSpace ↦ extendContObservable Ω (geObservableEval hΩ
          (SymmetricAlgebra.ι ℝ _ ζ)) (ψ.1 + boundedToPhaseSpace b)) =
          fun b ↦ geObservableEval hΩ (SymmetricAlgebra.ι ℝ _ ζ) ψ + l2PairingBoundedCLM hΩ ζ b :=
        funext fun b ↦ by
          rw [extendContObservable_eq_of _ (hcont b), geObservableEval_ι, geObservableEval_ι]
          change l2Pairing Ω (ψ.1 + boundedToPhaseSpace b) ζ.1 =
            l2Pairing Ω ψ.1 ζ.1 + l2Pairing Ω (boundedToPhaseSpace b) ζ.1
          exact l2Pairing_add_left hΩ ψ.2 (continuousPhaseFieldOn_boundedToPhaseSpace Ω b)
            ((mem_testLieAlgebra_iff Ω ζ.1).mp ζ.2)
      rw [heq]; exact (l2PairingBoundedCLM hΩ ζ).hasFDerivAt.const_add _
  | mul P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨ξ₁, L₁, hV₁, hF₁, hL₁⟩; rcases ih₂ with ⟨ξ₂, L₂, hV₂, hF₂, hL₂⟩
    refine ⟨geObservableEval hΩ P₂ ψ • ξ₁ + geObservableEval hΩ P₁ ψ • ξ₂,
      geObservableEval hΩ P₂ ψ • L₁ + geObservableEval hΩ P₁ ψ • L₂, ?_, ?_, fun b ↦ ?_⟩
    · have hm := hV₁.mul hΩ hV₂
      rw [extendContObservable_of_cont _ ψ, extendContObservable_of_cont _ ψ] at hm
      rw [hasVariationalDerivOn_iff] at hm ⊢
      refine ⟨hm.1, fun δψ hδ ↦ (hm.2 δψ hδ).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦
        by simp only [extendContObservable_eq_of _ (hcont_test (ε := ε) hδ), map_mul,
          Pi.mul_apply])⟩
    · have h0 : ψ.1 + boundedToPhaseSpace (0 : BoundedPhaseSpace) = ψ.1 := by
        ext x <;> simp [boundedToPhaseSpace_apply]
      have hmul : HasFDerivAt (fun b : BoundedPhaseSpace ↦
          extendContObservable Ω (geObservableEval hΩ P₁) (ψ.1 + boundedToPhaseSpace b) *
            extendContObservable Ω (geObservableEval hΩ P₂) (ψ.1 + boundedToPhaseSpace b))
          (geObservableEval hΩ P₂ ψ • L₁ + geObservableEval hΩ P₁ ψ • L₂) 0 :=
        (hF₁.mul hF₂).congr_fderiv (ContinuousLinearMap.ext fun b ↦ by
          simp only [add_apply, smul_apply, h0, extendContObservable_of_cont _ ψ, smul_eq_mul]
          ring)
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
      simp only [extendContObservable_eq_of _ (hcont b), map_mul, Pi.mul_apply]
    · simp only [add_apply, smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul,
        hL₁ b, hL₂ b]
      rw [l2Pairing_comm Ω (geObservableEval hΩ P₂ ψ • ξ₁.1 + geObservableEval hΩ P₁ ψ • ξ₂.1)
          (boundedToPhaseSpace b),
        l2Pairing_add_right hΩ (continuousPhaseFieldOn_boundedToPhaseSpace Ω b)
          (by simpa only [Submodule.coe_smul] using
            (mem_testLieAlgebra_iff Ω _).mp (geObservableEval hΩ P₂ ψ • ξ₁).2)
          (by simpa only [Submodule.coe_smul] using
            (mem_testLieAlgebra_iff Ω _).mp (geObservableEval hΩ P₁ ψ • ξ₂).2),
        l2Pairing_comm Ω (boundedToPhaseSpace b) _, l2Pairing_comm Ω (boundedToPhaseSpace b) _,
        l2Pairing_smul_left, l2Pairing_smul_left]
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨ξ₁, L₁, hV₁, hF₁, hL₁⟩; rcases ih₂ with ⟨ξ₂, L₂, hV₂, hF₂, hL₂⟩
    refine ⟨ξ₁ + ξ₂, L₁ + L₂, ?_, ?_, fun b ↦ ?_⟩
    · have ha := hV₁.add hΩ hV₂
      rw [hasVariationalDerivOn_iff] at ha ⊢
      refine ⟨ha.1, fun δψ hδ ↦ (ha.2 δψ hδ).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦
        by simp only [extendContObservable_eq_of _ (hcont_test (ε := ε) hδ), map_add,
          Pi.add_apply])⟩
    · exact (hF₁.add hF₂).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
        simp only [extendContObservable_eq_of _ (hcont b), map_add, Pi.add_apply])
    · simp only [add_apply, Submodule.coe_add, hL₁ b, hL₂ b]
      rw [l2Pairing_comm Ω (ξ₁.1 + ξ₂.1) (boundedToPhaseSpace b),
        l2Pairing_add_right hΩ (continuousPhaseFieldOn_boundedToPhaseSpace Ω b)
          ((mem_testLieAlgebra_iff Ω ξ₁.1).mp ξ₁.2) ((mem_testLieAlgebra_iff Ω ξ₂.1).mp ξ₂.2),
        l2Pairing_comm Ω (boundedToPhaseSpace b) _, l2Pairing_comm Ω (boundedToPhaseSpace b) _]

/-- Realization of `chnsPoissonBracket` on pullback polynomial observables via
`SymmetricAlgebra.liePoissonBracket`. -/
theorem chnsPoissonBracket_geObservableEval {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (P Q : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) :
    chnsPoissonBracket a lam_s Γ Ω
        (fun φ ↦ extendContObservable Ω (geObservableEval hΩ P) (chnsCoordEquiv a lam_s Γ φ))
        (fun φ ↦ extendContObservable Ω (geObservableEval hΩ Q) (chnsCoordEquiv a lam_s Γ φ))
        ψHat =
      geObservableEval hΩ (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P Q)
        ⟨chnsCoordEquiv a lam_s Γ ψHat,
          continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ hρ hΓ⟩ := by
  let ψ : ContPhaseSpace Ω :=
    ⟨chnsCoordEquiv a lam_s Γ ψHat, continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ hρ hΓ⟩
  rcases geObservableEval_fderiv_data hΩ P ψ with ⟨ξP, LP, hVP, hFP, hLP⟩
  rcases geObservableEval_fderiv_data hΩ Q ψ with ⟨ξQ, LQ, hVQ, hFQ, hLQ⟩
  have hP4 : ContDiffOn ℝ 1 ξP.1.2.2.2 Ω :=
    (((isTestVariation_iff Ω ξP.1).mp ((mem_testLieAlgebra_iff Ω ξP.1).mp ξP.2)).2.2.2.1.of_le
      (by simp)).contDiffOn
  have hQ4 : ContDiffOn ℝ 1 ξQ.1.2.2.2 Ω :=
    (((isTestVariation_iff Ω ξQ.1).mp ((mem_testLieAlgebra_iff Ω ξQ.1).mp ξQ.2)).2.2.2.1.of_le
      (by simp)).contDiffOn
  rw [chnsPoissonBracket_comp_chnsCoordEquiv_eq hΩ hψ hρ
    ((hasVariationalDerivOn_iff _ _ _ _).mp hVP).1 ((hasVariationalDerivOn_iff _ _ _ _).mp hVQ).1
    hP4 hQ4 hΓ hFP hFQ (fun b _ ↦ hLP b) (fun b _ ↦ hLQ b) hVP hVQ,
    gePoissonBracket_geObservableEval hΩ P Q ψ]

private lemma chnsPoissonBracket_nested_geObservableEval {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (A₁ A₂ A₃ : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω))
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) :
    chnsPoissonBracket a lam_s Γ Ω
        (chnsPoissonBracket a lam_s Γ Ω
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ A₁) (chnsCoordEquiv a lam_s Γ φ))
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ A₂) (chnsCoordEquiv a lam_s Γ φ)))
        (fun φ ↦ extendContObservable Ω (geObservableEval hΩ A₃) (chnsCoordEquiv a lam_s Γ φ))
        ψHat =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω)
          (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) A₁ A₂) A₃)
        ⟨chnsCoordEquiv a lam_s Γ ψHat,
          continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ hρ hΓ⟩ := by
  let B := SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω)
  let ψ : ContPhaseSpace Ω :=
    ⟨chnsCoordEquiv a lam_s Γ ψHat, continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ hρ hΓ⟩
  rcases geObservableEval_fderiv_data hΩ (B A₁ A₂) ψ with ⟨ξ12, L12, hV12, hF12, hL12⟩
  rcases geObservableEval_fderiv_data hΩ A₃ ψ with ⟨ξ3, L3, hV3, hF3, hL3⟩
  have h12_4 : ContDiffOn ℝ 1 ξ12.1.2.2.2 Ω :=
    (((isTestVariation_iff Ω ξ12.1).mp ((mem_testLieAlgebra_iff Ω ξ12.1).mp ξ12.2)).2.2.2.1.of_le
      (by simp)).contDiffOn
  have h3_4 : ContDiffOn ℝ 1 ξ3.1.2.2.2 Ω :=
    (((isTestVariation_iff Ω ξ3.1).mp ((mem_testLieAlgebra_iff Ω ξ3.1).mp ξ3.2)).2.2.2.1.of_le
      (by simp)).contDiffOn
  have hcomp12 := hasVariationalDerivOn_comp_chnsCoordEquiv hΩ hψ hρ
    ((hasVariationalDerivOn_iff _ _ _ _).mp hV12).1 h12_4 hΓ hF12 (fun b _ ↦ hL12 b)
  have hcomp3 := hasVariationalDerivOn_comp_chnsCoordEquiv hΩ hψ hρ
    ((hasVariationalDerivOn_iff _ _ _ _).mp hV3).1 h3_4 hΓ hF3 (fun b _ ↦ hL3 b)
  have hnested : HasVariationalDerivOn Ω (chnsPoissonBracket a lam_s Γ Ω
      (fun φ ↦ extendContObservable Ω (geObservableEval hΩ A₁) (chnsCoordEquiv a lam_s Γ φ))
      (fun φ ↦ extendContObservable Ω (geObservableEval hΩ A₂) (chnsCoordEquiv a lam_s Γ φ)))
      ψHat (chnsPullbackDeriv a lam_s Γ ψHat ξ12.1) := by
    rw [hasVariationalDerivOn_iff]
    refine ⟨((hasVariationalDerivOn_iff _ _ _ _).mp hcomp12).1, fun δψHat hδ ↦ ?_⟩
    rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨hm1, hρ2, hc3, hσ4⟩
    rcases (isTestVariation_iff Ω δψHat).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
    rcases pos_density_ball hρ2.continuousOn hρ hδ with ⟨ε₀, hε₀, hpos⟩
    refine (((hasVariationalDerivOn_iff _ _ _ _).mp hcomp12).2 δψHat hδ).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hε
    have hψ_eps : SmoothPhaseFieldOn 2 Ω (ψHat + ε • δψHat) := (smoothPhaseFieldOn_iff 2 Ω _).mpr
      ⟨hm1.add ((hd1.of_le (by simp)).contDiffOn.const_smul ε),
       hρ2.add ((hd2.of_le (by simp)).contDiffOn.const_smul ε),
       hc3.add ((hd3.of_le (by simp)).contDiffOn.const_smul ε),
       hσ4.add ((hd4.of_le (by simp)).contDiffOn.const_smul ε)⟩
    rw [chnsPoissonBracket_geObservableEval hΩ A₁ A₂ hψ_eps (hpos ε hε) hΓ]
    exact (extendContObservable_eq_of (geObservableEval hΩ (B A₁ A₂))
      (continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ_eps (hpos ε hε) hΓ)).symm
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hnested hcomp3,
    chnsBracketFromDerivs_eq_geBracketFromDerivs, chnsChainRuleDeriv_chnsPullbackDeriv,
    chnsChainRuleDeriv_chnsPullbackDeriv,
    ← gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hV12 hV3,
    gePoissonBracket_geObservableEval hΩ (B A₁ A₂) A₃ ψ]

/-- Unconditional functional Jacobi identity `{{F̂, Ĝ}^a, Ĥ}^a + {{Ĥ, F̂}^a, Ĝ}^a +
{{Ĝ, Ĥ}^a, F̂}^a = 0` for the transformed CHNS Lie–Poisson bracket `\eqref{GenBkt}` on pullback
polynomial observables `SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)` (`main.tex:1254`–`1256`). -/
theorem chnsPoissonBracket_jacobi_geObservableEval {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (P Q R : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) :
    chnsPoissonBracket a lam_s Γ Ω
        (chnsPoissonBracket a lam_s Γ Ω
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ P) (chnsCoordEquiv a lam_s Γ φ))
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ Q) (chnsCoordEquiv a lam_s Γ φ)))
        (fun φ ↦ extendContObservable Ω (geObservableEval hΩ R) (chnsCoordEquiv a lam_s Γ φ))
        ψHat +
      chnsPoissonBracket a lam_s Γ Ω
        (chnsPoissonBracket a lam_s Γ Ω
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ R) (chnsCoordEquiv a lam_s Γ φ))
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ P) (chnsCoordEquiv a lam_s Γ φ)))
        (fun φ ↦ extendContObservable Ω (geObservableEval hΩ Q) (chnsCoordEquiv a lam_s Γ φ))
        ψHat +
      chnsPoissonBracket a lam_s Γ Ω
        (chnsPoissonBracket a lam_s Γ Ω
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ Q) (chnsCoordEquiv a lam_s Γ φ))
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ R) (chnsCoordEquiv a lam_s Γ φ)))
        (fun φ ↦ extendContObservable Ω (geObservableEval hΩ P) (chnsCoordEquiv a lam_s Γ φ))
        ψHat = 0 := by
  let B := SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω)
  have hB : B.IsPoissonBracket := SymmetricAlgebra.isPoissonBracket_liePoissonBracket
  let ψ : ContPhaseSpace Ω :=
    ⟨chnsCoordEquiv a lam_s Γ ψHat, continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ hρ hΓ⟩
  rw [chnsPoissonBracket_nested_geObservableEval hΩ P Q R hψ hρ hΓ,
    chnsPoissonBracket_nested_geObservableEval hΩ R P Q hψ hρ hΓ,
    chnsPoissonBracket_nested_geObservableEval hΩ Q R P hψ hρ hΓ,
    hB.skew (B P Q) R, hB.skew (B R P) Q, hB.skew (B Q R) P]
  have hcyc : -(B R (B P Q)) + -(B Q (B R P)) + -(B P (B Q R)) = 0 := by
    calc -(B R (B P Q)) + -(B Q (B R P)) + -(B P (B Q R)) =
          -(B P (B Q R) + B Q (B R P) + B R (B P Q)) := by abel
      _ = 0 := by rw [hB.jacobi P Q R, neg_zero]
  simpa only [map_add, map_neg, map_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] using
    congr_arg (fun S ↦ geObservableEval hΩ S ψ) hcyc

end

end Papers.arxiv_2402_11116
