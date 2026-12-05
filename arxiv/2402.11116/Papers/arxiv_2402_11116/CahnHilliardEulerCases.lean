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

public import Papers.arxiv_2402_11116.CahnHilliardEuler

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ideal Cahn–Hilliard–Euler `a = 0` Case, Specializations, and Inverse Coordinate Formulation

Section 3.2 (`\label{ssec:chnsPB}`, lines 1409–1458) of `arXiv:2402.11116v1` under standard Lean
axioms: the expanded `a = 0` Lie–Poisson bracket (`chnsBracketDensity_zero_eq_expanded`,
`chnsBracketFromDerivs_zero_eq_expanded`, `chnsPoissonBracket_zero_chnsEntropy_right`), the ideal
`a = 0` Cahn–Hilliard–Euler PDE system `\eqref{pvt0}`–`\eqref{pst0}` (`che_momentum_zero_eq`,
`che_velocity_zero_eq`, `che_density_zero_eq`, `che_conc_zero_eq`, `che_totalEntropy_zero_eq`),
the ideal Guo–Lin (`a = 1`, `Γ = ‖·‖`) and Anderson–McFadden–Wheeler (`a = 0`) specializations and
1D planar capillary check (`che_velocity_guoLin_eq`, `guoLin_oneDim_capillary_nonzero`,
`che_velocity_amw_eq`), and the inverse-coordinate Hamiltonian formulation `\eqref{uNew}`
(`chnsTransformedInternalEnergy`, `chnsTransformedHamiltonian`,
`chnsTransformedHamiltonian_eq_chnsHamiltonian_symm`,
`chnsTransformedHamiltonian_comp_chnsCoordEquiv`,
`hasVariationalDerivOn_chnsTransformedHamiltonian`,
`chnsPoissonBracket_chnsHamiltonian_eq_gePoissonBracket_transformed`,
`gePoissonBracket_geEntropy_chnsCoordEquiv`).

## Main declarations

- `Papers.arxiv_2402_11116.chnsBracketDensity_zero_eq_expanded`,
  `Papers.arxiv_2402_11116.chnsBracketFromDerivs_zero_eq_expanded`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_zero_chnsEntropy_right`
- `Papers.arxiv_2402_11116.che_momentum_zero_eq`,
  `Papers.arxiv_2402_11116.che_velocity_zero_eq`,
  `Papers.arxiv_2402_11116.che_density_zero_eq`, `Papers.arxiv_2402_11116.che_conc_zero_eq`,
  `Papers.arxiv_2402_11116.che_totalEntropy_zero_eq`
- `Papers.arxiv_2402_11116.che_velocity_guoLin_eq`,
  `Papers.arxiv_2402_11116.guoLin_oneDim_capillary_nonzero`,
  `Papers.arxiv_2402_11116.che_velocity_amw_eq`
- `Papers.arxiv_2402_11116.chnsTransformedInternalEnergy`,
  `Papers.arxiv_2402_11116.chnsTransformedHamiltonian`,
  `Papers.arxiv_2402_11116.chnsTransformedHamiltonian_eq_chnsHamiltonian_symm`,
  `Papers.arxiv_2402_11116.chnsTransformedHamiltonian_comp_chnsCoordEquiv`,
  `Papers.arxiv_2402_11116.hasVariationalDerivOn_chnsTransformedHamiltonian`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_chnsHamiltonian_eq_gePoissonBracket_transformed`,
  `Papers.arxiv_2402_11116.gePoissonBracket_geEntropy_chnsCoordEquiv`

## Source correspondence

- `main.tex:1409–1425`: `a = 0` expanded Lie–Poisson bracket `{F, G}^0`.
- `main.tex:1426–1447` (`\eqref{pvt0}`–`\eqref{pst0}`): ideal `a = 0` CHE PDEs.
- `main.tex:1449`: Guo–Lin (`a = 1`, `Γ(p) = ‖p‖`) and AMW (`a = 0`) ideal limits and 1D check.
- `main.tex:1451–1458` (`\eqref{uNew}`): inverse coordinate transformation back to `{·, ·}` with
  standard entropy Casimir `S`.
-/

public section

namespace Papers.arxiv_2402_11116

open scoped RealInnerProductSpace ContDiff Gradient
open Filter MeasureTheory Topology ContinuousLinearMap

noncomputable section

private lemma diffAt_div_cases {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x :=
  (hf.mul ((hasDerivAt_inv hg0).differentiableAt.comp x hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)

/-! ### 1. `a = 0` Expanded Lie–Poisson Bracket (`main.tex:1411`–`1425`) -/

private lemma bracket_zero_half_cancel {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) {g₁ g₂ g₄ : Space3 → ℝ} {x : Space3}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x)
    (hg₄ : ContDiffOn ℝ 2 g₄ Ω) (hx : x ∈ Ω) :
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    let D : Space3 → ℝ := TauCeti.PDE.divVec (chnsCapFlux 0 lam_s Γ ψHat g₄)
    let uG : Space3 → Space3 := fun y ↦ (g₄ y * Γ (∇ c y)) • ∇ Γ (∇ c y)
    ψHat.2.1 x • ∇ (fun y ↦ g₁ y - (0 / 2 : ℝ) * ψHat.2.1 y ^ ((0 : ℝ) - 1) * lam_s *
        Γ (∇ c y) ^ 2 * g₄ y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x +
      (ψHat.2.2.2 x + (ψHat.2.1 x ^ (0 : ℝ) / 2) * lam_s * Γ (∇ c x) ^ 2) • ∇ g₄ x +
      ψHat.2.2.1 x • ∇ (fun y ↦ g₂ y + (1 / ψHat.2.1 y) * D y) x =
      ψHat.2.1 x • ∇ g₁ x - lam_s • divTensor (fun y ↦ outerProd (uG y) (∇ c y)) x +
        (lam_s / 2) • ∇ (fun y ↦ Γ (∇ c y) ^ 2 * g₄ y) x +
        ψHat.2.2.2 x • ∇ g₄ x + ψHat.2.2.1 x • ∇ g₂ x := by
  intro c D uG
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  have hc_cd3 : ContDiffOn ℝ 3 c Ω := hc_cd.div hρ_cd hρne
  have hgradc_d : DifferentiableAt ℝ (∇ c) x :=
    ((contDiffOn_gradient (k := 2) hΩ hc_cd3).contDiffAt hU).differentiableAt (by norm_num)
  have hD_d : DifferentiableAt ℝ D x :=
    ((contDiffOn_divVec (k := 1) hΩ (chnsCapFlux_contDiffOn (a := 0) (lam_s := lam_s) (k := 2)
      (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ3 hg₄)).contDiffAt hU).differentiableAt one_ne_zero
  have huG_eq : uG = chnsCapFlux 0 1 Γ ψHat g₄ := funext fun y ↦ by
    simp only [uG, chnsCapFlux_apply, Real.rpow_zero, one_mul]
    exact congr_arg (· • _) (by ring)
  have huG_d : DifferentiableAt ℝ uG x := huG_eq ▸
    ((chnsCapFlux_contDiffOn (a := 0) (lam_s := 1) (k := 2) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ
      hΓ3 hg₄).contDiffAt hU).differentiableAt (by norm_num)
  have hD_eq : D x = lam_s * TauCeti.PDE.divVec uG x := by
    have hF : chnsCapFlux 0 lam_s Γ ψHat g₄ = fun y ↦ lam_s • uG y := funext fun y ↦ by
      simp only [chnsCapFlux_apply, uG, Real.rpow_zero, one_mul, smul_smul]
      exact congr_arg (· • _) (by ring)
    rw [show D x = TauCeti.PDE.divVec (chnsCapFlux 0 lam_s Γ ψHat g₄) x from rfl, hF,
      divVec_const_smul_apply lam_s huG_d]
  have hρ_d := (hρ_cd.contDiffAt hU).differentiableAt (by norm_num)
  have hcT_d := (hc_cd.contDiffAt hU).differentiableAt (by norm_num)
  have hg4_d := (hg₄.contDiffAt hU).differentiableAt (by norm_num)
  have hΓsq_d : DifferentiableAt ℝ (fun y ↦ Γ (∇ c y) ^ 2) x :=
    ((((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1).differentiable (by norm_num))
      (∇ c x)).comp x hgradc_d
  have ht2_d : DifferentiableAt ℝ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x :=
    (diffAt_div_cases hcT_d (hρ_d.pow 2) (pow_ne_zero 2 (hρne x hx))).mul hD_d
  have ht3_d : DifferentiableAt ℝ (fun y ↦ (1 / ψHat.2.1 y) * D y) x :=
    (diffAt_div_cases (differentiableAt_const (1 : ℝ)) hρ_d (hρne x hx)).mul hD_d
  have hcan := capillary_div_grad_sub (hρne x hx) hρ_d hcT_d hD_d
  have hgrad_Γsq : ∇ (fun y ↦ Γ (∇ c y) ^ 2) x =
      (2 : ℝ) • fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) := by
    rw [show (fun y ↦ Γ (∇ c y) ^ 2) = (2 : ℝ) • fun y ↦ (1 / 2 : ℝ) * Γ (∇ c y) ^ 2 from
        funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
      gradient_const_smul,
      gradient_half_anisotropy_sq_comp_grad_eq hΓ ((hc_cd3.of_le (by norm_num)).contDiffAt hU)]
  have hzero_eq : (fun y ↦ g₁ y - (0 / 2 : ℝ) * ψHat.2.1 y ^ ((0 : ℝ) - 1) * lam_s *
      Γ (∇ c y) ^ 2 * g₄ y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) =
      fun y ↦ g₁ y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y :=
    funext fun y ↦ by ring
  rw [hzero_eq, gradient_sub_of_diff hg₁ ht2_d,
    show (fun y ↦ g₂ y + (1 / ψHat.2.1 y) * D y) = g₂ + fun y ↦ (1 / ψHat.2.1 y) * D y from rfl,
    gradient_add_of_diff hg₂ ht3_d, gradient_mul_of_diff hΓsq_d hg4_d, hgrad_Γsq,
    divTensor_outerProd huG_d hgradc_d,
    show fderiv ℝ (∇ c) x (uG x) = g₄ x • fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) from by
      rw [show uG x = g₄ x • (Γ (∇ c x) • ∇ Γ (∇ c x)) by simp [uG, smul_smul],
        ContinuousLinearMap.map_smul], Real.rpow_zero]
  have hrear : ψHat.2.1 x • (∇ g₁ x - ∇ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x) +
        (ψHat.2.2.2 x + 1 / 2 * lam_s * Γ (∇ c x) ^ 2) • ∇ g₄ x +
        ψHat.2.2.1 x • (∇ g₂ x + ∇ (fun y ↦ (1 / ψHat.2.1 y) * D y) x) =
      ψHat.2.1 x • ∇ g₁ x + ψHat.2.2.2 x • ∇ g₄ x + ψHat.2.2.1 x • ∇ g₂ x -
        (ψHat.2.1 x • ∇ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x -
          ψHat.2.2.1 x • ∇ (fun y ↦ (1 / ψHat.2.1 y) * D y) x) +
        (1 / 2 * lam_s * Γ (∇ c x) ^ 2) • ∇ g₄ x := by
    simp only [smul_add, smul_sub, add_smul]; abel
  rw [hrear, hcan, hD_eq]
  simp only [smul_add, smul_smul]
  rw [show lam_s / 2 * (g₄ x * 2) = lam_s * g₄ x by ring,
    show lam_s / 2 * Γ (∇ c x) ^ 2 = 1 / 2 * lam_s * Γ (∇ c x) ^ 2 by ring]
  abel

/-- Pointwise expanded `a = 0` Lie–Poisson bracket density (`main.tex:1411`–`1425`). -/
theorem chnsBracketDensity_zero_eq_expanded {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξF ξG : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hξF : SmoothPhaseFieldOn 1 Ω ξF)
    (hξG : SmoothPhaseFieldOn 1 Ω ξG) (hξF4 : ContDiffOn ℝ 2 ξF.2.2.2 Ω)
    (hξG4 : ContDiffOn ℝ 2 ξG.2.2.2 Ω) {x : Space3} (hx : x ∈ Ω) :
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    chnsBracketDensity 0 lam_s Γ ψHat ξF ξG x =
      -(⟪ψHat.1 x, fderiv ℝ ξG.1 x (ξF.1 x) - fderiv ℝ ξF.1 x (ξG.1 x)⟫ +
        ψHat.2.1 x * (⟪ξF.1 x, ∇ ξG.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.1 x⟫) -
        lam_s * (⟪ξF.1 x, divTensor (fun y ↦ outerProd ((ξG.2.2.2 y * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x⟫ -
          ⟪ξG.1 x, divTensor (fun y ↦ outerProd ((ξF.2.2.2 y * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x⟫) +
        (lam_s / 2) * (⟪ξF.1 x, ∇ (fun y ↦ Γ (∇ c y) ^ 2 * ξG.2.2.2 y) x⟫ -
          ⟪ξG.1 x, ∇ (fun y ↦ Γ (∇ c y) ^ 2 * ξF.2.2.2 y) x⟫) +
        ψHat.2.2.2 x * (⟪ξF.1 x, ∇ ξG.2.2.2 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.2 x⟫) +
        ψHat.2.2.1 x * (⟪ξF.1 x, ∇ ξG.2.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.1 x⟫)) := by
  intro c
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξF hx with ⟨_, hF2, hF3, _⟩
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξG hx with ⟨_, hG2, hG3, _⟩
  have hG_vec := bracket_zero_half_cancel (lam_s := lam_s) hΩ hψ hρ hΓ hΓ3 hG2 hG3 hξG4 hx
  have hF_vec := bracket_zero_half_cancel (lam_s := lam_s) hΩ hψ hρ hΓ hΓ3 hF2 hF3 hξF4 hx
  have hG_in := congr_arg (fun v : Space3 ↦ ⟪ξF.1 x, v⟫) hG_vec
  have hF_in := congr_arg (fun v : Space3 ↦ ⟪ξG.1 x, v⟫) hF_vec
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at hG_in hF_in
  rw [chnsBracketDensity_eq_expanded]
  simp only [← chnsCapFlux_def]
  linarith

/-- Integral form of the expanded `a = 0` Lie–Poisson bracket (`main.tex:1411`–`1425`). -/
theorem chnsBracketFromDerivs_zero_eq_expanded {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξF ξG : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hξF : SmoothPhaseFieldOn 1 Ω ξF)
    (hξG : SmoothPhaseFieldOn 1 Ω ξG) (hξF4 : ContDiffOn ℝ 2 ξF.2.2.2 Ω)
    (hξG4 : ContDiffOn ℝ 2 ξG.2.2.2 Ω) :
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    chnsBracketFromDerivs 0 lam_s Γ Ω ψHat ξF ξG =
      -∫ x in Ω, (⟪ψHat.1 x, fderiv ℝ ξG.1 x (ξF.1 x) - fderiv ℝ ξF.1 x (ξG.1 x)⟫ +
        ψHat.2.1 x * (⟪ξF.1 x, ∇ ξG.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.1 x⟫) -
        lam_s * (⟪ξF.1 x, divTensor (fun y ↦ outerProd ((ξG.2.2.2 y * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x⟫ -
          ⟪ξG.1 x, divTensor (fun y ↦ outerProd ((ξF.2.2.2 y * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x⟫) +
        (lam_s / 2) * (⟪ξF.1 x, ∇ (fun y ↦ Γ (∇ c y) ^ 2 * ξG.2.2.2 y) x⟫ -
          ⟪ξG.1 x, ∇ (fun y ↦ Γ (∇ c y) ^ 2 * ξF.2.2.2 y) x⟫) +
        ψHat.2.2.2 x * (⟪ξF.1 x, ∇ ξG.2.2.2 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.2 x⟫) +
        ψHat.2.2.1 x * (⟪ξF.1 x, ∇ ξG.2.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.1 x⟫)) := by
  intro c
  rw [chnsBracketFromDerivs_def, ← integral_neg]
  exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦
    chnsBracketDensity_zero_eq_expanded hΩ hψ hρ hΓ hΓ3 hξF hξG hξF4 hξG4 hx

/-- Casimir invariance `{F̂, S^0}^0(ψ̂) = 0` for `a = 0` (`main.tex:1449`). -/
theorem chnsPoissonBracket_zero_chnsEntropy_right {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity 0 lam_s Γ ψHat) Ω volume)
    {FHat : PhaseSpace → ℝ} {ξHatF : PhaseSpace} (hF : HasVariationalDerivOn Ω FHat ψHat ξHatF) :
    chnsPoissonBracket 0 lam_s Γ Ω FHat (chnsEntropy 0 lam_s Γ Ω) ψHat = 0 :=
  chnsPoissonBracket_chnsEntropy_right hΩ hψ hρ hΓ hσ_int hcap_int hF

/-! ### 2. Ideal CHE PDEs for `a = 0` (`\eqref{pvt0}`–`\eqref{pst0}`) -/

/-- Ideal CHE momentum equation for `a = 0`:
`∂_t m = -(∇ · (ρ v) v + ρ (v · ∇) v + ∇ · ((p - λ_f Γ² / 2) I + λ_f Γ ξ ⊗ ∇c))`. -/
theorem che_momentum_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let p : Space3 → ℝ := fun y ↦
      pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    (cheHamiltonianField 0 lam_u lam_s Γ u ψHat).1 x =
      -(TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x • v x +
        ψHat.2.1 x • fderiv ℝ v x (v x) +
        divTensor (fun y ↦
          (p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) • ContinuousLinearMap.id ℝ Space3 +
          outerProd ((chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) x) := by
  intro v T p c
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu with ⟨_, _, hT_cd2, hp_cd2⟩
  have hpd : DifferentiableAt ℝ p x := (hp_cd2.contDiffAt hU).differentiableAt (by norm_num)
  have hgradc_d : DifferentiableAt ℝ (∇ c) x :=
    ((contDiffOn_gradient (k := 2) hΩ (hc_cd.div hρ_cd hρne)).contDiffAt hU).differentiableAt
      (by norm_num)
  have hlam_cd2 : ContDiffOn ℝ 2 (fun y ↦ chnsLamF lam_u lam_s (T y)) Ω :=
    ((contDiffOn_const (c := lam_u)).sub (hT_cd2.mul (contDiffOn_const (c := lam_s)))).congr
      fun _ _ ↦ by simp [T, chnsLamF_apply]
  let uF : Space3 → Space3 := fun y ↦ (chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)
  have huF_eq : uF = chnsCapFlux 0 1 Γ ψHat (fun y ↦ chnsLamF lam_u lam_s (T y)) :=
    funext fun y ↦ by
      simp only [uF, chnsCapFlux_apply, Real.rpow_zero, one_mul]
      exact congr_arg (· • _) (by ring)
  have huF_d : DifferentiableAt ℝ uF x := huF_eq ▸
    ((chnsCapFlux_contDiffOn (a := 0) (lam_s := 1) (k := 2) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ
      hΓ3 hlam_cd2).contDiffAt hU).differentiableAt (by norm_num)
  have hlam_d := (hlam_cd2.contDiffAt hU).differentiableAt (by norm_num)
  have hhalf_d : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * Γ (∇ c y) ^ 2) x :=
    (((contDiff_const.mul ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1)).differentiable
      (by norm_num)) (∇ c x)).comp x hgradc_d
  have hmul_d : DifferentiableAt ℝ
      (fun y ↦ chnsLamF lam_u lam_s (T y) * ((1 / 2 : ℝ) * Γ (∇ c y) ^ 2)) x :=
    hlam_d.mul hhalf_d
  have hsub_eq : (fun y ↦ p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) =
      fun y ↦ p y - chnsLamF lam_u lam_s (T y) * ((1 / 2 : ℝ) * Γ (∇ c y) ^ 2) :=
    funext fun y ↦ by ring
  have hp_eff_d : DifferentiableAt ℝ
      (fun y ↦ p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) x :=
    hsub_eq ▸ hpd.sub hmul_d
  have hdiv_rhs := divTensor_smul_id_add_outerProd hp_eff_d huF_d hgradc_d
  rw [hsub_eq, gradient_sub_of_diff hpd hmul_d,
    gradient_chnsLamF_half_anisotropy_sq_eq hΩ hψ hρ hu hΓ hx,
    show fderiv ℝ (∇ c) x (uF x) = chnsLamF lam_u lam_s (T x) •
        fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) from by
      rw [show uF x = chnsLamF lam_u lam_s (T x) • (Γ (∇ c x) • ∇ Γ (∇ c x)) by
        simp [uF, smul_smul], ContinuousLinearMap.map_smul]] at hdiv_rhs
  have hzero_grad : ∇ (fun y ↦ (0 / 2 : ℝ) * ψHat.2.1 y ^ ((0 : ℝ) - 1) *
      chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2) x = 0 := by
    rw [show (fun y ↦ (0 / 2 : ℝ) * ψHat.2.1 y ^ ((0 : ℝ) - 1) *
        chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by ring]
    exact ext_inner_right ℝ fun _ ↦ by rw [inner_gradient_left]; simp
  rw [che_momentum_decomp (a := 0) hΩ hψ hρ hu hΓ hΓ3 hx]
  dsimp only [v, T, p, c]
  rw [show (fun y ↦ (p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) •
        ContinuousLinearMap.id ℝ Space3 +
      outerProd ((chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) =
      fun y ↦ (p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) •
        ContinuousLinearMap.id ℝ Space3 + outerProd (uF y) (∇ c y) from rfl,
    hdiv_rhs, hzero_grad, smul_zero, add_zero, Real.rpow_zero, huF_eq]
  congr 1; simp only [T, c, neg_smul]; abel

/-- Ideal CHE velocity equation for `a = 0` (`\eqref{pvt0}`, `main.tex:1428`–`1434`):
`∂_t v = -v · ∇v - (1/ρ) ∇ · ((p - λ_f Γ² / 2) I + λ_f Γ ξ ⊗ ∇c)`. -/
theorem che_velocity_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let p : Space3 → ℝ := fun y ↦
      pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    cheVelocityField 0 lam_u lam_s Γ u ψHat x =
      -fderiv ℝ v x (v x) - (1 / ψHat.2.1 x) • divTensor (fun y ↦
        (p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) • ContinuousLinearMap.id ℝ Space3 +
        outerProd ((chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) x := by
  intro v T p c
  rw [cheVelocityField_apply, che_momentum_zero_eq hΩ hψ hρ hu hΓ hΓ3 hx,
    cheHamiltonianField_snd_fst, geHamiltonianField_snd_fst]
  simp only [chnsCoordEquiv_apply, chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst]
  set S := divTensor (fun y ↦
    (p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) • ContinuousLinearMap.id ℝ Space3 +
    outerProd ((chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) x
  rw [show -(TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x • v x +
        ψHat.2.1 x • fderiv ℝ v x (v x) + S) -
        (-TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x) • v x =
      -(ψHat.2.1 x • fderiv ℝ v x (v x) + S) from by rw [neg_smul, sub_neg_eq_add]; abel,
    smul_neg, smul_add, smul_smul, one_div_mul_cancel (hρ x hx).ne', one_smul]; abel

/-- Ideal CHE mass continuity equation for `a = 0` (`\eqref{prt0}`, `main.tex:1436`). -/
theorem che_density_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    (cheHamiltonianField 0 lam_u lam_s Γ u ψHat).2.1 x =
      -⟪v x, ∇ ψHat.2.1 x⟫ - ψHat.2.1 x * TauCeti.PDE.divVec v x :=
  che_density_eq hΩ hψ hρ hx

/-- Ideal CHE concentration equation for `a = 0` (`\eqref{pct0}`, `main.tex:1439`). -/
theorem che_conc_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    (cheHamiltonianField 0 lam_u lam_s Γ u ψHat).2.2.1 x =
      -⟪v x, ∇ ψHat.2.2.1 x⟫ - ψHat.2.2.1 x * TauCeti.PDE.divVec v x :=
  che_conc_eq hΩ hψ hρ hx

/-- Ideal CHE total-entropy advection equation for `a = 0` (`\eqref{pst0}`,
`main.tex:1442`–`1444`). -/
theorem che_totalEntropy_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity 0 lam_s Γ ψHat
    cheTotalEntropyTimeDeriv 0 lam_s Γ ψHat (cheHamiltonianField 0 lam_u lam_s Γ u ψHat) x =
      -⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x :=
  che_totalEntropy_eq hΩ hψ hρ hΓ hx

/-! ### 3. Guo–Lin & AMW Ideal Specializations and 1D Capillary Check (`main.tex:1449`) -/

/-- Isotropic `a = 1` ideal CHE velocity equation (`Γ(p) = ‖p‖`, `main.tex:1449`): corrects the
Guo–Lin capillary term to `-(1/ρ) ∇ · (p I + ρ λ_f ∇c ⊗ ∇c)` globally (including `∇c = 0`). -/
theorem che_velocity_guoLin_eq {lam_u lam_s : ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    cheVelocityField 1 lam_u lam_s (fun q ↦ ‖q‖) u ψHat x =
      -fderiv ℝ v x (v x) - (1 / ψHat.2.1 x) • divTensor (fun y ↦
        pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y) •
          ContinuousLinearMap.id ℝ Space3 +
        outerProd ((ψHat.2.1 y * chnsLamF lam_u lam_s (T y)) • ∇ c y) (∇ c y)) x := by
  intro v T c
  have hnorm_sq : ContDiff ℝ 3 (fun q : Space3 ↦ ‖q‖ ^ 2) := by
    have h : (fun q : Space3 ↦ ‖q‖ ^ 2) = fun q ↦ ⟪q, q⟫ :=
      funext fun q ↦ (real_inner_self_eq_norm_sq q).symm
    rw [h]; exact contDiff_id.inner ℝ contDiff_id
  rw [che_velocity_one_eq hΩ hψ hρ hu isAnisotropyFunction_norm hnorm_sq hx]
  congr 2; exact congr_arg (fun F ↦ divTensor F x) (funext fun y ↦ by
    congr 1; congr 1
    rw [mul_smul, ← chnsAnisotropyDir_apply, norm_smul_chnsAnisotropyDir_norm])

/-- Explicit 1D planar capillary non-vanishing check (`main.tex:1449`): for the purely 1D profile
`c(x) = (x 0)² / 2`, the corrected isotropic capillary divergence `∇ · (∇c ⊗ ∇c)` at `e₀` equals
`2 e₀ ≠ 0`, in contrast to the vanishing 1D limit of Guo–Lin eq. (3.40). -/
theorem guoLin_oneDim_capillary_nonzero :
    let c : Space3 → ℝ := fun x ↦ (x 0) ^ 2 / 2
    divTensor (fun y ↦ outerProd (∇ c y) (∇ c y)) (stdBasis3 0) = (2 : ℝ) • stdBasis3 0 ∧
      divTensor (fun y ↦ outerProd (∇ c y) (∇ c y)) (stdBasis3 0) ≠ 0 := by
  intro c
  let e0 : Space3 := stdBasis3 0
  have h0_fd (y : Space3) : HasFDerivAt (fun z : Space3 ↦ z 0) (innerSL ℝ e0) y :=
    (innerSL ℝ e0).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [e0])
  have hgrad_c0 (y : Space3) : ∇ (fun z : Space3 ↦ z 0) y = e0 := by
    apply ext_inner_right ℝ; intro w
    rw [inner_gradient_left, (h0_fd y).fderiv, innerSL_apply_apply]
  have hgrad_c : ∇ c = fun y ↦ (y 0) • e0 := funext fun y ↦ by
    apply ext_inner_right ℝ; intro w
    have h0_pow := ((h0_fd y).pow 2).const_mul (1 / 2 : ℝ)
    have hc_eq : c =ᶠ[𝓝 y] fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2 :=
      Eventually.of_forall fun z ↦ by simp only [c, one_div_mul_eq_div]
    have hc_fd : HasFDerivAt c ((y 0) • innerSL ℝ e0) y := by
      convert h0_pow.congr_of_eventuallyEq hc_eq using 1
      ext v; simp [e0]; ring
    rw [inner_gradient_left, hc_fd.fderiv, smul_apply, smul_eq_mul, real_inner_smul_left]; simp [e0]
  have hf_fd (y : Space3) : HasFDerivAt (fun z : Space3 ↦ (z 0) • e0)
      (ContinuousLinearMap.smulRight (innerSL ℝ e0) e0) y := by
    simpa using (h0_fd y).smul_const e0
  have he0_norm : ‖e0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e0, stdBasis3_apply]
  have hdiv_val : TauCeti.PDE.divVec (fun y : Space3 ↦ (y 0) • e0) e0 = 1 := by
    rw [TauCeti.PDE.divVec_smul_fun (h0_fd e0).differentiableAt (differentiableAt_const e0),
      hgrad_c0, real_inner_self_eq_norm_sq, he0_norm, one_pow,
      TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp
  have hEq : divTensor (fun y ↦ outerProd (∇ c y) (∇ c y)) e0 = (2 : ℝ) • e0 := by
    rw [hgrad_c, divTensor_outerProd (hf_fd e0).differentiableAt (hf_fd e0).differentiableAt,
      hdiv_val, (hf_fd e0).fderiv]
    simp [e0, ContinuousLinearMap.smulRight_apply, he0_norm, two_smul]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  intro h0
  have h00 := congr_arg (fun v : Space3 ↦ v 0) h0
  simp [e0, stdBasis3_apply] at h00

/-- Anderson–McFadden–Wheeler (AMW) ideal specialization (`a = 0`, `λ_u = ε_E²`, `λ_s = -ε_S²`,
`main.tex:1449`): `λ_f(T) = ε_E² + T ε_S²`. -/
theorem che_velocity_amw_eq {ε_E ε_S : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    cheVelocityField 0 (ε_E ^ 2) (-(ε_S ^ 2)) Γ u ψHat x =
      -fderiv ℝ v x (v x) - (1 / ψHat.2.1 x) • divTensor (fun y ↦
        (pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y) -
            (ε_E ^ 2 + T y * ε_S ^ 2) * Γ (∇ c y) ^ 2 / 2) •
          ContinuousLinearMap.id ℝ Space3 +
        outerProd (((ε_E ^ 2 + T y * ε_S ^ 2) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) x := by
  intro v T c
  rw [che_velocity_zero_eq hΩ hψ hρ hu hΓ hΓ3 hx]
  congr 2; exact congr_arg (fun F ↦ divTensor F x) (funext fun y ↦ by
    have hlam : chnsLamF (ε_E ^ 2) (-(ε_S ^ 2)) (T y) = ε_E ^ 2 + T y * ε_S ^ 2 := by
      rw [chnsLamF_apply]; ring
    dsimp only; rw [hlam])

/-! ### 4. Inverse Coordinate Hamiltonian `\eqref{uNew}` (`main.tex:1451`–`1458`) -/

/-- Transformed internal energy `u(ρ, (σ - (ρ^a / 2) λ_s Γ(∇c)²) / ρ, c̃ / ρ)` (`\eqref{uNew}`). -/
def chnsTransformedInternalEnergy (a lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ρ σ cTilde : ℝ) (gradC : Space3) : ℝ :=
  u ρ ((σ - (ρ ^ a / 2) * lam_s * Γ gradC ^ 2) / ρ) (cTilde / ρ)

theorem chnsTransformedInternalEnergy_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ρ σ cTilde : ℝ) (gradC : Space3) :
    chnsTransformedInternalEnergy a lam_s Γ u ρ σ cTilde gradC =
      u ρ ((σ - (ρ ^ a / 2) * lam_s * Γ gradC ^ 2) / ρ) (cTilde / ρ) := by
  rfl

@[simp, grind =]
theorem chnsTransformedInternalEnergy_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ρ σ cTilde : ℝ) (gradC : Space3) :
    chnsTransformedInternalEnergy a lam_s Γ u ρ σ cTilde gradC =
      u ρ ((σ - (ρ ^ a / 2) * lam_s * Γ gradC ^ 2) / ρ) (cTilde / ρ) := by
  rfl

/-- Transformed Hamiltonian functional `H̃^a[ψ] = H^a[(Φ^a)⁻¹(ψ)]` in standard Gibbs–Euler
coordinates `(m, ρ, c̃, σ)` (`\eqref{uNew}`, `main.tex:1451`–`1458`). -/
def chnsTransformedHamiltonian (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, (‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x) +
    ψ.2.1 x * chnsTransformedInternalEnergy a lam_s Γ u (ψ.2.1 x) (ψ.2.2.2 x) (ψ.2.2.1 x)
      (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) +
    (ψ.2.1 x ^ a / 2) * lam_u * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2)

theorem chnsTransformedHamiltonian_def (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsTransformedHamiltonian a lam_u lam_s Γ u Ω ψ =
      ∫ x in Ω, (‖ψ.1 x‖ ^ 2 / (2 * ψ.2.1 x) +
        ψ.2.1 x * chnsTransformedInternalEnergy a lam_s Γ u (ψ.2.1 x) (ψ.2.2.2 x) (ψ.2.2.1 x)
          (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) +
        (ψ.2.1 x ^ a / 2) * lam_u * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) := by
  rfl

/-- Exact pullback identity `H̃^a[ψ] = H^a[(Φ^a)⁻¹(ψ)]`. -/
theorem chnsTransformedHamiltonian_eq_chnsHamiltonian_symm (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) :
    chnsTransformedHamiltonian a lam_u lam_s Γ u Ω ψ =
      chnsHamiltonian a lam_u Γ u Ω ((chnsCoordEquiv a lam_s Γ).symm ψ) := by
  rw [chnsTransformedHamiltonian_def, chnsHamiltonian_def]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ by
    simp only [chnsTotalEnergyDensity_apply, chnsCoordEquiv_symm_apply, energyDensity_def,
      chnsTransformedInternalEnergy_apply])

/-- Coordinate composition `H̃^a[Φ^a(ψ̂)] = H^a[ψ̂]`. -/
theorem chnsTransformedHamiltonian_comp_chnsCoordEquiv (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3) (ψHat : PhaseSpace) :
    chnsTransformedHamiltonian a lam_u lam_s Γ u Ω (chnsCoordEquiv a lam_s Γ ψHat) =
      chnsHamiltonian a lam_u Γ u Ω ψHat := by
  rw [chnsTransformedHamiltonian_eq_chnsHamiltonian_symm, Equiv.symm_apply_apply]

private lemma contDiffOn_energyDensity_cases {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContDiffOn ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | 0 < q.2.1} := by
  have hρne : ∀ q ∈ {q : Space3 × ℝ × ℝ × ℝ | 0 < q.2.1}, q.2.1 ≠ 0 := fun _ hq ↦ hq.ne'
  let S : Set (Space3 × ℝ × ℝ × ℝ) := {q | 0 < q.2.1}
  have h1 : ContDiffOn ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.1) S := contDiff_fst.contDiffOn
  have h2 : ContDiffOn ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.1) S :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have h3 : ContDiffOn ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.1) S :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have h4 : ContDiffOn ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.2) S :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hkin : ContDiffOn ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ ‖q.1‖ ^ 2 / (2 * q.2.1)) S :=
    ((h1.inner ℝ h1).congr fun q _ ↦ (real_inner_self_eq_norm_sq q.1).symm).div
      ((contDiffOn_const (c := (2 : ℝ))).mul h2) fun q hq ↦ mul_ne_zero two_ne_zero (hρne q hq)
  exact (hkin.add (h2.mul (hu.comp (h2.prodMk ((h4.div h2 hρne).prodMk (h3.div h2 hρne)))
    fun _ hq ↦ hq))).congr fun _ _ ↦ by simp [energyDensity_def]

private lemma localFunctionalDeriv_energyDensity_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    {ψHat : PhaseSpace} (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    {x : Space3} (hx : x ∈ Ω) :
    let e : Space3 × ℝ × ℝ × ℝ → ℝ := fun q ↦ energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2
    (localFunctionalDeriv e ψHat).1 x = (geHamiltonianDeriv u ψHat).1 x ∧
    (localFunctionalDeriv e ψHat).2.1 x = (geHamiltonianDeriv u ψHat).2.1 x ∧
    (localFunctionalDeriv e ψHat).2.2.1 x = (geHamiltonianDeriv u ψHat).2.2.1 x ∧
    (localFunctionalDeriv e ψHat).2.2.2 x = (geHamiltonianDeriv u ψHat).2.2.2 x := by
  intro e
  have hS_open : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.1} := isOpen_Ioi.preimage continuous_fst
  have hu_at : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)
      (ψHat.2.1 x, ψHat.2.2.2 x / ψHat.2.1 x, ψHat.2.2.1 x / ψHat.2.1 x) :=
    (hu.contDiffAt (hS_open.mem_nhds (hρ x hx))).differentiableAt one_ne_zero
  have hfd : fderiv ℝ e (ψHat.1 x, ψHat.2.1 x, ψHat.2.2.1 x, ψHat.2.2.2 x) =
      (innerSL ℝ ((1 / ψHat.2.1 x) • ψHat.1 x)).comp (fst ℝ Space3 (ℝ × ℝ × ℝ)) +
        modifiedGibbs u ((1 / ψHat.2.1 x) • ψHat.1 x) (ψHat.2.1 x)
          (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x) •
          (fst ℝ ℝ (ℝ × ℝ)).comp (snd ℝ Space3 (ℝ × ℝ × ℝ)) +
        chemPotFromU u (ψHat.2.1 x) (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x) •
          (fst ℝ ℝ ℝ).comp ((snd ℝ ℝ (ℝ × ℝ)).comp (snd ℝ Space3 (ℝ × ℝ × ℝ))) +
        tempFromU u (ψHat.2.1 x) (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x) •
          (snd ℝ ℝ ℝ).comp ((snd ℝ ℝ (ℝ × ℝ)).comp (snd ℝ Space3 (ℝ × ℝ × ℝ))) :=
    (hasFDerivAt_energyDensity (m := ψHat.1 x) (hρ x hx) hu_at).fderiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ext_inner_right ℝ; intro w
    rw [localFunctionalDeriv_apply, geHamiltonianDeriv_fst, InnerProductSpace.toDual_symm_apply,
      comp_apply, hfd]
    simp [real_inner_smul_left]
  · rw [localFunctionalDeriv_apply, geHamiltonianDeriv_snd_fst]; dsimp only; rw [hfd]; simp
  · rw [localFunctionalDeriv_apply, geHamiltonianDeriv_snd_snd_fst]; dsimp only; rw [hfd]; simp
  · rw [localFunctionalDeriv_apply, geHamiltonianDeriv_snd_snd_snd]; dsimp only; rw [hfd]; simp

private lemma continuousOn_energyDensity_cases {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    {φ : PhaseSpace} (hφ : ContinuousPhaseFieldOn Ω φ) (hρ : ∀ x ∈ Ω, 0 < φ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContinuousOn (fun x ↦ energyDensity u (φ.1 x) (φ.2.1 x) (φ.2.2.1 x) (φ.2.2.2 x)) Ω := by
  rcases (continuousPhaseFieldOn_iff Ω φ).mp hφ with ⟨h1, h2, h3, h4⟩
  have hρne : ∀ x ∈ Ω, φ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  exact (((h1.norm.pow 2).div ((continuousOn_const (c := (2 : ℝ))).mul h2)
      fun x hx ↦ mul_ne_zero two_ne_zero (hρne x hx)).add
    (h2.mul (hu.continuousOn.comp (h2.prodMk ((h4.div h2 hρne).prodMk (h3.div h2 hρne)))
      fun x hx ↦ hρ x hx))).congr fun _ _ ↦ by simp [energyDensity_def]

/-- Variational derivative of `H̃^a[ψ] = H^a[(Φ^a)⁻¹(ψ)]` in standard Gibbs–Euler coordinates
(`\eqref{uNew}`, `main.tex:1451`–`1458`). -/
theorem hasVariationalDerivOn_chnsTransformedHamiltonian {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ)
    (he_int : IntegrableOn (fun x ↦
      let ψHat := (chnsCoordEquiv a lam_s Γ).symm ψ
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψ) Ω volume) :
    let ψHat := (chnsCoordEquiv a lam_s Γ).symm ψ
    HasVariationalDerivOn Ω (chnsTransformedHamiltonian a lam_u lam_s Γ u Ω) ψ
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)) := by
  intro ψHat
  let e : Space3 × ℝ × ℝ × ℝ → ℝ := fun q ↦ energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2
  have hψHat_eq : ψHat = chnsCoordEquiv a (-lam_s) Γ ψ := by
    simp only [ψHat, chnsCoordEquiv_symm_eq]
  have hρ_hat : ∀ x ∈ Ω, 0 < ψHat.2.1 x := fun x hx ↦ by
    simpa [ψHat, chnsCoordEquiv_symm_apply] using hρ x hx
  have hψHat1 : SmoothPhaseFieldOn 1 Ω ψHat := by
    rcases (smoothPhaseFieldOn_iff 2 Ω ψ).mp hψ with ⟨hm, hρ2, hc2, hσ2⟩
    have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
    have hρ1 := hρ2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    rw [smoothPhaseFieldOn_iff]
    simp only [ψHat, chnsCoordEquiv_symm_apply]
    exact ⟨hm.of_le (by norm_num), hρ1, hc2.of_le (by norm_num), (hσ2.of_le (by norm_num)).sub
      ((((hρ1.rpow_const_of_ne hρne (p := a)).div_const 2).mul (contDiffOn_const (c := lam_s))).mul
        ((((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1).of_le
          (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn.comp
          (contDiffOn_gradient (k := 1) hΩ (hc2.div hρ2 hρne)) fun _ _ ↦ Set.mem_univ _))⟩
  have hge1 := smoothPhaseFieldOn_geHamiltonianDeriv hψHat1 hρ_hat hu
  have hloc_eq := fun (x : Space3) (hx : x ∈ Ω) ↦
    localFunctionalDeriv_energyDensity_eq hρ_hat (hu.of_le (by norm_num)) hx
  have hξ4 : ContDiffOn ℝ 1 (localFunctionalDeriv e (chnsCoordEquiv a (-lam_s) Γ ψ)).2.2.2 Ω :=
    ((smoothPhaseFieldOn_iff 1 Ω _).mp hge1).2.2.2.congr fun x hx ↦ by
      rw [← hψHat_eq]; exact (hloc_eq x hx).2.2.2
  let E (φ : PhaseSpace) (x : Space3) : ℝ :=
    e ((chnsCoordEquiv a (-lam_s) Γ φ).1 x, (chnsCoordEquiv a (-lam_s) Γ φ).2.1 x,
      (chnsCoordEquiv a (-lam_s) Γ φ).2.2.1 x, (chnsCoordEquiv a (-lam_s) Γ φ).2.2.2 x)
  have hvd_e := hasVariationalDerivOn_integral_comp_chnsCoordEquiv (a := a) (lam_s := -lam_s)
    (e := e) hΩ hψ hρ (contDiffOn_energyDensity_cases (hu.of_le (by norm_num))) hΓ hξ4
    (by
      have he_eq : (fun x ↦ E ψ x) = fun x ↦
          energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x) :=
        funext fun x ↦ by dsimp only [E]; rw [← hψHat_eq]
      change IntegrableOn (fun x ↦ E ψ x) Ω volume
      rw [he_eq]; exact he_int)
  have hvd_cap := hasVariationalDerivOn_chnsCapillaryFunctional (a := a) (lam := lam_u)
    hΩ hψ hρ hΓ hcap_int
  let D1 := chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)
  let D2 := chnsPullbackDeriv a (-lam_s) Γ ψ (localFunctionalDeriv e ψHat) +
    chnsCapillaryDeriv a lam_u Γ ψ
  have hderiv_eq : ∀ x ∈ Ω, D1.1 x = D2.1 x ∧ D1.2.1 x = D2.2.1 x ∧
      D1.2.2.1 x = D2.2.2.1 x ∧ D1.2.2.2 x = D2.2.2.2 x := fun x hx ↦ by
    have hdiv_loc : TauCeti.PDE.divVec (chnsCapFlux a (-lam_s) Γ ψ
        (localFunctionalDeriv e ψHat).2.2.2) x =
        TauCeti.PDE.divVec (chnsCapFlux a (-lam_s) Γ ψ (geHamiltonianDeriv u ψHat).2.2.2) x :=
      divVec_congr_eventuallyEq3 (eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ by
        simp only [chnsCapFlux_apply]; rw [(hloc_eq y hy).2.2.2])
    have hdiv_neg : TauCeti.PDE.divVec (chnsCapFlux a (-lam_s) Γ ψ
        (geHamiltonianDeriv u ψHat).2.2.2) x =
        -TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψ (geHamiltonianDeriv u ψHat).2.2.2) x := by
      have hF : chnsCapFlux a (-lam_s) Γ ψ (geHamiltonianDeriv u ψHat).2.2.2 =
          fun y ↦ -chnsCapFlux a lam_s Γ ψ (geHamiltonianDeriv u ψHat).2.2.2 y := funext fun y ↦ by
        simp only [chnsCapFlux_apply, ← neg_smul]; exact congr_arg (· • _) (by ring)
      rw [hF, divVec_neg_fun]
    have hcap_psi : chnsCapFlux a lam_s Γ ψHat (geHamiltonianDeriv u ψHat).2.2.2 =
        chnsCapFlux a lam_s Γ ψ (geHamiltonianDeriv u ψHat).2.2.2 := funext fun y ↦ by
      simp [chnsCapFlux_apply, ψHat, chnsCoordEquiv_symm_apply]
    have hcap_u_eq : chnsCapillaryDeriv a lam_u Γ ψHat = chnsCapillaryDeriv a lam_u Γ ψ := by
      simp [chnsCapillaryDeriv_apply, ψHat, chnsCoordEquiv_symm_apply]
    dsimp only [D1, D2]
    rw [chnsChainRuleDeriv_eq_flux, chnsHamiltonianDeriv_eq_add, chnsPullbackDeriv_eq_flux,
      hcap_u_eq]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, chnsCapillaryDeriv_apply, Pi.zero_apply,
      add_zero, hcap_psi, hdiv_loc, hdiv_neg]
    refine ⟨(hloc_eq x hx).1.symm, ?_, ?_, (hloc_eq x hx).2.2.2.symm⟩
    · rw [(hloc_eq x hx).2.1, (hloc_eq x hx).2.2.2]
      simp [ψHat, chnsCoordEquiv_symm_apply]; ring
    · rw [(hloc_eq x hx).2.2.1]; simp [ψHat, chnsCoordEquiv_symm_apply]; ring
  rcases (hasVariationalDerivOn_iff Ω _ ψ _).mp hvd_e with ⟨hcont_e, hderiv_e⟩
  rcases (hasVariationalDerivOn_iff Ω _ ψ _).mp hvd_cap with ⟨hcont_cap, hderiv_cap⟩
  rw [hasVariationalDerivOn_iff]
  have hsum_cont := continuousPhaseFieldOn_add hcont_e hcont_cap
  refine ⟨?_, fun δψ hδ ↦ ?_⟩
  · rcases (continuousPhaseFieldOn_iff Ω _).mp hsum_cont with ⟨c1, c2, c3, c4⟩
    rw [continuousPhaseFieldOn_iff]
    exact ⟨c1.congr fun x hx ↦ by rw [← hψHat_eq]; exact (hderiv_eq x hx).1,
      c2.congr fun x hx ↦ by rw [← hψHat_eq]; exact (hderiv_eq x hx).2.1,
      c3.congr fun x hx ↦ by rw [← hψHat_eq]; exact (hderiv_eq x hx).2.2.1,
      c4.congr fun x hx ↦ by rw [← hψHat_eq]; exact (hderiv_eq x hx).2.2.2⟩
  · rcases chnsCapillary_perturbation_data (a := a) (lam := lam_u) hΩ hψ hρ hΓ hδ with
      ⟨ε₀, hε₀, hpos_eps, _, hsupp_u, _, hcont_ball_u, _, _⟩
    rcases testSupp_spec hδ with ⟨hK, hKc, hK_sub, hδ_zero⟩
    rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
    have hsum_d := (hderiv_e δψ hδ).add (hderiv_cap δψ hδ)
    rw [← l2Pairing_add_left hΩ hcont_e hcont_cap hδ,
      show l2Pairing Ω (chnsPullbackDeriv a (-lam_s) Γ ψ
          (localFunctionalDeriv e (chnsCoordEquiv a (-lam_s) Γ ψ)) +
          chnsCapillaryDeriv a lam_u Γ ψ) δψ = l2Pairing Ω D1 δψ from by
        rw [l2Pairing_def, l2Pairing_def]
        exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
          rw [← hψHat_eq, (hderiv_eq x hx).1, (hderiv_eq x hx).2.1, (hderiv_eq x hx).2.2.1,
            (hderiv_eq x hx).2.2.2]] at hsum_d
    refine hsum_d.congr_of_eventuallyEq
      (eventually_of_mem (Metric.ball_mem_nhds 0 hε₀) fun ε hε ↦ ?_)
    have hψ_eps2 : SmoothPhaseFieldOn 2 Ω (ψ + ε • δψ) := by
      rcases (smoothPhaseFieldOn_iff 2 Ω ψ).mp hψ with ⟨s1, s2, s3, s4⟩
      rw [smoothPhaseFieldOn_iff]
      exact ⟨s1.add ((hd1.of_le (by simp)).contDiffOn.const_smul ε),
        s2.add ((hd2.of_le (by simp)).contDiffOn.const_smul ε),
        s3.add ((hd3.of_le (by simp)).contDiffOn.const_smul ε),
        s4.add ((hd4.of_le (by simp)).contDiffOn.const_smul ε)⟩
    have hcoord_cont := continuousPhaseFieldOn_chnsCoordEquiv (a := a) (lam_s := -lam_s) (Γ := Γ)
      hΩ hψ_eps2 (hpos_eps ε hε) hΓ
    have hcoord_cont0 := continuousPhaseFieldOn_chnsCoordEquiv (a := a) (lam_s := -lam_s) (Γ := Γ)
      hΩ hψ hρ hΓ
    have he_diff_int : IntegrableOn (fun x ↦ E (ψ + ε • δψ) x - E ψ x) Ω volume :=
      integrableOn_of_compact_subset hΩ hK hKc hK_sub
        ((continuousOn_energyDensity_cases hcoord_cont (fun x hx ↦ by
            simpa [chnsCoordEquiv_apply] using hpos_eps ε hε x hx) (hu.of_le (by norm_num))).sub
          (continuousOn_energyDensity_cases hcoord_cont0 (fun x hx ↦ by
            simpa [chnsCoordEquiv_apply] using hρ x hx) (hu.of_le (by norm_num))))
        fun x hx ↦ by
          have hz := hδ_zero x hx
          have hgrad_eq : ∇ (fun y ↦ (ψ.2.2.1 y + ε • δψ.2.2.1 y) /
              (ψ.2.1 y + ε • δψ.2.1 y)) x = ∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x :=
            gradient_congr_eventuallyEq (eventually_of_mem (hKc.isOpen_compl.mem_nhds hx)
              fun y hy ↦ by have hzy := hδ_zero y hy; simp [hzy.2.1, hzy.2.2.1])
          simp only [E, e, chnsCoordEquiv_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, Pi.add_apply, Pi.smul_apply, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2,
            smul_zero, add_zero]
          rw [hgrad_eq, sub_self]
    have he0_eq : (fun x ↦ E ψ x) = fun x ↦
        energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x) :=
      funext fun x ↦ by dsimp only [E]; rw [← hψHat_eq]
    have he0_int : IntegrableOn (fun x ↦ E ψ x) Ω volume := he0_eq ▸ he_int
    have he_eps_int : IntegrableOn (fun x ↦ E (ψ + ε • δψ) x) Ω volume :=
      (he0_int.add he_diff_int).congr_fun
        (fun _ _ ↦ by simp only [Pi.add_apply]; ring) hΩ.measurableSet
    have hcap_diff_int : IntegrableOn (fun x ↦
        chnsCapillaryDensity a lam_u Γ (ψ + ε • δψ) x - chnsCapillaryDensity a lam_u Γ ψ x)
        Ω volume :=
      integrableOn_of_compact_subset hΩ hK hKc hK_sub
        ((continuousOn_slice hcont_ball_u hε).sub ((continuousOn_slice hcont_ball_u
          (Metric.mem_ball_self hε₀)).congr fun x _ ↦ by simp))
        fun x hx ↦ sub_eq_zero.mpr (hsupp_u ε x hx)
    have hcap_eps_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ (ψ + ε • δψ)) Ω volume :=
      (hcap_int.add hcap_diff_int).congr_fun
        (fun _ _ ↦ by simp only [Pi.add_apply]; ring) hΩ.measurableSet
    change chnsTransformedHamiltonian a lam_u lam_s Γ u Ω (ψ + ε • δψ) =
        (∫ x in Ω, E (ψ + ε • δψ) x) + chnsCapillaryFunctional a lam_u Γ Ω (ψ + ε • δψ)
    rw [chnsTransformedHamiltonian_eq_chnsHamiltonian_symm, chnsHamiltonian_def,
      chnsCoordEquiv_symm_eq, chnsCapillaryFunctional_def, ← integral_add he_eps_int hcap_eps_int]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      simp only [chnsTotalEnergyDensity_apply, chnsCapillaryDensity_apply, chnsCoordEquiv_apply,
        E, e]

/-- Exact equivalence `{F̂, H^a}^a(ψ̂) = {F, H̃^a}(Φ^a(ψ̂))` between the diffuse-interface
Hamiltonian system and the standard Gibbs–Euler bracket with transformed Hamiltonian `\eqref{uNew}`
(`main.tex:1451`–`1458`). -/
theorem chnsPoissonBracket_chnsHamiltonian_eq_gePoissonBracket_transformed
    {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F : PhaseSpace → ℝ} {ψHat ξF : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hξF : ContinuousPhaseFieldOn Ω ξF) (hξF4 : ContDiffOn ℝ 1 ξF.2.2.2 Ω)
    {LF : BoundedPhaseSpace →L[ℝ] ℝ}
    (hLF : HasFDerivAt (fun b ↦ F (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b)) LF 0)
    (hLF_eq : ∀ b : BoundedPhaseSpace, (∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∉ K,
        (boundedToPhaseSpace b).1 x = 0 ∧ (boundedToPhaseSpace b).2.1 x = 0 ∧
        (boundedToPhaseSpace b).2.2.1 x = 0 ∧ (boundedToPhaseSpace b).2.2.2 x = 0) →
      LF b = l2Pairing Ω ξF (boundedToPhaseSpace b))
    (hF : HasVariationalDerivOn Ω F (chnsCoordEquiv a lam_s Γ ψHat) ξF) :
    chnsPoissonBracket a lam_s Γ Ω (fun φ ↦ F (chnsCoordEquiv a lam_s Γ φ))
        (chnsHamiltonian a lam_u Γ u Ω) ψHat =
      gePoissonBracket Ω F (chnsTransformedHamiltonian a lam_u lam_s Γ u Ω)
        (chnsCoordEquiv a lam_s Γ ψHat) := by
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  have hFHat := hasVariationalDerivOn_comp_chnsCoordEquiv hΩ hψ2 hρ hξF hξF4 hΓ hLF hLF_eq
  have hH := hasVariationalDerivOn_chnsHamiltonian hΩ hψ2 hρ (hu.of_le (by norm_num)) hΓ he_int
    hcap_int
  have hH_tilde := hasVariationalDerivOn_chnsTransformedHamiltonian (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ (smoothPhaseFieldOn_chnsCoordEquiv hΩ hψ hρ hΓ3)
    (fun x hx ↦ by simpa [chnsCoordEquiv_apply] using hρ x hx) hu hΓ
    (by
      have he_eq : (fun x ↦
          let ψHat' := (chnsCoordEquiv a lam_s Γ).symm (chnsCoordEquiv a lam_s Γ ψHat)
          energyDensity u (ψHat'.1 x) (ψHat'.2.1 x) (ψHat'.2.2.1 x) (ψHat'.2.2.2 x)) =
          fun x ↦ energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x) :=
        funext fun x ↦ by simp only [Equiv.symm_apply_apply]
      rw [he_eq]; exact he_int)
    (by
      have hcap_eq : chnsCapillaryDensity a lam_u Γ (chnsCoordEquiv a lam_s Γ ψHat) =
          chnsCapillaryDensity a lam_u Γ ψHat :=
        funext fun x ↦ by simp only [chnsCapillaryDensity_apply, chnsCoordEquiv_apply]
      rw [hcap_eq]; exact hcap_int)
  rw [Equiv.symm_apply_apply] at hH_tilde
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hFHat hH,
    chnsBracketFromDerivs_eq_geBracketFromDerivs, chnsChainRuleDeriv_chnsPullbackDeriv,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hH_tilde]

/-- Standard Gibbs–Euler entropy Casimir invariance `{F, S}(Φ^a(ψ̂)) = 0` in the transformed
coordinates (`main.tex:1451`–`1458`). -/
theorem gePoissonBracket_geEntropy_chnsCoordEquiv {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {F : PhaseSpace → ℝ} {ψHat ξF : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F (chnsCoordEquiv a lam_s Γ ψHat) ξF)
    (hσ_int : IntegrableOn (chnsCoordEquiv a lam_s Γ ψHat).2.2.2 Ω volume) :
    gePoissonBracket Ω F (geEntropy Ω) (chnsCoordEquiv a lam_s Γ ψHat) = 0 :=
  gePoissonBracket_geEntropy_right hΩ hσ_int hF

end

end Papers.arxiv_2402_11116
