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

public import Papers.arxiv_2402_11116.GibbsNavierStokes

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gibbs–Navier–Stokes Thermodynamic Laws, Entropy–Energy Inversion, and Global Balances

This module completes the formalization of the Gibbs–Navier–Stokes (GNS) system in Sections 2.1,
2.3.3, 2.4.1, and 2.4.2 of `arXiv:2402.11116v1` under standard Lean axioms, building on
`Papers.arxiv_2402_11116.GibbsNavierStokes`:

1. **Thermodynamic laws and 2-bracket equivalence** (`\eqref{2bkto}`, `\eqref{engcon}`,
   `\eqref{entprod}`, `\eqref{dots2}`): `gns_first_law`, `gns_twoBracket_evolution_eq`,
   `gns_helmholtz_first_law`, `gns_helmholtz_second_law`, and `gns_second_law`.
2. **Section 2.4.2 entropy–energy inversion, conservation splitting, and `ξ`-bracket dissipation**
   (`\eqref{split}`, `\eqref{tdsgibbs}`, `\eqref{TH2}`): `exists_entropyDensity_hasFDerivAt`,
   `entropyDensity_fderiv_eq`, `entropyDensity_fderiv_eq_of_dρ_zero`,
   `entropy_conservation_split`, and `gnsXiTwoBracket_entropy_dissipative_eq`.
3. **Energy conservation form and global balance laws** (`\eqref{glbM}`–`\eqref{entS}`):
   `gnsEnergyTimeDeriv`, `gnsEnergyTimeDeriv_eq_neg_divVec`, `gns_global_mass_balance`,
   `gns_global_momentum_balance`, `gns_global_energy_balance`, `gns_global_conc_balance`, and
   `gns_global_entropy_balance`.

## Main declarations

- `Papers.arxiv_2402_11116.gns_first_law`,
  `Papers.arxiv_2402_11116.gns_twoBracket_evolution_eq`,
  `Papers.arxiv_2402_11116.gns_helmholtz_first_law`,
  `Papers.arxiv_2402_11116.gns_helmholtz_second_law`,
  `Papers.arxiv_2402_11116.gns_second_law`
- `Papers.arxiv_2402_11116.exists_entropyDensity_hasFDerivAt`,
  `Papers.arxiv_2402_11116.entropyDensity_fderiv_eq`,
  `Papers.arxiv_2402_11116.entropy_conservation_split`,
  `Papers.arxiv_2402_11116.gnsXiTwoBracket_entropy_dissipative_eq`
- `Papers.arxiv_2402_11116.gnsEnergyTimeDeriv`,
  `Papers.arxiv_2402_11116.gnsEnergyTimeDeriv_eq_neg_divVec`,
  `Papers.arxiv_2402_11116.gns_global_mass_balance`,
  `Papers.arxiv_2402_11116.gns_global_momentum_balance`,
  `Papers.arxiv_2402_11116.gns_global_energy_balance`,
  `Papers.arxiv_2402_11116.gns_global_conc_balance`,
  `Papers.arxiv_2402_11116.gns_global_entropy_balance`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`):
  - `\label{ssec:SIDescription}`, `\label{glbM}`–`\label{entS}` (lines 408–430).
  - `\label{sssec:GNS}`, `\label{dots2}` (lines 911–920).
  - `\label{sssec:genTh}`, `\label{entprod}` (lines 935–972).
  - `\label{ssec:fandf}`, `\label{TH2}` (lines 1016–1121).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

private lemma gradient_const_apply (c : ℝ) (x : Space3) :
    ∇ (fun _ : Space3 ↦ c) x = 0 := by
  apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp

/-! ### 4. Thermodynamic Laws and Metriplectic 2-Bracket Equivalence -/

/-- First Law of thermodynamics for the GNS metriplectic system: `{H, H} + (H, H; S, H) = 0`. -/
theorem gns_first_law (u : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (ψ : PhaseSpace) :
    gePoissonBracket Ω (geHamiltonian u Ω) (geHamiltonian u Ω) ψ +
      gnsFourBracket Ω η ζ κ D T (geHamiltonian u Ω) (geHamiltonian u Ω)
        (geEntropy Ω) (geHamiltonian u Ω) ψ = 0 := by
  rw [gePoissonBracket_self, gnsFourBracket_first_law, add_zero]

private lemma gns_helmholtz_evolution_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hintH : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    (hintS : IntegrableOn ψ.2.2.2 Ω volume)
    (𝒯 : ℝ) {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψ ξo) :
    let H := geHamiltonian u Ω
    let ℱ := helmholtzFunctional H (geEntropy Ω) 𝒯
    gePoissonBracket Ω o ℱ ψ -
      gnsTwoBracket Ω η ζ κ D (geHamiltonianDeriv u ψ).2.2.2 (geHamiltonianDeriv u ψ).1
        (geHamiltonianDeriv u ψ).2.2.1 o ℱ ψ =
      gePoissonBracket Ω o H ψ +
        𝒯 * gnsFourBracket Ω η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          o H (geEntropy Ω) H ψ := by
  intro H ℱ
  let S := geEntropy Ω
  let v := (geHamiltonianDeriv u ψ).1
  let μ := (geHamiltonianDeriv u ψ).2.2.1
  let T := (geHamiltonianDeriv u ψ).2.2.2
  have hH := hasVariationalDerivOn_geHamiltonian hΩ hψ hρ hu hintH
  have hS := hasVariationalDerivOn_geEntropy hintS
  have hℱ_fun : ℱ = fun φ ↦ H φ + (-𝒯) * S φ := by
    ext φ; simp [ℱ, S, helmholtzFunctional_apply, sub_eq_add_neg]
  have hℱ : HasVariationalDerivOn Ω ℱ ψ
      (geHamiltonianDeriv u ψ + (-𝒯) • ((0, 0, 0, 1) : PhaseSpace)) := by
    rw [hℱ_fun]
    exact hH.add hΩ (hS.const_smul Ω (-𝒯))
  have hgradT : ∀ x : Space3,
      ∇ ((geHamiltonianDeriv u ψ).2.2.2 + (-𝒯) • (1 : Space3 → ℝ)) x =
        ∇ (geHamiltonianDeriv u ψ).2.2.2 x := fun x ↦ by
    apply ext_inner_right ℝ; intro w
    have heq : ((geHamiltonianDeriv u ψ).2.2.2 + (-𝒯) • (1 : Space3 → ℝ)) =
        fun y ↦ (geHamiltonianDeriv u ψ).2.2.2 y + (-𝒯) := by
      ext y; simp [smul_eq_mul]
    rw [inner_gradient_left, inner_gradient_left, heq, fderiv_add_const]
  have hPB : gePoissonBracket Ω o ℱ ψ = gePoissonBracket Ω o H ψ := by
    rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ ho hℱ,
      gePoissonBracket_eq_of_hasVariationalDerivOn hΩ ho hH,
      geBracketFromDerivs_def, geBracketFromDerivs_def]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    simp only [geBracketDensity_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.zero_apply, smul_zero, add_zero]
    rw [hgradT x]
  have hTB : -gnsTwoBracket Ω η ζ κ D T v μ o ℱ ψ =
      𝒯 * gnsFourBracket Ω η ζ κ D T o H S H ψ := by
    have hge_eq : (v, (geHamiltonianDeriv u ψ).2.1, μ, T) = geHamiltonianDeriv u ψ := by rfl
    have hH' : HasVariationalDerivOn Ω H ψ (v, (geHamiltonianDeriv u ψ).2.1, μ, T) := by
      simpa only [hge_eq] using hH
    rw [gnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH',
      gnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T ho hH hℱ hH,
      gnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T ho hH hS hH,
      gnsFourBracketFromDerivs_def, gnsFourBracketFromDerivs_def,
      ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    have hfd0 : fderiv ℝ (0 : Space3 → Space3) x = 0 := by simp
    have hfd_add0 :
        fderiv ℝ ((geHamiltonianDeriv u ψ).1 + (-𝒯) • (0 : Space3 → Space3)) x =
          fderiv ℝ (geHamiltonianDeriv u ψ).1 x := by
      have heq : (geHamiltonianDeriv u ψ).1 + (-𝒯) • (0 : Space3 → Space3) =
          (geHamiltonianDeriv u ψ).1 := by ext y; simp
      rw [heq]
    have hgrad_add0 :
        ∇ ((geHamiltonianDeriv u ψ).2.2.1 + (-𝒯) • (0 : Space3 → ℝ)) x =
          ∇ (geHamiltonianDeriv u ψ).2.2.1 x := by
      have heq : (geHamiltonianDeriv u ψ).2.2.1 + (-𝒯) • (0 : Space3 → ℝ) =
          (geHamiltonianDeriv u ψ).2.2.1 := by ext y; simp
      rw [heq]
    rw [gnsFourBracketDensity_def, gnsFourBracketDensity_def]
    dsimp only [v, μ, T, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfd_add0, hgrad_add0, hgradT x, hfd0,
      show ∇ (0 : Space3 → ℝ) x = 0 from gradient_const_apply 0 x,
      show ∇ (1 : Space3 → ℝ) x = 0 from gradient_const_apply 1 x, Pi.one_apply]
    have hs1 : (geHamiltonianDeriv u ψ).2.2.2 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x -
        ((geHamiltonianDeriv u ψ).2.2.2 x + -𝒯 * 1) • fderiv ℝ (geHamiltonianDeriv u ψ).1 x =
        𝒯 • fderiv ℝ (geHamiltonianDeriv u ψ).1 x := by
      rw [← sub_smul]; congr 1; ring
    have hs2 : (geHamiltonianDeriv u ψ).2.2.2 x • ∇ (geHamiltonianDeriv u ψ).2.2.2 x -
        ((geHamiltonianDeriv u ψ).2.2.2 x + -𝒯 * 1) • ∇ (geHamiltonianDeriv u ψ).2.2.2 x =
        𝒯 • ∇ (geHamiltonianDeriv u ψ).2.2.2 x := by
      rw [← sub_smul]; congr 1; ring
    have hs3 : (geHamiltonianDeriv u ψ).2.2.2 x • ∇ (geHamiltonianDeriv u ψ).2.2.1 x -
        ((geHamiltonianDeriv u ψ).2.2.2 x + -𝒯 * 1) • ∇ (geHamiltonianDeriv u ψ).2.2.1 x =
        𝒯 • ∇ (geHamiltonianDeriv u ψ).2.2.1 x := by
      rw [← sub_smul]; congr 1; ring
    have ht1 : (geHamiltonianDeriv u ψ).2.2.2 x • (0 : Space3 →L[ℝ] Space3) -
        (1 : ℝ) • fderiv ℝ (geHamiltonianDeriv u ψ).1 x =
        (-1 : ℝ) • fderiv ℝ (geHamiltonianDeriv u ψ).1 x := by
      simp
    have ht2 : (geHamiltonianDeriv u ψ).2.2.2 x • (0 : Space3) -
        (1 : ℝ) • ∇ (geHamiltonianDeriv u ψ).2.2.2 x =
        (-1 : ℝ) • ∇ (geHamiltonianDeriv u ψ).2.2.2 x := by
      simp
    have ht3 : (geHamiltonianDeriv u ψ).2.2.2 x • (0 : Space3) -
        (1 : ℝ) • ∇ (geHamiltonianDeriv u ψ).2.2.1 x =
        (-1 : ℝ) • ∇ (geHamiltonianDeriv u ψ).2.2.1 x := by
      simp
    rw [hs1, hs2, hs3, ht1, ht2, ht3]
    simp only [viscousStress_smul, frobeniusInner_smul_right, map_smul, real_inner_smul_right]
    ring
  linarith

/-- Equivalence between the metriplectic 2-bracket `{o, ℱ} - (o, ℱ)_H` (`\eqref{2bkto}`) at
unit global temperature `𝒯 = 1` and the GNS 4-bracket evolution `{o, H} + (o, H; S, H)`. -/
theorem gns_twoBracket_evolution_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hintH : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    (hintS : IntegrableOn ψ.2.2.2 Ω volume)
    {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψ ξo) :
    let H := geHamiltonian u Ω
    let S := geEntropy Ω
    let ℱ := helmholtzFunctional H S 1
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    gePoissonBracket Ω o ℱ ψ - gnsTwoBracket Ω η ζ κ D T v μ o ℱ ψ =
      gePoissonBracket Ω o H ψ + gnsFourBracket Ω η ζ κ D T o H S H ψ := by
  simpa only [one_mul] using
    gns_helmholtz_evolution_eq hΩ η ζ κ D hψ hρ hu hintH hintS 1 ho

/-- Helmholtz binary-bracket First Law (`\eqref{engcon}`):
`{H, ℱ} - (H, ℱ)_H = 0` for `ℱ = H - 𝒯 S`. -/
theorem gns_helmholtz_first_law {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hintH : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    (hintS : IntegrableOn ψ.2.2.2 Ω volume) (𝒯 : ℝ) :
    let H := geHamiltonian u Ω
    let S := geEntropy Ω
    let ℱ := helmholtzFunctional H S 𝒯
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    gePoissonBracket Ω H ℱ ψ - gnsTwoBracket Ω η ζ κ D T v μ H ℱ ψ = 0 := by
  intro H S ℱ v μ T
  have hH := hasVariationalDerivOn_geHamiltonian hΩ hψ hρ hu hintH
  rw [gns_helmholtz_evolution_eq hΩ η ζ κ D hψ hρ hu hintH hintS 𝒯 hH,
    gePoissonBracket_self, gnsFourBracket_first_law, mul_zero, add_zero]

/-- Helmholtz binary-bracket Second Law (`\eqref{entprod}`):
`{S, ℱ} - (S, ℱ)_H = 𝒯 (S, S)_H ≥ 0` for `ℱ = H - 𝒯 S` when `0 ≤ 𝒯`, `0 < T`, `0 ≤ η, ζ`, and
`κ, D` are positive semidefinite. -/
theorem gns_helmholtz_second_law {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ : PhaseSpace}
    (hψ : ContinuousPhaseFieldOn Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hintH : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    (hintS : IntegrableOn ψ.2.2.2 Ω volume) {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯)
    (hT : ∀ x ∈ Ω, 0 < (geHamiltonianDeriv u ψ).2.2.2 x)
    (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, κ x w⟫) (hD : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, D x w⟫) :
    let H := geHamiltonian u Ω
    let S := geEntropy Ω
    let ℱ := helmholtzFunctional H S 𝒯
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    gePoissonBracket Ω S ℱ ψ - gnsTwoBracket Ω η ζ κ D T v μ S ℱ ψ =
        𝒯 * gnsTwoBracket Ω η ζ κ D T v μ S S ψ ∧
      0 ≤ 𝒯 * gnsTwoBracket Ω η ζ κ D T v μ S S ψ := by
  intro H S ℱ v μ T
  have hH := hasVariationalDerivOn_geHamiltonian hΩ hψ hρ hu hintH
  have hS := hasVariationalDerivOn_geEntropy hintS
  have hge_eq : (v, (geHamiltonianDeriv u ψ).2.1, μ, T) = geHamiltonianDeriv u ψ := by rfl
  have hH' : HasVariationalDerivOn Ω H ψ (v, (geHamiltonianDeriv u ψ).2.1, μ, T) := by
    simpa only [hge_eq] using hH
  have hSH : gePoissonBracket Ω S H ψ = 0 := by
    rw [gePoissonBracket_skew, gePoissonBracket_geEntropy_right hΩ hintS hH, neg_zero]
  have heq : gePoissonBracket Ω S ℱ ψ - gnsTwoBracket Ω η ζ κ D T v μ S ℱ ψ =
      𝒯 * gnsTwoBracket Ω η ζ κ D T v μ S S ψ := by
    rw [gns_helmholtz_evolution_eq hΩ η ζ κ D hψ hρ hu hintH hintS 𝒯 hS, hSH, zero_add,
      gnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH']
  have hnn : 0 ≤ 𝒯 * gnsTwoBracket Ω η ζ κ D T v μ S S ψ :=
    mul_nonneg h𝒯 (gnsTwoBracket_self_nonneg hΩ.measurableSet v μ hT hη hζ hκ hD S ψ)
  exact ⟨heq, hnn⟩

/-- GNS Second Law (`\eqref{dots2}`):
`{S, H} + (S, H; S, H) = (S, S)_H = ∫_Ω ṡ^{prod} ≥ 0`. -/
theorem gns_second_law {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ : PhaseSpace}
    (hψ : ContinuousPhaseFieldOn Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hintH : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    (hintS : IntegrableOn ψ.2.2.2 Ω volume)
    (hT : ∀ x ∈ Ω, 0 < (geHamiltonianDeriv u ψ).2.2.2 x)
    (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, κ x w⟫) (hD : ∀ x ∈ Ω, ∀ w, 0 ≤ ⟪w, D x w⟫) :
    let H := geHamiltonian u Ω
    let S := geEntropy Ω
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    (gePoissonBracket Ω S H ψ + gnsFourBracket Ω η ζ κ D T S H S H ψ =
        gnsTwoBracket Ω η ζ κ D T v μ S S ψ) ∧
      (gnsTwoBracket Ω η ζ κ D T v μ S S ψ =
        ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x) ∧
      0 ≤ ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x := by
  intro H S v μ T
  have hH := hasVariationalDerivOn_geHamiltonian hΩ hψ hρ hu hintH
  have hS := hasVariationalDerivOn_geEntropy hintS
  have hge_eq : (v, (geHamiltonianDeriv u ψ).2.1, μ, T) = geHamiltonianDeriv u ψ := by rfl
  have hH' : HasVariationalDerivOn Ω H ψ (v, (geHamiltonianDeriv u ψ).2.1, μ, T) := by
    simpa only [hge_eq] using hH
  have hSH : gePoissonBracket Ω S H ψ = 0 := by
    rw [gePoissonBracket_skew, gePoissonBracket_geEntropy_right hΩ hintS hH, neg_zero]
  have h1 : gePoissonBracket Ω S H ψ + gnsFourBracket Ω η ζ κ D T S H S H ψ =
      gnsTwoBracket Ω η ζ κ D T v μ S S ψ := by
    rw [hSH, zero_add, gnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH']
  have h2 : gnsTwoBracket Ω η ζ κ D T v μ S S ψ = ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x := by
    rw [gnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH',
      gnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T hS hH hS hH,
      gnsFourBracketFromDerivs_def]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    have hfd0 : fderiv ℝ (0 : Space3 → Space3) x = 0 := by simp
    rw [gnsFourBracketDensity_def, gnsEntropyProd_apply]
    dsimp only [v, μ, T]
    rw [hfd0, show ∇ (0 : Space3 → ℝ) x = 0 from gradient_const_apply 0 x,
      show ∇ (1 : Space3 → ℝ) x = 0 from gradient_const_apply 1 x, Pi.one_apply]
    simp only [smul_zero, zero_sub, one_smul,
      (neg_one_smul ℝ (fderiv ℝ (geHamiltonianDeriv u ψ).1 x)).symm,
      viscousStress_smul, frobeniusInner_smul_left, frobeniusInner_smul_right, map_neg,
      inner_neg_left, inner_neg_right]
    ring
  have h3 : 0 ≤ ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x :=
    setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      gnsEntropyProd_nonneg (hT x hx) (hη x hx) (hζ x hx) (hκ x hx) (hD x hx)
  exact ⟨h1, h2, h3⟩

/-!
### Section 2.4.2: Entropy Inversion, Conservation Splitting, and `ξ`-Bracket Dissipation
-/

/-- Local inverse function theorem (`main.tex:997`): when `u` is `C¹` near `(ρ, σ / ρ, c̃ / ρ)`
with `0 < ρ` and `T = ∂u/∂s ≠ 0`, there exists a local entropy-density inverse
`σFn(m, ρ, c̃, e)` near `(m, ρ, c̃, e₀)` with explicit Fréchet derivative
`dσ = (1 / T) (de - v · dm - μ dc̃ - g dρ)`. -/
theorem exists_entropyDensity_hasFDerivAt {u : ℝ → ℝ → ℝ → ℝ} {m : Space3} {ρ cTilde σ : ℝ}
    (hρ : 0 < ρ)
    (hu : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, σ / ρ, cTilde / ρ))
    (hT0 : tempFromU u ρ (σ / ρ) (cTilde / ρ) ≠ 0) :
    let v := (1 / ρ) • m
    let g := modifiedGibbs u v ρ (σ / ρ) (cTilde / ρ)
    let μ := chemPotFromU u ρ (σ / ρ) (cTilde / ρ)
    let T := tempFromU u ρ (σ / ρ) (cTilde / ρ)
    let e₀ := energyDensity u m ρ cTilde σ
    let p₁ := ContinuousLinearMap.fst ℝ Space3 (ℝ × ℝ × ℝ)
    let p₂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ))
    let p₃ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ)))
    let p₄ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ)))
    ∃ σFn : Space3 × ℝ × ℝ × ℝ → ℝ,
      σFn (m, ρ, cTilde, e₀) = σ ∧
        (∀ᶠ q in 𝓝 (m, ρ, cTilde, e₀),
          energyDensity u q.1 q.2.1 q.2.2.1 (σFn q) = q.2.2.2) ∧
        HasFDerivAt σFn ((1 / T) • (p₄ - (innerSL ℝ v).comp p₁ - μ • p₃ - g • p₂))
          (m, ρ, cTilde, e₀) := by
  intro v g μ T e₀ p₁ p₂ p₃ p₄
  let Φ : Space3 × ℝ × ℝ × ℝ → Space3 × ℝ × ℝ × ℝ :=
    fun q ↦ (q.1, q.2.1, q.2.2.1, energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2)
  let L₁ : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp p₁ + g • p₂ + μ • p₃ + T • p₄
  let L_fwd : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] (Space3 × ℝ × ℝ × ℝ) :=
    p₁.prod (p₂.prod (p₃.prod L₁))
  let L_inv_4 : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (1 / T) • (p₄ - (innerSL ℝ v).comp p₁ - μ • p₃ - g • p₂)
  let L_inv : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] (Space3 × ℝ × ℝ × ℝ) :=
    p₁.prod (p₂.prod (p₃.prod L_inv_4))
  have hT_ne : T ≠ 0 := hT0
  have hleft : ∀ q, L_inv (L_fwd q) = q := fun q ↦ by
    ext <;> simp [L_inv, L_fwd, L_inv_4, L₁, p₁, p₂, p₃, p₄]
    field_simp [hT_ne]
    ring
  have hright : ∀ q, L_fwd (L_inv q) = q := fun q ↦ by
    ext <;> simp [L_inv, L_fwd, L_inv_4, L₁, p₁, p₂, p₃, p₄]
    field_simp [hT_ne]
    ring
  let Lₑ : (Space3 × ℝ × ℝ × ℝ) ≃L[ℝ] (Space3 × ℝ × ℝ × ℝ) :=
    { toFun := L_fwd
      map_add' := L_fwd.map_add
      map_smul' := L_fwd.map_smul
      invFun := L_inv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := L_fwd.continuous
      continuous_invFun := L_inv.continuous }
  have hu_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)
      (ρ, σ / ρ, cTilde / ρ) := hu.differentiableAt one_ne_zero
  have he_fd : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦
      energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2) L₁ (m, ρ, cTilde, σ) :=
    hasFDerivAt_energyDensity hρ hu_diff
  have hΦ_fd : HasFDerivAt Φ (Lₑ : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] (Space3 × ℝ × ℝ × ℝ))
      (m, ρ, cTilde, σ) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk (hasFDerivAt_snd.snd.fst.prodMk he_fd))
  have hΦ_cd : ContDiffAt ℝ 1 Φ (m, ρ, cTilde, σ) := by
    have h1 : ContDiffAt ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.1) (m, ρ, cTilde, σ) :=
      contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.1) (m, ρ, cTilde, σ) :=
      contDiffAt_fst.comp _ contDiffAt_snd
    have h3 : ContDiffAt ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.1) (m, ρ, cTilde, σ) :=
      contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have h4 : ContDiffAt ℝ 1 (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.2) (m, ρ, cTilde, σ) :=
      contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have he_cd : ContDiffAt ℝ 1
        (fun q : Space3 × ℝ × ℝ × ℝ ↦ energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2)
        (m, ρ, cTilde, σ) := by
      have hρ0 : ρ ≠ 0 := hρ.ne'
      have hkin : ContDiffAt ℝ 1
          (fun q : Space3 × ℝ × ℝ × ℝ ↦ ⟪q.1, q.1⟫ / (2 * q.2.1)) (m, ρ, cTilde, σ) :=
        (h1.inner ℝ h1).div (contDiffAt_const.mul h2) (mul_ne_zero two_ne_zero hρ0)
      have hmap : ContDiffAt ℝ 1
          (fun q : Space3 × ℝ × ℝ × ℝ ↦ (q.2.1, q.2.2.2 / q.2.1, q.2.2.1 / q.2.1))
          (m, ρ, cTilde, σ) :=
        h2.prodMk ((h4.div h2 hρ0).prodMk (h3.div h2 hρ0))
      have hpot_u : ContDiffAt ℝ 1
          (fun q : Space3 × ℝ × ℝ × ℝ ↦ u q.2.1 (q.2.2.2 / q.2.1) (q.2.2.1 / q.2.1))
          (m, ρ, cTilde, σ) :=
        ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (m, ρ, cTilde, σ) hu hmap
      have hpot : ContDiffAt ℝ 1
          (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.1 * u q.2.1 (q.2.2.2 / q.2.1) (q.2.2.1 / q.2.1))
          (m, ρ, cTilde, σ) :=
        h2.mul hpot_u
      refine (hkin.add hpot).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
      simp only [energyDensity_def, real_inner_self_eq_norm_sq]
    exact h1.prodMk (h2.prodMk (h3.prodMk he_cd))
  have hstrict : HasStrictFDerivAt Φ (Lₑ : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] (Space3 × ℝ × ℝ × ℝ))
      (m, ρ, cTilde, σ) :=
    hΦ_cd.hasStrictFDerivAt hΦ_fd one_ne_zero
  let Ψ := hstrict.localInverse Φ Lₑ (m, ρ, cTilde, σ)
  refine ⟨fun q ↦ (Ψ q).2.2.2, ?_, ?_, ?_⟩
  · have himg : Ψ (Φ (m, ρ, cTilde, σ)) = (m, ρ, cTilde, σ) := hstrict.localInverse_apply_image
    exact congr_arg (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.2) himg
  · filter_upwards [hstrict.eventually_right_inverse] with q hq
    have hq' : Φ (Ψ q) = q := hq
    dsimp only [Φ] at hq'
    have hq1 := congr_arg Prod.fst hq'
    have hq2 := congr_arg (fun p : Space3 × ℝ × ℝ × ℝ ↦ p.2.1) hq'
    have hq3 := congr_arg (fun p : Space3 × ℝ × ℝ × ℝ ↦ p.2.2.1) hq'
    have hq4 := congr_arg (fun p : Space3 × ℝ × ℝ × ℝ ↦ p.2.2.2) hq'
    dsimp only at hq1 hq2 hq3 hq4
    rwa [hq1, hq2, hq3] at hq4
  · exact ((hstrict.to_localInverse.hasFDerivAt).snd).snd.snd

/-- Thermodynamic inversion of `hasFDerivAt_energyDensity` (`\eqref{tdsgibbs}`):
for any differentiable local entropy-density inverse `σFn(m, ρ, c̃, e)` of `energyDensity` at
`(m, ρ, c̃, e)` with `0 < ρ` and `T ≠ 0`,
`T dσ = de - v · dm - μ dc̃ - g dρ` and `dσ = T⁻¹ (de - v · dm - μ dc̃ - g dρ)`. -/
theorem entropyDensity_fderiv_eq {u : ℝ → ℝ → ℝ → ℝ} {σFn : Space3 × ℝ × ℝ × ℝ → ℝ}
    {m : Space3} {ρ cTilde e : ℝ} (hρ : 0 < ρ)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)
      (ρ, σFn (m, ρ, cTilde, e) / ρ, cTilde / ρ))
    (hT0 : tempFromU u ρ (σFn (m, ρ, cTilde, e) / ρ) (cTilde / ρ) ≠ 0)
    (hσ_diff : DifferentiableAt ℝ σFn (m, ρ, cTilde, e))
    (hinv : ∀ᶠ q in 𝓝 (m, ρ, cTilde, e),
      energyDensity u q.1 q.2.1 q.2.2.1 (σFn q) = q.2.2.2)
    (dm : Space3) (dρ dcTilde de : ℝ) :
    let σ₀ := σFn (m, ρ, cTilde, e)
    let v := (1 / ρ) • m
    let g := modifiedGibbs u v ρ (σ₀ / ρ) (cTilde / ρ)
    let μ := chemPotFromU u ρ (σ₀ / ρ) (cTilde / ρ)
    let T := tempFromU u ρ (σ₀ / ρ) (cTilde / ρ)
    T * fderiv ℝ σFn (m, ρ, cTilde, e) (dm, dρ, dcTilde, de) =
        de - ⟪v, dm⟫ - μ * dcTilde - g * dρ ∧
      fderiv ℝ σFn (m, ρ, cTilde, e) (dm, dρ, dcTilde, de) =
        (1 / T) * (de - ⟪v, dm⟫ - μ * dcTilde - g * dρ) := by
  intro σ₀ v g μ T
  have hed := hasFDerivAt_energyDensity hρ hu (m := m) (cTilde := cTilde) (σ := σ₀)
  have hmap : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ (q.1, q.2.1, q.2.2.1, σFn q))
      ((ContinuousLinearMap.fst ℝ Space3 (ℝ × ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ))).prod
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
                (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ)))).prod
            (fderiv ℝ σFn (m, ρ, cTilde, e)))))
      (m, ρ, cTilde, e) :=
    hasFDerivAt_fst.prodMk
      (hasFDerivAt_snd.fst.prodMk (hasFDerivAt_snd.snd.fst.prodMk hσ_diff.hasFDerivAt))
  have hcomp := hed.comp (m, ρ, cTilde, e) hmap
  have hid : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ))))
      (m, ρ, cTilde, e) :=
    hasFDerivAt_snd.snd.snd
  have hinv' : (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.2) =ᶠ[𝓝 (m, ρ, cTilde, e)]
      ((fun q : Space3 × ℝ × ℝ × ℝ ↦ energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        fun q ↦ (q.1, q.2.1, q.2.2.1, σFn q)) :=
    hinv.mono fun _ hq ↦ hq.symm
  have heq := (hcomp.congr_of_eventuallyEq hinv').unique hid
  have happ := congr_arg (fun L : (Space3 × ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L (dm, dρ, dcTilde, de)) heq
  simp only [add_apply, comp_apply, smul_apply, ContinuousLinearMap.prod_apply, coe_fst',
    coe_snd', innerSL_apply_apply, smul_eq_mul] at happ
  have h1 : T * fderiv ℝ σFn (m, ρ, cTilde, e) (dm, dρ, dcTilde, de) =
      de - ⟪v, dm⟫ - μ * dcTilde - g * dρ := by
    linarith [happ]
  refine ⟨h1, ?_⟩
  have hT_ne : T ≠ 0 := hT0
  rw [← h1]
  field_simp [hT_ne]

/-- Reduced thermodynamic differential relation (`\eqref{TH2}`) at fixed density `dρ = 0`:
`T dσ = de - v · dm - μ dc̃` and `dσ = T⁻¹ (de - v · dm - μ dc̃)`. -/
theorem entropyDensity_fderiv_eq_of_dρ_zero {u : ℝ → ℝ → ℝ → ℝ} {σFn : Space3 × ℝ × ℝ × ℝ → ℝ}
    {m : Space3} {ρ cTilde e : ℝ} (hρ : 0 < ρ)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)
      (ρ, σFn (m, ρ, cTilde, e) / ρ, cTilde / ρ))
    (hT0 : tempFromU u ρ (σFn (m, ρ, cTilde, e) / ρ) (cTilde / ρ) ≠ 0)
    (hσ_diff : DifferentiableAt ℝ σFn (m, ρ, cTilde, e))
    (hinv : ∀ᶠ q in 𝓝 (m, ρ, cTilde, e),
      energyDensity u q.1 q.2.1 q.2.2.1 (σFn q) = q.2.2.2)
    (dm : Space3) (dcTilde de : ℝ) :
    let σ₀ := σFn (m, ρ, cTilde, e)
    let v := (1 / ρ) • m
    let μ := chemPotFromU u ρ (σ₀ / ρ) (cTilde / ρ)
    let T := tempFromU u ρ (σ₀ / ρ) (cTilde / ρ)
    T * fderiv ℝ σFn (m, ρ, cTilde, e) (dm, 0, dcTilde, de) = de - ⟪v, dm⟫ - μ * dcTilde ∧
      fderiv ℝ σFn (m, ρ, cTilde, e) (dm, 0, dcTilde, de) =
        (1 / T) * (de - ⟪v, dm⟫ - μ * dcTilde) := by
  simpa only [mul_zero, sub_zero] using
    entropyDensity_fderiv_eq hρ hu hT0 hσ_diff hinv dm 0 dcTilde de

private lemma divVec_sum_fin6 (F : Fin 6 → Space3 → Space3) {x : Space3}
    (hF : ∀ α : Fin 6, DifferentiableAt ℝ (F α) x) :
    TauCeti.PDE.divVec (fun y ↦ ∑ α : Fin 6, F α y) x =
      ∑ α : Fin 6, TauCeti.PDE.divVec (F α) x := by
  simp only [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hsum : (fun y ↦ ∑ α : Fin 6, F α y) = ∑ α : Fin 6, F α := by
    ext y i; simp
  rw [hsum, fderiv_sum (fun α _ ↦ hF α)]
  simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner]
  exact Finset.sum_comm

/-- Entropy conservation-dissipation splitting identity (`\eqref{split}`, `main.tex:1018–1030`):
if conserved densities `ξ_α` satisfy `∂_t ξ_α + ∇ · J_α = 0` and `∂_t σ = ∑_α X_α ∂_t ξ_α`,
then `∂_t σ + ∇ · (∑_α X_α J_α) = ∑_α J_α · ∇ X_α`. -/
theorem entropy_conservation_split (X : Fin 6 → Space3 → ℝ) (J : Fin 6 → Space3 → Space3)
    (ξt : Fin 6 → Space3 → ℝ) (σt : Space3 → ℝ) {x : Space3}
    (hX : ∀ α : Fin 6, DifferentiableAt ℝ (X α) x)
    (hJ : ∀ α : Fin 6, DifferentiableAt ℝ (J α) x)
    (hcons : ∀ α : Fin 6, ξt α x + TauCeti.PDE.divVec (J α) x = 0)
    (hchain : σt x = ∑ α : Fin 6, X α x * ξt α x) :
    σt x + TauCeti.PDE.divVec (fun y ↦ ∑ α : Fin 6, X α y • J α y) x =
      ∑ α : Fin 6, ⟪J α x, ∇ (X α) x⟫ := by
  have hsmul : ∀ α : Fin 6, DifferentiableAt ℝ (fun y ↦ X α y • J α y) x :=
    fun α ↦ (hX α).smul (hJ α)
  rw [hchain, divVec_sum_fin6 (fun α y ↦ X α y • J α y) hsmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [TauCeti.PDE.divVec_smul_fun (hX α) (hJ α), real_inner_comm (∇ (X α) x)]
  have h0 : X α x * ξt α x + X α x * TauCeti.PDE.divVec (J α) x = 0 := by
    rw [← mul_add, hcons α, mul_zero]
  linarith

/-- Dissipative evolution via the `ξ`-coordinate 2-bracket (`main.tex:1110–1112`):
evaluating `gnsXiTwoBracketFromDerivs` at the chain-rule transformed test variation
`(Fm', 0, Fc', Fe)` and the entropy variational derivative
`xiEntropyDeriv v μ T = (-v/T, 0, -μ/T, 1/T)` reproduces
`l2Pairing Ω (gnsDissipativeField η ζ κ D T v μ) δψ`, i.e., the dissipative terms of
`\eqref{Dpvt}`, `\eqref{Dpct}`, and `\eqref{Dpst}`. -/
theorem gnsXiTwoBracket_entropy_dissipative_eq {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ} {δψ : PhaseSpace}
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 1 D Ω)
    (hD_symm : ∀ x ∈ Ω, (D x).adjoint = D x)
    (hT : ContDiffOn ℝ 2 T Ω) (hv : ContDiffOn ℝ 2 v Ω) (hμ : ContDiffOn ℝ 2 μ Ω)
    (hT0 : ∀ x ∈ Ω, T x ≠ 0) (hδ : IsTestVariation Ω δψ) :
    let Fe : Space3 → ℝ := fun x ↦ δψ.2.2.2 x / T x
    let Fm' : Space3 → Space3 := fun x ↦ δψ.1 x - Fe x • v x
    let Fc' : Space3 → ℝ := fun x ↦ δψ.2.2.1 x - Fe x * μ x
    gnsXiTwoBracketFromDerivs Ω η ζ κ D T v μ (Fm', 0, Fc', Fe) (xiEntropyDeriv v μ T) =
      l2Pairing Ω (gnsDissipativeField η ζ κ D T v μ) δψ := by
  dsimp only
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨hd1, _, hd3, hd4, _⟩
  have h1 : ContDiffOn ℝ 1 δψ.1 Ω := (hd1.of_le (by simp)).contDiffOn
  have h3 : ContDiffOn ℝ 1 δψ.2.2.1 Ω := (hd3.of_le (by simp)).contDiffOn
  have h4 : ContDiffOn ℝ 1 δψ.2.2.2 Ω := (hd4.of_le (by simp)).contDiffOn
  have hT1 : ContDiffOn ℝ 1 T Ω := hT.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v Ω := hv.of_le (by norm_num)
  have hμ1 : ContDiffOn ℝ 1 μ Ω := hμ.of_le (by norm_num)
  have hcr := gnsXiTwoBracket_chainRule_eq_gnsTwoBracket hΩ η ζ κ D hD_symm hT1 hv1 hμ1 hT0
    (ξF := δψ) (ξG := ((0, 0, 0, 1) : PhaseSpace))
    h1 h3 h4 (contDiffOn_const (c := (0 : Space3))) (contDiffOn_const (c := (0 : ℝ)))
    (contDiffOn_const (c := (1 : ℝ)))
  dsimp only at hcr
  simp only [Pi.zero_apply, Pi.one_apply] at hcr
  have hxi :
      ((fun x ↦ (0 : Space3) - ((1 : ℝ) / T x) • v x),
       (0 : Space3 → ℝ),
       fun x ↦ (0 : ℝ) - ((1 : ℝ) / T x) * μ x,
       fun x ↦ (1 : ℝ) / T x) = xiEntropyDeriv v μ T := by
    rw [xiEntropyDeriv_def]
    refine Prod.ext (funext fun x ↦ ?_) (Prod.ext rfl (Prod.ext (funext fun x ↦ ?_) rfl))
    · dsimp only
      rw [zero_sub, ← neg_smul]
    · dsimp only
      ring
  rw [hxi] at hcr
  rw [hcr, gnsTwoBracketFromDerivs_def,
    gnsFourBracketFromDerivs_eq_l2Pairing hΩ hη hζ hκ hD hT hv hμ hT0 hδ 0]

/-! ### 5. Energy Conservation Identity and Global Balance Laws (`\eqref{glbM}`–`\eqref{entS}`) -/

/-- Local energy time derivative `∂_t e = v · ∂_t m + g ∂_t ρ + μ ∂_t c̃ + T ∂_t σ` induced by
`gnsTotalField` via the chain rule `de = v · dm + g dρ + μ dc̃ + T dσ`. -/
def gnsEnergyTimeDeriv (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) (x : Space3) : ℝ :=
  ⟪(geHamiltonianDeriv u ψ).1 x, (gnsTotalField u η ζ κ D ψ).1 x⟫ +
    (geHamiltonianDeriv u ψ).2.1 x * (gnsTotalField u η ζ κ D ψ).2.1 x +
    (geHamiltonianDeriv u ψ).2.2.1 x * (gnsTotalField u η ζ κ D ψ).2.2.1 x +
    (geHamiltonianDeriv u ψ).2.2.2 x * (gnsTotalField u η ζ κ D ψ).2.2.2 x

theorem gnsEnergyTimeDeriv_def (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) :
    gnsEnergyTimeDeriv u η ζ κ D ψ =
      fun x ↦ ⟪(geHamiltonianDeriv u ψ).1 x, (gnsTotalField u η ζ κ D ψ).1 x⟫ +
        (geHamiltonianDeriv u ψ).2.1 x * (gnsTotalField u η ζ κ D ψ).2.1 x +
        (geHamiltonianDeriv u ψ).2.2.1 x * (gnsTotalField u η ζ κ D ψ).2.2.1 x +
        (geHamiltonianDeriv u ψ).2.2.2 x * (gnsTotalField u η ζ κ D ψ).2.2.2 x := by
  rfl

@[simp, grind =]
theorem gnsEnergyTimeDeriv_apply (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) (x : Space3) :
    gnsEnergyTimeDeriv u η ζ κ D ψ x =
      ⟪(geHamiltonianDeriv u ψ).1 x, (gnsTotalField u η ζ κ D ψ).1 x⟫ +
        (geHamiltonianDeriv u ψ).2.1 x * (gnsTotalField u η ζ κ D ψ).2.1 x +
        (geHamiltonianDeriv u ψ).2.2.1 x * (gnsTotalField u η ζ κ D ψ).2.2.1 x +
        (geHamiltonianDeriv u ψ).2.2.2 x * (gnsTotalField u η ζ κ D ψ).2.2.2 x := by
  rfl

private lemma ge_energyTimeDeriv_eq_neg_divVec {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ)
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    {x : Space3} (hx : x ∈ Ω) :
    let v := (geHamiltonianDeriv u ψ).1
    let g := (geHamiltonianDeriv u ψ).2.1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    let p := fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)
    let e := fun y ↦ energyDensity u (ψ.1 y) (ψ.2.1 y) (ψ.2.2.1 y) (ψ.2.2.2 y)
    ⟪v x, (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).1 x⟫ +
      g x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.1 x +
      μ x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.1 x +
      T x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.2 x =
    -TauCeti.PDE.divVec (fun y ↦ (e y + p y) • v y) x := by
  intro v g μ T p e
  have hξH := smoothPhaseFieldOn_geHamiltonianDeriv hψ hρ hu
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx with ⟨hdm, hdρ, hdc, hdσ⟩
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξH hx with ⟨hdv, _, _, _⟩
  have hdp : DifferentiableAt ℝ p x :=
    ((contDiffOn_press_one hψ hρ hu).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hde : DifferentiableAt ℝ e x :=
    ((contDiffOn_energyDensity_one hψ hρ (hu.of_le (by norm_num))).contDiffAt
      (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have huq : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)
      (ψ.2.1 x, ψ.2.2.2 x / ψ.2.1 x, ψ.2.2.1 x / ψ.2.1 x) :=
    (hu.contDiffAt (isOpen_posFst.mem_nhds (hρ x hx))).differentiableAt (by norm_num)
  have he_fd : HasFDerivAt e
      ((innerSL ℝ (v x)).comp (fderiv ℝ ψ.1 x) + g x • fderiv ℝ ψ.2.1 x +
        μ x • fderiv ℝ ψ.2.2.1 x + T x • fderiv ℝ ψ.2.2.2 x) x := by
    have hed := hasFDerivAt_energyDensity (hρ x hx) huq
      (m := ψ.1 x) (cTilde := ψ.2.2.1 x) (σ := ψ.2.2.2 x)
    have hq := hdm.hasFDerivAt.prodMk
      (hdρ.hasFDerivAt.prodMk (hdc.hasFDerivAt.prodMk hdσ.hasFDerivAt))
    have hcomp := hed.comp x hq
    refine hcomp.congr_fderiv ?_
    ext w
    simp [v, g, μ, T, geHamiltonianDeriv_fst, geHamiltonianDeriv_snd_fst,
      geHamiltonianDeriv_snd_snd_fst, geHamiltonianDeriv_snd_snd_snd]
  have hm_ev : ψ.1 =ᶠ[𝓝 x] fun y ↦ ψ.2.1 y • v y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    dsimp only [v]
    rw [geHamiltonianDeriv_fst, smul_smul, mul_one_div_cancel (hρ y hy).ne', one_smul]
  have hdv' : DifferentiableAt ℝ v x := hdv
  have hm_fd : fderiv ℝ ψ.1 x (v x) =
      fderiv ℝ ψ.2.1 x (v x) • v x + ψ.2.1 x • fderiv ℝ v x (v x) := by
    have hfun : (fun y ↦ ψ.2.1 y • v y) = ψ.2.1 • v := rfl
    rw [hm_ev.fderiv_eq, hfun, (hdρ.hasFDerivAt.smul hdv'.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [add_comm]
  have hep_val : e x + p x =
      ψ.2.1 x * ⟪v x, v x⟫ + ψ.2.1 x * g x + ψ.2.2.1 x * μ x + ψ.2.2.2 x * T x := by
    have hm_x : ψ.1 x = ψ.2.1 x • v x := hm_ev.eq_of_nhds
    simp only [e, p, g, μ, T, energyDensity_def, modifiedGibbs_def, geHamiltonianDeriv_snd_fst,
      geHamiltonianDeriv_snd_snd_fst, geHamiltonianDeriv_snd_snd_snd, hm_x, norm_smul,
      Real.norm_eq_abs, abs_of_pos (hρ x hx), mul_pow, real_inner_self_eq_norm_sq, v]
    simp only [geHamiltonianDeriv_fst, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (hρ x hx))]
    field_simp [(hρ x hx).ne']
    ring
  have hdep : DifferentiableAt ℝ (fun y ↦ e y + p y) x := hde.add hdp
  have hdiv_ep : TauCeti.PDE.divVec (fun y ↦ (e y + p y) • v y) x =
      (fderiv ℝ e x (v x) + fderiv ℝ p x (v x)) + (e x + p x) * TauCeti.PDE.divVec v x := by
    have hsum_fun : (fun y ↦ e y + p y) = e + p := rfl
    rw [TauCeti.PDE.divVec_smul_fun hdep hdv', inner_gradient_left, hsum_fun,
      (hde.hasFDerivAt.add hdp.hasFDerivAt).fderiv, add_apply]
  rw [geHamiltonianField_momentum_eq hΩ hψ hρ hu hx, geHamiltonianField_snd_fst,
    geHamiltonianField_snd_snd_fst, geHamiltonianField_snd_snd_snd, hdiv_ep, he_fd.fderiv,
    hep_val, TauCeti.PDE.divVec_smul_fun hdρ hdv', TauCeti.PDE.divVec_smul_fun hdc hdv',
    TauCeti.PDE.divVec_smul_fun hdσ hdv']
  simp only [add_apply, comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hm_fd,
    inner_add_right, real_inner_smul_right, inner_neg_right,
    ← inner_gradient_left]
  rw [real_inner_comm (v x) (∇ p x)]
  ring

/-- Pointwise GNS energy conservation law:
`∂_t e = -∇ · ((e + p) v + J_e)`. -/
theorem gnsEnergyTimeDeriv_eq_neg_divVec {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hT0 : ∀ x ∈ Ω, (geHamiltonianDeriv u ψ).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 1 D Ω)
    {x : Space3} (hx : x ∈ Ω) :
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    let p := fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)
    let e := fun y ↦ energyDensity u (ψ.1 y) (ψ.2.1 y) (ψ.2.2.1 y) (ψ.2.2.2 y)
    gnsEnergyTimeDeriv u η ζ κ D ψ x =
      -TauCeti.PDE.divVec (fun y ↦ (e y + p y) • v y + gnsFluxE η ζ κ D T v μ y) x := by
  intro v μ T p e
  have hψ1 : SmoothPhaseFieldOn 1 Ω ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  have hu2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1} :=
    hu.of_le (by norm_num)
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ hρ hu with ⟨hv, hμ, hT, hp⟩
  have hΛ_cd := contDiffOn_viscousStress_of_contDiffOn hΩ hη hζ hv
  have hgradT_cd := contDiffOn_gradient_of_contDiffOn hΩ hT
  have hgradμ_cd := contDiffOn_gradient_of_contDiffOn hΩ hμ
  have hT1 : ContDiffOn ℝ 1 T Ω := hT.of_le (by norm_num)
  have hκT_cd : ContDiffOn ℝ 1 (fun y ↦ (1 / T y) • κ y (∇ T y)) Ω :=
    ((contDiffOn_const (c := (1 : ℝ))).div hT1 hT0).smul (hκ.clm_apply hgradT_cd)
  have hDμ_cd : ContDiffOn ℝ 1 (fun y ↦ D y (∇ μ y)) Ω := hD.clm_apply hgradμ_cd
  have hU := hΩ.mem_nhds hx
  have hdiss := gns_dissipative_energy_identity η ζ κ D T v μ (hT0 x hx)
    ((hΛ_cd.contDiffAt hU).differentiableAt one_ne_zero)
    ((hDμ_cd.contDiffAt hU).differentiableAt one_ne_zero)
    ((hκT_cd.contDiffAt hU).differentiableAt one_ne_zero)
    ((hv.contDiffAt hU).differentiableAt (by norm_num))
    ((hμ.contDiffAt hU).differentiableAt (by norm_num))
    ((hT.contDiffAt hU).differentiableAt (by norm_num))
  have hid := ge_energyTimeDeriv_eq_neg_divVec hΩ hψ1 hρ hu2 hx
  have he_cd := contDiffOn_energyDensity_one hψ1 hρ (hu.of_le (by norm_num))
  have hep_diff : DifferentiableAt ℝ (fun y ↦ (e y + p y) • v y) x :=
    (((he_cd.add (hp.of_le (by norm_num))).smul (hv.of_le (by norm_num))).contDiffAt
      hU).differentiableAt one_ne_zero
  have hJe_diff : DifferentiableAt ℝ (gnsFluxE η ζ κ D T v μ) x := by
    have hJe_cd : ContDiffOn ℝ 1 (gnsFluxE η ζ κ D T v μ) Ω := by
      refine ((((hΛ_cd.clm_apply (hv.of_le (by norm_num))).neg).sub
        (hκ.clm_apply hgradT_cd)).sub ((hμ.of_le (by norm_num)).smul hDμ_cd)).congr fun y _ ↦ ?_
      rw [gnsFluxE_apply]; rfl
    exact (hJe_cd.contDiffAt hU).differentiableAt one_ne_zero
  rw [gnsEnergyTimeDeriv_apply, gnsTotalField_fst, gnsTotalField_snd_fst,
    gnsTotalField_snd_snd_fst, gnsTotalField_snd_snd_snd, inner_add_right, mul_add, mul_add]
  have hsplit : ⟪v x, (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).1 x⟫ +
      ⟪v x, (gnsDissipativeField η ζ κ D T v μ).1 x⟫ +
      (geHamiltonianDeriv u ψ).2.1 x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.1 x +
      (μ x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.1 x +
        μ x * (gnsDissipativeField η ζ κ D T v μ).2.2.1 x) +
      (T x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.2 x +
        T x * (gnsDissipativeField η ζ κ D T v μ).2.2.2 x) =
      (⟪v x, (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).1 x⟫ +
        (geHamiltonianDeriv u ψ).2.1 x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.1 x +
        μ x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.1 x +
        T x * (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.2 x) +
      (⟪v x, (gnsDissipativeField η ζ κ D T v μ).1 x⟫ +
        μ x * (gnsDissipativeField η ζ κ D T v μ).2.2.1 x +
        T x * (gnsDissipativeField η ζ κ D T v μ).2.2.2 x) := by
    ring
  rw [hsplit, hid, hdiss, TauCeti.PDE.divVec_add hep_diff hJe_diff, neg_add]

/-- Global mass balance (`\eqref{glbM}`): `Ṁ = ∫_Ω ∂_t ρ = 0` under no-penetration boundary
conditions `⟪v, n⟫ = 0` on `frontier Ω`. -/
theorem gns_global_mass_balance {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 1 W ψ) (hρ : ∀ x ∈ W, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hbc : ∀ x ∈ frontier Ω,
      ⟪(geHamiltonianDeriv u ψ).1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    ∫ x in Ω, (gnsTotalField u η ζ κ D ψ).2.1 x = 0 := by
  have hξH := smoothPhaseFieldOn_geHamiltonianDeriv hψ hρ hu
  have hρ_cd : ContDiffOn ℝ 1 ψ.2.1 W := ((smoothPhaseFieldOn_iff 1 W ψ).mp hψ).2.1
  have hv_cd : ContDiffOn ℝ 1 (geHamiltonianDeriv u ψ).1 W :=
    ((smoothPhaseFieldOn_iff 1 W _).mp hξH).1
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub (hρ_cd.smul hv_cd)
  have hsurf : ∫ x, ⟪(ψ.2.1 • (geHamiltonianDeriv u ψ).1) x,
      TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ ∂TauCeti.PDE.surfaceMeasure Ω = 0 := by
    have hzero : ∀ x : Space3,
        ⟪(ψ.2.1 • (geHamiltonianDeriv u ψ).1) x,
          TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0 := fun x ↦ by
      change ⟪ψ.2.1 x • (geHamiltonianDeriv u ψ).1 x,
        TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0
      by_cases hx : x ∈ frontier Ω
      · rw [real_inner_smul_left, hbc x hx, mul_zero]
      · have hx' : x ∉ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
        rw [TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier hx', inner_zero_right]
    rw [integral_congr_ae (Filter.Eventually.of_forall hzero), integral_zero]
  have heq : ∫ x in Ω, (gnsTotalField u η ζ κ D ψ).2.1 x =
      -∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
    rw [gnsTotalField_snd_fst, geHamiltonianField_snd_fst]
  have hsmul : (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) =
      ψ.2.1 • (geHamiltonianDeriv u ψ).1 := by
    ext y; rfl
  rw [heq, hsmul, hgg, hsurf, neg_zero]

/-- Global momentum balance (`\eqref{glbM}+1`, componentwise):
`∫_Ω ⟪∂_t m, eᵢ⟫ = -∫_{∂Ω} ⟪J_m · n, eᵢ⟫` under no-penetration boundary conditions. -/
theorem gns_global_momentum_balance {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {η ζ : Space3 → ℝ} (κ D : Space3 → Space3 →L[ℝ] Space3) {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 W ψ) (hρ : ∀ x ∈ W, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hη : ContDiffOn ℝ 1 η W) (hζ : ContDiffOn ℝ 1 ζ W)
    (hbc : ∀ x ∈ frontier Ω,
      ⟪(geHamiltonianDeriv u ψ).1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0)
    (i : Fin 3) :
    let v := (geHamiltonianDeriv u ψ).1
    let p := fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)
    ∫ x in Ω, ⟪(gnsTotalField u η ζ κ D ψ).1 x, stdBasis3 i⟫ =
      -∫ x, ⟪gnsFluxM η ζ p v x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x), stdBasis3 i⟫
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  intro v p
  have hψ1 : SmoothPhaseFieldOn 1 W ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  rcases (smoothPhaseFieldOn_iff 2 W ψ).mp hψ with ⟨hm2, hρ2, _, _⟩
  have hρne : ∀ x ∈ W, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hv2 : ContDiffOn ℝ 2 v W :=
    (((contDiffOn_const (c := (1 : ℝ))).div hρ2 hρne).smul hm2).congr fun x _ ↦
      geHamiltonianDeriv_fst u ψ x
  have hv1 : ContDiffOn ℝ 1 v W := hv2.of_le (by norm_num)
  have hm1 : ContDiffOn ℝ 1 ψ.1 W := hm2.of_le (by norm_num)
  have hp1 : ContDiffOn ℝ 1 p W := contDiffOn_press_one hψ1 hρ hu
  have hΛ_cd := contDiffOn_viscousStress_of_contDiffOn hW hη hζ hv2
  let T : Space3 → Space3 →L[ℝ] Space3 := fun y ↦ outerProd (ψ.1 y) (v y) + gnsFluxM η ζ p v y
  let F : Space3 → Space3 := fun y ↦ (T y).adjoint (stdBasis3 i)
  have hout_adj : ∀ a b c : Space3, (outerProd a b).adjoint c = ⟪b, c⟫ • a := fun a b c ↦ by
    apply ext_inner_left ℝ; intro w
    rw [adjoint_inner_right, outerProd_apply, real_inner_smul_left, real_inner_smul_right,
      mul_comm, real_inner_comm a w]
  have hF_eq : ∀ y : Space3,
      F y = ⟪v y, stdBasis3 i⟫ • ψ.1 y + p y • stdBasis3 i -
        viscousStress (η y) (ζ y) (fderiv ℝ v y) (stdBasis3 i) := fun y ↦ by
    have hT_eq : T y = outerProd (ψ.1 y) (v y) +
        (p y • ContinuousLinearMap.id ℝ Space3 -
          viscousStress (η y) (ζ y) (fderiv ℝ v y)) := by
      dsimp only [T]; rw [gnsFluxM_def]
    change (T y).adjoint (stdBasis3 i) = _
    rw [hT_eq, map_add, map_sub, map_smul, ContinuousLinearMap.adjoint_id, adjoint_viscousStress,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, hout_adj, add_sub_assoc]
  have hF_cd : ContDiffOn ℝ 1 F W := by
    have hc : ContDiffOn ℝ 1 (fun y ↦ ⟪v y, stdBasis3 i⟫ • ψ.1 y + p y • stdBasis3 i -
        viscousStress (η y) (ζ y) (fderiv ℝ v y) (stdBasis3 i)) W :=
      (((hv1.inner ℝ (contDiffOn_const (c := stdBasis3 i))).smul hm1).add
        (hp1.smul (contDiffOn_const (c := stdBasis3 i)))).sub
        (hΛ_cd.clm_apply (contDiffOn_const (c := stdBasis3 i)))
    exact hc.congr fun y _ ↦ hF_eq y
  let outerRightCLM : Space3 → Space3 →L[ℝ] (Space3 →L[ℝ] Space3) := fun a ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun b ↦ outerProd a b
        map_add' := fun b₁ b₂ ↦ ContinuousLinearMap.ext fun h ↦ by
          rw [outerProd_apply, add_apply, outerProd_apply, outerProd_apply, smul_add]
        map_smul' := fun c b ↦ ContinuousLinearMap.ext fun h ↦ by
          rw [outerProd_apply, smul_apply, outerProd_apply, smul_comm, RingHom.id_apply] }
  let outerCLM : Space3 →L[ℝ] (Space3 →L[ℝ] (Space3 →L[ℝ] Space3)) :=
    LinearMap.toContinuousLinearMap
      { toFun := outerRightCLM
        map_add' := fun a₁ a₂ ↦ ContinuousLinearMap.ext fun b ↦
          ContinuousLinearMap.ext fun h ↦ by
            change outerProd (a₁ + a₂) b h = outerProd a₁ b h + outerProd a₂ b h
            rw [outerProd_apply, outerProd_apply, outerProd_apply, inner_add_left, add_smul]
        map_smul' := fun c a ↦ ContinuousLinearMap.ext fun b ↦
          ContinuousLinearMap.ext fun h ↦ by
            rw [RingHom.id_apply]
            change outerProd (c • a) b h = c • outerProd a b h
            rw [outerProd_apply, outerProd_apply, real_inner_smul_left, smul_smul] }
  have hout_cd : ContDiffOn ℝ 1 (fun y ↦ outerProd (ψ.1 y) (v y)) W :=
    ((outerCLM.contDiff.comp_contDiffOn hm1).clm_apply hv1).congr fun y _ ↦ rfl
  have hfluxM_cd : ContDiffOn ℝ 1 (gnsFluxM η ζ p v) W := by
    have hc : ContDiffOn ℝ 1 (fun y ↦ p y • ContinuousLinearMap.id ℝ Space3 -
        viscousStress (η y) (ζ y) (fderiv ℝ v y)) W :=
      (hp1.smul contDiffOn_const).sub hΛ_cd
    exact hc.congr fun y _ ↦ gnsFluxM_def η ζ p v y
  have hT_cd : ContDiffOn ℝ 1 T W := hout_cd.add hfluxM_cd
  have hdiv_pt : ∀ x ∈ Ω,
      ⟪(gnsTotalField u η ζ κ D ψ).1 x, stdBasis3 i⟫ = -TauCeti.PDE.divVec F x := fun x hx ↦ by
    have hxW := hsub hx
    have hU := hW.mem_nhds hxW
    have hm_diff : DifferentiableAt ℝ ψ.1 x := (hm1.contDiffAt hU).differentiableAt one_ne_zero
    have hv_diff : DifferentiableAt ℝ v x := (hv1.contDiffAt hU).differentiableAt one_ne_zero
    have hp_diff : DifferentiableAt ℝ p x := (hp1.contDiffAt hU).differentiableAt one_ne_zero
    have hΛ_diff : DifferentiableAt ℝ (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x :=
      (hΛ_cd.contDiffAt hU).differentiableAt one_ne_zero
    have hout_diff : DifferentiableAt ℝ (fun y ↦ outerProd (ψ.1 y) (v y)) x :=
      (hout_cd.contDiffAt hU).differentiableAt one_ne_zero
    have hfluxM_diff : DifferentiableAt ℝ (gnsFluxM η ζ p v) x :=
      (hfluxM_cd.contDiffAt hU).differentiableAt one_ne_zero
    have hT_diff : DifferentiableAt ℝ T x := (hT_cd.contDiffAt hU).differentiableAt one_ne_zero
    have hm_ev : ψ.1 =ᶠ[𝓝 x] fun y ↦ ψ.2.1 y • v y := by
      filter_upwards [hU] with y hy
      dsimp only [v]
      rw [geHamiltonianDeriv_fst, smul_smul, mul_one_div_cancel (hρ y hy).ne', one_smul]
    have hdivF : TauCeti.PDE.divVec F x = ⟪divTensor T x, stdBasis3 i⟫ := by
      change TauCeti.PDE.divVec (fun y ↦ (T y).adjoint ((fun _ : Space3 ↦ stdBasis3 i) y)) x = _
      rw [divVec_adjoint_apply hT_diff (differentiableAt_const (stdBasis3 i)),
        (hasFDerivAt_const (stdBasis3 i) x).fderiv, frobeniusInner_zero_left, zero_add,
        real_inner_comm]
    have hdivT : divTensor T x =
        TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • v y) x • v x +
          ψ.2.1 x • fderiv ℝ v x (v x) + ∇ p x -
          divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
      have hfluxM_div : divTensor (gnsFluxM η ζ p v) x =
          ∇ p x - divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
        have hfn : gnsFluxM η ζ p v = fun y ↦ p y • ContinuousLinearMap.id ℝ Space3 -
            viscousStress (η y) (ζ y) (fderiv ℝ v y) :=
          funext fun y ↦ gnsFluxM_def η ζ p v y
        rw [hfn, divTensor_sub (hp_diff.smul_const (ContinuousLinearMap.id ℝ Space3)) hΛ_diff,
          divTensor_smul_id hp_diff]
      have hm_x : ψ.1 x = ψ.2.1 x • v x := hm_ev.eq_of_nhds
      rw [show T = fun y ↦ outerProd (ψ.1 y) (v y) + gnsFluxM η ζ p v y from rfl,
        divTensor_add hout_diff hfluxM_diff, divTensor_outerProd hm_diff hv_diff,
        divVec_congr_eventuallyEq3 hm_ev, hm_x, ContinuousLinearMap.map_smul, hfluxM_div]
      abel
    have hmom := geHamiltonianField_momentum_eq hW hψ1 hρ hu hxW
    rw [hdivF, hdivT, gnsTotalField_fst, gnsDissipativeField_fst, hmom]
    have hvec : -(TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • v y) x • v x +
        ψ.2.1 x • fderiv ℝ v x (v x) + ∇ p x) +
        divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x =
        -(TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • v y) x • v x +
          ψ.2.1 x • fderiv ℝ v x (v x) + ∇ p x -
          divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x) := by
      abel
    rw [hvec, inner_neg_left]
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub hF_cd
  have hsurf : ∫ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω =
      ∫ x, ⟪gnsFluxM η ζ p v x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x), stdBasis3 i⟫
        ∂TauCeti.PDE.surfaceMeasure Ω := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ frontier Ω
    · have hxW : x ∈ W := hsub (hΩ.isClosed.frontier_subset hx)
      have hm_x : ψ.1 x = ψ.2.1 x • v x := by
        dsimp only [v]
        rw [geHamiltonianDeriv_fst, smul_smul, mul_one_div_cancel (hρ x hxW).ne', one_smul]
      change ⟪(T x).adjoint (stdBasis3 i), TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = _
      rw [adjoint_inner_left]
      dsimp only [T]
      rw [add_apply, outerProd_apply, hm_x, real_inner_smul_left, hbc x hx, mul_zero, zero_smul,
        zero_add, real_inner_comm]
    · have hx' : x ∉ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
      rw [TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier hx', inner_zero_right,
        map_zero, inner_zero_left]
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet hdiv_pt, integral_neg, hgg, hsurf]

private lemma surfaceIntegral_add_smul_eq {Ω : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) {v : Space3 → Space3}
    (hbc : ∀ x ∈ frontier Ω, ⟪v x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0)
    (a : Space3 → ℝ) (J : Space3 → Space3) :
    ∫ x, ⟪a x • v x + J x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω =
      ∫ x, ⟪J x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_add_left]
  by_cases hx : x ∈ frontier Ω
  · rw [real_inner_smul_left, hbc x hx, mul_zero, zero_add]
  · have hx' : x ∉ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
    rw [TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier hx', inner_zero_right,
      inner_zero_right, add_zero]

/-- Global energy balance (`\eqref{hamH}`):
`Ḣ = ∫_Ω ∂_t e = -∫_{∂Ω} J_e · n` under no-penetration boundary conditions. -/
theorem gns_global_energy_balance {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 W ψ) (hρ : ∀ x ∈ W, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hT0 : ∀ x ∈ W, (geHamiltonianDeriv u ψ).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η W) (hζ : ContDiffOn ℝ 1 ζ W)
    (hκ : ContDiffOn ℝ 1 κ W) (hD : ContDiffOn ℝ 1 D W)
    (hbc : ∀ x ∈ frontier Ω,
      ⟪(geHamiltonianDeriv u ψ).1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    ∫ x in Ω, gnsEnergyTimeDeriv u η ζ κ D ψ x =
      -∫ x, ⟪gnsFluxE η ζ κ D T v μ x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  intro v μ T
  have hψ1 : SmoothPhaseFieldOn 1 W ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ hρ hu with ⟨hv, hμ, hT, hp⟩
  have hΛ_cd := contDiffOn_viscousStress_of_contDiffOn hW hη hζ hv
  have hgradT_cd := contDiffOn_gradient_of_contDiffOn hW hT
  have hgradμ_cd := contDiffOn_gradient_of_contDiffOn hW hμ
  have hDμ_cd : ContDiffOn ℝ 1 (fun y ↦ D y (∇ μ y)) W := hD.clm_apply hgradμ_cd
  have he_cd := contDiffOn_energyDensity_one hψ1 hρ (hu.of_le (by norm_num))
  let p : Space3 → ℝ := fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)
  let e : Space3 → ℝ := fun y ↦ energyDensity u (ψ.1 y) (ψ.2.1 y) (ψ.2.2.1 y) (ψ.2.2.2 y)
  let flux : Space3 → Space3 := fun y ↦ (e y + p y) • v y + gnsFluxE η ζ κ D T v μ y
  have hflux_cd : ContDiffOn ℝ 1 flux W := by
    have hJe_cd : ContDiffOn ℝ 1 (gnsFluxE η ζ κ D T v μ) W := by
      refine ((((hΛ_cd.clm_apply (hv.of_le (by norm_num))).neg).sub
        (hκ.clm_apply hgradT_cd)).sub ((hμ.of_le (by norm_num)).smul hDμ_cd)).congr fun y _ ↦ ?_
      rw [gnsFluxE_apply]; rfl
    exact ((he_cd.add (hp.of_le (by norm_num))).smul (hv.of_le (by norm_num))).add hJe_cd
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub hflux_cd
  have hsurf : ∫ x, ⟪flux x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
      ∂TauCeti.PDE.surfaceMeasure Ω =
      ∫ x, ⟪gnsFluxE η ζ κ D T v μ x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω :=
    surfaceIntegral_add_smul_eq hΩ hbc (fun y ↦ e y + p y) (gnsFluxE η ζ κ D T v μ)
  have heq : ∫ x in Ω, gnsEnergyTimeDeriv u η ζ κ D ψ x =
      -∫ x in Ω, TauCeti.PDE.divVec flux x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    exact gnsEnergyTimeDeriv_eq_neg_divVec hW hψ hρ hu hT0 hη hζ hκ hD (hsub hx)
  rw [heq, hgg, hsurf]

/-- Global concentration balance (`\eqref{hamH}+1`):
`Ċ = ∫_Ω ∂_t c̃ = -∫_{∂Ω} J_c · n` under no-penetration boundary conditions. -/
theorem gns_global_conc_balance {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (η ζ : Space3 → ℝ) {κ : Space3 → Space3 →L[ℝ] Space3} {D : Space3 → Space3 →L[ℝ] Space3}
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 W ψ) (hρ : ∀ x ∈ W, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hD : ContDiffOn ℝ 1 D W)
    (hbc : ∀ x ∈ frontier Ω,
      ⟪(geHamiltonianDeriv u ψ).1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    ∫ x in Ω, (gnsTotalField u η ζ κ D ψ).2.2.1 x =
      -∫ x, ⟪gnsFluxC D (geHamiltonianDeriv u ψ).2.2.1 x,
        TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ ∂TauCeti.PDE.surfaceMeasure Ω := by
  have hψ1 : SmoothPhaseFieldOn 1 W ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ hρ hu with ⟨hv, hμ, _, _⟩
  let v := (geHamiltonianDeriv u ψ).1
  let μ := (geHamiltonianDeriv u ψ).2.2.1
  have hgradμ_cd := contDiffOn_gradient_of_contDiffOn hW hμ
  have hDμ_cd : ContDiffOn ℝ 1 (fun y ↦ D y (∇ μ y)) W := hD.clm_apply hgradμ_cd
  have hc_cd : ContDiffOn ℝ 1 ψ.2.2.1 W := ((smoothPhaseFieldOn_iff 1 W ψ).mp hψ1).2.2.1
  let flux : Space3 → Space3 := fun y ↦ ψ.2.2.1 y • v y + gnsFluxC D μ y
  have hflux_cd : ContDiffOn ℝ 1 flux W := by
    have hJc_cd : ContDiffOn ℝ 1 (gnsFluxC D μ) W :=
      hDμ_cd.neg.congr fun y _ ↦ gnsFluxC_apply D μ y
    exact (hc_cd.smul (hv.of_le (by norm_num))).add hJc_cd
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub hflux_cd
  have hsurf : ∫ x, ⟪flux x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
      ∂TauCeti.PDE.surfaceMeasure Ω =
      ∫ x, ⟪gnsFluxC D μ x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω :=
    surfaceIntegral_add_smul_eq hΩ hbc ψ.2.2.1 (gnsFluxC D μ)
  have heq : ∫ x in Ω, (gnsTotalField u η ζ κ D ψ).2.2.1 x =
      -∫ x in Ω, TauCeti.PDE.divVec flux x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    have hU := hW.mem_nhds (hsub hx)
    have hcv : DifferentiableAt ℝ (fun y ↦ ψ.2.2.1 y • v y) x :=
      ((hc_cd.smul (hv.of_le (by norm_num))).contDiffAt hU).differentiableAt one_ne_zero
    have hJc : DifferentiableAt ℝ (gnsFluxC D μ) x :=
      ((hDμ_cd.neg.congr fun y _ ↦ gnsFluxC_apply D μ y).contDiffAt hU).differentiableAt
        one_ne_zero
    rw [gnsTotalField_snd_snd_fst, geHamiltonianField_snd_snd_fst,
      gnsDissipativeField_snd_snd_fst, TauCeti.PDE.divVec_add hcv hJc, neg_add]
    have hneg : TauCeti.PDE.divVec (gnsFluxC D μ) x =
        -TauCeti.PDE.divVec (fun y ↦ D y (∇ μ y)) x := by
      have hfn : gnsFluxC D μ = fun y ↦ -(D y (∇ μ y)) := gnsFluxC_def D μ
      rw [hfn, divVec_neg_fun]
    rw [hneg, neg_neg]
  rw [heq, hgg, hsurf]

/-- Global entropy balance (`\eqref{entS}`):
`Ṡ = ∫_Ω ∂_t σ = -∫_{∂Ω} J_s · n + ∫_Ω ṡ^{prod}` under no-penetration boundary conditions. -/
theorem gns_global_entropy_balance {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 W ψ) (hρ : ∀ x ∈ W, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hT0 : ∀ x ∈ W, (geHamiltonianDeriv u ψ).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η W) (hζ : ContDiffOn ℝ 1 ζ W)
    (hκ : ContDiffOn ℝ 1 κ W) (hD : ContDiffOn ℝ 1 D W)
    (hbc : ∀ x ∈ frontier Ω,
      ⟪(geHamiltonianDeriv u ψ).1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    ∫ x in Ω, (gnsTotalField u η ζ κ D ψ).2.2.2 x =
      -∫ x, ⟪gnsFluxS κ T x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω +
      ∫ x in Ω, gnsEntropyProd η ζ κ D T v μ x := by
  intro v μ T
  have hψ1 : SmoothPhaseFieldOn 1 W ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ hρ hu with ⟨hv, hμ, hT, _⟩
  have hgradT_cd := contDiffOn_gradient_of_contDiffOn hW hT
  have hT1 : ContDiffOn ℝ 1 T W := hT.of_le (by norm_num)
  have hκT_cd : ContDiffOn ℝ 1 (fun y ↦ (1 / T y) • κ y (∇ T y)) W :=
    ((contDiffOn_const (c := (1 : ℝ))).div hT1 hT0).smul (hκ.clm_apply hgradT_cd)
  have hσ_cd : ContDiffOn ℝ 1 ψ.2.2.2 W := ((smoothPhaseFieldOn_iff 1 W ψ).mp hψ1).2.2.2
  let flux : Space3 → Space3 := fun y ↦ ψ.2.2.2 y • v y + gnsFluxS κ T y
  have hflux_cd : ContDiffOn ℝ 1 flux W := by
    have hJs_cd : ContDiffOn ℝ 1 (gnsFluxS κ T) W :=
      hκT_cd.neg.congr fun y _ ↦ by rw [gnsFluxS_apply, neg_smul]
    exact (hσ_cd.smul (hv.of_le (by norm_num))).add hJs_cd
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub hflux_cd
  have hsurf : ∫ x, ⟪flux x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
      ∂TauCeti.PDE.surfaceMeasure Ω =
      ∫ x, ⟪gnsFluxS κ T x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫
        ∂TauCeti.PDE.surfaceMeasure Ω :=
    surfaceIntegral_add_smul_eq hΩ hbc ψ.2.2.2 (gnsFluxS κ T)
  have hdiv_int : IntegrableOn (fun x ↦ -TauCeti.PDE.divVec flux x) Ω volume :=
    ((continuousOn_divVec_of_contDiffOn hW hflux_cd).neg.mono hsub).integrableOn_compact
      hΩ.isCompact
  have hprod_cont : ContinuousOn (gnsEntropyProd η ζ κ D T v μ) W := by
    have hDiss := continuousPhaseFieldOn_gnsDissipativeField hW hη hζ hκ hD hT hv hμ hT0
    have hc4 := ((continuousPhaseFieldOn_iff W _).mp hDiss).2.2.2
    have heq_prod : ContinuousOn (fun x ↦ (gnsDissipativeField η ζ κ D T v μ).2.2.2 x -
        TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x) W :=
      hc4.sub (continuousOn_divVec_of_contDiffOn hW hκT_cd)
    refine heq_prod.congr fun x _ ↦ ?_
    dsimp only
    rw [gnsDissipativeField_snd_snd_snd, gnsEntropyProd_apply]
    ring
  have hprod_int : IntegrableOn (gnsEntropyProd η ζ κ D T v μ) Ω volume :=
    (hprod_cont.mono hsub).integrableOn_compact hΩ.isCompact
  have heq : ∀ x ∈ Ω, (gnsTotalField u η ζ κ D ψ).2.2.2 x =
      -TauCeti.PDE.divVec flux x + gnsEntropyProd η ζ κ D T v μ x := fun x hx ↦ by
    have hU := hW.mem_nhds (hsub hx)
    have hσv : DifferentiableAt ℝ (fun y ↦ ψ.2.2.2 y • v y) x :=
      ((hσ_cd.smul (hv.of_le (by norm_num))).contDiffAt hU).differentiableAt one_ne_zero
    have hJs : DifferentiableAt ℝ (gnsFluxS κ T) x :=
      ((hκT_cd.neg.congr fun y _ ↦ by
        rw [gnsFluxS_apply, neg_smul]).contDiffAt hU).differentiableAt one_ne_zero
    have hneg : TauCeti.PDE.divVec (gnsFluxS κ T) x =
        -TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x := by
      have hfn : gnsFluxS κ T = fun y ↦ -((1 / T y) • κ y (∇ T y)) := by
        ext y; rw [gnsFluxS_apply, neg_smul]
      rw [hfn, divVec_neg_fun]
    rw [gnsTotalField_snd_snd_snd, geHamiltonianField_snd_snd_snd,
      gnsDissipativeField_snd_snd_snd, gnsEntropyProd_apply,
      TauCeti.PDE.divVec_add hσv hJs, hneg]
    ring
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet heq, integral_add hdiv_int hprod_int,
    integral_neg, hgg, hsurf]

end

end Papers.arxiv_2402_11116
