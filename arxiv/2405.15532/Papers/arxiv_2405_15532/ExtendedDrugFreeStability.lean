module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ExtendedDrugFreeAttractivity
public import Papers.arxiv_2405_15532.InstabilityCounterexamples
public import Papers.arxiv_2405_15532.ParabolicDissipation

import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global and Local `L²` Stability and Dichotomy for the Extended Drug-Free Equilibrium

This module formalizes Section 7.2.1 of `arXiv:2405.15532v1` for the extended 6-compartment
`(S, C, U_c, H, U_h, R)` cocaine-heroin reaction-diffusion system under standard Lean axioms:
Lyapunov stability, local asymptotic stability, global asymptotic stability in `(L²(𝒰))^6` of
`extDrugFreeEquilibrium` when `extBasicReproductionNumber r < 1`, and the complete stability vs.
instability dichotomy across `extBasicReproductionNumber r < 1` and
`1 < extBasicReproductionNumber r`.

## Main declarations

- `Papers.arxiv_2405_15532.isLyapunovStableL2_extDrugFree_of_lt_one`: nonlinear `(L²(𝒰))^6`
  Lyapunov stability of `extDrugFreeEquilibrium r` with respect to `(L²(𝒰))^6` perturbations of
  non-negative `(H²(𝒰))^6` initial data when `extBasicReproductionNumber r < 1`.
- `Papers.arxiv_2405_15532.isLocallyAsymptoticallyStableL2_extDrugFree_of_lt_one`: local
  asymptotic stability in `(L²(𝒰))^6` when `extBasicReproductionNumber r < 1`.
- `Papers.arxiv_2405_15532.isGloballyAsymptoticallyStableL2_extDrugFree_of_lt_one`: global
  asymptotic stability in `(L²(𝒰))^6` over all non-negative `(H²(𝒰))^6` initial data when
  `extBasicReproductionNumber r < 1`.
- `Papers.arxiv_2405_15532.ext_drugFree_stability_theorem`: Section 7.2.1 dichotomy on smooth
  connected planar domains (`extBasicReproductionNumber r < 1 → IsGloballyAsymptoticallyStableL2`
  and
  `1 < extBasicReproductionNumber r → ¬ IsLyapunovStableL2 ∧ ¬ IsGloballyAsymptoticallyStableL2`).

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 7.2.1 (Section 7, Eq. (17)).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma extdf_w1p_val_sub_const_ae {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : W1p volume 𝒰 2) (c : ℝ) :
    (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ W1p.value w x - c := by
  filter_upwards [W1p.value_sub_ae w (W1p.const c),
    Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c] with x hx hc
  rw [hx, Pi.sub_apply, W1p.value_const, hc, Function.const_apply]

private noncomputable def extDFDeltaC (r : ExtEpidemicRates) : ℝ :=
  let A₁ := r.η₂ + r.σ + r.γ₁ + r.μ₁
  let A₂ := r.μ₂ + r.η₅ + r.γ₃
  (A₁ * A₂ - r.μ₁ * r.μ₂) / A₂ * (1 - extBasicReproductionNumber r)

private noncomputable def extDFTheta2 (r : ExtEpidemicRates) : ℝ :=
  let A₂ := r.μ₂ + r.η₅ + r.γ₃
  (r.μ₁ * r.μ₂ / A₂) / (r.μ₁ * r.μ₂ / A₂ + extDFDeltaC r / 2)

private noncomputable def extDFSWeight (r : ExtEpidemicRates) : ℝ :=
  r.η₁ * (extDFDeltaC r / 4) / (r.β * (r.Λ / r.η₁)) ^ 2

private noncomputable def extDFHWeight (r : ExtEpidemicRates) : ℝ :=
  (extDFDeltaC r / 4) / (r.σ ^ 2 / (r.η₃ + r.γ₂) + 1)

private noncomputable def extDFWeights (r : ExtEpidemicRates) : Fin 5 → ℝ
  | 0 => extDFSWeight r
  | 1 => 1
  | 2 => r.μ₂ / r.μ₁
  | 3 => extDFHWeight r
  | 4 => extDFHWeight r * (r.κ₂ / r.κ₁)

private noncomputable def extDFCMin (r : ExtEpidemicRates) : ℝ :=
  min (extDFWeights r 0) (min 1 (min (extDFWeights r 2)
    (min (extDFWeights r 3) (extDFWeights r 4))))

private noncomputable def extDFCMax (r : ExtEpidemicRates) : ℝ :=
  max (extDFWeights r 0) (max 1 (max (extDFWeights r 2)
    (max (extDFWeights r 3) (extDFWeights r 4))))

private noncomputable def extDFAlphaDiss (r : ExtEpidemicRates) : ℝ :=
  let A₂ := r.μ₂ + r.η₅ + r.γ₃
  min (extDFSWeight r * r.η₁) (min (extDFDeltaC r / 2)
    (min (2 * (1 - extDFTheta2 r) * (r.μ₂ / r.μ₁) * A₂)
      (min (extDFHWeight r * (r.η₃ + r.γ₂))
        (2 * extDFHWeight r * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁)))))

private noncomputable def extDFGammaDiss (r : ExtEpidemicRates) : ℝ :=
  min (extDFAlphaDiss r) (2 * r.d * extDFCMin r)

private noncomputable def extDFTrapB (r : ExtEpidemicRates) (C_tri : ℝ) : ℝ :=
  extDFCMin r * (extDFGammaDiss r / (2 * (2 * r.β * C_tri + 1))) ^ 2

private noncomputable def extDFKDiss (r : ExtEpidemicRates) : ℝ :=
  extDFGammaDiss r / (2 * extDFCMax r)

private noncomputable def extDFV {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : ExtEpidemicRates) (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) : ℝ :=
  ∑ i : Fin 5, extDFWeights r i *
    ‖W1p.value (u i.castSucc t - W1p.const (extDrugFreeEquilibrium r i.castSucc))‖ ^ 2

private lemma extdf_constants_pos (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1) :
    0 < extDFDeltaC r ∧ 0 < extDFTheta2 r ∧ extDFTheta2 r < 1 ∧ 0 < extDFSWeight r ∧
      0 < extDFHWeight r ∧ (∀ i : Fin 5, 0 < extDFWeights r i) ∧
      0 < extDFCMin r ∧ 0 < extDFCMax r ∧ 0 < extDFAlphaDiss r ∧ 0 < extDFGammaDiss r := by
  have hη₁ := r.η₁_pos; have hη₂ := r.η₂_pos; have hη₃ := r.η₃_pos
  have hη₅ := r.η₅_pos; have hη₆ := r.η₆_pos
  have hγ₁ := r.γ₁_pos; have hγ₂ := r.γ₂_pos; have hγ₃ := r.γ₃_pos; have hγ₄ := r.γ₄_pos
  have hβ := r.β_pos; have hΛ := r.Λ_pos; have hσ := r.σ_pos
  have hμ₁ := r.μ₁_pos; have hμ₂ := r.μ₂_pos; have hκ₁ := r.κ₁_pos; have hκ₂ := r.κ₂_pos
  have hd := r.d_pos
  have hdet := extCocaineDet_pos r
  have h1R0 : 0 < 1 - extBasicReproductionNumber r := sub_pos.mpr hR0
  have hΔ : 0 < extDFDeltaC r := by rw [extDFDeltaC]; positivity
  have hθ0 : 0 < extDFTheta2 r := by rw [extDFTheta2]; positivity
  have hθ1 : extDFTheta2 r < 1 := by
    rw [extDFTheta2, div_lt_one (by positivity)]; linarith
  have hwS : 0 < extDFSWeight r := by rw [extDFSWeight]; positivity
  have hwH : 0 < extDFHWeight r := by rw [extDFHWeight]; positivity
  have hw : ∀ i : Fin 5, 0 < extDFWeights r i := fun i ↦ by
    fin_cases i
    · exact hwS
    · exact zero_lt_one
    · exact div_pos hμ₂ hμ₁
    · exact hwH
    · exact mul_pos hwH (div_pos hκ₂ hκ₁)
  have hcmin : 0 < extDFCMin r := by
    rw [extDFCMin]
    exact lt_min (hw 0) (lt_min zero_lt_one (lt_min (hw 2) (lt_min (hw 3) (hw 4))))
  have hcmax : 0 < extDFCMax r := by
    rw [extDFCMax]
    exact lt_of_lt_of_le (hw 0) (le_max_left _ _)
  have h1θ : 0 < 1 - extDFTheta2 r := sub_pos.mpr hθ1
  have hαd : 0 < extDFAlphaDiss r := by rw [extDFAlphaDiss]; positivity
  have hγ : 0 < extDFGammaDiss r := by rw [extDFGammaDiss]; positivity
  exact ⟨hΔ, hθ0, hθ1, hwS, hwH, hw, hcmin, hcmax, hαd, hγ⟩

private lemma extdf_cmin_cmax_ineq (r : ExtEpidemicRates) (Z : Fin 5 → ℝ) :
    extDFCMin r * (∑ i : Fin 5, Z i ^ 2) ≤ (∑ i : Fin 5, extDFWeights r i * Z i ^ 2) ∧
      (∑ i : Fin 5, extDFWeights r i * Z i ^ 2) ≤ extDFCMax r * (∑ i : Fin 5, Z i ^ 2) := by
  have h01 : extDFWeights r 1 = 1 := rfl
  have hmin : ∀ i : Fin 5, extDFCMin r ≤ extDFWeights r i := fun i ↦ by
    rw [extDFCMin]; fin_cases i <;> simp [h01, min_le_iff]
  have hmax : ∀ i : Fin 5, extDFWeights r i ≤ extDFCMax r := fun i ↦ by
    rw [extDFCMax]; fin_cases i <;> simp [h01, le_max_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)

private lemma extdf_pointwise_reaction_ineq (r : ExtEpidemicRates)
    (hR0 : extBasicReproductionNumber r < 1) (y : Fin 6 → ℝ) (hy1 : 0 ≤ y 1) :
    let z : Fin 5 → ℝ := fun i ↦ y i.castSucc - extDrugFreeEquilibrium r i.castSucc
    ∑ i : Fin 5, 2 * extDFWeights r i * z i * extSchrReaction r y i.castSucc ≤
      -extDFAlphaDiss r * (∑ i : Fin 5, z i ^ 2) + 2 * r.β * z 0 * z 1 * z 1 := by
  intro z
  obtain ⟨hΔ, hθ0, hθ1, hwS, hwH, _, _, _, hαd, _⟩ := extdf_constants_pos r hR0
  have hη₁ := r.η₁_pos; have hη₃ := r.η₃_pos; have hη₅ := r.η₅_pos; have hη₆ := r.η₆_pos
  have hγ₂ := r.γ₂_pos; have hγ₃ := r.γ₃_pos; have hγ₄ := r.γ₄_pos
  have hβ := r.β_pos; have hΛ := r.Λ_pos; have hσ := r.σ_pos
  have hμ₁ := r.μ₁_pos; have hμ₂ := r.μ₂_pos; have hκ₁ := r.κ₁_pos; have hκ₂ := r.κ₂_pos
  set s := z 0; set c := z 1; set uc := z 2; set h := z 3; set uh := z 4
  have hs_eq : y 0 = r.Λ / r.η₁ + s := by
    dsimp only [s, z]; rw [Fin.castSucc_zero, extDrugFreeEquilibrium_zero]; ring
  have hc_eq : y 1 = c := by
    dsimp only [c, z]; rw [Fin.castSucc_one, extDrugFreeEquilibrium_one, sub_zero]
  have huc_eq : y 2 = uc := by
    dsimp only [uc, z]
    rw [show (2 : Fin 5).castSucc = 2 from rfl, extDrugFreeEquilibrium_two, sub_zero]
  have hh_eq : y 3 = h := by
    dsimp only [h, z]
    rw [show (3 : Fin 5).castSucc = 3 from rfl, extDrugFreeEquilibrium_three, sub_zero]
  have huh_eq : y 4 = uh := by
    dsimp only [uh, z]
    rw [show (4 : Fin 5).castSucc = 4 from rfl, extDrugFreeEquilibrium_four, sub_zero]
  let A₁ := r.η₂ + r.σ + r.γ₁ + r.μ₁
  let A₂ := r.μ₂ + r.η₅ + r.γ₃
  let bS := r.β * (r.Λ / r.η₁)
  let θ₂ := extDFTheta2 r
  have hA₂ : 0 < A₂ := by dsimp only [A₂]; positivity
  have hΔ_eq : A₁ - r.μ₁ * r.μ₂ / A₂ - bS = extDFDeltaC r := by
    rw [extDFDeltaC, extBasicReproductionNumber_def]
    dsimp only [A₁, A₂, bS]
    have hdet := extCocaineDet_pos r
    field_simp [hη₁.ne', hA₂.ne', hdet.ne']
  have hθ₂_inv : r.μ₁ * r.μ₂ / (θ₂ * A₂) = r.μ₁ * r.μ₂ / A₂ + extDFDeltaC r / 2 := by
    dsimp only [θ₂]; rw [extDFTheta2]
    have hpos : 0 < r.μ₁ * r.μ₂ / A₂ + extDFDeltaC r / 2 := by positivity
    field_simp [hμ₁.ne', hμ₂.ne', hA₂.ne', hpos.ne']; dsimp only [A₂]; ring
  have hwS_sq : extDFSWeight r * bS ^ 2 / r.η₁ = extDFDeltaC r / 4 := by
    rw [extDFSWeight]; dsimp only [bS]
    have hbS_ne : (r.β * (r.Λ / r.η₁)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    field_simp [hη₁.ne', hbS_ne]
  have hwH_bd : extDFHWeight r * (r.σ ^ 2 / (r.η₃ + r.γ₂)) ≤ extDFDeltaC r / 4 := by
    have heq : extDFHWeight r * (r.σ ^ 2 / (r.η₃ + r.γ₂) + 1) = extDFDeltaC r / 4 := by
      rw [extDFHWeight]; exact div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left
      (by linarith : r.σ ^ 2 / (r.η₃ + r.γ₂) ≤ r.σ ^ 2 / (r.η₃ + r.γ₂) + 1) hwH.le]
  have hid_C : 2 * extDFWeights r 0 * s * extSchrReaction r y 0 +
      2 * extDFWeights r 1 * c * extSchrReaction r y 1 +
      2 * extDFWeights r 2 * uc * extSchrReaction r y 2 =
      -(extDFSWeight r * r.η₁) * s ^ 2 - (3 / 4 * extDFDeltaC r) * c ^ 2 -
        2 * (1 - θ₂) * (r.μ₂ / r.μ₁) * A₂ * uc ^ 2 -
        extDFSWeight r * r.η₁ * (s + (bS / r.η₁) * c) ^ 2 -
        (2 * r.μ₂ / (r.μ₁ * θ₂ * A₂)) * (r.μ₁ * c - θ₂ * A₂ * uc) ^ 2 -
        2 * extDFSWeight r * r.β * s ^ 2 * c + 2 * r.β * s * c * c := by
    rw [extSchrReaction_zero, extSchrReaction_one, extSchrReaction_two, hs_eq, hc_eq, huc_eq]
    have h0' : extDFWeights r 0 = extDFSWeight r := rfl
    have h1' : extDFWeights r 1 = 1 := rfl
    have h2' : extDFWeights r 2 = r.μ₂ / r.μ₁ := rfl
    rw [h0', h1', h2']
    have hA₁_eq : A₁ = extDFDeltaC r + r.μ₁ * r.μ₂ / A₂ + bS := by linarith [hΔ_eq]
    have hS0 : r.Λ - r.β * (r.Λ / r.η₁ + s) * c - r.η₁ * (r.Λ / r.η₁ + s) =
        -r.η₁ * s - bS * c - r.β * s * c := by
      dsimp only [bS]; field_simp [hη₁.ne']; ring
    have hC1 : r.β * (r.Λ / r.η₁ + s) * c + r.μ₂ * uc - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * c =
        bS * c + r.μ₂ * uc - A₁ * c + r.β * s * c := by
      dsimp only [bS, A₁]; ring
    have hU2 : 2 * (r.μ₂ / r.μ₁) * uc * (r.μ₁ * c - (r.η₅ + r.γ₃ + r.μ₂) * uc) =
        2 * r.μ₂ * c * uc - 2 * (r.μ₂ / r.μ₁) * A₂ * uc ^ 2 := by
      dsimp only [A₂]; field_simp [hμ₁.ne']; ring
    rw [hS0, hC1, hA₁_eq, hU2]
    have hq_s : -(extDFSWeight r * r.η₁) * s ^ 2 -
        extDFSWeight r * r.η₁ * (s + (bS / r.η₁) * c) ^ 2 =
        -2 * extDFSWeight r * r.η₁ * s ^ 2 - 2 * extDFSWeight r * bS * s * c -
          (extDFDeltaC r / 4) * c ^ 2 := by
      have hh : extDFSWeight r * r.η₁ * (s + (bS / r.η₁) * c) ^ 2 =
          extDFSWeight r * r.η₁ * s ^ 2 + 2 * extDFSWeight r * bS * s * c +
            (extDFSWeight r * bS ^ 2 / r.η₁) * c ^ 2 := by
        field_simp [hη₁.ne']; ring
      rw [hh, hwS_sq]; ring
    have hq_u : -2 * (1 - θ₂) * (r.μ₂ / r.μ₁) * A₂ * uc ^ 2 -
        (2 * r.μ₂ / (r.μ₁ * θ₂ * A₂)) * (r.μ₁ * c - θ₂ * A₂ * uc) ^ 2 =
        -2 * (r.μ₁ * r.μ₂ / A₂ + extDFDeltaC r / 2) * c ^ 2 + 4 * r.μ₂ * c * uc -
          2 * (r.μ₂ / r.μ₁) * A₂ * uc ^ 2 := by
      have hh : (2 * r.μ₂ / (r.μ₁ * θ₂ * A₂)) * (r.μ₁ * c - θ₂ * A₂ * uc) ^ 2 =
          2 * (r.μ₁ * r.μ₂ / (θ₂ * A₂)) * c ^ 2 - 4 * r.μ₂ * c * uc +
            2 * θ₂ * (r.μ₂ / r.μ₁) * A₂ * uc ^ 2 := by
        have hθ0' : θ₂ ≠ 0 := hθ0.ne'
        field_simp [hμ₁.ne', hθ0', hA₂.ne']; ring
      rw [hh, hθ₂_inv]; ring
    linear_combination -hq_s - hq_u
  have hid_H : 2 * extDFWeights r 3 * h * extSchrReaction r y 3 +
      2 * extDFWeights r 4 * uh * extSchrReaction r y 4 =
      -(extDFHWeight r * (r.η₃ + r.γ₂)) * h ^ 2 -
        (2 * extDFHWeight r * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁)) * uh ^ 2 -
        2 * extDFHWeight r * r.κ₁ * (h - (r.κ₂ / r.κ₁) * uh) ^ 2 -
        extDFHWeight r * ((r.η₃ + r.γ₂) * h - r.σ * c) ^ 2 / (r.η₃ + r.γ₂) +
        extDFHWeight r * (r.σ ^ 2 / (r.η₃ + r.γ₂)) * c ^ 2 := by
    rw [extSchrReaction_three, extSchrReaction_four, hc_eq, hh_eq, huh_eq]
    have h3' : extDFWeights r 3 = extDFHWeight r := rfl
    have h4' : extDFWeights r 4 = extDFHWeight r * (r.κ₂ / r.κ₁) := rfl
    rw [h3', h4']
    field_simp [hκ₁.ne', (by positivity : r.η₃ + r.γ₂ ≠ 0)]; ring
  have hC_le : 2 * extDFWeights r 0 * s * extSchrReaction r y 0 +
      2 * extDFWeights r 1 * c * extSchrReaction r y 1 +
      2 * extDFWeights r 2 * uc * extSchrReaction r y 2 ≤
      -(extDFSWeight r * r.η₁) * s ^ 2 - (3 / 4 * extDFDeltaC r) * c ^ 2 -
        2 * (1 - θ₂) * (r.μ₂ / r.μ₁) * A₂ * uc ^ 2 + 2 * r.β * s * c * c := by
    have hq1 : 0 ≤ extDFSWeight r * r.η₁ * (s + (bS / r.η₁) * c) ^ 2 := by positivity
    have hq2 : 0 ≤ (2 * r.μ₂ / (r.μ₁ * θ₂ * A₂)) * (r.μ₁ * c - θ₂ * A₂ * uc) ^ 2 := by positivity
    have hq3 : 0 ≤ 2 * extDFSWeight r * r.β * s ^ 2 * c := by
      have : 0 ≤ c := by rwa [← hc_eq]
      positivity
    linarith [hid_C]
  have hH_le : 2 * extDFWeights r 3 * h * extSchrReaction r y 3 +
      2 * extDFWeights r 4 * uh * extSchrReaction r y 4 ≤
      -(extDFHWeight r * (r.η₃ + r.γ₂)) * h ^ 2 -
        (2 * extDFHWeight r * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁)) * uh ^ 2 +
        (extDFDeltaC r / 4) * c ^ 2 := by
    have hq4 : 0 ≤ 2 * extDFHWeight r * r.κ₁ * (h - (r.κ₂ / r.κ₁) * uh) ^ 2 := by positivity
    have hq5 : 0 ≤ extDFHWeight r * ((r.η₃ + r.γ₂) * h - r.σ * c) ^ 2 / (r.η₃ + r.γ₂) := by
      positivity
    have hq6 := mul_le_mul_of_nonneg_right hwH_bd (sq_nonneg c)
    linarith [hid_H]
  have hα : extDFAlphaDiss r ≤ extDFSWeight r * r.η₁ ∧
      extDFAlphaDiss r ≤ extDFDeltaC r / 2 ∧
      extDFAlphaDiss r ≤ 2 * (1 - θ₂) * (r.μ₂ / r.μ₁) * A₂ ∧
      extDFAlphaDiss r ≤ extDFHWeight r * (r.η₃ + r.γ₂) ∧
      extDFAlphaDiss r ≤ 2 * extDFHWeight r * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) := by
    rw [extDFAlphaDiss]
    refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  have h0_d := mul_le_mul_of_nonneg_right hα.1 (sq_nonneg s)
  have h1_d := mul_le_mul_of_nonneg_right hα.2.1 (sq_nonneg c)
  have h2_d := mul_le_mul_of_nonneg_right hα.2.2.1 (sq_nonneg uc)
  have h3_d := mul_le_mul_of_nonneg_right hα.2.2.2.1 (sq_nonneg h)
  have h4_d := mul_le_mul_of_nonneg_right hα.2.2.2.2 (sq_nonneg uh)
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [Fin.castSucc_zero, Fin.castSucc_one,
    show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
    show (4 : Fin 5).castSucc = 4 from rfl]
  change 2 * extDFWeights r 0 * s * extSchrReaction r y 0 +
      2 * extDFWeights r 1 * c * extSchrReaction r y 1 +
      2 * extDFWeights r 2 * uc * extSchrReaction r y 2 +
      2 * extDFWeights r 3 * h * extSchrReaction r y 3 +
      2 * extDFWeights r 4 * uh * extSchrReaction r y 4 ≤
    -extDFAlphaDiss r * (s ^ 2 + c ^ 2 + uc ^ 2 + h ^ 2 + uh ^ 2) + 2 * r.β * s * c * c
  linarith [hC_le, hH_le, h0_d, h1_d, h2_d, h3_d, h4_d]

private lemma extdf_reactForm_pointwise_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1)
    {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    (u_val : Fin 6 → W1p volume 𝒰 2) (hf : Fin 5 → SpatialL2 𝒰)
    (hnn1 : 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (W1p.value (u_val 1) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hF : ∀ i : Fin 5, (hf i : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ extSchrReaction r (fun j ↦ W1p.value (u_val j) x) i.castSucc)
    (hV_le : extDFCMin r * (∑ i : Fin 5,
      ‖W1p.value (u_val i.castSucc - W1p.const (extDrugFreeEquilibrium r i.castSucc))‖ ^ 2) ≤
      extDFTrapB r C_tri) :
    let w : Fin 5 → W1p volume 𝒰 2 :=
      fun i ↦ u_val i.castSucc - W1p.const (extDrugFreeEquilibrium r i.castSucc)
    ∑ i : Fin 5, 2 * extDFWeights r i * ⟪hf i, W1p.value (w i)⟫_ℝ ≤
      -extDFAlphaDiss r * (∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) +
        (extDFGammaDiss r / 2) *
          ((∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) + ∑ i : Fin 5, ‖W1p.gradient (w i)‖ ^ 2) := by
  intro w
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨_, _, _, _, _, _, hcmin, _, _, hγ⟩ := extdf_constants_pos r hR0
  have hinner : ∀ (f v : SpatialL2 𝒰), ⟪f, v⟫_ℝ = ∫ x in ↑𝒰, f x * v x := fun f v ↦
    (L2.inner_def f v).trans (integral_congr_ae (.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm]))
  have hint : ∀ (f v : SpatialL2 𝒰), Integrable (fun x ↦ f x * v x) μ :=
    fun f v ↦ (Lp.memLp f).integrable_mul (Lp.memLp v)
  have hi_prod (i : Fin 5) :
      Integrable (fun x ↦ 2 * extDFWeights r i * (hf i x * W1p.value (w i) x)) μ :=
    (hint (hf i) (W1p.value (w i))).const_mul _
  have hsum_eq : ∑ i : Fin 5, 2 * extDFWeights r i * ⟪hf i, W1p.value (w i)⟫_ℝ =
      ∫ x in ↑𝒰, ∑ i : Fin 5, 2 * extDFWeights r i * W1p.value (w i) x *
        extSchrReaction r (fun j ↦ W1p.value (u_val j) x) i.castSucc := by
    have hsplit : ∫ x in ↑𝒰, ∑ i : Fin 5,
        2 * extDFWeights r i * (hf i x * W1p.value (w i) x) =
        ∑ i : Fin 5, 2 * extDFWeights r i * ⟪hf i, W1p.value (w i)⟫_ℝ := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hi_prod i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]; dsimp only [μ]; rw [hinner]
    rw [← hsplit]
    exact integral_congr_ae ((hF 0).and ((hF 1).and ((hF 2).and ((hF 3).and (hF 4)))) |>.mono
      fun x ⟨h0, h1, h2, h3, h4⟩ ↦ by
        simp only [Fin.sum_univ_five, Fin.castSucc_zero, Fin.castSucc_one,
          show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
          show (4 : Fin 5).castSucc = 4 from rfl] at h0 h1 h2 h3 h4 ⊢
        rw [h0, h1, h2, h3, h4]; ring)
  have hnl_ae :
      (fun x ↦ ∑ i : Fin 5, 2 * extDFWeights r i * W1p.value (w i) x *
          extSchrReaction r (fun j ↦ W1p.value (u_val j) x) i.castSucc) ≤ᵐ[μ]
      fun x ↦ -extDFAlphaDiss r * (∑ i : Fin 5, W1p.value (w i) x ^ 2) +
        2 * r.β * (W1p.value (w 0) x * W1p.value (w 1) x * W1p.value (w 1) x) := by
    have hw_ae (i : Fin 5) :=
      extdf_w1p_val_sub_const_ae (u_val i.castSucc) (extDrugFreeEquilibrium r i.castSucc)
    filter_upwards [hw_ae 0, hw_ae 1, hw_ae 2, hw_ae 3, hw_ae 4, hnn1] with
      x hw0 hw1 hw2 hw3 hw4 hx1
    have hpt := extdf_pointwise_reaction_ineq r hR0 (fun j ↦ W1p.value (u_val j) x) hx1
    have hwx (i : Fin 5) : W1p.value (w i) x =
        W1p.value (u_val i.castSucc) x - extDrugFreeEquilibrium r i.castSucc :=
      match i with | 0 => hw0 | 1 => hw1 | 2 => hw2 | 3 => hw3 | 4 => hw4
    dsimp only at hpt
    simp_rw [← hwx] at hpt
    exact hpt.trans_eq (by ring)
  obtain ⟨habs_int, htri_bd⟩ := hTri (W1p.value (w 0)) (w 1) (w 1)
  have hβ := r.β_pos
  have hprod_int : Integrable
      (fun x ↦ W1p.value (w 0) x * W1p.value (w 1) x * W1p.value (w 1) x) μ :=
    (habs_int.mono' (((Lp.memLp (W1p.value (w 0))).aestronglyMeasurable.mul
      (Lp.memLp (W1p.value (w 1))).aestronglyMeasurable).mul
      (Lp.memLp (W1p.value (w 1))).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, le_refl])).congr
      (.of_forall fun x ↦ by simp only [Pi.mul_apply])
  have hcub_int : Integrable
      (fun x ↦ 2 * r.β * (W1p.value (w 0) x * W1p.value (w 1) x * W1p.value (w 1) x)) μ :=
    hprod_int.const_mul (2 * r.β)
  have hquad_int : Integrable
      (fun x ↦ -extDFAlphaDiss r * ∑ i : Fin 5, W1p.value (w i) x ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (Lp.memLp _).integrable_sq).const_mul _
  have hreact_int : Integrable
      (fun x ↦ ∑ i : Fin 5, 2 * extDFWeights r i * W1p.value (w i) x *
        extSchrReaction r (fun j ↦ W1p.value (u_val j) x) i.castSucc) μ := by
    have hsi := integrable_finsetSum Finset.univ fun i _ ↦ hi_prod i
    exact hsi.congr ((hF 0).and ((hF 1).and ((hF 2).and ((hF 3).and (hF 4)))) |>.mono
      fun x ⟨h0, h1, h2, h3, h4⟩ ↦ by
        simp only [Fin.sum_univ_five, Fin.castSucc_zero, Fin.castSucc_one,
          show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
          show (4 : Fin 5).castSucc = 4 from rfl] at h0 h1 h2 h3 h4 ⊢
        rw [h0, h1, h2, h3, h4]; ring)
  have hint_le : ∑ i : Fin 5, 2 * extDFWeights r i * ⟪hf i, W1p.value (w i)⟫_ℝ ≤
      -extDFAlphaDiss r * (∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) +
        2 * r.β * C_tri * ‖W1p.value (w 0)‖ * ‖w 1‖ ^ 2 := by
    rw [hsum_eq]
    refine (integral_mono_ae hreact_int (hquad_int.add hcub_int) hnl_ae).trans ?_
    simp_rw [Pi.add_apply]
    rw [integral_add hquad_int hcub_int, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp _).integrable_sq]
    have hsq_eq : ∑ i : Fin 5, ∫ x in ↑𝒰, W1p.value (w i) x ^ 2 =
        ∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ W1p.integral_value_sq_eq_norm_value_sq (w i)
    rw [hsq_eq]
    have hcub_step : ∫ x in ↑𝒰, 2 * r.β *
        (W1p.value (w 0) x * W1p.value (w 1) x * W1p.value (w 1) x) ≤
        2 * r.β * C_tri * ‖W1p.value (w 0)‖ * ‖w 1‖ ^ 2 := by
      rw [integral_const_mul]
      calc 2 * r.β * ∫ x in ↑𝒰, W1p.value (w 0) x * W1p.value (w 1) x * W1p.value (w 1) x
          ≤ 2 * r.β * ∫ x in ↑𝒰, |W1p.value (w 0) x * W1p.value (w 1) x * W1p.value (w 1) x| :=
            mul_le_mul_of_nonneg_left
              (integral_mono hprod_int habs_int fun _ ↦ le_abs_self _)
              (by positivity)
        _ ≤ 2 * r.β * (C_tri * ‖W1p.value (w 0)‖ * ‖w 1‖ * ‖w 1‖) :=
            mul_le_mul_of_nonneg_left htri_bd (by positivity)
        _ = 2 * r.β * C_tri * ‖W1p.value (w 0)‖ * ‖w 1‖ ^ 2 := by ring
    linarith
  have hnorm0_sq : ‖W1p.value (w 0)‖ ^ 2 ≤ extDFTrapB r C_tri / extDFCMin r := by
    have hdiv := (le_div_iff₀' hcmin).mpr hV_le
    exact (Finset.single_le_sum (f := fun i : Fin 5 ↦ ‖W1p.value (w i)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)).trans hdiv
  have hnorm0_le : ‖W1p.value (w 0)‖ ≤ extDFGammaDiss r / (2 * (2 * r.β * C_tri + 1)) := by
    have hsq_eq : extDFTrapB r C_tri / extDFCMin r =
        (extDFGammaDiss r / (2 * (2 * r.β * C_tri + 1))) ^ 2 := by
      rw [extDFTrapB]; field_simp [hcmin.ne']
    rw [hsq_eq] at hnorm0_sq
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hnorm0_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hsmall : 2 * r.β * C_tri * ‖W1p.value (w 0)‖ ≤ extDFGammaDiss r / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm0_le (by positivity : 0 ≤ 2 * r.β * C_tri)
    have hle1 : (2 * r.β * C_tri) / (2 * r.β * C_tri + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc 2 * r.β * C_tri * ‖W1p.value (w 0)‖
        ≤ 2 * r.β * C_tri * (extDFGammaDiss r / (2 * (2 * r.β * C_tri + 1))) := hmul
      _ = ((2 * r.β * C_tri) / (2 * r.β * C_tri + 1)) * (extDFGammaDiss r / 2) := by
        field_simp [(by positivity : 2 * r.β * C_tri + 1 ≠ 0)]
      _ ≤ 1 * (extDFGammaDiss r / 2) :=
        mul_le_mul_of_nonneg_right hle1 (div_nonneg hγ.le zero_le_two)
      _ = extDFGammaDiss r / 2 := one_mul _
  have hcub_le : 2 * r.β * C_tri * ‖W1p.value (w 0)‖ * ‖w 1‖ ^ 2 ≤
      (extDFGammaDiss r / 2) * ((∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) +
        ∑ i : Fin 5, ‖W1p.gradient (w i)‖ ^ 2) := by
    have h1 : ‖w 1‖ ^ 2 ≤ ∑ i : Fin 5, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 5 ↦ ‖w i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ 1)
    have hH1 : ∑ i : Fin 5, ‖w i‖ ^ 2 = (∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) +
        ∑ i : Fin 5, ‖W1p.gradient (w i)‖ ^ 2 := by
      simp_rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Finset.sum_add_distrib]
    rw [← hH1]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsmall (by positivity))
  linarith

private lemma extdf_energy_dissipation
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1)
    {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (hnn : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    (∀ t : ℝ, 0 ≤ t →
      extDFCMin r * (∑ i : Fin 5,
        ‖W1p.value (u i.castSucc t - W1p.const (extDrugFreeEquilibrium r i.castSucc))‖ ^ 2) ≤
        extDFV r u t ∧
      extDFV r u t ≤ extDFCMax r * (∑ i : Fin 5,
        ‖W1p.value (u i.castSucc t - W1p.const (extDrugFreeEquilibrium r i.castSucc))‖ ^ 2)) ∧
    ContinuousOn (extDFV r u) (Ici 0) ∧
    (∀ T : ℝ, 0 < T → (∀ τ ∈ Icc 0 T, extDFV r u τ ≤ extDFTrapB r C_tri) →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        extDFV r u t - extDFV r u s ≤ -(extDFKDiss r) * ∫ τ in s..t, extDFV r u τ) := by
  obtain ⟨_, _, _, _, _, _, hcmin, hcmax, _, hγ⟩ := extdf_constants_pos r hR0
  have hk_diss : 0 < extDFKDiss r := div_pos hγ (by positivity)
  let w : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (extDrugFreeEquilibrium r i)
  have hV_bounds : ∀ t : ℝ, 0 ≤ t →
      extDFCMin r * (∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2) ≤ extDFV r u t ∧
      extDFV r u t ≤ extDFCMax r * (∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2) :=
    fun t _ ↦ extdf_cmin_cmax_ineq r (fun i ↦ ‖W1p.value (w i.castSucc t)‖)
  have hV_cont : ContinuousOn (extDFV r u) (Ici 0) := by
    refine continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun ⟨t₀, ht₀⟩ ↦ ?_)
    let b : ℝ := t₀ + 1
    have hb : 0 < b := by linarith [mem_Ici.mp ht₀]
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
    obtain ⟨_, _, _, hsol, _, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hs
    have hc_val : ∀ i : Fin 6, ContinuousOn (fun t ↦ W1p.value (w i t)) (Icc 0 b) := fun i ↦
      ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
        ((isLinearNeumannParabolicSolution_iff.mp (hsol i)).1.sub continuousOn_const)).congr
          fun s _ ↦ (W1p.valueL_apply (w i s)).symm
    have hc_V : ContinuousOn (extDFV r u) (Icc 0 b) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_const.mul ((hc_val i.castSucc).norm.pow 2)
    have hnhds : Icc (0 : ℝ) b ∈ 𝓝[Ici 0] t₀ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact ⟨mem_Ici.mp hy2, hy1.le⟩
    exact (continuousWithinAt_iff_continuousAt_domRestrict _ ht₀).mp
      ((hc_V.continuousWithinAt ⟨mem_Ici.mp ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds)
  refine ⟨hV_bounds, hV_cont, ?_⟩
  intro T _ hV_le s t hs hst _
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let T_rem : ℝ := t - s
  have hT_rem : 0 < T_rem := sub_pos.mpr hst_lt
  obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (extSchrReaction r) hu hs hT_rem
      (extDrugFreeEquilibrium r)
  have hs_add : s + T_rem = t := by dsimp only [T_rem]; ring
  have hw_cont : ∀ i : Fin 6, ContinuousOn (fun τ ↦ w i (s + τ)) (Icc 0 T_rem) := fun i ↦
    (isLinearNeumannParabolicSolution_iff.mp (hsol_shift i)).1
  have hw_val_cont : ∀ i : Fin 6,
      ContinuousOn (fun τ ↦ W1p.value (w i (s + τ))) (Icc 0 T_rem) := fun i ↦
    ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      (hw_cont i)).congr fun τ _ ↦ (W1p.valueL_apply (w i (s + τ))).symm
  have hw_grad_cont : ∀ i : Fin 6,
      ContinuousOn (fun τ ↦ W1p.gradient (w i (s + τ))) (Icc 0 T_rem) := fun i ↦
    ((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      (hw_cont i)).congr fun τ _ ↦ (W1p.gradientL_apply (w i (s + τ))).symm
  have hgi : ∀ i : Fin 6, IntervalIntegrable
      (fun τ ↦ ‖W1p.gradient (w i (s + τ))‖ ^ 2) volume 0 T_rem := fun i ↦
    ((hw_grad_cont i).norm.pow 2).intervalIntegrable_of_Icc hT_rem.le
  have hfi : ∀ i : Fin 6, IntervalIntegrable
      (fun τ ↦ ⟪h_f i τ, W1p.value (w i (s + τ))⟫_ℝ) volume 0 T_rem := fun i ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mpr
      ((hh_mem i).integrable_inner ((hw_val_cont i).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2))
  let gradForm : ℝ → ℝ := fun τ ↦
    ∑ i : Fin 5, extDFWeights r i * ‖W1p.gradient (w i.castSucc (s + τ))‖ ^ 2
  let reactForm : ℝ → ℝ := fun τ ↦
    ∑ i : Fin 5, 2 * extDFWeights r i * ⟪h_f i.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ
  have hgradForm_int : IntervalIntegrable gradForm volume 0 T_rem := by
    dsimp only [gradForm]
    simp_rw [Fin.sum_univ_five, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
      show (4 : Fin 5).castSucc = 4 from rfl]
    exact (((((hgi 0).const_mul _).add ((hgi 1).const_mul _)).add
      ((hgi 2).const_mul _)).add ((hgi 3).const_mul _)).add ((hgi 4).const_mul _)
  have hreactForm_int : IntervalIntegrable reactForm volume 0 T_rem := by
    dsimp only [reactForm]
    simp_rw [Fin.sum_univ_five, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
      show (4 : Fin 5).castSucc = 4 from rfl]
    exact (((((hfi 0).const_mul _).add ((hfi 1).const_mul _)).add
      ((hfi 2).const_mul _)).add ((hfi 3).const_mul _)).add ((hfi 4).const_mul _)
  have hV_eq_diff : extDFV r u t - extDFV r u s =
      -2 * r.d * (∫ τ in (0 : ℝ)..T_rem, gradForm τ) + ∫ τ in (0 : ℝ)..T_rem, reactForm τ := by
    have hdiag : ∀ i : Fin 5, extDFWeights r i * ‖W1p.value (w i.castSucc t)‖ ^ 2 -
          extDFWeights r i * ‖W1p.value (w i.castSucc s)‖ ^ 2 =
        -2 * r.d * (extDFWeights r i * ∫ τ in (0 : ℝ)..T_rem,
          ‖W1p.gradient (w i.castSucc (s + τ))‖ ^ 2) +
          2 * extDFWeights r i * ∫ τ in (0 : ℝ)..T_rem,
            ⟪h_f i.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ := fun i ↦ by
      have hi := linearNeumannParabolic_polarized_energy_eq hT_rem.le r.d_pos
        (hsol_shift i.castSucc) (hsol_shift i.castSucc) ⟨hT_rem.le, le_rfl⟩
      simp only [hs_add, real_inner_self_eq_norm_sq] at hi
      have hsum : ∫ τ in (0 : ℝ)..T_rem, (⟪h_f i.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ +
            ⟪h_f i.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ) =
          2 * ∫ τ in (0 : ℝ)..T_rem, ⟪h_f i.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hsum] at hi
      linear_combination extDFWeights r i * hi
    have hg_split : ∫ τ in (0 : ℝ)..T_rem, gradForm τ =
        ∑ i : Fin 5, extDFWeights r i *
          ∫ τ in (0 : ℝ)..T_rem, ‖W1p.gradient (w i.castSucc (s + τ))‖ ^ 2 := by
      dsimp only [gradForm]
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hgi i.castSucc).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    have hr_split : ∫ τ in (0 : ℝ)..T_rem, reactForm τ =
        ∑ i : Fin 5, 2 * extDFWeights r i *
          ∫ τ in (0 : ℝ)..T_rem, ⟪h_f i.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ := by
      dsimp only [reactForm]
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hfi i.castSucc).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    rw [extDFV, extDFV, ← Finset.sum_sub_distrib, hg_split, hr_split, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hdiag i).trans (by ring)
  let H1sq : ℝ → ℝ := fun τ ↦ ∑ i : Fin 5, ‖W1p.gradient (w i.castSucc (s + τ))‖ ^ 2
  let L2sq : ℝ → ℝ := fun τ ↦ ∑ i : Fin 5, ‖W1p.value (w i.castSucc (s + τ))‖ ^ 2
  have hH1sq_int : IntervalIntegrable H1sq volume 0 T_rem := by
    dsimp only [H1sq]
    simp_rw [Fin.sum_univ_five, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
      show (4 : Fin 5).castSucc = 4 from rfl]
    exact ((((hgi 0).add (hgi 1)).add (hgi 2)).add (hgi 3)).add (hgi 4)
  have hL2sq_int : IntervalIntegrable L2sq volume 0 T_rem := by
    have hvi : ∀ i : Fin 6, IntervalIntegrable
        (fun τ ↦ ‖W1p.value (w i (s + τ))‖ ^ 2) volume 0 T_rem := fun i ↦
      ((hw_val_cont i).norm.pow 2).intervalIntegrable_of_Icc hT_rem.le
    dsimp only [L2sq]
    simp_rw [Fin.sum_univ_five, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
      show (4 : Fin 5).castSucc = 4 from rfl]
    exact ((((hvi 0).add (hvi 1)).add (hvi 2)).add (hvi 3)).add (hvi 4)
  have hgrad_bd : extDFCMin r * ∫ τ in (0 : ℝ)..T_rem, H1sq τ ≤
      ∫ τ in (0 : ℝ)..T_rem, gradForm τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT_rem.le (hH1sq_int.const_mul _) hgradForm_int
      fun τ _ ↦ (extdf_cmin_cmax_ineq r (fun i ↦ ‖W1p.gradient (w i.castSucc (s + τ))‖)).1
  have hreact_int_le : ∫ τ in (0 : ℝ)..T_rem, reactForm τ ≤
      (-extDFAlphaDiss r + extDFGammaDiss r / 2) * (∫ τ in (0 : ℝ)..T_rem, L2sq τ) +
        (extDFGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, H1sq τ := by
    have hreact_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 T_rem), reactForm τ ≤
        (-extDFAlphaDiss r + extDFGammaDiss r / 2) * L2sq τ +
          (extDFGammaDiss r / 2) * H1sq τ := by
      filter_upwards [hF_ae 0, hF_ae 1, hF_ae 2, hF_ae 3, hF_ae 4,
        ae_restrict_mem measurableSet_Ioo] with τ h0 h1 h2 h3 h4 hτ_oo
      have hτ_st : s + τ ∈ Icc 0 T := ⟨by linarith [hτ_oo.1], by linarith [hτ_oo.2]⟩
      have hV_τ : extDFCMin r * (∑ i : Fin 5,
          ‖W1p.value (u i.castSucc (s + τ) -
            W1p.const (extDrugFreeEquilibrium r i.castSucc))‖ ^ 2) ≤ extDFTrapB r C_tri :=
        (hV_bounds (s + τ) hτ_st.1).1.trans (hV_le (s + τ) hτ_st)
      exact (extdf_reactForm_pointwise_le r hR0 hC_tri hTri (fun j ↦ u j (s + τ))
        (fun i ↦ h_f i.castSucc τ) (hnn (s + τ) hτ_st.1 1)
        (fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4)
        hV_τ).trans_eq (by dsimp only [reactForm, L2sq, H1sq, w]; ring)
    have hle : ∫ τ in (0 : ℝ)..T_rem, reactForm τ ≤ ∫ τ in (0 : ℝ)..T_rem,
        ((-extDFAlphaDiss r + extDFGammaDiss r / 2) * L2sq τ +
          (extDFGammaDiss r / 2) * H1sq τ) := by
      rw [intervalIntegral.integral_of_le hT_rem.le, intervalIntegral.integral_of_le hT_rem.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp hreactForm_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp
          ((hL2sq_int.const_mul _).add (hH1sq_int.const_mul _))) hreact_ae
    rwa [intervalIntegral.integral_add (hL2sq_int.const_mul _) (hH1sq_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  have hcomb_diss : extDFV r u t - extDFV r u s ≤
      -(extDFGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ := by
    have hd := r.d_pos
    have hg1 : -2 * r.d * (∫ τ in (0 : ℝ)..T_rem, gradForm τ) ≤
        -2 * r.d * extDFCMin r * ∫ τ in (0 : ℝ)..T_rem, H1sq τ := by
      have hm := mul_le_mul_of_nonneg_left hgrad_bd (by positivity : 0 ≤ 2 * r.d); linarith
    have hH1_term : (-2 * r.d * extDFCMin r + extDFGammaDiss r / 2) *
        ∫ τ in (0 : ℝ)..T_rem, H1sq τ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith [show extDFGammaDiss r ≤ 2 * r.d * extDFCMin r from min_le_right _ _])
        (intervalIntegral.integral_nonneg hT_rem.le fun τ _ ↦ by dsimp only [H1sq]; positivity)
    have hL2_term : (-extDFAlphaDiss r + extDFGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ ≤
        -(extDFGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ :=
      mul_le_mul_of_nonneg_right
        (by linarith [show extDFGammaDiss r ≤ extDFAlphaDiss r from min_le_left _ _])
        (intervalIntegral.integral_nonneg hT_rem.le fun τ _ ↦ by dsimp only [L2sq]; positivity)
    linarith [hV_eq_diff, hg1, hreact_int_le, hH1_term, hL2_term]
  have hV_int_le : ∫ τ in s..t, extDFV r u τ ≤
      extDFCMax r * ∫ τ in (0 : ℝ)..T_rem, L2sq τ := by
    have hshift : ∫ τ in s..t, extDFV r u τ =
        ∫ τ in (0 : ℝ)..T_rem, extDFV r u (s + τ) := by
      have := intervalIntegral.integral_comp_add_left (extDFV r u) s (a := 0) (b := T_rem)
      simpa only [add_zero, hs_add] using this.symm
    rw [hshift, ← intervalIntegral.integral_const_mul]
    have hV_shift_int : IntervalIntegrable (fun τ ↦ extDFV r u (s + τ)) volume 0 T_rem :=
      (hV_cont.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        mem_Ici.mpr (by change 0 ≤ s + τ; linarith [hτ.1])).intervalIntegrable_of_Icc hT_rem.le
    exact intervalIntegral.integral_mono_on hT_rem.le hV_shift_int (hL2sq_int.const_mul _)
      fun τ hτ ↦ (hV_bounds (s + τ) (by linarith [hτ.1])).2
  have hm := mul_le_mul_of_nonneg_left hV_int_le hk_diss.le
  have hkc : extDFKDiss r * extDFCMax r = extDFGammaDiss r / 2 := by
    rw [extDFKDiss]; field_simp [hcmax.ne']
  rw [← mul_assoc, hkc] at hm; linarith

/-- **Section 7.2.1 (Lyapunov stability of `extDrugFreeEquilibrium`)**: whenever
`extBasicReproductionNumber r < 1` on a smooth bounded 2D domain `𝒰`, `extDrugFreeEquilibrium r` is
Lyapunov stable in `(L²(𝒰))^6` with respect to `(L²(𝒰))^6` perturbations of non-negative
`(H²(𝒰))^6` initial data. -/
theorem isLyapunovStableL2_extDrugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1) :
    IsLyapunovStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r) (extDrugFreeEquilibrium r) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  obtain ⟨C_tri, hC_tri, hTri⟩ := exists_trilinear_l2_w1p_dim2 h𝒰
  obtain ⟨_, _, _, _, _, _, hcmin, hcmax, _, hγ⟩ := extdf_constants_pos r hR0
  have hk_diss : 0 < extDFKDiss r := div_pos hγ (by positivity)
  let C₅ : ℝ := Real.sqrt (5 * extDFCMax r / extDFCMin r)
  have hC₅ : 0 < C₅ := Real.sqrt_pos.mpr (by positivity)
  let C_g : ℝ := (r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄) * C₅
  have hC_g : 0 ≤ C_g := by
    have := r.γ₁_pos; have := r.γ₂_pos; have := r.γ₃_pos; have := r.γ₄_pos; positivity
  let C_R : ℝ := Real.sqrt (1 + r.η₄⁻¹ ^ 2 * C_g ^ 2)
  let C_unif : ℝ := Real.sqrt (C₅ ^ 2 + C_R ^ 2)
  have hC_unif : 0 < C_unif := Real.sqrt_pos.mpr (by positivity)
  have htrap_pos : 0 < extDFTrapB r C_tri :=
    mul_pos hcmin (pow_pos (div_pos hγ (by have hβ := r.β_pos; positivity)) 2)
  let δ₀ : ℝ := Real.sqrt (extDFTrapB r C_tri / (5 * extDFCMax r))
  have hδ₀ : 0 < δ₀ := Real.sqrt_pos.mpr (div_pos htrap_pos (by positivity))
  rw [isLyapunovStableL2_iff]
  intro ε hε
  let δ : ℝ := min δ₀ (ε / (2 * C_unif))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hε (by positivity))
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  refine ⟨δ, hδ, fun ϑ₀ u hϑ₀ hdist hu t ht ↦ ?_⟩
  have hl2_init := initial_l2_of_l2EquilibriumDist_lt h𝒰 hdist
  obtain ⟨_, _, hM_inv⟩ := exists_sum_bound_of_isGlobalStrongExtSCHRSolution r h𝒰 hϑ₀
    (isGlobalStrongExtSCHRSolution_iff.mpr hu)
  have hnn : ∀ s : ℝ, 0 ≤ s → ∀ i : Fin 6,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i s) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun s hs ↦ (hM_inv s hs).1
  obtain ⟨hV_bd, hV_cont, hdiss_below⟩ :=
    extdf_energy_dissipation h𝒰 r hR0 hC_tri hTri hu hnn
  let w : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i s ↦ u i s - W1p.const (extDrugFreeEquilibrium r i)
  let w0 : Fin 6 → W1p volume 𝒰 2 :=
    fun i ↦ Wkp.firstOrder 1 (ϑ₀ i) - W1p.const (extDrugFreeEquilibrium r i)
  have hu0_init : ∀ i : Fin 6, u i 0 = Wkp.firstOrder 1 (ϑ₀ i) := fun i ↦ by
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu 1 zero_lt_one
    exact ((isStrongReactionDiffusionSolution_iff.mp hs).1 i).2
  have hV0_lt : extDFV r u 0 < 5 * extDFCMax r * δ ^ 2 := by
    have hsq (i : Fin 5) : ‖W1p.value (w i.castSucc 0)‖ ^ 2 < δ ^ 2 := by
      have hw_eq0 : w i.castSucc 0 = w0 i.castSucc := by
        dsimp only [w, w0]; rw [hu0_init i.castSucc]
      rw [hw_eq0]
      exact pow_lt_pow_left₀ (hl2_init i.castSucc) (norm_nonneg _) two_ne_zero
    have hsum : ∑ i : Fin 5, ‖W1p.value (w i.castSucc 0)‖ ^ 2 < 5 * δ ^ 2 := by
      rw [Fin.sum_univ_five]; linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4]
    exact (hV_bd 0 le_rfl).2.trans_lt ((mul_lt_mul_of_pos_left hsum hcmax).trans_eq (by ring))
  have hV0_lt_B : extDFV r u 0 < extDFTrapB r C_tri := by
    have h1 := pow_le_pow_left₀ hδ.le hδ_le 2
    rw [Real.sq_sqrt (div_pos htrap_pos (by positivity)).le] at h1
    linarith [(le_div_iff₀' (by positivity : 0 < 5 * extDFCMax r)).mp h1]
  obtain ⟨_, hV_le_V0, _⟩ := forall_lt_of_dissipative_below hk_diss hV0_lt_B
    (fun s hs ↦ le_trans (mul_nonneg hcmin.le (by positivity)) (hV_bd s hs).1)
    hV_cont hdiss_below
  have h5_unif (s : ℝ) (hs : 0 ≤ s) :
      ∑ i : Fin 5, ‖W1p.value (w i.castSucc s)‖ ^ 2 ≤ C₅ ^ 2 * δ ^ 2 :=
    ((le_div_iff₀' hcmin).mpr ((hV_bd s hs).1.trans ((hV_le_V0 s hs).trans hV0_lt.le))).trans_eq
      (by rw [Real.sq_sqrt (by positivity)]; ring)
  have hi_unif (i : Fin 5) (s : ℝ) (hs : 0 ≤ s) : ‖W1p.value (w i.castSucc s)‖ ≤ C₅ * δ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hC₅.le hδ.le)]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j : Fin 5 ↦
      ‖W1p.value (w j.castSucc s)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      ((h5_unif s hs).trans_eq (by ring)))
  have hwi_eq (i : Fin 5) (hi : extDrugFreeEquilibrium r i.castSucc = 0) (s : ℝ) :
      w i.castSucc s = u i.castSucc s := by
    dsimp only [w]; rw [hi, w1p_const_zero_eq, sub_zero]
  have hgR_bd (s : ℝ) (hs : 0 ≤ s) : ‖extDampedRForcing r u s‖ ≤ C_g * δ := by
    have h1 := hi_unif 1 s hs; have h2 := hi_unif 2 s hs
    have h3 := hi_unif 3 s hs; have h4 := hi_unif 4 s hs
    rw [hwi_eq 1 (extDrugFreeEquilibrium_one r) s] at h1
    rw [hwi_eq 2 (extDrugFreeEquilibrium_two r) s] at h2
    rw [hwi_eq 3 (extDrugFreeEquilibrium_three r) s] at h3
    rw [hwi_eq 4 (extDrugFreeEquilibrium_four r) s] at h4
    exact (norm_extDampedRForcing_le r u s).trans ((add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h1 r.γ₁_pos.le) (mul_le_mul_of_nonneg_left h3 r.γ₂_pos.le))
      (mul_le_mul_of_nonneg_left h2 r.γ₃_pos.le))
      (mul_le_mul_of_nonneg_left h4 r.γ₄_pos.le)).trans_eq (by dsimp only [C_g]; ring))
  have hgR_tend : Tendsto (fun s ↦ ‖extDampedRForcing r u s‖) atTop (𝓝 0) := by
    have hga := extDrugFree_global_attractivity h𝒰 r hR0 ϑ₀ u hϑ₀ hu
    have hcomp_tend : ∀ i : Fin 6, extDrugFreeEquilibrium r i = 0 →
        Tendsto (fun s ↦ ‖W1p.value (u i s)‖) atTop (𝓝 0) := fun i hi ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hga
        (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun s ↦ ?_)
      rw [← Real.sqrt_sq (norm_nonneg _), l2EquilibriumDist_def]
      refine Real.sqrt_le_sqrt ?_
      have hsub : W1p.value (u i s) =
          W1p.value (u i s) - Lp.const 2 _ (extDrugFreeEquilibrium r i) := by
        rw [hi, lp_const_zero_eq, sub_zero]
      rw [hsub]
      exact Finset.single_le_sum (f := fun j : Fin 6 ↦
        ‖W1p.value (u j s) - Lp.const 2 _ (extDrugFreeEquilibrium r j)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsum : Tendsto (fun s ↦ r.γ₁ * ‖W1p.value (u 1 s)‖ + r.γ₂ * ‖W1p.value (u 3 s)‖ +
        r.γ₃ * ‖W1p.value (u 2 s)‖ + r.γ₄ * ‖W1p.value (u 4 s)‖) atTop (𝓝 0) := by
      simpa using ((((hcomp_tend 1 (extDrugFreeEquilibrium_one r)).const_mul r.γ₁).add
        ((hcomp_tend 3 (extDrugFreeEquilibrium_three r)).const_mul r.γ₂)).add
        ((hcomp_tend 2 (extDrugFreeEquilibrium_two r)).const_mul r.γ₃)).add
        ((hcomp_tend 4 (extDrugFreeEquilibrium_four r)).const_mul r.γ₄)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun s ↦ norm_extDampedRForcing_le r u s)
  obtain ⟨hw5_bd, _⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos r.η₄_pos
    (mul_nonneg hC_g hδ.le) (fun b hb ↦ (dampedR_linear_sol h𝒰 r hu hb).2)
    (fun b hb ↦ (dampedR_linear_sol h𝒰 r hu hb).1) hgR_bd hgR_tend
  have h5sq : ‖W1p.value (w 5 t)‖ ^ 2 ≤ C_R ^ 2 * δ ^ 2 := by
    have hw05 : ‖W1p.value (Wkp.firstOrder 1 (ϑ₀ 5))‖ < δ := by
      simpa only [w0, extDrugFreeEquilibrium_five, w1p_const_zero_eq, sub_zero] using hl2_init 5
    have hCR_sq : C_R ^ 2 = 1 + r.η₄⁻¹ ^ 2 * C_g ^ 2 := Real.sq_sqrt (by positivity)
    have hw5_eq : w 5 t = u 5 t := by
      dsimp only [w]; rw [extDrugFreeEquilibrium_five, w1p_const_zero_eq, sub_zero]
    rw [hw5_eq]
    exact (hw5_bd t ht).trans (by
      rw [mul_pow, hCR_sq]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw05.le 2])
  have hdist_le : l2EquilibriumDist 𝒰 h𝒰.isBounded 6 (fun i ↦ W1p.value (u i t))
      (extDrugFreeEquilibrium r) ≤ C_unif * δ := by
    rw [l2EquilibriumDist_def, Fin.sum_univ_six]
    have hsq_sum : ∑ i : Fin 6, ‖W1p.value (u i t) -
        Lp.const 2 _ (extDrugFreeEquilibrium r i)‖ ^ 2 =
        (∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2) + ‖W1p.value (w 5 t)‖ ^ 2 := by
      rw [Fin.sum_univ_six, Fin.sum_univ_five]
      simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 5).castSucc = 2 from rfl,
        show (3 : Fin 5).castSucc = 3 from rfl, show (4 : Fin 5).castSucc = 4 from rfl]
      simp_rw [w, w1p_value_sub_const_eq]
    rw [Fin.sum_univ_six] at hsq_sum
    have hCu_sq : C_unif ^ 2 = C₅ ^ 2 + C_R ^ 2 := Real.sq_sqrt (by positivity)
    rw [hsq_sum]
    exact (Real.sqrt_le_sqrt (by rw [mul_pow, hCu_sq]; linarith [h5_unif t ht])).trans_eq
      (Real.sqrt_sq (mul_nonneg hC_unif.le hδ.le))
  have hC_eps : C_unif * δ ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    hC_unif.le).trans_eq (by field_simp [hC_unif.ne'])
  linarith

/-- **Section 7.2.1 (Local asymptotic stability of `extDrugFreeEquilibrium`)**: whenever
`extBasicReproductionNumber r < 1` on a smooth bounded 2D domain `𝒰`, `extDrugFreeEquilibrium r` is
locally asymptotically stable in `(L²(𝒰))^6`. -/
theorem isLocallyAsymptoticallyStableL2_extDrugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1) :
    IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extDrugFreeEquilibrium r) :=
  isLocallyAsymptoticallyStableL2_iff.mpr
    ⟨isLyapunovStableL2_extDrugFree_of_lt_one h𝒰 r hR0, 1, zero_lt_one,
      fun ϑ₀ u hϑ₀ _ hu ↦ extDrugFree_global_attractivity h𝒰 r hR0 ϑ₀ u hϑ₀ hu⟩

/-- **Section 7.2.1 (Global asymptotic stability of `extDrugFreeEquilibrium`)**: whenever
`extBasicReproductionNumber r < 1` on a smooth bounded 2D domain `𝒰`, `extDrugFreeEquilibrium r` is
globally asymptotically stable in `(L²(𝒰))^6` over all non-negative `(H²(𝒰))^6` initial data. -/
theorem isGloballyAsymptoticallyStableL2_extDrugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1) :
    IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extDrugFreeEquilibrium r) :=
  isGloballyAsymptoticallyStableL2_iff.mpr
    ⟨isLyapunovStableL2_extDrugFree_of_lt_one h𝒰 r hR0,
      fun ϑ₀ u hϑ₀ hu ↦ extDrugFree_global_attractivity h𝒰 r hR0 ϑ₀ u hϑ₀ hu⟩

/-- **Section 7.2.1 (Complete stability dichotomy of `extDrugFreeEquilibrium`)**: on any smooth
bounded connected planar domain `𝒰 ⊂ ℝ²`, `extDrugFreeEquilibrium r` is globally asymptotically
stable in `(L²(𝒰))^6` when `extBasicReproductionNumber r < 1`, and is neither Lyapunov stable nor
globally asymptotically stable in `(L²(𝒰))^6` when `1 < extBasicReproductionNumber r`. -/
theorem ext_drugFree_stability_theorem
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) :
    (extBasicReproductionNumber r < 1 →
      IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
        (extDrugFreeEquilibrium r)) ∧
    (1 < extBasicReproductionNumber r →
      ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
          (extDrugFreeEquilibrium r) ∧
      ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
          (extDrugFreeEquilibrium r)) :=
  ⟨fun hlt ↦ isGloballyAsymptoticallyStableL2_extDrugFree_of_lt_one h𝒰.isSmoothBoundedDomain r hlt,
   fun hgt ↦ ⟨not_isLyapunovStableL2_extDrugFree_of_one_lt h𝒰 r hgt,
     not_isGloballyAsymptoticallyStableL2_extDrugFree_of_one_lt h𝒰 r hgt⟩⟩

end Papers.arxiv_2405_15532
