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

public import Papers.arxiv_2405_15532.ExtendedLyapunov
public import Papers.arxiv_2405_15532.HomogeneousODE
public import Papers.arxiv_2405_15532.SpectralLinearization

/-!
# Nonlinear PDE Instability and Counterexample Trajectories

Spatially homogeneous positive `C¹` reaction trajectories lifted to global strong Neumann PDE
solutions on any smooth connected planar domain `𝒰 ⊂ ℝ²` under standard Lean axioms, establishing:

1. Nonlinear `(L²(𝒰))^4` instability of `drugFreeEquilibrium` when `1 < basicReproductionNumber r`.
2. Stationary `C⁰ = 0` counterexamples refuting unconditional endemic GAS for `R₀ > 1` (4- and
   6-compartment models).
3. Nonlinear `(L²(𝒰))^6` instability of `extDrugFreeEquilibrium` when
   `1 < extBasicReproductionNumber r`, specialized to `extGapCounterexampleRates`.
4. Strict increase of `∫_𝒰 extPaperQuadLyapunov` along a positive `table4EndemicRates` trajectory
   with `ψ₀ 0 ≤ Λ / η₁` a.e.

## Main declarations

- `Papers.«arxiv-2405.15532».not_isLyapunovStableL2_drugFree_of_one_lt`,
  `not_isLocallyAsymptoticallyStableL2_drugFree_of_one_lt`,
  `not_isGloballyAsymptoticallyStableL2_drugFree_of_one_lt`: supercritical instability of `E_f`.
- `Papers.«arxiv-2405.15532».not_isGloballyAsymptoticallyStableL2_endemic_of_one_lt`,
  `not_isGloballyAsymptoticallyStableL2_extEndemic_of_one_lt`: `C⁰ = 0` GAS boundary refutations.
- `Papers.«arxiv-2405.15532».not_isLyapunovStableL2_extDrugFree_of_one_lt`,
  `not_isLocallyAsymptoticallyStableL2_extDrugFree_of_one_lt`,
  `not_isGloballyAsymptoticallyStableL2_extDrugFree_of_one_lt`,
  `extGapCounterexampleRates_counterexample`: supercritical instability of extended `E_f`.
- `Papers.«arxiv-2405.15532».exists_globalStrongExtSCHR_paperQuadFunctional_increasing`: Table 4
  strict-increase counterexample for `∫_𝒰 extPaperQuadLyapunov`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 5 (Theorem 3),
  Section 6 (Theorem 4), Section 7.2 (`extGapCounterexampleRates_counterexample` and
  `exists_globalStrongExtSCHR_paperQuadFunctional_increasing`).

## Formalization notes

Documents the PDE counterexamples for the Section 6 `C⁰ = 0` endemic boundary and Section 7.2
formula discrepancies (`extPaperR0`, `dF̃/dt`, and `F̂`).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE PaperLib.PDE
open scoped ENNReal NNReal Topology

/-! ### Theorem 3 Drug-Free Instability (`1 < basicReproductionNumber r`) -/

/-- Supercritical nonlinear `(L²(𝒰))^4` Lyapunov instability of `drugFreeEquilibrium r` when
`1 < basicReproductionNumber r` (Theorem 3 of Section 5). -/
theorem not_isLyapunovStableL2_drugFree_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r) (drugFreeEquilibrium r) := by
  let S₀ : ℝ := r.Λ / r.η₁
  have hgap : 0 < r.β * S₀ - (r.η₂ + r.σ + r.γ₁) := by
    have hR := hR0
    rw [basicReproductionNumber_def,
      one_lt_div (mul_pos r.η₁_pos (by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]))] at hR
    have hprod : r.η₁ * (r.η₂ + r.σ + r.γ₁) < r.β * (r.η₁ * S₀) := by
      rw [mul_div_cancel₀ _ r.η₁_pos.ne']
      exact hR
    exact pos_of_mul_pos_right (by linarith : 0 < r.η₁ * (r.β * S₀ - (r.η₂ + r.σ + r.γ₁)))
      r.η₁_pos.le
  let g₀ : ℝ := (r.β * S₀ - (r.η₂ + r.σ + r.γ₁)) / 2
  have hg₀_pos : 0 < g₀ := half_pos hgap
  let δ_S : ℝ := g₀ / r.β
  refine not_isLyapunovStableL2_of_escape h𝒰 r.d_pos (schrReaction r) (drugFreeEquilibrium r)
    δ_S g₀ δ_S (div_pos hg₀_pos r.β_pos) hg₀_pos (fun η ↦ ![S₀, η, 0, 0])
    (fun _ hη i ↦ by have := (div_pos r.Λ_pos r.η₁_pos).le; fin_cases i <;> simp [S₀, hη.le, this])
    (fun _ hη ↦ by simp [Fin.sum_univ_four, S₀, abs_of_pos hη])
    (exists_global_schr_ode r) (fun z ↦ z 1) (fun z ↦ schrReaction r z 1)
    (fun _ hη ↦ by simpa using hη) (fun y hy t ht ↦ hy t ht 1) fun y hy_nn hy_bd t ht ↦ by
      have h0 := hy_bd t ht 0
      have h1 := hy_bd t ht 1
      rw [drugFreeEquilibrium_zero] at h0
      rw [drugFreeEquilibrium_one, sub_zero, abs_of_nonneg (hy_nn t ht 1)] at h1
      have hβS : r.β * (S₀ - δ_S) - (r.η₂ + r.σ + r.γ₁) = g₀ := by
        dsimp only [δ_S, g₀]; field_simp [r.β_pos.ne']; ring
      have hβ_le := mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h0).1] : S₀ - δ_S ≤ y t 0)
        r.β_pos.le
      rw [schrReaction_one]
      have hmul := mul_le_mul_of_nonneg_right (by linarith :
        r.β * (S₀ - δ_S) - (r.η₂ + r.σ + r.γ₁) ≤ r.β * y t 0 - (r.η₂ + r.σ + r.γ₁)) (hy_nn t ht 1)
      rw [hβS] at hmul
      exact ⟨by linarith, h1.le⟩

/-- Supercritical refutation of local asymptotic stability of `drugFreeEquilibrium` in `L²(𝒰)`. -/
theorem not_isLocallyAsymptoticallyStableL2_drugFree_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    ¬ IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      (drugFreeEquilibrium r) :=
  fun h ↦ not_isLyapunovStableL2_drugFree_of_one_lt h𝒰 r hR0
    (isLocallyAsymptoticallyStableL2_iff.mp h).1

/-- Supercritical refutation of global asymptotic stability of `drugFreeEquilibrium` in `L²(𝒰)`. -/
theorem not_isGloballyAsymptoticallyStableL2_drugFree_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      (drugFreeEquilibrium r) :=
  fun h ↦ not_isLyapunovStableL2_drugFree_of_one_lt h𝒰 r hR0
    (isGloballyAsymptoticallyStableL2_iff.mp h).1

/-! ### Stationary `C⁰ = 0` Counterexamples to Unconditional Endemic GAS -/

/-- When `1 < basicReproductionNumber r`, `endemicEquilibrium r` is not unconditionally GAS over
all non-negative `(H²(𝒰))^4` data because the stationary `drugFreeEquilibrium r` trajectory stays
at positive `L²(𝒰)` distance. -/
theorem not_isGloballyAsymptoticallyStableL2_endemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      (endemicEquilibrium r) :=
  not_isGloballyAsymptoticallyStableL2_of_stationary h𝒰 r.d_pos (schrReaction_drugFreeEquilibrium r)
    (fun i ↦ by have := (div_pos r.Λ_pos r.η₁_pos).le; fin_cases i <;> simp [this]) 1
    (by rw [drugFreeEquilibrium_one]; exact ((endemicEquilibrium_pos_iff r).mpr hR0 1).ne)

/-- When `1 < extBasicReproductionNumber r`, `extEndemicEquilibrium r` is not unconditionally GAS
over all non-negative `(H²(𝒰))^6` data because `extDrugFreeEquilibrium r` is stationary. -/
theorem not_isGloballyAsymptoticallyStableL2_extEndemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extEndemicEquilibrium r) :=
  not_isGloballyAsymptoticallyStableL2_of_stationary h𝒰 r.d_pos
    (extSchrReaction_extDrugFreeEquilibrium r)
    (fun i ↦ by have := (div_pos r.Λ_pos r.η₁_pos).le; fin_cases i <;> simp [this]) 1
    (by rw [extDrugFreeEquilibrium_one]; exact ((extEndemicEquilibrium_pos_iff r).mpr hR0 1).ne)

/-! ### Extended Model Instability, Relapse-Gap Counterexample, and Functional `F̂` -/

/-- Nonlinear `(L²(𝒰))^6` Lyapunov instability of `extDrugFreeEquilibrium r` whenever
`1 < extBasicReproductionNumber r`. -/
theorem not_isLyapunovStableL2_extDrugFree_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r) (extDrugFreeEquilibrium r) := by
  let S₀ : ℝ := r.Λ / r.η₁
  let Ac : ℝ := r.η₂ + r.σ + r.γ₁ + r.μ₁
  let Bc : ℝ := r.μ₂ + r.η₅ + r.γ₃
  have hAc_pos : 0 < Ac := by dsimp only [Ac]; linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos, r.μ₁_pos]
  have hBc_pos : 0 < Bc := by dsimp only [Bc]; linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  let gap : ℝ := r.β * S₀ * Bc - (Ac * Bc - r.μ₁ * r.μ₂)
  have hgap_pos : 0 < gap := by
    have hR := hR0; rw [extBasicReproductionNumber_def] at hR
    rw [one_lt_div (mul_pos r.η₁_pos (extCocaineDet_pos r))] at hR
    have hprod : r.η₁ * (Ac * Bc - r.μ₁ * r.μ₂) < r.β * (r.η₁ * S₀) * Bc := by
      rw [mul_div_cancel₀ _ r.η₁_pos.ne']
      exact hR
    exact pos_of_mul_pos_right (by dsimp only [gap]; linarith) r.η₁_pos.le
  let g₀ : ℝ := min 1 (gap / (4 * (Ac + Bc + 1)))
  have hg₀_pos : 0 < g₀ := lt_min zero_lt_one (div_pos hgap_pos (by positivity))
  have hBcg_pos : 0 < Bc + g₀ := by linarith
  let w₂ : ℝ := r.μ₂ / (Bc + g₀)
  let δ_S : ℝ := gap / (4 * (r.β * (Bc + g₀)))
  have hδS_pos : 0 < δ_S := div_pos hgap_pos (mul_pos (by positivity) (mul_pos r.β_pos hBcg_pos))
  have hcoeff1_ge : g₀ ≤ r.β * (S₀ - δ_S) - Ac + w₂ * r.μ₁ := by
    have hw₂_mul : w₂ * (Bc + g₀) = r.μ₂ := div_mul_cancel₀ _ hBcg_pos.ne'
    have hexp : (r.β * (S₀ - δ_S) - Ac + w₂ * r.μ₁ - g₀) * (Bc + g₀) =
        gap + r.β * S₀ * g₀ - (Ac + Bc + g₀) * g₀ - r.β * δ_S * (Bc + g₀) := by
      calc (r.β * (S₀ - δ_S) - Ac + w₂ * r.μ₁ - g₀) * (Bc + g₀)
          = (r.β * (S₀ - δ_S) - Ac - g₀) * (Bc + g₀) + (w₂ * (Bc + g₀)) * r.μ₁ := by ring
        _ = gap + r.β * S₀ * g₀ - (Ac + Bc + g₀) * g₀ - r.β * δ_S * (Bc + g₀) := by
            rw [hw₂_mul]; dsimp only [gap]; ring
    have hterm2 : (Ac + Bc + g₀) * g₀ ≤ gap / 4 := by
      have hne : Ac + Bc + 1 ≠ 0 := by positivity
      calc (Ac + Bc + g₀) * g₀ ≤ (Ac + Bc + 1) * (gap / (4 * (Ac + Bc + 1))) :=
            mul_le_mul (by linarith [min_le_left 1 (gap / (4 * (Ac + Bc + 1)))])
              (min_le_right _ _) hg₀_pos.le (by positivity)
        _ = gap / 4 := by field_simp [hne]
    have hterm3 : r.β * δ_S * (Bc + g₀) = gap / 4 := by
      dsimp only [δ_S]; field_simp [r.β_pos.ne', hBcg_pos.ne']
    have hterm1 : 0 ≤ r.β * S₀ * g₀ :=
      mul_nonneg (mul_nonneg r.β_pos.le (div_pos r.Λ_pos r.η₁_pos).le) hg₀_pos.le
    linarith [nonneg_of_mul_nonneg_left (show 0 ≤ (r.β * (S₀ - δ_S) - Ac + w₂ * r.μ₁ - g₀) *
      (Bc + g₀) by rw [hexp, hterm3]; linarith) hBcg_pos]
  refine not_isLyapunovStableL2_of_escape h𝒰 r.d_pos (extSchrReaction r)
    (extDrugFreeEquilibrium r) δ_S g₀ ((1 + w₂) * δ_S) hδS_pos hg₀_pos
    (fun η ↦ ![S₀, η, 0, 0, 0, 0])
    (fun _ hη i ↦ by have := (div_pos r.Λ_pos r.η₁_pos).le; fin_cases i <;> simp [S₀, hη.le, this])
    (fun _ hη ↦ by simp [Fin.sum_univ_six, S₀, abs_of_pos hη])
    (exists_global_extSchr_ode r) (fun z ↦ z 1 + w₂ * z 2)
    (fun z ↦ extSchrReaction r z 1 + w₂ * extSchrReaction r z 2)
    (fun _ hη ↦ by simpa using hη)
    (fun y hy t ht ↦ (hy t ht 1).add ((hy t ht 2).const_mul w₂))
    fun y hy_nn hy_bd t ht ↦ by
      have h0 := hy_bd t ht 0; have h1 := hy_bd t ht 1; have h2 := hy_bd t ht 2
      rw [extDrugFreeEquilibrium_zero] at h0
      rw [extDrugFreeEquilibrium_one, sub_zero, abs_of_nonneg (hy_nn t ht 1)] at h1
      rw [extDrugFreeEquilibrium_two, sub_zero, abs_of_nonneg (hy_nn t ht 2)] at h2
      have hcoeff2 : r.μ₂ - w₂ * (r.η₅ + r.γ₃ + r.μ₂) = g₀ * w₂ := by
        rw [show r.η₅ + r.γ₃ + r.μ₂ = Bc by dsimp only [Bc]; ring]
        dsimp only [w₂]; field_simp [hBcg_pos.ne']; ring
      have hβ_le := mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h0).1] : S₀ - δ_S ≤ y t 0)
        r.β_pos.le
      have h_1 := mul_le_mul_of_nonneg_right (by linarith : g₀ ≤ r.β * y t 0 - Ac + w₂ * r.μ₁)
        (hy_nn t ht 1)
      have h_2 : g₀ * (w₂ * y t 2) = (r.μ₂ - w₂ * (r.η₅ + r.γ₃ + r.μ₂)) * y t 2 := by
        rw [hcoeff2, mul_assoc]
      rw [extSchrReaction_one, extSchrReaction_two]
      have hlin : (r.β * y t 0 - Ac + w₂ * r.μ₁) * y t 1 +
          (r.μ₂ - w₂ * (r.η₅ + r.γ₃ + r.μ₂)) * y t 2 =
          (r.β * y t 0 * y t 1 + r.μ₂ * y t 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y t 1) +
            w₂ * (r.μ₁ * y t 1 - (r.η₅ + r.γ₃ + r.μ₂) * y t 2) := by dsimp only [Ac]; ring
      exact ⟨by linarith, by nlinarith [div_pos r.μ₂_pos hBcg_pos]⟩

/-- Supercritical refutation of local asymptotic stability of `extDrugFreeEquilibrium` in
`L²(𝒰)`. -/
theorem not_isLocallyAsymptoticallyStableL2_extDrugFree_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    ¬ IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extDrugFreeEquilibrium r) :=
  fun h ↦ not_isLyapunovStableL2_extDrugFree_of_one_lt h𝒰 r hR0
    (isLocallyAsymptoticallyStableL2_iff.mp h).1

/-- Supercritical refutation of global asymptotic stability of `extDrugFreeEquilibrium` in
`L²(𝒰)`. -/
theorem not_isGloballyAsymptoticallyStableL2_extDrugFree_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extDrugFreeEquilibrium r) :=
  fun h ↦ not_isLyapunovStableL2_extDrugFree_of_one_lt h𝒰 r hR0
    (isGloballyAsymptoticallyStableL2_iff.mp h).1

/-- Concrete PDE counterexample in the relapse-feedback gap on any smooth connected planar domain
`𝒰`: `extPaperR0 extGapCounterexampleRates < 1 < extBasicReproductionNumber`, while
`extDrugFreeEquilibrium` is neither Lyapunov nor globally asymptotically stable in `(L²(𝒰))^6`. -/
theorem extGapCounterexampleRates_counterexample
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    extPaperR0 extGapCounterexampleRates < 1 ∧
      1 < extBasicReproductionNumber extGapCounterexampleRates ∧
      ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded 6 extGapCounterexampleRates.d
        (extSchrReaction extGapCounterexampleRates)
        (extDrugFreeEquilibrium extGapCounterexampleRates) ∧
      ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 extGapCounterexampleRates.d
        (extSchrReaction extGapCounterexampleRates)
        (extDrugFreeEquilibrium extGapCounterexampleRates) := by
  rcases extGapCounterexampleRates_values with ⟨_, hlt1, _, hgt1⟩
  exact ⟨hlt1, hgt1,
    not_isLyapunovStableL2_extDrugFree_of_one_lt h𝒰 extGapCounterexampleRates hgt1,
    not_isGloballyAsymptoticallyStableL2_extDrugFree_of_one_lt h𝒰 extGapCounterexampleRates hgt1⟩

/-- For `table4EndemicRates` on any smooth connected planar domain `𝒰`, there exists a strictly
positive Neumann-compatible datum `ψ₀ ∈ (H²(𝒰))^6` with `ψ₀ 0 ≤ Λ / η₁` a.e. whose global strong
solution strictly increases the unweighted quadratic functional `∫_𝒰 extPaperQuadLyapunov`. -/
theorem exists_globalStrongExtSCHR_paperQuadFunctional_increasing
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (ψ₀ : Fin 6 → Wkp volume 𝒰 2 2) (u : Fin 6 → ℝ → W1p volume 𝒰 2)
      (c₀ τ : ℝ),
      0 < c₀ ∧ 0 < τ ∧
      IsInNeumannDomain 𝒰 6 ψ₀ ∧
      (∀ i : Fin 6, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      ((Wkp.value 2 (ψ₀ 0) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ : EuclideanSpace ℝ (Fin 2) ↦
          table4EndemicRates.Λ / table4EndemicRates.η₁) ∧
      IsGlobalStrongExtSCHRSolution table4EndemicRates 𝒰 ψ₀ u ∧
      ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
          extPaperQuadLyapunov table4EndemicRates
            (fun i ↦ (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x) <
        ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
          extPaperQuadLyapunov table4EndemicRates
            (fun i ↦ (W1p.value (u i τ) : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let r := table4EndemicRates
  obtain ⟨y₀, hy₀_pos, hy₀_le, hy₀_deriv⟩ := exists_pos_extPaperQuadLyapunovDeriv_pos_le_carrying
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty y₀
  let ψ₀ : Fin 6 → Wkp volume 𝒰 2 2 := fun i ↦ wkpConst h𝒰.isBounded 2 (y₀ i)
  obtain ⟨y, hy0, hy_cont, hF_cont, _, hy_deriv⟩ :=
    exists_global_extSchr_ode r y₀ fun i ↦ (hy₀_pos i).le
  let u : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i t ↦ W1p.const (y t i)
  let g : ℝ → ℝ := fun t ↦ extPaperQuadLyapunov r (y t)
  have hg_deriv : HasDerivAt g (extPaperQuadLyapunovDeriv r y₀) 0 := by
    dsimp only [g]; simp_rw [extPaperQuadLyapunov_def]; rw [extPaperQuadLyapunovDeriv_def]
    rw [show (fun t ↦ ∑ i : Fin 5,
          (y t (Fin.castSucc i) - extEndemicEquilibrium r (Fin.castSucc i)) ^ 2) =
        ∑ i : Fin 5, fun t ↦
          (y t (Fin.castSucc i) - extEndemicEquilibrium r (Fin.castSucc i)) ^ 2 from
      funext fun _ ↦ by simp [Finset.sum_apply]]
    exact HasDerivAt.sum fun i _ ↦ (((hy_deriv 0 le_rfl (Fin.castSucc i)).sub_const _).pow
      2).congr_deriv (by rw [hy0]; simp [mul_assoc])
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < t⁻¹ * (g t - g 0) := by
    filter_upwards [self_mem_nhdsWithin,
      hg_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hy₀_deriv)] with t ht_pos ht_sl
    simp only [zero_add, smul_eq_mul] at ht_sl; exact ⟨ht_pos, ht_sl⟩
  obtain ⟨τ, hτ_pos, hτ_sl⟩ := hpos_ev.exists
  have hint_const : ∀ (f : Fin 6 → W1p volume 𝒰 2) (v : Fin 6 → ℝ),
      (∀ i, (W1p.value (f i) : _ → ℝ) =ᵐ[μ] fun _ ↦ v i) →
      ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), extPaperQuadLyapunov r
        (fun i ↦ (W1p.value (f i) : _ → ℝ) x) =
      volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) * extPaperQuadLyapunov r v :=
    fun f v hfv ↦ by
      have hae : ∀ᵐ x ∂μ, (fun i ↦ (W1p.value (f i) : _ → ℝ) x) = v :=
        (ae_all_iff.mpr hfv).mono fun _ hx ↦ funext hx
      rw [integral_congr_ae (hae.mono fun _ hx ↦ by rw [hx]), setIntegral_const, smul_eq_mul]
  refine ⟨ψ₀, u, c₀, τ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hy₀_pos i, hτ_pos,
    isInNeumannDomain_iff.mpr fun i ↦ isNeumannCompatibleW2p_const h𝒰.isBounded 2 (y₀ i),
    fun i ↦ (wkpConst_value_ae h𝒰.isBounded 2 (y₀ i)).mono fun _ hx ↦ by
      rw [hx]; exact Finset.inf'_le y₀ (Finset.mem_univ i),
    (wkpConst_value_ae h𝒰.isBounded 2 (y₀ 0)).mono fun _ hx ↦ by rw [hx]; exact hy₀_le,
    isGlobalStrongExtSCHRSolution_iff.mpr (isGlobalStrongReactionDiffusionSolution_of_hasDerivAt
      h𝒰.isSmoothBoundedDomain r.d_pos (extSchrReaction r) y₀ y hy0 hy_cont hF_cont hy_deriv), ?_⟩
  have hint0 := hint_const (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) y₀ fun i ↦ by
    rw [Wkp.value_firstOrder 1 (ψ₀ i)]
    exact wkpConst_value_ae h𝒰.isBounded 2 (y₀ i)
  have hintτ := hint_const (fun i ↦ u i τ) (y τ) fun i ↦ by
    change (W1p.value (W1p.const (y τ i) : W1p volume 𝒰 2) : _ → ℝ) =ᵐ[μ] fun _ ↦ y τ i
    rw [W1p.value_const]; exact Lp.coeFn_const 2 μ (y τ i)
  change ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      extPaperQuadLyapunov r (fun i ↦ (Wkp.value 2 (ψ₀ i) : _ → ℝ) x) <
    ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      extPaperQuadLyapunov r (fun i ↦ (W1p.value (u i τ) : _ → ℝ) x)
  rw [show (fun x ↦ extPaperQuadLyapunov r fun i ↦ (Wkp.value 2 (ψ₀ i) : _ → ℝ) x) =
    fun x ↦ extPaperQuadLyapunov r fun i ↦ (W1p.value (Wkp.firstOrder 1 (ψ₀ i)) : _ → ℝ) x from
      funext fun x ↦ by simp_rw [Wkp.value_firstOrder 1], hint0, hintτ]
  exact mul_lt_mul_of_pos_left
    (by linarith [(mul_pos_iff_of_pos_left (inv_pos.mpr hτ_pos)).mp hτ_sl,
      show g 0 = extPaperQuadLyapunov r y₀ by dsimp only [g]; rw [hy0]])
    (volume_real_pos_of_smoothConnected h𝒰)

end Papers.arxiv_2405_15532
