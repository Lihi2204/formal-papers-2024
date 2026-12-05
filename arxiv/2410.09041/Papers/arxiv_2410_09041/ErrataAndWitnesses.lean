module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Beckman, Heyrim Cho, Linh Huynh,
   "Inferring birth versus death dynamics for ecological interactions in stochastic
   heterogeneous populations", arXiv:2410.09041 (v1), https://arxiv.org/abs/2410.09041v1, DOI:
   https://doi.org/10.1007/s11538-025-01477-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09041.LotkaVolterraModel
public import Papers.arxiv_2410_09041.SequentialIdentifiability

/-!
# End-to-End Lotka-Volterra Identifiability, Benchmarks, and Source Discrepancies

This module bridges the 12-parameter two-species stochastic Lotka-Volterra model in
`Papers.arxiv_2410_09041.LotkaVolterraModel` with the sequential $\ell_2$ least-squares and
Bayesian inference framework in `Papers.arxiv_2410_09041.SequentialIdentifiability` for
Beckman, Cho, and Huynh (*Inferring birth versus death dynamics for ecological interactions in
stochastic heterogeneous populations*, `arXiv:2410.09041v1`, DOI `10.1007/s11538-025-01477-3`).

## Main declarations

* `Papers.arxiv_2410_09041.LVStochParams.toMonoParamsS`,
  `Papers.arxiv_2410_09041.LVStochParams.toMonoParamsR`,
  `Papers.arxiv_2410_09041.LVStochParams.toCoInterParamsS`,
  `Papers.arxiv_2410_09041.LVStochParams.toCoInterParamsR`,
  `Papers.arxiv_2410_09041.LVStochParams.ext_components`: canonical decomposition of the
  12-parameter stochastic Lotka-Volterra bundle into monoculture intraspecies and coculture
  interspecies parameter vectors.
* `Papers.arxiv_2410_09041.lvBirthRateS_zero_right_eq_bMono`,
  `Papers.arxiv_2410_09041.lvDeathRateS_zero_right_eq_dMono`,
  `Papers.arxiv_2410_09041.lvBirthRateR_zero_left_eq_bMono`,
  `Papers.arxiv_2410_09041.lvDeathRateR_zero_left_eq_dMono`,
  `Papers.arxiv_2410_09041.lvBirthRateS_eq_bCo`,
  `Papers.arxiv_2410_09041.lvDeathRateS_eq_dCo`,
  `Papers.arxiv_2410_09041.lvBirthRateR_eq_bCo`,
  `Papers.arxiv_2410_09041.lvDeathRateR_eq_dCo`: exact agreement between clipped stochastic
  transition rates and parametric monoculture/coculture regression functions in the unclipped
  regime.
* `Papers.arxiv_2410_09041.lvStochParams_sequential_recovery`: end-to-end 12-parameter
  structural identifiability theorem establishing that sequential $\ell_2$ minimization recovers
  all twelve parameters of `LVStochParams` from two distinct positive monoculture states per
  species and one strictly positive coculture state whenever `αS ≠ 0` and `αR ≠ 0`.
* `Papers.arxiv_2410_09041.du145_isAdmissible_and_sAntagonizesR`,
  `Papers.arxiv_2410_09041.du145_branchingSurvivalProb_strictMono`,
  `Papers.arxiv_2410_09041.pc3_full_12param_recovery`,
  `Papers.arxiv_2410_09041.du145_full_12param_recovery`,
  `Papers.arxiv_2410_09041.all_four_interaction_regimes_witness`: intended-domain joint
  non-vacuity witnesses across the PC3 and DU145 prostate cancer cell lines and all four
  nonzero-coupling ecological interaction regimes.
* `Papers.arxiv_2410_09041.coL2ObjectiveLiteralS_strict_suboptimal_on_pc3`,
  `Papers.arxiv_2410_09041.coL2ObjectiveLiteralR_strict_suboptimal_on_pc3`,
  `Papers.arxiv_2410_09041.gaussianLikelihoodLiteralFactor_anti_mle`,
  `Papers.arxiv_2410_09041.not_integrable_gaussianLikelihoodLiteralFactor`: formal
  counterexamples establishing strict argmin suboptimality of the literal Step 4 coculture
  objectives and anti-MLE / non-integrability behavior of the literal Gaussian likelihood.

## Source correspondence

* `revised_unmarked_May2025.tex`:
  - Two-type Lotka-Volterra model and Table 1.
  - Sequential $\ell_2$ inference procedure.
  - Bayesian calibration and Gaussian likelihood.
  - Prostate cancer PC3 and DU145 cell line parameters.

## Formalization Notes

* In Step 4 of the Lotka-Volterra sequential inference algorithm in `arXiv:2410.09041v1`, the
  sensitive-species death residual evaluates `dCo` at `θR` instead of `θS` and the
  resistant-species residuals pass unswapped `(NS, NR)` arguments. Theorems
  `coL2ObjectiveLiteralS_strict_suboptimal_on_pc3` and
  `coL2ObjectiveLiteralR_strict_suboptimal_on_pc3` exhibit admissible candidates achieving
  strictly smaller literal objective values than the true PC3 parameters on noiseless data.
* In the Gaussian likelihood display in `arXiv:2410.09041v1`, omitting the minus sign in the
  exponent yields `gaussianLikelihoodLiteralFactor`, which attains a strict global minimum at
  `pred = data` (`gaussianLikelihoodLiteralFactor_anti_mle`) and fails to be Lebesgue integrable on
  `ℝ` (`not_integrable_gaussianLikelihoodLiteralFactor`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2410_09041

/-! ### Full 12-Parameter Decomposition and Rate Agreement Bridge -/

/-- Extracts the sensitive-subpopulation (`S`) monoculture parameter vector
`(δS, rS, KS, γS)` from a 12-parameter `LVStochParams` bundle. -/
def LVStochParams.toMonoParamsS (p : LVStochParams) : MonoParams :=
  ⟨p.δS, p.rS, p.KS, p.γS⟩

/-- Extracts the resistant-subpopulation (`R`) monoculture parameter vector
`(δR, rR, KR, γR)` from a 12-parameter `LVStochParams` bundle. -/
def LVStochParams.toMonoParamsR (p : LVStochParams) : MonoParams :=
  ⟨p.δR, p.rR, p.KR, p.γR⟩

/-- Extracts the sensitive-subpopulation (`S`) coculture interspecies parameter vector
`(σS, αS)` from a 12-parameter `LVStochParams` bundle. -/
def LVStochParams.toCoInterParamsS (p : LVStochParams) : CoInterParams :=
  ⟨p.σS, p.αS⟩

/-- Extracts the resistant-subpopulation (`R`) coculture interspecies parameter vector
`(σR, αR)` from a 12-parameter `LVStochParams` bundle. -/
def LVStochParams.toCoInterParamsR (p : LVStochParams) : CoInterParams :=
  ⟨p.σR, p.αR⟩

theorem LVStochParams.toMonoParamsS_def (p : LVStochParams) :
    p.toMonoParamsS = ⟨p.δS, p.rS, p.KS, p.γS⟩ :=
  rfl

theorem LVStochParams.toMonoParamsR_def (p : LVStochParams) :
    p.toMonoParamsR = ⟨p.δR, p.rR, p.KR, p.γR⟩ :=
  rfl

theorem LVStochParams.toCoInterParamsS_def (p : LVStochParams) :
    p.toCoInterParamsS = ⟨p.σS, p.αS⟩ :=
  rfl

theorem LVStochParams.toCoInterParamsR_def (p : LVStochParams) :
    p.toCoInterParamsR = ⟨p.σR, p.αR⟩ :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsS_δ (p : LVStochParams) : p.toMonoParamsS.δ = p.δS :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsS_r (p : LVStochParams) : p.toMonoParamsS.r = p.rS :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsS_K (p : LVStochParams) : p.toMonoParamsS.K = p.KS :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsS_γ (p : LVStochParams) : p.toMonoParamsS.γ = p.γS :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsR_δ (p : LVStochParams) : p.toMonoParamsR.δ = p.δR :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsR_r (p : LVStochParams) : p.toMonoParamsR.r = p.rR :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsR_K (p : LVStochParams) : p.toMonoParamsR.K = p.KR :=
  rfl

@[simp]
theorem LVStochParams.toMonoParamsR_γ (p : LVStochParams) : p.toMonoParamsR.γ = p.γR :=
  rfl

@[simp]
theorem LVStochParams.toCoInterParamsS_σ (p : LVStochParams) : p.toCoInterParamsS.σ = p.σS :=
  rfl

@[simp]
theorem LVStochParams.toCoInterParamsS_α (p : LVStochParams) : p.toCoInterParamsS.α = p.αS :=
  rfl

@[simp]
theorem LVStochParams.toCoInterParamsR_σ (p : LVStochParams) : p.toCoInterParamsR.σ = p.σR :=
  rfl

@[simp]
theorem LVStochParams.toCoInterParamsR_α (p : LVStochParams) : p.toCoInterParamsR.α = p.αR :=
  rfl

/-- Componentwise extensionality for `LVStochParams`: two 12-parameter bundles coincide if and
only if their four projected monoculture and coculture component bundles coincide. -/
theorem LVStochParams.ext_components (p₁ p₂ : LVStochParams) :
    p₁ = p₂ ↔
      p₁.toMonoParamsS = p₂.toMonoParamsS ∧
      p₁.toMonoParamsR = p₂.toMonoParamsR ∧
      p₁.toCoInterParamsS = p₂.toCoInterParamsS ∧
      p₁.toCoInterParamsR = p₂.toCoInterParamsR := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨hS, hR, hCoS, hCoR⟩
    rcases p₁ with ⟨⟨_, _, _, _, _, _⟩, _, _, _, _, _, _⟩
    rcases p₂ with ⟨⟨_, _, _, _, _, _⟩, _, _, _, _, _, _⟩
    simp only [LVStochParams.toMonoParamsS_def, LVStochParams.toMonoParamsR_def,
      LVStochParams.toCoInterParamsS_def, LVStochParams.toCoInterParamsR_def,
      MonoParams.mk.injEq, CoInterParams.mk.injEq] at hS hR hCoS hCoR
    rcases hS with ⟨rfl, rfl, rfl, rfl⟩
    rcases hR with ⟨rfl, rfl, rfl, rfl⟩
    rcases hCoS with ⟨rfl, rfl⟩
    rcases hCoR with ⟨rfl, rfl⟩
    rfl

/-- Positivity of `p.toLVDetParams` is equivalent to positivity of both projected monoculture
parameter vectors `p.toMonoParamsS` and `p.toMonoParamsR`. -/
theorem LVStochParams.toLVDetParams_isPositive_iff (p : LVStochParams) :
    p.toLVDetParams.IsPositive ↔ p.toMonoParamsS.IsPositive ∧ p.toMonoParamsR.IsPositive := by
  simp only [LVDetParams.isPositive_iff, MonoParams.isPositive_iff,
    LVStochParams.toMonoParamsS_r, LVStochParams.toMonoParamsS_K,
    LVStochParams.toMonoParamsR_r, LVStochParams.toMonoParamsR_K]
  tauto

/-- Domain admissibility of `p : LVStochParams` is equivalent to domain admissibility of all
four projected monoculture and coculture component bundles. -/
theorem LVStochParams.isAdmissible_iff_components (p : LVStochParams) :
    p.IsAdmissible ↔
      p.toMonoParamsS.IsAdmissible ∧ p.toMonoParamsR.IsAdmissible ∧
      p.toCoInterParamsS.IsAdmissible ∧ p.toCoInterParamsR.IsAdmissible := by
  simp only [LVStochParams.isAdmissible_iff, LVDetParams.isPositive_iff,
    MonoParams.isAdmissible_iff, CoInterParams.isAdmissible_iff,
    LVStochParams.toMonoParamsS_δ, LVStochParams.toMonoParamsS_r,
    LVStochParams.toMonoParamsS_K, LVStochParams.toMonoParamsS_γ,
    LVStochParams.toMonoParamsR_δ, LVStochParams.toMonoParamsR_r,
    LVStochParams.toMonoParamsR_K, LVStochParams.toMonoParamsR_γ,
    LVStochParams.toCoInterParamsS_σ, LVStochParams.toCoInterParamsR_σ]
  tauto

/-- In the unclipped monoculture regime (`0 ≤ lvBirthRawS p S 0`), the clipped stochastic birth
rate `lvBirthRateS p S 0` agrees with `bMono S p.toMonoParamsS`. -/
theorem lvBirthRateS_zero_right_eq_bMono (p : LVStochParams) (S : ℝ)
    (hb : 0 ≤ lvBirthRawS p S 0) :
    lvBirthRateS p S 0 = bMono S p.toMonoParamsS := by
  rw [lvBirthRateS_def, max_eq_left hb, lvBirthRawS_zero_right, bMono_def]
  simp

/-- In the unclipped monoculture regime (`0 ≤ lvDeathRawS p S 0`), the clipped stochastic death
rate `lvDeathRateS p S 0` agrees with `dMono S p.toMonoParamsS`. -/
theorem lvDeathRateS_zero_right_eq_dMono (p : LVStochParams) (S : ℝ)
    (hd : 0 ≤ lvDeathRawS p S 0) :
    lvDeathRateS p S 0 = dMono S p.toMonoParamsS := by
  rw [lvDeathRateS_def, max_eq_left hd, lvDeathRawS_zero_right, dMono_def]
  simp

/-- In the unclipped monoculture regime (`0 ≤ lvBirthRawR p 0 R`), the clipped stochastic birth
rate `lvBirthRateR p 0 R` agrees with `bMono R p.toMonoParamsR`. -/
theorem lvBirthRateR_zero_left_eq_bMono (p : LVStochParams) (R : ℝ)
    (hb : 0 ≤ lvBirthRawR p 0 R) :
    lvBirthRateR p 0 R = bMono R p.toMonoParamsR := by
  rw [lvBirthRateR_def, max_eq_left hb, lvBirthRawR_zero_left, bMono_def]
  simp

/-- In the unclipped monoculture regime (`0 ≤ lvDeathRawR p 0 R`), the clipped stochastic death
rate `lvDeathRateR p 0 R` agrees with `dMono R p.toMonoParamsR`. -/
theorem lvDeathRateR_zero_left_eq_dMono (p : LVStochParams) (R : ℝ)
    (hd : 0 ≤ lvDeathRawR p 0 R) :
    lvDeathRateR p 0 R = dMono R p.toMonoParamsR := by
  rw [lvDeathRateR_def, max_eq_left hd, lvDeathRawR_zero_left, dMono_def]
  simp

/-- In the unclipped coculture regime (`0 ≤ lvBirthRawS p S R`), the clipped stochastic birth
rate `lvBirthRateS p S R` agrees with `bCo S R p.toMonoParamsS p.toCoInterParamsS`. -/
theorem lvBirthRateS_eq_bCo (p : LVStochParams) (S R : ℝ)
    (hb : 0 ≤ lvBirthRawS p S R) :
    lvBirthRateS p S R = bCo S R p.toMonoParamsS p.toCoInterParamsS := by
  rw [lvBirthRateS_def, max_eq_left hb, lvBirthRawS_def, bCo_def]
  simp
  ring

/-- In the unclipped coculture regime (`0 ≤ lvDeathRawS p S R`), the clipped stochastic death
rate `lvDeathRateS p S R` agrees with `dCo S R p.toMonoParamsS p.toCoInterParamsS`. -/
theorem lvDeathRateS_eq_dCo (p : LVStochParams) (S R : ℝ)
    (hd : 0 ≤ lvDeathRawS p S R) :
    lvDeathRateS p S R = dCo S R p.toMonoParamsS p.toCoInterParamsS := by
  rw [lvDeathRateS_def, max_eq_left hd, lvDeathRawS_def, dCo_def]
  simp
  ring

/-- In the unclipped coculture regime (`0 ≤ lvBirthRawR p S R`), the clipped stochastic birth
rate `lvBirthRateR p S R` agrees with `bCo R S p.toMonoParamsR p.toCoInterParamsR`. -/
theorem lvBirthRateR_eq_bCo (p : LVStochParams) (S R : ℝ)
    (hb : 0 ≤ lvBirthRawR p S R) :
    lvBirthRateR p S R = bCo R S p.toMonoParamsR p.toCoInterParamsR := by
  rw [lvBirthRateR_def, max_eq_left hb, lvBirthRawR_def, bCo_def]
  simp only [LVStochParams.toMonoParamsR_δ, LVStochParams.toMonoParamsR_r,
    LVStochParams.toMonoParamsR_K, LVStochParams.toMonoParamsR_γ,
    LVStochParams.toCoInterParamsR_σ, LVStochParams.toCoInterParamsR_α]
  ring

/-- In the unclipped coculture regime (`0 ≤ lvDeathRawR p S R`), the clipped stochastic death
rate `lvDeathRateR p S R` agrees with `dCo R S p.toMonoParamsR p.toCoInterParamsR`. -/
theorem lvDeathRateR_eq_dCo (p : LVStochParams) (S R : ℝ)
    (hd : 0 ≤ lvDeathRawR p S R) :
    lvDeathRateR p S R = dCo R S p.toMonoParamsR p.toCoInterParamsR := by
  rw [lvDeathRateR_def, max_eq_left hd, lvDeathRawR_def, dCo_def]
  simp only [LVStochParams.toMonoParamsR_δ, LVStochParams.toMonoParamsR_r,
    LVStochParams.toMonoParamsR_K, LVStochParams.toMonoParamsR_γ,
    LVStochParams.toCoInterParamsR_σ, LVStochParams.toCoInterParamsR_α]
  ring

/-! ### End-to-End 12-Parameter Sequential Recovery -/

/-- End-to-end 12-parameter sequential recovery theorem on general finite sample grids: given
`p : LVStochParams` with positive deterministic parameters (`p.toLVDetParams.IsPositive`) and
nonzero interspecies interactions (`p.αS ≠ 0`, `p.αR ≠ 0`), exact unclipped monoculture
observations containing two distinct positive densities for `S` and `R` together with exact
unclipped coculture observations containing at least one strictly positive state `(NSco k₀,
NRco k₀)` uniquely recover `(p.toMonoParamsS, p.toMonoParamsR, p.toCoInterParamsS,
p.toCoInterParamsR)` among all positive candidates `(θS, θR, φS, φR)` as the unique
zero-residual minimizers of the four sequential $\ell_2$ objectives. -/
theorem lvStochParams_sequential_recovery
    {ιS ιR ιCo : Type*} (ptsS : Finset ιS) (ptsR : Finset ιR) (ptsCo : Finset ιCo)
    (p : LVStochParams) (hp : p.toLVDetParams.IsPositive)
    (hαS : p.αS ≠ 0) (hαR : p.αR ≠ 0)
    (NSmono : ιS → ℝ) {i₁ i₂ : ιS} (hi₁ : i₁ ∈ ptsS) (hi₂ : i₂ ∈ ptsS)
    (hS₁ : 0 < NSmono i₁) (hS₂ : 0 < NSmono i₂) (hSne : NSmono i₁ ≠ NSmono i₂)
    (hunclipS : ∀ i ∈ ptsS,
      0 ≤ lvBirthRawS p (NSmono i) 0 ∧ 0 ≤ lvDeathRawS p (NSmono i) 0)
    (NRmono : ιR → ℝ) {j₁ j₂ : ιR} (hj₁ : j₁ ∈ ptsR) (hj₂ : j₂ ∈ ptsR)
    (hR₁ : 0 < NRmono j₁) (hR₂ : 0 < NRmono j₂) (hRne : NRmono j₁ ≠ NRmono j₂)
    (hunclipR : ∀ j ∈ ptsR,
      0 ≤ lvBirthRawR p 0 (NRmono j) ∧ 0 ≤ lvDeathRawR p 0 (NRmono j))
    (NSco NRco : ιCo → ℝ) {k₀ : ιCo} (hk₀ : k₀ ∈ ptsCo)
    (hS₀ : 0 < NSco k₀) (hR₀ : 0 < NRco k₀)
    (hunclipCo : ∀ k ∈ ptsCo,
      0 ≤ lvBirthRawS p (NSco k) (NRco k) ∧ 0 ≤ lvDeathRawS p (NSco k) (NRco k) ∧
      0 ≤ lvBirthRawR p (NSco k) (NRco k) ∧ 0 ≤ lvDeathRawR p (NSco k) (NRco k))
    (θS θR : MonoParams) (hθS : θS.IsPositive) (hθR : θR.IsPositive)
    (φS φR : CoInterParams) :
    (monoL2Objective ptsS NSmono
        (fun i ↦ lvBirthRateS p (NSmono i) 0)
        (fun i ↦ lvDeathRateS p (NSmono i) 0) θS = 0 ∧
      monoL2Objective ptsR NRmono
        (fun j ↦ lvBirthRateR p 0 (NRmono j))
        (fun j ↦ lvDeathRateR p 0 (NRmono j)) θR = 0 ∧
      coL2ObjectiveS ptsCo NSco NRco
        (fun k ↦ lvBirthRateS p (NSco k) (NRco k))
        (fun k ↦ lvDeathRateS p (NSco k) (NRco k)) θS φS = 0 ∧
      coL2ObjectiveR ptsCo NSco NRco
        (fun k ↦ lvBirthRateR p (NSco k) (NRco k))
        (fun k ↦ lvDeathRateR p (NSco k) (NRco k)) θR φR = 0) ↔
      θS = p.toMonoParamsS ∧ θR = p.toMonoParamsR ∧
        φS = p.toCoInterParamsS ∧ φR = p.toCoInterParamsR := by
  obtain ⟨hpS, hpR⟩ := (p.toLVDetParams_isPositive_iff).mp hp
  have hexactMonoS : ∀ i ∈ ptsS,
      lvBirthRateS p (NSmono i) 0 = bMono (NSmono i) p.toMonoParamsS ∧
      lvDeathRateS p (NSmono i) 0 = dMono (NSmono i) p.toMonoParamsS := fun i hi ↦
    ⟨lvBirthRateS_zero_right_eq_bMono p (NSmono i) (hunclipS i hi).1,
     lvDeathRateS_zero_right_eq_dMono p (NSmono i) (hunclipS i hi).2⟩
  have hexactMonoR : ∀ j ∈ ptsR,
      lvBirthRateR p 0 (NRmono j) = bMono (NRmono j) p.toMonoParamsR ∧
      lvDeathRateR p 0 (NRmono j) = dMono (NRmono j) p.toMonoParamsR := fun j hj ↦
    ⟨lvBirthRateR_zero_left_eq_bMono p (NRmono j) (hunclipR j hj).1,
     lvDeathRateR_zero_left_eq_dMono p (NRmono j) (hunclipR j hj).2⟩
  have hexactCoS : ∀ k ∈ ptsCo,
      lvBirthRateS p (NSco k) (NRco k) = bCo (NSco k) (NRco k) p.toMonoParamsS p.toCoInterParamsS ∧
      lvDeathRateS p (NSco k) (NRco k) =
        dCo (NSco k) (NRco k) p.toMonoParamsS p.toCoInterParamsS := fun k hk ↦
    ⟨lvBirthRateS_eq_bCo p (NSco k) (NRco k) (hunclipCo k hk).1,
     lvDeathRateS_eq_dCo p (NSco k) (NRco k) (hunclipCo k hk).2.1⟩
  have hexactCoR : ∀ k ∈ ptsCo,
      lvBirthRateR p (NSco k) (NRco k) = bCo (NRco k) (NSco k) p.toMonoParamsR p.toCoInterParamsR ∧
      lvDeathRateR p (NSco k) (NRco k) =
        dCo (NRco k) (NSco k) p.toMonoParamsR p.toCoInterParamsR := fun k hk ↦
    ⟨lvBirthRateR_eq_bCo p (NSco k) (NRco k) (hunclipCo k hk).2.2.1,
     lvDeathRateR_eq_dCo p (NSco k) (NRco k) (hunclipCo k hk).2.2.2⟩
  have hmS := monoL2Objective_eq_zero_iff ptsS NSmono
    (fun i ↦ lvBirthRateS p (NSmono i) 0)
    (fun i ↦ lvDeathRateS p (NSmono i) 0)
    hpS hθS hexactMonoS hi₁ hi₂ hS₁ hS₂ hSne
  have hmR := monoL2Objective_eq_zero_iff ptsR NRmono
    (fun j ↦ lvBirthRateR p 0 (NRmono j))
    (fun j ↦ lvDeathRateR p 0 (NRmono j))
    hpR hθR hexactMonoR hj₁ hj₂ hR₁ hR₂ hRne
  have hcS := coL2ObjectiveS_eq_zero_iff ptsCo NSco NRco
    (fun k ↦ lvBirthRateS p (NSco k) (NRco k))
    (fun k ↦ lvDeathRateS p (NSco k) (NRco k))
    p.toMonoParamsS hpS hαS hexactCoS hk₀ hS₀ hR₀ (φ := φS)
  have hcR := coL2ObjectiveR_eq_zero_iff ptsCo NSco NRco
    (fun k ↦ lvBirthRateR p (NSco k) (NRco k))
    (fun k ↦ lvDeathRateR p (NSco k) (NRco k))
    p.toMonoParamsR hpR hαR hexactCoR hk₀ hS₀ hR₀ (φ := φR)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain rfl := hmS.mp h1
    obtain rfl := hmR.mp h2
    exact ⟨rfl, rfl, hcS.mp h3, hcR.mp h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hmS.mpr rfl, hmR.mpr rfl, hcS.mpr rfl, hcR.mpr rfl⟩

/-- Specialized 12-parameter sequential recovery theorem using two distinct positive monoculture
states `S₁ ≠ S₂` for `S`, two distinct positive monoculture states `R₁ ≠ R₂` for `R`, and one
strictly positive coculture state `(S₀, R₀)` in the unclipped regime. -/
theorem lvStochParams_sequential_recovery_on_states
    (p : LVStochParams) (hp : p.toLVDetParams.IsPositive)
    (hαS : p.αS ≠ 0) (hαR : p.αR ≠ 0)
    (S₁ S₂ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hSne : S₁ ≠ S₂)
    (hbS₁ : 0 ≤ lvBirthRawS p S₁ 0) (hdS₁ : 0 ≤ lvDeathRawS p S₁ 0)
    (hbS₂ : 0 ≤ lvBirthRawS p S₂ 0) (hdS₂ : 0 ≤ lvDeathRawS p S₂ 0)
    (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hRne : R₁ ≠ R₂)
    (hbR₁ : 0 ≤ lvBirthRawR p 0 R₁) (hdR₁ : 0 ≤ lvDeathRawR p 0 R₁)
    (hbR₂ : 0 ≤ lvBirthRawR p 0 R₂) (hdR₂ : 0 ≤ lvDeathRawR p 0 R₂)
    (S₀ R₀ : ℝ) (hS₀ : 0 < S₀) (hR₀ : 0 < R₀)
    (hbCoS : 0 ≤ lvBirthRawS p S₀ R₀) (hdCoS : 0 ≤ lvDeathRawS p S₀ R₀)
    (hbCoR : 0 ≤ lvBirthRawR p S₀ R₀) (hdCoR : 0 ≤ lvDeathRawR p S₀ R₀)
    (θS θR : MonoParams) (hθS : θS.IsPositive) (hθR : θR.IsPositive)
    (φS φR : CoInterParams) :
    (monoL2Objective (Finset.univ : Finset (Fin 2)) (![S₁, S₂] : Fin 2 → ℝ)
        (fun i ↦ lvBirthRateS p ((![S₁, S₂] : Fin 2 → ℝ) i) 0)
        (fun i ↦ lvDeathRateS p ((![S₁, S₂] : Fin 2 → ℝ) i) 0) θS = 0 ∧
      monoL2Objective (Finset.univ : Finset (Fin 2)) (![R₁, R₂] : Fin 2 → ℝ)
        (fun j ↦ lvBirthRateR p 0 ((![R₁, R₂] : Fin 2 → ℝ) j))
        (fun j ↦ lvDeathRateR p 0 ((![R₁, R₂] : Fin 2 → ℝ) j)) θR = 0 ∧
      coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ S₀) (fun _ ↦ R₀)
        (fun _ ↦ lvBirthRateS p S₀ R₀) (fun _ ↦ lvDeathRateS p S₀ R₀) θS φS = 0 ∧
      coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ S₀) (fun _ ↦ R₀)
        (fun _ ↦ lvBirthRateR p S₀ R₀) (fun _ ↦ lvDeathRateR p S₀ R₀) θR φR = 0) ↔
      θS = p.toMonoParamsS ∧ θR = p.toMonoParamsR ∧
        φS = p.toCoInterParamsS ∧ φR = p.toCoInterParamsR := by
  refine lvStochParams_sequential_recovery
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ({()} : Finset Unit)
    p hp hαS hαR
    (![S₁, S₂] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
    hS₁ hS₂ hSne ?_
    (![R₁, R₂] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
    hR₁ hR₂ hRne ?_
    (fun _ ↦ S₀) (fun _ ↦ R₀) (Finset.mem_singleton_self ()) hS₀ hR₀ ?_
    θS θR hθS hθR φS φR
  · intro i _
    fin_cases i
    · exact ⟨hbS₁, hdS₁⟩
    · exact ⟨hbS₂, hdS₂⟩
  · intro j _
    fin_cases j
    · exact ⟨hbR₁, hdR₁⟩
    · exact ⟨hbR₂, hdR₂⟩
  · intro _ _
    exact ⟨hbCoS, hdCoS, hbCoR, hdCoR⟩

/-- Parameter-bundle formulation of `lvStochParams_sequential_recovery`: a candidate
`p' : LVStochParams` with `p'.toLVDetParams.IsPositive` achieves zero residual across all four
sequential $\ell_2$ objectives if and only if `p' = p`. -/
theorem lvStochParams_sequential_recovery_param
    {ιS ιR ιCo : Type*} (ptsS : Finset ιS) (ptsR : Finset ιR) (ptsCo : Finset ιCo)
    (p : LVStochParams) (hp : p.toLVDetParams.IsPositive)
    (hαS : p.αS ≠ 0) (hαR : p.αR ≠ 0)
    (NSmono : ιS → ℝ) {i₁ i₂ : ιS} (hi₁ : i₁ ∈ ptsS) (hi₂ : i₂ ∈ ptsS)
    (hS₁ : 0 < NSmono i₁) (hS₂ : 0 < NSmono i₂) (hSne : NSmono i₁ ≠ NSmono i₂)
    (hunclipS : ∀ i ∈ ptsS,
      0 ≤ lvBirthRawS p (NSmono i) 0 ∧ 0 ≤ lvDeathRawS p (NSmono i) 0)
    (NRmono : ιR → ℝ) {j₁ j₂ : ιR} (hj₁ : j₁ ∈ ptsR) (hj₂ : j₂ ∈ ptsR)
    (hR₁ : 0 < NRmono j₁) (hR₂ : 0 < NRmono j₂) (hRne : NRmono j₁ ≠ NRmono j₂)
    (hunclipR : ∀ j ∈ ptsR,
      0 ≤ lvBirthRawR p 0 (NRmono j) ∧ 0 ≤ lvDeathRawR p 0 (NRmono j))
    (NSco NRco : ιCo → ℝ) {k₀ : ιCo} (hk₀ : k₀ ∈ ptsCo)
    (hS₀ : 0 < NSco k₀) (hR₀ : 0 < NRco k₀)
    (hunclipCo : ∀ k ∈ ptsCo,
      0 ≤ lvBirthRawS p (NSco k) (NRco k) ∧ 0 ≤ lvDeathRawS p (NSco k) (NRco k) ∧
      0 ≤ lvBirthRawR p (NSco k) (NRco k) ∧ 0 ≤ lvDeathRawR p (NSco k) (NRco k))
    (p' : LVStochParams) (hp' : p'.toLVDetParams.IsPositive) :
    (monoL2Objective ptsS NSmono
        (fun i ↦ lvBirthRateS p (NSmono i) 0)
        (fun i ↦ lvDeathRateS p (NSmono i) 0) p'.toMonoParamsS = 0 ∧
      monoL2Objective ptsR NRmono
        (fun j ↦ lvBirthRateR p 0 (NRmono j))
        (fun j ↦ lvDeathRateR p 0 (NRmono j)) p'.toMonoParamsR = 0 ∧
      coL2ObjectiveS ptsCo NSco NRco
        (fun k ↦ lvBirthRateS p (NSco k) (NRco k))
        (fun k ↦ lvDeathRateS p (NSco k) (NRco k))
        p'.toMonoParamsS p'.toCoInterParamsS = 0 ∧
      coL2ObjectiveR ptsCo NSco NRco
        (fun k ↦ lvBirthRateR p (NSco k) (NRco k))
        (fun k ↦ lvDeathRateR p (NSco k) (NRco k))
        p'.toMonoParamsR p'.toCoInterParamsR = 0) ↔
      p' = p := by
  obtain ⟨hp'S, hp'R⟩ := (p'.toLVDetParams_isPositive_iff).mp hp'
  exact (lvStochParams_sequential_recovery ptsS ptsR ptsCo p hp hαS hαR
    NSmono hi₁ hi₂ hS₁ hS₂ hSne hunclipS
    NRmono hj₁ hj₂ hR₁ hR₂ hRne hunclipR
    NSco NRco hk₀ hS₀ hR₀ hunclipCo
    p'.toMonoParamsS p'.toMonoParamsR hp'S hp'R
    p'.toCoInterParamsS p'.toCoInterParamsR).trans
    (LVStochParams.ext_components p' p).symm

/-! ### Intended-Domain Joint Non-Vacuity Across Cell Lines and Interaction Regimes -/

private lemma pc3Params_rS (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).rS = 0.293 := rfl
private lemma pc3Params_rR (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).rR = 0.363 := rfl
private lemma pc3Params_KS (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).KS = 843 := rfl
private lemma pc3Params_KR (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).KR = 2217 := rfl
private lemma pc3Params_αS (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).αS = 0.027 := rfl
private lemma pc3Params_αR (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).αR = 0.159 := rfl
private lemma pc3Params_δS (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).δS = 0.3784 := rfl
private lemma pc3Params_δR (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).δR = 0.3396 := rfl
private lemma pc3Params_γS (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).γS = γS := rfl
private lemma pc3Params_γR (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).γR = γR := rfl
private lemma pc3Params_σS (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).σS = σS := rfl
private lemma pc3Params_σR (γS γR σS σR : ℝ) : (pc3Params γS γR σS σR).σR = σR := rfl

private lemma du145Params_rS (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).rS = 0.306 := rfl
private lemma du145Params_rR (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).rR = 0.21 := rfl
private lemma du145Params_KS (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).KS = 724 := rfl
private lemma du145Params_KR (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).KR = 1388 := rfl
private lemma du145Params_αS (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).αS = -0.501 := rfl
private lemma du145Params_αR (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).αR = 0.221 := rfl
private lemma du145Params_δS (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).δS = 0.3784 := rfl
private lemma du145Params_δR (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).δR = 0.3396 := rfl
private lemma du145Params_γS (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).γS = γS := rfl
private lemma du145Params_γR (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).γR = γR := rfl
private lemma du145Params_σS (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).σS = σS := rfl
private lemma du145Params_σR (γS γR σS σR : ℝ) : (du145Params γS γR σS σR).σR = σR := rfl

private lemma pc3SensitiveCo_σ : pc3SensitiveCo.σ = 0.5 := rfl
private lemma pc3SensitiveCo_α : pc3SensitiveCo.α = 0.027 := rfl
private lemma pc3ResistantCo_σ : pc3ResistantCo.σ = 0.5 := rfl
private lemma pc3ResistantCo_α : pc3ResistantCo.α = 0.159 := rfl

/-- The DU145 prostate cancer cell line parameters (`du145Params 0.5 0.5 0.5 0.5`) are
simultaneously domain-admissible (`IsAdmissible`) and belong to the `S` antagonizes `R`
ecological interaction regime (`αS < 0 < αR`). -/
theorem du145_isAdmissible_and_sAntagonizesR :
    let p := du145Params 0.5 0.5 0.5 0.5
    p.IsAdmissible ∧ classifyInteraction p.αS p.αR = .sAntagonizesR := by
  intro p
  have hhalf : (0.5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨du145Params_isAdmissible hhalf hhalf hhalf hhalf,
    du145Params_interaction 0.5 0.5 0.5 0.5⟩

/-- Concrete DU145 benchmark witness: at `S = 723 = KS - 1`, shifting `σR` from `0`
(death-regulated) to `1` (birth-regulated) strictly increases the supercritical branching
survival probability of resistant DU145 cells. -/
theorem du145_branchingSurvivalProb_strictMono :
    let p := du145Params 0.5 0.5 0.5 0
    branchingSurvivalProb (perCapitaBirthR { p with σR := 0 } 723)
        (perCapitaDeathR { p with σR := 0 } 723) <
      branchingSurvivalProb (perCapitaBirthR { p with σR := 1 } 723)
        (perCapitaDeathR { p with σR := 1 } 723) := by
  intro p
  have hrR : 0 < p.rR := by rw [du145Params_rR]; norm_num
  have hKR : 0 < p.KR := by rw [du145Params_KR]; norm_num
  have hαR : 0 < p.αR := by rw [du145Params_αR]; norm_num
  have hd0 : 0 ≤ perCapitaDeathR { p with σR := 0 } 723 := by
    rw [perCapitaDeathR_def]
    dsimp only
    rw [du145Params_δR, du145Params_rR, du145Params_KR, du145Params_αR]
    norm_num
  have hsup0 : perCapitaDeathR { p with σR := 0 } 723 <
      perCapitaBirthR { p with σR := 0 } 723 := by
    rw [perCapitaDeathR_def, perCapitaBirthR_def]
    dsimp only
    rw [du145Params_δR, du145Params_rR, du145Params_KR, du145Params_αR]
    norm_num
  have hd1 : 0 ≤ perCapitaDeathR { p with σR := 1 } 723 := by
    rw [perCapitaDeathR_def]
    dsimp only
    rw [du145Params_δR, du145Params_rR]
    norm_num
  have hsup1 : perCapitaDeathR { p with σR := 1 } 723 <
      perCapitaBirthR { p with σR := 1 } 723 := by
    rw [perCapitaDeathR_def, perCapitaBirthR_def]
    dsimp only
    rw [du145Params_δR, du145Params_rR, du145Params_KR, du145Params_αR]
    norm_num
  exact branchingSurvivalProb_strictMono_sigmaR_of_alphaR_pos p
    (by norm_num) hrR hKR hαR (by norm_num) hd0 hsup0 hd1 hsup1

private lemma pc3_family_admissible_and_recovery {αS αR : ℝ}
    (hαS : αS ≠ 0) (hαR : αR ≠ 0)
    (hαS_lo : -1 ≤ αS) (hαS_hi : αS ≤ 1)
    (hαR_lo : -1 ≤ αR) (hαR_hi : αR ≤ 1) :
    let p : LVStochParams := { pc3Params 0.5 0.5 0.5 0.5 with αS := αS, αR := αR }
    p.IsAdmissible ∧
      ∀ (θS θR : MonoParams), θS.IsPositive → θR.IsPositive →
        ∀ (φS φR : CoInterParams),
          (monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun i ↦ lvBirthRateS p ((![100, 200] : Fin 2 → ℝ) i) 0)
              (fun i ↦ lvDeathRateS p ((![100, 200] : Fin 2 → ℝ) i) 0) θS = 0 ∧
            monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun j ↦ lvBirthRateR p 0 ((![100, 200] : Fin 2 → ℝ) j))
              (fun j ↦ lvDeathRateR p 0 ((![100, 200] : Fin 2 → ℝ) j)) θR = 0 ∧
            coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateS p 100 200)
              (fun _ ↦ lvDeathRateS p 100 200) θS φS = 0 ∧
            coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateR p 100 200)
              (fun _ ↦ lvDeathRateR p 100 200) θR φR = 0) ↔
            θS = p.toMonoParamsS ∧ θR = p.toMonoParamsR ∧
              φS = p.toCoInterParamsS ∧ φR = p.toCoInterParamsR := by
  intro p
  have hhalf : (0.5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hbase := (pc3Params 0.5 0.5 0.5 0.5).isAdmissible_iff_components.mp
    (pc3Params_isAdmissible hhalf hhalf hhalf hhalf)
  have hadm : p.IsAdmissible := by
    rw [p.isAdmissible_iff_components]
    refine ⟨hbase.1, hbase.2.1, ?_, ?_⟩
    · rw [CoInterParams.isAdmissible_iff, LVStochParams.toCoInterParamsS_σ]
      exact hhalf
    · rw [CoInterParams.isAdmissible_iff, LVStochParams.toCoInterParamsR_σ]
      exact hhalf
  refine ⟨hadm, fun θS θR hθS hθR φS φR ↦ ?_⟩
  refine lvStochParams_sequential_recovery_on_states p hadm.1 hαS hαR
    100 200 (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_
    100 200 (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_
    100 200 (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_
    θS θR hθS hθR φS φR
  all_goals
    first
    | (rw [lvBirthRawS_def]; dsimp only [p]
       rw [pc3Params_δS, pc3Params_rS, pc3Params_KS, pc3Params_γS, pc3Params_σS]; linarith)
    | (rw [lvDeathRawS_def]; dsimp only [p]
       rw [pc3Params_δS, pc3Params_rS, pc3Params_KS, pc3Params_γS, pc3Params_σS]; linarith)
    | (rw [lvBirthRawR_def]; dsimp only [p]
       rw [pc3Params_δR, pc3Params_rR, pc3Params_KR, pc3Params_γR, pc3Params_σR]; linarith)
    | (rw [lvDeathRawR_def]; dsimp only [p]
       rw [pc3Params_δR, pc3Params_rR, pc3Params_KR, pc3Params_γR, pc3Params_σR]; linarith)

/-- Full 12-parameter sequential recovery witness on the PC3 prostate cancer cell line
(`pc3Params 0.5 0.5 0.5 0.5`): `p` is domain-admissible and uniquely recovered across all
twelve parameters from monoculture densities `100, 200` and coculture state `(100, 200)`. -/
theorem pc3_full_12param_recovery :
    (pc3Params 0.5 0.5 0.5 0.5).IsAdmissible ∧
      ∀ (θS θR : MonoParams), θS.IsPositive → θR.IsPositive →
        ∀ (φS φR : CoInterParams),
          (monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun i ↦ lvBirthRateS (pc3Params 0.5 0.5 0.5 0.5)
                ((![100, 200] : Fin 2 → ℝ) i) 0)
              (fun i ↦ lvDeathRateS (pc3Params 0.5 0.5 0.5 0.5)
                ((![100, 200] : Fin 2 → ℝ) i) 0) θS = 0 ∧
            monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun j ↦ lvBirthRateR (pc3Params 0.5 0.5 0.5 0.5) 0
                ((![100, 200] : Fin 2 → ℝ) j))
              (fun j ↦ lvDeathRateR (pc3Params 0.5 0.5 0.5 0.5) 0
                ((![100, 200] : Fin 2 → ℝ) j)) θR = 0 ∧
            coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateS (pc3Params 0.5 0.5 0.5 0.5) 100 200)
              (fun _ ↦ lvDeathRateS (pc3Params 0.5 0.5 0.5 0.5) 100 200) θS φS = 0 ∧
            coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateR (pc3Params 0.5 0.5 0.5 0.5) 100 200)
              (fun _ ↦ lvDeathRateR (pc3Params 0.5 0.5 0.5 0.5) 100 200) θR φR = 0) ↔
            θS = (pc3Params 0.5 0.5 0.5 0.5).toMonoParamsS ∧
            θR = (pc3Params 0.5 0.5 0.5 0.5).toMonoParamsR ∧
            φS = (pc3Params 0.5 0.5 0.5 0.5).toCoInterParamsS ∧
            φR = (pc3Params 0.5 0.5 0.5 0.5).toCoInterParamsR :=
  pc3_family_admissible_and_recovery
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Full 12-parameter sequential recovery witness on the DU145 prostate cancer cell line
(`du145Params 0.5 0.5 0.5 0.5`): `p` is domain-admissible and uniquely recovered across all
twelve parameters from monoculture densities `100, 200` and coculture state `(100, 200)`. -/
theorem du145_full_12param_recovery :
    (du145Params 0.5 0.5 0.5 0.5).IsAdmissible ∧
      ∀ (θS θR : MonoParams), θS.IsPositive → θR.IsPositive →
        ∀ (φS φR : CoInterParams),
          (monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun i ↦ lvBirthRateS (du145Params 0.5 0.5 0.5 0.5)
                ((![100, 200] : Fin 2 → ℝ) i) 0)
              (fun i ↦ lvDeathRateS (du145Params 0.5 0.5 0.5 0.5)
                ((![100, 200] : Fin 2 → ℝ) i) 0) θS = 0 ∧
            monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun j ↦ lvBirthRateR (du145Params 0.5 0.5 0.5 0.5) 0
                ((![100, 200] : Fin 2 → ℝ) j))
              (fun j ↦ lvDeathRateR (du145Params 0.5 0.5 0.5 0.5) 0
                ((![100, 200] : Fin 2 → ℝ) j)) θR = 0 ∧
            coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateS (du145Params 0.5 0.5 0.5 0.5) 100 200)
              (fun _ ↦ lvDeathRateS (du145Params 0.5 0.5 0.5 0.5) 100 200) θS φS = 0 ∧
            coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateR (du145Params 0.5 0.5 0.5 0.5) 100 200)
              (fun _ ↦ lvDeathRateR (du145Params 0.5 0.5 0.5 0.5) 100 200) θR φR = 0) ↔
            θS = (du145Params 0.5 0.5 0.5 0.5).toMonoParamsS ∧
            θR = (du145Params 0.5 0.5 0.5 0.5).toMonoParamsR ∧
            φS = (du145Params 0.5 0.5 0.5 0.5).toCoInterParamsS ∧
            φR = (du145Params 0.5 0.5 0.5 0.5).toCoInterParamsR := by
  have hhalf : (0.5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hadm : (du145Params 0.5 0.5 0.5 0.5).IsAdmissible :=
    du145Params_isAdmissible hhalf hhalf hhalf hhalf
  have hαS : (du145Params 0.5 0.5 0.5 0.5).αS ≠ 0 := by rw [du145Params_αS]; norm_num
  have hαR : (du145Params 0.5 0.5 0.5 0.5).αR ≠ 0 := by rw [du145Params_αR]; norm_num
  refine ⟨hadm, fun θS θR hθS hθR φS φR ↦ ?_⟩
  refine lvStochParams_sequential_recovery_on_states (du145Params 0.5 0.5 0.5 0.5)
    hadm.1 hαS hαR
    100 200 (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_
    100 200 (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_
    100 200 (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_
    θS θR hθS hθR φS φR
  all_goals
    first
    | (rw [lvBirthRawS_def, du145Params_δS, du145Params_rS, du145Params_KS, du145Params_γS,
        du145Params_σS, du145Params_αS]; norm_num)
    | (rw [lvDeathRawS_def, du145Params_δS, du145Params_rS, du145Params_KS, du145Params_γS,
        du145Params_σS, du145Params_αS]; norm_num)
    | (rw [lvBirthRawR_def, du145Params_δR, du145Params_rR, du145Params_KR, du145Params_γR,
        du145Params_σR, du145Params_αR]; norm_num)
    | (rw [lvDeathRawR_def, du145Params_δR, du145Params_rR, du145Params_KR, du145Params_γR,
        du145Params_σR, du145Params_αR]; norm_num)

/-- Joint intended-domain non-vacuity across all four nonzero-coupling ecological interaction
regimes (`.competitive`, `.sAntagonizesR`, `.rAntagonizesS`, `.mutualistic`): taking `αS = ±0.5`
and `αR = ±0.5` on the PC3 baseline parameters simultaneously yields domain admissibility, the
exact interaction classification, and full 12-parameter sequential recovery. -/
theorem all_four_interaction_regimes_witness :
    ({ pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 }.IsAdmissible ∧
      classifyInteraction 0.5 0.5 = .competitive ∧
      ∀ (θS θR : MonoParams), θS.IsPositive → θR.IsPositive →
        ∀ (φS φR : CoInterParams),
          (monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun i ↦ lvBirthRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0)
              (fun i ↦ lvDeathRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0) θS = 0 ∧
            monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun j ↦ lvBirthRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j))
              (fun j ↦ lvDeathRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j)) θR = 0 ∧
            coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 } 100 200)
              (fun _ ↦ lvDeathRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 } 100 200) θS φS = 0 ∧
            coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 } 100 200)
              (fun _ ↦ lvDeathRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 } 100 200) θR φR = 0) ↔
            θS = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 }.toMonoParamsS ∧
            θR = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 }.toMonoParamsR ∧
            φS = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 }.toCoInterParamsS ∧
            φR = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := 0.5 }.toCoInterParamsR) ∧
    ({ pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 }.IsAdmissible ∧
      classifyInteraction (-0.5) 0.5 = .sAntagonizesR ∧
      ∀ (θS θR : MonoParams), θS.IsPositive → θR.IsPositive →
        ∀ (φS φR : CoInterParams),
          (monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun i ↦ lvBirthRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0)
              (fun i ↦ lvDeathRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0) θS = 0 ∧
            monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun j ↦ lvBirthRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j))
              (fun j ↦ lvDeathRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j)) θR = 0 ∧
            coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 } 100 200)
              (fun _ ↦ lvDeathRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 } 100 200) θS φS = 0 ∧
            coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 } 100 200)
              (fun _ ↦ lvDeathRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 } 100 200) θR φR = 0) ↔
            θS = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 }.toMonoParamsS ∧
            θR = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 }.toMonoParamsR ∧
            φS = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 }.toCoInterParamsS ∧
            φR = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := 0.5 }.toCoInterParamsR) ∧
    ({ pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 }.IsAdmissible ∧
      classifyInteraction 0.5 (-0.5) = .rAntagonizesS ∧
      ∀ (θS θR : MonoParams), θS.IsPositive → θR.IsPositive →
        ∀ (φS φR : CoInterParams),
          (monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun i ↦ lvBirthRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0)
              (fun i ↦ lvDeathRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0) θS = 0 ∧
            monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun j ↦ lvBirthRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j))
              (fun j ↦ lvDeathRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j)) θR = 0 ∧
            coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 } 100 200)
              (fun _ ↦ lvDeathRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 } 100 200) θS φS = 0 ∧
            coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 } 100 200)
              (fun _ ↦ lvDeathRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 } 100 200) θR φR = 0) ↔
            θS = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 }.toMonoParamsS ∧
            θR = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 }.toMonoParamsR ∧
            φS = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 }.toCoInterParamsS ∧
            φR = { pc3Params 0.5 0.5 0.5 0.5 with αS := 0.5, αR := -0.5 }.toCoInterParamsR) ∧
    ({ pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 }.IsAdmissible ∧
      classifyInteraction (-0.5) (-0.5) = .mutualistic ∧
      ∀ (θS θR : MonoParams), θS.IsPositive → θR.IsPositive →
        ∀ (φS φR : CoInterParams),
          (monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun i ↦ lvBirthRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0)
              (fun i ↦ lvDeathRateS { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 }
                ((![100, 200] : Fin 2 → ℝ) i) 0) θS = 0 ∧
            monoL2Objective (Finset.univ : Finset (Fin 2)) (![100, 200] : Fin 2 → ℝ)
              (fun j ↦ lvBirthRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j))
              (fun j ↦ lvDeathRateR { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 } 0
                ((![100, 200] : Fin 2 → ℝ) j)) θR = 0 ∧
            coL2ObjectiveS ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 } 100 200)
              (fun _ ↦ lvDeathRateS
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 } 100 200) θS φS = 0 ∧
            coL2ObjectiveR ({()} : Finset Unit) (fun _ ↦ 100) (fun _ ↦ 200)
              (fun _ ↦ lvBirthRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 } 100 200)
              (fun _ ↦ lvDeathRateR
                { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 } 100 200) θR φR = 0) ↔
            θS = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 }.toMonoParamsS ∧
            θR = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 }.toMonoParamsR ∧
            φS = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 }.toCoInterParamsS ∧
            φR = { pc3Params 0.5 0.5 0.5 0.5 with αS := -0.5, αR := -0.5 }.toCoInterParamsR) := by
  have h1 := pc3_family_admissible_and_recovery (αS := 0.5) (αR := 0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := pc3_family_admissible_and_recovery (αS := -0.5) (αR := 0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := pc3_family_admissible_and_recovery (αS := 0.5) (αR := -0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := pc3_family_admissible_and_recovery (αS := -0.5) (αR := -0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨h1.1, (classifyInteraction_eq_competitive_iff _ _).2 ⟨by norm_num, by norm_num⟩, h1.2⟩,
    ⟨h2.1, (classifyInteraction_eq_sAntagonizesR_iff _ _).2 ⟨by norm_num, by norm_num⟩, h2.2⟩,
    ⟨h3.1, (classifyInteraction_eq_rAntagonizesS_iff _ _).2 ⟨by norm_num, by norm_num⟩, h3.2⟩,
    ⟨h4.1, (classifyInteraction_eq_mutualistic_iff _ _).2 ⟨by norm_num, by norm_num⟩, h4.2⟩⟩

/-! ### Compiled Source Discrepancy Counterexamples -/

/-- Counterexample witness for Erratum 1 (sensitive species): on noiseless coculture data
generated from `pc3Params 0.5 0.5 0.5 0.5` at `(S, R) = (100, 200)`, the literal Step 4
objective `coL2ObjectiveLiteralS` attains a strictly smaller value at the incorrect admissible
candidate `φWrong = ⟨0.5, 0⟩` than at the true parameter vector `pc3SensitiveCo`, strictly
violating argmin recovery. -/
theorem coL2ObjectiveLiteralS_strict_suboptimal_on_pc3 :
    let p := pc3Params 0.5 0.5 0.5 0.5
    let pts : Finset Unit := {()}
    let NS : Unit → ℝ := fun _ ↦ 100
    let NR : Unit → ℝ := fun _ ↦ 200
    let bShat : Unit → ℝ := fun q ↦ lvBirthRateS p (NS q) (NR q)
    let dShat : Unit → ℝ := fun q ↦ lvDeathRateS p (NS q) (NR q)
    let φWrong : CoInterParams := ⟨0.5, 0⟩
    φWrong.IsAdmissible ∧ φWrong ≠ pc3SensitiveCo ∧
      coL2ObjectiveLiteralS pts NS NR bShat dShat
          p.toMonoParamsS p.toMonoParamsR φWrong <
        coL2ObjectiveLiteralS pts NS NR bShat dShat
          p.toMonoParamsS p.toMonoParamsR pc3SensitiveCo := by
  intro p pts NS NR bShat dShat φWrong
  have hadm : φWrong.IsAdmissible := by
    rw [CoInterParams.isAdmissible_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hne : φWrong ≠ pc3SensitiveCo := by
    intro h
    have hα := congr_arg CoInterParams.α h
    rw [pc3SensitiveCo_α] at hα
    norm_num [φWrong] at hα
  have hbRaw : 0 ≤ lvBirthRawS p 100 200 := by
    rw [lvBirthRawS_def, pc3Params_δS, pc3Params_rS, pc3Params_KS, pc3Params_γS,
      pc3Params_σS, pc3Params_αS]
    norm_num
  have hdRaw : 0 ≤ lvDeathRawS p 100 200 := by
    rw [lvDeathRawS_def, pc3Params_δS, pc3Params_rS, pc3Params_KS, pc3Params_γS,
      pc3Params_σS, pc3Params_αS]
    norm_num
  refine ⟨hadm, hne, ?_⟩
  simp only [coL2ObjectiveLiteralS_def, pts, Finset.sum_singleton, bShat, dShat, NS, NR]
  rw [lvBirthRateS_eq_bCo p 100 200 hbRaw, lvDeathRateS_eq_dCo p 100 200 hdRaw]
  simp only [bCo_def, dCo_def, LVStochParams.toMonoParamsS_δ, LVStochParams.toMonoParamsS_r,
    LVStochParams.toMonoParamsS_K, LVStochParams.toMonoParamsS_γ,
    LVStochParams.toMonoParamsR_δ, LVStochParams.toMonoParamsR_r,
    LVStochParams.toMonoParamsR_K, LVStochParams.toMonoParamsR_γ,
    LVStochParams.toCoInterParamsS_σ, LVStochParams.toCoInterParamsS_α]
  rw [pc3Params_δS, pc3Params_rS, pc3Params_KS, pc3Params_γS, pc3Params_σS, pc3Params_αS,
    pc3Params_δR, pc3Params_rR, pc3Params_KR, pc3Params_γR, pc3SensitiveCo_σ, pc3SensitiveCo_α]
  norm_num [φWrong]

/-- Counterexample witness for Erratum 1 (resistant species): on noiseless coculture data
generated from `pc3Params 0.5 0.5 0.5 0.5` at `(S, R) = (100, 200)`, the literal Step 4
objective `coL2ObjectiveLiteralR` attains a strictly smaller value at the incorrect admissible
candidate `φWrong = ⟨0.5, 0⟩` than at the true parameter vector `pc3ResistantCo`, strictly
violating argmin recovery. -/
theorem coL2ObjectiveLiteralR_strict_suboptimal_on_pc3 :
    let p := pc3Params 0.5 0.5 0.5 0.5
    let pts : Finset Unit := {()}
    let NS : Unit → ℝ := fun _ ↦ 100
    let NR : Unit → ℝ := fun _ ↦ 200
    let bRhat : Unit → ℝ := fun q ↦ lvBirthRateR p (NS q) (NR q)
    let dRhat : Unit → ℝ := fun q ↦ lvDeathRateR p (NS q) (NR q)
    let φWrong : CoInterParams := ⟨0.5, 0⟩
    φWrong.IsAdmissible ∧ φWrong ≠ pc3ResistantCo ∧
      coL2ObjectiveLiteralR pts NS NR bRhat dRhat p.toMonoParamsR φWrong <
        coL2ObjectiveLiteralR pts NS NR bRhat dRhat p.toMonoParamsR pc3ResistantCo := by
  intro p pts NS NR bRhat dRhat φWrong
  have hadm : φWrong.IsAdmissible := by
    rw [CoInterParams.isAdmissible_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hne : φWrong ≠ pc3ResistantCo := by
    intro h
    have hα := congr_arg CoInterParams.α h
    rw [pc3ResistantCo_α] at hα
    norm_num [φWrong] at hα
  have hbRaw : 0 ≤ lvBirthRawR p 100 200 := by
    rw [lvBirthRawR_def, pc3Params_δR, pc3Params_rR, pc3Params_KR, pc3Params_γR,
      pc3Params_σR, pc3Params_αR]
    norm_num
  have hdRaw : 0 ≤ lvDeathRawR p 100 200 := by
    rw [lvDeathRawR_def, pc3Params_δR, pc3Params_rR, pc3Params_KR, pc3Params_γR,
      pc3Params_σR, pc3Params_αR]
    norm_num
  refine ⟨hadm, hne, ?_⟩
  simp only [coL2ObjectiveLiteralR_def, pts, Finset.sum_singleton, bRhat, dRhat, NS, NR]
  rw [lvBirthRateR_eq_bCo p 100 200 hbRaw, lvDeathRateR_eq_dCo p 100 200 hdRaw]
  simp only [bCo_def, dCo_def, LVStochParams.toMonoParamsR_δ, LVStochParams.toMonoParamsR_r,
    LVStochParams.toMonoParamsR_K, LVStochParams.toMonoParamsR_γ,
    LVStochParams.toCoInterParamsR_σ, LVStochParams.toCoInterParamsR_α]
  rw [pc3Params_δR, pc3Params_rR, pc3Params_KR, pc3Params_γR, pc3Params_σR, pc3Params_αR,
    pc3ResistantCo_σ, pc3ResistantCo_α]
  norm_num [φWrong]

/-- Counterexample witness for Erratum 2 (anti-MLE behavior): for any positive noise standard
deviation `0 < σ` and any prediction `pred ≠ data`, the literal Gaussian likelihood factor
(without the minus sign in the exponent) is strictly smaller at the exact match `pred = data`
than at `pred`, showing `pred = data` is a strict global minimum rather than a maximum. -/
theorem gaussianLikelihoodLiteralFactor_anti_mle {σ : ℝ} (hσ : 0 < σ) {data pred : ℝ}
    (hne : pred ≠ data) :
    gaussianLikelihoodLiteralFactor σ data data <
      gaussianLikelihoodLiteralFactor σ data pred := by
  rw [gaussianLikelihoodLiteralFactor_def, gaussianLikelihoodLiteralFactor_def]
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  have hsub : data - pred ≠ 0 := sub_ne_zero.mpr hne.symm
  have harg_pos : 0 < (data - pred) ^ 2 / (2 * σ ^ 2) := by positivity
  have hexp : Real.exp ((data - data) ^ 2 / (2 * σ ^ 2)) <
      Real.exp ((data - pred) ^ 2 / (2 * σ ^ 2)) := by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero]
    exact Real.one_lt_exp_iff.mpr harg_pos
  exact mul_lt_mul_of_pos_left hexp hc_pos

/-- Counterexample witness for Erratum 2 (non-integrability): for any positive noise standard
deviation `0 < σ` and any mean `μ : ℝ`, the literal Gaussian likelihood factor (without the
minus sign in the exponent) is not Lebesgue integrable on `ℝ`, in sharp contrast to
`integral_gaussianLikelihoodFactor_eq_one`. -/
theorem not_integrable_gaussianLikelihoodLiteralFactor {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ¬ Integrable (fun x : ℝ ↦ gaussianLikelihoodLiteralFactor σ x μ) volume := by
  intro hint
  set c : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  have hc_pos : 0 < c := by positivity
  have hconst : Integrable (fun _ : ℝ ↦ c) volume := by
    refine hint.mono' aestronglyMeasurable_const (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg hc_pos.le]
    exact gaussianLikelihoodLiteralFactor_ge hσ x μ
  rw [integrable_const_iff_isFiniteMeasure hc_pos.ne', isFiniteMeasure_iff,
    Real.volume_univ] at hconst
  exact lt_irrefl _ hconst

end Papers.arxiv_2410_09041
