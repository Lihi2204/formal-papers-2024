module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ExtendedLyapunov
public import Papers.arxiv_2405_15532.ExtendedWellPosedness
public import Papers.arxiv_2405_15532.ParabolicDissipation

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local `L²` Asymptotic Stability of the Extended Endemic Equilibrium

Formalizes Section 7.2.2 local asymptotic stability in `(L²(𝒰))⁶` of `extEndemicEquilibrium r`
when `1 < extBasicReproductionNumber r` (`arXiv:2405.15532v1`) under standard Lean axioms, via
`extEndemicQuad5`, polarized parabolic energy identities, 2D trilinear Sobolev bounds, exit-time
trapping, and the damped `R` equation.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 7.2.2
  (`\label{S7}`, `\label{E7.4}`).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Section 1: Explicit 5-Compartment SPD Quadratic Form and Coercivity -/

/-- Parameterized 5-compartment quadratic form on a real inner product space `E`. -/
noncomputable def quad5Form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cs eps wUc theta wUh : ℝ) (Z : Fin 5 → E) : ℝ :=
  cs * ‖Z 0‖ ^ 2 + 2 * eps * ⟪Z 0, Z 1⟫_ℝ + ‖Z 1‖ ^ 2 + wUc * ‖Z 2‖ ^ 2 +
    theta * (‖Z 3‖ ^ 2 + wUh * ‖Z 4‖ ^ 2)

theorem quad5Form_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cs eps wUc theta wUh : ℝ) (Z : Fin 5 → E) :
    quad5Form cs eps wUc theta wUh Z = cs * ‖Z 0‖ ^ 2 + 2 * eps * ⟪Z 0, Z 1⟫_ℝ + ‖Z 1‖ ^ 2 +
      wUc * ‖Z 2‖ ^ 2 + theta * (‖Z 3‖ ^ 2 + wUh * ‖Z 4‖ ^ 2) := by rfl

/-- Coercivity and upper bound for `quad5Form` under `0 ≤ eps ≤ min (1 / 4) (cs / 8)`. -/
theorem quad5Form_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {cs eps wUc theta wUh : ℝ} (hcs : 0 < cs) (hwUc : 0 < wUc) (htheta : 0 < theta)
    (hwUh : 0 < wUh) (heps_nn : 0 ≤ eps) (heps_1 : eps ≤ 1 / 4) (heps_2 : eps ≤ cs / 8)
    (Z : Fin 5 → E) :
    let cMin := min (cs / 2) (min (1 / 2) (min wUc (min theta (theta * wUh))))
    let cMax := max (cs + eps) (max (1 + eps) (max wUc (max theta (theta * wUh))))
    0 < cMin ∧ 0 < cMax ∧ cMin * ∑ i : Fin 5, ‖Z i‖ ^ 2 ≤ quad5Form cs eps wUc theta wUh Z ∧
      quad5Form cs eps wUc theta wUh Z ≤ cMax * ∑ i : Fin 5, ‖Z i‖ ^ 2 := by
  intro cMin cMax
  refine ⟨by positivity, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_, ?_⟩
  · have := (abs_le.mp (abs_real_inner_le_norm (Z 0) (Z 1))).1
    have : 0 ≤ (cs / 2 * ‖Z 0‖ - eps * ‖Z 1‖) ^ 2 + (cs / 4 - eps ^ 2) * ‖Z 1‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _))
    have : (cs / 2) * ‖Z 0‖ ^ 2 + (1 / 2) * ‖Z 1‖ ^ 2 ≤
        cs * ‖Z 0‖ ^ 2 + 2 * eps * ⟪Z 0, Z 1⟫_ℝ + ‖Z 1‖ ^ 2 := by
      nlinarith [show -(2 * eps * ‖Z 0‖ * ‖Z 1‖) ≤ 2 * eps * ⟪Z 0, Z 1⟫_ℝ by nlinarith]
    obtain ⟨h0, h1, h2, h3, h4⟩ : cMin ≤ cs / 2 ∧ cMin ≤ 1 / 2 ∧ cMin ≤ wUc ∧ cMin ≤ theta ∧
        cMin ≤ theta * wUh := by dsimp only [cMin]; simp [min_le_iff]
    rw [quad5Form_def, Fin.sum_univ_five]
    nlinarith [sq_nonneg ‖Z 0‖, sq_nonneg ‖Z 1‖, sq_nonneg ‖Z 2‖,
      sq_nonneg ‖Z 3‖, sq_nonneg ‖Z 4‖]
  · have := real_inner_le_norm (Z 0) (Z 1)
    have : 2 * eps * ⟪Z 0, Z 1⟫_ℝ ≤ eps * (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖Z 0‖ - ‖Z 1‖)]
    obtain ⟨h0, h1, h2, h3, h4⟩ : cs + eps ≤ cMax ∧ 1 + eps ≤ cMax ∧ wUc ≤ cMax ∧
        theta ≤ cMax ∧ theta * wUh ≤ cMax := by dsimp only [cMax]; simp [le_max_iff]
    rw [quad5Form_def, Fin.sum_univ_five]
    nlinarith [sq_nonneg ‖Z 0‖, sq_nonneg ‖Z 1‖, sq_nonneg ‖Z 2‖,
      sq_nonneg ‖Z 3‖, sq_nonneg ‖Z 4‖]

/-- Coupling weight `ε > 0` for the `(S, C)` cross-term in `extEndemicQuad5`. -/
noncomputable def extEndemicEps (r : ExtEpidemicRates) : ℝ :=
  let sStar := extEndemicEquilibrium r 0; let cStar := extEndemicEquilibrium r 1
  let B_c := r.μ₂ + r.η₅ + r.γ₃; let κ_S := 2 * (cStar / sStar) * (r.η₁ + r.β * cStar)
  let L₁ := r.η₁ + r.β * cStar + r.μ₁ * r.μ₂ / B_c; let cLam := r.β * sStar / (2 * r.μ₁ ^ 2 + 1)
  let K_S := 2 * r.β * cStar + 2 * L₁ ^ 2 / (r.β * sStar) + 2 * r.μ₂ ^ 2 / (cLam * B_c ^ 2 / 2)
  min (1 / 4) (min ((cStar / sStar) / 8)
    (min (κ_S / (2 * K_S)) ((2 * r.μ₂ / (r.μ₁ * B_c)) / cLam)))

theorem extEndemicEps_def (r : ExtEpidemicRates) :
    extEndemicEps r =
      let sStar := extEndemicEquilibrium r 0; let cStar := extEndemicEquilibrium r 1
      let B_c := r.μ₂ + r.η₅ + r.γ₃; let κ_S := 2 * (cStar / sStar) * (r.η₁ + r.β * cStar)
      let L₁ := r.η₁ + r.β * cStar + r.μ₁ * r.μ₂ / B_c
      let cLam := r.β * sStar / (2 * r.μ₁ ^ 2 + 1)
      let K_S := 2 * r.β * cStar + 2 * L₁ ^ 2 / (r.β * sStar) +
        2 * r.μ₂ ^ 2 / (cLam * B_c ^ 2 / 2)
      min (1 / 4) (min ((cStar / sStar) / 8)
        (min (κ_S / (2 * K_S)) ((2 * r.μ₂ / (r.μ₁ * B_c)) / cLam))) := by rfl

/-- Decoupled `(H, U_h)` subsystem weight `θ > 0` in `extEndemicQuad5`. -/
noncomputable def extEndemicTheta (r : ExtEpidemicRates) : ℝ :=
  (extEndemicEps r * (r.β * extEndemicEquilibrium r 0) / 4) / (r.σ ^ 2 / (r.η₃ + r.γ₂) + 1)

theorem extEndemicTheta_def (r : ExtEpidemicRates) :
    extEndemicTheta r = (extEndemicEps r * (r.β * extEndemicEquilibrium r 0) / 4) /
      (r.σ ^ 2 / (r.η₃ + r.γ₂) + 1) := by rfl

/-- Explicit 5-compartment SPD quadratic Lyapunov form around `extEndemicEquilibrium r`. -/
noncomputable def extEndemicQuad5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ExtEpidemicRates) (Z : Fin 5 → E) : ℝ :=
  quad5Form (extEndemicEquilibrium r 1 / extEndemicEquilibrium r 0)
    (extEndemicEps r) (r.μ₂ / r.μ₁) (extEndemicTheta r) (r.κ₂ / r.κ₁) Z

theorem extEndemicQuad5_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ExtEpidemicRates) (Z : Fin 5 → E) :
    extEndemicQuad5 r Z = quad5Form (extEndemicEquilibrium r 1 / extEndemicEquilibrium r 0)
      (extEndemicEps r) (r.μ₂ / r.μ₁) (extEndemicTheta r) (r.κ₂ / r.κ₁) Z := by rfl

/-- Positivity of `extEndemicEps r` when `1 < extBasicReproductionNumber r`. -/
theorem extEndemicEps_pos (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    0 < extEndemicEps r := by
  have h := (extEndemicEquilibrium_pos_iff r).mpr hR0; have := h 0; have := h 1
  have := r.η₁_pos; have := r.η₅_pos; have := r.γ₃_pos; have := r.β_pos
  have := r.μ₁_pos; have := r.μ₂_pos; rw [extEndemicEps_def]; positivity

/-- Positivity of `extEndemicTheta r` when `1 < extBasicReproductionNumber r`. -/
theorem extEndemicTheta_pos (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    0 < extEndemicTheta r := by
  have := (extEndemicEquilibrium_pos_iff r).mpr hR0 0; have := extEndemicEps_pos r hR0
  have := r.β_pos; have := r.σ_pos; have := r.η₃_pos; have := r.γ₂_pos
  rw [extEndemicTheta_def]; positivity

private noncomputable def extEndemicCMin (r : ExtEpidemicRates) : ℝ :=
  min ((extEndemicEquilibrium r 1 / extEndemicEquilibrium r 0) / 2) (min (1 / 2)
    (min (r.μ₂ / r.μ₁) (min (extEndemicTheta r) (extEndemicTheta r * (r.κ₂ / r.κ₁)))))

private noncomputable def extEndemicCMax (r : ExtEpidemicRates) : ℝ :=
  max (extEndemicEquilibrium r 1 / extEndemicEquilibrium r 0 + extEndemicEps r)
    (max (1 + extEndemicEps r) (max (r.μ₂ / r.μ₁)
      (max (extEndemicTheta r) (extEndemicTheta r * (r.κ₂ / r.κ₁)))))

private lemma extEndemicQuad5_cmin_cmax_bounds (r : ExtEpidemicRates)
    (hR0 : 1 < extBasicReproductionNumber r) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Z : Fin 5 → E) :
    0 < extEndemicCMin r ∧ 0 < extEndemicCMax r ∧
      extEndemicCMin r * ∑ i : Fin 5, ‖Z i‖ ^ 2 ≤ extEndemicQuad5 r Z ∧
      extEndemicQuad5 r Z ≤ extEndemicCMax r * ∑ i : Fin 5, ‖Z i‖ ^ 2 := by
  have h := (extEndemicEquilibrium_pos_iff r).mpr hR0
  simpa only [extEndemicCMin, extEndemicCMax, extEndemicQuad5_def] using
    quad5Form_bounds (div_pos (h 1) (h 0)) (div_pos r.μ₂_pos r.μ₁_pos)
      (extEndemicTheta_pos r hR0) (div_pos r.κ₂_pos r.κ₁_pos) (extEndemicEps_pos r hR0).le
      (by rw [extEndemicEps_def]; exact min_le_left _ _)
      (by rw [extEndemicEps_def]; exact (min_le_right _ _).trans (min_le_left _ _)) Z

/-- Coercivity & upper bound for `extEndemicQuad5 r` when `1 < extBasicReproductionNumber r`. -/
theorem extEndemicQuad5_bounds (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    ∃ cMin cMax : ℝ, 0 < cMin ∧ 0 < cMax ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Z : Fin 5 → E),
        cMin * ∑ i : Fin 5, ‖Z i‖ ^ 2 ≤ extEndemicQuad5 r Z ∧
        extEndemicQuad5 r Z ≤ cMax * ∑ i : Fin 5, ‖Z i‖ ^ 2 :=
  have h0 := extEndemicQuad5_cmin_cmax_bounds r hR0 (fun _ : Fin 5 ↦ (0 : ℝ))
  ⟨extEndemicCMin r, extEndemicCMax r, h0.1, h0.2.1, fun Z ↦
    (extEndemicQuad5_cmin_cmax_bounds r hR0 Z).2.2⟩

/-! ### Section 2: Exact Reaction Derivative Identities and Dissipative Bound -/

private noncomputable def extEndemicAlpha5 (r : ExtEpidemicRates) : ℝ :=
  let sStar := extEndemicEquilibrium r 0; let cStar := extEndemicEquilibrium r 1
  let κ_S := 2 * (cStar / sStar) * (r.η₁ + r.β * cStar)
  let c_u := (r.β * sStar / (2 * r.μ₁ ^ 2 + 1)) * (r.μ₂ + r.η₅ + r.γ₃) ^ 2 / 2
  min (κ_S / 2) (min (3 * extEndemicEps r * (r.β * sStar) / 4) (min (extEndemicEps r * c_u / 2)
    (min (extEndemicTheta r * (r.η₃ + r.γ₂))
      (2 * extEndemicTheta r * r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁))))

private noncomputable def extEndemicKCub (r : ExtEpidemicRates) (C_tri : ℝ) : ℝ :=
  2 * r.β * C_tri * (|extEndemicEps r - extEndemicEquilibrium r 1 / extEndemicEquilibrium r 0| +
    |1 - extEndemicEps r|)

private noncomputable def extEndemicGammaDiss (r : ExtEpidemicRates) : ℝ :=
  min (extEndemicAlpha5 r) (2 * r.d * extEndemicCMin r)

private noncomputable def extEndemicTrapB (r : ExtEpidemicRates) (C_tri : ℝ) : ℝ :=
  extEndemicCMin r * (extEndemicGammaDiss r / (4 * (extEndemicKCub r C_tri + 1))) ^ 2

private noncomputable def extEndemicKDiss (r : ExtEpidemicRates) : ℝ :=
  extEndemicGammaDiss r / (2 * extEndemicCMax r)

private noncomputable def extEndemicV {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : ExtEpidemicRates) (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) : ℝ :=
  extEndemicQuad5 r (fun i : Fin 5 ↦
    W1p.value (u i.castSucc t - W1p.const (extEndemicEquilibrium r i.castSucc)))

private lemma extEndemic_constants_pos (r : ExtEpidemicRates)
    (hR0 : 1 < extBasicReproductionNumber r) {C_tri : ℝ} (hC_tri : 0 < C_tri) :
    0 < extEndemicCMin r ∧ 0 < extEndemicCMax r ∧ 0 < extEndemicAlpha5 r ∧
      0 < extEndemicGammaDiss r ∧ 0 ≤ extEndemicKCub r C_tri ∧
      0 < extEndemicTrapB r C_tri ∧ 0 < extEndemicKDiss r := by
  have h := (extEndemicEquilibrium_pos_iff r).mpr hR0; have := h 0; have := h 1
  have := r.η₁_pos; have := r.η₃_pos; have := r.η₅_pos; have := r.η₆_pos; have := r.γ₂_pos
  have := r.γ₃_pos; have := r.γ₄_pos; have := r.β_pos; have := r.μ₁_pos; have := r.μ₂_pos
  have := r.κ₁_pos; have := r.κ₂_pos; have := r.d_pos
  have := extEndemicEps_pos r hR0; have := extEndemicTheta_pos r hR0
  obtain ⟨hc1, hc2, _⟩ := extEndemicQuad5_cmin_cmax_bounds r hR0 (fun _ ↦ (0 : ℝ))
  have hα : 0 < extEndemicAlpha5 r := by rw [extEndemicAlpha5]; positivity
  have hγ : 0 < extEndemicGammaDiss r := by rw [extEndemicGammaDiss]; positivity
  have hK : 0 ≤ extEndemicKCub r C_tri := by rw [extEndemicKCub]; positivity
  exact ⟨hc1, hc2, hα, hγ, hK, by rw [extEndemicTrapB]; positivity,
    by rw [extEndemicKDiss]; positivity⟩

private lemma extCocaine_deriv_ids (r : ExtEpidemicRates)
    (hR0 : 1 < extBasicReproductionNumber r) (y : Fin 6 → ℝ) :
    let yStar := extEndemicEquilibrium r; let sT := y 0 - yStar 0; let cT := y 1 - yStar 1
    let ucT := y 2 - yStar 2; let c_s := yStar 1 / yStar 0; let B_c := r.μ₂ + r.η₅ + r.γ₃
    let κ_S := 2 * c_s * (r.η₁ + r.β * yStar 1); let m_uc := 2 * r.μ₂ / (r.μ₁ * B_c)
    let L₁ := r.η₁ + r.β * yStar 1 + r.μ₁ * r.μ₂ / B_c
    (2 * c_s * sT * extSchrReaction r y 0 + 2 * cT * extSchrReaction r y 1 +
      2 * (r.μ₂ / r.μ₁) * ucT * extSchrReaction r y 2 = -κ_S * sT ^ 2 -
        m_uc * (r.μ₁ * cT - B_c * ucT) ^ 2 + 2 * r.β * (cT - c_s * sT) * sT * cT) ∧
    (2 * (cT * extSchrReaction r y 0 + sT * extSchrReaction r y 1) =
      2 * r.β * yStar 1 * sT ^ 2 - 2 * L₁ * sT * cT + 2 * r.μ₂ * sT * ucT -
        2 * r.β * yStar 0 * cT ^ 2 + 2 * r.β * (sT - cT) * sT * cT) := by
  intro yStar sT cT ucT c_s B_c κ_S m_uc L₁
  have h := (extEndemicEquilibrium_pos_iff r).mpr hR0
  have hS := (h 0).ne'; have hC := (h 1).ne'; have hμ₁ := r.μ₁_pos.ne'
  have hBc : B_c ≠ 0 := by dsimp only [B_c]; linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have heq := extSchrReaction_extEndemicEquilibrium r
  have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
  simp only [extSchrReaction_zero, extSchrReaction_one, extSchrReaction_two,
    Pi.zero_apply] at h0 h1 h2
  have h1_mul : (r.η₂ + r.σ + r.γ₁ + r.μ₁) * B_c = r.β * yStar 0 * B_c + r.μ₁ * r.μ₂ := by
    have hm : (r.β * yStar 0 * B_c + r.μ₁ * r.μ₂ - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * B_c) *
        yStar 1 = 0 := by dsimp only [B_c, yStar] at *; linear_combination B_c * h1 + r.μ₂ * h2
    linarith [(mul_eq_zero.mp hm).resolve_right hC]
  have hr0 : extSchrReaction r y 0 =
      -r.β * sT * cT - (r.η₁ + r.β * yStar 1) * sT - r.β * yStar 0 * cT := by
    dsimp only [sT, cT, yStar]; rw [extSchrReaction_zero]; linear_combination h0
  have hr1 : extSchrReaction r y 1 = r.β * sT * cT + r.β * yStar 1 * sT -
      (r.μ₁ * r.μ₂ / B_c) * cT + r.μ₂ * ucT := by
    dsimp only [sT, cT, ucT]; rw [extSchrReaction_one,
      (by field_simp [hBc]; linarith [h1_mul] :
        r.η₂ + r.σ + r.γ₁ + r.μ₁ = r.β * yStar 0 + r.μ₁ * r.μ₂ / B_c),
      (by dsimp only [B_c, yStar] at *; field_simp [hBc]; linarith [h2] :
        yStar 2 = r.μ₁ * yStar 1 / B_c)]
    field_simp [hBc]; ring
  have hr2 : extSchrReaction r y 2 = r.μ₁ * cT - B_c * ucT := by
    dsimp only [cT, ucT, B_c, yStar]; rw [extSchrReaction_two]; linear_combination h2
  rw [hr0, hr1, hr2]; dsimp only [yStar, sT, cT, ucT, c_s, κ_S, m_uc, L₁]
  exact ⟨by field_simp [hS, hμ₁, hBc]; ring, by field_simp [hBc]; ring⟩

private lemma quad5_young_abs {a b x y : ℝ} (hb : 0 < b) :
    |2 * a * x * y| ≤ (2 * a ^ 2 / b) * x ^ 2 + (b / 2) * y ^ 2 := by
  have h (c : ℝ) (hc : c = a ∨ c = -a) :
      2 * c * x * y ≤ (2 * a ^ 2 / b) * x ^ 2 + (b / 2) * y ^ 2 := by
    have h2 : (2 * c * x - b * y) ^ 2 / (2 * b) =
        (2 * a ^ 2 / b) * x ^ 2 + (b / 2) * y ^ 2 - 2 * c * x * y := by
      rcases hc with rfl | rfl <;> field_simp [hb.ne'] <;> ring
    linarith only [(by positivity : 0 ≤ (2 * c * x - b * y) ^ 2 / (2 * b)), h2]
  exact abs_le.mpr ⟨by linarith only [h (-a) (Or.inr rfl)], h a (Or.inl rfl)⟩

private lemma extEndemic_quad5_reaction_le_alpha5 (r : ExtEpidemicRates)
    (hR0 : 1 < extBasicReproductionNumber r) (y : Fin 6 → ℝ) :
    let yStar := extEndemicEquilibrium r; let sT := y 0 - yStar 0; let cT := y 1 - yStar 1
    let ucT := y 2 - yStar 2; let hT := y 3 - yStar 3; let uhT := y 4 - yStar 4
    let c_s := yStar 1 / yStar 0
    2 * c_s * sT * extSchrReaction r y 0 +
      2 * extEndemicEps r * (cT * extSchrReaction r y 0 + sT * extSchrReaction r y 1) +
      2 * cT * extSchrReaction r y 1 + 2 * (r.μ₂ / r.μ₁) * ucT * extSchrReaction r y 2 +
      2 * extEndemicTheta r * hT * extSchrReaction r y 3 +
      2 * extEndemicTheta r * (r.κ₂ / r.κ₁) * uhT * extSchrReaction r y 4 ≤
      -extEndemicAlpha5 r * ∑ i : Fin 5, (y i.castSucc - yStar i.castSucc) ^ 2 +
        2 * r.β * ((extEndemicEps r - c_s) * sT + (1 - extEndemicEps r) * cT) * sT * cT := by
  have h := (extEndemicEquilibrium_pos_iff r).mpr hR0; have := h 0; have := h 1
  have := r.η₁_pos; have := r.η₃_pos; have := r.η₅_pos; have := r.η₆_pos; have := r.γ₂_pos
  have := r.γ₃_pos; have := r.γ₄_pos; have := r.β_pos; have := r.σ_pos; have := r.μ₁_pos
  have := r.μ₂_pos; have := r.κ₁_pos; have := r.κ₂_pos
  have heps := extEndemicEps_pos r hR0; have htheta := extEndemicTheta_pos r hR0
  set yStar := extEndemicEquilibrium r; set sStar := yStar 0; set cStar := yStar 1
  set sT := y 0 - sStar; set cT := y 1 - cStar; set ucT := y 2 - yStar 2
  set hT := y 3 - yStar 3; set uhT := y 4 - yStar 4; set B_c := r.μ₂ + r.η₅ + r.γ₃
  set c_s := cStar / sStar; set κ_S := 2 * c_s * (r.η₁ + r.β * cStar)
  set m_uc := 2 * r.μ₂ / (r.μ₁ * B_c); set L₁ := r.η₁ + r.β * cStar + r.μ₁ * r.μ₂ / B_c
  set c_c := r.β * sStar; set cLam := c_c / (2 * r.μ₁ ^ 2 + 1); set c_u := cLam * B_c ^ 2 / 2
  set K_S := 2 * r.β * cStar + 2 * L₁ ^ 2 / c_c + 2 * r.μ₂ ^ 2 / c_u
  set eps := extEndemicEps r; set theta := extEndemicTheta r; set α₅ := extEndemicAlpha5 r
  have heps_bd : eps * K_S ≤ κ_S / 2 ∧ eps * cLam ≤ m_uc := by
    have hdef : eps = min (1 / 4) (min (c_s / 8) (min (κ_S / (2 * K_S)) (m_uc / cLam))) :=
      extEndemicEps_def r
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * K_S)).mp
      (hdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨by linarith only [h1], (le_div_iff₀ (by positivity : 0 < cLam)).mp
      (hdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hcLam_bd : cLam * r.μ₁ ^ 2 ≤ c_c / 2 := by
    have h2 : 2 * cLam * r.μ₁ ^ 2 ≤ c_c * 1 := (show 2 * cLam * r.μ₁ ^ 2 = c_c *
      (2 * r.μ₁ ^ 2 / (2 * r.μ₁ ^ 2 + 1)) by simp only [cLam, c_c]; ring).symm ▸
      mul_le_mul_of_nonneg_left ((div_le_one (by positivity : 0 < 2 * r.μ₁ ^ 2 + 1)).mpr
        (by linarith)) (by positivity)
    linarith only [h2]
  have htheta_bd : theta * (r.σ ^ 2 / (r.η₃ + r.γ₂)) ≤ eps * c_c / 4 := by
    have hth : theta * (r.σ ^ 2 / (r.η₃ + r.γ₂) + 1) = eps * c_c / 4 := by
      dsimp only [theta, eps, c_c, sStar, yStar]; rw [extEndemicTheta_def]
      exact div_mul_cancel₀ _ (by positivity)
    linarith only [hth, mul_le_mul_of_nonneg_left
      (by linarith : r.σ ^ 2 / (r.η₃ + r.γ₂) ≤ r.σ ^ 2 / (r.η₃ + r.γ₂) + 1) htheta.le]
  obtain ⟨hd1, hd2⟩ := extCocaine_deriv_ids r hR0 y; have hd3 := extHeroinQuad_deriv_eq r y
  dsimp only at hd1 hd2 hd3
  have hm_uc : -(m_uc * (r.μ₁ * cT - B_c * ucT) ^ 2) ≤
      eps * (c_c / 2) * cT ^ 2 - eps * c_u * ucT ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right heps_bd.2 (sq_nonneg (r.μ₁ * cT - B_c * ucT)),
      mul_le_mul_of_nonneg_left (show B_c ^ 2 / 2 * ucT ^ 2 - r.μ₁ ^ 2 * cT ^ 2 ≤
          (r.μ₁ * cT - B_c * ucT) ^ 2 by linarith only [sq_nonneg (2 * r.μ₁ * cT - B_c * ucT)])
        (mul_nonneg heps.le (by positivity : 0 ≤ cLam)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcLam_bd heps.le) (sq_nonneg cT),
      show eps * cLam * (B_c ^ 2 / 2 * ucT ^ 2 - r.μ₁ ^ 2 * cT ^ 2) =
        eps * c_u * ucT ^ 2 - eps * (cLam * r.μ₁ ^ 2) * cT ^ 2 by dsimp only [c_u]; ring]
  have hcross : eps * (2 * r.β * cStar * sT ^ 2 - 2 * L₁ * sT * cT + 2 * r.μ₂ * sT * ucT -
      2 * c_c * cT ^ 2) ≤
      eps * K_S * sT ^ 2 - (3 * eps * c_c / 2) * cT ^ 2 + (eps * c_u / 2) * ucT ^ 2 := by
    have hy1 := (neg_le_abs (2 * L₁ * sT * cT)).trans
      (quad5_young_abs (by positivity : 0 < c_c))
    have hy2 := (le_abs_self (2 * r.μ₂ * sT * ucT)).trans
      (quad5_young_abs (by positivity : 0 < c_u))
    exact (mul_le_mul_of_nonneg_left (by dsimp only [K_S]; linarith only [hy1, hy2] :
      _ ≤ K_S * sT ^ 2 - (3 * c_c / 2) * cT ^ 2 + (c_u / 2) * ucT ^ 2) heps.le).trans_eq
      (by ring)
  have hher : theta * (-2 * (r.η₃ + r.γ₂) * hT ^ 2 -
      2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhT ^ 2 -
      2 * r.κ₁ * (hT - r.κ₂ / r.κ₁ * uhT) ^ 2 + 2 * r.σ * hT * cT) ≤
      -(theta * (r.η₃ + r.γ₂)) * hT ^ 2 -
      (2 * theta * r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhT ^ 2 + (eps * c_c / 4) * cT ^ 2 := by
    have hid : ((r.η₃ + r.γ₂) * hT - r.σ * cT) ^ 2 / (r.η₃ + r.γ₂) =
        (r.η₃ + r.γ₂) * hT ^ 2 - 2 * r.σ * hT * cT + (r.σ ^ 2 / (r.η₃ + r.γ₂)) * cT ^ 2 := by
      field_simp; ring
    have hQ : -2 * (r.η₃ + r.γ₂) * hT ^ 2 - 2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhT ^ 2 -
        2 * r.κ₁ * (hT - r.κ₂ / r.κ₁ * uhT) ^ 2 + 2 * r.σ * hT * cT ≤ -(r.η₃ + r.γ₂) * hT ^ 2 -
        2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhT ^ 2 + (r.σ ^ 2 / (r.η₃ + r.γ₂)) * cT ^ 2 := by
      linarith only [(by positivity : 0 ≤ ((r.η₃ + r.γ₂) * hT - r.σ * cT) ^ 2 / (r.η₃ + r.γ₂)),
        hid, (by positivity : 0 ≤ 2 * r.κ₁ * (hT - r.κ₂ / r.κ₁ * uhT) ^ 2)]
    have hQth : theta * (-2 * (r.η₃ + r.γ₂) * hT ^ 2 -
        2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhT ^ 2 -
        2 * r.κ₁ * (hT - r.κ₂ / r.κ₁ * uhT) ^ 2 + 2 * r.σ * hT * cT) ≤
        -(theta * (r.η₃ + r.γ₂)) * hT ^ 2 -
        (2 * theta * r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhT ^ 2 +
        theta * (r.σ ^ 2 / (r.η₃ + r.γ₂)) * cT ^ 2 :=
      (mul_le_mul_of_nonneg_left hQ htheta.le).trans_eq (by ring)
    linarith only [hQth, mul_le_mul_of_nonneg_right htheta_bd (sq_nonneg cT)]
  have hα : α₅ ≤ κ_S / 2 ∧ α₅ ≤ 3 * eps * c_c / 4 ∧ α₅ ≤ eps * c_u / 2 ∧
      α₅ ≤ theta * (r.η₃ + r.γ₂) ∧ α₅ ≤ 2 * theta * r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁ := by
    change extEndemicAlpha5 r ≤ _ ∧ _; rw [extEndemicAlpha5]
    exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  have hsplit : 2 * c_s * sT * extSchrReaction r y 0 +
      2 * eps * (cT * extSchrReaction r y 0 + sT * extSchrReaction r y 1) +
      2 * cT * extSchrReaction r y 1 + 2 * (r.μ₂ / r.μ₁) * ucT * extSchrReaction r y 2 +
      2 * theta * hT * extSchrReaction r y 3 +
      2 * theta * (r.κ₂ / r.κ₁) * uhT * extSchrReaction r y 4 =
      (-κ_S * sT ^ 2 - m_uc * (r.μ₁ * cT - B_c * ucT) ^ 2) + eps * (2 * r.β * cStar * sT ^ 2 -
        2 * L₁ * sT * cT + 2 * r.μ₂ * sT * ucT - 2 * c_c * cT ^ 2) +
        theta * (-2 * (r.η₃ + r.γ₂) * hT ^ 2 - 2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhT ^ 2 -
          2 * r.κ₁ * (hT - r.κ₂ / r.κ₁ * uhT) ^ 2 + 2 * r.σ * hT * cT) +
        2 * r.β * ((eps - c_s) * sT + (1 - eps) * cT) * sT * cT := by
    dsimp only [c_c]; linear_combination hd1 + eps * hd2 + theta * hd3
  dsimp only
  refine (le_of_eq_of_le hsplit (c := -α₅ * (sT ^ 2 + cT ^ 2 + ucT ^ 2 + hT ^ 2 + uhT ^ 2) +
      2 * r.β * ((eps - c_s) * sT + (1 - eps) * cT) * sT * cT) (by
    linarith only [hm_uc, hcross, hher, mul_le_mul_of_nonneg_right
      (by linarith only [hα.1, heps_bd.1] : α₅ ≤ κ_S - eps * K_S) (sq_nonneg sT),
      mul_le_mul_of_nonneg_right hα.2.1 (sq_nonneg cT),
      mul_le_mul_of_nonneg_right hα.2.2.1 (sq_nonneg ucT),
      mul_le_mul_of_nonneg_right hα.2.2.2.1 (sq_nonneg hT),
      mul_le_mul_of_nonneg_right hα.2.2.2.2 (sq_nonneg uhT)])).trans_eq ?_
  rw [Fin.sum_univ_five]; dsimp only [sT, cT, ucT, hT, uhT, yStar, c_s, eps, α₅]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 5).castSucc = 2 from rfl,
    show (3 : Fin 5).castSucc = 3 from rfl, show (4 : Fin 5).castSucc = 4 from rfl]; ring

/-- Dissipative reaction bound for `extEndemicQuad5` around `extEndemicEquilibrium r`. -/
theorem extEndemic_quad5_reaction_le (r : ExtEpidemicRates)
    (hR0 : 1 < extBasicReproductionNumber r) :
    ∃ α₅ : ℝ, 0 < α₅ ∧ ∀ y : Fin 6 → ℝ,
      let yStar := extEndemicEquilibrium r; let sT := y 0 - yStar 0; let cT := y 1 - yStar 1
      let ucT := y 2 - yStar 2; let hT := y 3 - yStar 3; let uhT := y 4 - yStar 4
      let c_s := yStar 1 / yStar 0
      2 * c_s * sT * extSchrReaction r y 0 +
        2 * extEndemicEps r * (cT * extSchrReaction r y 0 + sT * extSchrReaction r y 1) +
        2 * cT * extSchrReaction r y 1 + 2 * (r.μ₂ / r.μ₁) * ucT * extSchrReaction r y 2 +
        2 * extEndemicTheta r * hT * extSchrReaction r y 3 +
        2 * extEndemicTheta r * (r.κ₂ / r.κ₁) * uhT * extSchrReaction r y 4 ≤
        -α₅ * ∑ i : Fin 5, (y i.castSucc - yStar i.castSucc) ^ 2 +
          2 * r.β * ((extEndemicEps r - c_s) * sT + (1 - extEndemicEps r) * cT) * sT * cT :=
  ⟨extEndemicAlpha5 r, (extEndemic_constants_pos r hR0 zero_lt_one).2.2.1,
    extEndemic_quad5_reaction_le_alpha5 r hR0⟩

/-! ### Section 3: Parabolic Energy Identity, Cubic Bound, and Exit-Time Trapping -/

private noncomputable def quad5Weights (r : ExtEpidemicRates) : Fin 5 → Fin 5 → ℝ
  | 0, 0 => extEndemicEquilibrium r 1 / extEndemicEquilibrium r 0
  | 0, 1 | 1, 0 => extEndemicEps r
  | 1, 1 => 1 | 2, 2 => r.μ₂ / r.μ₁ | 3, 3 => extEndemicTheta r
  | 4, 4 => extEndemicTheta r * (r.κ₂ / r.κ₁) | _, _ => 0

private lemma quad5Weights_symm (r : ExtEpidemicRates) (i j : Fin 5) :
    quad5Weights r i j = quad5Weights r j i := by
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def quad5Bilin (r : ExtEpidemicRates) (B : Fin 5 → Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j * B i j

private lemma quad5Bilin_eq (r : ExtEpidemicRates) (B : Fin 5 → Fin 5 → ℝ) :
    quad5Bilin r B = (extEndemicEquilibrium r 1 / extEndemicEquilibrium r 0) * B 0 0 +
      extEndemicEps r * (B 0 1 + B 1 0) + B 1 1 + (r.μ₂ / r.μ₁) * B 2 2 +
      extEndemicTheta r * B 3 3 + extEndemicTheta r * (r.κ₂ / r.κ₁) * B 4 4 := by
  simp only [quad5Bilin, Fin.sum_univ_five, quad5Weights]; ring

private lemma quad5Bilin_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ExtEpidemicRates) (Z : Fin 5 → E) :
    extEndemicQuad5 r Z = quad5Bilin r (fun i j ↦ ⟪Z i, Z j⟫_ℝ) := by
  rw [extEndemicQuad5_def, quad5Form_def, quad5Bilin_eq, real_inner_comm (Z 1) (Z 0)]
  simp only [real_inner_self_eq_norm_sq]; ring

private lemma intervalIntegrable_sum5 {a b : ℝ} {f : Fin 5 → ℝ → ℝ}
    (hf : ∀ i : Fin 5, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ i : Fin 5, f i τ) volume a b := by
  simp only [Fin.sum_univ_five]
  exact ((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).add (hf 4)

private lemma integral_quad5Bilin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : ExtEpidemicRates) {F : Fin 5 → Fin 5 → α → ℝ} (hF : ∀ i j, Integrable (F i j) μ) :
    Integrable (fun x ↦ quad5Bilin r (fun i j ↦ F i j x)) μ ∧
    ∫ x, quad5Bilin r (fun i j ↦ F i j x) ∂μ = quad5Bilin r (fun i j ↦ ∫ x, F i j x ∂μ) := by
  have hc i j : Integrable (fun x ↦ quad5Weights r i j * F i j x) μ := (hF i j).const_mul _
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hc i j, ?_⟩
  simp only [quad5Bilin]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hc i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hc i j]
  simp_rw [integral_const_mul]

private lemma intervalIntegral_quad5Bilin {a b : ℝ} (r : ExtEpidemicRates)
    {F : Fin 5 → Fin 5 → ℝ → ℝ} (hF : ∀ i j, IntervalIntegrable (F i j) volume a b) :
    IntervalIntegrable (fun τ ↦ quad5Bilin r (fun i j ↦ F i j τ)) volume a b ∧
    ∫ τ in a..b, quad5Bilin r (fun i j ↦ F i j τ) =
      quad5Bilin r (fun i j ↦ ∫ τ in a..b, F i j τ) := by
  have hc i j : IntervalIntegrable (fun τ ↦ quad5Weights r i j * F i j τ) volume a b :=
    (hF i j).const_mul _
  have hs i := intervalIntegrable_sum5 fun j ↦ hc i j
  refine ⟨intervalIntegrable_sum5 hs, ?_⟩
  simp only [quad5Bilin]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hs i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hc i j]
  simp_rw [intervalIntegral.integral_const_mul]

private abbrev TriBound (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (C_tri : ℝ) : Prop :=
  ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
    Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
      (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), |u x * W1p.value v x * W1p.value w x|) ≤
      C_tri * ‖u‖ * ‖v‖ * ‖w‖

private lemma w1p_val_sub_const_ae_ext {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : W1p volume 𝒰 2) (c : ℝ) :
    (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ W1p.value w x - c := by
  filter_upwards [W1p.value_sub_ae w (W1p.const c),
    Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c] with x hx hc
  rw [hx, Pi.sub_apply, W1p.value_const, hc, Function.const_apply]

private lemma quad5_cubic_term_le {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) {C_tri : ℝ} (hC_tri : 0 < C_tri) (hTri : TriBound 𝒰 C_tri)
    (c : ℝ) (z w₀ w₁ : W1p volume 𝒰 2) (hz : ‖W1p.value z‖ ≤ ‖W1p.value w₀‖ + ‖W1p.value w₁‖) :
    Integrable (fun x ↦ (2 * r.β * c) * (W1p.value z x * W1p.value w₀ x * W1p.value w₁ x))
      (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        (2 * r.β * c) * (W1p.value z x * W1p.value w₀ x * W1p.value w₁ x) ≤
      2 * r.β * |c| * C_tri * (‖W1p.value w₀‖ + ‖W1p.value w₁‖) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
  have := r.β_pos; have ht := hTri (W1p.value z) w₀ w₁
  refine ⟨(ht.1.mono (((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).mul
    (Lp.aestronglyMeasurable _)) (.of_forall fun _ ↦ by simp [abs_abs])).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hbd : (2 * r.β * c) * ∫ x in ↑𝒰, W1p.value z x * W1p.value w₀ x * W1p.value w₁ x ≤
      2 * r.β * |c| * (C_tri * ‖W1p.value z‖ * ‖w₀‖ * ‖w₁‖) := (le_abs_self _).trans (by
    rw [abs_mul, abs_mul (2 * r.β) c, abs_of_nonneg (by positivity : 0 ≤ 2 * r.β)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ht.2) (by positivity))
  have h01 : ‖w₀‖ * ‖w₁‖ ≤ ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 := by
    nlinarith [sq_nonneg (‖w₀‖ - ‖w₁‖), mul_nonneg (norm_nonneg w₀) (norm_nonneg w₁)]
  have ht' := (mul_assoc (C_tri * ‖W1p.value z‖) _ _).symm ▸
    mul_le_mul (mul_le_mul_of_nonneg_left hz hC_tri.le) h01 (by positivity) (by positivity)
  exact hbd.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ht' (by positivity)) (by ring))

private lemma extEndemic_reactForm_pointwise_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) {C_tri : ℝ}
    (hC_tri : 0 < C_tri) (hTri : TriBound 𝒰 C_tri)
    (u_val : Fin 6 → W1p volume 𝒰 2) (hf : Fin 5 → SpatialL2 𝒰)
    (hF : ∀ i : Fin 5, (hf i : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (𝒰 : Set _)]
      fun x ↦ extSchrReaction r (fun j ↦ W1p.value (u_val j) x) i.castSucc)
    (hV_le : extEndemicCMin r * ∑ i : Fin 5,
      ‖W1p.value (u_val i.castSucc - W1p.const (extEndemicEquilibrium r i.castSucc))‖ ^ 2 ≤
        extEndemicTrapB r C_tri) :
    let yStar := extEndemicEquilibrium r
    let w : Fin 5 → W1p volume 𝒰 2 := fun i ↦ u_val i.castSucc - W1p.const (yStar i.castSucc)
    2 * quad5Bilin r (fun i j ↦ ⟪hf i, W1p.value (w j)⟫_ℝ) ≤
      -extEndemicAlpha5 r * (∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) +
        (extEndemicGammaDiss r / 2) *
          ((∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) + ∑ i : Fin 5, ‖W1p.gradient (w i)‖ ^ 2) := by
  intro yStar w
  obtain ⟨hcMin, _, _, _, hK_nn, _, _⟩ := extEndemic_constants_pos r hR0 hC_tri
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hinner (i j : Fin 5) : ⟪hf i, W1p.value (w j)⟫_ℝ =
      ∫ x, hf i x * W1p.value (w j) x ∂μ := (L2.inner_def _ _).trans
    (integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm]))
  obtain ⟨hquad_int, hquad_eq⟩ := integral_quad5Bilin (μ := μ) r
    (F := fun i j x ↦ hf i x * W1p.value (w j) x) fun i j ↦
      (Lp.memLp (hf i)).integrable_mul (Lp.memLp (W1p.value (w j)))
  let reactAt : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    2 * quad5Bilin r (fun i j ↦
      extSchrReaction r (fun k ↦ W1p.value (u_val k) x) i.castSucc * W1p.value (w j) x)
  have hlhs_ae : (fun x ↦ 2 * quad5Bilin r (fun i j ↦ hf i x * W1p.value (w j) x)) =ᵐ[μ]
      reactAt := by
    filter_upwards [hF 0, hF 1, hF 2, hF 3, hF 4] with x h0 h1 h2 h3 h4
    dsimp only [reactAt]; rw [quad5Bilin_eq, quad5Bilin_eq]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 5).castSucc = 2 from rfl,
      show (3 : Fin 5).castSucc = 3 from rfl, show (4 : Fin 5).castSucc = 4 from rfl] at *
    rw [h0, h1, h2, h3, h4]
  have hlhs_eq : 2 * quad5Bilin r (fun i j ↦ ⟪hf i, W1p.value (w j)⟫_ℝ) =
      ∫ x, reactAt x ∂μ := by
    simp_rw [hinner]; rw [← hquad_eq, ← integral_const_mul, integral_congr_ae hlhs_ae]
  let A := extEndemicEps r - yStar 1 / yStar 0; let B := 1 - extEndemicEps r
  let cubFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * r.β *
    (A * W1p.value (w 0) x + B * W1p.value (w 1) x) * W1p.value (w 0) x * W1p.value (w 1) x
  let qFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    -extEndemicAlpha5 r * ∑ i : Fin 5, W1p.value (w i) x ^ 2
  have hpt_le : reactAt ≤ᵐ[μ] fun x ↦ qFn x + cubFn x := by
    have hw_ae (i : Fin 5) := w1p_val_sub_const_ae_ext (u_val i.castSucc) (yStar i.castSucc)
    filter_upwards [hw_ae 0, hw_ae 1, hw_ae 2, hw_ae 3, hw_ae 4] with x hw0 hw1 hw2 hw3 hw4
    have hbd := extEndemic_quad5_reaction_le_alpha5 r hR0 (fun j ↦ W1p.value (u_val j) x)
    have hwx (i : Fin 5) :
        W1p.value (w i) x = W1p.value (u_val i.castSucc) x - yStar i.castSucc := by
      dsimp only [w]; exact match i with | 0 => hw0 | 1 => hw1 | 2 => hw2 | 3 => hw3 | 4 => hw4
    dsimp only [reactAt, qFn, cubFn, A, B]; simp_rw [hwx]; rw [quad5Bilin_eq]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 5).castSucc = 2 from rfl,
      show (3 : Fin 5).castSucc = 3 from rfl, show (4 : Fin 5).castSucc = 4 from rfl] at hbd ⊢
    exact le_of_eq_of_le (by ring) (hbd.trans_eq (by ring))
  have hsq_int (i : Fin 5) : Integrable (fun x ↦ W1p.value (w i) x ^ 2) μ :=
    (Lp.memLp _).integrable_sq
  have hint_q : Integrable qFn μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hsq_int i).const_mul (-extEndemicAlpha5 r)
  obtain ⟨hi0, hb0⟩ := quad5_cubic_term_le r hC_tri hTri A (w 0) (w 0) (w 1)
    (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨hi1, hb1⟩ := quad5_cubic_term_le r hC_tri hTri B (w 1) (w 0) (w 1)
    (le_add_of_nonneg_left (norm_nonneg _))
  have hcb : cubFn = fun x ↦
      (2 * r.β * A) * (W1p.value (w 0) x * W1p.value (w 0) x * W1p.value (w 1) x) +
      (2 * r.β * B) * (W1p.value (w 1) x * W1p.value (w 0) x * W1p.value (w 1) x) :=
    funext fun _ ↦ by dsimp only [cubFn]; ring
  have hint_cub : Integrable cubFn μ := by rw [hcb]; exact hi0.add hi1
  have hmono : (2 * quad5Bilin r fun i j ↦ ⟪hf i, W1p.value (w j)⟫_ℝ) ≤
      ∫ x, (qFn x + cubFn x) ∂μ :=
    hlhs_eq.symm ▸ integral_mono_ae ((hquad_int.const_mul 2).congr hlhs_ae)
      (hint_q.add hint_cub) hpt_le
  have hrhs_eq : ∫ x, (qFn x + cubFn x) ∂μ =
      -extEndemicAlpha5 r * ∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2 + ∫ x in ↑𝒰, cubFn x := by
    rw [integral_add hint_q hint_cub, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hsq_int i]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ W1p.integral_value_sq_eq_norm_value_sq (w i)
  rw [hrhs_eq] at hmono
  have hcub_bd : ∫ x in ↑𝒰, cubFn x ≤
      extEndemicKCub r C_tri * (‖W1p.value (w 0)‖ + ‖W1p.value (w 1)‖) *
        (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
    rw [hcb, integral_add hi0 hi1, extEndemicKCub]
    exact (add_le_add hb0 hb1).trans_eq (by dsimp only [A, B]; ring)
  have hnorm_le (i : Fin 5) :
      ‖W1p.value (w i)‖ ≤ Real.sqrt (extEndemicTrapB r C_tri / extEndemicCMin r) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      ((Finset.single_le_sum (f := fun j : Fin 5 ↦ ‖W1p.value (w j)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans ((le_div_iff₀' hcMin).mpr hV_le)))
  have hcub_small : extEndemicKCub r C_tri * (Real.sqrt (extEndemicTrapB r C_tri /
      extEndemicCMin r) + Real.sqrt (extEndemicTrapB r C_tri / extEndemicCMin r)) ≤
      extEndemicGammaDiss r / 2 := by
    rw [show extEndemicTrapB r C_tri / extEndemicCMin r = (extEndemicGammaDiss r /
        (4 * (extEndemicKCub r C_tri + 1))) ^ 2 by rw [extEndemicTrapB]; field_simp [hcMin.ne'],
      Real.sqrt_sq (by positivity)]
    have hdiv : extEndemicKCub r C_tri / (extEndemicKCub r C_tri + 1) ≤ 1 :=
      (div_le_one (by linarith [hK_nn])).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ extEndemicGammaDiss r / 2)
    have heq : extEndemicKCub r C_tri * (extEndemicGammaDiss r /
        (4 * (extEndemicKCub r C_tri + 1)) + extEndemicGammaDiss r /
        (4 * (extEndemicKCub r C_tri + 1))) =
        (extEndemicKCub r C_tri / (extEndemicKCub r C_tri + 1)) *
          (extEndemicGammaDiss r / 2) := by field_simp; ring
    linarith only [hmul, heq]
  have hH1_sub : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 ≤
      (∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) + ∑ i : Fin 5, ‖W1p.gradient (w i)‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Fin.sum_univ_five, Fin.sum_univ_five]
    linarith [sq_nonneg ‖W1p.value (w 2)‖, sq_nonneg ‖W1p.value (w 3)‖,
      sq_nonneg ‖W1p.value (w 4)‖, sq_nonneg ‖W1p.gradient (w 2)‖,
      sq_nonneg ‖W1p.gradient (w 3)‖, sq_nonneg ‖W1p.gradient (w 4)‖]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hnorm_le 0) (hnorm_le 1)) hK_nn)
    hH1_sub (by positivity) (by positivity)
  have htr := h1.trans (mul_le_mul_of_nonneg_right hcub_small (by positivity :
    0 ≤ (∑ i : Fin 5, ‖W1p.value (w i)‖ ^ 2) + ∑ i : Fin 5, ‖W1p.gradient (w i)‖ ^ 2))
  linarith only [hmono, hcub_bd, htr]

private lemma extEndemic_energy_dissipation
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r)
    {C_tri : ℝ} (hC_tri : 0 < C_tri) (hTri : TriBound 𝒰 C_tri)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u) :
    (∀ t : ℝ, 0 ≤ t → extEndemicCMin r * ∑ i : Fin 5,
        ‖W1p.value (u i.castSucc t - W1p.const (extEndemicEquilibrium r i.castSucc))‖ ^ 2 ≤
        extEndemicV r u t ∧
      extEndemicV r u t ≤ extEndemicCMax r * ∑ i : Fin 5,
        ‖W1p.value (u i.castSucc t - W1p.const (extEndemicEquilibrium r i.castSucc))‖ ^ 2) ∧
    ContinuousOn (extEndemicV r u) (Ici 0) ∧
    (∀ T : ℝ, 0 < T → (∀ τ ∈ Icc 0 T, extEndemicV r u τ ≤ extEndemicTrapB r C_tri) →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        extEndemicV r u t - extEndemicV r u s ≤
          -(extEndemicKDiss r) * ∫ τ in s..t, extEndemicV r u τ) := by
  obtain ⟨hcMin, hcMax, _, hγ_diss, _, _, hk_diss⟩ := extEndemic_constants_pos r hR0 hC_tri
  have hd := r.d_pos; let yStar := extEndemicEquilibrium r
  let w : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (yStar i)
  have hV_eq (t : ℝ) : extEndemicV r u t =
      quad5Bilin r (fun i j ↦ ⟪W1p.value (w i.castSucc t), W1p.value (w j.castSucc t)⟫_ℝ) :=
    quad5Bilin_inner_eq r (fun i ↦ W1p.value (w i.castSucc t))
  have hV_bd t (_ : 0 ≤ t) :
      extEndemicCMin r * ∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2 ≤ extEndemicV r u t ∧
      extEndemicV r u t ≤ extEndemicCMax r * ∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2 :=
    (extEndemicQuad5_cmin_cmax_bounds r hR0 (fun i ↦ W1p.value (w i.castSucc t))).2.2
  have w_val_cont {b : ℝ} {f : ℝ → W1p volume 𝒰 2} (hf : ContinuousOn f (Icc 0 b)) :
      ContinuousOn (fun τ ↦ W1p.value (f τ)) (Icc 0 b) :=
    ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn hf).congr
      fun _ _ ↦ (W1p.valueL_apply _).symm
  have hV_cont : ContinuousOn (extEndemicV r u) (Ici 0) := by
    refine continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun ⟨t₀, ht₀⟩ ↦ ?_)
    obtain ⟨_, _, _, _, hs⟩ :=
      isGlobalStrongReactionDiffusionSolution_iff.mp hu (t₀ + 1) (by linarith [mem_Ici.mp ht₀])
    obtain ⟨_, _, _, hsol, _, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 (by linarith [mem_Ici.mp ht₀]) hd hs
    have hc (i : Fin 6) : ContinuousOn (fun t ↦ W1p.value (w i t)) (Icc 0 (t₀ + 1)) :=
      w_val_cont ((isLinearNeumannParabolicSolution_iff.mp (hsol i)).1.sub continuousOn_const)
    have hV_cb : ContinuousOn (extEndemicV r u) (Icc 0 (t₀ + 1)) := by
      rw [show extEndemicV r u = _ from funext hV_eq]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul ((hc i.castSucc).inner (hc j.castSucc))
    exact (continuousWithinAt_iff_continuousAt_domRestrict (extEndemicV r u) ht₀).mp
      ((hV_cb.continuousWithinAt ⟨mem_Ici.mp ht₀, by linarith⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀)), self_mem_nhdsWithin]
          with y hy1 hy2; exact ⟨mem_Ici.mp hy2, hy1.le⟩))
  refine ⟨hV_bd, hV_cont, fun T _ hV_le s t hs hst _ ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt; · simp
  let T_rem := t - s; have hT_rem : 0 < T_rem := sub_pos.mpr hst_lt
  have hs_add : s + T_rem = t := sub_add_cancel t s |>.symm ▸ by ring
  obtain ⟨h_f, _, hh_mem, hsol_sh, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 hd (extSchrReaction r) hu hs hT_rem yStar
  have hpol (i j : Fin 6) : ⟪W1p.value (w i t), W1p.value (w j t)⟫_ℝ +
      2 * r.d * (∫ τ in (0 : ℝ)..T_rem,
        ⟪W1p.gradient (w i (s + τ)), W1p.gradient (w j (s + τ))⟫_ℝ) =
      ⟪W1p.value (w i s), W1p.value (w j s)⟫_ℝ + (∫ τ in (0 : ℝ)..T_rem,
        (⟪h_f i τ, W1p.value (w j (s + τ))⟫_ℝ + ⟪h_f j τ, W1p.value (w i (s + τ))⟫_ℝ)) := by
    simpa only [hs_add] using linearNeumannParabolic_polarized_energy_eq hT_rem.le
      hd (hsol_sh i) (hsol_sh j) ⟨hT_rem.le, le_rfl⟩
  have hw_val_cont (i : Fin 6) :=
    w_val_cont (isLinearNeumannParabolicSolution_iff.mp (hsol_sh i)).1
  have hw_grad_cont (i : Fin 6) :
      ContinuousOn (fun τ ↦ W1p.gradient (w i (s + τ))) (Icc 0 T_rem) :=
    ((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      (isLinearNeumannParabolicSolution_iff.mp (hsol_sh i)).1).congr fun _ _ ↦
        (W1p.gradientL_apply _).symm
  have hgrad_int (i j : Fin 6) : IntervalIntegrable
      (fun τ ↦ ⟪W1p.gradient (w i (s + τ)), W1p.gradient (w j (s + τ))⟫_ℝ) volume 0 T_rem :=
    ((hw_grad_cont i).inner (hw_grad_cont j)).intervalIntegrable_of_Icc hT_rem.le
  have hfor_int (i j : Fin 6) : IntervalIntegrable
      (fun τ ↦ ⟪h_f i τ, W1p.value (w j (s + τ))⟫_ℝ) volume 0 T_rem :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mpr ((hh_mem i).integrable_inner
      ((hw_val_cont j).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2))
  let gradForm : ℝ → ℝ := fun τ ↦
    extEndemicQuad5 r (fun i : Fin 5 ↦ W1p.gradient (w i.castSucc (s + τ)))
  let reactForm : ℝ → ℝ := fun τ ↦
    2 * quad5Bilin r (fun i j ↦ ⟪h_f i.castSucc τ, W1p.value (w j.castSucc (s + τ))⟫_ℝ)
  obtain ⟨hgradForm_int, hg_sp⟩ := intervalIntegral_quad5Bilin r
    fun i j ↦ hgrad_int i.castSucc j.castSucc
  rw [show (fun τ ↦ quad5Bilin r (fun i j ↦
      ⟪W1p.gradient (w i.castSucc (s + τ)), W1p.gradient (w j.castSucc (s + τ))⟫_ℝ)) =
      gradForm from funext fun τ ↦ (quad5Bilin_inner_eq r _).symm] at hgradForm_int hg_sp
  obtain ⟨hreact_base, hr_sp⟩ := intervalIntegral_quad5Bilin r
    fun i j ↦ hfor_int i.castSucc j.castSucc
  have hV_eq_diff : extEndemicV r u t - extEndemicV r u s = -2 * r.d *
      (∫ τ in (0 : ℝ)..T_rem, gradForm τ) + (∫ τ in (0 : ℝ)..T_rem, reactForm τ) := by
    have hsum : ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j *
        (⟪W1p.value (w i.castSucc t), W1p.value (w j.castSucc t)⟫_ℝ + 2 * r.d *
          ∫ τ in (0 : ℝ)..T_rem, ⟪W1p.gradient (w i.castSucc (s + τ)),
            W1p.gradient (w j.castSucc (s + τ))⟫_ℝ) =
        ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j *
          (⟪W1p.value (w i.castSucc s), W1p.value (w j.castSucc s)⟫_ℝ + ∫ τ in (0 : ℝ)..T_rem,
            (⟪h_f i.castSucc τ, W1p.value (w j.castSucc (s + τ))⟫_ℝ +
             ⟪h_f j.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hpol i.castSucc j.castSucc]
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc] at hsum
    have hL1 : ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j * 2 * r.d *
        ∫ τ in (0 : ℝ)..T_rem, ⟪W1p.gradient (w i.castSucc (s + τ)),
          W1p.gradient (w j.castSucc (s + τ))⟫_ℝ =
        2 * r.d * ∫ τ in (0 : ℝ)..T_rem, gradForm τ := by
      rw [hg_sp, quad5Bilin, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hR1 : ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j * ∫ τ in (0 : ℝ)..T_rem,
        (⟪h_f i.castSucc τ, W1p.value (w j.castSucc (s + τ))⟫_ℝ +
         ⟪h_f j.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ) =
        ∫ τ in (0 : ℝ)..T_rem, reactForm τ := by
      simp_rw [intervalIntegral.integral_add (hfor_int _ _) (hfor_int _ _), mul_add,
        Finset.sum_add_distrib]
      have hswap : ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j * ∫ τ in (0 : ℝ)..T_rem,
          ⟪h_f j.castSucc τ, W1p.value (w i.castSucc (s + τ))⟫_ℝ = quad5Bilin r (fun i j ↦
          ∫ τ in (0 : ℝ)..T_rem, ⟪h_f i.castSucc τ, W1p.value (w j.castSucc (s + τ))⟫_ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [quad5Weights_symm]
      rw [hswap]
      change quad5Bilin r (fun i j ↦ ∫ τ in (0 : ℝ)..T_rem,
          ⟪h_f i.castSucc τ, W1p.value (w j.castSucc (s + τ))⟫_ℝ) +
        quad5Bilin r (fun i j ↦ ∫ τ in (0 : ℝ)..T_rem,
          ⟪h_f i.castSucc τ, W1p.value (w j.castSucc (s + τ))⟫_ℝ) = _
      rw [← two_mul, ← hr_sp, ← intervalIntegral.integral_const_mul]
    have hVt : ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j *
        ⟪W1p.value (w i.castSucc t), W1p.value (w j.castSucc t)⟫_ℝ = extEndemicV r u t :=
      (hV_eq t).symm
    have hVs : ∑ i : Fin 5, ∑ j : Fin 5, quad5Weights r i j *
        ⟪W1p.value (w i.castSucc s), W1p.value (w j.castSucc s)⟫_ℝ = extEndemicV r u s :=
      (hV_eq s).symm
    rw [hVt, hL1, hVs, hR1] at hsum; linarith only [hsum]
  let H1sq : ℝ → ℝ := fun τ ↦ ∑ i : Fin 5, ‖W1p.gradient (w i.castSucc (s + τ))‖ ^ 2
  let L2sq : ℝ → ℝ := fun τ ↦ ∑ i : Fin 5, ‖W1p.value (w i.castSucc (s + τ))‖ ^ 2
  have hH1sq_int : IntervalIntegrable H1sq volume 0 T_rem := intervalIntegrable_sum5 fun i ↦
    (hgrad_int i.castSucc i.castSucc).congr fun _ _ ↦ real_inner_self_eq_norm_sq _
  have hL2sq_int : IntervalIntegrable L2sq volume 0 T_rem := intervalIntegrable_sum5 fun i ↦
    ((hw_val_cont i.castSucc).norm.pow 2).intervalIntegrable_of_Icc hT_rem.le
  have hgrad_bd : extEndemicCMin r * (∫ τ in (0 : ℝ)..T_rem, H1sq τ) ≤
      ∫ τ in (0 : ℝ)..T_rem, gradForm τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT_rem.le (hH1sq_int.const_mul _) hgradForm_int
      fun τ _ ↦ (extEndemicQuad5_cmin_cmax_bounds r hR0
        (fun i ↦ W1p.gradient (w i.castSucc (s + τ)))).2.2.1
  have hreact_int_le : (∫ τ in (0 : ℝ)..T_rem, reactForm τ) ≤
      (-extEndemicAlpha5 r + extEndemicGammaDiss r / 2) * (∫ τ in (0 : ℝ)..T_rem, L2sq τ) +
        (extEndemicGammaDiss r / 2) * (∫ τ in (0 : ℝ)..T_rem, H1sq τ) := by
    have hle : (∫ τ in (0 : ℝ)..T_rem, reactForm τ) ≤ ∫ τ in (0 : ℝ)..T_rem,
        ((-extEndemicAlpha5 r + extEndemicGammaDiss r / 2) * L2sq τ +
          (extEndemicGammaDiss r / 2) * H1sq τ) := by
      rw [intervalIntegral.integral_of_le hT_rem.le, intervalIntegral.integral_of_le hT_rem.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp
        (hreact_base.const_mul 2)) ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp
        ((hL2sq_int.const_mul _).add (hH1sq_int.const_mul _))) ?_
      filter_upwards [hF_ae 0, hF_ae 1, hF_ae 2, hF_ae 3, hF_ae 4,
        ae_restrict_mem measurableSet_Ioo] with τ h0 h1 h2 h3 h4 hτ
      have hτ_st : s + τ ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact (extEndemic_reactForm_pointwise_le r hR0 hC_tri hTri (fun j ↦ u j (s + τ))
        (fun i ↦ h_f i.castSucc τ)
        (fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4)
        ((hV_bd (s + τ) hτ_st.1).1.trans (hV_le (s + τ) hτ_st))).trans_eq
        (by dsimp only [L2sq, H1sq]; ring)
    rw [intervalIntegral.integral_add (hL2sq_int.const_mul _) (hH1sq_int.const_mul _),
      intervalIntegral.integral_const_mul (-extEndemicAlpha5 r + extEndemicGammaDiss r / 2),
      intervalIntegral.integral_const_mul (extEndemicGammaDiss r / 2)] at hle
    exact hle
  have hcomb_diss : extEndemicV r u t - extEndemicV r u s ≤
      -(extEndemicGammaDiss r / 2) * (∫ τ in (0 : ℝ)..T_rem, L2sq τ) := by
    have hH1_nn : 0 ≤ ∫ τ in (0 : ℝ)..T_rem, H1sq τ :=
      intervalIntegral.integral_nonneg hT_rem.le fun _ _ ↦ by dsimp only [H1sq]; positivity
    have hL2_nn : 0 ≤ ∫ τ in (0 : ℝ)..T_rem, L2sq τ :=
      intervalIntegral.integral_nonneg hT_rem.le fun _ _ ↦ by dsimp only [L2sq]; positivity
    have hγ1 : extEndemicGammaDiss r ≤ extEndemicAlpha5 r := by
      rw [extEndemicGammaDiss]; exact min_le_left _ _
    have hγ2 : extEndemicGammaDiss r ≤ 2 * r.d * extEndemicCMin r := by
      rw [extEndemicGammaDiss]; exact min_le_right _ _
    linarith only [hV_eq_diff, mul_le_mul_of_nonneg_left hgrad_bd (by positivity : 0 ≤ 2 * r.d),
      hreact_int_le, mul_nonpos_of_nonpos_of_nonneg (by linarith only [hγ2, hγ_diss] :
        -2 * r.d * extEndemicCMin r + extEndemicGammaDiss r / 2 ≤ 0) hH1_nn,
      mul_le_mul_of_nonneg_right (by linarith only [hγ1] :
        -extEndemicAlpha5 r + extEndemicGammaDiss r / 2 ≤ -(extEndemicGammaDiss r / 2)) hL2_nn]
  have hV_int_le : (∫ τ in s..t, extEndemicV r u τ) ≤
      extEndemicCMax r * (∫ τ in (0 : ℝ)..T_rem, L2sq τ) := by
    rw [show (∫ τ in s..t, extEndemicV r u τ) =
        ∫ τ in (0 : ℝ)..T_rem, extEndemicV r u (s + τ) by
      simpa only [add_zero, hs_add] using (intervalIntegral.integral_comp_add_left
        (extEndemicV r u) s (a := 0) (b := T_rem)).symm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT_rem.le ((hV_cont.comp (continuous_const.add
      continuous_id).continuousOn fun τ hτ ↦ mem_Ici.mpr (by change 0 ≤ s + τ; linarith [hτ.1]))
      |>.intervalIntegrable_of_Icc hT_rem.le) (hL2sq_int.const_mul _)
      fun τ hτ ↦ (hV_bd (s + τ) (by linarith [hτ.1])).2
  have hm := mul_le_mul_of_nonneg_left hV_int_le hk_diss.le
  rw [← mul_assoc, show extEndemicKDiss r * extEndemicCMax r = extEndemicGammaDiss r / 2 from
    (by rw [extEndemicKDiss]; field_simp [hcMax.ne'])] at hm
  linarith only [hcomb_diss, hm]

/-! ### Section 4: Uniform `L²` Bound, `R`-Equation Damping, and Local Stability Theorems -/

private lemma extEndemic_l2_bound_and_tendsto
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    ∃ (δ₀ C_unif : ℝ), 0 < δ₀ ∧ 0 < C_unif ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ (ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2) (u : Fin 6 → ℝ → W1p volume 𝒰 2),
          (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
          h2EquilibriumDist 𝒰 h𝒰.isBounded 6 ϑ₀ (extEndemicEquilibrium r) < δ →
          IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
            (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u →
          (∀ t : ℝ, 0 ≤ t →
            l2EquilibriumDist 𝒰 h𝒰.isBounded 6 (fun i ↦ W1p.value (u i t))
              (extEndemicEquilibrium r) ≤ C_unif * δ) ∧
          Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6
            (fun i ↦ W1p.value (u i t)) (extEndemicEquilibrium r)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  obtain ⟨C_H2, hCH2_pos, hSob⟩ := exists_ae_abs_le_of_wkp_two_dim2 h𝒰
  obtain ⟨C_tri, hC_tri, hTri⟩ := exists_trilinear_l2_w1p_dim2 h𝒰
  obtain ⟨hcMin, hcMax, _, _, _, _, hkDiss⟩ := extEndemic_constants_pos r hR0 hC_tri
  let C₅ := Real.sqrt (5 * extEndemicCMax r / extEndemicCMin r)
  have hC₅ : 0 < C₅ := Real.sqrt_pos.mpr (by positivity)
  let C_g := (r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄) * C₅
  have hC_g : 0 ≤ C_g := by
    have := r.γ₁_pos; have := r.γ₂_pos; have := r.γ₃_pos; have := r.γ₄_pos; positivity
  let C_R := Real.sqrt (1 + r.η₄⁻¹ ^ 2 * C_g ^ 2)
  let C_unif := Real.sqrt (C₅ ^ 2 + C_R ^ 2)
  let δ₀ := Real.sqrt (extEndemicTrapB r C_tri / (5 * extEndemicCMax r))
  refine ⟨δ₀, C_unif, Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity),
    fun {δ} hδ hδ_le ϑ₀ u _ hdist hu ↦ ?_⟩
  obtain ⟨_, hl2_init, _⟩ :=
    initial_linfty_and_l2_of_h2EquilibriumDist_lt h𝒰 hCH2_pos hSob hdist
  obtain ⟨hV_bd, hV_cont, hdiss_below⟩ := extEndemic_energy_dissipation h𝒰 r hR0 hC_tri hTri hu
  let yStar := extEndemicEquilibrium r
  let w : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (yStar i)
  let w0 : Fin 6 → W1p volume 𝒰 2 := fun i ↦ Wkp.firstOrder 1 (ϑ₀ i) - W1p.const (yStar i)
  have hu0_init (i : Fin 6) : u i 0 = Wkp.firstOrder 1 (ϑ₀ i) := by
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu 1 zero_lt_one
    exact ((isStrongReactionDiffusionSolution_iff.mp hs).1 i).2
  have hV0_lt : extEndemicV r u 0 < 5 * extEndemicCMax r * δ ^ 2 := by
    have hsq (i : Fin 5) : ‖W1p.value (w i.castSucc 0)‖ ^ 2 < δ ^ 2 := by
      have hw_eq0 : w i.castSucc 0 = w0 i.castSucc := by
        dsimp only [w, w0]; rw [hu0_init i.castSucc]
      rw [hw_eq0]; exact pow_lt_pow_left₀ (hl2_init i.castSucc) (norm_nonneg _) two_ne_zero
    have hsum : ∑ i : Fin 5, ‖W1p.value (w i.castSucc 0)‖ ^ 2 < 5 * δ ^ 2 := by
      rw [Fin.sum_univ_five]; linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4]
    exact (hV_bd 0 le_rfl).2.trans_lt ((mul_lt_mul_of_pos_left hsum hcMax).trans_eq (by ring))
  have hV0_lt_B : extEndemicV r u 0 < extEndemicTrapB r C_tri := by
    have h1 := pow_le_pow_left₀ hδ.le hδ_le 2; rw [Real.sq_sqrt (by positivity)] at h1
    linarith [(le_div_iff₀' (by positivity : 0 < 5 * extEndemicCMax r)).mp h1]
  obtain ⟨_, hV_le_V0, hV_tend⟩ := forall_lt_of_dissipative_below hkDiss hV0_lt_B
    (fun t ht ↦ le_trans (mul_nonneg hcMin.le (by positivity)) (hV_bd t ht).1) hV_cont
    hdiss_below
  have h5_unif t (ht : 0 ≤ t) :
      ∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2 ≤ C₅ ^ 2 * δ ^ 2 :=
    ((le_div_iff₀' hcMin).mpr ((hV_bd t ht).1.trans ((hV_le_V0 t ht).trans hV0_lt.le))).trans_eq
      (by rw [Real.sq_sqrt (by positivity)]; ring)
  have hi_unif (i : Fin 5) t (ht : 0 ≤ t) : ‖W1p.value (w i.castSucc t)‖ ≤ C₅ * δ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hC₅.le hδ.le)]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j : Fin 5 ↦
      ‖W1p.value (w j.castSucc t)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      ((h5_unif t ht).trans_eq (by ring)))
  have h5_tend : Tendsto (fun t ↦ ∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hV_tend.const_mul (extEndemicCMin r)⁻¹)
      (.of_forall fun _ ↦ by positivity) (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
        have h1 := (hV_bd t ht).1; rwa [← le_div_iff₀' hcMin, div_eq_inv_mul] at h1)
  have hi_tend (i : Fin 5) : Tendsto (fun t ↦ ‖W1p.value (w i.castSucc t)‖) atTop (𝓝 0) := by
    have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5_tend
      (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ ↦ Finset.single_le_sum
        (f := fun j : Fin 5 ↦ ‖W1p.value (w j.castSucc _)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
    simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  let gR : ℝ → SpatialL2 𝒰 := fun s ↦ r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 3 s) +
    r.γ₃ • W1p.value (w 2 s) + r.γ₄ • W1p.value (w 4 s)
  have hg_norm_le s : ‖gR s‖ ≤ r.γ₁ * ‖W1p.value (w 1 s)‖ + r.γ₂ * ‖W1p.value (w 3 s)‖ +
      r.γ₃ * ‖W1p.value (w 2 s)‖ + r.γ₄ * ‖W1p.value (w 4 s)‖ := by
    refine (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))).trans_eq ?_
    simp only [norm_smul, Real.norm_of_nonneg r.γ₁_pos.le, Real.norm_of_nonneg r.γ₂_pos.le,
      Real.norm_of_nonneg r.γ₃_pos.le, Real.norm_of_nonneg r.γ₄_pos.le]
  have hg_bd s (hs : 0 ≤ s) : ‖gR s‖ ≤ C_g * δ :=
    (hg_norm_le s).trans ((add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hi_unif 1 s hs) r.γ₁_pos.le)
      (mul_le_mul_of_nonneg_left (hi_unif 3 s hs) r.γ₂_pos.le))
      (mul_le_mul_of_nonneg_left (hi_unif 2 s hs) r.γ₃_pos.le))
      (mul_le_mul_of_nonneg_left (hi_unif 4 s hs) r.γ₄_pos.le)).trans_eq
      (by dsimp only [C_g]; ring))
  have hg_tend : Tendsto (fun t ↦ ‖gR t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((((hi_tend 1).const_mul r.γ₁).add ((hi_tend 3).const_mul r.γ₂)).add
        ((hi_tend 2).const_mul r.γ₃)).add ((hi_tend 4).const_mul r.γ₄))
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hg_norm_le)
  have hsol5 b (hb : 0 < b) : MemLp gR 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (w0 5)
        (fun s ↦ r.d⁻¹ • (-(r.η₄ • W1p.value (w 5 s)) + gR s)) (w 5) w' :=
    damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 5 (yStar 5) r.η₄ gR hb (by
      filter_upwards with s
      filter_upwards [Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 3 s) +
          r.γ₃ • W1p.value (w 2 s)) (r.γ₄ • W1p.value (w 4 s)),
        Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 3 s))
          (r.γ₃ • W1p.value (w 2 s)),
        Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s)) (r.γ₂ • W1p.value (w 3 s)),
        Lp.coeFn_smul r.γ₁ (W1p.value (w 1 s)), Lp.coeFn_smul r.γ₂ (W1p.value (w 3 s)),
        Lp.coeFn_smul r.γ₃ (W1p.value (w 2 s)), Lp.coeFn_smul r.γ₄ (W1p.value (w 4 s)),
        w1p_val_sub_const_ae_ext (u 1 s) (yStar 1), w1p_val_sub_const_ae_ext (u 2 s) (yStar 2),
        w1p_val_sub_const_ae_ext (u 3 s) (yStar 3), w1p_val_sub_const_ae_ext (u 4 s) (yStar 4)]
        with x ha3 ha2 ha1 hs1 hs2 hs3 hs4 hw1 hw2 hw3 hw4
      change (gR s : EuclideanSpace ℝ (Fin 2) → ℝ) x = _ at ha3
      rw [ha3, Pi.add_apply, ha2, Pi.add_apply, ha1, Pi.add_apply, hs1, hs2, hs3, hs4,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hw1, hw2, hw3, hw4, extSchrReaction_five]
      dsimp only [yStar] at *; rw [extEndemicEquilibrium_five_def]
      field_simp [r.η₄_pos.ne']; ring)
  obtain ⟨hw5_bd, hw5_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos r.η₄_pos
    (mul_nonneg hC_g hδ.le) (fun b hb ↦ (hsol5 b hb).2) (fun b hb ↦ (hsol5 b hb).1)
    hg_bd hg_tend
  have hdist_eq (t : ℝ) :
      l2EquilibriumDist 𝒰 h𝒰.isBounded 6 (fun i ↦ W1p.value (u i t)) (extEndemicEquilibrium r) =
        Real.sqrt ((∑ i : Fin 5, ‖W1p.value (w i.castSucc t)‖ ^ 2) +
          ‖W1p.value (w 5 t)‖ ^ 2) := by
    rw [l2EquilibriumDist_def]; congr 1; rw [Fin.sum_univ_six, Fin.sum_univ_five]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 5).castSucc = 2 from rfl,
      show (3 : Fin 5).castSucc = 3 from rfl, show (4 : Fin 5).castSucc = 4 from rfl]
    simp_rw [show ∀ i : Fin 6, W1p.value (u i t) - Lp.const 2 _ (extEndemicEquilibrium r i) =
      W1p.value (w i t) from fun i ↦ (w1p_value_sub_const_eq (u i t) (yStar i)).symm]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [hdist_eq t]
    have h5sq : ‖W1p.value (w 5 t)‖ ^ 2 ≤ C_R ^ 2 * δ ^ 2 := by
      have hw05 := pow_le_pow_left₀ (norm_nonneg _) (hl2_init 5).le 2
      have hCR_sq : C_R ^ 2 = 1 + r.η₄⁻¹ ^ 2 * C_g ^ 2 := Real.sq_sqrt (by positivity)
      exact (hw5_bd t ht).trans (by rw [mul_pow, hCR_sq]; nlinarith)
    have hCu_sq : C_unif ^ 2 = C₅ ^ 2 + C_R ^ 2 := Real.sq_sqrt (by positivity)
    exact (Real.sqrt_le_sqrt (by rw [mul_pow, hCu_sq]; linarith [h5_unif t ht])).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hδ.le))
  · simp_rw [hdist_eq]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (by simpa using h5_tend.add (hw5_tend.pow 2))

/-- `L²` Lyapunov stability of `extEndemicEquilibrium`: whenever
`1 < extBasicReproductionNumber r` on a smooth bounded domain `𝒰 ⊂ ℝ²`,
`extEndemicEquilibrium r` is Lyapunov stable in `(L²(𝒰))⁶` with respect to non-negative
`(H²(𝒰))⁶` perturbations. -/
theorem isLyapunovStableL2_extEndemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    IsLyapunovStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r) (extEndemicEquilibrium r) := by
  obtain ⟨δ₀, C_unif, hδ₀, hC, hspec⟩ := extEndemic_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLyapunovStableL2_iff]; intro ε hε
  let δ := min δ₀ (ε / (2 * C_unif))
  refine ⟨δ, lt_min hδ₀ (div_pos hε (by positivity)), fun ϑ₀ u hϑ₀ hdist hu t ht ↦ ?_⟩
  have h1 := (hspec (lt_min hδ₀ (div_pos hε (by positivity)))
    (min_le_left _ _) ϑ₀ u hϑ₀ hdist hu).1 t ht
  have h2 : C_unif * δ ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq
    (by field_simp [hC.ne'])
  linarith

/-- `L²` local asymptotic stability of `extEndemicEquilibrium`: whenever
`1 < extBasicReproductionNumber r` on a smooth bounded domain `𝒰 ⊂ ℝ²`,
`extEndemicEquilibrium r` is locally asymptotically stable in `(L²(𝒰))⁶` with respect to
non-negative `(H²(𝒰))⁶` perturbations. -/
theorem isLocallyAsymptoticallyStableL2_extEndemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extEndemicEquilibrium r) := by
  obtain ⟨δ₀, _, hδ₀, _, hspec⟩ := extEndemic_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLocallyAsymptoticallyStableL2_iff]
  exact ⟨isLyapunovStableL2_extEndemic_of_one_lt h𝒰 r hR0, δ₀, hδ₀,
    fun ϑ₀ u hϑ₀ hdist hu ↦ (hspec hδ₀ le_rfl ϑ₀ u hϑ₀ hdist hu).2⟩

end Papers.arxiv_2405_15532
