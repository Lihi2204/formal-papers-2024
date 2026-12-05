module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05637.ConstStep
public import Papers.arxiv_2406_05637.DescentBase
public import Papers.arxiv_2406_05637.DescentRR
public import Papers.arxiv_2406_05637.ExpCosine
public import Papers.arxiv_2406_05637.PLRelaxation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2406_05637.GeneralizedChung

/-!
# Random Reshuffling Convergence under Exponential and Cosine Step Sizes

This module formalizes the non-asymptotic and asymptotic convergence theorems for Random
Reshuffling (`RR`, without-replacement) with exponential and cosine step-size schedules under the
domain-restricted $(\theta, \mu)$-PL condition (`SatisfiesThetaPLOn D`, `RRAssumptionsOn D`) in
Lean 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.rr_exp_rate`,
  `Papers.arxiv_2406_05637.rr_exp_large_horizon_rate`,
  `Papers.arxiv_2406_05637.rr_exp_asymptotic`:
  non-asymptotic convergence rate, explicit finite-horizon large-$K$ bound, and asymptotic
  $\mathcal{O}((\log(K/\beta)/(\sqrt{N}K))^{\omega_r})$ scaling for RR with exponential step sizes.
* `Papers.arxiv_2406_05637.rr_cos_rate`,
  `Papers.arxiv_2406_05637.rr_cos_rate_printed`,
  `Papers.arxiv_2406_05637.rr_cos_asymptotic`,
  `Papers.arxiv_2406_05637.rr_cos_tuned_asymptotic`,
  `Papers.arxiv_2406_05637.rr_cos_tuned_asymptotic_log_mul`:
  non-asymptotic convergence rates (both the $(\pi^2/4)^{p/\theta}$ form and the printed
  $(\pi^2/4)^{1/\theta}$ form holding across all $p > 0$), untuned large-$K$ rate, and
  horizon-tuned complexity bounds in both $\log(\sqrt{N}K)$ and $\log(NK)$ forms for RR with
  cosine step sizes.

## Source correspondence

From `main.tex`:

* `\label{thm:rr_exp}`:
  `rr_exp_rate`, `rr_exp_large_horizon_rate`, `rr_exp_asymptotic`.
* `\label{thm:rr_cos}`:
  `rr_cos_rate`, `rr_cos_rate_printed`, `rr_cos_asymptotic`, `rr_cos_tuned_asymptotic`,
  `rr_cos_tuned_asymptotic_log_mul`.

## Formalization Notes

* Minor notation notes: in `\label{thm:rr_cos}`, lines 1686 and 1695 omit $r$-subscripts on
  $\varrho, \omega$, and `\label{eq:rr_cos2}` writes $\log(NK)$ where line 2889 yields the sharper
  $\log(\sqrt{N}K) \le \log(NK)$; both forms are proved, and $(\pi^2/4)^{1/\theta}$ holds for all
  $p > 0$ via `cos_step_tight_ratio_ge`. Because global `HasLipschitzGrad` and global
  `SatisfiesThetaPL` (`1/2 < θ`) force `f = fStar f`, all RR statements use convex invariant
  domains `D : Set E` via `RRAssumptionsOn D` and `SatisfiesThetaPLOn D`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637

/-! ### Random Reshuffling Convergence under Exponential Step Sizes -/

private lemma rr_step_descent_rec {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ}
    {L A σ θ μ α : ℝ} {η : ℕ → ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF η π x) (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (η k) σ₀ (x k ω) i ∈ D)
    (hα_le : α ≤ rrAlphaBar N θ L A μ σ) (hη : ∀ k < K, 0 < η k ∧ η k ≤ α) :
    ∀ k < K, optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
      (1 + (A * L ^ 2 / (2 * (N : ℝ))) * (η k) ^ (3 : ℝ)) *
          optGap P (TauCeti.finiteSumObj f) (x k) -
        (μ / 2) * (η k) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
          (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) * (η k) ^ (3 : ℝ) := by
  obtain ⟨_, hbar_le_2L, _⟩ :=
    rrAlphaBar_pos_and_relaxation (σ := σ) hassm.1 hPL.1 hassm.2.1 hassm.2.2.2.1 hPL.2.1
  intro k hk
  obtain ⟨hη_pos, hη_le⟩ := hη k hk
  have hd := rr_descent_step P htraj hassm hPL hD_inner hk hη_pos
    (hη_le.trans (hα_le.trans hbar_le_2L))
  have hrpow3 : (η k) ^ (3 : ℝ) = (η k) ^ 3 := by exact_mod_cast Real.rpow_natCast (η k) 3
  rw [hrpow3]
  linarith [show (1 + (A * L ^ 2 / (2 * (N : ℝ))) * (η k) ^ 3) *
        optGap P (TauCeti.finiteSumObj f) (x k) -
      (μ / 2) * (η k) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
        (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) * (η k) ^ 3 =
      (1 + A * L ^ 2 * (η k) ^ 3 / (2 * (N : ℝ))) *
        optGap P (TauCeti.finiteSumObj f) (x k) -
      (μ * (η k) / 2) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
        L ^ 2 * σ ^ 2 * (η k) ^ 3 / (2 * (N : ℝ)) by ring]

/-- Non-asymptotic convergence rate for Random Reshuffling with exponential step sizes
`expStep K α β p k = α * (β / K) ^ (p * k / K)`. -/
theorem rr_exp_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 1 ≤ K)
    {L A σ θ μ α β p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (expStep K α β p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (expStep K α β p k) σ₀ (x k ω) i ∈ D)
    (hα_pos : 0 < α) (hα_le : α ≤ rrAlphaBar N θ L A μ σ)
    (hβ0 : 0 < β) (hβK : β < (K : ℝ)) (hp : 0 < p) :
    let ϱr := rrVarro θ; let ωr := rrOmega θ
    let ζbar := rrZetaBar θ L μ σ; let ξbar := rrXiBar θ L μ σ
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      (4 * ζbar / (N : ℝ) ^ (1 / (2 * θ))) *
          max (((2 * p * Real.log ((K : ℝ) / β) * (N : ℝ) ^ (1 - 1 / (2 * θ))) /
              (θ * ξbar * (K : ℝ))) ^ ωr)
            (α ^ (1 / θ) * (β / (K : ℝ)) ^ (p / θ)) +
        optGap P (TauCeti.finiteSumObj f) (x 0) * Real.exp
          (-(ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
            ((1 - (β / (K : ℝ)) ^ (p / ϱr)) * (K : ℝ) / Real.log ((K : ℝ) / β))) := by
  intro ϱr ωr ζbar ξbar
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hbar_pos, _, hbar_rel⟩ :=
    rrAlphaBar_pos_and_relaxation (σ := σ) hN hPL.1 hassm.2.1 hassm.2.2.2.1 hPL.2.1
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hPL.1 hPL.2.1
  have hgen := pl_exp_recursion_rate
    (y := fun k ↦ optGap P (TauCeti.finiteSumObj f) (x k))
    hK hPL.1 (by norm_num : (1 : ℝ) < 3) (Real.rpow_pos_of_pos hNpos (-1 / (2 * θ)))
    (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by have := hassm.2.2.2.1; positivity) (half_pos hPL.2.1)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity) hbar_pos hbar_rel hα_pos hα_le
    hβ0 hβK hp (fun k _ ↦ optGap_nonneg P hPL.2.2.1 (x k))
    (rr_step_descent_rec P htraj hassm hPL hD_inner hα_le fun k _ ↦
      expStep_pos_and_le hK hα_pos hβ0 hβK hp k)
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hgen
  have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
  have hNpow_ne : (N : ℝ) ^ (1 - 1 / (2 * θ)) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  have hquot : ωr / ϱr = 1 / θ := by
    dsimp [ωr, ϱr]; rw [rrOmega_def, rrVarro_def]
    field_simp [hθ_ne, (show 3 * θ - 1 ≠ 0 by linarith [hPL.1.1])]
  change optGap P (TauCeti.finiteSumObj f) (x K) ≤ _ at hgen
  rw [hquot, show 4 * rrZeta N θ L μ σ = 4 * ζbar / (N : ℝ) ^ (1 / (2 * θ)) by
      dsimp [ζbar]
      rw [rrZeta_def, show (-1 : ℝ) / (2 * θ) = -(1 / (2 * θ)) by ring, Real.rpow_neg hNpos.le]
      ring,
    show 2 * p * (1 / θ) * Real.log ((K : ℝ) / β) / (rrXi N θ L μ σ * (K : ℝ)) =
        (2 * p * Real.log ((K : ℝ) / β) * (N : ℝ) ^ (1 - 1 / (2 * θ))) /
          (θ * ξbar * (K : ℝ)) by dsimp [ξbar]; rw [rrXi_def]; field_simp [hθ_ne, hNpow_ne],
    show -(rrXi N θ L μ σ * α ^ (1 / ϱr) / (p / ϱr)) =
        -(ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) by
      dsimp [ξbar]; rw [rrXi_def]; field_simp [hp.ne', hNpow_ne],
    show p * (1 / θ) = p / θ by ring] at hgen
  exact hgen

private lemma rr_params_pos_aux {N : ℕ} (hN : 1 ≤ N) {L θ μ σ : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hμ : 0 < μ) :
    0 < rrVarro θ ∧ 0 < rrOmega θ ∧ 0 ≤ rrZetaBar θ L μ σ ∧ 0 < rrXiBar θ L μ σ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hθ hμ
  have hp_all := pl_params_pos hθ (by norm_num : (1 : ℝ) < 3)
    (Real.rpow_pos_of_pos hNpos (-1 / (2 * θ))) (half_pos hμ)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity)
  have hxi_pos : 0 < rrXi N θ L μ σ := hmatch.2.2.2 ▸ hp_all.2.2.2
  rw [rrXi_def, div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hNpos _)] at hxi_pos
  exact ⟨hmatch.1 ▸ hp_all.1, hmatch.2.1 ▸ hp_all.2.1,
    by rw [rrZetaBar_def]; exact le_trans (by linarith [hθ.1]) (le_max_left _ _), hxi_pos⟩

private lemma rr_log_div_sqrt_rpow {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {β e : ℝ}
    (hβ0 : 0 < β) (hβK : β < (K : ℝ)) :
    (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ e =
      (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ e * (Real.sqrt (N : ℝ)) ^ (-e) := by
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog_pos : 0 < Real.log ((K : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβK)
  rw [show Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ)) =
      (Real.log ((K : ℝ) / β) / (K : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ by
    field_simp [hsqrtN_pos.ne', hKpos.ne'],
    Real.mul_rpow (by positivity) (inv_nonneg.mpr hsqrtN_pos.le),
    Real.inv_rpow hsqrtN_pos.le, ← Real.rpow_neg hsqrtN_pos.le]

private lemma rr_exp_branch1_eq {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {θ ξbar β p : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hξbar : 0 < ξbar) (hβ0 : 0 < β) (hβK : β < (K : ℝ))
    (hp : 0 < p) :
    ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ *
        (((2 * p * Real.log ((K : ℝ) / β) * (N : ℝ) ^ (1 - 1 / (2 * θ))) /
          (θ * ξbar * (K : ℝ))) ^ (rrOmega θ)) =
      (2 * p / (θ * ξbar)) ^ (rrOmega θ) *
        (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog_pos : 0 < Real.log ((K : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβK)
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hθ.1]
  have h3θ_ne : 3 * θ - 1 ≠ 0 := by linarith [hθ.1]
  have hN_exp1 : (1 - 1 / (2 * θ)) * rrOmega θ - 1 / (2 * θ) = -(rrOmega θ / 2) := by
    rw [rrOmega_def]; apply mul_left_cancel₀ h2θ_ne; apply mul_left_cancel₀ h3θ_ne
    field_simp [h2θ_ne, h3θ_ne, hθ_pos.ne']; ring
  rw [show (2 * p * Real.log ((K : ℝ) / β) * (N : ℝ) ^ (1 - 1 / (2 * θ))) /
        (θ * ξbar * (K : ℝ)) =
      (2 * p / (θ * ξbar)) * ((Real.log ((K : ℝ) / β) / (K : ℝ)) *
        (N : ℝ) ^ (1 - 1 / (2 * θ))) by field_simp,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hNpos.le]
  have hN_comb : ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ * (N : ℝ) ^ ((1 - 1 / (2 * θ)) * rrOmega θ) =
      (Real.sqrt (N : ℝ)) ^ (-rrOmega θ) := by
    rw [mul_comm, ← div_eq_mul_inv, ← Real.rpow_sub hNpos, hN_exp1, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hNpos.le]; congr 1; ring
  calc ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ *
        ((2 * p / (θ * ξbar)) ^ (rrOmega θ) *
          ((Real.log ((K : ℝ) / β) / (K : ℝ)) ^ (rrOmega θ) *
            (N : ℝ) ^ ((1 - 1 / (2 * θ)) * rrOmega θ)))
      = (2 * p / (θ * ξbar)) ^ (rrOmega θ) *
          ((Real.log ((K : ℝ) / β) / (K : ℝ)) ^ (rrOmega θ) *
            (((N : ℝ) ^ (1 / (2 * θ)))⁻¹ *
              (N : ℝ) ^ ((1 - 1 / (2 * θ)) * rrOmega θ))) := by ring
    _ = _ := by rw [hN_comb, ← rr_log_div_sqrt_rpow hN hK hβ0 hβK]

/-- Single-trajectory finite-horizon convergence rate
`O((log(K / β) / (√N * K)) ^ (rrOmega θ))` for Random Reshuffling with exponential step sizes
when `rrVarro θ ≤ p`, `2 * β ≤ K`, and
`(2 * p * log(√N * K)) / (θ * rrXiBar * α ^ (1 / rrVarro θ)) * N ^ (1 - 1 / (2 * θ)) ≤
  K / log(K / β)`. -/
theorem rr_exp_large_horizon_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 1 ≤ K)
    {L A σ θ μ α β p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (expStep K α β p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (expStep K α β p k) σ₀ (x k ω) i ∈ D)
    (hα_pos : 0 < α) (hα_le : α ≤ rrAlphaBar N θ L A μ σ)
    (hβ0 : 0 < β) (h2β : 2 * β ≤ (K : ℝ)) (hp : rrVarro θ ≤ p)
    (hK_cond : (2 * p * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) /
        (θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ)) * (N : ℝ) ^ (1 - 1 / (2 * θ)) ≤
      (K : ℝ) / Real.log ((K : ℝ) / β)) :
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      (4 * rrZetaBar θ L μ σ * max ((2 * p / (θ * rrXiBar θ L μ σ)) ^ (rrOmega θ))
          (α ^ (1 / θ) * (β / Real.log 2) ^ (rrOmega θ)) +
        optGap P (TauCeti.finiteSumObj f) (x 0) * (Real.log 2) ^ (-(rrOmega θ))) *
        (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hβK : β < (K : ℝ) := by linarith
  have hθ_pos : 0 < θ := by linarith [hPL.1.1]
  obtain ⟨hϱ_pos, hω_pos, hζbar_nn, hξbar_pos⟩ :=
    rr_params_pos_aux (L := L) (σ := σ) hN hPL.1 hPL.2.1
  have hp_pos : 0 < p := lt_of_lt_of_le hϱ_pos hp
  have hrate := rr_exp_rate P hK htraj hassm hPL hD_inner hα_pos hα_le hβ0 hβK hp_pos
  dsimp only at hrate
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ((K : ℝ) / β) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hβ0).mpr (by linarith))
  have hlog_pos : 0 < Real.log ((K : ℝ) / β) := lt_of_lt_of_le hlog2_pos hlog_ge
  let S : ℝ := (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hϱ_div_θ : rrVarro θ / θ = rrOmega θ := by
    rw [rrVarro_def, rrOmega_def]
    field_simp [hθ_pos.ne', (show 3 * θ - 1 ≠ 0 by linarith [hPL.1.1])]
  have hb1 := rr_exp_branch1_eq hN hK hPL.1 hξbar_pos hβ0 hβK hp_pos
  have hb2 : ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ * (α ^ (1 / θ) * (β / (K : ℝ)) ^ (p / θ)) ≤
      (α ^ (1 / θ) * (β / Real.log 2) ^ (rrOmega θ)) * S := by
    have hpow1 : (β / (K : ℝ)) ^ (p / θ) ≤ (β / (K : ℝ)) ^ (rrOmega θ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hβ0 hKpos) ((div_le_one hKpos).mpr hβK.le)
        (hϱ_div_θ ▸ div_le_div_of_nonneg_right hp hθ_pos.le)
    have hβK_le_log : β / (K : ℝ) ≤ (β / Real.log 2) * (Real.log ((K : ℝ) / β) / (K : ℝ)) := by
      calc β / (K : ℝ) ≤ (β / (K : ℝ)) * (Real.log ((K : ℝ) / β) / Real.log 2) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div hlog2_pos).mpr hlog_ge)
        _ = (β / Real.log 2) * (Real.log ((K : ℝ) / β) / (K : ℝ)) := by ring
    have hpow2 : (β / (K : ℝ)) ^ (rrOmega θ) ≤
        (β / Real.log 2) ^ (rrOmega θ) * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ (rrOmega θ) :=
      (Real.rpow_le_rpow (by positivity) hβK_le_log hω_pos.le).trans_eq
        (Real.mul_rpow (by positivity) (by positivity))
    have hN_le : ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ ≤ (Real.sqrt (N : ℝ)) ^ (-rrOmega θ) := by
      rw [← Real.rpow_neg hNpos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_
      have hω_le : rrOmega θ ≤ 1 / θ := by
        rw [rrOmega_def]; exact one_div_le_one_div_of_le hθ_pos (by linarith [hPL.1.1])
      linarith [div_le_div_of_nonneg_right hω_le zero_le_two,
        show (1 / θ) / 2 = 1 / (2 * θ) by ring]
    calc ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ * (α ^ (1 / θ) * (β / (K : ℝ)) ^ (p / θ))
        ≤ (Real.sqrt (N : ℝ)) ^ (-rrOmega θ) * (α ^ (1 / θ) *
            ((β / Real.log 2) ^ (rrOmega θ) * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ (rrOmega θ))) :=
          mul_le_mul hN_le (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (by positivity))
            (by positivity) (by positivity)
      _ = (α ^ (1 / θ) * (β / Real.log 2) ^ (rrOmega θ)) * S := by
          dsimp [S]; rw [rr_log_div_sqrt_rpow hN hK hβ0 hβK]; ring
  have hmax_le : (4 * rrZetaBar θ L μ σ / (N : ℝ) ^ (1 / (2 * θ))) *
      max (((2 * p * Real.log ((K : ℝ) / β) * (N : ℝ) ^ (1 - 1 / (2 * θ))) /
          (θ * rrXiBar θ L μ σ * (K : ℝ))) ^ (rrOmega θ))
        (α ^ (1 / θ) * (β / (K : ℝ)) ^ (p / θ)) ≤
      4 * rrZetaBar θ L μ σ * max ((2 * p / (θ * rrXiBar θ L μ σ)) ^ (rrOmega θ))
        (α ^ (1 / θ) * (β / Real.log 2) ^ (rrOmega θ)) * S := by
    rw [div_eq_mul_inv, mul_assoc (4 * rrZetaBar θ L μ σ),
      mul_max_of_nonneg _ _ (inv_nonneg.mpr (Real.rpow_nonneg hNpos.le _)),
      mul_assoc (4 * rrZetaBar θ L μ σ) _ S]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_four hζbar_nn)
    rw [max_le_iff, hb1]
    exact ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn,
      hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn)⟩
  have hβK_pow_half : (β / (K : ℝ)) ^ (p / rrVarro θ) ≤ 1 / 2 := by
    have hβK_half : β / (K : ℝ) ≤ 1 / 2 := (div_le_iff₀ hKpos).mpr (by linarith)
    exact (Real.rpow_le_rpow_of_exponent_ge (div_pos hβ0 hKpos) (by linarith)
      ((one_le_div hϱ_pos).mpr hp)).trans (by rwa [Real.rpow_one])
  have hexp_le : Real.exp
      (-(rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) /
          (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
        ((1 - (β / (K : ℝ)) ^ (p / rrVarro θ)) * (K : ℝ) / Real.log ((K : ℝ) / β))) ≤
      (Real.log 2) ^ (-(rrOmega θ)) * S := by
    have hNK_pos : 0 < Real.sqrt (N : ℝ) * (K : ℝ) := by positivity
    have hexp_NK : Real.exp
        (-(rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) /
            (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
          ((1 - (β / (K : ℝ)) ^ (p / rrVarro θ)) * (K : ℝ) / Real.log ((K : ℝ) / β))) ≤
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-(rrOmega θ)) := by
      rw [Real.rpow_def_of_pos hNK_pos, Real.exp_le_exp]
      let fac : ℝ := rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) /
        (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))
      have hfac_nn : 0 ≤ fac := by dsimp [fac]; positivity
      have hm1 := mul_le_mul_of_nonneg_left hK_cond (div_nonneg hfac_nn zero_le_two)
      have hlhs : (fac / 2) * ((2 * p * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) /
          (θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ)) * (N : ℝ) ^ (1 - 1 / (2 * θ))) =
          rrOmega θ * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) := by
        dsimp [fac]
        rw [show (rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) /
              (p * (N : ℝ) ^ (1 - 1 / (2 * θ))) / 2) *
            ((2 * p * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) /
              (θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ)) * (N : ℝ) ^ (1 - 1 / (2 * θ))) =
          (rrVarro θ / θ) * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) by
            field_simp [hp_pos.ne', hθ_pos.ne', hξbar_pos.ne',
              (Real.rpow_pos_of_pos hα_pos (1 / rrVarro θ)).ne',
              (Real.rpow_pos_of_pos hNpos (1 - 1 / (2 * θ))).ne'], hϱ_div_θ]
      have hmul := mul_le_mul_of_nonneg_left
        (show (1 / 2 : ℝ) ≤ 1 - (β / (K : ℝ)) ^ (p / rrVarro θ) by linarith)
        (mul_nonneg hfac_nn (div_nonneg hKpos.le hlog_pos.le))
      dsimp [fac] at hm1 hlhs hmul
      linarith [show rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) /
            (p * (N : ℝ) ^ (1 - 1 / (2 * θ))) * ((K : ℝ) / Real.log ((K : ℝ) / β)) * (1 / 2) =
          (rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) /
            (p * (N : ℝ) ^ (1 - 1 / (2 * θ))) / 2) * ((K : ℝ) / Real.log ((K : ℝ) / β)) by ring,
        show rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) /
            (p * (N : ℝ) ^ (1 - 1 / (2 * θ))) * ((K : ℝ) / Real.log ((K : ℝ) / β)) *
            (1 - (β / (K : ℝ)) ^ (p / rrVarro θ)) =
          rrVarro θ * rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ))) *
            ((1 - (β / (K : ℝ)) ^ (p / rrVarro θ)) * (K : ℝ) / Real.log ((K : ℝ) / β)) by ring,
        show Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * -rrOmega θ =
          -(rrOmega θ * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) by ring]
    refine hexp_NK.trans ?_
    have h1 : 1 ≤ (Real.log 2) ^ (-(rrOmega θ)) * (Real.log ((K : ℝ) / β)) ^ (rrOmega θ) := by
      rw [← show (Real.log 2) ^ (-(rrOmega θ)) * (Real.log 2) ^ (rrOmega θ) = 1 by
        rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog2_pos.le hlog_ge hω_pos.le)
        (by positivity)
    rw [show S = (Real.log ((K : ℝ) / β)) ^ (rrOmega θ) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-(rrOmega θ)) by
      dsimp [S]; rw [div_eq_mul_inv, Real.mul_rpow hlog_pos.le (inv_nonneg.mpr hNK_pos.le),
        Real.inv_rpow hNK_pos.le, ← Real.rpow_neg hNK_pos.le], ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg hNK_pos.le (-(rrOmega θ)))
  have hm2 := mul_le_mul_of_nonneg_left hexp_le (optGap_nonneg P hPL.2.2.1 (x 0))
  change optGap P (TauCeti.finiteSumObj f) (x K) ≤ _ * S
  linarith

/-- Asymptotic complexity rate `O((log(K / β) / (√N * K)) ^ ωr)` for Random Reshuffling with
exponential step sizes when `p ≥ θ * ωr` (capturing the `1 / N ^ (ωr / 2)` improvement over SGD
for fixed `N ≥ 1` as `K → ∞`). -/
theorem rr_exp_asymptotic {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N : ℕ} (hN : 1 ≤ N)
    {L A σ θ μ α β p Δ₀ : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → ℕ → Ω → E}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hμ : 0 < μ)
    (hα_pos : 0 < α) (hα_le : α ≤ rrAlphaBar N θ L A μ σ)
    (hβ0 : 0 < β) (hp : θ * rrOmega θ ≤ p) (hΔ₀ : 0 ≤ Δ₀)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (htraj : ∀ K : ℕ, β < (K : ℝ) → IsRRTrajectory K gradF (expStep K α β p) (π K) (x K))
    (hassm : ∀ K : ℕ, β < (K : ℝ) → RRAssumptionsOn D P K L A σ f gradF (π K) (x K))
    (hD_inner : ∀ K : ℕ, β < (K : ℝ) → ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N →
      ∀ ω : Ω, rrInnerIter gradF (expStep K α β p k) σ₀ (x K k ω) i ∈ D)
    (hinit : ∀ K : ℕ, β < (K : ℝ) → optGap P (TauCeti.finiteSumObj f) (x K 0) ≤ Δ₀) :
    let ωr := rrOmega θ; let ζbar := rrZetaBar θ L μ σ; let ξbar := rrXiBar θ L μ σ
    ∃ C_lead : ℝ,
      C_lead = 4 * ζbar * max ((2 * p / (θ * ξbar)) ^ ωr)
        (α ^ (1 / θ) * β ^ (p / θ) * (N : ℝ) ^ (ωr / 2 - 1 / (2 * θ))) ∧
      ∀ ε > 0, ∀ᶠ K : ℕ in atTop,
        optGap P (TauCeti.finiteSumObj f) (x K K) ≤
          (C_lead + ε) *
            (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr := by
  intro ωr ζbar ξbar
  let ϱr := rrVarro θ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  obtain ⟨(hϱ_pos : 0 < ϱr), (hω_pos : 0 < ωr), (hζbar_nn : 0 ≤ ζbar),
    (hξbar_pos : 0 < ξbar)⟩ := rr_params_pos_aux (L := L) (σ := σ) hN hθ hμ
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  have hp_pos : 0 < p := lt_of_lt_of_le (mul_pos hθ_pos hω_pos) hp
  let C_lead : ℝ := 4 * ζbar * max ((2 * p / (θ * ξbar)) ^ ωr)
    (α ^ (1 / θ) * β ^ (p / θ) * (N : ℝ) ^ (ωr / 2 - 1 / (2 * θ)))
  refine ⟨C_lead, rfl, fun ε hε ↦ ?_⟩
  let c0 : ℝ := (ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) * (1 / 2) * β
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have htend_ratio : Tendsto (fun K : ℕ ↦ (K : ℝ) / β) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hβ0
  have htend_u : Tendsto (fun y : ℝ ↦ y / Real.log y) atTop atTop := by
    have hev : (fun y : ℝ ↦ (Real.log y) ^ 1 / (1 * y + 0)) =ᶠ[atTop]
        fun y : ℝ ↦ (y / Real.log y)⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop 1] with y _; simp [inv_div]
    have hinv := (tendsto_congr' hev).mp (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
    have hpos : ∀ᶠ y : ℝ in atTop, 0 < (y / Real.log y)⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop 1] with y hy
      have : 0 < Real.log y := Real.log_pos hy; positivity
    exact (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos)).congr'
      (by filter_upwards with y; simp)
  have htend_exp : Tendsto (fun u : ℝ ↦ u ^ ωr * Real.exp (-c0 * u)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ωr c0 hc0_pos
  have hη_pos : 0 < ε / ((Δ₀ + 1) * (Real.sqrt (N : ℝ) * β) ^ ωr) := by positivity
  have hev_exp : ∀ᶠ K : ℕ in atTop,
      Δ₀ * Real.exp (-c0 * (((K : ℝ) / β) / Real.log ((K : ℝ) / β))) ≤
        ε * (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr := by
    have hev1 := (htend_exp.eventually (gt_mem_nhds hη_pos)).mono fun _ h ↦ h.le
    filter_upwards [(htend_u.comp htend_ratio).eventually hev1,
      htend_ratio.eventually (Filter.eventually_gt_atTop 1)] with K hKu hKβ
    dsimp [Function.comp_def] at hKu
    have hlog_pos : 0 < Real.log ((K : ℝ) / β) := Real.log_pos hKβ
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith [(one_lt_div hβ0).mp hKβ]
    have hu_pos : 0 < ((K : ℝ) / β) / Real.log ((K : ℝ) / β) := div_pos (by linarith) hlog_pos
    have hexp_le : Real.exp (-c0 * (((K : ℝ) / β) / Real.log ((K : ℝ) / β))) ≤
        (ε / (Δ₀ + 1)) * (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr := by
      have hm := (le_div_iff₀' (Real.rpow_pos_of_pos hu_pos ωr)).mpr hKu
      rw [div_eq_mul_inv (ε / ((Δ₀ + 1) * (Real.sqrt (N : ℝ) * β) ^ ωr)),
        ← Real.inv_rpow hu_pos.le,
        show (((K : ℝ) / β) / Real.log ((K : ℝ) / β))⁻¹ =
          (Real.sqrt (N : ℝ) * β) *
            (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) by
          field_simp [hK_pos.ne', hβ0.ne', hlog_pos.ne', hsqrtN_pos.ne'],
        Real.mul_rpow (x := Real.sqrt (N : ℝ) * β) (by positivity) (by positivity)] at hm
      exact hm.trans_eq (by field_simp [(show (Real.sqrt (N : ℝ) * β) ^ ωr ≠ 0 by positivity)])
    have hfrac_le : Δ₀ * (ε / (Δ₀ + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_left hexp_le hΔ₀).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfrac_le (by positivity))
  filter_upwards [hev_exp,
    htend_ratio.eventually (Filter.eventually_ge_atTop (Real.exp 1)),
    htend_ratio.eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ (ϱr / p))),
    Filter.eventually_ge_atTop 1] with K hKexp hKe hK2 hK1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hβK : β < (K : ℝ) :=
    (one_lt_div hβ0).mp (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hKe)
  have hlog_ge1 : 1 ≤ Real.log ((K : ℝ) / β) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hKe
  have hrate := rr_exp_rate P hK1 (htraj K hβK) (hassm K hβK) hPL (hD_inner K hβK)
    hα_pos hα_le hβ0 hβK hp_pos
  dsimp only at hrate
  have hb1 := rr_exp_branch1_eq hN hK1 hθ hξbar_pos hβ0 hβK hp_pos
  have hb2 : ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ * (α ^ (1 / θ) * (β / (K : ℝ)) ^ (p / θ)) ≤
      (α ^ (1 / θ) * β ^ (p / θ) * (N : ℝ) ^ (ωr / 2 - 1 / (2 * θ))) *
        (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr := by
    rw [div_eq_mul_inv β (K : ℝ), Real.mul_rpow hβ0.le (inv_nonneg.mpr hKpos.le)]
    have hpow_K : ((K : ℝ))⁻¹ ^ (p / θ) ≤ (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωr :=
      (Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hKpos)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hK1))
        ((le_div_iff₀ hθ_pos).mpr (by linarith))).trans
        (Real.rpow_le_rpow (by positivity)
          (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hlog_ge1 hKpos.le) hω_pos.le)
    have hN_id : ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ =
        (N : ℝ) ^ (ωr / 2 - 1 / (2 * θ)) * (Real.sqrt (N : ℝ)) ^ (-ωr) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos,
        ← Real.rpow_neg hNpos.le]; congr 1; ring
    calc ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ * (α ^ (1 / θ) * (β ^ (p / θ) * ((K : ℝ))⁻¹ ^ (p / θ)))
        ≤ ((N : ℝ) ^ (1 / (2 * θ)))⁻¹ *
            (α ^ (1 / θ) * (β ^ (p / θ) * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωr)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_K (by positivity)) (by positivity)) (by positivity)
      _ = _ := by rw [hN_id, rr_log_div_sqrt_rpow hN hK1 hβ0 hβK]; ring
  have hlead_bound : (4 * ζbar / (N : ℝ) ^ (1 / (2 * θ))) *
      max (((2 * p * Real.log ((K : ℝ) / β) * (N : ℝ) ^ (1 - 1 / (2 * θ))) /
          (θ * ξbar * (K : ℝ))) ^ ωr)
        (α ^ (1 / θ) * (β / (K : ℝ)) ^ (p / θ)) ≤
      C_lead * (Real.log ((K : ℝ) / β) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr := by
    rw [div_eq_mul_inv (4 * ζbar), mul_assoc (4 * ζbar),
      mul_max_of_nonneg _ _ (inv_nonneg.mpr (Real.rpow_nonneg hNpos.le _))]
    dsimp [C_lead]; rw [mul_assoc (4 * ζbar) _ (_ ^ ωr)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_four hζbar_nn)
    rw [max_le_iff, hb1]
    exact ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity),
      hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hβK_pow_half : (β / (K : ℝ)) ^ (p / ϱr) ≤ 1 / 2 := by
    have hp1 := Real.rpow_le_rpow (by positivity) hK2 (div_nonneg hp_pos.le hϱ_pos.le)
    rw [← Real.rpow_mul zero_le_two,
      show (ϱr / p) * (p / ϱr) = 1 by field_simp [hp_pos.ne', hϱ_pos.ne'], Real.rpow_one,
      show ((K : ℝ) / β) ^ (p / ϱr) = ((β / (K : ℝ)) ^ (p / ϱr))⁻¹ by
        rw [← Real.inv_rpow (by positivity), inv_div]] at hp1
    have hpos_b : 0 < (β / (K : ℝ)) ^ (p / ϱr) := Real.rpow_pos_of_pos (div_pos hβ0 hKpos) _
    have hm := mul_le_mul_of_nonneg_left hp1 hpos_b.le
    rw [mul_inv_cancel₀ hpos_b.ne'] at hm; linarith
  have hexp_le_c0 : Real.exp
      (-(ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
        ((1 - (β / (K : ℝ)) ^ (p / ϱr)) * (K : ℝ) / Real.log ((K : ℝ) / β))) ≤
      Real.exp (-c0 * (((K : ℝ) / β) / Real.log ((K : ℝ) / β))) := by
    rw [Real.exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ 1 - (β / (K : ℝ)) ^ (p / ϱr) by linarith)
      (show 0 ≤ (ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
        ((K : ℝ) / Real.log ((K : ℝ) / β)) by positivity)
    linarith [show (1 / 2 : ℝ) * ((ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
        ((K : ℝ) / Real.log ((K : ℝ) / β))) =
      c0 * (((K : ℝ) / β) / Real.log ((K : ℝ) / β)) by dsimp [c0]; field_simp [hβ0.ne'],
      show (1 - (β / (K : ℝ)) ^ (p / ϱr)) *
        ((ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
          ((K : ℝ) / Real.log ((K : ℝ) / β))) =
        (ϱr * ξbar * α ^ (1 / ϱr) / (p * (N : ℝ) ^ (1 - 1 / (2 * θ)))) *
          ((1 - (β / (K : ℝ)) ^ (p / ϱr)) * (K : ℝ) / Real.log ((K : ℝ) / β)) by ring]
  linarith [(mul_le_mul (hinit K hβK) hexp_le_c0 (Real.exp_nonneg _) hΔ₀).trans hKexp]

/-! ### Random Reshuffling Convergence under Cosine Step Sizes -/

private lemma cos_recursion_rate_tight {y : ℕ → ℝ} {c d ν q α p : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hν : 0 < ν) (hq : 0 < q)
    (hr_ge1 : 1 ≤ 2 * p * q) (hα0 : 0 < α) (hα_le : α ≤ c ^ (-1 / ν)) (hy0 : 0 ≤ y 0)
    (hrec : ∀ k < K,
      y (k + 1) ≤ (1 - c * (cosStep K α p k) ^ ν) * y k +
        d * (cosStep K α p k) ^ (ν + q)) :
    let D := max (1 : ℝ) (2 * p * q * Real.pi ^ 2)
    y K ≤
      (d / c) * max (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
          (2 * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) +
        y 0 * Real.exp (-(c * α ^ ν / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) * (K : ℝ)) := by
  intro D
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hca_le : c * α ^ ν ≤ 1 := by
    have hp1 := Real.rpow_le_rpow hα0.le hα_le hν.le
    rw [← Real.rpow_mul hc.le, show (-1 : ℝ) / ν * ν = -1 by field_simp [hν.ne'],
      Real.rpow_neg_one] at hp1
    exact (mul_le_mul_of_nonneg_left hp1 hc.le).trans_eq (mul_inv_cancel₀ hc.ne')
  let w : ℕ → ℝ := fun k ↦ (1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2
  have hw_nn (k : ℕ) : 0 ≤ w k := by
    dsimp [w]; linarith [Real.neg_one_le_cos ((k : ℝ) * Real.pi / (K : ℝ))]
  have hw_le1 (k : ℕ) : w k ≤ 1 := by
    dsimp [w]; linarith [Real.cos_le_one ((k : ℝ) * Real.pi / (K : ℝ))]
  have hw_pos {k : ℕ} (hk : k < K) : 0 < w k := by
    have hk_sub : 0 < 1 - (k : ℝ) / (K : ℝ) :=
      sub_pos.mpr ((div_lt_one hKpos).mpr (Nat.cast_lt.mpr hk))
    dsimp [w]; nlinarith [(tech_one_add_cos_bounds hK hk.le).1, sq_pos_of_pos hk_sub]
  have hw0 : w 0 = 1 := by dsimp [w]; simp
  have hw_anti {i j : ℕ} (hij : i ≤ j) (hjK : j ≤ K) : w j ≤ w i := by
    dsimp [w]
    have h1 : (i : ℝ) * Real.pi / (K : ℝ) ≤ (j : ℝ) * Real.pi / (K : ℝ) := by gcongr
    have h2 : (j : ℝ) * Real.pi / (K : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hKpos]; nlinarith [Nat.cast_le (α := ℝ).mpr hjK, Real.pi_pos]
    linarith [Real.strictAntiOn_cos.antitoneOn ⟨by positivity, h1.trans h2⟩ ⟨by positivity, h2⟩ h1]
  let b : ℕ → ℝ := fun k ↦ (w k) ^ (p * q)
  let s : ℝ → ℝ := fun x ↦ (c * α ^ ν)⁻¹ * x ^ (-(ν / q))
  let t : ℝ → ℝ := fun x ↦ (d * α ^ (ν + q))⁻¹ * x ^ (-(1 + ν / q))
  let r : ℝ → ℝ := fun x ↦ (d * α ^ q / c) * x
  let I : Set ℝ := Set.Ioc 0 1
  have hb_nn (k : ℕ) : 0 ≤ b k := Real.rpow_nonneg (hw_nn k) _
  have hb_pos {k : ℕ} (hk : k < K) : 0 < b k := Real.rpow_pos_of_pos (hw_pos hk) _
  have hb_le1 (k : ℕ) : b k ≤ 1 := Real.rpow_le_one (hw_nn k) (hw_le1 k) (by positivity)
  have hb_mem {k : ℕ} (hk : k < K) : b k ∈ I := ⟨hb_pos hk, hb_le1 k⟩
  have hb0 : b 0 = 1 := by dsimp [b]; rw [hw0, Real.one_rpow]
  have hs_inv {k : ℕ} (hk : k < K) : 1 / s (b k) = c * (cosStep K α p k) ^ ν := by
    rw [cosStep_def, Real.mul_rpow hα0.le (Real.rpow_nonneg (hw_nn k) p)]; dsimp [s, b]
    rw [one_div, mul_inv_rev, inv_inv, ← Real.rpow_mul (hw_nn k), ← Real.rpow_neg (hw_nn k),
      ← Real.rpow_mul (hw_nn k), show -(p * q * -(ν / q)) = p * ν by field_simp [hq.ne']]; ring
  have ht_inv {k : ℕ} (hk : k < K) : 1 / t (b k) = d * (cosStep K α p k) ^ (ν + q) := by
    rw [cosStep_def, Real.mul_rpow hα0.le (Real.rpow_nonneg (hw_nn k) p)]; dsimp [t, b]
    rw [one_div, mul_inv_rev, inv_inv, ← Real.rpow_mul (hw_nn k), ← Real.rpow_neg (hw_nn k),
      ← Real.rpow_mul (hw_nn k),
      show -(p * q * -(1 + ν / q)) = p * (ν + q) by field_simp [hq.ne']; ring]; ring
  have hr_eq : ∀ x ∈ I, s x / t x = r x := fun x hx ↦ by
    dsimp [s, t, r]
    have hxpow : x ^ (-(ν / q)) / x ^ (-(1 + ν / q)) = x := by
      rw [← Real.rpow_sub hx.1, show -(ν / q) - -(1 + ν / q) = 1 by ring, Real.rpow_one]
    rw [show (c * α ^ ν)⁻¹ * x ^ (-(ν / q)) / ((d * α ^ (ν + q))⁻¹ * x ^ (-(1 + ν / q))) =
        (d / c) * (α ^ (ν + q) * (α ^ ν)⁻¹) * (x ^ (-(ν / q)) / x ^ (-(1 + ν / q))) by field_simp,
      Real.rpow_add hα0, mul_right_comm (α ^ ν) (α ^ q) (α ^ ν)⁻¹,
      mul_inv_cancel₀ (by positivity), one_mul, hxpow]; ring
  have hs_ge1 : ∀ x ∈ I, 1 ≤ s x := fun x hx ↦ by
    dsimp [s]
    have h2 : 1 ≤ x ^ (-(ν / q)) := by
      rw [Real.rpow_neg hx.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hx.1 _)]
      exact Real.rpow_le_one hx.1.le hx.2 (by positivity)
    nlinarith [(one_le_inv₀ (by positivity)).mpr hca_le]
  have ht_pos : ∀ x ∈ I, 0 < t x := fun x hx ↦
    mul_pos (by positivity) (Real.rpow_pos_of_pos hx.1 _)
  have hprod_le : ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) ≤
      Real.exp (-(c * α ^ ν / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) * (K : ℝ)) := by
    have hp_prod := tech_prod_one_add_le_exp_sum (Finset.range K) (x := fun k ↦ -(1 / s (b k)))
      fun k hk ↦ by
        have hs1 := hs_ge1 (b k) (hb_mem (Finset.mem_range.mp hk))
        linarith [(div_le_one (by linarith : 0 < s (b k))).mpr hs1]
    simp only [← sub_eq_add_neg] at hp_prod
    refine hp_prod.trans (Real.exp_le_exp.mpr ?_)
    rw [show ∑ k ∈ Finset.range K, -(1 / s (b k)) =
        -(c * α ^ ν) * ∑ k ∈ Finset.range K, (w k) ^ (p * ν) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hs_inv (Finset.mem_range.mp hk), cosStep_def,
        Real.mul_rpow hα0.le (Real.rpow_nonneg (hw_nn k) p), ← Real.rpow_mul (hw_nn k)]; ring]
    have hm := mul_le_mul_of_nonneg_left
      (tech_sum_half_one_add_cos_rpow_ge hK (mul_pos hp hν)) (show 0 ≤ c * α ^ ν by positivity)
    linarith [show c * α ^ ν * ((K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) =
      (c * α ^ ν / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) * (K : ℝ) by ring]
  have hyK_raw : y K ≤
      (d / c) * max (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
          (2 * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) +
        y 0 * ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) := by
    by_cases hsmall : (K : ℝ) ≤ (2 * D) / (c * α ^ ν)
    · have hinv_t0 : 1 / t (b 0) ≤ r (b 0) := by
        rw [← hr_eq (b 0) (hb_mem hK), one_div, ← one_mul (t (b 0))⁻¹, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hs_ge1 (b 0) (hb_mem hK)) (ht_pos (b 0) (hb_mem hK)).le
      have hbase : y 1 ≤ r (b 0) + y 0 * ∏ i ∈ Finset.range 1, (1 - 1 / s (b i)) := by
        have hr0 := hrec 0 hK
        rw [Finset.prod_range_one]; rw [← hs_inv hK, ← ht_inv hK] at hr0; linarith
      have hext := extension_lemma_range (a := y) (b := b) (s := s) (t := t) (K := K) (Kbar := 0)
        (B := r (b 0)) (C := y 0) hK
        (fun k hk ↦ by rw [hs_inv hk, ht_inv hk]; exact hrec k hk)
        (fun k hk ↦ hs_ge1 (b k) (hb_mem hk)) (fun k hk ↦ ht_pos (b k) (hb_mem hk))
        (fun k _ hk ↦ by
          rw [hr_eq (b k) (hb_mem hk)]; dsimp [r]; rw [hb0]
          exact mul_le_mul_of_nonneg_left (hb_le1 k) (by positivity)) hbase
      have hα_nu : α ^ ν ≤ (2 * D) / (c * (K : ℝ)) := by
        rw [le_div_iff₀ (by positivity)] at hsmall ⊢
        linarith [show (K : ℝ) * (c * α ^ ν) = α ^ ν * (c * (K : ℝ)) by ring]
      have hα_q : α ^ q ≤ ((2 * D) / (c * (K : ℝ))) ^ (q / ν) := by
        have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hα0.le ν) hα_nu (div_nonneg hq.le hν.le)
        rwa [← Real.rpow_mul hα0.le, mul_div_cancel₀ _ hν.ne'] at hp1
      have hr0_le : r (b 0) ≤ (d / c) * max (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
          (2 * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) := by
        dsimp [r]; rw [hb0, mul_one, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left (hα_q.trans (le_max_left _ _)) (by positivity)
      linarith
    · push Not at hsmall; classical
      let θv : ℝ := (2 * D) / (c * α ^ ν * (K : ℝ))
      have hθv_pos : 0 < θv := by dsimp [θv]; positivity
      have hθv_lt1 : θv < 1 := by
        dsimp [θv]; rw [div_lt_one (by positivity)]
        linarith [(div_lt_iff₀ (by positivity : 0 < c * α ^ ν)).mp hsmall,
          show (K : ℝ) * (c * α ^ ν) = c * α ^ ν * (K : ℝ) by ring]
      let thr : ℝ := θv ^ (2 / (2 * p * ν + 1))
      let S : Finset ℕ := (Finset.range K).filter (fun k ↦ thr ≤ w k)
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK, by
        rw [hw0]; exact Real.rpow_le_one hθv_pos.le hθv_lt1.le (by positivity)⟩
      have hKm1_notMem : K - 1 ∉ S := fun hmem ↦ by
        have hD_pi : Real.pi ^ 2 ≤ D :=
          (le_mul_of_one_le_left (sq_nonneg _) hr_ge1).trans (le_max_right _ _)
        have hθv_ge : 2 * Real.pi ^ 2 / (K : ℝ) ≤ θv := by
          dsimp [θv]; rw [div_le_div_iff₀ hKpos (by positivity)]
          nlinarith [mul_le_of_le_one_left hKpos.le hca_le]
        have hpi_lt : Real.pi / (2 * (K : ℝ)) < θv :=
          (show Real.pi / (2 * (K : ℝ)) < 2 * Real.pi ^ 2 / (K : ℝ) by
            rw [div_mul_eq_div_div]
            exact div_lt_div_of_pos_right (by nlinarith [Real.two_le_pi]) hKpos).trans_le hθv_ge
        have hup := (tech_one_add_cos_bounds hK (Nat.sub_le K 1)).2
        rw [show 1 - ((K - 1 : ℕ) : ℝ) / (K : ℝ) = 1 / (K : ℝ) by
          rw [Nat.cast_sub hK, Nat.cast_one]; field_simp [hKpos.ne']; ring] at hup
        have hw_ub : w (K - 1) ≤ (Real.pi / (2 * (K : ℝ))) ^ 2 := by
          dsimp [w]; linarith [show (Real.pi ^ 2 / 2) * (1 / (K : ℝ)) ^ 2 / 2 =
            (Real.pi / (2 * (K : ℝ))) ^ 2 by ring]
        have hpow_ge : θv ^ 2 ≤ thr := by
          rw [← Real.rpow_two]; refine Real.rpow_le_rpow_of_exponent_ge hθv_pos hθv_lt1.le ?_
          rw [div_le_iff₀ (by positivity)]; linarith [mul_pos hp hν]
        linarith [(Finset.mem_filter.mp hmem).2,
          pow_lt_pow_left₀ hpi_lt (by positivity) two_ne_zero]
      let Kbar : ℕ := S.max' ⟨0, h0S⟩
      have hKbar_mem : Kbar ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hKbar_lt_K : Kbar < K := Finset.mem_range.mp (Finset.mem_filter.mp hKbar_mem).1
      have hKbar_ne : Kbar ≠ K - 1 := fun heq ↦ hKm1_notMem (heq ▸ hKbar_mem)
      have hKbar1_lt_K : Kbar + 1 < K := by omega
      have hw_Kbar : thr ≤ w Kbar := (Finset.mem_filter.mp hKbar_mem).2
      have hw_Kbar1 : w (Kbar + 1) < thr := by
        by_contra hge; push Not at hge
        have := Finset.le_max' S (Kbar + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hKbar1_lt_K, hge⟩); omega
      have hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x) :=
        ((convexOn_id (convex_Ioc 0 1)).smul (show 0 ≤ d * α ^ q / c by positivity)).congr
          fun x hx ↦ (hr_eq x hx).symm
      have hr_deriv : ∀ x ∈ I, HasDerivWithinAt (fun z ↦ s z / t z) (d * α ^ q / c) I x :=
        fun x hx ↦ ((hasDerivAt_id x).const_mul (d * α ^ q / c) |>.congr_deriv
          (mul_one _)).hasDerivWithinAt.congr (fun z hz ↦ hr_eq z hz) (hr_eq x hx)
      have hcond : ∀ k < Kbar + 1,
          -1 + 1 / (2 : ℝ) ≤ (b (k + 1) - b k) * ((d * α ^ q / c) * t (b k)) := by
        intro k hk
        have hkK : k < K := by omega
        have hwk_pos := hw_pos hkK; have hbk_pos := hb_pos hkK
        have htk_pos := ht_pos (b k) (hb_mem hkK)
        have hthr_wk : thr ≤ w k := hw_Kbar.trans (hw_anti (Nat.lt_succ_iff.mp hk) hKbar_lt_K.le)
        have hrt_eq : (d * α ^ q / c) * t (b k) = s (b k) / b k := by
          have hrk := hr_eq (b k) (hb_mem hkK); dsimp [r] at hrk
          field_simp [hbk_pos.ne', htk_pos.ne'] at hrk ⊢; linarith
        have htight := cos_step_tight_ratio_ge (r := 2 * p * q) hK hkK hr_ge1
        rw [← Nat.cast_add_one] at htight
        change 1 - (w (k + 1) / w k) ^ ((2 * p * q) / 2) ≤
          (D / (K : ℝ)) * (w k) ^ (-(1 / 2 : ℝ)) at htight
        rw [show (w (k + 1) / w k) ^ ((2 * p * q) / 2) = b (k + 1) / b k by
          dsimp [b]; rw [← Real.div_rpow (hw_nn (k + 1)) hwk_pos.le (p * q)]; congr 1; ring]
          at htight
        have hm1 := mul_le_mul_of_nonneg_right htight
          (show 0 ≤ s (b k) by linarith [hs_ge1 (b k) (hb_mem hkK)])
        have hrhs_eq : (D / (K : ℝ)) * (w k) ^ (-(1 / 2 : ℝ)) * s (b k) =
            (θv / 2) * (w k) ^ (-(p * ν + 1 / 2)) := by
          dsimp [s, b, θv]
          rw [← Real.rpow_mul (hw_nn k), show p * q * -(ν / q) = -(p * ν) by field_simp [hq.ne'],
            show D / (K : ℝ) * (w k) ^ (-(1 / 2 : ℝ)) * ((c * α ^ ν)⁻¹ * (w k) ^ (-(p * ν))) =
              (2 * D / (c * α ^ ν * (K : ℝ)) / 2) *
                ((w k) ^ (-(1 / 2 : ℝ)) * (w k) ^ (-(p * ν))) by
              field_simp [(show c * α ^ ν ≠ 0 by positivity), hKpos.ne'],
            ← Real.rpow_add hwk_pos, show -(1 / 2 : ℝ) + -(p * ν) = -(p * ν + 1 / 2) by ring]
        have hw_pow_le : (w k) ^ (-(p * ν + 1 / 2)) ≤ θv⁻¹ := by
          have hp1 := Real.rpow_le_rpow_of_nonpos (by dsimp [thr]; positivity) hthr_wk
            (by linarith [mul_pos hp hν] : -(p * ν + 1 / 2) ≤ 0)
          dsimp [thr] at hp1
          rwa [← Real.rpow_mul hθv_pos.le,
            show (2 / (2 * p * ν + 1)) * -(p * ν + 1 / 2) = -1 by
              field_simp [(show 0 < 2 * p * ν + 1 by positivity).ne'],
            Real.rpow_neg_one] at hp1
        have hub : (1 - b (k + 1) / b k) * s (b k) ≤ 1 / 2 :=
          (hrhs_eq ▸ hm1).trans
            ((mul_le_mul_of_nonneg_left hw_pow_le (by positivity)).trans_eq
              (by field_simp [hθv_pos.ne']))
        linarith [show (b (k + 1) - b k) * ((d * α ^ q / c) * t (b k)) =
          -((1 - b (k + 1) / b k) * s (b k)) by rw [hrt_eq]; field_simp [hbk_pos.ne']; ring]
      have hgc := generalized_chung_deriv (a := y) (b := b) (s := s) (t := t)
        (r' := fun _ ↦ d * α ^ q / c) (I := I) (K := Kbar + 1) (lam := fun _ ↦ 2)
        (fun k hk ↦ by
          have hkK : k < K := by omega
          rw [hs_inv hkK, ht_inv hkK]; exact hrec k hkK)
        (fun k _ ↦ hb_mem (by omega)) hs_ge1 ht_pos hr_conv hr_deriv
        (fun _ _ ↦ by norm_num) monotoneOn_const hcond Kbar (Nat.lt_succ_self Kbar)
      have hy_Kbar1 : y (Kbar + 1) ≤
          2 * r (b (Kbar + 1)) + y 0 * ∏ i ∈ Finset.range (Kbar + 1), (1 - 1 / s (b i)) := by
        rw [hr_eq (b (Kbar + 1)) (hb_mem hKbar1_lt_K), hr_eq (b 0) (hb_mem hK)] at hgc
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (Kbar + 1), (1 - 1 / s (b i)) :=
          Finset.prod_nonneg fun i hi ↦ by
            have h1 := hs_ge1 (b i) (hb_mem (by have := Finset.mem_range.mp hi; omega))
            linarith [(div_le_one (by linarith : 0 < s (b i))).mpr h1]
        nlinarith [mul_nonneg (show 0 ≤ d * α ^ q / c by positivity) (hb_nn 0)]
      have hyK_ext := extension_lemma_range (a := y) (b := b) (s := s) (t := t)
        (K := K) (Kbar := Kbar) hKbar_lt_K
        (fun k hk ↦ by rw [hs_inv hk, ht_inv hk]; exact hrec k hk)
        (fun k hk ↦ hs_ge1 (b k) (hb_mem hk)) (fun k hk ↦ ht_pos (b k) (hb_mem hk))
        (fun k hk1 hkK ↦ by
          rw [hr_eq (b k) (hb_mem hkK)]; dsimp [r, b]
          have hwk_le := Real.rpow_le_rpow (hw_nn k) (hw_anti hk1 hkK.le)
            (by positivity : 0 ≤ p * q)
          nlinarith [mul_le_mul_of_nonneg_left hwk_le (show 0 ≤ d * α ^ q / c by positivity),
            mul_nonneg (show 0 ≤ d * α ^ q / c by positivity) (hb_nn (Kbar + 1))])
        hy_Kbar1
      have hb_Kbar1_le : b (Kbar + 1) ≤ θv ^ ((2 * p * q) / (2 * p * ν + 1)) := by
        dsimp [b, thr] at hw_Kbar1 ⊢
        refine (Real.rpow_le_rpow (hw_nn (Kbar + 1)) hw_Kbar1.le (by positivity)).trans_eq ?_
        rw [← Real.rpow_mul hθv_pos.le]; congr 1; ring
      have hα_θv : α ^ q * θv ^ ((2 * p * q) / (2 * p * ν + 1)) =
          α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1)) := by
        rw [show θv = (α ^ ν)⁻¹ * ((2 * D) / (c * (K : ℝ))) by dsimp [θv]; field_simp,
          Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hα0.le ν)) (by positivity),
          Real.inv_rpow (Real.rpow_nonneg hα0.le ν), ← Real.rpow_mul hα0.le,
          ← Real.rpow_neg hα0.le, ← mul_assoc, ← Real.rpow_add hα0]
        congr 2; field_simp [(show (2 * p * ν + 1) ≠ 0 by positivity)]; ring
      have hr_max : 2 * r (b (Kbar + 1)) ≤
          (d / c) * max (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
            (2 * α ^ (q / (2 * p * ν + 1)) *
              ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) := by
        refine (?_ : 2 * r (b (Kbar + 1)) ≤ (d / c) * (2 * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1)))).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
        dsimp [r]; rw [show 2 * (d * α ^ q / c * b (Kbar + 1)) =
          (d / c) * (2 * (α ^ q * b (Kbar + 1))) by ring, mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hb_Kbar1_le (by positivity)).trans_eq hα_θv) zero_le_two)
          (by positivity)
      linarith
  linarith [mul_le_mul_of_nonneg_left hprod_le hy0]

private lemma rr_cos_scale_eq {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {L θ μ σ α p Dr C : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hμ : 0 < μ) (hα_pos : 0 < α) (hp : 0 < p)
    (hDr_pos : 0 < Dr) :
    2 * rrZeta N θ L μ σ *
        max (((2 * Dr) / (rrXi N θ L μ σ * (K : ℝ))) ^ (rrOmega θ))
          (2 * C * α ^ (rrOmega θ / (2 * p + rrVarro θ)) *
            ((2 * Dr) / (rrXi N θ L μ σ * (K : ℝ))) ^
              ((2 * p * rrOmega θ) / (2 * p + rrVarro θ))) =
      2 * rrZetaBar θ L μ σ *
        max (((2 * Dr) / (rrXiBar θ L μ σ * Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ))
          (2 * C * (α / Real.sqrt (N : ℝ)) ^ (rrOmega θ / (2 * p + rrVarro θ)) *
            ((2 * Dr) / (rrXiBar θ L μ σ * Real.sqrt (N : ℝ) * (K : ℝ))) ^
              ((2 * p * rrOmega θ) / (2 * p + rrVarro θ))) ∧
      rrXi N θ L μ σ * α ^ (1 / rrVarro θ) =
        rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) * (N : ℝ) ^ (1 / (2 * θ) - 1) := by
  let ϱr := rrVarro θ; let ωr := rrOmega θ; let ξbar := rrXiBar θ L μ σ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨hϱ_pos, hω_pos, _, hξbar_pos⟩ := rr_params_pos_aux (L := L) (σ := σ) hN hθ hμ
  have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
  have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hθ.1]
  have h3θ_ne : 3 * θ - 1 ≠ 0 := by linarith [hθ.1]
  have hden_ne : 2 * p + ϱr ≠ 0 := by positivity
  have hxi_div : (2 * Dr) / (rrXi N θ L μ σ * (K : ℝ)) =
      ((2 * Dr) / (ξbar * (K : ℝ))) * (N : ℝ) ^ (1 - 1 / (2 * θ)) := by
    dsimp [ξbar]; rw [rrXi_def]
    field_simp [hξbar_pos.ne', hKpos.ne', (Real.rpow_pos_of_pos hNpos (1 - 1 / (2 * θ))).ne']
  have hsqrt_div (x e : ℝ) (hx : 0 ≤ x) :
      (x / Real.sqrt (N : ℝ)) ^ e = x ^ e * (N : ℝ) ^ (-(e / 2)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hx (inv_nonneg.mpr hsqrtN_pos.le),
      Real.inv_rpow hsqrtN_pos.le, ← Real.rpow_neg hsqrtN_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hNpos.le]; congr 2; ring
  have hD_sqrt (e : ℝ) : ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ e =
      ((2 * Dr) / (ξbar * (K : ℝ))) ^ e * (N : ℝ) ^ (-(e / 2)) := by
    rw [show (2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ)) =
      ((2 * Dr) / (ξbar * (K : ℝ))) / Real.sqrt (N : ℝ) by
        field_simp [hsqrtN_pos.ne', hξbar_pos.ne', hKpos.ne'], hsqrt_div _ e (by positivity)]
  have hb1_eq : (N : ℝ) ^ (-1 / (2 * θ)) * (((2 * Dr) / (rrXi N θ L μ σ * (K : ℝ))) ^ ωr) =
      ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr := by
    rw [hxi_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hNpos.le,
      hD_sqrt, mul_left_comm ((N : ℝ) ^ (-1 / (2 * θ))), ← Real.rpow_add hNpos]
    congr 2; dsimp [ωr]; rw [rrOmega_def]
    apply mul_left_cancel₀ h2θ_ne; apply mul_left_cancel₀ h3θ_ne
    field_simp [h2θ_ne, h3θ_ne, hθ_ne]; ring
  have hb2_eq : (N : ℝ) ^ (-1 / (2 * θ)) * (2 * C * α ^ (ωr / (2 * p + ϱr)) *
        ((2 * Dr) / (rrXi N θ L μ σ * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr))) =
      2 * C * (α / Real.sqrt (N : ℝ)) ^ (ωr / (2 * p + ϱr)) *
        ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr)) := by
    rw [hxi_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hNpos.le,
      hsqrt_div α _ hα_pos.le, hD_sqrt]
    have hN_comb : (N : ℝ) ^ (-1 / (2 * θ)) *
        (N : ℝ) ^ ((1 - 1 / (2 * θ)) * ((2 * p * ωr) / (2 * p + ϱr))) =
        (N : ℝ) ^ (-((ωr / (2 * p + ϱr)) / 2)) *
          (N : ℝ) ^ (-(((2 * p * ωr) / (2 * p + ϱr)) / 2)) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1
      apply mul_left_cancel₀ hden_ne; field_simp [hden_ne]
      dsimp [ωr, ϱr]; rw [rrOmega_def, rrVarro_def]
      apply mul_left_cancel₀ h2θ_ne; apply mul_left_cancel₀ h3θ_ne
      field_simp [h2θ_ne, h3θ_ne, hθ_ne]; ring
    calc (N : ℝ) ^ (-1 / (2 * θ)) * (2 * C * α ^ (ωr / (2 * p + ϱr)) *
          (((2 * Dr) / (ξbar * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr)) *
            (N : ℝ) ^ ((1 - 1 / (2 * θ)) * ((2 * p * ωr) / (2 * p + ϱr)))))
        = 2 * C * α ^ (ωr / (2 * p + ϱr)) *
            ((2 * Dr) / (ξbar * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr)) *
            ((N : ℝ) ^ (-1 / (2 * θ)) *
              (N : ℝ) ^ ((1 - 1 / (2 * θ)) * ((2 * p * ωr) / (2 * p + ϱr)))) := by ring
      _ = _ := by rw [hN_comb]; ring
  refine ⟨?_, ?_⟩
  · rw [rrZeta_def, show 2 * ((N : ℝ) ^ (-1 / (2 * θ)) * rrZetaBar θ L μ σ) =
      (2 * rrZetaBar θ L μ σ) * (N : ℝ) ^ (-1 / (2 * θ)) by ring,
      mul_assoc (2 * rrZetaBar θ L μ σ), mul_max_of_nonneg _ _ (by positivity), hb1_eq, hb2_eq]
  · rw [rrXi_def, div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
      show -(1 - 1 / (2 * θ)) = 1 / (2 * θ) - 1 by ring]; ring

/-- Non-asymptotic convergence rate for Random Reshuffling with cosine step sizes
`cosStep K α p k = α * ((1 + cos(k * π / K)) / 2) ^ p` (`1 ≤ K`, `0 < p`, `0 < α ≤ rrAlphaBar`).
-/
theorem rr_cos_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 1 ≤ K)
    {L A σ θ μ α p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (cosStep K α p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (cosStep K α p k) σ₀ (x k ω) i ∈ D)
    (hα_pos : 0 < α) (hα_le : α ≤ rrAlphaBar N θ L A μ σ) (hp : 0 < p) :
    let ϱr := rrVarro θ; let ωr := rrOmega θ
    let ζbar := rrZetaBar θ L μ σ; let ξbar := rrXiBar θ L μ σ
    let Dr := max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      2 * ζbar * max (((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr)
          (2 * (Real.pi ^ 2 / 4) ^ (p / θ) *
            (α / Real.sqrt (N : ℝ)) ^ (ωr / (2 * p + ϱr)) *
            ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr))) +
        optGap P (TauCeti.finiteSumObj f) (x 0) * Real.exp
          (-(ξbar * α ^ (1 / ϱr) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
            (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) * (K : ℝ)) := by
  intro ϱr ωr ζbar ξbar Dr
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hbar_pos, _, hbar_rel⟩ :=
    rrAlphaBar_pos_and_relaxation (σ := σ) hN hPL.1 hassm.2.1 hassm.2.2.2.1 hPL.2.1
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hPL.1 hPL.2.1
  have hgen := pl_cos_recursion_rate
    (y := fun k ↦ optGap P (TauCeti.finiteSumObj f) (x k))
    hK hPL.1 (by norm_num : (1 : ℝ) < 3) (Real.rpow_pos_of_pos hNpos (-1 / (2 * θ)))
    (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by have := hassm.2.2.2.1; positivity) (half_pos hPL.2.1)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity) hbar_pos hbar_rel hα_pos hα_le hp
    (fun k _ ↦ optGap_nonneg P hPL.2.2.1 (x k))
    (rr_step_descent_rec P htraj hassm hPL hD_inner hα_le fun k hk ↦
      cosStep_pos_and_le hK hk hα_pos hp)
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hgen
  have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
  have hquot : ωr / ϱr = 1 / θ := by
    dsimp [ωr, ϱr]; rw [rrOmega_def, rrVarro_def]
    field_simp [hθ_ne, (show 3 * θ - 1 ≠ 0 by linarith [hPL.1.1])]
  rw [show max (1 : ℝ) (2 * p * (ωr / ϱr) * Real.pi ^ 2) = Dr by
      dsimp [Dr]; rw [hquot]; congr 1; field_simp [hθ_ne],
    show p * (ωr / ϱr) = p / θ by rw [hquot]; ring] at hgen
  obtain ⟨hzeta_max, hexp_xi⟩ := rr_cos_scale_eq (L := L) (σ := σ) (Dr := Dr)
    (C := (Real.pi ^ 2 / 4) ^ (p / θ)) hN hK hPL.1 hPL.2.1 hα_pos hp
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  rwa [hzeta_max, hexp_xi] at hgen

/-- Non-asymptotic convergence rate for Random Reshuffling with cosine step sizes featuring the
constant `(π ^ 2 / 4) ^ (1 / θ)` across all `0 < p` (`p ≤ 1` via `rr_cos_rate`, and `1 < p` via
`cos_step_tight_ratio_ge`). -/
theorem rr_cos_rate_printed {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 1 ≤ K)
    {L A σ θ μ α p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (cosStep K α p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (cosStep K α p k) σ₀ (x k ω) i ∈ D)
    (hα_pos : 0 < α) (hα_le : α ≤ rrAlphaBar N θ L A μ σ) (hp_pos : 0 < p) :
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      2 * rrZetaBar θ L μ σ *
          max (((2 * max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)) /
              (rrXiBar θ L μ σ * Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ))
            (2 * (Real.pi ^ 2 / 4) ^ (1 / θ) *
              (α / Real.sqrt (N : ℝ)) ^ (rrOmega θ / (2 * p + rrVarro θ)) *
              ((2 * max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)) /
                (rrXiBar θ L μ σ * Real.sqrt (N : ℝ) * (K : ℝ))) ^
                ((2 * p * rrOmega θ) / (2 * p + rrVarro θ))) +
        optGap P (TauCeti.finiteSumObj f) (x 0) * Real.exp
          (-(rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
            (2 : ℝ) ^ max (1 : ℝ) (p / rrVarro θ)) * (K : ℝ)) := by
  have hN : 1 ≤ N := hassm.1; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1; have hθ_pos : 0 < θ := by linarith [hθ.1]
  obtain ⟨hϱ_pos, hω_pos, hζbar_nn, hξbar_pos⟩ :=
    rr_params_pos_aux (L := L) (σ := σ) hN hθ hPL.2.1
  have hDr_pos : 0 < max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpi_ge : 1 ≤ Real.pi ^ 2 / 4 := by nlinarith [Real.two_le_pi]
  rcases le_or_gt p 1 with hp_le | hp_gt
  · have hrate := rr_cos_rate P hK htraj hassm hPL hD_inner hα_pos hα_le hp_pos
    dsimp only at hrate
    have hpow_le := Real.rpow_le_rpow_of_exponent_le hpi_ge
      (div_le_div_of_nonneg_right hp_le hθ_pos.le)
    refine hrate.trans (add_le_add (mul_le_mul_of_nonneg_left (max_le_max_left _ ?_)
      (mul_nonneg zero_le_two hζbar_nn)) le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le zero_le_two) (by positivity))
      (by positivity)
  · rcases eq_or_lt_of_le hζbar_nn with hζ_zero | hζbar_pos
    · have hrate := rr_cos_rate P hK htraj hassm hPL hD_inner hα_pos hα_le hp_pos
      dsimp only at hrate; rw [← hζ_zero, mul_zero, zero_mul, zero_add] at hrate ⊢; exact hrate
    · obtain ⟨hbar_pos, _, hbar_rel⟩ :=
        rrAlphaBar_pos_and_relaxation (σ := σ) hN hθ hassm.2.1 hassm.2.2.2.1 hPL.2.1
      have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hθ hPL.2.1
      let ν : ℝ := 1 / rrVarro θ; let q : ℝ := rrOmega θ / rrVarro θ
      have hν_pos : 0 < ν := one_div_pos.mpr hϱ_pos
      have hq_eq : q = 1 / θ := by
        dsimp [q]; rw [rrOmega_def, rrVarro_def]
        field_simp [hθ_pos.ne', (show 3 * θ - 1 ≠ 0 by linarith [hθ.1])]
      have hq_pos : 0 < q := hq_eq ▸ one_div_pos.mpr hθ_pos
      have hν_add_q : ν + q = 3 := by
        dsimp [ν]; rw [hq_eq, rrVarro_def]
        field_simp [hθ_pos.ne', (show 3 * θ - 1 ≠ 0 by linarith [hθ.1])]; ring
      have hxi_pos : 0 < rrXi N θ L μ σ := by rw [rrXi_def]; positivity
      have hzeta_pos : 0 < rrZeta N θ L μ σ := by rw [rrZeta_def]; positivity
      have hα_le_c : α ≤ (rrXi N θ L μ σ) ^ (-1 / ν) := by
        rw [show -1 / ν = -(rrVarro θ) by dsimp [ν]; field_simp [hϱ_pos.ne']]
        have hc1 : rrXi N θ L μ σ * (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) ≤ 1 := by
          rw [hmatch.1, hmatch.2.2.2]; exact hbar_rel.2
        have hpow : (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) ≤ (rrXi N θ L μ σ)⁻¹ := by
          have hm := mul_le_mul_of_nonneg_left hc1 (inv_nonneg.mpr hxi_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hxi_pos.ne', one_mul, mul_one] at hm
        have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hbar_pos.le _) hpow hϱ_pos.le
        rw [← Real.rpow_mul hbar_pos.le, one_div_mul_cancel hϱ_pos.ne', Real.rpow_one,
          Real.inv_rpow hxi_pos.le, ← Real.rpow_neg hxi_pos.le] at hp1
        exact hα_le.trans hp1
      have hrec_raw := rr_step_descent_rec P htraj hassm hPL hD_inner hα_le fun k hk ↦
        cosStep_pos_and_le hK hk hα_pos hp_pos
      have hlin_step : ∀ k < K, optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
          (1 - rrXi N θ L μ σ * (cosStep K α p k) ^ ν) *
              optGap P (TauCeti.finiteSumObj f) (x k) +
            (2 * rrZeta N θ L μ σ * rrXi N θ L μ σ) * (cosStep K α p k) ^ (ν + q) := by
        intro k hk
        have hbds := cosStep_pos_and_le hK hk hα_pos hp_pos
        have hl := pl_nonlinear_to_linear_step hθ (by norm_num : (1 : ℝ) < 3)
          (Real.rpow_pos_of_pos hNpos (-1 / (2 * θ)))
          (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by have := hassm.2.2.2.1; positivity)
          (half_pos hPL.2.1) (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity) hbar_rel
          hbds.1 (hbds.2.trans hα_le) (optGap_nonneg P hPL.2.2.1 (x k)) (hrec_raw k hk)
        rw [← hmatch.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hl; rwa [hν_add_q]
      have hcos := cos_recursion_rate_tight
        (y := fun k ↦ optGap P (TauCeti.finiteSumObj f) (x k))
        hK hp_pos hxi_pos (by positivity) hν_pos hq_pos
        (by rw [hq_eq]; nlinarith [(one_le_div hθ_pos).mpr hθ.2])
        hα_pos hα_le_c (optGap_nonneg P hPL.2.2.1 (x 0)) hlin_step
      dsimp only at hcos
      have hden_ne : 2 * p + rrVarro θ ≠ 0 := by positivity
      rw [show max (1 : ℝ) (2 * p * q * Real.pi ^ 2) = max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ) by
          rw [hq_eq]; congr 1; ring,
        show (2 * rrZeta N θ L μ σ * rrXi N θ L μ σ) / rrXi N θ L μ σ = 2 * rrZeta N θ L μ σ by
          field_simp [hxi_pos.ne'],
        show q / ν = rrOmega θ by dsimp [q, ν]; field_simp [hϱ_pos.ne'],
        show p * ν = p / rrVarro θ by dsimp [ν]; ring,
        show q / (2 * p * ν + 1) = rrOmega θ / (2 * p + rrVarro θ) by
          dsimp [q, ν]; field_simp [hϱ_pos.ne', hden_ne],
        show (2 * p * q) / (2 * p * ν + 1) = (2 * p * rrOmega θ) / (2 * p + rrVarro θ) by
          dsimp [q, ν]; field_simp [hϱ_pos.ne', hden_ne]] at hcos
      have hterm_le : 2 * α ^ (rrOmega θ / (2 * p + rrVarro θ)) *
            ((2 * max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)) /
              (rrXi N θ L μ σ * (K : ℝ))) ^ ((2 * p * rrOmega θ) / (2 * p + rrVarro θ)) ≤
          2 * (Real.pi ^ 2 / 4) ^ (1 / θ) * α ^ (rrOmega θ / (2 * p + rrVarro θ)) *
            ((2 * max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)) /
              (rrXi N θ L μ σ * (K : ℝ))) ^ ((2 * p * rrOmega θ) / (2 * p + rrVarro θ)) := by
        have hpos_rhs : 0 ≤ α ^ (rrOmega θ / (2 * p + rrVarro θ)) *
            ((2 * max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)) /
              (rrXi N θ L μ σ * (K : ℝ))) ^ ((2 * p * rrOmega θ) / (2 * p + rrVarro θ)) := by
          positivity
        nlinarith [Real.one_le_rpow hpi_ge (by positivity : 0 ≤ 1 / θ)]
      obtain ⟨hzeta_max, hexp_xi⟩ := rr_cos_scale_eq (L := L) (σ := σ)
        (Dr := max 1 (2 * p * Real.pi ^ 2 / θ)) (C := (Real.pi ^ 2 / 4) ^ (1 / θ))
        hN hK hθ hPL.2.1 hα_pos hp_pos hDr_pos
      have hstep := hcos.trans (add_le_add
        (mul_le_mul_of_nonneg_left (max_le_max_left _ hterm_le) (by positivity)) le_rfl)
      rwa [hzeta_max, hexp_xi] at hstep

/-- Untuned large-`K` rate `O(√N ^ (-ωr / (2 * p + ϱr)) * (√N * K) ^ (-2 * p * ωr / (2 * p + ϱr)))`
for Random Reshuffling with cosine step sizes when
`K ≥ N ^ (1 - 1 / (2 * θ)) * 2 ^ max(1, p / ϱr) * ωr * log(√N * K) / (ξbar * α ^ (1 / ϱr))`. -/
theorem rr_cos_asymptotic {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 2 ≤ K)
    {L A σ θ μ α p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (cosStep K α p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (cosStep K α p k) σ₀ (x k ω) i ∈ D)
    (hα_pos : 0 < α) (hα_le : α ≤ rrAlphaBar N θ L A μ σ) (hp : 0 < p)
    (hK_cond : (N : ℝ) ^ (1 - 1 / (2 * θ)) *
      ((2 : ℝ) ^ max (1 : ℝ) (p / rrVarro θ) * rrOmega θ *
        Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (rrXiBar θ L μ σ * α ^ (1 / rrVarro θ))) ≤ (K : ℝ)) :
    let ϱr := rrVarro θ; let ωr := rrOmega θ
    let ζbar := rrZetaBar θ L μ σ; let ξbar := rrXiBar θ L μ σ
    let Dr := max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)
    let C_untuned :=
      ((2 * ζbar * (2 * Dr / ξbar) ^ ωr + optGap P (TauCeti.finiteSumObj f) (x 0)) *
        ((2 : ℝ) ^ max (1 : ℝ) (p / ϱr) * ωr * Real.log 2 /
          (ξbar * α ^ (1 / ϱr))) ^ (-((ϱr * ωr) / (2 * p + ϱr)))) +
      2 * ζbar * (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * α ^ (ωr / (2 * p + ϱr)) *
        (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr)))
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      C_untuned * (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))) := by
  intro ϱr ωr ζbar ξbar Dr C_untuned
  have hK1 : 1 ≤ K := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hassm.1
  have hsqrtN_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hassm.1)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hNK_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) * (K : ℝ) :=
    (one_mul (2 : ℝ)).symm.trans_le
      (mul_le_mul hsqrtN_ge1 (by exact_mod_cast hK) zero_le_two (by positivity))
  have hNK_pos : 0 < Real.sqrt (N : ℝ) * (K : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNK_ge : Real.log 2 ≤ Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
    Real.log_le_log zero_lt_two hNK_ge2
  obtain ⟨(hϱ_pos : 0 < ϱr), (hω_pos : 0 < ωr), (hζbar_nn : 0 ≤ ζbar),
    (hξbar_pos : 0 < ξbar)⟩ := rr_params_pos_aux (L := L) (σ := σ) hassm.1 hPL.1 hPL.2.1
  have hDr_pos : 0 < Dr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrate := rr_cos_rate P hK1 htraj hassm hPL hD_inner hα_pos hα_le hp
  dsimp only at hrate
  let c_low : ℝ := (2 : ℝ) ^ max (1 : ℝ) (p / ϱr) * ωr * Real.log 2 / (ξbar * α ^ (1 / ϱr))
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have hK_ge_clow : (N : ℝ) ^ (1 - 1 / (2 * θ)) * c_low ≤ (K : ℝ) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogNK_ge (by positivity)) (by positivity))
      (by positivity)).trans hK_cond
  have hinvK_le : ((K : ℝ))⁻¹ ≤ c_low⁻¹ * (N : ℝ) ^ (-(1 - 1 / (2 * θ))) := by
    have hi := (inv_le_inv₀ hKpos (by positivity)).mpr hK_ge_clow
    rwa [mul_inv, mul_comm _ c_low⁻¹, ← Real.rpow_neg hNpos.le] at hi
  have hden_ne : 2 * p + ϱr ≠ 0 := by positivity
  have hN_scale : (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-ωr) ≤
      c_low ^ (-((ϱr * ωr) / (2 * p + ϱr))) * (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))) := by
    rw [show -ωr = -((ϱr * ωr) / (2 * p + ϱr)) + -((2 * p * ωr) / (2 * p + ϱr)) by
      field_simp [hden_ne]; ring, Real.rpow_add hNK_pos]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.mul_rpow hsqrtN_pos.le hKpos.le, Real.rpow_neg hKpos.le, ← Real.inv_rpow hKpos.le]
    have hpow_invK := Real.rpow_le_rpow (inv_nonneg.mpr hKpos.le) hinvK_le
      (by positivity : 0 ≤ (ϱr * ωr) / (2 * p + ϱr))
    rw [Real.mul_rpow (inv_nonneg.mpr hc_low_pos.le) (by positivity),
      Real.inv_rpow hc_low_pos.le, ← Real.rpow_neg hc_low_pos.le, ← Real.rpow_mul hNpos.le]
      at hpow_invK
    have hN_id : (Real.sqrt (N : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
        (N : ℝ) ^ (-(1 - 1 / (2 * θ)) * ((ϱr * ωr) / (2 * p + ϱr))) =
        (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_add hNpos]; congr 1
      have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
      have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hPL.1.1]
      have h3θ_ne : 3 * θ - 1 ≠ 0 := by linarith [hPL.1.1]
      have hrel : (1 / 2 + (1 - 1 / (2 * θ))) * ϱr = 1 / 2 := by
        dsimp [ϱr]; rw [rrVarro_def]
        apply mul_left_cancel₀ h2θ_ne; apply mul_left_cancel₀ h3θ_ne
        field_simp [h2θ_ne, h3θ_ne, hθ_ne]; ring
      calc (1 / 2 : ℝ) * -((ϱr * ωr) / (2 * p + ϱr)) +
            -(1 - 1 / (2 * θ)) * ((ϱr * ωr) / (2 * p + ϱr))
          = -(((1 / 2 + (1 - 1 / (2 * θ))) * ϱr) * (ωr / (2 * p + ϱr))) := by ring
        _ = (1 / 2 : ℝ) * -(ωr / (2 * p + ϱr)) := by rw [hrel]; ring
    calc (Real.sqrt (N : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
          ((K : ℝ))⁻¹ ^ ((ϱr * ωr) / (2 * p + ϱr))
        ≤ (Real.sqrt (N : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
            (c_low ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
              (N : ℝ) ^ (-(1 - 1 / (2 * θ)) * ((ϱr * ωr) / (2 * p + ϱr)))) :=
          mul_le_mul_of_nonneg_left hpow_invK (by positivity)
      _ = c_low ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
            ((Real.sqrt (N : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
              (N : ℝ) ^ (-(1 - 1 / (2 * θ)) * ((ϱr * ωr) / (2 * p + ϱr)))) := by ring
      _ = _ := by rw [hN_id]
  have hexp_le_NK : Real.exp
      (-(ξbar * α ^ (1 / ϱr) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
        (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) * (K : ℝ)) ≤
      (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-ωr) := by
    rw [Real.rpow_def_of_pos hNK_pos, Real.exp_le_exp,
      show (N : ℝ) ^ (1 / (2 * θ) - 1) = ((N : ℝ) ^ (1 - 1 / (2 * θ)))⁻¹ by
        rw [← Real.rpow_neg hNpos.le]; congr 1; ring]
    have hmul := mul_le_mul_of_nonneg_left hK_cond (show 0 ≤ (ξbar * α ^ (1 / ϱr)) /
      ((N : ℝ) ^ (1 - 1 / (2 * θ)) * (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) by positivity)
    have h1_ne : (N : ℝ) ^ (1 - 1 / (2 * θ)) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    have h2_ne : (2 : ℝ) ^ max (1 : ℝ) (p / ϱr) ≠ 0 := by positivity
    have h3_ne : ξbar * α ^ (1 / ϱr) ≠ 0 := by positivity
    linarith [show ((ξbar * α ^ (1 / ϱr)) /
          ((N : ℝ) ^ (1 - 1 / (2 * θ)) * (2 : ℝ) ^ max (1 : ℝ) (p / ϱr))) *
        ((N : ℝ) ^ (1 - 1 / (2 * θ)) *
          ((2 : ℝ) ^ max (1 : ℝ) (p / ϱr) * ωr * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
            (ξbar * α ^ (1 / ϱr)))) =
        ωr * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) by field_simp [h1_ne, h2_ne, h3_ne],
      show ((ξbar * α ^ (1 / ϱr)) /
          ((N : ℝ) ^ (1 - 1 / (2 * θ)) * (2 : ℝ) ^ max (1 : ℝ) (p / ϱr))) * (K : ℝ) =
        (ξbar * α ^ (1 / ϱr) * ((N : ℝ) ^ (1 - 1 / (2 * θ)))⁻¹ /
          (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) * (K : ℝ) by field_simp,
      show Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * -ωr =
        -(ωr * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) by ring]
  have hD_sp (e : ℝ) : ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ e =
      (2 * Dr / ξbar) ^ e * (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-e) := by
    rw [show (2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ)) =
        (2 * Dr / ξbar) * (Real.sqrt (N : ℝ) * (K : ℝ))⁻¹ by
      field_simp [hξbar_pos.ne', hsqrtN_pos.ne', hKpos.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hNK_pos.le),
      Real.inv_rpow hNK_pos.le, ← Real.rpow_neg hNK_pos.le]
  have hb1_le : ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr ≤
      ((2 * Dr / ξbar) ^ ωr * c_low ^ (-((ϱr * ωr) / (2 * p + ϱr)))) *
        (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))) := by
    rw [hD_sp]
    exact (mul_le_mul_of_nonneg_left hN_scale (by positivity)).trans_eq (by ring)
  have hb2_le : 2 * (Real.pi ^ 2 / 4) ^ (p / θ) *
      (α / Real.sqrt (N : ℝ)) ^ (ωr / (2 * p + ϱr)) *
      ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr)) =
      (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * α ^ (ωr / (2 * p + ϱr)) *
        (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))) := by
    rw [div_eq_mul_inv α, Real.mul_rpow hα_pos.le (inv_nonneg.mpr hsqrtN_pos.le),
      Real.inv_rpow hsqrtN_pos.le, ← Real.rpow_neg hsqrtN_pos.le, hD_sp]; ring
  have hmax_le : max (((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr)
      (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * (α / Real.sqrt (N : ℝ)) ^ (ωr / (2 * p + ϱr)) *
        ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr))) ≤
      ((2 * Dr / ξbar) ^ ωr * c_low ^ (-((ϱr * ωr) / (2 * p + ϱr))) +
        2 * (Real.pi ^ 2 / 4) ^ (p / θ) * α ^ (ωr / (2 * p + ϱr)) *
          (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))) := by
    rw [max_le_iff, hb2_le, add_mul, add_mul]
    exact ⟨hb1_le.trans (le_add_of_nonneg_right (by positivity)),
      le_add_of_nonneg_left (by positivity)⟩
  have hm1 := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ 2 * ζbar by positivity)
  have hm2 := mul_le_mul_of_nonneg_left (hexp_le_NK.trans hN_scale)
    (optGap_nonneg P hPL.2.2.1 (x 0))
  change optGap P (TauCeti.finiteSumObj f) (x K) ≤ _
  linarith [show C_untuned * (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
      (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))) =
    2 * ζbar * (((2 * Dr / ξbar) ^ ωr * c_low ^ (-((ϱr * ωr) / (2 * p + ϱr))) +
        2 * (Real.pi ^ 2 / 4) ^ (p / θ) * α ^ (ωr / (2 * p + ϱr)) *
          (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr)))) +
      optGap P (TauCeti.finiteSumObj f) (x 0) * (c_low ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ)) ^ (-(ωr / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr)))) by
    dsimp [C_untuned, c_low]; ring]

/-- Horizon-tuned convergence rate for Random Reshuffling with cosine step sizes
`α = ((β * log(√N * K) / K) * N ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)` (`2 ≤ K`,
`β ≥ 2 ^ max(1, p / ϱr) * ωr / ξbar`,
`β * log(√N * K) * N ^ (1 - 1 / (2 * θ)) / rrAlphaBar ^ (1 / ϱr) ≤ K`),
achieving the improved rate
`O(((log(√N * K)) ^ (ϱr / (2 * p + ϱr)) / (√N * K)) ^ ωr)`. -/
theorem rr_cos_tuned_asymptotic {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 2 ≤ K)
    {L A σ θ μ β p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF
      (cosStep K (((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
        (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)) p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF
        (cosStep K (((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
          (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)) p k)
        σ₀ (x k ω) i ∈ D)
    (hp : 0 < p)
    (hβ : (2 : ℝ) ^ max (1 : ℝ) (p / rrVarro θ) * rrOmega θ / rrXiBar θ L μ σ ≤ β)
    (hK_large : β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * (N : ℝ) ^ (1 - 1 / (2 * θ)) /
      (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) ≤ (K : ℝ)) :
    let ϱr := rrVarro θ; let ωr := rrOmega θ
    let ζbar := rrZetaBar θ L μ σ; let ξbar := rrXiBar θ L μ σ
    let Dr := max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ)
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      (2 * ζbar * max ((2 * Dr / ξbar) ^ ωr * (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))))
          (2 * (Real.pi ^ 2 / 4) ^ (p / θ) *
            β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
            (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) +
        optGap P (TauCeti.finiteSumObj f) (x 0) * (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr)))) *
        ((Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (ϱr / (2 * p + ϱr)) /
          (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr := by
  intro ϱr ωr ζbar ξbar Dr
  have hK1 : 1 ≤ K := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hassm.1
  have hsqrtN_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hassm.1)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hNK_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) * (K : ℝ) :=
    (one_mul (2 : ℝ)).symm.trans_le
      (mul_le_mul hsqrtN_ge1 (by exact_mod_cast hK) zero_le_two (by positivity))
  have hNK_pos : 0 < Real.sqrt (N : ℝ) * (K : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNK_ge : Real.log 2 ≤ Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
    Real.log_le_log zero_lt_two hNK_ge2
  have hlogNK_pos : 0 < Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
    lt_of_lt_of_le hlog2_pos hlogNK_ge
  obtain ⟨(hϱ_pos : 0 < ϱr), (hω_pos : 0 < ωr), (hζbar_nn : 0 ≤ ζbar),
    (hξbar_pos : 0 < ξbar)⟩ := rr_params_pos_aux (L := L) (σ := σ) hassm.1 hPL.1 hPL.2.1
  have hDr_pos : 0 < Dr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨hbar_pos, _, _⟩ :=
    rrAlphaBar_pos_and_relaxation (σ := σ) hassm.1 hPL.1 hassm.2.1 hassm.2.2.2.1 hPL.2.1
  let base : ℝ := (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
    (N : ℝ) ^ (1 - 1 / (2 * θ))
  let α : ℝ := base ^ ϱr
  have hbase_pos : 0 < base := by dsimp [base]; positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbase_pos _
  have hα_le : α ≤ rrAlphaBar N θ L A μ σ := by
    have hdiv_le : base ≤ (rrAlphaBar N θ L A μ σ) ^ (1 / ϱr) := by
      dsimp [base]; rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hbar_pos _)).mp hK_large
      linarith [show (K : ℝ) * (rrAlphaBar N θ L A μ σ) ^ (1 / ϱr) =
        (rrAlphaBar N θ L A μ σ) ^ (1 / ϱr) * (K : ℝ) by ring]
    have hp1 := Real.rpow_le_rpow hbase_pos.le hdiv_le hϱ_pos.le
    rwa [← Real.rpow_mul hbar_pos.le, one_div_mul_cancel hϱ_pos.ne', Real.rpow_one] at hp1
  have hrate := rr_cos_rate P hK1 htraj hassm hPL hD_inner hα_pos hα_le hp
  dsimp only at hrate
  let S : ℝ := ((Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (ϱr / (2 * p + ϱr)) /
    (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr
  have hS_eq : S = (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (ϱr * ωr / (2 * p + ϱr)) *
      (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-ωr) := by
    dsimp [S]
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hNK_pos.le),
      ← Real.rpow_mul hlogNK_pos.le,
      show (ϱr / (2 * p + ϱr)) * ωr = ϱr * ωr / (2 * p + ϱr) by ring,
      Real.inv_rpow hNK_pos.le, ← Real.rpow_neg hNK_pos.le]
  have hNK_neg_le : (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-ωr) ≤
      (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))) * S := by
    rw [hS_eq, ← mul_assoc]
    have h1 : 1 ≤ (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))) *
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (ϱr * ωr / (2 * p + ϱr)) := by
      rw [← show (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))) *
          (Real.log 2) ^ (ϱr * ωr / (2 * p + ϱr)) = 1 by
        rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlog2_pos.le hlogNK_ge (by positivity)) (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity)
  have hD_sp (e : ℝ) : ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ e =
      (2 * Dr / ξbar) ^ e * (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-e) := by
    rw [show (2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ)) =
        (2 * Dr / ξbar) * (Real.sqrt (N : ℝ) * (K : ℝ))⁻¹ by
      field_simp [hξbar_pos.ne', hsqrtN_pos.ne', hKpos.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hNK_pos.le),
      Real.inv_rpow hNK_pos.le, ← Real.rpow_neg hNK_pos.le]
  have hb1 : ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr ≤
      ((2 * Dr / ξbar) ^ ωr * (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr)))) * S := by
    rw [hD_sp, mul_assoc]; exact mul_le_mul_of_nonneg_left hNK_neg_le (by positivity)
  have hb2 : 2 * (Real.pi ^ 2 / 4) ^ (p / θ) * (α / Real.sqrt (N : ℝ)) ^ (ωr / (2 * p + ϱr)) *
      ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr)) =
      (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
        (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) * S := by
    have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
    have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hPL.1.1]
    have h3θ_ne : 3 * θ - 1 ≠ 0 := by linarith [hPL.1.1]
    have hN_exp : (1 - 1 / (2 * θ)) * ϱr - 1 / 2 = -(ϱr / 2) := by
      dsimp [ϱr]; rw [rrVarro_def]
      apply mul_left_cancel₀ h2θ_ne; apply mul_left_cancel₀ h3θ_ne
      field_simp [h2θ_ne, h3θ_ne, hθ_ne]; ring
    have hα_div_sqrtN : α / Real.sqrt (N : ℝ) =
        (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ϱr := by
      have hlhs : α / Real.sqrt (N : ℝ) =
          (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) ^ ϱr *
            (N : ℝ) ^ (-(ϱr / 2)) := by
        dsimp [α, base]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
          mul_div_assoc, Real.sqrt_eq_rpow (N : ℝ), ← Real.rpow_sub hNpos, hN_exp]
      have hrhs : (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
            (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ϱr =
          (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) ^ ϱr *
            (N : ℝ) ^ (-(ϱr / 2)) := by
        rw [show β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (Real.sqrt (N : ℝ) * (K : ℝ)) =
            (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ by
          field_simp [hsqrtN_pos.ne', hKpos.ne'],
          Real.mul_rpow (by positivity) (inv_nonneg.mpr hsqrtN_pos.le),
          Real.inv_rpow hsqrtN_pos.le, ← Real.rpow_neg hsqrtN_pos.le, Real.sqrt_eq_rpow (N : ℝ),
          ← Real.rpow_mul hNpos.le, show (1 / 2 : ℝ) * -ϱr = -(ϱr / 2) by ring]
      exact hlhs.trans hrhs.symm
    have hα_pow : (α / Real.sqrt (N : ℝ)) ^ (ωr / (2 * p + ϱr)) =
        β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
          (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((ϱr * ωr) / (2 * p + ϱr)) *
          (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr))) := by
      rw [hα_div_sqrtN, ← Real.rpow_mul (by positivity),
        show ϱr * (ωr / (2 * p + ϱr)) = (ϱr * ωr) / (2 * p + ϱr) by ring, div_eq_mul_inv (β * _),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hNK_pos.le),
        Real.mul_rpow hβ_pos.le hlogNK_pos.le, Real.inv_rpow hNK_pos.le,
        ← Real.rpow_neg hNK_pos.le]
    have hNK_comb : (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))) =
        (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-ωr) := by
      rw [← Real.rpow_add hNK_pos]; congr 1
      field_simp [(show 2 * p + ϱr ≠ 0 by positivity)]; ring
    rw [hα_pow, hD_sp, hS_eq]
    calc 2 * (Real.pi ^ 2 / 4) ^ (p / θ) *
          (β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
            (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((ϱr * ωr) / (2 * p + ϱr)) *
            (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr)))) *
          ((2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr)) *
            (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))))
        = (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
            (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) *
          ((Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (ϱr * ωr / (2 * p + ϱr)) *
            ((Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((ϱr * ωr) / (2 * p + ϱr))) *
              (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-((2 * p * ωr) / (2 * p + ϱr))))) := by ring
      _ = _ := by rw [hNK_comb]
  have hmax_le : max (((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr)
      (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * (α / Real.sqrt (N : ℝ)) ^ (ωr / (2 * p + ϱr)) *
        ((2 * Dr) / (ξbar * Real.sqrt (N : ℝ) * (K : ℝ))) ^ ((2 * p * ωr) / (2 * p + ϱr))) ≤
      max ((2 * Dr / ξbar) ^ ωr * (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))))
        (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
          (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) * S := by
    have hS_nn : 0 ≤ S := by dsimp [S]; positivity
    rw [max_le_iff, hb2]
    exact ⟨hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn),
      mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn⟩
  have hexp_eq : Real.exp
      (-(ξbar * α ^ (1 / ϱr) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
        (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) * (K : ℝ)) =
      (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-(β * ξbar / (2 : ℝ) ^ max (1 : ℝ) (p / ϱr))) := by
    rw [show α ^ (1 / ϱr) = base by
      dsimp [α]; rw [← Real.rpow_mul hbase_pos.le, mul_one_div_cancel hϱ_pos.ne', Real.rpow_one],
      Real.rpow_def_of_pos hNK_pos]; congr 1; dsimp [base]
    rw [show -(ξbar * (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ) *
          (N : ℝ) ^ (1 - 1 / (2 * θ))) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
          (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) * (K : ℝ) =
        -(ξbar * (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
          ((N : ℝ) ^ (1 - 1 / (2 * θ)) * (N : ℝ) ^ (1 / (2 * θ) - 1)) /
          (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) * (K : ℝ) by ring,
      ← Real.rpow_add hNpos, show 1 - 1 / (2 * θ) + (1 / (2 * θ) - 1) = 0 by ring,
      Real.rpow_zero, mul_one]; field_simp [hKpos.ne']
  have hβ_exp : ωr ≤ β * ξbar / (2 : ℝ) ^ max (1 : ℝ) (p / ϱr) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hξbar_pos).mp hβ,
      show ωr * (2 : ℝ) ^ max (1 : ℝ) (p / ϱr) = (2 : ℝ) ^ max (1 : ℝ) (p / ϱr) * ωr by ring]
  have hexp_le : Real.exp
      (-(ξbar * α ^ (1 / ϱr) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
        (2 : ℝ) ^ max (1 : ℝ) (p / ϱr)) * (K : ℝ)) ≤
      (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))) * S := by
    rw [hexp_eq]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hNK_neg_le
  have hm1 := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ 2 * ζbar by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hexp_le (optGap_nonneg P hPL.2.2.1 (x 0))
  change optGap P (TauCeti.finiteSumObj f) (x K) ≤ _ * S
  linarith [show (2 * ζbar * max ((2 * Dr / ξbar) ^ ωr * (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))))
      (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
        (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) +
      optGap P (TauCeti.finiteSumObj f) (x 0) *
        (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr)))) * S =
    2 * ζbar * (max ((2 * Dr / ξbar) ^ ωr * (Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))))
      (2 * (Real.pi ^ 2 / 4) ^ (p / θ) * β ^ ((ϱr * ωr) / (2 * p + ϱr)) *
        (2 * Dr / ξbar) ^ ((2 * p * ωr) / (2 * p + ϱr))) * S) +
      optGap P (TauCeti.finiteSumObj f) (x 0) *
        ((Real.log 2) ^ (-(ϱr * ωr / (2 * p + ϱr))) * S) by ring]

/-- Horizon-tuned convergence rate for Random Reshuffling with cosine step sizes in the
`\log(N K)` form, deduced from `rr_cos_tuned_asymptotic` via `Real.sqrt N ≤ N` for `1 ≤ N`. -/
theorem rr_cos_tuned_asymptotic_log_mul {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 2 ≤ K)
    {L A σ θ μ β p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF
      (cosStep K (((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
        (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)) p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF
        (cosStep K (((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
          (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)) p k)
        σ₀ (x k ω) i ∈ D)
    (hp : 0 < p)
    (hβ : (2 : ℝ) ^ max (1 : ℝ) (p / rrVarro θ) * rrOmega θ / rrXiBar θ L μ σ ≤ β)
    (hK_large : β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * (N : ℝ) ^ (1 - 1 / (2 * θ)) /
      (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) ≤ (K : ℝ)) :
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      (2 * rrZetaBar θ L μ σ *
          max ((2 * max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ) / rrXiBar θ L μ σ) ^ (rrOmega θ) *
              (Real.log 2) ^ (-(rrVarro θ * rrOmega θ / (2 * p + rrVarro θ))))
            (2 * (Real.pi ^ 2 / 4) ^ (p / θ) *
              β ^ ((rrVarro θ * rrOmega θ) / (2 * p + rrVarro θ)) *
              (2 * max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ) / rrXiBar θ L μ σ) ^
                ((2 * p * rrOmega θ) / (2 * p + rrVarro θ))) +
        optGap P (TauCeti.finiteSumObj f) (x 0) *
          (Real.log 2) ^ (-(rrVarro θ * rrOmega θ / (2 * p + rrVarro θ)))) *
        ((Real.log ((N : ℝ) * (K : ℝ))) ^ (rrVarro θ / (2 * p + rrVarro θ)) /
          (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
  have hbase := rr_cos_tuned_asymptotic P hK htraj hassm hPL hD_inner hp hβ hK_large
  dsimp only at hbase
  obtain ⟨hϱ_pos, hω_pos, hζbar_nn, hξbar_pos⟩ :=
    rr_params_pos_aux (L := L) (σ := σ) hassm.1 hPL.1 hPL.2.1
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy0_nn : 0 ≤ optGap P (TauCeti.finiteSumObj f) (x 0) := optGap_nonneg P hPL.2.2.1 (x 0)
  have hsqrtN_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hassm.1)
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  have hNK_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) * (K : ℝ) := (one_mul (2 : ℝ)).symm.trans_le
    (mul_le_mul hsqrtN_ge1 (by exact_mod_cast hK) zero_le_two (by positivity))
  have hlog_pos : 0 < Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log zero_lt_two hNK_ge2)
  have hlog_le : Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) ≤ Real.log ((N : ℝ) * (K : ℝ)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hsqrtN_le (by positivity))
  have hrate_le : ((Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrVarro θ / (2 * p + rrVarro θ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) ≤
      ((Real.log ((N : ℝ) * (K : ℝ))) ^ (rrVarro θ / (2 * p + rrVarro θ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hlog_pos.le hlog_le (by positivity)) (by positivity)) hω_pos.le
  have hDr_pos : 0 < max (1 : ℝ) (2 * p * Real.pi ^ 2 / θ) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact hbase.trans (mul_le_mul_of_nonneg_left hrate_le (by positivity))

end Papers.arxiv_2406_05637

end
