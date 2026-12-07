module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2406_15945.AsymptoticProp1Convergence
import Papers.arxiv_2406_15945.GammaFluctuation
import Papers.arxiv_2406_15945.ScalingExpectations

/-!
# Intended-Domain Asymptotic CRB Instantiations for $L = 2, 3, 4$

This module provides joint intended-domain instantiations of
`tendsto_cramerRaoBound_symmetric_prop1` on the canonical half-space isotropic (`isoGainLocal`)
and directive (`dirGainLocal`) antenna patterns across all three multi-sector configurations:
$L = 2$ ($\theta \in (-\pi / 2, \pi / 2)$), $L = 3$ across Phase 1 ($\theta \in (0, \pi / 3)$) and
Phase 2 ($\theta \in (\pi / 3, 2\pi / 3)$), and $L = 4$ ($\theta \in (\pi / 4, 3\pi / 4)$).

## Main declarations

* `Papers.arxiv_2406_15945.tendsto_cramerRaoBound_L2_iso`, `tendsto_cramerRaoBound_L2_dir`:
  $L = 2$ isotropic and directive ($\alpha_2 = 0$) asymptotic CRB ratio convergence on
  $(-\pi / 2, \pi / 2)$.
* `Papers.arxiv_2406_15945.tendsto_cramerRaoBound_L3_phase1_iso`,
  `tendsto_cramerRaoBound_L3_phase1_dir`:
  $L = 3$ Phase 1 ($\theta \in (0, \pi / 3)$) isotropic and directive ($\alpha_3 = 1$) CRB ratio
  convergence.
* `Papers.arxiv_2406_15945.tendsto_cramerRaoBound_L3_phase2_iso`,
  `tendsto_cramerRaoBound_L3_phase2_dir`:
  $L = 3$ Phase 2 ($\theta \in (\pi / 3, 2\pi / 3)$) isotropic and directive ($\alpha_3 = 1$) CRB
  ratio convergence.
* `Papers.arxiv_2406_15945.tendsto_cramerRaoBound_L4_iso`, `tendsto_cramerRaoBound_L4_dir`:
  $L = 4$ isotropic and directive ($\alpha_4 = 2$) asymptotic CRB ratio convergence on
  $(\pi / 4, 3\pi / 4)$.

## Source correspondence

* Section III.A–III.C.
* Appendix A.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15945

private theorem sqrt_isoGainLocal_eq_zero_of_neg {x : ℝ} (hx : Real.cos x < 0) :
    Real.sqrt (isoGainLocal x) = 0 := by
  rw [isoGainLocal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx), Real.sqrt_zero]

private theorem sqrt_isoGainLocal_eq_of_nonneg {x : ℝ} (hx : 0 ≤ Real.cos x) :
    Real.sqrt (isoGainLocal x) = Real.sqrt 2 := by
  rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private theorem sqrt_dirGainLocal_eq_zero_of_neg {α x : ℝ} (hx : Real.cos x < 0) :
    Real.sqrt (dirGainLocal α x) = 0 := by
  rw [dirGainLocal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx), Real.sqrt_zero]

private theorem sqrt_dirGainLocal_three_eq_of_nonneg {x : ℝ} (hx : 0 ≤ Real.cos x) :
    Real.sqrt (dirGainLocal (directiveExponent 3) x) = 2 * Real.sqrt (Real.cos x) := by
  rw [dirGainLocal_def, directiveExponent_three, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    show (2 : ℝ) * (1 + 1) = 4 by norm_num, Real.rpow_one, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private theorem dirFieldFactor_three_eq_of_nonneg (θ φ : ℝ) (hc : 0 ≤ Real.cos (θ - φ)) :
    dirFieldFactor (directiveExponent 3) θ φ = 2 * Real.sqrt (Real.cos (θ - φ)) := by
  rw [dirFieldFactor_def, ite_eq_left hc, directiveExponent_three,
    show (2 : ℝ) * (1 + 1) = 4 by norm_num,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_eq_rpow]

private theorem hasDerivAt_two_mul_sqrt_cos_sub (φ θ : ℝ) (hc : 0 < Real.cos (θ - φ)) :
    HasDerivAt (fun t ↦ 2 * Real.sqrt (Real.cos (t - φ)))
      (-Real.sin (θ - φ) / Real.sqrt (Real.cos (θ - φ))) θ := by
  have hs : HasDerivAt (fun t : ℝ ↦ t - φ) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const φ
  have hcos : HasDerivAt (fun t ↦ Real.cos (t - φ)) (-Real.sin (θ - φ)) θ := by
    simpa using hs.cos
  convert (hcos.sqrt hc.ne').const_mul 2 using 1
  have hne : Real.sqrt (Real.cos (θ - φ)) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp [hne]

private theorem hasDerivAt_const_of_eqOn_Ioo {f : ℝ → ℝ} {a b θ c : ℝ}
    (hθ : θ ∈ Set.Ioo a b) (hf : ∀ t ∈ Set.Ioo a b, f t = c) :
    HasDerivAt f 0 θ :=
  (hasDerivAt_const θ c).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hθ.1 hθ.2) hf)

private theorem hasDerivAt_iso_of_cos_neg_on_Ioo {L l : ℕ} {a b θ : ℝ}
    (hθ : θ ∈ Set.Ioo a b) (hc : ∀ t ∈ Set.Ioo a b, Real.cos (t - sectorAngle L l) < 0) :
    HasDerivAt (fun t ↦ Real.sqrt (isoGainLocal (t - sectorAngle L l))) 0 θ :=
  hasDerivAt_const_of_eqOn_Ioo hθ fun t ht ↦ sqrt_isoGainLocal_eq_zero_of_neg (hc t ht)

private theorem hasDerivAt_iso_of_cos_pos_on_Ioo {L l : ℕ} {a b θ : ℝ}
    (hθ : θ ∈ Set.Ioo a b) (hc : ∀ t ∈ Set.Ioo a b, 0 < Real.cos (t - sectorAngle L l)) :
    HasDerivAt (fun t ↦ Real.sqrt (isoGainLocal (t - sectorAngle L l))) 0 θ :=
  hasDerivAt_const_of_eqOn_Ioo hθ fun t ht ↦ sqrt_isoGainLocal_eq_of_nonneg (hc t ht).le

private theorem hasDerivAt_dir_of_cos_neg_on_Ioo {L l : ℕ} {α a b θ : ℝ}
    (hθ : θ ∈ Set.Ioo a b) (hc : ∀ t ∈ Set.Ioo a b, Real.cos (t - sectorAngle L l) < 0) :
    HasDerivAt (fun t ↦ Real.sqrt (dirGainLocal α (t - sectorAngle L l))) 0 θ :=
  hasDerivAt_const_of_eqOn_Ioo hθ fun t ht ↦ sqrt_dirGainLocal_eq_zero_of_neg (hc t ht)

private theorem hasDerivAt_dir3_of_cos_pos_on_Ioo {l : ℕ} {a b θ : ℝ}
    (hθ : θ ∈ Set.Ioo a b) (hc : ∀ t ∈ Set.Ioo a b, 0 < Real.cos (t - sectorAngle 3 l)) :
    HasDerivAt (fun t ↦ Real.sqrt (dirGainLocal (directiveExponent 3) (t - sectorAngle 3 l)))
      (-Real.sin (θ - sectorAngle 3 l) / Real.sqrt (Real.cos (θ - sectorAngle 3 l))) θ :=
  (hasDerivAt_two_mul_sqrt_cos_sub (sectorAngle 3 l) θ (hc θ hθ)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hθ.1 hθ.2) fun t ht ↦
      sqrt_dirGainLocal_three_eq_of_nonneg (hc t ht).le)

private theorem tendsto_cramerRaoBound_L3_of_sectors (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hd1 : HasDerivAt (fun t ↦ F t 1) (dF θ 1) θ)
    (hd2 : HasDerivAt (fun t ↦ F t 2) (dF θ 2) θ)
    (hd3 : HasDerivAt (fun t ↦ F t 3) (dF θ 3) θ)
    (hs1 : (F θ 1 ≠ 0 ∨ dF θ 1 ≠ 0) → 0 < Real.cos (θ - sectorAngle 3 1))
    (hs2 : (F θ 2 ≠ 0 ∨ dF θ 2 ≠ 0) → 0 < Real.cos (θ - sectorAngle 3 2))
    (hs3 : (F θ 3 ≠ 0 ∨ dF θ 3 ≠ 0) → 0 < Real.cos (θ - sectorAngle 3 3))
    (hF_pos : 0 < (F θ 1) ^ 2 + (F θ 2) ^ 2 + (F θ 3) ^ 2)
    (hΓ_le : 1 - gammaAsympDerived 3 F θ ≤ 1 / 4) :
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 3 F θ)
          (probingPowerExact P_tr 3 M F θ) (angleRateSqExact 3 M F θ))
      Filter.atTop (nhds 1) := by
  have hIcc : ∀ {l : ℕ}, l ∈ Finset.Icc 1 3 → l = 1 ∨ l = 2 ∨ l = 3 := by
    intro l hl; simp only [Finset.mem_Icc] at hl; omega
  have hdF : ∀ l ∈ Finset.Icc 1 3, HasDerivAt (fun t ↦ F t l) (dF θ l) θ := fun l hl ↦ by
    rcases hIcc hl with rfl | rfl | rfl <;> assumption
  have h_supp : ∀ l ∈ Finset.Icc 1 3,
      (F θ l ≠ 0 ∨ dF θ l ≠ 0) → 0 < Real.cos (θ - sectorAngle 3 l) := fun l hl h ↦ by
    rcases hIcc hl with rfl | rfl | rfl
    · exact hs1 h
    · exact hs2 h
    · exact hs3 h
  have hF_sum : 0 < ∑ l ∈ Finset.Icc 1 3, (F θ l) ^ 2 := by
    rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    linarith
  have hΓ_pos : 0 < gammaAsympDerived 3 F θ := by linarith
  exact (tendsto_cramerRaoBound_symmetric_prop1 σ_sq P_tr α 3 (by decide) hP hσ hα F dF θ
    hdF h_supp hF_sum hΓ_pos).2.2.2

private theorem tendsto_cramerRaoBound_L3_of_phase1 (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (F : ℝ → ℕ → ℝ) (θ d3 : ℝ)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3))
    (hF1 : F θ 1 = 0) (hF2 : F θ 2 = 0) (hF3 : 0 < F θ 3)
    (hd1 : HasDerivAt (fun t ↦ F t 1) 0 θ)
    (hd2 : HasDerivAt (fun t ↦ F t 2) 0 θ)
    (hd3 : HasDerivAt (fun t ↦ F t 3) d3 θ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 3 F θ)
          (probingPowerExact P_tr 3 M F θ) (angleRateSqExact 3 M F θ))
      Filter.atTop (nhds 1) := by
  set dF : ℝ → ℕ → ℝ := fun _ l ↦ match l with | 3 => d3 | _ => 0
  have hc3 : 0 < Real.cos (θ - sectorAngle 3 3) := (sector3_phase1_cos_signs_on_Ioo hθ).2.2
  have hs1 : (F θ 1 ≠ 0 ∨ dF θ 1 ≠ 0) → 0 < Real.cos (θ - sectorAngle 3 1) := fun h ↦ by
    dsimp only [dF] at h; rw [hF1] at h; exact absurd h (by simp)
  have hs2 : (F θ 2 ≠ 0 ∨ dF θ 2 ≠ 0) → 0 < Real.cos (θ - sectorAngle 3 2) := fun h ↦ by
    dsimp only [dF] at h; rw [hF2] at h; exact absurd h (by simp)
  have hF_pos : 0 < (F θ 1) ^ 2 + (F θ 2) ^ 2 + (F θ 3) ^ 2 := by
    rw [hF1, hF2]; positivity
  have hΓ_le :=
    (one_sub_gammaAsympDerived_L3Phase1_le_quarter F θ hθ.1.le hθ.2.le hF1 hF2 hF3.ne').2
  exact tendsto_cramerRaoBound_L3_of_sectors σ_sq P_tr α hP hσ hα F dF θ
    hd1 hd2 hd3 hs1 hs2 (fun _ ↦ hc3) hF_pos hΓ_le

private theorem tendsto_cramerRaoBound_L3_of_phase2 (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (F : ℝ → ℕ → ℝ) (θ d1 d3 : ℝ)
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3))
    (hF2 : F θ 2 = 0)
    (hd1 : HasDerivAt (fun t ↦ F t 1) d1 θ)
    (hd2 : HasDerivAt (fun t ↦ F t 2) 0 θ)
    (hd3 : HasDerivAt (fun t ↦ F t 3) d3 θ)
    (hF_pos : 0 < (F θ 1) ^ 2 + (F θ 2) ^ 2 + (F θ 3) ^ 2)
    (hΓ_le : 1 - gammaAsympDerived 3 F θ ≤ 1 / 4) :
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 3 F θ)
          (probingPowerExact P_tr 3 M F θ) (angleRateSqExact 3 M F θ))
      Filter.atTop (nhds 1) := by
  set dF : ℝ → ℕ → ℝ := fun _ l ↦ match l with | 1 => d1 | 3 => d3 | _ => 0
  obtain ⟨hc1, _, hc3⟩ := sector3_phase2_cos_signs_on_Ioo hθ
  have hs2 : (F θ 2 ≠ 0 ∨ dF θ 2 ≠ 0) → 0 < Real.cos (θ - sectorAngle 3 2) := fun h ↦ by
    dsimp only [dF] at h; rw [hF2] at h; exact absurd h (by simp)
  exact tendsto_cramerRaoBound_L3_of_sectors σ_sq P_tr α hP hσ hα F dF θ
    hd1 hd2 hd3 (fun _ ↦ hc1) hs2 (fun _ ↦ hc3) hF_pos hΓ_le

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 2$ with the
half-space isotropic antenna pattern $F(\theta, l) = \sqrt{G^{\mathrm{Iso}}(\theta - \phi_l)}$ on
the open half-space $\theta \in (-\pi / 2, \pi / 2)$: all smoothness, half-space support, and
positivity hypotheses hold jointly, and the ratio of `cramerRaoBoundGeneral` to
`cramerRaoBoundProp1` converges to $1$ as $M \to \infty$. -/
theorem tendsto_cramerRaoBound_L2_iso (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 2 l))
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 2 M M (2 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 2 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 2 M M (2 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 2 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 2 F θ)
          (probingPowerExact P_tr 2 M F θ) (angleRateSqExact 2 M F θ))
      Filter.atTop (nhds 1) := by
  intro F
  obtain ⟨hc1, hc2⟩ := sector2_cos_signs_on_Ioo hθ
  have hF1 : F θ 1 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc1
  have hF2 : F θ 2 = Real.sqrt 2 := sqrt_isoGainLocal_eq_of_nonneg hc2.le
  have hd1 := hasDerivAt_iso_of_cos_neg_on_Ioo hθ fun _ ht ↦ (sector2_cos_signs_on_Ioo ht).1
  have hd2 := hasDerivAt_iso_of_cos_pos_on_Ioo hθ fun _ ht ↦ (sector2_cos_signs_on_Ioo ht).2
  have hdF : ∀ l ∈ Finset.Icc 1 2, HasDerivAt (fun t ↦ F t l) 0 θ := fun l hl ↦ by
    have hl_cases : l = 1 ∨ l = 2 := by simp only [Finset.mem_Icc] at hl; omega
    rcases hl_cases with rfl | rfl <;> assumption
  have h_supp : ∀ l ∈ Finset.Icc 1 2,
      (F θ l ≠ 0 ∨ (0 : ℝ) ≠ 0) → 0 < Real.cos (θ - sectorAngle 2 l) := fun l hl h ↦ by
    have hl_cases : l = 1 ∨ l = 2 := by simp only [Finset.mem_Icc] at hl; omega
    rcases hl_cases with rfl | rfl
    · exact absurd h (by simp [hF1])
    · exact hc2
  have hF2_sq : (F θ 2) ^ 2 = 2 := by rw [hF2, Real.sq_sqrt (by norm_num)]
  have hF_pos : 0 < ∑ l ∈ Finset.Icc 1 2, (F θ l) ^ 2 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      hF1, hF2_sq]
    norm_num
  have hF_cos_pos :
      0 < ∑ l ∈ Finset.Icc 1 2, (F θ l) ^ 2 * Real.cos (θ - sectorAngle 2 l) ^ 2 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      hF1, hF2_sq, zero_pow (by decide), zero_mul, zero_add]
    positivity
  have hΓ_pos : 0 < gammaAsympDerived 2 F θ := by
    rw [gammaAsympDerived_two F θ hF_cos_pos.ne']
    norm_num
  exact (tendsto_cramerRaoBound_symmetric_prop1 σ_sq P_tr α 2 (by decide) hP hσ hα F
    (fun _ _ ↦ 0) θ hdF h_supp hF_pos hΓ_pos).2.2.2

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 2$ with the
half-space directive antenna pattern ($\alpha_2 = 0$), which agrees identically with `isoGainLocal`
by `dirGainLocal_directiveExponent_two`. -/
theorem tendsto_cramerRaoBound_L2_dir (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 2) (t - sectorAngle 2 l))
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 2 M M (2 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 2 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 2 M M (2 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 2 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 2 F θ)
          (probingPowerExact P_tr 2 M F θ) (angleRateSqExact 2 M F θ))
      Filter.atTop (nhds 1) := by
  intro F
  have hF : F = fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 2 l)) := by
    ext t l; simp only [F, dirGainLocal_directiveExponent_two]
  rw [hF]
  exact tendsto_cramerRaoBound_L2_iso σ_sq P_tr α hP hσ hα θ hθ

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 3$ in Phase 1
($\theta \in (0, \pi / 3)$) with the half-space isotropic antenna pattern `isoGainLocal`. -/
theorem tendsto_cramerRaoBound_L3_phase1_iso (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 3 l))
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 3 F θ)
          (probingPowerExact P_tr 3 M F θ) (angleRateSqExact 3 M F θ))
      Filter.atTop (nhds 1) := by
  intro F
  obtain ⟨hc1, hc2, hc3⟩ := sector3_phase1_cos_signs_on_Ioo hθ
  exact tendsto_cramerRaoBound_L3_of_phase1 σ_sq P_tr α hP hσ hα F θ 0 hθ
    (sqrt_isoGainLocal_eq_zero_of_neg hc1) (sqrt_isoGainLocal_eq_zero_of_neg hc2)
    (by dsimp only [F]; rw [sqrt_isoGainLocal_eq_of_nonneg hc3.le]; positivity)
    (hasDerivAt_iso_of_cos_neg_on_Ioo hθ fun _ ht ↦ (sector3_phase1_cos_signs_on_Ioo ht).1)
    (hasDerivAt_iso_of_cos_neg_on_Ioo hθ fun _ ht ↦ (sector3_phase1_cos_signs_on_Ioo ht).2.1)
    (hasDerivAt_iso_of_cos_pos_on_Ioo hθ fun _ ht ↦ (sector3_phase1_cos_signs_on_Ioo ht).2.2)

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 3$ in Phase 1
($\theta \in (0, \pi / 3)$) with the half-space directive antenna pattern
`dirGainLocal (directiveExponent 3)` ($\alpha_3 = 1$). -/
theorem tendsto_cramerRaoBound_L3_phase1_dir (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 3) (t - sectorAngle 3 l))
    Filter.Tendsto (fun M : ℕ ↦
      cramerRaoBoundGeneral σ_sq α
        (vecSignalMeanVec 3 M M (3 * M) F F (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) θ)
        (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 3 M M (3 * M) F F
          (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) t p) θ) /
      cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 3 F θ) (probingPowerExact P_tr 3 M F θ)
        (angleRateSqExact 3 M F θ)) Filter.atTop (nhds 1) := by
  intro F
  obtain ⟨hc1, hc2, hc3⟩ := sector3_phase1_cos_signs_on_Ioo hθ
  exact tendsto_cramerRaoBound_L3_of_phase1 σ_sq P_tr α hP hσ hα F θ
    (-Real.sin (θ - sectorAngle 3 3) / Real.sqrt (Real.cos (θ - sectorAngle 3 3))) hθ
    (sqrt_dirGainLocal_eq_zero_of_neg hc1) (sqrt_dirGainLocal_eq_zero_of_neg hc2)
    (by dsimp only [F]; rw [sqrt_dirGainLocal_three_eq_of_nonneg hc3.le]; positivity)
    (hasDerivAt_dir_of_cos_neg_on_Ioo hθ fun _ ht ↦ (sector3_phase1_cos_signs_on_Ioo ht).1)
    (hasDerivAt_dir_of_cos_neg_on_Ioo hθ fun _ ht ↦ (sector3_phase1_cos_signs_on_Ioo ht).2.1)
    (hasDerivAt_dir3_of_cos_pos_on_Ioo hθ fun _ ht ↦ (sector3_phase1_cos_signs_on_Ioo ht).2.2)

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 3$ in Phase 2
($\theta \in (\pi / 3, 2\pi / 3)$) with the half-space isotropic antenna pattern `isoGainLocal`. -/
theorem tendsto_cramerRaoBound_L3_phase2_iso (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3)) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 3 l))
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 3 M M (3 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 3 F θ)
          (probingPowerExact P_tr 3 M F θ) (angleRateSqExact 3 M F θ))
      Filter.atTop (nhds 1) := by
  intro F
  obtain ⟨hc1, hc2, hc3⟩ := sector3_phase2_cos_signs_on_Ioo hθ
  have hF1_sq : (F θ 1) ^ 2 = 2 := by
    rw [show F θ 1 = Real.sqrt 2 from sqrt_isoGainLocal_eq_of_nonneg hc1.le,
      Real.sq_sqrt (by norm_num)]
  have hF2 : F θ 2 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc2
  have hF3_sq : (F θ 3) ^ 2 = 2 := by
    rw [show F θ 3 = Real.sqrt 2 from sqrt_isoGainLocal_eq_of_nonneg hc3.le,
      Real.sq_sqrt (by norm_num)]
  exact tendsto_cramerRaoBound_L3_of_phase2 σ_sq P_tr α hP hσ hα F θ 0 0 hθ hF2
    (hasDerivAt_iso_of_cos_pos_on_Ioo hθ fun _ ht ↦ (sector3_phase2_cos_signs_on_Ioo ht).1)
    (hasDerivAt_iso_of_cos_neg_on_Ioo hθ fun _ ht ↦ (sector3_phase2_cos_signs_on_Ioo ht).2.1)
    (hasDerivAt_iso_of_cos_pos_on_Ioo hθ fun _ ht ↦ (sector3_phase2_cos_signs_on_Ioo ht).2.2)
    (by rw [hF1_sq, hF2, hF3_sq]; norm_num)
    (one_sub_gammaAsympDerived_L3Phase2Iso_le_quarter F θ hθ.1.le hθ.2.le hF1_sq hF2 hF3_sq).2

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 3$ in Phase 2
($\theta \in (\pi / 3, 2\pi / 3)$) with the half-space directive antenna pattern
`dirGainLocal (directiveExponent 3)` ($\alpha_3 = 1$). -/
theorem tendsto_cramerRaoBound_L3_phase2_dir (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3)) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 3) (t - sectorAngle 3 l))
    Filter.Tendsto (fun M : ℕ ↦
      cramerRaoBoundGeneral σ_sq α
        (vecSignalMeanVec 3 M M (3 * M) F F (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) θ)
        (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 3 M M (3 * M) F F
          (fun _ q m ↦ periodicDftSignal P_tr 3 M q m) t p) θ) /
      cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 3 F θ) (probingPowerExact P_tr 3 M F θ)
        (angleRateSqExact 3 M F θ)) Filter.atTop (nhds 1) := by
  intro F
  obtain ⟨hc1, hc2, hc3⟩ := sector3_phase2_cos_signs_on_Ioo hθ
  have hF1_eq : F θ 1 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 1) := by
    rw [show F θ 1 = 2 * Real.sqrt (Real.cos (θ - sectorAngle 3 1)) from
      sqrt_dirGainLocal_three_eq_of_nonneg hc1.le,
      dirFieldFactor_three_eq_of_nonneg θ (sectorAngle 3 1) hc1.le]
  have hF2 : F θ 2 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc2
  have hF3_eq : F θ 3 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 3) := by
    rw [show F θ 3 = 2 * Real.sqrt (Real.cos (θ - sectorAngle 3 3)) from
      sqrt_dirGainLocal_three_eq_of_nonneg hc3.le,
      dirFieldFactor_three_eq_of_nonneg θ (sectorAngle 3 3) hc3.le]
  exact tendsto_cramerRaoBound_L3_of_phase2 σ_sq P_tr α hP hσ hα F θ
    (-Real.sin (θ - sectorAngle 3 1) / Real.sqrt (Real.cos (θ - sectorAngle 3 1)))
    (-Real.sin (θ - sectorAngle 3 3) / Real.sqrt (Real.cos (θ - sectorAngle 3 3))) hθ hF2
    (hasDerivAt_dir3_of_cos_pos_on_Ioo hθ fun _ ht ↦ (sector3_phase2_cos_signs_on_Ioo ht).1)
    (hasDerivAt_dir_of_cos_neg_on_Ioo hθ fun _ ht ↦ (sector3_phase2_cos_signs_on_Ioo ht).2.1)
    (hasDerivAt_dir3_of_cos_pos_on_Ioo hθ fun _ ht ↦ (sector3_phase2_cos_signs_on_Ioo ht).2.2)
    (by
      have hp1 : 0 < (F θ 1) ^ 2 := by
        dsimp only [F]; rw [sqrt_dirGainLocal_three_eq_of_nonneg hc1.le]; positivity
      positivity)
    (one_sub_gammaAsympDerived_L3Phase2Dir_le_quarter F θ hθ.1.le hθ.2.le hF1_eq hF2 hF3_eq).2

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 4$ with the
half-space isotropic antenna pattern $F(\theta, l) = \sqrt{G^{\mathrm{Iso}}(\theta - \phi_l)}$ on
the open quadrant $\theta \in (\pi / 4, 3\pi / 4)$: all smoothness, half-space support, and
positivity hypotheses hold jointly, and the ratio of the exact vectorized CRB to the simplified
symmetric CRB converges to $1$ as $M \to \infty$. -/
theorem tendsto_cramerRaoBound_L4_iso (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 4 l))
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 4 M M (4 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 4 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 4 M M (4 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 4 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 4 F θ)
          (probingPowerExact P_tr 4 M F θ) (angleRateSqExact 4 M F θ))
      Filter.atTop (nhds 1) := by
  intro F
  have h_mem : Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ∈ nhds θ := Ioo_mem_nhds hθ.1 hθ.2
  have hF_on : ∀ t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
      F t 1 = Real.sqrt 2 ∧ F t 2 = 0 ∧ F t 3 = 0 ∧ F t 4 = Real.sqrt 2 := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sector4_cos_signs_of_mem_Ioo ht
    have hn2 : ¬ 0 ≤ Real.cos (t - sectorAngle 4 2) := by linarith
    have hn3 : ¬ 0 ≤ Real.cos (t - sectorAngle 4 3) := by linarith
    exact ⟨by simp [F, isoGainLocal_def, hc1.le], by simp [F, isoGainLocal_def, hn2],
      by simp [F, isoGainLocal_def, hn3], by simp [F, isoGainLocal_def, hc4.le]⟩
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF_on θ hθ
  obtain ⟨hc1, _, _, hc4⟩ := sector4_cos_signs_of_mem_Ioo hθ
  have hdF : ∀ l ∈ Finset.Icc 1 4, HasDerivAt (fun t ↦ F t l) 0 θ := fun l hl ↦ by
    have hl_cases : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by simp only [Finset.mem_Icc] at hl; omega
    rcases hl_cases with rfl | rfl | rfl | rfl
    · exact (hasDerivAt_const θ (Real.sqrt 2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).1)
    · exact (hasDerivAt_const θ 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).2.1)
    · exact (hasDerivAt_const θ 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).2.2.1)
    · exact (hasDerivAt_const θ (Real.sqrt 2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).2.2.2)
  have h_supp : ∀ l ∈ Finset.Icc 1 4,
      (F θ l ≠ 0 ∨ (0 : ℝ) ≠ 0) → 0 < Real.cos (θ - sectorAngle 4 l) := fun l hl h ↦ by
    have hl_cases : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by simp only [Finset.mem_Icc] at hl; omega
    rcases hl_cases with rfl | rfl | rfl | rfl
    · exact hc1
    · exfalso; simp [hF2] at h
    · exfalso; simp [hF3] at h
    · exact hc4
  have hF1_sq : (F θ 1) ^ 2 = 2 := by rw [hF1, Real.sq_sqrt (by norm_num)]
  have hF4_sq : (F θ 4) ^ 2 = 2 := by rw [hF4, Real.sq_sqrt (by norm_num)]
  have hF_pos : 0 < ∑ l ∈ Finset.Icc 1 4, (F θ l) ^ 2 := by
    rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hF1_sq, hF2, hF3, hF4_sq]
    norm_num
  have hΓ_le := (gammaRatioL4Iso_le_three_eighths F θ hθ.1.le hθ.2.le hF1_sq hF2 hF3 hF4_sq).2
  have hΓ_pos : 0 < gammaAsympDerived 4 F θ := by linarith
  exact (tendsto_cramerRaoBound_symmetric_prop1 σ_sq P_tr α 4 (by decide) hP hσ hα F
    (fun _ _ ↦ 0) θ hdF h_supp hF_pos hΓ_pos).2.2.2

/-- Intended-domain instantiation of `tendsto_cramerRaoBound_symmetric_prop1` for $L = 4$ with the
half-space directive antenna pattern
$F(\theta, l) = \sqrt{G^{\mathrm{Dir}}(\theta - \phi_l)}$ ($\alpha_4 = 2$) on the open quadrant
$\theta \in (\pi / 4, 3\pi / 4)$: all smoothness, half-space support, and positivity hypotheses
hold jointly, and the ratio of the exact vectorized CRB to the simplified symmetric CRB
converges to $1$ as $M \to \infty$. -/
theorem tendsto_cramerRaoBound_L4_dir (σ_sq P_tr : ℝ) (α : ℂ)
    (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 4) (t - sectorAngle 4 l))
    Filter.Tendsto
      (fun M : ℕ ↦
        cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec 4 M M (4 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 4 M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec 4 M M (4 * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr 4 M q m) t p) θ) /
        cramerRaoBoundProp1 σ_sq α (gammaAsympDerived 4 F θ)
          (probingPowerExact P_tr 4 M F θ) (angleRateSqExact 4 M F θ))
      Filter.atTop (nhds 1) := by
  intro F
  set dF : ℝ → ℕ → ℝ := fun t l ↦
    if l = 1 ∨ l = 4 then -Real.sqrt 6 * Real.sin (t - sectorAngle 4 l) else 0
  have h_mem : Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ∈ nhds θ := Ioo_mem_nhds hθ.1 hθ.2
  have h_dir_val : ∀ {x : ℝ}, 0 ≤ Real.cos x →
      Real.sqrt (dirGainLocal (directiveExponent 4) x) = Real.sqrt 6 * Real.cos x :=
    fun {x} hx ↦ by
      rw [dirGainLocal_def, directiveExponent_four, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        show (2 : ℝ) * (2 + 1) = 6 by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hx]
  have hF_on : ∀ t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
      F t 1 = Real.sqrt 6 * Real.cos (t - sectorAngle 4 1) ∧ F t 2 = 0 ∧ F t 3 = 0 ∧
        F t 4 = Real.sqrt 6 * Real.cos (t - sectorAngle 4 4) := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sector4_cos_signs_of_mem_Ioo ht
    have hn2 : ¬ 0 ≤ Real.cos (t - sectorAngle 4 2) := by linarith
    have hn3 : ¬ 0 ≤ Real.cos (t - sectorAngle 4 3) := by linarith
    exact ⟨h_dir_val hc1.le, by simp [F, dirGainLocal_def, hn2],
      by simp [F, dirGainLocal_def, hn3], h_dir_val hc4.le⟩
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF_on θ hθ
  obtain ⟨hc1, _, _, hc4⟩ := sector4_cos_signs_of_mem_Ioo hθ
  have hdF_ok : ∀ l ∈ Finset.Icc 1 4, HasDerivAt (fun t ↦ F t l) (dF θ l) θ := fun l hl ↦ by
    have hl_cases : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by simp only [Finset.mem_Icc] at hl; omega
    rcases hl_cases with rfl | rfl | rfl | rfl
    · have hd1 :
          HasDerivAt (fun t ↦ Real.sqrt 6 * Real.cos (t - sectorAngle 4 1)) (dF θ 1) θ := by
        dsimp only [dF]; simp only [true_or, ite_true]
        have hs : HasDerivAt (fun t : ℝ ↦ t - sectorAngle 4 1) 1 θ := by
          simpa using (hasDerivAt_id θ).sub_const (sectorAngle 4 1)
        convert (hs.cos).const_mul (Real.sqrt 6) using 1
        ring
      exact hd1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).1)
    · dsimp only [dF]; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, ite_false]
      exact (hasDerivAt_const θ 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).2.1)
    · dsimp only [dF]; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, ite_false]
      exact (hasDerivAt_const θ 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).2.2.1)
    · have hd4 :
          HasDerivAt (fun t ↦ Real.sqrt 6 * Real.cos (t - sectorAngle 4 4)) (dF θ 4) θ := by
        dsimp only [dF]; simp only [or_true, ite_true]
        have hs : HasDerivAt (fun t : ℝ ↦ t - sectorAngle 4 4) 1 θ := by
          simpa using (hasDerivAt_id θ).sub_const (sectorAngle 4 4)
        convert (hs.cos).const_mul (Real.sqrt 6) using 1
        ring
      exact hd4.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ (hF_on t ht).2.2.2)
  have h_supp : ∀ l ∈ Finset.Icc 1 4,
      (F θ l ≠ 0 ∨ dF θ l ≠ 0) → 0 < Real.cos (θ - sectorAngle 4 l) := fun l hl h ↦ by
    have hl_cases : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by simp only [Finset.mem_Icc] at hl; omega
    rcases hl_cases with rfl | rfl | rfl | rfl
    · exact hc1
    · exfalso; simp [hF2, dF] at h
    · exfalso; simp [hF3, dF] at h
    · exact hc4
  have hF1_sq : (F θ 1) ^ 2 = 6 * Real.cos (θ - sectorAngle 4 1) ^ 2 := by
    rw [hF1, mul_pow, Real.sq_sqrt (by norm_num)]
  have hF4_sq : (F θ 4) ^ 2 = 6 * Real.cos (θ - sectorAngle 4 4) ^ 2 := by
    rw [hF4, mul_pow, Real.sq_sqrt (by norm_num)]
  have hF_pos : 0 < ∑ l ∈ Finset.Icc 1 4, (F θ l) ^ 2 := by
    rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hF1_sq, hF2, hF3, hF4_sq]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hΓ_le :=
    one_sub_gammaAsympDerived_L4Dir_le_quarter F θ hθ.1.le hθ.2.le hF1_sq hF2 hF3 hF4_sq
  have hΓ_pos : 0 < gammaAsympDerived 4 F θ := by linarith
  exact (tendsto_cramerRaoBound_symmetric_prop1 σ_sq P_tr α 4 (by decide) hP hσ hα F dF θ
    hdF_ok h_supp hF_pos hΓ_pos).2.2.2

end Papers.arxiv_2406_15945
