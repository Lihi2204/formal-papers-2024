module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v3),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19389.UpdateSecondMoment
public import Papers.arxiv_2407_19389.LemmaCounterexamples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Source Counterexample for Lemma C.5 (`arXiv:2407.19389v3`, Appendix C.2)

Formal disproof of the un-repaired Lemma C.5 (`appendix/proof.tex` Appendix C.2, `\label{lemma:4}`,
Eq. (64)) global-update second-moment inequality under the un-repaired stepsize constraint
`η_l ≤ min(1 / (2 L √(K(K+1))), 1 / (6 L √((K+1)A)))`, documented in
`README.md#formalization-notes` (Erratum 3).

## Main declarations

- **Erratum 3 (Lemma C.5 missing factor of `K` in stepsize bound, Appendix C.2 `\label{lemma:4}`,
  Eq. (64))**:
  `Papers.«arxiv-2407.19389».lemma4_unrepaired_false_stepsize`.

## Source correspondence

Formalizes the concrete counterexample for Appendix C.2, Lemma C.5 (`\label{lemma:4}`, Eq. (64),
lines 220–319) in `appendix/proof.tex` (`arXiv:2407.19389v3`).
See `README.md#formalization-notes` (Note 3) and `UpdateSecondMoment.lean` for the
repaired bound under `η_l ≤ 1 / (6 K L √A)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_19389

/-! ### Erratum 3: Lemma C.5 (`appendix/proof.tex`, `\label{lemma:4}`, Eq. (64)) -/

section Erratum3Lemma4

private lemma sum_range_id_mul_two_aux (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma hasDerivAt_comp_shift {f : ℝ → ℝ} {f' : ℝ} (u c : ℝ)
    (hf : HasDerivAt f f' (u + c)) :
    HasDerivAt (fun x : ℝ ↦ f (x + c)) f' u := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have hc : Filter.Tendsto (fun x : ℝ ↦ x + c) (nhds u) (nhds (u + c)) :=
    (continuous_id.add continuous_const).continuousAt
  simpa [Function.comp_def, add_sub_add_right_eq_sub] using hf.comp hc

private lemma localDip_le_twelve (u : ℝ) : localDip u ≤ 12 := by
  rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
  split_ifs <;> nlinarith

private lemma abs_localDip_sub_six_le (u : ℝ) : |localDip u - 6| ≤ 6 :=
  abs_le.mpr ⟨by linarith [localDip_nonneg u], by linarith [localDip_le_twelve u]⟩

private lemma localDip_eq_add_six {u : ℝ} (hu1 : -5 ≤ u) (hu2 : u ≤ 5) :
    localDip u = u + 6 := by
  rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
  split_ifs <;> nlinarith

private lemma localDip_eq_twelve {u : ℝ} (hu : 7 ≤ u) : localDip u = 12 := by
  rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
  split_ifs <;> nlinarith

private lemma localDip_eq_zero {u : ℝ} (hu : u ≤ -7) : localDip u = 0 := by
  rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
  split_ifs <;> nlinarith

private lemma localDipDeriv_eq_one {u : ℝ} (hu1 : -5 ≤ u) (hu2 : u ≤ 5) :
    localDipDeriv u = 1 := by
  rw [localDipDeriv_def, clampedRampDeriv_def, clampedRampDeriv_def,
    softZoneDeriv_def, softZoneDeriv_def]
  split_ifs <;> linarith

private def halfDip (u : ℝ) : ℝ := (1 / 2 : ℝ) * localDip (2 * u)

private def halfDipDeriv (u : ℝ) : ℝ := localDipDeriv (2 * u)

private lemma halfDip_bounds (u : ℝ) : 0 ≤ halfDip u ∧ halfDip u ≤ 6 := by
  have h0 := localDip_nonneg (2 * u)
  have h12 := localDip_le_twelve (2 * u)
  dsimp only [halfDip]
  exact ⟨by linarith, by linarith⟩

private lemma halfDipDeriv_bounds (u : ℝ) : 0 ≤ halfDipDeriv u ∧ halfDipDeriv u ≤ 1 :=
  localDipDeriv_bounds (2 * u)

private lemma halfDip_eq_zero {u : ℝ} (hu : u ≤ -7 / 2) : halfDip u = 0 := by
  dsimp only [halfDip]
  rw [localDip_eq_zero (by linarith), mul_zero]

private lemma halfDip_eq_six {u : ℝ} (hu : 7 / 2 ≤ u) : halfDip u = 6 := by
  dsimp only [halfDip]
  rw [localDip_eq_twelve (by linarith)]
  norm_num

private lemma halfDip_eq_add_three {u : ℝ} (hu1 : -5 / 2 ≤ u) (hu2 : u ≤ 5 / 2) :
    halfDip u = u + 3 := by
  dsimp only [halfDip]
  rw [localDip_eq_add_six (by linarith) (by linarith)]
  ring

private lemma hasDerivAt_halfDip (u : ℝ) : HasDerivAt halfDip (halfDipDeriv u) u := by
  have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hcomp := (hasDerivAt_localDip (2 * u)).comp u hmul
  refine (hcomp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  dsimp only [halfDipDeriv]
  ring

private def oddBump (u : ℝ) : ℝ :=
  halfDip u - (1 / 2 : ℝ) * (halfDip (u - 6) + halfDip (u + 6))

private def oddBumpDeriv (u : ℝ) : ℝ :=
  halfDipDeriv u - (1 / 2 : ℝ) * (halfDipDeriv (u - 6) + halfDipDeriv (u + 6))

private lemma hasDerivAt_oddBump (u : ℝ) : HasDerivAt oddBump (oddBumpDeriv u) u := by
  have hm := hasDerivAt_comp_shift u (-6) (hasDerivAt_halfDip (u + -6))
  have hp := hasDerivAt_comp_shift u 6 (hasDerivAt_halfDip (u + 6))
  have h1 : HasDerivAt (fun x : ℝ ↦ halfDip (x - 6)) (halfDipDeriv (u - 6)) u := by
    simpa [sub_eq_add_neg] using hm
  have h2 : HasDerivAt (fun x : ℝ ↦ halfDip (x + 6)) (halfDipDeriv (u + 6)) u := hp
  exact (hasDerivAt_halfDip u).sub ((h1.add h2).const_mul (1 / 2 : ℝ))

private lemma abs_oddBump_le (u : ℝ) : |oddBump u| ≤ 6 := by
  obtain ⟨h0, h1⟩ := halfDip_bounds u
  obtain ⟨h2, h3⟩ := halfDip_bounds (u - 6)
  obtain ⟨h4, h5⟩ := halfDip_bounds (u + 6)
  rw [abs_le]
  dsimp only [oddBump]
  exact ⟨by linarith, by linarith⟩

private lemma abs_oddBumpDeriv_le (u : ℝ) : |oddBumpDeriv u| ≤ 1 := by
  obtain ⟨h0, h1⟩ := halfDipDeriv_bounds u
  obtain ⟨h2, h3⟩ := halfDipDeriv_bounds (u - 6)
  obtain ⟨h4, h5⟩ := halfDipDeriv_bounds (u + 6)
  rw [abs_le]
  dsimp only [oddBumpDeriv]
  exact ⟨by linarith, by linarith⟩

private lemma abs_oddBump_sub_le (a b : ℝ) : |oddBump a - oddBump b| ≤ |a - b| := by
  have hbound : ∀ x ∈ Set.univ, ‖deriv oddBump x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [(hasDerivAt_oddBump x).deriv, Real.norm_eq_abs]
    exact abs_oddBumpDeriv_le x
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hasDerivAt_oddBump x).differentiableAt) hbound (Set.mem_univ b) (Set.mem_univ a)

private lemma abs_oddBumpDeriv_sub_le (a b : ℝ) :
    |oddBumpDeriv a - oddBumpDeriv b| ≤ 4 * |a - b| := by
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  have h1 : |halfDipDeriv a - halfDipDeriv b| ≤ 2 * |a - b| := by
    dsimp only [halfDipDeriv]
    have hl := abs_localDipDeriv_sub_le (2 * a) (2 * b)
    rwa [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul, htwo] at hl
  have h2 : |halfDipDeriv (a - 6) - halfDipDeriv (b - 6)| ≤ 2 * |a - b| := by
    dsimp only [halfDipDeriv]
    have hl := abs_localDipDeriv_sub_le (2 * (a - 6)) (2 * (b - 6))
    rwa [show 2 * (a - 6) - 2 * (b - 6) = 2 * (a - b) by ring, abs_mul, htwo] at hl
  have h3 : |halfDipDeriv (a + 6) - halfDipDeriv (b + 6)| ≤ 2 * |a - b| := by
    dsimp only [halfDipDeriv]
    have hl := abs_localDipDeriv_sub_le (2 * (a + 6)) (2 * (b + 6))
    rwa [show 2 * (a + 6) - 2 * (b + 6) = 2 * (a - b) by ring, abs_mul, htwo] at hl
  have hid : oddBumpDeriv a - oddBumpDeriv b =
      (halfDipDeriv a - halfDipDeriv b) +
        (-(1 / 2 : ℝ)) * ((halfDipDeriv (a - 6) - halfDipDeriv (b - 6)) +
          (halfDipDeriv (a + 6) - halfDipDeriv (b + 6))) := by
    dsimp only [oddBumpDeriv]; ring
  rw [hid]
  have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have htri1 := abs_add_le (halfDipDeriv a - halfDipDeriv b)
    ((-(1 / 2 : ℝ)) * ((halfDipDeriv (a - 6) - halfDipDeriv (b - 6)) +
      (halfDipDeriv (a + 6) - halfDipDeriv (b + 6))))
  rw [abs_mul, hhalf] at htri1
  have htri2 := abs_add_le (halfDipDeriv (a - 6) - halfDipDeriv (b - 6))
    (halfDipDeriv (a + 6) - halfDipDeriv (b + 6))
  linarith

private lemma oddBump_eq_id {u : ℝ} (hu1 : -5 / 2 ≤ u) (hu2 : u ≤ 5 / 2) :
    oddBump u = u := by
  dsimp only [oddBump]
  rw [halfDip_eq_add_three hu1 hu2, halfDip_eq_zero (by linarith), halfDip_eq_six (by linarith)]
  ring

private lemma oddBumpDeriv_eq_one {u : ℝ} (hu1 : -2 ≤ u) (hu2 : u ≤ 2) :
    oddBumpDeriv u = 1 := by
  dsimp only [oddBumpDeriv, halfDipDeriv]
  rw [localDipDeriv_eq_one (by linarith) (by linarith),
    localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith),
    localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith)]
  ring

private lemma oddBump_eq_zero_of_abs_ge {u : ℝ} (hu : 10 ≤ |u|) : oddBump u = 0 := by
  dsimp only [oddBump]
  rcases le_abs.mp hu with hp | hn
  · rw [halfDip_eq_six (by linarith), halfDip_eq_six (by linarith), halfDip_eq_six (by linarith)]
    ring
  · rw [halfDip_eq_zero (by linarith), halfDip_eq_zero (by linarith), halfDip_eq_zero (by linarith)]
    ring

private lemma oddBumpDeriv_eq_zero_of_abs_ge {u : ℝ} (hu : 10 ≤ |u|) : oddBumpDeriv u = 0 := by
  dsimp only [oddBumpDeriv, halfDipDeriv]
  rcases le_abs.mp hu with hp | hn
  · rw [localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith),
      localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith),
      localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith)]
    ring
  · rw [localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith),
      localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith),
      localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith)]
    ring

private lemma steBiasFactor_scale {S θ u : ℝ} (hS : 0 < S) :
    steBiasFactor (S * θ) (S * u) = steBiasFactor θ u := by
  simp only [steBiasFactor_def, abs_mul, abs_of_pos hS]
  have h1 : S * |u| + S * θ = S * (|u| + θ) := by ring
  rw [h1]
  by_cases hsum : |u| + θ = 0
  · simp [hsum]
  · have h2 : 2 * (S * |u|) * (S * θ) / (S * (|u| + θ)) ^ 2 =
        2 * |u| * θ / (|u| + θ) ^ 2 := by
      field_simp [hS.ne', hsum]
    rw [h2]

private lemma steBiasFactor_ten_sub_le {a b : ℝ} (ha : 12 ≤ a) (hb : 12 ≤ b) :
    |steBiasFactor 10 a - steBiasFactor 10 b| ≤ (1 / 24 : ℝ) * |a - b| := by
  have hord : ∀ x y : ℝ, 12 ≤ x → x ≤ y →
      |steBiasFactor 10 y - steBiasFactor 10 x| ≤ (1 / 24 : ℝ) * (y - x) := by
    intro x y hx hxy
    have hx0 : 0 ≤ x := by linarith
    have hy0 : 0 ≤ y := by linarith
    have hdx : (x + 10) ^ 2 ≠ 0 := by positivity
    have hdy : (y + 10) ^ 2 ≠ 0 := by positivity
    have hsbf_diff : steBiasFactor 10 x - steBiasFactor 10 y =
        20 * (y - x) * (x * y - 100) / ((x + 10) ^ 2 * (y + 10) ^ 2) := by
      simp only [steBiasFactor_def, abs_of_nonneg hx0, abs_of_nonneg hy0]
      field_simp [hdx, hdy]; ring
    have hsbf_nonneg : 0 ≤ steBiasFactor 10 x - steBiasFactor 10 y := by
      rw [hsbf_diff]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) (by nlinarith))
        (by positivity)
    rw [abs_sub_comm, abs_of_nonneg hsbf_nonneg, hsbf_diff, div_le_iff₀ (by positivity)]
    have hu : 0 ≤ x - 12 := by linarith
    have hv : 0 ≤ y - 12 := by linarith
    set P := (x - 12) ^ 2 * (y - 12) ^ 2 + 44 * (x - 12) ^ 2 * (y - 12) +
      44 * (x - 12) * (y - 12) ^ 2 + 484 * (x - 12) ^ 2 + 484 * (y - 12) ^ 2 +
      1456 * (x - 12) * (y - 12) + 15536 * (x - 12) + 15536 * (y - 12) + 213136
    have hP : 0 ≤ P := by positivity
    have hid : (x + 10) ^ 2 * (y + 10) ^ 2 - 480 * (x * y - 100) = P := by
      dsimp only [P]; ring
    linarith [mul_le_mul_of_nonneg_left
      (by linarith : 480 * (x * y - 100) ≤ (x + 10) ^ 2 * (y + 10) ^ 2) (sub_nonneg.mpr hxy)]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith [hord a b ha hab]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hord b a hb hba

private def crossAlpha (C u : ℝ) : ℝ :=
  C * (6 - localDip ((u - 20 * C) / C))

private def crossAlphaDeriv (C u : ℝ) : ℝ :=
  -localDipDeriv ((u - 20 * C) / C)

private def crossBeta (C v : ℝ) : ℝ :=
  C * oddBump (v / C)

private def crossBetaDeriv (C v : ℝ) : ℝ :=
  oddBumpDeriv (v / C)

private lemma hasDerivAt_crossAlpha {C : ℝ} (hC : C ≠ 0) (u : ℝ) :
    HasDerivAt (crossAlpha C) (crossAlphaDeriv C u) u := by
  have hin : HasDerivAt (fun x : ℝ ↦ (x - 20 * C) / C) (C⁻¹) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 20 * C) 1 u := (hasDerivAt_id u).sub_const (20 * C)
    simpa [div_eq_mul_inv] using hsub.div_const C
  have hcomp := (hasDerivAt_localDip ((u - 20 * C) / C)).comp u hin
  have hdiff := ((hasDerivAt_const u (6 : ℝ)).sub hcomp).const_mul C
  refine hdiff.congr_deriv ?_
  dsimp only [crossAlphaDeriv]
  field_simp [hC]
  ring

private lemma hasDerivAt_crossBeta {C : ℝ} (hC : C ≠ 0) (v : ℝ) :
    HasDerivAt (crossBeta C) (crossBetaDeriv C v) v := by
  have hin : HasDerivAt (fun y : ℝ ↦ y / C) (C⁻¹) v := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id v).div_const C
  have hcomp := (hasDerivAt_oddBump (v / C)).comp v hin
  have hmul := hcomp.const_mul C
  refine hmul.congr_deriv ?_
  dsimp only [crossBetaDeriv]
  field_simp [hC]

private lemma abs_crossAlpha_le {C : ℝ} (hC : 0 < C) (u : ℝ) :
    |crossAlpha C u| ≤ 6 * C := by
  rw [crossAlpha, abs_mul, abs_of_pos hC, abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (abs_localDip_sub_six_le ((u - 20 * C) / C)) hC.le).trans_eq
    (mul_comm C 6)

private lemma abs_crossBeta_le {C : ℝ} (hC : 0 < C) (v : ℝ) :
    |crossBeta C v| ≤ 6 * C := by
  rw [crossBeta, abs_mul, abs_of_pos hC]
  exact (mul_le_mul_of_nonneg_left (abs_oddBump_le (v / C)) hC.le).trans_eq (mul_comm C 6)

private lemma abs_crossAlpha_sub_le {C : ℝ} (hC : 0 < C) (a b : ℝ) :
    |crossAlpha C a - crossAlpha C b| ≤ |a - b| := by
  have hbound : ∀ x ∈ Set.univ, ‖deriv (crossAlpha C) x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [(hasDerivAt_crossAlpha hC.ne' x).deriv, Real.norm_eq_abs, crossAlphaDeriv, abs_neg]
    have hb := localDipDeriv_bounds ((x - 20 * C) / C)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hasDerivAt_crossAlpha hC.ne' x).differentiableAt) hbound
      (Set.mem_univ b) (Set.mem_univ a)

private lemma abs_crossAlphaDeriv_le (C u : ℝ) : |crossAlphaDeriv C u| ≤ 1 := by
  rw [crossAlphaDeriv, abs_neg]
  have hb := localDipDeriv_bounds ((u - 20 * C) / C)
  rw [abs_of_nonneg hb.1]
  exact hb.2

private lemma abs_crossBetaDeriv_le (C v : ℝ) : |crossBetaDeriv C v| ≤ 1 :=
  abs_oddBumpDeriv_le (v / C)

private lemma abs_crossAlphaDeriv_sub_le {C : ℝ} (hC : 0 < C) (a b : ℝ) :
    |crossAlphaDeriv C a - crossAlphaDeriv C b| ≤ C⁻¹ * |a - b| := by
  rw [crossAlphaDeriv, crossAlphaDeriv, abs_sub_comm,
    show -localDipDeriv ((b - 20 * C) / C) - -localDipDeriv ((a - 20 * C) / C) =
      localDipDeriv ((a - 20 * C) / C) - localDipDeriv ((b - 20 * C) / C) by ring]
  calc |localDipDeriv ((a - 20 * C) / C) - localDipDeriv ((b - 20 * C) / C)|
      ≤ |(a - 20 * C) / C - (b - 20 * C) / C| :=
        abs_localDipDeriv_sub_le ((a - 20 * C) / C) ((b - 20 * C) / C)
    _ = |(a - b) / C| := by rw [show (a - 20 * C) / C - (b - 20 * C) / C = (a - b) / C by ring]
    _ = C⁻¹ * |a - b| := by rw [abs_div, abs_of_pos hC, div_eq_inv_mul]

private lemma abs_crossBeta_sub_le {C : ℝ} (hC : 0 < C) (a b : ℝ) :
    |crossBeta C a - crossBeta C b| ≤ |a - b| := by
  rw [crossBeta, crossBeta, ← mul_sub, abs_mul, abs_of_pos hC]
  have hd : |oddBump (a / C) - oddBump (b / C)| ≤ |a - b| / C := by
    calc |oddBump (a / C) - oddBump (b / C)|
        ≤ |a / C - b / C| := abs_oddBump_sub_le (a / C) (b / C)
      _ = |(a - b) / C| := by rw [show a / C - b / C = (a - b) / C by ring]
      _ = |a - b| / C := by rw [abs_div, abs_of_pos hC]
  calc C * |oddBump (a / C) - oddBump (b / C)|
      ≤ C * (|a - b| / C) := mul_le_mul_of_nonneg_left hd hC.le
    _ = |a - b| := mul_div_cancel₀ _ hC.ne'

private lemma abs_crossBetaDeriv_sub_le {C : ℝ} (hC : 0 < C) (a b : ℝ) :
    |crossBetaDeriv C a - crossBetaDeriv C b| ≤ (4 * C⁻¹) * |a - b| := by
  rw [crossBetaDeriv, crossBetaDeriv]
  calc |oddBumpDeriv (a / C) - oddBumpDeriv (b / C)|
      ≤ 4 * |a / C - b / C| := abs_oddBumpDeriv_sub_le (a / C) (b / C)
    _ = 4 * |(a - b) / C| := by rw [show a / C - b / C = (a - b) / C by ring]
    _ = (4 * C⁻¹) * |a - b| := by rw [abs_div, abs_of_pos hC, div_eq_inv_mul]; ring

private def crossPotential (C c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  crossAlpha C (w 0) * (crossBeta C (w 1) + c) + 42 * C ^ 2

private def crossGrad (C c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (crossAlphaDeriv C (w 0) * (crossBeta C (w 1) + c))
    (crossAlpha C (w 0) * crossBetaDeriv C (w 1))

private lemma crossPotential_nonneg {C c : ℝ} (hC : 0 < C) (hc : |c| ≤ C)
    (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ crossPotential C c w := by
  have ha := abs_crossAlpha_le hC (w 0)
  have hb := abs_crossBeta_le hC (w 1)
  have hbc : |crossBeta C (w 1) + c| ≤ 7 * C :=
    (abs_add_le _ _).trans (by linarith)
  have hprod : |crossAlpha C (w 0) * (crossBeta C (w 1) + c)| ≤ 42 * C ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul ha hbc (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [abs_le] at hprod
  rw [crossPotential]
  linarith

private lemma hasLipschitzGrad_crossPotential {C c : ℝ} (hC : 0 < C) (hc : |c| ≤ C) :
    TauCeti.HasLipschitzGrad 25 (crossPotential C c) (crossGrad C c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun w ↦ ?_, fun w v ↦ ?_⟩
  · have hα : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ crossAlpha C (z 0))
        (crossAlphaDeriv C (w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := crossAlpha C) w (hasDerivAt_crossAlpha hC.ne' (w 0))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hβ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ crossBeta C (z 1) + c)
        (crossBetaDeriv C (w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := crossBeta C) w (hasDerivAt_crossBeta hC.ne' (w 1))
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).add_const c
    have hprod := (hα.mul hβ).add_const (42 * C ^ 2)
    refine hprod.congr_fderiv ?_
    ext u
    simp [crossGrad, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  · have hb : |crossBeta C (w 1) + c| ≤ 7 * C :=
      (abs_add_le _ _).trans (by linarith [abs_crossBeta_le hC (w 1)])
    have hc0 : |crossAlphaDeriv C (w 0) * (crossBeta C (w 1) + c) -
        crossAlphaDeriv C (v 0) * (crossBeta C (v 1) + c)| ≤
        7 * |w 0 - v 0| + |w 1 - v 1| := by
      have hid : crossAlphaDeriv C (w 0) * (crossBeta C (w 1) + c) -
          crossAlphaDeriv C (v 0) * (crossBeta C (v 1) + c) =
          (crossAlphaDeriv C (w 0) - crossAlphaDeriv C (v 0)) * (crossBeta C (w 1) + c) +
            crossAlphaDeriv C (v 0) * (crossBeta C (w 1) - crossBeta C (v 1)) := by ring
      rw [hid]
      have ht1 : |(crossAlphaDeriv C (w 0) - crossAlphaDeriv C (v 0)) * (crossBeta C (w 1) + c)| ≤
          7 * |w 0 - v 0| := by
        rw [abs_mul]
        calc |crossAlphaDeriv C (w 0) - crossAlphaDeriv C (v 0)| * |crossBeta C (w 1) + c|
            ≤ (C⁻¹ * |w 0 - v 0|) * (7 * C) :=
              mul_le_mul (abs_crossAlphaDeriv_sub_le hC (w 0) (v 0)) hb
                (abs_nonneg _) (by positivity)
          _ = 7 * |w 0 - v 0| := by field_simp [hC.ne']
      have ht2 : |crossAlphaDeriv C (v 0) * (crossBeta C (w 1) - crossBeta C (v 1))| ≤
          |w 1 - v 1| := by
        rw [abs_mul]
        calc |crossAlphaDeriv C (v 0)| * |crossBeta C (w 1) - crossBeta C (v 1)|
            ≤ 1 * |w 1 - v 1| :=
              mul_le_mul (abs_crossAlphaDeriv_le C (v 0)) (abs_crossBeta_sub_le hC (w 1) (v 1))
                (abs_nonneg _) zero_le_one
          _ = |w 1 - v 1| := one_mul _
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hc1 : |crossAlpha C (w 0) * crossBetaDeriv C (w 1) -
        crossAlpha C (v 0) * crossBetaDeriv C (v 1)| ≤
        |w 0 - v 0| + 24 * |w 1 - v 1| := by
      have hid : crossAlpha C (w 0) * crossBetaDeriv C (w 1) -
          crossAlpha C (v 0) * crossBetaDeriv C (v 1) =
          (crossAlpha C (w 0) - crossAlpha C (v 0)) * crossBetaDeriv C (w 1) +
            crossAlpha C (v 0) * (crossBetaDeriv C (w 1) - crossBetaDeriv C (v 1)) := by ring
      rw [hid]
      have ht1 : |(crossAlpha C (w 0) - crossAlpha C (v 0)) * crossBetaDeriv C (w 1)| ≤
          |w 0 - v 0| := by
        rw [abs_mul]
        calc |crossAlpha C (w 0) - crossAlpha C (v 0)| * |crossBetaDeriv C (w 1)|
            ≤ |w 0 - v 0| * 1 :=
              mul_le_mul (abs_crossAlpha_sub_le hC (w 0) (v 0)) (abs_crossBetaDeriv_le C (w 1))
                (abs_nonneg _) (abs_nonneg _)
          _ = |w 0 - v 0| := mul_one _
      have ht2 : |crossAlpha C (v 0) * (crossBetaDeriv C (w 1) - crossBetaDeriv C (v 1))| ≤
          24 * |w 1 - v 1| := by
        rw [abs_mul]
        calc |crossAlpha C (v 0)| * |crossBetaDeriv C (w 1) - crossBetaDeriv C (v 1)|
            ≤ (6 * C) * ((4 * C⁻¹) * |w 1 - v 1|) :=
              mul_le_mul (abs_crossAlpha_le hC (v 0)) (abs_crossBetaDeriv_sub_le hC (w 1) (v 1))
                (abs_nonneg _) (by positivity)
          _ = 24 * |w 1 - v 1| := by field_simp [hC.ne']; ring
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, crossGrad, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs0 := pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have hs1 := pow_le_pow_left₀ (abs_nonneg _) hc1 2
    rw [sq_abs] at hs0 hs1
    nlinarith [sq_abs (w 0 - v 0), sq_abs (w 1 - v 1),
      sq_nonneg (|w 0 - v 0| - |w 1 - v 1|)]

private lemma crossGrad_tcb_lipschitz {C : ℝ} (hC : 10 ≤ C) (w v : EuclideanSpace ℝ (Fin 2)) :
    ‖tcbGrad (crossGrad C (-1)) (thresholdMask (10 * C)) (10 * C) w -
        tcbGrad (crossGrad C (-1)) (thresholdMask (10 * C)) (10 * C) v‖ ≤
      25 * ‖w - v‖ := by
  have hC_pos : 0 < C := by linarith
  let ψ : ℝ → ℝ := fun u ↦ crossAlphaDeriv C u * steBiasFactor (10 * C) u
  have hψ_le12 : ∀ u : ℝ, u ≤ 12 * C → ψ u = 0 := fun u hu ↦ by
    have hdiv : (u - 20 * C) / C ≤ -8 := by
      rw [div_le_iff₀ hC_pos]
      linarith
    have hld : localDipDeriv ((u - 20 * C) / C) = 0 :=
      localDipDeriv_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp [ψ, crossAlphaDeriv, hld]
  have htcb_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      tcbGrad (crossGrad C (-1)) (thresholdMask (10 * C)) (10 * C) z = vec2 (-ψ (z 0)) 0 := by
    intro z
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · by_cases hm : 10 * C ≤ |z 0|
      · have hβ_zero :
            crossBeta C (if 10 * C ≤ |z 1| then z 1 else 0) = 0 := by
          by_cases hm1 : 10 * C ≤ |z 1|
          · simp only [hm1, ↓reduceIte, crossBeta]
            have hdiv : 10 ≤ |z 1 / C| := by
              rw [abs_div, abs_of_pos hC_pos, le_div_iff₀ hC_pos]
              exact hm1
            rw [oddBump_eq_zero_of_abs_ge hdiv, mul_zero]
          · simp only [hm1, ↓reduceIte, crossBeta, zero_div]
            rw [oddBump_eq_id (by norm_num) (by norm_num), mul_zero]
        simp [tcbGrad_apply, thresholdMask_apply, hm, hadamard_apply, crossGrad, hβ_zero, ψ]
      · push Not at hm
        have hlt : z 0 ≤ 12 * C := by linarith [(abs_lt.mp hm).2]
        have hψ0 : ψ (z 0) = 0 := hψ_le12 (z 0) hlt
        simp [tcbGrad_apply, thresholdMask_apply, hm, hψ0]
    · by_cases hm : 10 * C ≤ |z 1|
      · have hdiv : 10 ≤ |z 1 / C| := by
          rw [abs_div, abs_of_pos hC_pos, le_div_iff₀ hC_pos]
          exact hm
        have hcb : crossBetaDeriv C (z 1) = 0 := by
          simp [crossBetaDeriv, oddBumpDeriv_eq_zero_of_abs_ge hdiv]
        simp [tcbGrad_apply, thresholdMask_apply, hm, hadamard_apply, crossGrad, hcb]
      · simp [tcbGrad_apply, thresholdMask_apply, hm]
  have hψ_lip : ∀ a b : ℝ, |ψ a - ψ b| ≤ (37 / (24 * C)) * |a - b| := by
    have hge : ∀ x y : ℝ, 12 * C ≤ x → x ≤ y → |ψ y - ψ x| ≤ (37 / (24 * C)) * (y - x) := by
      intro x y hx hxy
      have hy : 12 * C ≤ y := hx.trans hxy
      have hxs : 12 ≤ x / C := by rw [le_div_iff₀ hC_pos]; linarith
      have hys : 12 ≤ y / C := by rw [le_div_iff₀ hC_pos]; linarith
      have hid : ψ y - ψ x =
          (crossAlphaDeriv C y - crossAlphaDeriv C x) * steBiasFactor (10 * C) y +
            crossAlphaDeriv C x * (steBiasFactor (10 * C) y - steBiasFactor (10 * C) x) := by
        dsimp only [ψ]; ring
      have hsbf_pos : 0 ≤ steBiasFactor (10 * C) y :=
        zero_le_one.trans (one_le_steBiasFactor (by positivity) y)
      have ht1 : |(crossAlphaDeriv C y - crossAlphaDeriv C x) * steBiasFactor (10 * C) y| ≤
          (3 / (2 * C)) * (y - x) := by
        rw [abs_mul, abs_of_nonneg hsbf_pos]
        have hd : |crossAlphaDeriv C y - crossAlphaDeriv C x| ≤ C⁻¹ * (y - x) := by
          calc |crossAlphaDeriv C y - crossAlphaDeriv C x|
              ≤ C⁻¹ * |y - x| := abs_crossAlphaDeriv_sub_le hC_pos y x
            _ = C⁻¹ * (y - x) := by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        calc |crossAlphaDeriv C y - crossAlphaDeriv C x| * steBiasFactor (10 * C) y
            ≤ (C⁻¹ * (y - x)) * (3 / 2) :=
              mul_le_mul hd (steBiasFactor_le_three_halves (10 * C) y) hsbf_pos (by positivity)
          _ = (3 / (2 * C)) * (y - x) := by ring
      have ht2 : |crossAlphaDeriv C x *
          (steBiasFactor (10 * C) y - steBiasFactor (10 * C) x)| ≤
          (1 / (24 * C)) * (y - x) := by
        rw [abs_mul]
        have hs1 : steBiasFactor (10 * C) y = steBiasFactor 10 (y / C) := by
          have hsc := steBiasFactor_scale (S := C) (θ := 10) (u := y / C) hC_pos
          rw [mul_comm C 10, mul_div_cancel₀ _ hC_pos.ne'] at hsc
          exact hsc
        have hs2 : steBiasFactor (10 * C) x = steBiasFactor 10 (x / C) := by
          have hsc := steBiasFactor_scale (S := C) (θ := 10) (u := x / C) hC_pos
          rw [mul_comm C 10, mul_div_cancel₀ _ hC_pos.ne'] at hsc
          exact hsc
        have hsbf_diff := steBiasFactor_ten_sub_le hys hxs
        rw [← hs1, ← hs2, show y / C - x / C = (y - x) / C by ring,
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hC_pos.le)] at hsbf_diff
        calc |crossAlphaDeriv C x| * |steBiasFactor (10 * C) y - steBiasFactor (10 * C) x|
            ≤ 1 * ((1 / 24 : ℝ) * ((y - x) / C)) :=
              mul_le_mul (abs_crossAlphaDeriv_le C x) hsbf_diff (abs_nonneg _) zero_le_one
          _ = (1 / (24 * C)) * (y - x) := by ring
      rw [hid]
      have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      have hid2 : (3 / (2 * C)) * (y - x) + (1 / (24 * C)) * (y - x) =
          (37 / (24 * C)) * (y - x) := by
        field_simp [hC_pos.ne']; ring
      exact htri.trans_eq hid2
    have hord : ∀ x y : ℝ, x ≤ y → |ψ y - ψ x| ≤ (37 / (24 * C)) * (y - x) := by
      intro x y hxy
      by_cases hy : y ≤ 12 * C
      · rw [hψ_le12 y hy, hψ_le12 x (hxy.trans hy), sub_self, abs_zero]
        positivity
      · push Not at hy
        by_cases hx : 12 * C ≤ x
        · exact hge x y hx hxy
        · push Not at hx
          rw [hψ_le12 x hx.le, ← hψ_le12 (12 * C) le_rfl]
          exact (hge (12 * C) y le_rfl hy.le).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    intro a b
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith [hord a b hab]
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hord b a hba
  have hcoef25 : (37 / (24 * C)) ≤ 25 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [htcb_eq w, htcb_eq v,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hdiff : |-ψ (w 0) - -ψ (v 0)| ≤ 25 * |w 0 - v 0| := by
    rw [show -ψ (w 0) - -ψ (v 0) = -(ψ (w 0) - ψ (v 0)) by ring, abs_neg]
    exact (hψ_lip (w 0) (v 0)).trans (mul_le_mul_of_nonneg_right hcoef25 (abs_nonneg _))
  have hs0 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [sq_abs, mul_pow, sq_abs] at hs0
  nlinarith [sq_nonneg (w 1 - v 1)]

private lemma integral_norm_roundUpdateVec_ge_block1 {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    (hb1 : β) (hb1_mem : hb1 ∈ s)
    (hdisj : (s : Set β).Pairwise (Function.onFun Disjoint B))
    (i0 : κ) (hN1 : Nset hb1 = {i0})
    (j1 : ι) (hj1 : j1 ∈ B hb1)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ)
    {A : ℕ} (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ)
    (K : ℕ) (ηs ηl : ℝ) (x : EuclideanSpace ℝ ι) :
    ((A : ℝ) / (Fintype.card κ : ℝ)) * (ηs * ηl) ^ 2 *
        ((∑ k ∈ Finset.range K,
          tcbGrad (g i0) (M i0) (θ i0) (localUpdateSeq (g i0) (M i0) (θ i0) ηl x k)) j1) ^ 2 ≤
      ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
        ∂(uniformSubsetMeasure κ A) := by
  classical
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure κ A) :=
    isProbabilityMeasure_uniformSubsetMeasure hAN
  let v : κ → EuclideanSpace ℝ ι := fun i ↦
    ∑ k ∈ Finset.range K,
      tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)
  let c : ℝ := (ηs * ηl) ^ 2 * ((v i0) j1) ^ 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hpt : ∀ Aset : Finset κ,
      {S : Finset κ | i0 ∈ S}.indicator (fun _ ↦ c) Aset ≤
        ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2 := by
    intro Aset
    by_cases hi0 : i0 ∈ Aset
    · have hinter : Aset ∩ Nset hb1 = {i0} := by
        rw [hN1]; ext i; simp [hi0]
      have hcoord :
          (roundUpdateVec s B Nset Aset g M θ K ηs ηl x) j1 = -(ηs * ηl) * (v i0 j1) := by
        rw [roundUpdateVec_def, PiLp.smul_apply, smul_eq_mul,
          blockPartialAgg_apply_of_mem hdisj Nset Aset v hb1_mem hj1,
          subsetAvg_def, hinter, Finset.card_singleton, Nat.cast_one,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (one_ne_zero h)),
          inv_one, one_smul, Finset.sum_singleton]
      have hsq : c ≤ ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2 := by
        have hle := PiLp.norm_apply_le (roundUpdateVec s B Nset Aset g M θ K ηs ηl x) j1
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [Real.norm_eq_abs, sq_abs] at hsq1
        have hcoord' : (roundUpdateVec s B Nset Aset g M θ K ηs ηl x).ofLp j1 =
            -(ηs * ηl) * (v i0).ofLp j1 := hcoord
        rw [hcoord', mul_pow, neg_sq] at hsq1
        exact hsq1
      simpa [hi0] using hsq
    · simp [hi0]
  have hint_mono :
      ∫ Aset, {S : Finset κ | i0 ∈ S}.indicator (fun _ ↦ c) Aset ∂(uniformSubsetMeasure κ A) ≤
        ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
          ∂(uniformSubsetMeasure κ A) :=
    integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hmeas : MeasurableSet {S : Finset κ | i0 ∈ S} := .of_discrete
  have hint_eq :
      ∫ Aset, {S : Finset κ | i0 ∈ S}.indicator (fun _ ↦ c) Aset ∂(uniformSubsetMeasure κ A) =
        ((A : ℝ) / (Fintype.card κ : ℝ)) * c := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul]
    have hincl : (uniformSubsetMeasure κ A).real {S : Finset κ | i0 ∈ S} =
        inclusionProb (uniformSubsetMeasure κ A) id i0 := by
      simpa using (inclusionProb_def (μ := uniformSubsetMeasure κ A) (S := id) i0).symm
    rw [hincl, inclusionProb_uniformSubsetMeasure hA1 hAN i0]
  have hrhs_eq :
      ((A : ℝ) / (Fintype.card κ : ℝ)) * c =
        ((A : ℝ) / (Fintype.card κ : ℝ)) * (ηs * ηl) ^ 2 *
          ((∑ k ∈ Finset.range K,
            tcbGrad (g i0) (M i0) (θ i0) (localUpdateSeq (g i0) (M i0) (θ i0) ηl x k)) j1) ^ 2 := by
    dsimp only [c, v]; ring
  rw [← hrhs_eq, ← hint_eq]
  exact hint_mono

private theorem lemma4_unrepaired_false_aux (N A K : ℕ) [NeZero N]
    (hN : N = 2000000) (hA : A = 1000000) (hK : K = 10000000) :
    ∃ (F : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g M : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ : Fin N → ℝ) (s : Finset (Fin 2)) (B : Fin 2 → Finset (Fin 2))
      (Nset : Fin 2 → Finset (Fin N)) (σSq : Fin 2 → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (L ηs ηl δSq : ℝ),
      0 < L ∧ 0 < ηs ∧ 0 < ηl ∧
      (∀ w, (0 : ℝ) ≤ globalObjective F w) ∧
      (∀ i, M i = thresholdMask (θ i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧
      IsMaskedLSmooth L g M θ ∧
      IsBoundedBlockVariance s B Nset g σSq ∧
      IsMaskedReductionAt g M θ δSq x ∧
      IsBlockMaskAligned s B Nset M x ∧
      IsBlockGradConsistent s B Nset g x ∧
      (∀ b ∈ s, (Nset b).Nonempty) ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * L * Real.sqrt (((K : ℝ) + 1) * (A : ℝ))) ∧
      8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 *
          ((A : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b) <
        ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
          ∂(uniformSubsetMeasure (Fin N) A) := by
  let C : ℝ := 1999999
  let L : ℝ := 25
  let ηs : ℝ := 1
  let ηl : ℝ := 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)))
  let δSq : ℝ := 1 / (400 * C ^ 2)
  let x : EuclideanSpace ℝ (Fin 2) := vec2 (20 * C) 0
  let F : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦
    if i = 0 then crossPotential C C w else crossPotential C (-1) w
  let g : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i w ↦
    if i = 0 then crossGrad C C w else crossGrad C (-1) w
  let θ : Fin N → ℝ := fun i ↦ if i = 0 then 0 else 10 * C
  let M : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ thresholdMask (θ i)
  let s : Finset (Fin 2) := Finset.univ
  let B : Fin 2 → Finset (Fin 2) := fun b ↦ {b}
  let Nset : Fin 2 → Finset (Fin N) := fun b ↦ if b = 0 then Finset.univ else {0}
  let σSq : Fin 2 → ℝ := fun b ↦ if b = 0 then C else 0
  have hN_real : (N : ℝ) = 2000000 := by rw [hN]; norm_num
  have hA_real : (A : ℝ) = 1000000 := by rw [hA]; norm_num
  have hK_real : (K : ℝ) = 10000000 := by rw [hK]; norm_num
  have hC_ge : 10 ≤ C := by norm_num [C]
  have hC_pos : 0 < C := by positivity
  have hηl_pos : 0 < ηl := by positivity
  have hηl_ub : ηl ≤ 1 / (50 * 10000000) := by
    dsimp only [ηl, L]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (10000000 : ℝ) ≤ Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)) := by
      rw [Real.le_sqrt (by positivity) (by positivity), hK]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2 * 25)
    linarith
  have hηl_lb : (1 / (50 * 10000001) : ℝ) ≤ ηl := by
    dsimp only [ηl, L]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)) ≤ 10000001 := by
      rw [Real.sqrt_le_iff, hK]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2 * 25)
    linarith
  have hηl_step2 : ηl ≤ 1 / (6 * L * Real.sqrt (((K : ℝ) + 1) * (A : ℝ))) := by
    dsimp only [ηl, L]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq :
        (6 * 25 * Real.sqrt (((K : ℝ) + 1) * (A : ℝ))) ^ 2 ≤
          (2 * 25 * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), hK, hA]
      norm_num
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hFsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (F i) (g i) := by
    intro i
    by_cases hi : i = 0
    · have hcc : |C| ≤ C := by rw [abs_of_pos hC_pos]
      simpa [F, g, hi, L] using hasLipschitzGrad_crossPotential hC_pos hcc
    · have hc1 : |(-1 : ℝ)| ≤ C := by norm_num [C]
      simpa [F, g, hi, L] using hasLipschitzGrad_crossPotential hC_pos hc1
  have htcb0 : ∀ w : EuclideanSpace ℝ (Fin 2), tcbGrad (g 0) (M 0) (θ 0) w = g 0 w := fun w ↦ by
    refine PiLp.ext fun j ↦ ?_
    have hones : ∀ k : Fin 2, M 0 w k = 1 := fun k ↦ by
      simp [M, θ, thresholdMask_apply, abs_nonneg]
    have hhad : hadamard w (M 0 w) = w := by
      ext k
      simp [hadamard_apply, hones k]
    rw [tcbGrad_apply, hhad, hones j, mul_one, show θ 0 = 0 from rfl, steBiasFactor_zero, mul_one]
  have hmsmooth : IsMaskedLSmooth L g M θ := by
    refine ⟨by positivity, fun i w v ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi
      rw [htcb0 w, htcb0 v]
      exact (hFsmooth 0).lipschitz w v
    · simp only [M, θ, g, hi, ↓reduceIte, L]
      exact crossGrad_tcb_lipschitz hC_ge w v
  have hglobal : ∀ w : EuclideanSpace ℝ (Fin 2), globalGrad g w = crossGrad C 0 w := by
    intro w
    have hrest :
        ∑ i ∈ Finset.univ.erase (0 : Fin N), g i w = (1999999 : ℝ) • crossGrad C (-1) w := by
      have hcongr :
          ∑ i ∈ Finset.univ.erase (0 : Fin N), g i w =
            ∑ _i ∈ Finset.univ.erase (0 : Fin N), crossGrad C (-1) w := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [g, hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, hN]
      norm_num
    have hsplit : ∑ i : Fin N, g i w = g 0 w + ∑ i ∈ Finset.univ.erase 0, g i w :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ g i w) (Finset.mem_univ 0)).symm
    rw [globalGrad_def, Fintype.card_fin, hN_real, hsplit, hrest]
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · simp [PiLp.smul_apply, smul_eq_mul, g, crossGrad, C]
      ring
    · simp [PiLp.smul_apply, smul_eq_mul, g, crossGrad, C]
      ring
  have hvar : IsBoundedBlockVariance s B Nset g σSq := by
    refine ⟨fun b _ ↦ by fin_cases b <;> norm_num [σSq, C], fun b _ _ w ↦ ?_⟩
    fin_cases b
    · have hg0 :
          ‖blockRestrict (B 0) (g 0 w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2 =
            C ^ 2 * (crossAlphaDeriv C (w 0)) ^ 2 := by
        rw [← blockRestrict_sub, norm_blockRestrict_sq_eq, hglobal w]
        simp only [B, Finset.sum_singleton, PiLp.sub_apply, g, ↓reduceIte,
          crossGrad, vec2_apply, Matrix.cons_val_zero]
        ring
      have hg_rest : ∀ i : Fin N, i ≠ 0 →
          ‖blockRestrict (B 0) (g i w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2 =
            (crossAlphaDeriv C (w 0)) ^ 2 := by
        intro i hi
        rw [← blockRestrict_sub, norm_blockRestrict_sq_eq, hglobal w]
        simp only [B, Finset.sum_singleton, PiLp.sub_apply, g, hi, ↓reduceIte,
          crossGrad, vec2_apply, Matrix.cons_val_zero]
        ring
      have hsplit :
          ∑ i ∈ (Finset.univ : Finset (Fin N)),
              ‖blockRestrict (B 0) (g i w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2 =
            ‖blockRestrict (B 0) (g 0 w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2 +
              ∑ i ∈ Finset.univ.erase (0 : Fin N),
                ‖blockRestrict (B 0) (g i w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))).symm
      have hsum_erase :
          ∑ i ∈ Finset.univ.erase (0 : Fin N),
              ‖blockRestrict (B 0) (g i w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2 =
            C * (crossAlphaDeriv C (w 0)) ^ 2 := by
        have hcongr :
            ∑ i ∈ Finset.univ.erase (0 : Fin N),
                ‖blockRestrict (B 0) (g i w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2 =
              ∑ _i ∈ Finset.univ.erase (0 : Fin N), (crossAlphaDeriv C (w 0)) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ hg_rest i (Finset.mem_erase.mp hi).1
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]
        norm_num [C]
      have hd_sq : (crossAlphaDeriv C (w 0)) ^ 2 ≤ 1 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_crossAlphaDeriv_le C (w 0)) 2
        simpa [sq_abs] using h1
      change (((Nset 0).card : ℝ)⁻¹ *
          ∑ i ∈ Nset 0, ‖blockRestrict (B 0) (g i w) - blockRestrict (B 0) (globalGrad g w)‖ ^ 2) ≤
        σSq 0
      dsimp only [Nset, σSq]
      simp only [↓reduceIte, Finset.card_univ, Fintype.card_fin]
      rw [hsplit, hg0, hsum_erase, hN_real]
      have hsimp : ((2000000 : ℝ)⁻¹) * (C ^ 2 * (crossAlphaDeriv C (w 0)) ^ 2 +
          C * (crossAlphaDeriv C (w 0)) ^ 2) = C * (crossAlphaDeriv C (w 0)) ^ 2 := by
        dsimp only [C]; ring
      rw [hsimp]
      exact (mul_le_mul_of_nonneg_left hd_sq hC_pos.le).trans_eq (mul_one C)
    · change (((Nset 1).card : ℝ)⁻¹ *
          ∑ i ∈ Nset 1, ‖blockRestrict (B 1) (g i w) - blockRestrict (B 1) (globalGrad g w)‖ ^ 2) ≤
        σSq 1
      dsimp only [Nset, σSq]
      simp only [one_ne_zero, ↓reduceIte, Finset.card_singleton, Nat.cast_one, inv_one,
        one_mul, Finset.sum_singleton]
      rw [← blockRestrict_sub, norm_blockRestrict_sq_eq, hglobal w]
      simp [B, g, crossGrad]
  have hx_vals :
      crossAlpha C (20 * C) = 0 ∧ crossBeta C 0 = 0 ∧
        crossAlphaDeriv C (20 * C) = -1 ∧ crossBetaDeriv C 0 = 1 := by
    have hzero : (20 * C - 20 * C) / C = 0 := by ring
    have hα0 : crossAlpha C (20 * C) = 0 := by
      rw [crossAlpha, hzero, localDip_zero]; ring
    have hβ0 : crossBeta C 0 = 0 := by
      rw [crossBeta, zero_div, oddBump_eq_id (by norm_num) (by norm_num), mul_zero]
    have hαd : crossAlphaDeriv C (20 * C) = -1 := by
      rw [crossAlphaDeriv, hzero, localDipDeriv_zero]
    have hβd : crossBetaDeriv C 0 = 1 := by
      rw [crossBetaDeriv, zero_div, oddBumpDeriv_eq_one (by norm_num) (by norm_num)]
    exact ⟨hα0, hβ0, hαd, hβd⟩
  have hred : IsMaskedReductionAt g M θ δSq x := by
    refine ⟨by positivity, by norm_num [δSq, C], fun i ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi
      have hhad : hadamard (g 0 x) (M 0 x) = g 0 x := by
        refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [M, θ, thresholdMask_apply]
      rw [htcb0 x, hhad, sub_self, norm_zero, zero_pow (by norm_num)]
      exact mul_nonneg (by positivity) (sq_nonneg _)
    · have hx_norm_sq : ‖x‖ ^ 2 = 400 * C ^ 2 := by
        rw [norm_sq_vec2]; ring
      have hδx : δSq * ‖x‖ ^ 2 = 1 := by
        rw [hx_norm_sq]
        dsimp only [δSq]
        field_simp [hC_pos.ne']
      have hMx0 : M i x 0 = 1 := by
        simp only [M, θ, hi, ↓reduceIte, x, thresholdMask_apply, vec2_apply,
          Matrix.cons_val_zero, abs_mul, abs_of_pos hC_pos]
        split_ifs with h
        · rfl
        · exfalso
          push Not at h
          have h20 : |(20 : ℝ)| = 20 := by norm_num
          linarith
      have hMx1 : M i x 1 = 0 := by
        simp only [M, θ, hi, ↓reduceIte, x, thresholdMask_apply, vec2_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero]
        split_ifs with h
        · exfalso; linarith
        · rfl
      have hhad_ix : hadamard x (M i x) = vec2 (20 * C) 0 := by
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        · simp [hadamard_apply, x, hMx0]
        · simp [hadamard_apply, x, hMx1]
      have hdiff :
          hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x =
            vec2 (1 - steBiasFactor (10 * C) (20 * C)) 0 := by
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        · simp [g, θ, hi, x, hMx0, hadamard_apply, tcbGrad_apply,
            hhad_ix, crossGrad, hx_vals.2.1, hx_vals.2.2.1]
        · simp [hadamard_apply, tcbGrad_apply, hMx1]
      rw [hdiff, norm_sq_vec2, hδx]
      have hs1 : 1 ≤ steBiasFactor (10 * C) (20 * C) :=
        one_le_steBiasFactor (by positivity) (20 * C)
      have hs32 : steBiasFactor (10 * C) (20 * C) ≤ 3 / 2 :=
        steBiasFactor_le_three_halves (10 * C) (20 * C)
      have habs : |1 - steBiasFactor (10 * C) (20 * C)| ≤ 1 / 2 :=
        abs_le.mpr ⟨(by norm_num : -(1 / 2 : ℝ) = 1 - 3 / 2) ▸ sub_le_sub_left hs32 1,
          (sub_nonpos.mpr hs1).trans (by norm_num)⟩
      have hsq : (1 - steBiasFactor (10 * C) (20 * C)) ^ 2 ≤ 1 / 4 := by
        calc (1 - steBiasFactor (10 * C) (20 * C)) ^ 2
            = |1 - steBiasFactor (10 * C) (20 * C)| ^ 2 := (sq_abs _).symm
          _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 1 / 4 := by norm_num
      rw [zero_pow (by norm_num), add_zero]
      exact hsq.trans (by norm_num)
  have halign : IsBlockMaskAligned s B Nset M x := by
    refine ⟨by ext j; fin_cases j <;> simp [s, B], ?_, ?_⟩
    · intro a _ b _ hab
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · exact Finset.disjoint_singleton.mpr (by decide)
      · exact Finset.disjoint_singleton.mpr (by decide)
      · exact False.elim (hab rfl)
    · intro b _ j hj i
      fin_cases b <;> simp only [B, Finset.mem_singleton] at hj <;> subst hj
      · by_cases hi : i = 0
        · subst hi; simp [M, θ, thresholdMask_apply, Nset]
        · have hMx0 : M i x 0 = 1 := by
            simp only [M, θ, hi, ↓reduceIte, x, thresholdMask_apply, vec2_apply,
              Matrix.cons_val_zero, abs_mul, abs_of_pos hC_pos]
            split_ifs with h
            · rfl
            · exfalso
              push Not at h
              have h20 : |(20 : ℝ)| = 20 := by norm_num
              linarith
          simp [Nset, hMx0]
      · by_cases hi : i = 0
        · subst hi; simp [M, θ, thresholdMask_apply, Nset]
        · have hMx1 : M i x 1 = 0 := by
            simp only [M, θ, hi, ↓reduceIte, x, thresholdMask_apply, vec2_apply,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero]
            split_ifs with h
            · exfalso; linarith
            · rfl
          simp [Nset, hMx1, hi]
  have hcons : IsBlockGradConsistent s B Nset g x := by
    intro b _
    fin_cases b
    · change blockRestrict (B 0) (globalGrad g x) =
          ((Nset 0).card : ℝ)⁻¹ • ∑ i ∈ Nset 0, blockRestrict (B 0) (g i x)
      rw [show Nset 0 = Finset.univ from by simp [Nset], Finset.card_univ,
        blockRestrict_globalGrad]
    · refine PiLp.ext fun j ↦ ?_
      fin_cases j
      · simp [B, Nset]
      · rw [hglobal x]
        simp [B, Nset, g, crossGrad]
  have hlocal_seq : ∀ k : ℕ, k ≤ K →
      let xk := localUpdateSeq (g 0) (M 0) (θ 0) ηl x k
      (k : ℝ) * ηl * C ≤ xk 0 - 20 * C ∧
        xk 0 - 20 * C ≤ 2 * (k : ℝ) * ηl * C ∧
        0 ≤ xk 1 ∧
        xk 1 ≤ 2 * (k : ℝ) * ηl * C := by
    intro k hk
    induction k with
    | zero => simp [x]
    | succ k ih =>
        have hk_le : k ≤ K := Nat.le_of_succ_le hk
        obtain ⟨ha_lb, ha_ub, hb_lb, hb_ub⟩ := ih hk_le
        set xk := localUpdateSeq (g 0) (M 0) (θ 0) ηl x k
        have ha_nonneg : 0 ≤ xk 0 - 20 * C :=
          le_trans (by positivity) ha_lb
        have hkη_ub : (k : ℝ) * ηl ≤ 1 / 50 := by
          have hk_real : (k : ℝ) ≤ 10000000 := by
            have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
            rwa [hK_real] at this
          have hm := mul_le_mul hk_real hηl_ub hηl_pos.le (by norm_num)
          linarith
        have hkη_two : 2 * (k : ℝ) * ηl ≤ 1 := by linarith
        have ha_leC : xk 0 - 20 * C ≤ C :=
          ha_ub.trans ((mul_le_mul_of_nonneg_right hkη_two hC_pos.le).trans_eq (one_mul C))
        have hb_leC : xk 1 ≤ C :=
          hb_ub.trans ((mul_le_mul_of_nonneg_right hkη_two hC_pos.le).trans_eq (one_mul C))
        have hu_lo : -5 ≤ (xk 0 - 20 * C) / C := by
          have h0 : 0 ≤ (xk 0 - 20 * C) / C := div_nonneg ha_nonneg hC_pos.le
          linarith
        have hu_hi : (xk 0 - 20 * C) / C ≤ 5 := by
          rw [div_le_iff₀ hC_pos]; linarith
        have hv_lo0 : 0 ≤ xk 1 / C := div_nonneg hb_lb hC_pos.le
        have hv_hi2 : xk 1 / C ≤ 2 := by
          rw [div_le_iff₀ hC_pos]; linarith
        have hα_val : crossAlpha C (xk 0) = -(xk 0 - 20 * C) := by
          rw [crossAlpha, localDip_eq_add_six hu_lo hu_hi]
          field_simp [hC_pos.ne']
          ring
        have hβ_val : crossBeta C (xk 1) = xk 1 := by
          rw [crossBeta, oddBump_eq_id (by linarith) (by linarith)]
          field_simp [hC_pos.ne']
        have hαd_val : crossAlphaDeriv C (xk 0) = -1 := by
          rw [crossAlphaDeriv, localDipDeriv_eq_one hu_lo hu_hi]
        have hβd_val : crossBetaDeriv C (xk 1) = 1 := by
          rw [crossBetaDeriv, oddBumpDeriv_eq_one (by linarith) hv_hi2]
        have hg0_val : g 0 xk = vec2 (-C - xk 1) (-(xk 0 - 20 * C)) := by
          simp only [g, ↓reduceIte, crossGrad, hα_val, hβ_val, hαd_val, hβd_val]
          congr 1 <;> ring
        have hstep0 : localUpdateSeq (g 0) (M 0) (θ 0) ηl x (k + 1) 0 =
            xk 0 + ηl * (C + xk 1) := by
          rw [localUpdateSeq_succ, htcb0 xk, hg0_val]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply,
            Matrix.cons_val_zero]
          ring
        have hstep1 : localUpdateSeq (g 0) (M 0) (θ 0) ηl x (k + 1) 1 =
            xk 1 + ηl * (xk 0 - 20 * C) := by
          rw [localUpdateSeq_succ, htcb0 xk, hg0_val]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        dsimp only
        rw [hstep0, hstep1, Nat.cast_succ]
        have hηl_b : ηl * xk 1 ≤ ηl * C := mul_le_mul_of_nonneg_left hb_leC hηl_pos.le
        have hηl_a : ηl * (xk 0 - 20 * C) ≤ ηl * C :=
          mul_le_mul_of_nonneg_left ha_leC hηl_pos.le
        have hηb_nonneg : 0 ≤ ηl * xk 1 := mul_nonneg hηl_pos.le hb_lb
        have hηa_nonneg : 0 ≤ ηl * (xk 0 - 20 * C) := mul_nonneg hηl_pos.le ha_nonneg
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsum_g1_le :
      (∑ k ∈ Finset.range K,
          tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl x k)) 1 ≤
        -(ηl * C * (((K : ℝ) - 1) * (K : ℝ) / 2)) := by
    have hsum_apply :
        (∑ k ∈ Finset.range K,
            tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl x k)) 1 =
          ∑ k ∈ Finset.range K,
            (tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl x k)) 1 := by
      induction (Finset.range K) using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih => simp [Finset.sum_insert ha, ih]
    have hterm : ∀ k ∈ Finset.range K,
        (tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl x k)) 1 ≤
          -((k : ℝ) * ηl * C) := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      obtain ⟨ha_lb, ha_ub, hlt_01, hub_01⟩ := hlocal_seq k hk_lt.le
      set xk := localUpdateSeq (g 0) (M 0) (θ 0) ηl x k
      have hkη_ub : (k : ℝ) * ηl ≤ 1 / 50 := by
        have hk_real : (k : ℝ) ≤ 10000000 := by
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt.le
          rwa [hK_real] at this
        have hm := mul_le_mul hk_real hηl_ub hηl_pos.le (by norm_num)
        linarith
      have hkη_two : 2 * (k : ℝ) * ηl ≤ 1 := by linarith
      have ha_nonneg : 0 ≤ xk 0 - 20 * C := le_trans (by positivity) ha_lb
      have ha_leC : xk 0 - 20 * C ≤ C :=
        ha_ub.trans ((mul_le_mul_of_nonneg_right hkη_two hC_pos.le).trans_eq (one_mul C))
      have hb_leC : xk 1 ≤ C :=
        hub_01.trans ((mul_le_mul_of_nonneg_right hkη_two hC_pos.le).trans_eq (one_mul C))
      have hu_lo : -5 ≤ (xk 0 - 20 * C) / C := by
        have h0 : 0 ≤ (xk 0 - 20 * C) / C := div_nonneg ha_nonneg hC_pos.le
        linarith
      have hu_hi : (xk 0 - 20 * C) / C ≤ 5 := by
        rw [div_le_iff₀ hC_pos]; linarith
      have hα_val : crossAlpha C (xk 0) = -(xk 0 - 20 * C) := by
        rw [crossAlpha, localDip_eq_add_six hu_lo hu_hi]
        field_simp [hC_pos.ne']
        ring
      have hcoord1 : (tcbGrad (g 0) (M 0) (θ 0) xk) 1 =
          -(xk 0 - 20 * C) * oddBumpDeriv (xk 1 / C) := by
        rw [htcb0 xk]
        simp [g, crossGrad, crossBetaDeriv, hα_val]
      have hv_lo0 : 0 ≤ xk 1 / C := div_nonneg hlt_01 hC_pos.le
      have hv_hi2 : xk 1 / C ≤ 2 := by
        rw [div_le_iff₀ hC_pos]; linarith
      rw [hcoord1, oddBumpDeriv_eq_one (by linarith) hv_hi2, mul_one]
      linarith
    rw [hsum_apply]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_neg_distrib]
    have hk_sum : ∑ k ∈ Finset.range K, (k : ℝ) = ((K : ℝ) - 1) * (K : ℝ) / 2 := by
      have h2 := sum_range_id_mul_two_aux K
      linarith
    have hid : (∑ k ∈ Finset.range K, (k : ℝ) * ηl * C) =
        ηl * C * (∑ k ∈ Finset.range K, (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hid, hk_sum]
  have hsq_g1_lb :
      (ηl * C * (((K : ℝ) - 1) * (K : ℝ) / 2)) ^ 2 ≤
        ((∑ k ∈ Finset.range K,
          tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl x k)) 1) ^ 2 := by
    have hneg_lb : ηl * C * (((K : ℝ) - 1) * (K : ℝ) / 2) ≤
        -((∑ k ∈ Finset.range K,
            tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl x k)) 1) := by
      linarith
    have hnonneg : 0 ≤ ηl * C * (((K : ℝ) - 1) * (K : ℝ) / 2) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by rw [hK_real]; norm_num
      positivity
    have hsq := pow_le_pow_left₀ hnonneg hneg_lb 2
    simpa [neg_sq] using hsq
  have hdisj : (s : Set (Fin 2)).Pairwise (Function.onFun Disjoint B) :=
    fun a _ b _ hab ↦ by
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · exact Finset.disjoint_singleton.mpr (by decide)
      · exact Finset.disjoint_singleton.mpr (by decide)
      · exact False.elim (hab rfl)
  have hint_lb :
      ((A : ℝ) / (Fintype.card (Fin N) : ℝ)) * (ηs * ηl) ^ 2 *
          (ηl * C * (((K : ℝ) - 1) * (K : ℝ) / 2)) ^ 2 ≤
        ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
          ∂(uniformSubsetMeasure (Fin N) A) := by
    have hA1 : 1 ≤ A := by rw [hA]; norm_num
    have hAN : A ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin, hA, hN]; norm_num
    have hbase := integral_norm_roundUpdateVec_ge_block1 (s := s) (B := B) (Nset := Nset)
      (1 : Fin 2) (Finset.mem_univ 1) hdisj (0 : Fin N) (by simp [Nset])
      (1 : Fin 2) (by simp [B]) g M θ hA1 hAN K ηs ηl x
    have hmul := mul_le_mul_of_nonneg_left hsq_g1_lb (by positivity :
      0 ≤ ((A : ℝ) / (Fintype.card (Fin N) : ℝ)) * (ηs * ηl) ^ 2)
    exact hmul.trans hbase
  refine ⟨F, g, M, θ, s, B, Nset, σSq, x, L, ηs, ηl, δSq,
    by positivity, by positivity, hηl_pos, ?_, fun _ ↦ rfl, hFsmooth, hmsmooth, hvar,
    hred, halign, hcons, fun b _ ↦ by fin_cases b <;> simp [Nset], le_rfl, hηl_step2, ?_⟩
  · intro w
    rw [globalObjective_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    by_cases hi : i = 0
    · have hcc : |C| ≤ C := by rw [abs_of_pos hC_pos]
      simpa [F, hi] using crossPotential_nonneg hC_pos hcc w
    · have hc1 : |(-1 : ℝ)| ≤ C := by norm_num [C]
      simpa [F, hi] using crossPotential_nonneg hC_pos hc1 w
  · have hgrad0 : globalGrad g x = 0 := by
      rw [hglobal x]
      refine PiLp.ext fun j ↦ ?_
      fin_cases j
      · simp [x, crossGrad, hx_vals.2.1]
      · simp [x, crossGrad, hx_vals.1]
    have hx_norm_sq : ‖x‖ ^ 2 = 400 * C ^ 2 := by rw [norm_sq_vec2]; ring
    have hδx : δSq * ‖x‖ ^ 2 = 1 := by
      rw [hx_norm_sq]
      dsimp only [δSq]
      field_simp [hC_pos.ne']
    have hsig : ∑ b ∈ s, σSq b = C := by simp [s, σSq]
    have hrhs_eq :
        8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 *
            ((A : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b) =
          ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * (8 * (1000000 + C)) := by
      rw [hgrad0, norm_zero, zero_pow (by norm_num), mul_assoc (A : ℝ) δSq (‖x‖ ^ 2),
        hδx, hsig, hA_real]
      ring
    have hlhs_eq :
        ((A : ℝ) / (Fintype.card (Fin N) : ℝ)) * (ηs * ηl) ^ 2 *
            (ηl * C * (((K : ℝ) - 1) * (K : ℝ) / 2)) ^ 2 =
          ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 *
            ((1 / 2 : ℝ) * ηl ^ 2 * C ^ 2 * ((10000000 : ℝ) - 1) ^ 2 / 4) := by
      rw [Fintype.card_fin, hA_real, hN_real, hK_real]
      ring
    have hηl_sq_lb : (1 / (50 * 10000001) : ℝ) ^ 2 ≤ ηl ^ 2 :=
      pow_le_pow_left₀ (by positivity) hηl_lb 2
    have hfactor :
        8 * (1000000 + C) < (1 / 2 : ℝ) * ηl ^ 2 * C ^ 2 * ((10000000 : ℝ) - 1) ^ 2 / 4 := by
      have hnum :
          (8 * (1000000 + C) : ℝ) <
            (1 / 2 : ℝ) * (1 / (50 * 10000001) : ℝ) ^ 2 * C ^ 2 * ((10000000 : ℝ) - 1) ^ 2 / 4 := by
        norm_num [C]
      have hmono :
          (1 / 2 : ℝ) * (1 / (50 * 10000001) : ℝ) ^ 2 * C ^ 2 * ((10000000 : ℝ) - 1) ^ 2 / 4 ≤
            (1 / 2 : ℝ) * ηl ^ 2 * C ^ 2 * ((10000000 : ℝ) - 1) ^ 2 / 4 := by
        have hstep := mul_le_mul_of_nonneg_left hηl_sq_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hstep2 := mul_le_mul_of_nonneg_right hstep
          (by positivity : 0 ≤ C ^ 2 * ((10000000 : ℝ) - 1) ^ 2)
        have hstep3 := div_le_div_of_nonneg_right hstep2 (by norm_num : (0 : ℝ) ≤ 4)
        simpa only [mul_assoc] using hstep3
      exact lt_of_lt_of_le hnum hmono
    have hscale :
        ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * (8 * (1000000 + C)) <
          ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 *
            ((1 / 2 : ℝ) * ηl ^ 2 * C ^ 2 * ((10000000 : ℝ) - 1) ^ 2 / 4) :=
      mul_lt_mul_of_pos_left hfactor (by positivity)
    rw [hrhs_eq]
    rw [hlhs_eq] at hint_lb
    exact lt_of_lt_of_le hscale hint_lb

/-- Concrete counterexample showing that the un-repaired Lemma C.5 second-moment bound
(`appendix/proof.tex`, `\label{lemma:4}`, Eq. (64)) fails under the un-repaired stepsize
constraint `η_l ≤ min(1 / (2 L √(K(K+1))), 1 / (6 L √((K+1)A)))`, even when all smoothness,
variance, masked-reduction, block-alignment, and block-gradient consistency assumptions hold
with global `thresholdMask` operators: at `N = 2000000`, `A = 1000000`, `K = 10^7`, `L = 25`,
`η_s = 1`, `η_l = 1 / (50 √(K(K+1)))`, the expected squared norm of `roundUpdateVec` strictly
exceeds `8 η_s^2 η_l^2 K^2 (A δ_t^2 ‖x_t‖^2 + ‖∇F(x_t)‖^2 + σ^2)`. -/
theorem lemma4_unrepaired_false_stepsize :
    ∃ (F : Fin 2000000 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g M : Fin 2000000 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ : Fin 2000000 → ℝ) (s : Finset (Fin 2)) (B : Fin 2 → Finset (Fin 2))
      (Nset : Fin 2 → Finset (Fin 2000000)) (σSq : Fin 2 → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (L ηs ηl δSq : ℝ),
      0 < L ∧ 0 < ηs ∧ 0 < ηl ∧
      (∀ w, (0 : ℝ) ≤ globalObjective F w) ∧
      (∀ i, M i = thresholdMask (θ i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧
      IsMaskedLSmooth L g M θ ∧
      IsBoundedBlockVariance s B Nset g σSq ∧
      IsMaskedReductionAt g M θ δSq x ∧
      IsBlockMaskAligned s B Nset M x ∧
      IsBlockGradConsistent s B Nset g x ∧
      (∀ b ∈ s, (Nset b).Nonempty) ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((10000000 : ℝ) * ((10000000 : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * L * Real.sqrt (((10000000 : ℝ) + 1) * (1000000 : ℝ))) ∧
      8 * ηs ^ 2 * ηl ^ 2 * (10000000 : ℝ) ^ 2 *
          ((1000000 : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b) <
        ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ 10000000 ηs ηl x‖ ^ 2
          ∂(uniformSubsetMeasure (Fin 2000000) 1000000) :=
  lemma4_unrepaired_false_aux 2000000 1000000 10000000 rfl rfl rfl

end Erratum3Lemma4

end Papers.arxiv_2407_19389
