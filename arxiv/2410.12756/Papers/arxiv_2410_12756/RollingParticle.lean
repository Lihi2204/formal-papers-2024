module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Soto, Victor Verdugo, "Prophet Upper
   Bounds for Online Matching and Auctions", arXiv:2410.12756, https://arxiv.org/abs/2410.12756.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12756.AdversarialMatching
public import Papers.arxiv_2410_12756.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rolling Particle DP Engine & Single-Choice Warm-Up (Section 4)

This module formalizes the shared finite-`m` telescoping rolling-particle DP machinery and the
Section 4 single-choice prophet-secretary warm-up (`sec:rolling`, `√3 - 1` bound) of José Soto and
Victor Verdugo, *Prophet Upper Bounds for Online Matching and Auctions* (`arXiv:2410.12756`).

Instead of passing through a continuum Poisson-limit heuristic, we prove exact finite-`m`
telescoping Bellman upper bounds (`rpV0`, `rpV1`, `rpV2`), compare the resulting discrete sums
directly against explicit convex piecewise-polynomial antiderivatives (`rpF1`, `rpF2Match`,
`rpF2Auction`), and combine them with an elementary Bernoulli lower bound on `expectedOpt`.

## Main definitions

- `rpV0`, `rpV1`, `rpV2`: finite-`m` rolling-particle Bellman value sequences.
- `rpF1`, `rpF2Match`, `rpF2Auction`: explicit convex piecewise-polynomial antiderivatives.
- `singleEdgeGraph`, `psSingleDist`: the `(m + 1)`-agent single-choice warm-up instance.

## Main results

- `rpV2_self_le_of_antideriv`: finite-`m` telescoping upper bound on `rpV2` via convex
  antiderivatives.
- `bernoulli_offline_lower_bound`: elementary finite-`m` lower bound on the unlikely-agent offline
  expectation.
- `section4_single_choice_prophet_secretary_bound`: the `√3 - 1` single-choice warm-up bound.
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal

/-! ### Shared Finite-`m` Telescoping DP & Convex Antiderivative Bounds -/

section RollingParticleEngine

/-- Stage-0 rolling-particle value `V₀(u) = λ u / m` for `u` remaining arrivals when all heavy
items have already arrived (`main.tex:445`). -/
noncomputable def rpV0 (m : ℕ) (lam : ℝ) (u : ℕ) : ℝ :=
  lam * (u : ℝ) / (m : ℝ)

/-- Cumulative numerator `S₁(u) = (u + 1) V₁(u)` of the stage-1 rolling-particle DP recurrence with
one remaining heavy arrival (`main.tex:445-449`). -/
noncomputable def rpS1 (m : ℕ) (lam : ℝ) (u : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range u,
    (lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ) + max 1 (lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ)))

/-- Stage-1 rolling-particle value `V₁(u) = S₁(u) / (u + 1)` with one remaining heavy arrival and
`u` remaining light arrivals (`main.tex:445-449`). -/
noncomputable def rpV1 (m : ℕ) (lam : ℝ) (u : ℕ) : ℝ :=
  rpS1 m lam u / ((u + 1 : ℕ) : ℝ)

/-- Cumulative numerator `S₂(u) = (u + 1)(u + 2) V₂(u)` of the stage-2 rolling-particle DP
recurrence with two remaining heavy arrivals and terminal reward `c₁` (`main.tex:486-492`). -/
noncomputable def rpS2 (m : ℕ) (lam c₁ : ℝ) (u : ℕ) : ℝ :=
  2 * c₁ + ∑ k ∈ Finset.range u,
    (lam * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / (m : ℝ) +
      2 * ((k + 2 : ℕ) : ℝ) * max c₁ (rpV1 m lam (k + 1)))

/-- Stage-2 rolling-particle value `V₂(u) = S₂(u) / ((u + 1)(u + 2))` with two remaining heavy
arrivals and `u` remaining light arrivals (`main.tex:486-492`). -/
noncomputable def rpV2 (m : ℕ) (lam c₁ : ℝ) (u : ℕ) : ℝ :=
  rpS2 m lam c₁ u / (((u + 1 : ℕ) : ℝ) * ((u + 2 : ℕ) : ℝ))

theorem rpV0_nonneg {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (u : ℕ) :
    0 ≤ rpV0 m lam u := by
  unfold rpV0; positivity

theorem rpV0_zero (m : ℕ) (lam : ℝ) : rpV0 m lam 0 = 0 := by
  simp [rpV0]

theorem rpV0_succ {m : ℕ} (hm : 0 < m) (lam : ℝ) (u : ℕ) :
    rpV0 m lam (u + 1) = lam / (m : ℝ) + rpV0 m lam u := by
  unfold rpV0
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  push_cast
  field_simp [hm0]
  ring

theorem rpV1_zero (m : ℕ) (lam : ℝ) : rpV1 m lam 0 = 1 := by
  simp [rpV1, rpS1]

theorem rpV1_succ (m : ℕ) (lam : ℝ) (u : ℕ) :
    rpV1 m lam (u + 1) =
      (1 / ((u + 2 : ℕ) : ℝ)) * max 1 (rpV0 m lam (u + 1)) +
        (((u + 1 : ℕ) : ℝ) / ((u + 2 : ℕ) : ℝ)) * (lam / (m : ℝ) + rpV1 m lam u) := by
  have hu1 : ((u + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hu2 : ((u + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold rpV1 rpS1 rpV0
  rw [Finset.sum_range_succ]
  field_simp [hu1, hu2]
  push_cast
  ring

theorem one_le_rpV1 {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (u : ℕ) :
    1 ≤ rpV1 m lam u := by
  induction u with
  | zero => rw [rpV1_zero]
  | succ u ih =>
    rw [rpV1_succ]
    have h1 : 1 ≤ max 1 (rpV0 m lam (u + 1)) := le_max_left _ _
    have h2 : 1 ≤ lam / (m : ℝ) + rpV1 m lam u := by
      have : 0 ≤ lam / (m : ℝ) := by positivity
      linarith
    have hpos1 : (0 : ℝ) ≤ 1 / ((u + 2 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / ((u + 2 : ℕ) : ℝ) := by positivity
    have hsum : 1 / ((u + 2 : ℕ) : ℝ) + ((u + 1 : ℕ) : ℝ) / ((u + 2 : ℕ) : ℝ) = 1 := by
      have hu2 : ((u + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hu2]
      push_cast
      ring
    nlinarith

theorem rpV1_nonneg {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (u : ℕ) :
    0 ≤ rpV1 m lam u :=
  le_trans zero_le_one (one_le_rpV1 hlam u)

theorem rpV2_zero (m : ℕ) (lam c₁ : ℝ) : rpV2 m lam c₁ 0 = c₁ := by
  simp [rpV2, rpS2]

theorem rpV2_succ (m : ℕ) (lam c₁ : ℝ) (u : ℕ) :
    rpV2 m lam c₁ (u + 1) =
      (2 / ((u + 3 : ℕ) : ℝ)) * max c₁ (rpV1 m lam (u + 1)) +
        (((u + 1 : ℕ) : ℝ) / ((u + 3 : ℕ) : ℝ)) * (lam / (m : ℝ) + rpV2 m lam c₁ u) := by
  have hu1 : ((u + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hu2 : ((u + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hu3 : ((u + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold rpV2 rpS2
  rw [Finset.sum_range_succ]
  field_simp [hu1, hu2, hu3]
  push_cast
  ring

theorem le_rpV2 {m : ℕ} {lam c₁ : ℝ} (hlam : 0 ≤ lam) (u : ℕ) :
    c₁ ≤ rpV2 m lam c₁ u := by
  induction u with
  | zero => rw [rpV2_zero]
  | succ u ih =>
    rw [rpV2_succ]
    have h1 : c₁ ≤ max c₁ (rpV1 m lam (u + 1)) := le_max_left _ _
    have h2 : c₁ ≤ lam / (m : ℝ) + rpV2 m lam c₁ u := by
      have : 0 ≤ lam / (m : ℝ) := by positivity
      linarith
    have hpos1 : (0 : ℝ) ≤ 2 / ((u + 3 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / ((u + 3 : ℕ) : ℝ) := by positivity
    have hsum : 2 / ((u + 3 : ℕ) : ℝ) + ((u + 1 : ℕ) : ℝ) / ((u + 3 : ℕ) : ℝ) = 1 := by
      have hu3 : ((u + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hu3]
      push_cast
      ring
    have hm1 := mul_le_mul_of_nonneg_left h1 hpos1
    have hm2 := mul_le_mul_of_nonneg_left h2 hpos2
    have hc : 2 / ((u + 3 : ℕ) : ℝ) * c₁ + ((u + 1 : ℕ) : ℝ) / ((u + 3 : ℕ) : ℝ) * c₁ = c₁ := by
      rw [← add_mul, hsum, one_mul]
    linarith

theorem rpV2_nonneg {m : ℕ} {lam c₁ : ℝ} (hlam : 0 ≤ lam) (hc₁ : 0 ≤ c₁) (u : ℕ) :
    0 ≤ rpV2 m lam c₁ u :=
  le_trans hc₁ (le_rpV2 hlam u)

theorem rpS1_eq_mul_rpV1 (m : ℕ) (lam : ℝ) (u : ℕ) :
    ((u + 1 : ℕ) : ℝ) * rpV1 m lam u = rpS1 m lam u := by
  have hu : ((u + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold rpV1
  field_simp [hu]

/-- Explicit convex antiderivative `F₁(z) = ∫₀ᶻ (λ x + max(1, λ x)) dx`. -/
noncomputable def rpF1 (lam z : ℝ) : ℝ :=
  lam * z ^ 2 / 2 + z + (lam / 2) * (max 0 (z - 1 / lam)) ^ 2

theorem rpF1_nonneg {lam z : ℝ} (hlam : 0 ≤ lam) (hz : 0 ≤ z) :
    0 ≤ rpF1 lam z := by
  unfold rpF1
  positivity

theorem rpF1_ge_of_ge {lam z : ℝ} (hlam : 0 < lam) (hz : 1 / lam ≤ z) :
    rpF1 lam z = lam * z ^ 2 + 1 / (2 * lam) := by
  unfold rpF1
  have hmax : max (0 : ℝ) (z - 1 / lam) = z - 1 / lam := max_eq_right (by linarith)
  rw [hmax]
  have hne : lam ≠ 0 := ne_of_gt hlam
  field_simp [hne]
  ring

theorem rpF1_sub_ge {lam a b : ℝ} (hlam : 0 < lam) (hab : a ≤ b) :
    (lam * a + max 1 (lam * a)) * (b - a) ≤ rpF1 lam b - rpF1 lam a := by
  unfold rpF1
  have h1 : (lam * a + 1) * (b - a) ≤ (lam * b ^ 2 / 2 + b) - (lam * a ^ 2 / 2 + a) := by
    nlinarith [sq_nonneg (b - a)]
  have h2 : max 0 (lam * a - 1) * (b - a) ≤
      (lam / 2) * (max 0 (b - 1 / lam)) ^ 2 - (lam / 2) * (max 0 (a - 1 / lam)) ^ 2 := by
    by_cases ha : a ≤ 1 / lam
    · have hma : max (0 : ℝ) (a - 1 / lam) = 0 := max_eq_left (by linarith)
      have hmla : lam * a ≤ 1 := (le_div_iff₀' hlam).mp ha
      have hml : max (0 : ℝ) (lam * a - 1) = 0 := max_eq_left (by linarith)
      rw [hma, hml]
      have : 0 ≤ (lam / 2) * (max 0 (b - 1 / lam)) ^ 2 := by positivity
      linarith
    · push Not at ha
      have hb : 1 / lam ≤ b := le_trans (le_of_lt ha) hab
      have hma : max (0 : ℝ) (a - 1 / lam) = a - 1 / lam := max_eq_right (by linarith)
      have hmb : max (0 : ℝ) (b - 1 / lam) = b - 1 / lam := max_eq_right (by linarith)
      have hmla : 1 ≤ lam * a := by
        have := (div_lt_iff₀' hlam).mp ha; linarith
      have hml : max (0 : ℝ) (lam * a - 1) = lam * a - 1 := max_eq_right (by linarith)
      rw [hma, hmb, hml]
      have hne : lam ≠ 0 := ne_of_gt hlam
      have hid : (lam / 2) * (b - 1 / lam) ^ 2 - (lam / 2) * (a - 1 / lam) ^ 2 -
          (lam * a - 1) * (b - a) = (lam / 2) * (b - a) ^ 2 := by
        field_simp [hne]; ring
      nlinarith [sq_nonneg (b - a)]
  have hmax : max 1 (lam * a) = 1 + max 0 (lam * a - 1) := by
    by_cases h : lam * a ≤ 1
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    · push Not at h; rw [max_eq_right (le_of_lt h), max_eq_right (by linarith)]; ring
  rw [hmax]
  linarith

theorem rpS1_le {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (u : ℕ) :
    rpS1 m lam u ≤ 1 + (m : ℝ) * rpF1 lam (((u + 1 : ℕ) : ℝ) / (m : ℝ)) := by
  unfold rpS1
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstep : ∀ k ∈ Finset.range u,
      lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ) + max 1 (lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        (m : ℝ) * (rpF1 lam (((k + 2 : ℕ) : ℝ) / (m : ℝ)) -
          rpF1 lam (((k + 1 : ℕ) : ℝ) / (m : ℝ))) := by
    intro k _
    have hab : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by
      gcongr; norm_cast
    have hdiff : ((k + 2 : ℕ) : ℝ) / (m : ℝ) - ((k + 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      push_cast; field_simp [ne_of_gt hm0]; ring
    have hsub := rpF1_sub_ge hlam hab
    rw [hdiff] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hm0)
    have hsimp : (m : ℝ) * ((lam * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) +
        max 1 (lam * (((k + 1 : ℕ) : ℝ) / (m : ℝ)))) * (1 / (m : ℝ))) =
        lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ) + max 1 (lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      field_simp [ne_of_gt hm0]
    linarith
  have hsum : (∑ k ∈ Finset.range u,
      (lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ) + max 1 (lam * ((k + 1 : ℕ) : ℝ) / (m : ℝ)))) ≤
      (m : ℝ) * (rpF1 lam (((u + 1 : ℕ) : ℝ) / (m : ℝ)) - rpF1 lam ((1 : ℝ) / (m : ℝ))) := by
    calc
      _ ≤ ∑ k ∈ Finset.range u,
            (m : ℝ) * (rpF1 lam (((k + 2 : ℕ) : ℝ) / (m : ℝ)) -
              rpF1 lam (((k + 1 : ℕ) : ℝ) / (m : ℝ))) := Finset.sum_le_sum hstep
      _ = (m : ℝ) * ∑ k ∈ Finset.range u,
            (rpF1 lam ((((k + 1) + 1 : ℕ) : ℝ) / (m : ℝ)) -
              rpF1 lam (((k + 1 : ℕ) : ℝ) / (m : ℝ))) := by rw [← Finset.mul_sum]
      _ = (m : ℝ) * (rpF1 lam (((u + 1 : ℕ) : ℝ) / (m : ℝ)) -
            rpF1 lam (((0 + 1 : ℕ) : ℝ) / (m : ℝ))) := by
          rw [Finset.sum_range_sub (fun k ↦ rpF1 lam (((k + 1 : ℕ) : ℝ) / (m : ℝ)))]
      _ = _ := by norm_num
  have h0 : 0 ≤ rpF1 lam ((1 : ℝ) / (m : ℝ)) := rpF1_nonneg (le_of_lt hlam) (by positivity)
  nlinarith

theorem rpV1_self_le {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 1 ≤ lam) :
    rpV1 m lam m ≤ lam + 1 / (2 * lam) + (3 * lam + 1) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlam0 : 0 < lam := by linarith
  have hs := rpS1_le hm hlam0 m
  have hz : 1 / lam ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    have h1 : 1 / lam ≤ 1 := div_le_one_of_le₀ hlam (le_of_lt hlam0)
    have h2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [one_le_div hm0]; push_cast; linarith
    linarith
  rw [rpF1_ge_of_ge hlam0 hz] at hs
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  unfold rpV1
  rw [div_le_iff₀ hm1_pos]
  have hbound :
      1 + (m : ℝ) * (lam * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 + 1 / (2 * lam)) ≤
        (lam + 1 / (2 * lam) + (3 * lam + 1) / (m : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
    have hne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hne_l : lam ≠ 0 := ne_of_gt hlam0
    have h1 : (m : ℝ) * (lam * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2) =
        lam * (m : ℝ) + 2 * lam + lam / (m : ℝ) := by
      push_cast; field_simp [hne]; ring
    have h2 : (m : ℝ) * (1 / (2 * lam)) ≤ (1 / (2 * lam)) * ((m + 1 : ℕ) : ℝ) := by
      have : 0 ≤ 1 / (2 * lam) := by positivity
      nlinarith
    have h3 : (lam + (3 * lam + 1) / (m : ℝ)) * ((m + 1 : ℕ) : ℝ) =
        lam * (m : ℝ) + 4 * lam + 1 + (3 * lam + 1) / (m : ℝ) := by
      push_cast; field_simp [hne]; ring
    have h4 : lam / (m : ℝ) ≤ (3 * lam + 1) / (m : ℝ) := by
      gcongr; linarith
    nlinarith
  linarith

/-- Explicit convex antiderivative `F₂` for Theorem 2(a) (`c₁ = 2`, crossover `γ₀ / λ`). -/
noncomputable def rpF2Match (lam z : ℝ) : ℝ :=
  lam * z ^ 3 / 3 + 2 * z ^ 2 +
    (2 * lam / 3) * (max 0 (z - (1 + 1 / Real.sqrt 2) / lam)) ^ 3 +
    Real.sqrt 2 * (max 0 (z - (1 + 1 / Real.sqrt 2) / lam)) ^ 2

theorem rpF2Match_nonneg {lam z : ℝ} (hlam : 0 ≤ lam) (hz : 0 ≤ z) :
    0 ≤ rpF2Match lam z := by
  unfold rpF2Match
  positivity

theorem rpF2Match_of_ge {lam z : ℝ} (hlam : 0 < lam)
    (hz : (1 + 1 / Real.sqrt 2) / lam ≤ z) :
    rpF2Match lam z = lam * z ^ 3 + z / lam + (1 + Real.sqrt 2) / (3 * lam ^ 2) := by
  unfold rpF2Match
  set s2 := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmax : max (0 : ℝ) (z - (1 + 1 / s2) / lam) = z - (1 + 1 / s2) / lam :=
    max_eq_right (by linarith)
  rw [hmax]
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hne2 : s2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_pow3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2_sq]
  have hs2_pow4 : s2 ^ 4 = 4 := by
    have : s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
    rw [this, hs2_sq]; norm_num
  field_simp [hne, hne2]
  ring_nf
  simp only [hs2_pow4, hs2_pow3, hs2_sq]
  ring

theorem cubic_convex_sub {a b c : ℝ} (hab : a ≤ b) :
    3 * (max 0 (a - c)) ^ 2 * (b - a) ≤ (max 0 (b - c)) ^ 3 - (max 0 (a - c)) ^ 3 := by
  by_cases ha : a ≤ c
  · rw [max_eq_left (by linarith)]
    have : 0 ≤ (max (0 : ℝ) (b - c)) ^ 3 := by positivity
    linarith
  · push Not at ha
    have hb : c ≤ b := le_trans (le_of_lt ha) hab
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have hpos : 0 ≤ a - c := by linarith
    have hd : 0 ≤ b - a := by linarith
    have hid : (b - c) ^ 3 - (a - c) ^ 3 - 3 * (a - c) ^ 2 * (b - a) =
        3 * (a - c) * (b - a) ^ 2 + (b - a) ^ 3 := by ring
    nlinarith [sq_nonneg (b - a), mul_nonneg hpos (sq_nonneg (b - a)),
      pow_nonneg hd 3]

theorem sq_convex_sub {a b c : ℝ} (hab : a ≤ b) :
    2 * max 0 (a - c) * (b - a) ≤ (max 0 (b - c)) ^ 2 - (max 0 (a - c)) ^ 2 := by
  by_cases ha : a ≤ c
  · rw [max_eq_left (by linarith)]
    have : 0 ≤ (max (0 : ℝ) (b - c)) ^ 2 := sq_nonneg _
    linarith
  · push Not at ha
    have hb : c ≤ b := le_trans (le_of_lt ha) hab
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith [sq_nonneg (b - a)]

theorem rpF2Match_sub_ge {lam a b : ℝ} (hlam : 0 < lam) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    (lam * a ^ 2 + 2 * max (2 * a) (rpF1 lam a)) * (b - a) ≤
      rpF2Match lam b - rpF2Match lam a := by
  set s2 := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set z0 := (1 + 1 / s2) / lam
  have hbase : (lam * a ^ 2 + 4 * a) * (b - a) ≤
      (lam * b ^ 3 / 3 + 2 * b ^ 2) - (lam * a ^ 3 / 3 + 2 * a ^ 2) := by
    have h1 : lam * a ^ 2 * (b - a) ≤ lam * b ^ 3 / 3 - lam * a ^ 3 / 3 := by
      have hid : (b ^ 3 - a ^ 3) - 3 * a ^ 2 * (b - a) =
          3 * a * (b - a) ^ 2 + (b - a) ^ 3 := by ring
      have hd : 0 ≤ b - a := by linarith
      nlinarith [mul_nonneg ha0 (sq_nonneg (b - a)), pow_nonneg hd 3]
    have h2 : 4 * a * (b - a) ≤ 2 * b ^ 2 - 2 * a ^ 2 := by
      nlinarith [sq_nonneg (b - a)]
    linarith
  have htail : (2 * lam * (max 0 (a - z0)) ^ 2 + 2 * s2 * max 0 (a - z0)) * (b - a) ≤
      ((2 * lam / 3) * (max 0 (b - z0)) ^ 3 + s2 * (max 0 (b - z0)) ^ 2) -
      ((2 * lam / 3) * (max 0 (a - z0)) ^ 3 + s2 * (max 0 (a - z0)) ^ 2) := by
    have hc := cubic_convex_sub (c := z0) hab
    have hs := sq_convex_sub (c := z0) hab
    nlinarith
  have hderiv : lam * a ^ 2 + 2 * max (2 * a) (rpF1 lam a) ≤
      (lam * a ^ 2 + 4 * a) + (2 * lam * (max 0 (a - z0)) ^ 2 + 2 * s2 * max 0 (a - z0)) := by
    by_cases haz : a ≤ z0
    · have hF1 : rpF1 lam a ≤ 2 * a := by
        by_cases ha1 : a ≤ 1 / lam
        · unfold rpF1
          rw [max_eq_left (by linarith)]
          have : lam * a ≤ 1 := (le_div_iff₀' hlam).mp ha1
          nlinarith
        · push Not at ha1
          rw [rpF1_ge_of_ge hlam (le_of_lt ha1)]
          have hlam_a : lam * a ≤ 1 + 1 / s2 := (le_div_iff₀' hlam).mp haz
          have hlam_a1 : 1 ≤ lam * a := by
            have := (div_lt_iff₀' hlam).mp ha1; linarith
          have hsq : (lam * a - 1) ^ 2 ≤ 1 / 2 := by
            have hsub : 0 ≤ lam * a - 1 := by linarith
            have hle : lam * a - 1 ≤ 1 / s2 := by linarith
            have hsq1 : (lam * a - 1) ^ 2 ≤ (1 / s2) ^ 2 := by nlinarith
            have hsq2 : (1 / s2) ^ 2 = 1 / 2 := by
              rw [one_div, inv_pow, hs2_sq, one_div]
            linarith
          have hne : lam ≠ 0 := ne_of_gt hlam
          have hdiff : 2 * a - (lam * a ^ 2 + 1 / (2 * lam)) =
              (1 / 2 - (lam * a - 1) ^ 2) / lam := by
            field_simp [hne]; ring
          have : 0 ≤ (1 / 2 - (lam * a - 1) ^ 2) / lam := div_nonneg (by linarith) (le_of_lt hlam)
          linarith
      rw [max_eq_left hF1]
      have : 0 ≤ 2 * lam * (max 0 (a - z0)) ^ 2 + 2 * s2 * max 0 (a - z0) := by positivity
      linarith
    · push Not at haz
      have ha1 : 1 / lam ≤ a := by
        have hpos : 0 < 1 / s2 := by positivity
        have : 1 / lam < z0 := by
          dsimp only [z0]; exact div_lt_div_of_pos_right (by linarith) hlam
        linarith
      rw [rpF1_ge_of_ge hlam ha1]
      rw [max_eq_right (by linarith : 0 ≤ a - z0)]
      have hne : lam ≠ 0 := ne_of_gt hlam
      have hne2 : s2 ≠ 0 := ne_of_gt hs2_pos
      have hs2_pow3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2_sq]
      have hid : 4 * a + (2 * lam * (a - z0) ^ 2 + 2 * s2 * (a - z0)) =
          2 * (lam * a ^ 2 + 1 / (2 * lam)) := by
        dsimp only [z0]
        field_simp [hne, hne2]
        ring_nf
        simp only [hs2_pow3, hs2_sq]
        ring
      have hge2a : 2 * a ≤ lam * a ^ 2 + 1 / (2 * lam) := by
        have h1 : 0 ≤ 2 * lam * (a - z0) ^ 2 + 2 * s2 * (a - z0) := by positivity
        linarith
      rw [max_eq_right hge2a]
      linarith
  have hd : 0 ≤ b - a := by linarith
  have hmul := mul_le_mul_of_nonneg_right hderiv hd
  unfold rpF2Match
  linarith

/-- Explicit convex antiderivative `F₂` for Theorem 2(b) (`c₁ = 3 / 2`, crossover `1 / λ`). -/
noncomputable def rpF2Auction (lam z : ℝ) : ℝ :=
  lam * z ^ 3 / 3 + (3 / 2) * z ^ 2 +
    (2 * lam / 3) * (max 0 (z - 1 / lam)) ^ 3 +
    (1 / 2) * (max 0 (z - 1 / lam)) ^ 2

theorem rpF2Auction_nonneg {lam z : ℝ} (hlam : 0 ≤ lam) (hz : 0 ≤ z) :
    0 ≤ rpF2Auction lam z := by
  unfold rpF2Auction
  positivity

theorem rpF2Auction_of_ge {lam z : ℝ} (hlam : 0 < lam) (hz : 1 / lam ≤ z) :
    rpF2Auction lam z = lam * z ^ 3 + z / lam - 1 / (6 * lam ^ 2) := by
  unfold rpF2Auction
  rw [max_eq_right (by linarith)]
  have hne : lam ≠ 0 := ne_of_gt hlam
  field_simp [hne]
  ring

theorem rpF2Auction_sub_ge {lam a b : ℝ} (hlam : 0 < lam) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    (lam * a ^ 2 + 2 * max ((3 / 2) * a) (rpF1 lam a)) * (b - a) ≤
      rpF2Auction lam b - rpF2Auction lam a := by
  set z0 := 1 / lam
  have hbase : (lam * a ^ 2 + 3 * a) * (b - a) ≤
      (lam * b ^ 3 / 3 + (3 / 2) * b ^ 2) - (lam * a ^ 3 / 3 + (3 / 2) * a ^ 2) := by
    have h1 : lam * a ^ 2 * (b - a) ≤ lam * b ^ 3 / 3 - lam * a ^ 3 / 3 := by
      have hid : (b ^ 3 - a ^ 3) - 3 * a ^ 2 * (b - a) =
          3 * a * (b - a) ^ 2 + (b - a) ^ 3 := by ring
      have hd : 0 ≤ b - a := by linarith
      nlinarith [mul_nonneg ha0 (sq_nonneg (b - a)), pow_nonneg hd 3]
    have h2 : 3 * a * (b - a) ≤ (3 / 2) * b ^ 2 - (3 / 2) * a ^ 2 := by
      nlinarith [sq_nonneg (b - a)]
    linarith
  have htail : (2 * lam * (max 0 (a - z0)) ^ 2 + max 0 (a - z0)) * (b - a) ≤
      ((2 * lam / 3) * (max 0 (b - z0)) ^ 3 + (1 / 2) * (max 0 (b - z0)) ^ 2) -
      ((2 * lam / 3) * (max 0 (a - z0)) ^ 3 + (1 / 2) * (max 0 (a - z0)) ^ 2) := by
    have hc := cubic_convex_sub (c := z0) hab
    have hs := sq_convex_sub (c := z0) hab
    nlinarith
  have hderiv : lam * a ^ 2 + 2 * max ((3 / 2) * a) (rpF1 lam a) ≤
      (lam * a ^ 2 + 3 * a) + (2 * lam * (max 0 (a - z0)) ^ 2 + max 0 (a - z0)) := by
    by_cases haz : a ≤ z0
    · have hF1 : rpF1 lam a ≤ (3 / 2) * a := by
        unfold rpF1
        rw [max_eq_left (by linarith)]
        have : lam * a ≤ 1 := (le_div_iff₀' hlam).mp haz
        nlinarith
      rw [max_eq_left hF1]
      have : 0 ≤ 2 * lam * (max 0 (a - z0)) ^ 2 + max 0 (a - z0) := by positivity
      linarith
    · push Not at haz
      rw [rpF1_ge_of_ge hlam (le_of_lt haz)]
      rw [max_eq_right (by linarith : 0 ≤ a - z0)]
      have hne : lam ≠ 0 := ne_of_gt hlam
      have hid : 3 * a + (2 * lam * (a - z0) ^ 2 + (a - z0)) =
          2 * (lam * a ^ 2 + 1 / (2 * lam)) := by
        dsimp only [z0]; field_simp [hne]; ring
      have hge : (3 / 2) * a ≤ lam * a ^ 2 + 1 / (2 * lam) := by
        have h1 : 0 ≤ 2 * lam * (a - z0) ^ 2 + (a - z0) := by positivity
        linarith
      rw [max_eq_right hge]
      linarith
  have hd : 0 ≤ b - a := by linarith
  have hmul := mul_le_mul_of_nonneg_right hderiv hd
  unfold rpF2Auction
  linarith

/-- Generic telescoping upper bound on `rpV2 m lam c₁ m` from any convex antiderivative `F2`. -/
theorem rpV2_self_le_of_antideriv {m : ℕ} (hm : 0 < m) {lam c₁ : ℝ}
    (hlam : 0 < lam) (hc₁ : 0 ≤ c₁) (F2 : ℝ → ℝ)
    (hF2_nonneg : ∀ z, 0 ≤ z → 0 ≤ F2 z)
    (hF2_sub : ∀ a b, 0 ≤ a → a ≤ b →
      (lam * a ^ 2 + 2 * max (c₁ * a) (rpF1 lam a)) * (b - a) ≤ F2 b - F2 a) :
    rpV2 m lam c₁ m ≤
      F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ)) + (2 * c₁ + 2 * (m : ℝ)) / ((m : ℝ) ^ 2) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hterm : ∀ k ∈ Finset.range m,
      lam * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / (m : ℝ) +
        2 * ((k + 2 : ℕ) : ℝ) * max c₁ (rpV1 m lam (k + 1)) ≤
      2 + (m : ℝ) ^ 2 * (F2 (((k + 3 : ℕ) : ℝ) / (m : ℝ)) -
        F2 (((k + 2 : ℕ) : ℝ) / (m : ℝ))) := by
    intro k _
    set z : ℝ := ((k + 2 : ℕ) : ℝ) / (m : ℝ)
    have hz0 : 0 ≤ z := by positivity
    have h1 : lam * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / (m : ℝ) ≤ (m : ℝ) * (lam * z ^ 2) := by
      have hk : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
      have heq : (m : ℝ) * (lam * z ^ 2) =
          lam * ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by
        dsimp only [z]; field_simp [ne_of_gt hm0]
      rw [heq]
      gcongr
    have h2 : ((k + 2 : ℕ) : ℝ) * max c₁ (rpV1 m lam (k + 1)) ≤
        1 + (m : ℝ) * max (c₁ * z) (rpF1 lam z) := by
      have hk2_pos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
      rw [mul_max_of_nonneg _ _ hk2_pos, rpS1_eq_mul_rpV1]
      have hs1 := rpS1_le hm hlam (k + 1)
      have hmax1 : max (((k + 2 : ℕ) : ℝ) * c₁) (rpS1 m lam (k + 1)) ≤
          max (((k + 2 : ℕ) : ℝ) * c₁) (1 + (m : ℝ) * rpF1 lam z) :=
        max_le_max_left _ hs1
      have hmax2 : max (((k + 2 : ℕ) : ℝ) * c₁) (1 + (m : ℝ) * rpF1 lam z) ≤
          1 + max (((k + 2 : ℕ) : ℝ) * c₁) ((m : ℝ) * rpF1 lam z) := by
        refine max_le ?_ ?_
        · linarith [le_max_left (((k + 2 : ℕ) : ℝ) * c₁) ((m : ℝ) * rpF1 lam z)]
        · linarith [le_max_right (((k + 2 : ℕ) : ℝ) * c₁) ((m : ℝ) * rpF1 lam z)]
      have hcz : ((k + 2 : ℕ) : ℝ) * c₁ = (m : ℝ) * (c₁ * z) := by
        dsimp only [z]; field_simp [ne_of_gt hm0]
      rw [hcz, ← mul_max_of_nonneg _ _ (le_of_lt hm0)] at hmax2
      rw [hcz] at hmax1 ⊢
      exact le_trans hmax1 hmax2
    have hab : z ≤ ((k + 3 : ℕ) : ℝ) / (m : ℝ) := by
      dsimp only [z]; gcongr; norm_cast
    have hdiff : ((k + 3 : ℕ) : ℝ) / (m : ℝ) - z = 1 / (m : ℝ) := by
      dsimp only [z]; push_cast; field_simp [ne_of_gt hm0]; ring
    have hsub := hF2_sub z (((k + 3 : ℕ) : ℝ) / (m : ℝ)) hz0 hab
    rw [hdiff] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg (m : ℝ))
    have hsimp : (m : ℝ) ^ 2 * ((lam * z ^ 2 + 2 * max (c₁ * z) (rpF1 lam z)) * (1 / (m : ℝ))) =
        (m : ℝ) * (lam * z ^ 2 + 2 * max (c₁ * z) (rpF1 lam z)) := by
      field_simp [ne_of_gt hm0]
    linarith
  have hS2 : rpS2 m lam c₁ m ≤
      2 * c₁ + 2 * (m : ℝ) + (m : ℝ) ^ 2 * F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ)) := by
    unfold rpS2
    have hsum : (∑ k ∈ Finset.range m,
        (lam * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / (m : ℝ) +
          2 * ((k + 2 : ℕ) : ℝ) * max c₁ (rpV1 m lam (k + 1)))) ≤
        2 * (m : ℝ) + (m : ℝ) ^ 2 *
          (F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ)) - F2 (((0 + 2 : ℕ) : ℝ) / (m : ℝ))) := by
      calc
        _ ≤ ∑ k ∈ Finset.range m,
              (2 + (m : ℝ) ^ 2 * (F2 (((k + 3 : ℕ) : ℝ) / (m : ℝ)) -
                F2 (((k + 2 : ℕ) : ℝ) / (m : ℝ)))) := Finset.sum_le_sum hterm
        _ = (∑ _k ∈ Finset.range m, (2 : ℝ)) +
              (m : ℝ) ^ 2 * ∑ k ∈ Finset.range m,
                (F2 ((((k + 1) + 2 : ℕ) : ℝ) / (m : ℝ)) -
                  F2 (((k + 2 : ℕ) : ℝ) / (m : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (m : ℝ) + (m : ℝ) ^ 2 *
              (F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ)) - F2 (((0 + 2 : ℕ) : ℝ) / (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.sum_range_sub (fun k ↦ F2 (((k + 2 : ℕ) : ℝ) / (m : ℝ)))]
            ring
    have hF0 : 0 ≤ F2 (((0 + 2 : ℕ) : ℝ) / (m : ℝ)) := hF2_nonneg _ (by positivity)
    nlinarith
  have hden_ge : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hS2_nonneg : 0 ≤ 2 * c₁ + 2 * (m : ℝ) + (m : ℝ) ^ 2 * F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ)) := by
    have := hF2_nonneg (((m + 2 : ℕ) : ℝ) / (m : ℝ)) (by positivity)
    positivity
  unfold rpV2
  calc
    rpS2 m lam c₁ m / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
        ≤ (2 * c₁ + 2 * (m : ℝ) + (m : ℝ) ^ 2 * F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ))) /
            (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
          gcongr
    _ ≤ (2 * c₁ + 2 * (m : ℝ) + (m : ℝ) ^ 2 * F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ))) /
          ((m : ℝ) ^ 2) := by
          exact div_le_div_of_nonneg_left hS2_nonneg (sq_pos_of_pos hm0) hden_ge
    _ = F2 (((m + 2 : ℕ) : ℝ) / (m : ℝ)) + (2 * c₁ + 2 * (m : ℝ)) / ((m : ℝ) ^ 2) := by
          field_simp [ne_of_gt hm0]
          ring

/-- Elementary finite-`m` Bernoulli lower bound on the unlikely-agent offline expectation:
`(1 - (1 - 1/m²)^m) * (λ m) + (1 - 1/m²)^m * c ≥ (λ + c) - (λ + c) / m` for `m ≥ 1`. -/
theorem bernoulli_offline_lower_bound {m : ℕ} (hm : 1 ≤ m) {lam c : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    (lam + c) - (lam + c) / (m : ℝ) ≤
      (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lam * (m : ℝ)) +
        (1 - 1 / ((m : ℝ) ^ 2)) ^ m * c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
  have hx1 : 1 / ((m : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hm_pos)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  -- Lower bound `(1 - 1/m²)^m ≥ 1 - 1/m` via Bernoulli's inequality.
  have hlow : 1 - 1 / (m : ℝ) ≤ (1 - 1 / ((m : ℝ) ^ 2)) ^ m := by
    have hbern := one_add_mul_le_pow (a := -(1 / ((m : ℝ) ^ 2))) (by linarith) m
    have hmul : (m : ℝ) * -(1 / ((m : ℝ) ^ 2)) = -(1 / (m : ℝ)) := by
      field_simp [ne_of_gt hm_pos]
    rw [hmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hbern
    exact hbern
  -- Upper bound `(1 - 1/m²)^m ≤ 1 / (1 + 1/m)` via `(1 - x)^m (1 + m x) ≤ (1 - x²)^m ≤ 1`.
  have hup : (1 - 1 / ((m : ℝ) ^ 2)) ^ m ≤ 1 / (1 + 1 / (m : ℝ)) := by
    have hden_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hbern2 : 1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2)) ≤ (1 + 1 / ((m : ℝ) ^ 2)) ^ m :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / ((m : ℝ) ^ 2)) m
    have hmul2 : (m : ℝ) * (1 / ((m : ℝ) ^ 2)) = 1 / (m : ℝ) := by
      field_simp [ne_of_gt hm_pos]
    rw [hmul2] at hbern2
    have hpow_nonneg : 0 ≤ (1 - 1 / ((m : ℝ) ^ 2)) ^ m := pow_nonneg (by linarith) m
    have hprod : (1 - 1 / ((m : ℝ) ^ 2)) ^ m * (1 + 1 / ((m : ℝ) ^ 2)) ^ m ≤ 1 := by
      rw [← mul_pow]
      have hbase : (1 - 1 / ((m : ℝ) ^ 2)) * (1 + 1 / ((m : ℝ) ^ 2)) ≤ 1 := by
        nlinarith [sq_nonneg (1 / ((m : ℝ) ^ 2))]
      have hbase0 : 0 ≤ (1 - 1 / ((m : ℝ) ^ 2)) * (1 + 1 / ((m : ℝ) ^ 2)) := by
        nlinarith
      exact pow_le_one₀ hbase0 hbase
    exact le_trans (mul_le_mul_of_nonneg_left hbern2 hpow_nonneg) hprod
  have hfirst : lam - lam / (m : ℝ) ≤ (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lam * (m : ℝ)) := by
    have h1 : 1 - 1 / (1 + 1 / (m : ℝ)) ≤ 1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m := by linarith
    have h2 : (1 - 1 / (1 + 1 / (m : ℝ))) * (m : ℝ) = (m : ℝ) / ((m : ℝ) + 1) := by
      have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hne2 : (m : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    have h3 : 1 - 1 / (m : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hsub : (1 - 1 / (m : ℝ)) * ((m : ℝ) + 1) = (m : ℝ) - 1 / (m : ℝ) := by
        field_simp [hne1]; ring
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith
    have h4 : 1 - 1 / (m : ℝ) ≤ (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hm_pos)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hlam
    have h6 : lam * (1 - 1 / (m : ℝ)) = lam - lam / (m : ℝ) := by ring
    linarith
  have hsecond : c - c / (m : ℝ) ≤ (1 - 1 / ((m : ℝ) ^ 2)) ^ m * c := by
    have h1 := mul_le_mul_of_nonneg_right hlow hc
    have h2 : (1 - 1 / (m : ℝ)) * c = c - c / (m : ℝ) := by ring
    linarith
  have hdiv : (lam + c) / (m : ℝ) = lam / (m : ℝ) + c / (m : ℝ) := add_div _ _ _
  linarith

/-- Joint expectation over `m` i.i.d. `bernoulliPMF p` variables for a function taking value `b`
when all variables are `false` and `a` otherwise. -/
theorem sum_jointDist_bernoulli_ite (m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (a b : ℝ≥0∞) :
    (∑ z : Fin m → Bool,
      jointDist (fun _ : Fin m ↦ bernoulliPMF p hp) z *
        (if z = (fun _ ↦ false) then b else a)) =
    ((1 - p : ℝ≥0) : ℝ≥0∞) ^ m * b +
      ENNReal.ofReal (1 - ((1 - p : ℝ≥0) : ℝ) ^ m) * a := by
  let μ : Fin m → PMF Bool := fun _ ↦ bernoulliPMF p hp
  let z0 : Fin m → Bool := fun _ ↦ false
  have hz0 : jointDist μ z0 = ((1 - p : ℝ≥0) : ℝ≥0∞) ^ m := by
    rw [jointDist_apply]
    simp [μ, z0, bernoulliPMF_apply]
  have htot : (∑ z : Fin m → Bool, jointDist μ z) = 1 := by
    have h := PMF.tsum_coe (jointDist μ)
    rwa [tsum_fintype] at h
  have hrest : (∑ z ∈ Finset.univ.erase z0, jointDist μ z) =
      ENNReal.ofReal (1 - ((1 - p : ℝ≥0) : ℝ) ^ m) := by
    have hadd := Finset.add_sum_erase Finset.univ (fun z ↦ jointDist μ z) (Finset.mem_univ z0)
    rw [htot, hz0] at hadd
    have hle1 : ((1 - p : ℝ≥0) : ℝ) ≤ 1 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2
      rw [NNReal.coe_sub hp]; push_cast; linarith
    have hpow_le : ((1 - p : ℝ≥0) : ℝ) ^ m ≤ 1 := pow_le_one₀ (1 - p).2 hle1
    have hpow_coe : ((1 - p : ℝ≥0) : ℝ≥0∞) ^ m = ENNReal.ofReal (((1 - p : ℝ≥0) : ℝ) ^ m) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    have hsum_eq : (∑ z ∈ Finset.univ.erase z0, jointDist μ z) +
        ENNReal.ofReal (((1 - p : ℝ≥0) : ℝ) ^ m) =
        ENNReal.ofReal (1 - ((1 - p : ℝ≥0) : ℝ) ^ m) +
        ENNReal.ofReal (((1 - p : ℝ≥0) : ℝ) ^ m) := by
      have hrhs : ENNReal.ofReal (1 - ((1 - p : ℝ≥0) : ℝ) ^ m) +
          ENNReal.ofReal (((1 - p : ℝ≥0) : ℝ) ^ m) = 1 := by
        calc
          ENNReal.ofReal (1 - ((1 - p : ℝ≥0) : ℝ) ^ m) +
              ENNReal.ofReal (((1 - p : ℝ≥0) : ℝ) ^ m)
              = ENNReal.ofReal ((1 - ((1 - p : ℝ≥0) : ℝ) ^ m) +
                  ((1 - p : ℝ≥0) : ℝ) ^ m) :=
                (ENNReal.ofReal_add (sub_nonneg.mpr hpow_le) (by positivity)).symm
          _ = 1 := by simp
      rw [hrhs, add_comm, ← hpow_coe]
      exact hadd
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsum_eq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have hz0_eq : (if z0 = (fun _ ↦ false) then b else a) = b := by simp [z0]
  rw [hz0_eq, hz0]
  congr 1
  have hcongr : (∑ z ∈ Finset.univ.erase z0,
      jointDist μ z * (if z = z0 then b else a)) =
      ∑ z ∈ Finset.univ.erase z0, jointDist μ z * a := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp [Finset.ne_of_mem_erase hz]
  rw [hcongr, ← Finset.sum_mul, hrest]

/-- Unlikely-agent step bound used across Sections 4 and 5:
`(1/m²) * max(λ m, V) + (1 - 1/m²) * V ≤ λ / m + V` in `ℝ≥0∞` via `ENNReal.ofReal`. -/
theorem unlikely_step_bound {m : ℕ} (hm : 1 ≤ m) {lam V : ℝ}
    (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (hinv_le : ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) ≤ 1)
    {act inact : ℝ≥0∞}
    (hact : act ≤ ENNReal.ofReal (lam * (m : ℝ) + V))
    (hinact : inact ≤ ENNReal.ofReal V) :
    (((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2) : ℝ≥0) : ℝ≥0∞) * act +
      (((1 - (1 : ℝ≥0) / ((m : ℝ≥0) ^ 2) : ℝ≥0) : ℝ≥0∞)) * inact ≤
      ENNReal.ofReal (lam / (m : ℝ) + V) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_coe : (((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (1 / ((m : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  have h1p_coe : (((1 - (1 : ℝ≥0) / ((m : ℝ≥0) ^ 2) : ℝ≥0) : ℝ≥0∞)) =
      ENNReal.ofReal (1 - 1 / ((m : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hinv_le]; push_cast; rfl
  have hp_le1 : 1 / ((m : ℝ) ^ 2) ≤ 1 := by exact_mod_cast hinv_le
  calc
    _ ≤ ENNReal.ofReal (1 / ((m : ℝ) ^ 2)) * ENNReal.ofReal (lam * (m : ℝ) + V) +
          ENNReal.ofReal (1 - 1 / ((m : ℝ) ^ 2)) * ENNReal.ofReal V := by
        rw [hp_coe, h1p_coe]; gcongr
    _ = ENNReal.ofReal ((1 / ((m : ℝ) ^ 2)) * (lam * (m : ℝ) + V) +
          (1 - 1 / ((m : ℝ) ^ 2)) * V) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (lam / (m : ℝ) + V) := by
        congr 1
        have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        field_simp [hne]
        ring


/-- Mapping a pure `PMF` gives a pure `PMF`. -/
theorem pmf_map_pure {α β : Type*} (g : α → β) (x : α) :
    (PMF.pure x).map g = PMF.pure (g x) := by
  ext y
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [PMF.pure_apply]
  · intro b hb; simp [PMF.pure_apply, hb]

/-- If no edge of `G` is available in `hist`, every online algorithm earns `0` future weight. -/
theorem expectedWeightUniformSub_eq_zero_of_no_edge {V A : Type*} [DecidableEq A]
    {G : SimpleGraph V} (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A)
    (S : Finset A) (hist : History G A)
    (hno : ∀ e : G.edgeSet, ¬ EdgeAvailable hist e) :
    expectedWeightUniformSub D alg S hist = 0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S hist with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [expectedWeightUniformSub_eq_step _ _ hne hist]
      refine nonpos_iff_eq_zero.mp ?_
      have hzero : ∀ a ∈ S,
          (∑' w, D a w * ∑' c, alg.choose hist a w c *
            (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
              expectedWeightUniformSub D alg (S.erase a) ((a, w, c) :: hist))) ≤ 0 := by
        intro a ha
        have hcard : (S.erase a).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
        calc
          _ ≤ ∑' w, D a w * (0 : ℝ≥0∞) := by
              refine tsum_le_tsum fun w ↦ ?_; gcongr
              refine tsum_choose_le alg hist a w _ 0 ?_ (fun e he ↦ (hno e he).elim)
              have hno' : ∀ e : G.edgeSet, ¬ EdgeAvailable ((a, w, none) :: hist) e := by
                intro e he; rw [edgeAvailable_cons] at he; exact hno e he.2
              rw [ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist) hno' rfl]
          _ = 0 := by simp
      calc
        _ ≤ ((S.card : ℝ≥0∞)⁻¹) * ∑ _a ∈ S, (0 : ℝ≥0∞) := by
            gcongr with a ha; exact hzero a ha
        _ = 0 := by simp

end RollingParticleEngine

/-! ### Section 4 Warm-Up: Single-Choice Prophet-Secretary (`√3 - 1`) -/

section SingleChoiceWarmup

/-- Single-edge graph `K₂` on `Fin 2`, modelling single-choice prophet secretary (`sec:rolling`). -/
@[expose] def singleEdgeGraph : SimpleGraph (Fin 2) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

instance instDecidableRelSingleEdgeGraph : DecidableRel singleEdgeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- The unique edge `{0, 1}` of `singleEdgeGraph`. -/
@[expose] def theSingleEdge : singleEdgeGraph.edgeSet :=
  ⟨s(0, 1), by decide⟩

private theorem singleEdgeGraph_edge_eq (e : singleEdgeGraph.edgeSet) : e = theSingleEdge := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    · exfalso; revert hs; decide
    · apply Subtype.ext; change s(0, 1) = s(0, 1); rfl
    · apply Subtype.ext; change s(1, 0) = s(0, 1); decide
    · exfalso; revert hs; decide

/-- Agent weight distribution for the Section 4 single-choice prophet-secretary instance with
`m ≥ 1` unlikely agents and parameter `λ ≥ 1`. -/
noncomputable def psSingleDist (m : ℕ) (hm : 1 ≤ m) (lam : ℝ≥0) :
    Fin (m + 1) → PMF (WeightFn singleEdgeGraph) :=
  let p : ℝ≥0 := 1 / ((m : ℝ≥0) ^ 2)
  have hp : p ≤ 1 := by
    dsimp only [p]; rw [← NNReal.coe_le_coe]; push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_one (by positivity)]; nlinarith
  Fin.cases (PMF.pure (singleEdgeWeight theSingleEdge 1))
    (fun _ ↦ twoPointPMF p hp (singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0))) 0)

private theorem psSingleDist_online_sub_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0}
    (alg : OnlineAlgorithm singleEdgeGraph (Fin (m + 1))) (S : Finset (Fin (m + 1)))
    (hist : History singleEdgeGraph (Fin (m + 1))) :
    expectedWeightUniformSub (psSingleDist m hm lam) alg S hist ≤
      if VertUsed hist 0 then 0
      else if (0 : Fin (m + 1)) ∈ S then
        ENNReal.ofReal (rpV1 m (lam : ℝ) (S.erase 0).card)
      else
        ENNReal.ofReal (rpV0 m (lam : ℝ) S.card) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S hist with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [expectedWeightUniformSub_eq_step _ _ hne hist]
      by_cases h0 : VertUsed hist 0
      · simp only [h0, ↓reduceIte]
        have hzero : ∀ a ∈ S,
            (∑' w, psSingleDist m hm lam a w *
              ∑' c, alg.choose hist a w c *
                (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                  expectedWeightUniformSub (psSingleDist m hm lam) alg (S.erase a)
                    ((a, w, c) :: hist))) ≤ 0 := by
          intro a ha
          have hcard : (S.erase a).card < n := by
            rw [← hn]; exact Finset.card_erase_lt_of_mem ha
          calc
            _ ≤ ∑' w, psSingleDist m hm lam a w * (0 : ℝ≥0∞) := by
                refine tsum_le_tsum fun w ↦ ?_
                gcongr
                refine tsum_choose_le alg hist a w _ 0 ?_ ?_
                · have hih := ih (S.erase a).card hcard (S.erase a) ((a, w, none) :: hist) rfl
                  have hu : VertUsed ((a, w, none) :: hist) 0 := by
                    simpa [vertUsed_cons] using h0
                  simpa [hu] using hih
                · intro e he
                  rw [singleEdgeGraph_edge_eq e] at he
                  exact ((edgeAvailable_iff_not_vertUsed hist theSingleEdge).mp he 0
                    (by decide) h0).elim
            _ = 0 := by simp
        calc
          _ ≤ ((S.card : ℝ≥0∞)⁻¹) * ∑ _a ∈ S, (0 : ℝ≥0∞) := by
              gcongr with a ha; exact hzero a ha
          _ = 0 := by simp
      · simp only [h0, ↓reduceIte]
        have hp : (1 : ℝ≥0) / ((m : ℝ≥0) ^ 2) ≤ 1 := by
          rw [← NNReal.coe_le_coe]; push_cast
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          rw [div_le_one (by positivity)]; nlinarith
        have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        have hinv_coe : ((S.card : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (S.card : ℝ)) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos hScard_pos, ENNReal.ofReal_natCast]
        have hu_taken : ∀ a w, VertUsed ((a, w, some theSingleEdge) :: hist) 0 :=
          fun _ _ ↦ (vertUsed_cons _ _ _ _ _).mpr (Or.inl ⟨theSingleEdge, rfl, by decide⟩)
        by_cases hmem0 : (0 : Fin (m + 1)) ∈ S
        · simp only [hmem0, ↓reduceIte]
          set u := (S.erase 0).card
          have hcardS : S.card = u + 1 := by
            have := Finset.card_erase_add_one hmem0; omega
          -- Bound agent 0 (deterministic weight 1).
          have hagent0 :
              (∑' w, psSingleDist m hm lam 0 w *
                ∑' c, alg.choose hist 0 w c *
                  (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psSingleDist m hm lam) alg (S.erase 0)
                      ((0, w, c) :: hist))) ≤
              ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) := by
            have hd0 : psSingleDist m hm lam 0 = PMF.pure (singleEdgeWeight theSingleEdge 1) := by
              simp [psSingleDist]
            rw [hd0, tsum_pure_mul]
            refine tsum_choose_le alg hist 0 _ _ _ ?_ ?_
            · have hcard : (S.erase 0).card < n := by
                rw [← hn]; exact Finset.card_erase_lt_of_mem hmem0
              have hih := ih (S.erase 0).card hcard (S.erase 0)
                ((0, singleEdgeWeight theSingleEdge 1, none) :: hist) rfl
              have hu : ¬ VertUsed ((0, singleEdgeWeight theSingleEdge 1, none) :: hist) 0 := by
                simpa [vertUsed_cons] using h0
              have h0not : (0 : Fin (m + 1)) ∉ S.erase 0 := Finset.notMem_erase 0 S
              simp only [hu, h0not, ↓reduceIte] at hih
              exact le_trans hih (ENNReal.ofReal_le_ofReal (le_max_right _ _))
            · intro e _
              rw [singleEdgeGraph_edge_eq e]
              have hcard : (S.erase 0).card < n := by
                rw [← hn]; exact Finset.card_erase_lt_of_mem hmem0
              have hih := ih (S.erase 0).card hcard (S.erase 0)
                ((0, singleEdgeWeight theSingleEdge 1, some theSingleEdge) :: hist) rfl
              simp only [hu_taken, ↓reduceIte, nonpos_iff_eq_zero] at hih
              rw [hih, add_zero, singleEdgeWeight_self]
              simp
          -- Bound each unlikely agent `a ∈ S.erase 0`.
          by_cases hu0 : u = 0
          · have hSeq : S = {0} := by
              have h0e : S.erase 0 = ∅ := Finset.card_eq_zero.mp hu0
              exact Finset.eq_singleton_iff_unique_mem.mpr
                ⟨hmem0, fun x hx ↦ by
                  by_contra hne0
                  exact Finset.notMem_empty x (h0e ▸ Finset.mem_erase.mpr ⟨hne0, hx⟩)⟩
            rw [hu0, rpV1_zero, hSeq]
            simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton]
            have hmax1 : max (1 : ℝ) (rpV0 m (lam : ℝ) 0) = 1 := by
              simp [rpV0]
            rw [← hSeq]
            rw [hu0, hmax1] at hagent0
            exact hagent0
          · obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero hu0
            have hagentU : ∀ a ∈ S.erase 0,
                (∑' w, psSingleDist m hm lam a w *
                  ∑' c, alg.choose hist a w c *
                    (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                      expectedWeightUniformSub (psSingleDist m hm lam) alg (S.erase a)
                        ((a, w, c) :: hist))) ≤
                ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u') := by
              intro a ha
              have hane0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
              have haS : a ∈ S := Finset.mem_of_mem_erase ha
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hane0
              have hcard : (S.erase j.succ).card < n := by
                rw [← hn]; exact Finset.card_erase_lt_of_mem haS
              have h0in : (0 : Fin (m + 1)) ∈ S.erase j.succ :=
                Finset.mem_erase.mpr ⟨hane0.symm, hmem0⟩
              have hcard_er : ((S.erase j.succ).erase 0).card = u' := by
                rw [Finset.erase_right_comm, Finset.card_erase_of_mem ha]; omega
              have hdj : psSingleDist m hm lam j.succ =
                  twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                    (singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0))) 0 := by
                simp [psSingleDist]
              rw [hdj, tsum_twoPointPMF_mul]
              refine unlikely_step_bound hm lam.2 (rpV1_nonneg lam.2 u') hp ?_ ?_
              · refine tsum_choose_le alg hist j.succ _ _ _ ?_ ?_
                · have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                    ((j.succ, singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0)), none) :: hist) rfl
                  have hu : ¬ VertUsed ((j.succ,
                      singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0)), none) :: hist) 0 := by
                    simpa [vertUsed_cons] using h0
                  simp only [hu, h0in, hcard_er, ↓reduceIte] at hih
                  exact le_trans hih (ENNReal.ofReal_le_ofReal
                    (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
                · intro e _
                  rw [singleEdgeGraph_edge_eq e]
                  have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                    ((j.succ, singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0)),
                      some theSingleEdge) :: hist) rfl
                  simp only [hu_taken, ↓reduceIte, nonpos_iff_eq_zero] at hih
                  rw [hih, add_zero, singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                  simp only [NNReal.coe_mul, NNReal.coe_natCast]
                  exact ENNReal.ofReal_le_ofReal
                    (le_add_of_nonneg_right (rpV1_nonneg (NNReal.coe_nonneg lam) u'))
              · refine tsum_choose_le alg hist j.succ 0 _ _ ?_ ?_
                · have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                    ((j.succ, 0, none) :: hist) rfl
                  have hu : ¬ VertUsed ((j.succ, 0, none) :: hist) 0 := by
                    simpa [vertUsed_cons] using h0
                  simp only [hu, h0in, hcard_er, ↓reduceIte] at hih
                  exact hih
                · intro e _
                  rw [singleEdgeGraph_edge_eq e]
                  have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                    ((j.succ, 0, some theSingleEdge) :: hist) rfl
                  simp only [hu_taken, ↓reduceIte, nonpos_iff_eq_zero] at hih
                  simp [hih]
            rw [← Finset.add_sum_erase _ _ hmem0]
            calc
              ((S.card : ℝ≥0∞)⁻¹) * (_ + _)
                  ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                      (ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) +
                        ∑ _a ∈ S.erase 0,
                          ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u')) := by
                    rw [hinv_coe]; gcongr with a ha; exact hagentU a ha
              _ = ENNReal.ofReal (rpV1 m (lam : ℝ) u) := by
                    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                      ← ENNReal.ofReal_mul (Nat.cast_nonneg (S.erase 0).card)]
                    have hadd_ofReal :
                        ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u)) +
                          ENNReal.ofReal (((S.erase 0).card : ℝ) *
                            ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u')) =
                        ENNReal.ofReal (max 1 (rpV0 m (lam : ℝ) u) +
                          ((S.erase 0).card : ℝ) *
                            ((lam : ℝ) / (m : ℝ) + rpV1 m (lam : ℝ) u')) :=
                      (ENNReal.ofReal_add (by positivity)
                        (mul_nonneg (Nat.cast_nonneg _)
                          (add_nonneg (by positivity)
                            (rpV1_nonneg (NNReal.coe_nonneg lam) u')))).symm
                    rw [hadd_ofReal, ← ENNReal.ofReal_mul (by positivity)]
                    congr 1
                    have hcard_er0 : (S.erase 0).card = u'.succ := hu'
                    rw [hu', rpV1_succ, hcardS, hcard_er0, hu']
                    have hpos : (0 : ℝ) < ((u' + 2 : ℕ) : ℝ) := by positivity
                    push_cast
                    field_simp [ne_of_gt hpos]
                    ring
        · simp only [hmem0, ↓reduceIte]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
          have hagentU : ∀ a ∈ S,
              (∑' w, psSingleDist m hm lam a w *
                ∑' c, alg.choose hist a w c *
                  (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                    expectedWeightUniformSub (psSingleDist m hm lam) alg (S.erase a)
                      ((a, w, c) :: hist))) ≤
              ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV0 m (lam : ℝ) k) := by
            intro a ha
            have hane0 : a ≠ 0 := fun heq ↦ hmem0 (heq ▸ ha)
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hane0
            have hcard : (S.erase j.succ).card < n := by
              rw [← hn]; exact Finset.card_erase_lt_of_mem ha
            have h0not : (0 : Fin (m + 1)) ∉ S.erase j.succ :=
              fun h ↦ hmem0 (Finset.mem_of_mem_erase h)
            have hcard_er : (S.erase j.succ).card = k := by
              rw [Finset.card_erase_of_mem ha, hk]; omega
            have hdj : psSingleDist m hm lam j.succ =
                twoPointPMF ((1 : ℝ≥0) / ((m : ℝ≥0) ^ 2)) hp
                  (singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0))) 0 := by
              simp [psSingleDist]
            rw [hdj, tsum_twoPointPMF_mul]
            refine unlikely_step_bound hm lam.2 (rpV0_nonneg lam.2 k) hp ?_ ?_
            · refine tsum_choose_le alg hist j.succ _ _ _ ?_ ?_
              · have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                  ((j.succ, singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0)), none) :: hist) rfl
                have hu : ¬ VertUsed ((j.succ,
                    singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0)), none) :: hist) 0 := by
                  simpa [vertUsed_cons] using h0
                simp only [hu, h0not, hcard_er, ↓reduceIte] at hih
                exact le_trans hih (ENNReal.ofReal_le_ofReal
                  (le_add_of_nonneg_left (mul_nonneg lam.2 (Nat.cast_nonneg m))))
              · intro e _
                rw [singleEdgeGraph_edge_eq e]
                have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                  ((j.succ, singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0)),
                    some theSingleEdge) :: hist) rfl
                simp only [hu_taken, ↓reduceIte, nonpos_iff_eq_zero] at hih
                rw [hih, add_zero, singleEdgeWeight_self, ← ENNReal.ofReal_coe_nnreal]
                simp only [NNReal.coe_mul, NNReal.coe_natCast]
                exact ENNReal.ofReal_le_ofReal
                  (le_add_of_nonneg_right (rpV0_nonneg (NNReal.coe_nonneg lam) k))
            · refine tsum_choose_le alg hist j.succ 0 _ _ ?_ ?_
              · have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                  ((j.succ, 0, none) :: hist) rfl
                have hu : ¬ VertUsed ((j.succ, 0, none) :: hist) 0 := by
                  simpa [vertUsed_cons] using h0
                simp only [hu, h0not, hcard_er, ↓reduceIte] at hih
                exact hih
              · intro e _
                rw [singleEdgeGraph_edge_eq e]
                have hih := ih (S.erase j.succ).card hcard (S.erase j.succ)
                  ((j.succ, 0, some theSingleEdge) :: hist) rfl
                simp only [hu_taken, ↓reduceIte, nonpos_iff_eq_zero] at hih
                simp [hih]
          calc
            _ ≤ ENNReal.ofReal (1 / (S.card : ℝ)) *
                  ∑ _a ∈ S, ENNReal.ofReal ((lam : ℝ) / (m : ℝ) + rpV0 m (lam : ℝ) k) := by
                rw [hinv_coe]; gcongr with a ha; exact hagentU a ha
            _ = ENNReal.ofReal (rpV0 m (lam : ℝ) n) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hneS : (S.card : ℝ) ≠ 0 := ne_of_gt hScard_pos
                rw [← hn, hk, rpV0_succ (by omega : 0 < m)]
                field_simp [hneS]

private theorem expectedOpt_psSingle_eq {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0} (hlam : 1 ≤ lam) :
    expectedOpt singleEdgeGraph (psSingleDist m hm lam) =
      ENNReal.ofReal ((1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * ((lam : ℝ) * (m : ℝ)) +
        (1 - 1 / ((m : ℝ) ^ 2)) ^ m * 1) := by
  let p : ℝ≥0 := 1 / ((m : ℝ≥0) ^ 2)
  have hp : p ≤ 1 := by
    dsimp only [p]; rw [← NNReal.coe_le_coe]; push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_one (by positivity)]; nlinarith
  let ν : Fin (m + 1) → PMF Bool := Fin.cases (PMF.pure true) (fun _ ↦ bernoulliPMF p hp)
  let f : Fin (m + 1) → Bool → WeightFn singleEdgeGraph :=
    Fin.cases (fun _ ↦ singleEdgeWeight theSingleEdge 1)
      (fun _ b ↦ if b then singleEdgeWeight theSingleEdge (lam * (m : ℝ≥0)) else 0)
  have hdist : psSingleDist m hm lam = fun a ↦ (ν a).map (f a) := by
    funext a
    refine Fin.cases ?_ ?_ a
    · exact (pmf_map_pure (f 0) true).symm
    · intro j
      dsimp only [psSingleDist, ν, f, Fin.cases_succ]
      rw [twoPointPMF_eq]
  rw [hdist, expectedOpt_map, tsum_fintype]
  have hlm_ge : (1 : ℝ≥0) ≤ lam * (m : ℝ≥0) := by
    have hm1 : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
    exact one_le_mul_of_one_le_of_one_le hlam hm1
  -- Restrict sum from `Fin (m + 1) → Bool` to `Fin m → Bool` (fixing coordinate `0` to `true`).
  let emb : (Fin m → Bool) ↪ (Fin (m + 1) → Bool) :=
    { toFun := fun z ↦ Fin.cases true z
      inj' := fun z₁ z₂ h ↦ by
        funext i; have := congrFun h i.succ; simpa using this }
  have hemb : ∀ z a, emb z a = Fin.cases true z a := fun _ _ ↦ rfl
  let F : (Fin (m + 1) → Bool) → ℝ≥0∞ :=
    fun z ↦ jointDist ν z * (optValue singleEdgeGraph (fun a ↦ f a (z a)) : ℝ≥0∞)
  have hsum_img : (∑ z, F z) = ∑ z : Fin m → Bool, F (emb z) := by
    rw [← Finset.sum_map Finset.univ emb F]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hnot ↦ ?_
    by_cases hz0 : z 0 = true
    · exfalso; apply hnot; rw [Finset.mem_map]
      refine ⟨fun i ↦ z i.succ, Finset.mem_univ _, ?_⟩
      funext a; rw [hemb]; refine Fin.cases ?_ ?_ a
      · exact hz0.symm
      · intro i; rfl
    · have hzero : jointDist ν z = 0 := by
        rw [jointDist_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by simp [ν, hz0])
      dsimp only [F]
      rw [hzero, zero_mul]
  change (∑ z, F z) = _
  rw [hsum_img]
  have hopt : ∀ z : Fin m → Bool,
      optValue singleEdgeGraph (fun a ↦ f a (emb z a)) =
        if z = (fun _ ↦ false) then 1 else lam * (m : ℝ≥0) := by
    intro z
    refine optValue_eq_of_exists _ ?_ ?_
    · intro M hM
      have huniq : ∀ a b, M a = some theSingleEdge → M b = some theSingleEdge → a = b := by
        intro a b ha hb
        by_contra hne
        exact hM a b hne _ _ ha hb 0 (by decide) (by decide)
      by_cases hex : ∃ a, M a = some theSingleEdge
      · rcases hex with ⟨a, ha⟩
        have hsumM : allocationWeight (fun x ↦ f x (emb z x)) M =
            f a (emb z a) theSingleEdge := by
          rw [allocationWeight_eq_sum]
          rw [Finset.sum_eq_single a]
          · simp [ha]
          · intro b _ hba
            cases hMb : M b with
            | none => simp
            | some e =>
              rw [singleEdgeGraph_edge_eq e] at hMb
              exact (hba (huniq b a hMb ha)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsumM]
        refine Fin.cases ?_ ?_ a
        · simp only [hemb, Fin.cases_zero, f, singleEdgeWeight_self]
          split_ifs
          · exact le_rfl
          · exact hlm_ge
        · intro j
          simp only [hemb, Fin.cases_succ, f]
          by_cases hzj : z j = true
          · have hne : z ≠ (fun _ ↦ false) := fun h ↦ by simp [h] at hzj
            simp [hzj, hne]
          · simp [hzj]
      · push Not at hex
        have hsum0 : allocationWeight (fun x ↦ f x (emb z x)) M = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          cases hMb : M b with
          | none => simp
          | some e =>
            rw [singleEdgeGraph_edge_eq e] at hMb
            exact (hex b hMb).elim
        rw [hsum0]
        exact zero_le
    · by_cases hz : z = (fun _ ↦ false)
      · refine ⟨fun a ↦ if a = 0 then some theSingleEdge else none, ?_, ?_⟩
        · intro a₁ a₂ hne e₁ e₂ h₁ h₂
          dsimp only at h₁ h₂
          by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
          · exact (hne (h1.trans h2.symm)).elim
          · simp [h2] at h₂
          · simp [h1] at h₁
          · simp [h1] at h₁
        · simp only [hz, ↓reduceIte, allocationWeight_eq_sum]
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [hemb, f]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · have hex : ∃ j : Fin m, z j = true := by
          by_contra hall
          push Not at hall
          apply hz; funext j; exact Bool.eq_false_iff.mpr (hall j)
        rcases hex with ⟨j, hj⟩
        refine ⟨fun a ↦ if a = j.succ then some theSingleEdge else none, ?_, ?_⟩
        · intro a₁ a₂ hne e₁ e₂ h₁ h₂
          dsimp only at h₁ h₂
          by_cases h1 : a₁ = j.succ <;> by_cases h2 : a₂ = j.succ
          · exact (hne (h1.trans h2.symm)).elim
          · simp [h2] at h₂
          · simp [h1] at h₁
          · simp [h1] at h₁
        · simp only [hz, ↓reduceIte, allocationWeight_eq_sum]
          rw [Finset.sum_eq_single j.succ]
          · simp [hemb, f, hj]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
  have hterm : ∀ z : Fin m → Bool,
      F (emb z) = jointDist (fun _ : Fin m ↦ bernoulliPMF p hp) z *
        (if z = (fun _ ↦ false) then (1 : ℝ≥0∞) else ((lam * (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
    intro z
    dsimp only [F]
    rw [hopt z]
    congr 1
    · rw [jointDist_apply, jointDist_apply, Fin.prod_univ_succ]
      simp [hemb, ν]
    · split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_jointDist_bernoulli_ite m p hp]
  have h1p_coe : ((1 - p : ℝ≥0) : ℝ) = 1 - 1 / ((m : ℝ) ^ 2) := by
    rw [NNReal.coe_sub hp]; push_cast [p]; rfl
  have h1p_nonneg : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) ^ 2) := h1p_coe ▸ (1 - p).2
  have h1p_le : (1 : ℝ) - 1 / ((m : ℝ) ^ 2) ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ 2) by positivity]
  have hpow_le1 : (1 - 1 / ((m : ℝ) ^ 2)) ^ m ≤ 1 := pow_le_one₀ h1p_nonneg h1p_le
  rw [h1p_coe, mul_one, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (sub_nonneg.mpr hpow_le1),
    ← ENNReal.ofReal_add (NNReal.coe_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hpow_le1) (by positivity))]
  congr 1
  push_cast [h1p_coe]
  ring

/-- **Section 4 warm-up** (`sec:rolling`): single-choice prophet-secretary upper bound of
`√3 - 1` (`≈ 0.73205`). -/
theorem section4_single_choice_prophet_secretary_bound {γ : ℝ} (hγ : Real.sqrt 3 - 1 < γ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (lam : ℝ≥0),
      0 < expectedOpt singleEdgeGraph (psSingleDist m hm lam) ∧
      expectedOpt singleEdgeGraph (psSingleDist m hm lam) ≠ ⊤ ∧
      ∀ alg : OnlineAlgorithm singleEdgeGraph (Fin (m + 1)),
        expectedWeightRandomOrder (psSingleDist m hm lam) alg <
          ENNReal.ofReal γ * expectedOpt singleEdgeGraph (psSingleDist m hm lam) := by
  let lamR : ℝ := (1 + Real.sqrt 3) / 2
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlamR_ge1 : 1 ≤ lamR := by
    dsimp only [lamR]
    have : 1 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hratio_eq : (lamR + 1 / (2 * lamR)) / (lamR + 1) = Real.sqrt 3 - 1 := by
    dsimp only [lamR]
    have hne1 : 1 + Real.sqrt 3 ≠ 0 := by linarith
    have hne2 : (1 + Real.sqrt 3) / 2 + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    nlinarith [hs3_sq]
  have hγpos : 0 < γ := by
    have : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hgap : 0 < γ * (lamR + 1) - (lamR + 1 / (2 * lamR)) := by
    have hlt : (lamR + 1 / (2 * lamR)) / (lamR + 1) < γ := hratio_eq ▸ hγ
    have h1 := (div_lt_iff₀ (by linarith)).mp hlt
    linarith
  let C : ℝ := (3 * lamR + 1) + γ * (lamR + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (γ * (lamR + 1) - (lamR + 1 / (2 * lamR))))
  let m : ℕ := max 1 N
  have hm : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let lam : ℝ≥0 := ⟨lamR, by linarith⟩
  have hlam1 : 1 ≤ lam := hlamR_ge1
  have hopt_low : (lamR + 1) - (lamR + 1) / (m : ℝ) ≤
      (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lamR * (m : ℝ)) +
        (1 - 1 / ((m : ℝ) ^ 2)) ^ m * 1 :=
    bernoulli_offline_lower_bound hm (by linarith) zero_le_one
  have hopt_pos : 0 < (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lamR * (m : ℝ)) +
      (1 - 1 / ((m : ℝ) ^ 2)) ^ m * 1 := by
    have hm_ge2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : 0 < (1 - 1 / ((m : ℝ) ^ 2)) ^ m * 1 ∨ 1 = m := by
      by_cases h : m = 1
      · right; exact h.symm
      · left
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        have : 0 < 1 - 1 / ((m : ℝ) ^ 2) := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hm_pos)]; nlinarith
        positivity
    rcases h1 with hpos | hm1
    · have hpow_le : (1 - 1 / ((m : ℝ) ^ 2)) ^ m ≤ 1 := by
        refine pow_le_one₀ ?_ (by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ 2) by positivity])
        rw [sub_nonneg, div_le_one (sq_pos_of_pos hm_pos)]; nlinarith
      have hterm1 : 0 ≤ (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lamR * (m : ℝ)) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    · rw [← hm1]; norm_num; linarith
  refine ⟨m, hm, lam, ?_, ?_, ?_⟩
  · rw [expectedOpt_psSingle_eq hm hlam1]
    exact ENNReal.ofReal_pos.mpr hopt_pos
  · rw [expectedOpt_psSingle_eq hm hlam1]
    exact ENNReal.ofReal_ne_top
  · intro alg
    rw [expectedWeightRandomOrder_eq_uniformSub_univ, expectedOpt_psSingle_eq hm hlam1,
      ← ENNReal.ofReal_mul (le_of_lt hγpos)]
    have hsub := psSingleDist_online_sub_le (lam := lam) hm alg Finset.univ []
    have h0not : ¬ VertUsed ([] : History singleEdgeGraph (Fin (m + 1))) 0 := not_vertUsed_nil 0
    have h0in : (0 : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ 0
    have hcard : ((Finset.univ : Finset (Fin (m + 1))).erase 0).card = m := by
      rw [Finset.card_erase_of_mem h0in, Finset.card_univ, Fintype.card_fin]; omega
    simp only [h0not, h0in, hcard, ↓reduceIte] at hsub
    refine lt_of_le_of_lt hsub ?_
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγpos hopt_pos)).mpr ?_
    have hlam_coe : (lam : ℝ) = lamR := rfl
    rw [hlam_coe]
    have hv1 := rpV1_self_le (by omega : 0 < m) hlamR_ge1
    have hm_gt : C / (γ * (lamR + 1) - (lamR + 1 / (2 * lamR))) < (m : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
    have hCm : C < (m : ℝ) * (γ * (lamR + 1) - (lamR + 1 / (2 * lamR))) :=
      (div_lt_iff₀ hgap).mp hm_gt
    have hCdiv : C / (m : ℝ) < γ * (lamR + 1) - (lamR + 1 / (2 * lamR)) :=
      (div_lt_iff₀' hm_pos).mpr hCm
    have hCeq : C / (m : ℝ) = (3 * lamR + 1) / (m : ℝ) + γ * ((lamR + 1) / (m : ℝ)) := by
      dsimp only [C]; ring
    nlinarith

end SingleChoiceWarmup

end Papers.arxiv_2410_12756

end
