module

/- Source paper attribution (adapted work):
   Adapted from: N. M. Markovich and M. Vaičiulis, "Investigation of triangle counts in graphs
   evolved by uniform clustering attachment", arXiv:2401.11548 (arXiv:2401.11548v1),
   https://arxiv.org/abs/2401.11548. Copyright (c) 2024 N. M. Markovich and M. Vaičiulis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   disclaimer of warranties). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_11548.StepProbability

/-!
# Uniform Clustering Attachment: Pairwise Negative Correlation and Cylinder-Law Bridge

Probabilistic core for infinite triangle creation in uniform clustering attachment
($\epsilon = 0$, $m = 2$, $f(x) = \mathbf{1}_{x > 0}$): backward Markov covariance induction
`caCovSurplus_nonneg` and the pure-birth cylinder-law bridge `HasPureBirthCylinderLaw`.

## Main declarations

- `Papers.arxiv_2401_11548.caIterProb`, `Papers.arxiv_2401_11548.caIterDiff`,
  `Papers.arxiv_2401_11548.caCovSurplus`, `Papers.arxiv_2401_11548.caCovSurplus_nonneg`
- `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.measureReal_eq_caIterProb`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.caStepProb_le_measureReal`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.caStepProb_lt_measureReal`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.cond_eq_caStepProb`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.cond_lt_measureReal`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.measureReal_mul_sub_inter_eq`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.pairwise_neg_corr`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.measure_limsup_eq_one`,
  `Papers.arxiv_2401_11548.HasPureBirthCylinderLaw.sum_measureReal_gt_log`

## Source correspondence (`CA-08.tex`, `arXiv:2401.11548v1`)

- Lemma 2: `HasPureBirthCylinderLaw.caStepProb_le_measureReal`,
  `HasPureBirthCylinderLaw.caStepProb_lt_measureReal`,
  `HasPureBirthCylinderLaw.cond_lt_measureReal`.
- Lemma 4: `caCovSurplus_nonneg`,
  `HasPureBirthCylinderLaw.measureReal_mul_sub_inter_eq`,
  `HasPureBirthCylinderLaw.pairwise_neg_corr`, `HasPureBirthCylinderLaw.pairwise_neg_corr_measure`.
- Corollary 2, Theorem 1: `HasPureBirthCylinderLaw.measure_limsup_eq_one`,
  `HasPureBirthCylinderLaw.ae_frequently_mem`, `HasPureBirthCylinderLaw.sum_measureReal_gt_log`.

## Formalization Notes

- Lemma 2: at $n = 2$, $e_1 = v_1(v_1 - 1)/2$, $P(B_1) = 1$ and
  $P(B_2) = P(B_2 \mid B_1) = p_2(G_1)$ hold with equality; strict inequality holds for $n \ge 3$
  and at $n = 2$ when $e_1 < v_1(v_1 - 1)/2$.
- Lemma 4 (Eq. (21)): omits $P(B_n)^{-1}$ and includes an extraneous $B_n^c$ sum;
  the conclusion holds via `caCovSurplus`.
-/

public section

namespace Papers.arxiv_2401_11548

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section BackwardCovariance

/-- Iterated pure-birth Markov transition probability: `caIterProb v₁ e₁ r s` is the probability
that a birth occurs at step `r + 1` given `s` prior births. -/
@[expose] noncomputable def caIterProb (v₁ e₁ : ℕ) : ℕ → ℕ → ℝ
  | 0, s => caStepProb v₁ e₁ s
  | r + 1, s => caStepProb v₁ e₁ s * caIterProb v₁ e₁ r (s + 1) +
      (1 - caStepProb v₁ e₁ s) * caIterProb v₁ e₁ r s

/-- Definitional base case for `ProbabilityTheory.caIterProb`. -/
@[simp, grind =] lemma caIterProb_zero (v₁ e₁ s : ℕ) : caIterProb v₁ e₁ 0 s = caStepProb v₁ e₁ s :=
  rfl

/-- Definitional recurrence step for `ProbabilityTheory.caIterProb`. -/
@[simp, grind =] lemma caIterProb_succ (v₁ e₁ r s : ℕ) : caIterProb v₁ e₁ (r + 1) s =
    caStepProb v₁ e₁ s * caIterProb v₁ e₁ r (s + 1) +
      (1 - caStepProb v₁ e₁ s) * caIterProb v₁ e₁ r s := rfl

/-- Forward state difference `caIterProb v₁ e₁ r s - caIterProb v₁ e₁ r (s + 1)`. -/
@[expose] noncomputable def caIterDiff (v₁ e₁ r s : ℕ) : ℝ :=
  caIterProb v₁ e₁ r s - caIterProb v₁ e₁ r (s + 1)

/-- Definitional unfolding of `ProbabilityTheory.caIterDiff`. -/
lemma caIterDiff_def (v₁ e₁ r s : ℕ) :
    caIterDiff v₁ e₁ r s = caIterProb v₁ e₁ r s - caIterProb v₁ e₁ r (s + 1) := rfl

/-- Base case `r = 0` for `ProbabilityTheory.caIterDiff`. -/
@[simp, grind =] lemma caIterDiff_zero (v₁ e₁ s : ℕ) :
    caIterDiff v₁ e₁ 0 s = caStepProb v₁ e₁ s - caStepProb v₁ e₁ (s + 1) := rfl

/-- Exact recurrence for `ProbabilityTheory.caIterDiff`. -/
lemma caIterDiff_succ (v₁ e₁ r s : ℕ) : caIterDiff v₁ e₁ (r + 1) s =
    (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ r s +
      caStepProb v₁ e₁ (s + 1) * caIterDiff v₁ e₁ r (s + 1) := by
  simp only [caIterDiff_def, caIterProb_succ]; ring

/-- Positivity `0 < caIterProb v₁ e₁ r s` for `3 ≤ v₁`, `v₁ ≤ e₁ ≤ v₁ * (v₁ - 1) / 2`. -/
theorem caIterProb_pos {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ∀ r s : ℕ, 0 < caIterProb v₁ e₁ r s
  | 0, s => caStepProb_pos hv hve
  | r + 1, s => by
    rw [caIterProb_succ]; have := caStepProb_pos hv hve (s := s)
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have := caIterProb_pos hv hve he r (s + 1); have := caIterProb_pos hv hve he r s; nlinarith

/-- Upper bound `caIterProb v₁ e₁ r s ≤ 1` for `3 ≤ v₁`, `v₁ ≤ e₁ ≤ v₁ * (v₁ - 1) / 2`. -/
theorem caIterProb_le_one {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ∀ r s : ℕ, caIterProb v₁ e₁ r s ≤ 1
  | 0, s => caStepProb_le_one hv he
  | r + 1, s => by
    rw [caIterProb_succ]; have := (caStepProb_pos hv hve (s := s)).le
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have := caIterProb_le_one hv hve he r (s + 1); have := caIterProb_le_one hv hve he r s
    nlinarith

/-- Time-step difference identity `caIterProb v₁ e₁ r s - caIterProb v₁ e₁ (r + 1) s`. -/
lemma caIterProb_sub_succ (v₁ e₁ r s : ℕ) : caIterProb v₁ e₁ r s - caIterProb v₁ e₁ (r + 1) s =
    caStepProb v₁ e₁ s * caIterDiff v₁ e₁ r s := by rw [caIterProb_succ, caIterDiff_def]; ring

/-- Positivity `0 < caIterDiff v₁ e₁ r s` for `3 ≤ v₁`, `v₁ ≤ e₁ ≤ v₁ * (v₁ - 1) / 2`. -/
theorem caIterDiff_pos {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ∀ r s : ℕ, 0 < caIterDiff v₁ e₁ r s
  | 0, s => sub_pos.mpr (caStepProb_succ_lt (by omega) hve)
  | r + 1, s => by
    rw [caIterDiff_succ]; have := caStepProb_pos hv hve (s := s + 1)
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have := caIterDiff_pos hv hve he r s; have := caIterDiff_pos hv hve he r (s + 1); nlinarith

/-- Strict time monotonicity `caIterProb v₁ e₁ (r + 1) s < caIterProb v₁ e₁ r s`. -/
theorem caIterProb_succ_lt {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) (r s : ℕ) : caIterProb v₁ e₁ (r + 1) s < caIterProb v₁ e₁ r s :=
  sub_pos.mp <| (caIterProb_sub_succ v₁ e₁ r s).symm ▸
    mul_pos (caStepProb_pos hv hve) (caIterDiff_pos hv hve he r s)

/-- Lower bound `caStepProb v₁ e₁ (s + r) ≤ caIterProb v₁ e₁ r s`. -/
theorem caStepProb_add_le_caIterProb {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ∀ r s : ℕ, caStepProb v₁ e₁ (s + r) ≤ caIterProb v₁ e₁ r s
  | 0, s => by simp
  | r + 1, s => by
    rw [caIterProb_succ]; have := (caStepProb_pos hv hve (s := s)).le
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have ih1 : caStepProb v₁ e₁ (s + r + 1) ≤ caIterProb v₁ e₁ r (s + 1) :=
      (show s + r + 1 = s + 1 + r by omega) ▸ caStepProb_add_le_caIterProb hv hve he r (s + 1)
    have ih0 : caStepProb v₁ e₁ (s + r + 1) ≤ caIterProb v₁ e₁ r s :=
      (caStepProb_succ_lt (by omega) hve).le.trans (caStepProb_add_le_caIterProb hv hve he r s)
    rw [show s + (r + 1) = s + r + 1 by omega]; nlinarith

/-- Strict lower bound `caStepProb v₁ e₁ (s + r) < caIterProb v₁ e₁ r s` when `1 ≤ r` and
`1 ≤ s ∨ e₁ < v₁ * (v₁ - 1) / 2`. -/
theorem caStepProb_add_lt_caIterProb_of_pos_or_lt {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ∀ r s : ℕ, 1 ≤ r → (1 ≤ s ∨ e₁ < v₁ * (v₁ - 1) / 2) →
      caStepProb v₁ e₁ (s + r) < caIterProb v₁ e₁ r s
  | 0, _, hr, _ => by omega
  | r + 1, s, _, hlt => by
    rw [caIterProb_succ]; have := (caStepProb_pos hv hve (s := s)).le
    have hq1_pos : 0 < 1 - caStepProb v₁ e₁ s := hlt.elim
      (fun hs ↦ sub_pos.mpr (caStepProb_lt_one_of_pos hv he hs))
      (fun hlt_e ↦ sub_pos.mpr (caStepProb_lt_one_of_lt hv hlt_e))
    have ih1 : caStepProb v₁ e₁ (s + r + 1) ≤ caIterProb v₁ e₁ r (s + 1) :=
      (show s + r + 1 = s + 1 + r by omega) ▸ caStepProb_add_le_caIterProb hv hve he r (s + 1)
    have ih0 : caStepProb v₁ e₁ (s + r + 1) < caIterProb v₁ e₁ r s :=
      (caStepProb_succ_lt (by omega) hve).trans_le (caStepProb_add_le_caIterProb hv hve he r s)
    rw [show s + (r + 1) = s + r + 1 by omega]; nlinarith

/-- Strict lower bound `caStepProb v₁ e₁ (s + r) < caIterProb v₁ e₁ r s` for all `2 ≤ r`. -/
theorem caStepProb_add_lt_caIterProb_of_two_le {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) :
    ∀ r s : ℕ, 2 ≤ r → caStepProb v₁ e₁ (s + r) < caIterProb v₁ e₁ r s
  | 0, _, hr | 1, _, hr => by omega
  | r + 1, s, hr => by
    rw [caIterProb_succ]; have := caStepProb_pos hv hve (s := s)
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have ih0 : caStepProb v₁ e₁ (s + r + 1) ≤ caIterProb v₁ e₁ r s :=
      (caStepProb_succ_lt (by omega) hve).le.trans (caStepProb_add_le_caIterProb hv hve he r s)
    have ih1 : caStepProb v₁ e₁ (s + r + 1) < caIterProb v₁ e₁ r (s + 1) := by
      rw [show s + r + 1 = s + 1 + r by omega]
      rcases le_or_gt 2 r with hr2 | hr2
      · exact caStepProb_add_lt_caIterProb_of_two_le hv hve he r (s + 1) hr2
      · have hr1 : r = 1 := by omega
        subst hr1
        exact caStepProb_add_lt_caIterProb_of_pos_or_lt hv hve he 1 (s + 1) le_rfl
          (Or.inl (by omega))
    rw [show s + (r + 1) = s + r + 1 by omega]; nlinarith

private noncomputable def caDiffLowerRatio (v₁ s : ℕ) : ℝ :=
  ((v₁ + s - 1 : ℕ) : ℝ) / ((v₁ + s + 2 : ℕ) : ℝ)

private lemma caDiffLowerRatio_base {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁) :
    caDiffLowerRatio v₁ s * caIterDiff v₁ e₁ 0 s ≤ caIterDiff v₁ e₁ 0 (s + 1) ∧
      caIterDiff v₁ e₁ 0 (s + 1) ≤ 2 * caIterDiff v₁ e₁ 0 s := by
  simp only [caIterDiff_zero, caStepProb_sub_succ_eq (by omega : 2 ≤ v₁), caDiffLowerRatio]
  set V : ℝ := (v₁ : ℝ) + (s : ℝ); set D : ℝ := (e₁ : ℝ) - (v₁ : ℝ) + (s : ℝ)
  have hv3 : (3 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv
  have hveR : (v₁ : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast hve
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hV : 3 ≤ V := by linarith
  have hVm1 : 0 < V - 1 := by linarith
  have hD : 0 ≤ D := by linarith
  rw [show ((v₁ + s - 1 : ℕ) : ℝ) = V - 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ v₁ + s), Nat.cast_add, Nat.cast_one],
    show ((v₁ + s : ℕ) : ℝ) = V by rw [Nat.cast_add],
    show ((v₁ + (s + 1) : ℕ) : ℝ) = V + 1 by simp [V, Nat.cast_add]; ring,
    show ((v₁ + (s + 1) - 1 : ℕ) : ℝ) = V by
      rw [show v₁ + (s + 1) - 1 = v₁ + s by omega, Nat.cast_add],
    show ((v₁ + (s + 1) + 1 : ℕ) : ℝ) = V + 2 by simp [V, Nat.cast_add]; ring,
    show ((v₁ + s + 1 : ℕ) : ℝ) = V + 1 by simp [V, Nat.cast_add],
    show ((v₁ + s + 2 : ℕ) : ℝ) = V + 2 by simp [V, Nat.cast_add],
    show (e₁ : ℝ) - (v₁ : ℝ) + (s : ℝ) + 1 = D + 1 by ring,
    show (e₁ : ℝ) - (v₁ : ℝ) + ((s + 1 : ℕ) : ℝ) + 1 = D + 2 by simp [D, Nat.cast_add]; ring]
  have hden : 0 < (V + 2) * (V + 1) * V * (V - 1) := by positivity
  exact ⟨by rw [← sub_nonneg, show 4 * (D + 2) / ((V + 2) * (V + 1) * V) - (V - 1) / (V + 2) *
      (4 * (D + 1) / ((V + 1) * V * (V - 1))) = 4 * (V - 1) / ((V + 2) * (V + 1) * V * (V - 1)) by
      field_simp; ring]; positivity,
    by rw [← sub_nonneg, show 2 * (4 * (D + 1) / ((V + 1) * V * (V - 1))) -
      4 * (D + 2) / ((V + 2) * (V + 1) * V) =
      4 * ((V + 5) * D + 6) / ((V + 2) * (V + 1) * V * (V - 1)) by field_simp; ring]; positivity⟩

private lemma caDiffLowerRatio_step_coeffs {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) :
    caDiffLowerRatio v₁ s * caStepProb v₁ e₁ (s + 1) ≤ caStepProb v₁ e₁ s -
        caStepProb v₁ e₁ (s + 1) + caStepProb v₁ e₁ (s + 2) * caDiffLowerRatio v₁ (s + 1) ∧
      caStepProb v₁ e₁ s + 2 * caStepProb v₁ e₁ (s + 2) ≤ 3 * caStepProb v₁ e₁ (s + 1) := by
  simp only [caDiffLowerRatio, caStepProb_eq (by omega : 2 ≤ v₁)]
  set u : ℝ := (v₁ : ℝ) - 3; set d : ℝ := (e₁ : ℝ) - (v₁ : ℝ); set sr : ℝ := (s : ℝ)
  have hv3 : (3 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv
  have hveR : (v₁ : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast hve
  have hu : 0 ≤ u := by linarith
  have hd : 0 ≤ d := by linarith
  have hsr : 0 ≤ sr := Nat.cast_nonneg s
  have hcast : ∀ k : ℕ, ((v₁ + (s + k) : ℕ) : ℝ) = u + sr + 3 + (k : ℝ) := fun k ↦ by
    simp only [Nat.cast_add]; ring
  have hcastm : ∀ k : ℕ, ((v₁ + (s + k) - 1 : ℕ) : ℝ) = u + sr + 2 + (k : ℝ) := fun k ↦ by
    have h1 : ((v₁ + (s + k) - 1 : ℕ) : ℝ) + 1 = ((v₁ + (s + k) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : v₁ + (s + k) - 1 + 1 = v₁ + (s + k))
    linarith [hcast k]
  have hq0 := hcast 0; have hq1 := hcast 1; have hq2 := hcast 2
  have hm0 := hcastm 0; have hm1 := hcastm 1; have hm2 := hcastm 2
  simp only [add_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hq0 hq1 hq2 hm0 hm1 hm2
  rw [hq0, hq1, hq2, hm0, hm1, hm2,
    show ((v₁ + s + 2 : ℕ) : ℝ) = u + sr + 5 by simp [Nat.cast_add]; ring,
    show ((v₁ + (s + 1) + 2 : ℕ) : ℝ) = u + sr + 6 by simp [Nat.cast_add]; ring,
    show (e₁ : ℝ) = u + d + 3 by ring]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (s : ℝ) = sr from rfl]
  have hden2 : 0 < (u + sr + 5) * (u + sr + 4) * (u + sr + 3) * (u + sr + 2) := by positivity
  constructor
  · rw [← sub_nonneg, show 2 * (u + d + 3 + 2 * sr) / ((u + sr + 3) * (u + sr + 2)) -
          2 * (u + d + 3 + 2 * (sr + 1)) / ((u + sr + 3 + 1) * (u + sr + 2 + 1)) +
        2 * (u + d + 3 + 2 * (sr + 2)) / ((u + sr + 3 + 2) * (u + sr + 2 + 2)) *
          ((u + sr + 2 + 1) / (u + sr + 6)) -
        (u + sr + 2) / (u + sr + 5) * (2 * (u + d + 3 + 2 * (sr + 1)) /
          ((u + sr + 3 + 1) * (u + sr + 2 + 1))) =
        (132 + 154 * sr + 32 * sr ^ 2 + 108 * d + 30 * d * sr + 46 * u + 34 * u * sr +
          30 * u * d + 2 * u ^ 2) /
          ((u + sr + 6) * (u + sr + 5) * (u + sr + 4) * (u + sr + 3) * (u + sr + 2)) by
        field_simp; ring]
    have : 0 < (u + sr + 6) * (u + sr + 5) * (u + sr + 4) * (u + sr + 3) * (u + sr + 2) := by
      positivity
    positivity
  · rw [← sub_nonneg, show 3 * (2 * (u + d + 3 + 2 * (sr + 1)) /
          ((u + sr + 3 + 1) * (u + sr + 2 + 1))) -
        (2 * (u + d + 3 + 2 * sr) / ((u + sr + 3) * (u + sr + 2)) +
          2 * (2 * (u + d + 3 + 2 * (sr + 2)) / ((u + sr + 3 + 2) * (u + sr + 2 + 2)))) =
        (12 + 8 * sr + 4 * sr ^ 2 - 4 * d + 4 * d * sr + 12 * u + 4 * u * sr + 4 * u * d) /
          ((u + sr + 5) * (u + sr + 4) * (u + sr + 3) * (u + sr + 2)) by field_simp; ring]
    refine div_nonneg ?_ hden2.le
    rcases eq_or_lt_of_le hv with rfl | hv4
    · have he3 : e₁ = 3 := by omega
      rw [show d = 0 by simp [d, he3]]; nlinarith
    · have : (4 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv4
      have : 1 ≤ u := by linarith
      nlinarith

private lemma caIterDiff_cone {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) :
    ∀ r s : ℕ, caDiffLowerRatio v₁ s * caIterDiff v₁ e₁ r s ≤ caIterDiff v₁ e₁ r (s + 1) ∧
      caIterDiff v₁ e₁ r (s + 1) ≤ 2 * caIterDiff v₁ e₁ r s
  | 0, s => caDiffLowerRatio_base hv hve
  | r + 1, s => by
    have ih0 := caIterDiff_cone hv hve he r s; have ih1 := caIterDiff_cone hv hve he r (s + 1)
    have hcoeff := caDiffLowerRatio_step_coeffs (e₁ := e₁) (s := s) hv hve he
    have := (caStepProb_pos hv hve (s := s)).le; have := (caStepProb_pos hv hve (s := s + 1)).le
    have := (caStepProb_pos hv hve (s := s + 2)).le; have := caIterDiff_pos hv hve he r (s + 1)
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have : 0 ≤ 1 - caStepProb v₁ e₁ (s + 1) := sub_nonneg.mpr (caStepProb_le_one hv he)
    rw [caIterDiff_succ, caIterDiff_succ]; exact ⟨by nlinarith [ih0.1, ih1.1], by nlinarith⟩

private lemma mul_le_caIterProb_succ_of_cone {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) (μ : ℕ → ℝ) (hμ0 : ∀ s, 0 ≤ μ s) (hμ_mono : ∀ s, μ s ≤ μ (s + 1))
    (hμ_q : ∀ s, μ s ≤ caStepProb v₁ e₁ (s + 1) / caStepProb v₁ e₁ s) :
    ∀ k s : ℕ, μ s * caIterProb v₁ e₁ k s ≤ caIterProb v₁ e₁ k (s + 1)
  | 0, s => by simp only [caIterProb_zero]; exact (le_div_iff₀ (caStepProb_pos hv hve)).mp (hμ_q s)
  | k + 1, s => by
    rw [caIterProb_succ, caIterProb_succ]
    have hq0 := caStepProb_pos hv hve (s := s); have hq1 := caStepProb_pos hv hve (s := s + 1)
    have hp0 : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have hq_dec := (caStepProb_succ_lt (by omega) hve (e₁ := e₁) (s := s)).le
    have hμ1 := (hμ_q s).trans ((div_le_one hq0).mpr hq_dec)
    have hμn := (hμ_q (s + 1)).trans ((div_le_one hq1).mpr (caStepProb_succ_lt (by omega) hve).le)
    have ih0 := mul_le_caIterProb_succ_of_cone hv hve he μ hμ0 hμ_mono hμ_q k s
    have ih1 := mul_le_caIterProb_succ_of_cone hv hve he μ hμ0 hμ_mono hμ_q k (s + 1)
    have := (caIterProb_pos hv hve he k (s + 1)).le
    have hcone := mul_le_mul hq_dec (sub_le_sub_left (hμ_mono s) 1) (sub_nonneg.mpr hμn) hq0.le
    nlinarith

private noncomputable def caStepRatioInf (v₁ e₁ s : ℕ) : ℝ :=
  ⨅ t : ℕ, caStepProb v₁ e₁ (s + t + 1) / caStepProb v₁ e₁ (s + t)

private lemma bddBelow_caStepRatio (v₁ e₁ s : ℕ) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁) :
    BddBelow (Set.range fun t : ℕ ↦ caStepProb v₁ e₁ (s + t + 1) / caStepProb v₁ e₁ (s + t)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact div_nonneg (caStepProb_pos hv hve).le (caStepProb_pos hv hve).le⟩

private lemma caStepRatioInf_mul_le_caIterProb_succ {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) (k s : ℕ) :
    caStepRatioInf v₁ e₁ s * caIterProb v₁ e₁ k s ≤ caIterProb v₁ e₁ k (s + 1) :=
  mul_le_caIterProb_succ_of_cone hv hve he (caStepRatioInf v₁ e₁)
    (fun u ↦ le_ciInf fun _ ↦ div_nonneg (caStepProb_pos hv hve).le (caStepProb_pos hv hve).le)
    (fun u ↦ le_ciInf fun t ↦ by
      rw [show u + 1 + t + 1 = u + (t + 1) + 1 by omega, show u + 1 + t = u + (t + 1) by omega]
      exact ciInf_le (bddBelow_caStepRatio v₁ e₁ u hv hve) (t + 1))
    (fun u ↦ by
      simpa only [caStepRatioInf, add_zero] using ciInf_le (bddBelow_caStepRatio v₁ e₁ u hv hve) 0)
    k s

/-- Exact backward covariance functional `caCovSurplus v₁ e₁ m k s` representing the surplus
`P(B_u) P(B_v) - P(B_u ∩ B_v)` after conditioning on `s` prior successes, with `u = k + 1` and
`v = k + m + 2`. -/
@[expose] noncomputable def caCovSurplus (v₁ e₁ m : ℕ) : ℕ → ℕ → ℝ
  | 0, s => caStepProb v₁ e₁ s * (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ m s
  | k + 1, s => caStepProb v₁ e₁ s * caCovSurplus v₁ e₁ m k (s + 1) +
      (1 - caStepProb v₁ e₁ s) * caCovSurplus v₁ e₁ m k s - caStepProb v₁ e₁ s *
        (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ k s * caIterDiff v₁ e₁ (k + 1 + m) s

/-- Definitional base case for `ProbabilityTheory.caCovSurplus`. -/
@[simp, grind =] lemma caCovSurplus_zero (v₁ e₁ m s : ℕ) : caCovSurplus v₁ e₁ m 0 s =
    caStepProb v₁ e₁ s * (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ m s := rfl

/-- Definitional recurrence step for `ProbabilityTheory.caCovSurplus`. -/
@[simp, grind =] lemma caCovSurplus_succ (v₁ e₁ m k s : ℕ) : caCovSurplus v₁ e₁ m (k + 1) s =
    caStepProb v₁ e₁ s * caCovSurplus v₁ e₁ m k (s + 1) +
      (1 - caStepProb v₁ e₁ s) * caCovSurplus v₁ e₁ m k s - caStepProb v₁ e₁ s *
        (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ k s * caIterDiff v₁ e₁ (k + 1 + m) s := rfl

private noncomputable def caCovWeight (v₁ e₁ s : ℕ) : ℝ :=
  if 2 * v₁ ≤ e₁ then 1 else ((e₁ : ℝ) + 2 * (s : ℝ)) / (2 * ((v₁ + s : ℕ) : ℝ))

private noncomputable def caCovLower (v₁ e₁ k s : ℕ) : ℝ :=
  caCovWeight v₁ e₁ s * (1 - caStepProb v₁ e₁ s) * caIterProb v₁ e₁ k s

private noncomputable def caCovStepF (q0 q1 cw0 cw1 y dr : ℝ) : ℝ :=
  q0 * cw1 * (1 - q1) * y * dr + (1 - q0) ^ 2 * cw0 -
    q0 * (1 - q0) * (1 - y) * ((1 - q0) + q1 * dr) -
    cw0 * (1 - q0) * (q0 * y + (1 - q0)) * ((1 - q0) + q1 * dr)

private lemma caCovWeight_pos {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁) :
    0 < caCovWeight v₁ e₁ s := by
  unfold caCovWeight; split_ifs
  · exact one_pos
  · have : (0 : ℝ) < (e₁ : ℝ) := by exact_mod_cast (by omega : 0 < e₁)
    have : (0 : ℝ) < ((v₁ + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s)
    positivity

private lemma caCovWeight_le_one {v₁ e₁ s : ℕ} (hv : 3 ≤ v₁) : caCovWeight v₁ e₁ s ≤ 1 := by
  unfold caCovWeight; split_ifs
  · exact le_rfl
  · have : (0 : ℝ) < ((v₁ + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s)
    rw [div_le_one (by positivity), Nat.cast_add]
    have : (e₁ : ℝ) < 2 * (v₁ : ℝ) := by exact_mod_cast (by omega : e₁ < 2 * v₁)
    linarith

private lemma caCov_regime1_eval (V W0 yn yd : ℝ) (hV : V ≠ 0) (hVm : V - 1 ≠ 0)
    (hVp : V + 1 ≠ 0) (hyd : yd ≠ 0) :
    let q0 := 2 * W0 / (V * (V - 1)); let q1 := 2 * (W0 + 2) / (V * (V + 1))
    let P0 := V * (V - 1) - 2 * W0; let P1 := V * (V + 1) - 2 * (W0 + 2)
    q0 * (1 - q1) * (yn / yd) - (1 - q0) * q1 =
      2 * (W0 * P1 * yn - P0 * (W0 + 2) * yd) / (V ^ 2 * (V - 1) * (V + 1) * yd) := by
  dsimp only; field_simp

private lemma caCov_regime1_corner {v₁ e₁ s t : ℕ} (hv : 3 ≤ v₁) (he : e₁ ≤ v₁ * (v₁ - 1) / 2)
    (h2v : 2 * v₁ ≤ e₁) : 0 ≤ caStepProb v₁ e₁ s * (1 - caStepProb v₁ e₁ (s + 1)) *
      (caStepProb v₁ e₁ (s + t + 1) / caStepProb v₁ e₁ (s + t)) -
      (1 - caStepProb v₁ e₁ s) * caStepProb v₁ e₁ (s + 1) := by
  have h5 : 5 ≤ v₁ := by
    rcases lt_or_ge v₁ 5 with h | h
    · interval_cases v₁ <;> omega
    · exact h
  set u : ℝ := ((v₁ + s : ℕ) : ℝ) - 5; set a : ℝ := (e₁ : ℝ) - 2 * (v₁ : ℝ); set tr : ℝ := (t : ℝ)
  have hvs5 : (5 : ℝ) ≤ ((v₁ + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ v₁ + s)
  have h2ve : 2 * (v₁ : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast h2v
  have hu : 0 ≤ u := by linarith
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have htr : 0 ≤ tr := Nat.cast_nonneg t; have hV : ((v₁ + s : ℕ) : ℝ) = u + 5 := by ring
  have hq : ∀ k : ℕ, caStepProb v₁ e₁ (s + k) =
      2 * (2 * (u + 5) + a + 2 * (k : ℝ)) / ((u + 5 + (k : ℝ)) * (u + 4 + (k : ℝ))) := by
    intro k; rw [caStepProb_eq (by omega),
      show ((v₁ + (s + k) : ℕ) : ℝ) = u + 5 + (k : ℝ) by rw [← add_assoc, Nat.cast_add, hV],
      show ((v₁ + (s + k) - 1 : ℕ) : ℝ) = u + 4 + (k : ℝ) by
        have hsub : ((v₁ + (s + k) - 1 : ℕ) : ℝ) + 1 = u + 5 + (k : ℝ) := by
          rw [← hV, ← Nat.cast_add, add_assoc]
          exact_mod_cast (by omega : v₁ + (s + k) - 1 + 1 = v₁ + (s + k))
        linarith,
      show (e₁ : ℝ) + 2 * ((s + k : ℕ) : ℝ) = 2 * (u + 5) + a + 2 * (k : ℝ) by
        have : ((v₁ + s : ℕ) : ℝ) = (v₁ : ℝ) + (s : ℝ) := Nat.cast_add _ _
        rw [Nat.cast_add]; linarith]
  have hq0 : caStepProb v₁ e₁ s = 2 * (2 * (u + 5) + a) / ((u + 5) * (u + 4)) := by simpa using hq 0
  have hq1 : caStepProb v₁ e₁ (s + 1) = 2 * (2 * (u + 5) + a + 2) / ((u + 5) * (u + 6)) := by
    simpa [show u + 5 + 1 = u + 6 by ring, show u + 4 + 1 = u + 5 by ring, mul_comm] using hq 1
  have hqt1 : caStepProb v₁ e₁ (s + t + 1) =
      2 * (2 * (u + 5) + a + 2 * (tr + 1)) / ((u + 6 + tr) * (u + 5 + tr)) := by
    rw [show s + t + 1 = s + (t + 1) by omega, hq (t + 1),
      show 2 * (u + 5) + a + 2 * ((t + 1 : ℕ) : ℝ) = 2 * (u + 5) + a + 2 * (tr + 1) by
        simp [Nat.cast_add]; ring,
      show (u + 5 + ((t + 1 : ℕ) : ℝ)) * (u + 4 + ((t + 1 : ℕ) : ℝ)) =
        (u + 6 + tr) * (u + 5 + tr) by simp [Nat.cast_add]; ring]
  rw [hq0, hq1, hq t, hqt1]
  have hrat : (2 * (2 * (u + 5) + a + 2 * (tr + 1)) / ((u + 6 + tr) * (u + 5 + tr))) /
        (2 * (2 * (u + 5) + a + 2 * tr) / ((u + 5 + tr) * (u + 4 + tr))) =
      ((2 * (u + 5) + a + 2 * tr + 2) * (u + 4 + tr)) /
        ((u + 6 + tr) * (2 * (u + 5) + a + 2 * tr)) := by
    have : u + 5 + tr ≠ 0 := by positivity
    have : u + 6 + tr ≠ 0 := by positivity
    have : 2 * (u + 5) + a + 2 * tr ≠ 0 := by positivity
    field_simp; ring
  rw [hrat, show u + 4 = (u + 5) - 1 by ring, show u + 6 = (u + 5) + 1 by ring,
    caCov_regime1_eval (u + 5) (2 * (u + 5) + a) _ _ (by positivity) (by linarith)
      (by positivity) (by positivity),
    show u + 5 - 1 = u + 4 by ring, show u + 5 + 1 = u + 6 by ring]
  have hnum : 0 ≤ (2 * (u + 5) + a) * ((u + 5) * (u + 6) - 2 * (2 * (u + 5) + a + 2)) *
        ((2 * (u + 5) + a + 2 * tr + 2) * (u + 4 + tr)) -
      ((u + 5) * (u + 4) - 2 * (2 * (u + 5) + a)) * (2 * (u + 5) + a + 2) *
        ((u + 6 + tr) * (2 * (u + 5) + a + 2 * tr)) := by
    rw [show (2 * (u + 5) + a) * ((u + 5) * (u + 6) - 2 * (2 * (u + 5) + a + 2)) *
          ((2 * (u + 5) + a + 2 * tr + 2) * (u + 4 + tr)) -
        ((u + 5) * (u + 4) - 2 * (2 * (u + 5) + a)) * (2 * (u + 5) + a + 2) *
          ((u + 6 + tr) * (2 * (u + 5) + a + 2 * tr)) =
        2880 + 1200 * tr + 120 * tr ^ 2 + 1008 * a + 308 * a * tr + 20 * a * tr ^ 2 +
          112 * a ^ 2 + 14 * a ^ 2 * tr + 4 * a ^ 3 + 1536 * u + 560 * u * tr + 44 * u * tr ^ 2 +
          360 * u * a + 100 * u * a * tr + 4 * u * a * tr ^ 2 + 20 * u * a ^ 2 +
          2 * u * a ^ 2 * tr + 272 * u ^ 2 + 84 * u ^ 2 * tr + 4 * u ^ 2 * tr ^ 2 +
          32 * u ^ 2 * a + 8 * u ^ 2 * a * tr + 16 * u ^ 3 + 4 * u ^ 3 * tr by ring]
    positivity
  exact div_nonneg (mul_nonneg (by norm_num) hnum) (by positivity : 0 ≤ (u + 5) ^ 2 *
    (u + 4) * (u + 6) * ((u + 6 + tr) * (2 * (u + 5) + a + 2 * tr)))

private noncomputable def reg2Poly2 (V W0 yn yd : ℝ) : ℝ :=
  let W1 := W0 + 2; let P0 := V * (V - 1) - 2 * W0; let P1 := V * (V + 1) - 2 * W1
  let fac := P0 * (V + 1) + 4 * W1 * (V - 1)
  4 * W1 * P1 * V ^ 2 * (V - 1) ^ 2 * yn + P0 ^ 2 * V * (V - 1) * (V + 1) ^ 2 * yd -
    4 * P0 * V * (V + 1) * (yd - yn) * fac - P0 * (2 * W0 * yn + P0 * yd) * (V + 1) * fac

private noncomputable def reg2PolyL (V W0 yn yd : ℝ) : ℝ :=
  let W1 := W0 + 2; let P0 := V * (V - 1) - 2 * W0; let P1 := V * (V + 1) - 2 * W1
  let fac := P0 * (V + 1) * (V + 2) + 2 * W1 * (V - 1) ^ 2
  2 * W1 * P1 * V ^ 2 * (V - 1) ^ 3 * yn +
    P0 ^ 2 * V * (V - 1) * (V + 1) ^ 2 * (V + 2) * yd -
    4 * P0 * V * (V + 1) * (yd - yn) * fac - P0 * (2 * W0 * yn + P0 * yd) * (V + 1) * fac

private lemma regime2_case1_poly (A B : ℕ) (hsum : 2 ≤ A + B) :
    let V : ℝ := (A : ℝ) + (B : ℝ) + 1; let W0 : ℝ := V + (A : ℝ)
    0 ≤ reg2Poly2 V W0 ((W0 + 2) * (V - 1)) ((V + 1) * W0) ∧
      0 ≤ reg2PolyL V W0 ((W0 + 2) * (V - 1)) ((V + 1) * W0) := by
  dsimp only
  match A with
  | 0 =>
    set b : ℝ := ((B - 2 : ℕ) : ℝ); have hb : 0 ≤ b := Nat.cast_nonneg _
    rw [show (B : ℝ) = b + 2 by
      dsimp only [b]; rw [Nat.cast_sub (by omega : 2 ≤ B), Nat.cast_ofNat]; ring]
    simp only [Nat.cast_zero]
    exact ⟨by rw [show reg2Poly2 (0 + (b + 2) + 1) (0 + (b + 2) + 1 + 0)
        ((0 + (b + 2) + 1 + 0 + 2) * (0 + (b + 2) + 1 - 1))
        ((0 + (b + 2) + 1 + 1) * (0 + (b + 2) + 1 + 0)) =
        14400 + 32640 * b + 35104 * b ^ 2 + 24304 * b ^ 3 + 11616 * b ^ 4 + 3724 * b ^ 5 +
          748 * b ^ 6 + 84 * b ^ 7 + 4 * b ^ 8 by dsimp only [reg2Poly2]; ring]; positivity,
      by rw [show reg2PolyL (0 + (b + 2) + 1) (0 + (b + 2) + 1 + 0)
        ((0 + (b + 2) + 1 + 0 + 2) * (0 + (b + 2) + 1 - 1))
        ((0 + (b + 2) + 1 + 1) * (0 + (b + 2) + 1 + 0)) =
        14400 + 39840 * b + 44512 * b ^ 2 + 30624 * b ^ 3 + 16280 * b ^ 4 + 6918 * b ^ 5 +
          2108 * b ^ 6 + 408 * b ^ 7 + 44 * b ^ 8 + 2 * b ^ 9 by
        dsimp only [reg2PolyL]; ring]; positivity⟩
  | 1 =>
    set b : ℝ := ((B - 1 : ℕ) : ℝ); have hb : 0 ≤ b := Nat.cast_nonneg _
    rw [show (B : ℝ) = b + 1 by
      dsimp only [b]; rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]; ring]
    simp only [Nat.cast_one]
    exact ⟨by rw [show reg2Poly2 (1 + (b + 1) + 1) (1 + (b + 1) + 1 + 1)
        ((1 + (b + 1) + 1 + 1 + 2) * (1 + (b + 1) + 1 - 1))
        ((1 + (b + 1) + 1 + 1) * (1 + (b + 1) + 1 + 1)) =
        41984 + 81024 * b + 64896 * b ^ 2 + 30688 * b ^ 3 + 10928 * b ^ 4 + 3200 * b ^ 5 +
          668 * b ^ 6 + 80 * b ^ 7 + 4 * b ^ 8 by dsimp only [reg2Poly2]; ring]; positivity,
      by rw [show reg2PolyL (1 + (b + 1) + 1) (1 + (b + 1) + 1 + 1)
        ((1 + (b + 1) + 1 + 1 + 2) * (1 + (b + 1) + 1 - 1))
        ((1 + (b + 1) + 1 + 1) * (1 + (b + 1) + 1 + 1)) =
        37888 + 109696 * b + 112320 * b ^ 2 + 56320 * b ^ 3 + 16944 * b ^ 4 + 4512 * b ^ 5 +
          1368 * b ^ 6 + 318 * b ^ 7 + 40 * b ^ 8 + 2 * b ^ 9 by
        dsimp only [reg2PolyL]; ring]; positivity⟩
  | a + 2 =>
    set ar : ℝ := (a : ℝ); set b : ℝ := (B : ℝ)
    have ha : 0 ≤ ar := Nat.cast_nonneg _; have hb : 0 ≤ b := Nat.cast_nonneg _
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [show ar + 2 + b + 1 = ar + b + 3 by ring,
      show ar + b + 3 + (ar + 2) = 2 * ar + b + 5 by ring]
    constructor
    · rw [show reg2Poly2 (ar + b + 3) (2 * ar + b + 5)
          ((2 * ar + b + 5 + 2) * (ar + b + 3 - 1)) ((ar + b + 3 + 1) * (2 * ar + b + 5)) =
          86976 + 166976 * b + 125120 * b ^ 2 + 47904 * b ^ 3 + 11952 * b ^ 4 + 2772 * b ^ 5 +
            588 * b ^ 6 + 76 * b ^ 7 + 4 * b ^ 8 + ar * (220032 + 354528 * b + 219920 * b ^ 2 +
            70840 * b ^ 3 + 15788 * b ^ 4 + 3148 * b ^ 5 + 452 * b ^ 6 + 28 * b ^ 7 + ar * (237152 +
            314112 * b + 157144 * b ^ 2 + 41448 * b ^ 3 + 7848 * b ^ 4 + 1164 * b ^ 5 + 84 * b ^ 6 +
            ar * (141776 + 149160 * b + 57672 * b ^ 2 + 11872 * b ^ 3 + 1724 * b ^ 4 + 140 * b ^ 5 +
            ar * (50904 + 40228 * b + 11172 * b ^ 2 + 1636 * b ^ 3 + 140 * b ^ 4 + ar * (10988 +
            5908 * b + 1020 * b ^ 2 + 84 * b ^ 3 + ar * (1320 + 388 * b + 28 * b ^ 2 +
            ar * (68 + 4 * b))))))) by dsimp only [reg2Poly2]; ring]
      positivity
    · rw [show reg2PolyL (ar + b + 3) (2 * ar + b + 5)
          ((2 * ar + b + 5 + 2) * (ar + b + 3 - 1)) ((ar + b + 3 + 1) * (2 * ar + b + 5)) =
          74688 + 208928 * b + 228576 * b ^ 2 + 116800 * b ^ 3 + 29424 * b ^ 4 + 4086 * b ^ 5 +
            780 * b ^ 6 + 232 * b ^ 7 + 36 * b ^ 8 + 2 * b ^ 9 + ar * (257888 + 565952 * b +
            485024 * b ^ 2 + 194096 * b ^ 3 + 38746 * b ^ 4 + 5252 * b ^ 5 + 1112 * b ^ 6 +
            204 * b ^ 7 + 14 * b ^ 8 + ar * (354336 + 627808 * b + 421344 * b ^ 2 + 129308 * b ^ 3 +
            20360 * b ^ 4 + 2802 * b ^ 5 + 496 * b ^ 6 + 42 * b ^ 7 + ar * (265408 + 377264 * b +
            193620 * b ^ 2 + 43784 * b ^ 3 + 5414 * b ^ 4 + 712 * b ^ 5 + 70 * b ^ 6 +
            ar * (121616 + 134446 * b + 50092 * b ^ 2 + 7756 * b ^ 3 + 740 * b ^ 4 + 70 * b ^ 5 +
            ar * (35474 + 28692 * b + 6996 * b ^ 2 + 636 * b ^ 3 + 42 * b ^ 4 + ar * (6496 +
            3418 * b + 424 * b ^ 2 + 14 * b ^ 3 +
            ar * (686 + 176 * b + 2 * b ^ 2 + ar * 32))))))) by dsimp only [reg2PolyL]; ring]
      positivity

private lemma regime2_case2_poly (A B : ℕ) (hB_ge : A + 2 ≤ B) :
    let V : ℝ := (A : ℝ) + (B : ℝ) + 1; let W0 : ℝ := V + (A : ℝ)
    0 ≤ reg2Poly2 V W0 (29 * (B : ℝ) - 19) (29 * (B : ℝ) - 9) ∧
      0 ≤ reg2PolyL V W0 (29 * (B : ℝ) - 19) (29 * (B : ℝ) - 9) := by
  dsimp only; set a : ℝ := (A : ℝ); set b : ℝ := ((B - (A + 2) : ℕ) : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _; have hb : 0 ≤ b := Nat.cast_nonneg _
  rw [show (B : ℝ) = a + b + 2 by
      dsimp only [b]; rw [Nat.cast_sub hB_ge, Nat.cast_add, Nat.cast_ofNat]; ring,
    show a + (a + b + 2) + 1 = 2 * a + b + 3 by ring,
    show 2 * a + b + 3 + a = 3 * a + b + 3 by ring]
  exact ⟨by rw [show reg2Poly2 (2 * a + b + 3) (3 * a + b + 3)
      (29 * (a + b + 2) - 19) (29 * (a + b + 2) - 9) =
      56160 + 117072 * b + 111528 * b ^ 2 + 66220 * b ^ 3 + 26356 * b ^ 4 + 6684 * b ^ 5 +
        948 * b ^ 6 + 56 * b ^ 7 + a * (260736 + 491072 * b + 422240 * b ^ 2 + 214736 * b ^ 3 +
        65948 * b ^ 4 + 11064 * b ^ 5 + 764 * b ^ 6 + a * (514944 + 861696 * b + 635592 * b ^ 2 +
        253404 * b ^ 3 + 52448 * b ^ 4 + 4348 * b ^ 5 + a * (561408 + 804896 * b +
        470688 * b ^ 2 + 128472 * b ^ 3 + 13320 * b ^ 4 + a * (363616 + 417520 * b +
        169680 * b ^ 2 + 23520 * b ^ 3 + a * (138240 + 112288 * b + 23552 * b ^ 2 + a * (27840 +
        11968 * b + a * 2176)))))) by dsimp only [reg2Poly2]; ring]; positivity,
    by rw [show reg2PolyL (2 * a + b + 3) (3 * a + b + 3)
      (29 * (a + b + 2) - 19) (29 * (a + b + 2) - 9) =
      56160 + 145152 * b + 135504 * b ^ 2 + 65824 * b ^ 3 + 22026 * b ^ 4 + 6792 * b ^ 5 +
        1780 * b ^ 6 + 280 * b ^ 7 + 18 * b ^ 8 + a * (316896 + 646352 * b + 513384 * b ^ 2 +
        237516 * b ^ 3 + 83892 * b ^ 4 + 23332 * b ^ 5 + 4004 * b ^ 6 + 288 * b ^ 7 + a * (
        714240 + 1190400 * b + 840040 * b ^ 2 + 376616 * b ^ 3 + 120998 * b ^ 4 + 23716 * b ^ 5 +
        1958 * b ^ 6 + a * (856192 + 1212576 * b + 786568 * b ^ 2 + 318460 * b ^ 3 +
        75204 * b ^ 4 + 7368 * b ^ 5 + a * (612704 + 768064 * b + 446168 * b ^ 2 +
        136832 * b ^ 3 + 16680 * b ^ 4 + a * (277856 + 310288 * b + 140576 * b ^ 2 +
        22976 * b ^ 3 + a * (80320 + 72896 * b + 18336 * b ^ 2 + a * (13376 + 7296 * b +
        a * 896))))))) by dsimp only [reg2PolyL]; ring]; positivity⟩

private lemma caCov_regime2_eval (V W0 yn yd : ℝ) (hV : V ≠ 0) (hVm : V - 1 ≠ 0)
    (hVp : V + 1 ≠ 0) (hVp2 : V + 2 ≠ 0) (hyd : yd ≠ 0) :
    let q0 := 2 * W0 / (V * (V - 1)); let q1 := 2 * (W0 + 2) / (V * (V + 1))
    let cw0 := W0 / (2 * V); let cw1 := (W0 + 2) / (2 * (V + 1)); let y := yn / yd
    (caCovStepF q0 q1 cw0 cw1 y 2 =
      W0 * reg2Poly2 V W0 yn yd / (2 * V ^ 4 * (V - 1) ^ 3 * (V + 1) ^ 2 * yd)) ∧
    (caCovStepF q0 q1 cw0 cw1 y ((V - 1) / (V + 2)) =
      W0 * reg2PolyL V W0 yn yd / (2 * V ^ 4 * (V - 1) ^ 3 * (V + 1) ^ 2 * (V + 2) * yd)) := by
  dsimp only [caCovStepF, reg2Poly2, reg2PolyL]; constructor <;> · field_simp; ring

private lemma caCov_regime2_corners {v₁ e₁ s t : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) (he2 : ¬ 2 * v₁ ≤ e₁) :
    let q := caStepProb v₁ e₁; let cw := caCovWeight v₁ e₁; let yt := q (s + t + 1) / q (s + t)
    0 ≤ caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) yt 2 ∧
      0 ≤ caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) yt (caDiffLowerRatio v₁ s) := by
  intro q cw yt; set A : ℕ := e₁ - v₁ + s; set B : ℕ := 2 * v₁ - 1 - e₁
  have hsum : 2 ≤ A + B := by omega
  have hV_nat : v₁ + s = A + B + 1 := by omega
  have hW_nat : e₁ + 2 * s = A + B + 1 + A := by omega
  set V : ℝ := (A : ℝ) + (B : ℝ) + 1; set W0 : ℝ := V + (A : ℝ)
  have hV_eq : ((v₁ + s : ℕ) : ℝ) = V := by dsimp only [V]; exact_mod_cast hV_nat
  have hV_add : ∀ k : ℕ, ((v₁ + (s + k) : ℕ) : ℝ) = V + (k : ℝ) := fun k ↦ by
    rw [← add_assoc, Nat.cast_add, hV_eq]
  have hVm_add : ∀ k : ℕ, ((v₁ + (s + k) - 1 : ℕ) : ℝ) = V + (k : ℝ) - 1 := fun k ↦ by
    have h1 : ((v₁ + (s + k) - 1 : ℕ) : ℝ) + 1 = ((v₁ + (s + k) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : v₁ + (s + k) - 1 + 1 = v₁ + (s + k))
    linarith [hV_add k]
  have hW_add : ∀ k : ℕ, (e₁ : ℝ) + 2 * ((s + k : ℕ) : ℝ) = W0 + 2 * (k : ℝ) := fun k ↦ by
    have h1 : ((e₁ + 2 * s : ℕ) : ℝ) = ((A + B + 1 + A : ℕ) : ℝ) := by exact_mod_cast hW_nat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 ⊢
    dsimp only [W0, V]; linarith
  have hV3 : (3 : ℝ) ≤ V := by dsimp only [V]; exact_mod_cast (by omega : 3 ≤ A + B + 1)
  have hVm1_pos : 0 < V - 1 := by linarith
  have hW0_pos : 0 < W0 := by positivity
  have hW0 : (e₁ : ℝ) + 2 * (s : ℝ) = W0 := by simpa using hW_add 0
  have hV0 : (v₁ : ℝ) + (s : ℝ) = V := by simpa [add_assoc] using hV_add 0
  have hVm0 : ((v₁ + s - 1 : ℕ) : ℝ) = V - 1 := by simpa using hVm_add 0
  have hq0 : q s = 2 * W0 / (V * (V - 1)) := by
    dsimp only [q]; rw [caStepProb_eq (by omega), hW0, Nat.cast_add, hV0, hVm0]
  have hq1 : q (s + 1) = 2 * (W0 + 2) / (V * (V + 1)) := by
    dsimp only [q]; rw [caStepProb_eq (by omega), hV_add 1, hVm_add 1, hW_add 1]; simp; ring
  have hcw0 : cw s = W0 / (2 * V) := by
    dsimp only [cw, caCovWeight]; simp only [he2, ↓reduceIte, Nat.cast_add, hW0, hV0]
  have hcw1 : cw (s + 1) = (W0 + 2) / (2 * (V + 1)) := by
    dsimp only [cw, caCovWeight]; simp only [he2, ↓reduceIte, hV_add 1, hW_add 1]; simp
  have hL : caDiffLowerRatio v₁ s = (V - 1) / (V + 2) := by
    simp only [caDiffLowerRatio]
    rw [hVm0, show ((v₁ + s + 2 : ℕ) : ℝ) = V + 2 by rw [Nat.cast_add, Nat.cast_ofNat, hV_eq]]
  have hyt : yt = ((W0 + 2 * (t : ℝ) + 2) * (V + (t : ℝ) - 1)) /
      ((V + (t : ℝ) + 1) * (W0 + 2 * (t : ℝ))) := by
    dsimp only [yt, q]; rw [caStepProb_eq (by omega), caStepProb_eq (by omega),
      show s + t + 1 = s + (t + 1) by omega, hV_add (t + 1), hVm_add (t + 1), hW_add (t + 1),
      hV_add t, hVm_add t, hW_add t]
    have : V + (t : ℝ) ≠ 0 := by positivity
    have : V + (t : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have : W0 + 2 * (t : ℝ) ≠ 0 := by positivity
    rw [show V + ((t + 1 : ℕ) : ℝ) - 1 = V + (t : ℝ) by simp [Nat.cast_add]; ring,
      show V + ((t + 1 : ℕ) : ℝ) = V + (t : ℝ) + 1 by simp [Nat.cast_add, add_assoc],
      show W0 + 2 * ((t + 1 : ℕ) : ℝ) = W0 + 2 * (t : ℝ) + 2 by simp [Nat.cast_add]; ring]
    field_simp
  have hslope : ∀ dr : ℝ, 0 < dr → 0 < q s * cw (s + 1) * (1 - q (s + 1)) * dr +
      (1 - cw s) * q s * (1 - q s) * ((1 - q s) + q (s + 1) * dr) := by
    intro dr hdr
    have hq0p := caStepProb_pos hv hve (s := s); have hq1p := caStepProb_pos hv hve (s := s + 1)
    have := caCovWeight_pos hv hve (s := s + 1)
    have hcw0l := caCovWeight_le_one hv (e₁ := e₁) (s := s)
    have hp0 : 0 ≤ 1 - q s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have : 0 < 1 - q (s + 1) := sub_pos.mpr (caStepProb_lt_one_of_pos hv he (by omega))
    have : 0 < q s * cw (s + 1) * (1 - q (s + 1)) * dr := by positivity
    have : 0 ≤ (1 - cw s) * q s * (1 - q s) * ((1 - q s) + q (s + 1) * dr) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hcw0l) hq0p.le) hp0)
        (add_nonneg hp0 (mul_nonneg hq1p.le hdr.le))
    linarith
  have hmono : ∀ yn yd : ℝ, 0 < yd → yn / yd ≤ yt → 0 ≤ reg2Poly2 V W0 yn yd →
      0 ≤ reg2PolyL V W0 yn yd → 0 ≤ caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) yt 2 ∧
        0 ≤ caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) yt (caDiffLowerRatio v₁ s) := by
    intro yn yd hyd hy hP2 hPL
    have hev := caCov_regime2_eval V W0 yn yd (by linarith) (by linarith) (by linarith)
      (by linarith) hyd.ne'
    have h2_lo : 0 ≤ caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) (yn / yd) 2 := by
      rw [hq0, hq1, hcw0, hcw1, hev.1]; exact div_nonneg (mul_nonneg hW0_pos.le hP2) (by positivity)
    have hL_lo : 0 ≤ caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) (yn / yd)
        (caDiffLowerRatio v₁ s) := by
      rw [hq0, hq1, hcw0, hcw1, hL, hev.2]
      exact div_nonneg (mul_nonneg hW0_pos.le hPL) (by positivity)
    have hLp : 0 < caDiffLowerRatio v₁ s := by rw [hL]; positivity
    have haff : ∀ dr : ℝ, caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) yt dr -
          caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) (yn / yd) dr = (yt - yn / yd) *
        (q s * cw (s + 1) * (1 - q (s + 1)) * dr +
          (1 - cw s) * q s * (1 - q s) * ((1 - q s) + q (s + 1) * dr)) :=
      fun _ ↦ by dsimp only [caCovStepF]; ring
    exact ⟨by linarith [haff 2, mul_nonneg (sub_nonneg.mpr hy) (hslope 2 two_pos).le],
      by linarith [haff (caDiffLowerRatio v₁ s),
        mul_nonneg (sub_nonneg.mpr hy) (hslope (caDiffLowerRatio v₁ s) hLp).le]⟩
  by_cases hcase : B ^ 2 ≤ 2 * (A + 1) ^ 2
  · have hy_lo : ((W0 + 2) * (V - 1)) / ((V + 1) * W0) ≤ yt := by
      rw [hyt, div_le_div_iff₀ (by positivity) (by positivity)]
      have hB2 : (B : ℝ) ^ 2 ≤ 2 * ((A : ℝ) + 1) ^ 2 := by exact_mod_cast hcase
      have hid : (W0 + 2 * (t : ℝ) + 2) * (V + (t : ℝ) - 1) * ((V + 1) * W0) -
            (W0 + 2) * (V - 1) * ((V + (t : ℝ) + 1) * (W0 + 2 * (t : ℝ))) =
          2 * (t : ℝ) * (2 * ((A : ℝ) + 1) ^ 2 - (B : ℝ) ^ 2 +
            2 * ((A : ℝ) + 1) * (t : ℝ) + 1) := by dsimp only [W0, V]; ring
      have := Nat.cast_nonneg (α := ℝ) t; have := Nat.cast_nonneg (α := ℝ) A
      have hpoly : 0 ≤ 2 * ((A : ℝ) + 1) ^ 2 - (B : ℝ) ^ 2 + 2 * ((A : ℝ) + 1) * (t : ℝ) + 1 := by
        nlinarith
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * (t : ℝ)) hpoly]
    exact hmono ((W0 + 2) * (V - 1)) ((V + 1) * W0) (by positivity) hy_lo
      (regime2_case1_poly A B hsum).1 (regime2_case1_poly A B hsum).2
  · have hB_ge : A + 2 ≤ B := by have := lt_of_not_ge hcase; nlinarith
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 ≤ B)
    have hyd2_pos : 0 < 29 * (B : ℝ) - 9 := by linarith
    have hy_lo : (29 * (B : ℝ) - 19) / (29 * (B : ℝ) - 9) ≤ yt := by
      rw [hyt, div_le_div_iff₀ hyd2_pos (by positivity)]
      have h10 : 5 * ((29 * (B : ℝ) - 9) * ((W0 + 2 * (t : ℝ) + 2) * (V + (t : ℝ) - 1)) -
            (29 * (B : ℝ) - 19) * ((V + (t : ℝ) + 1) * (W0 + 2 * (t : ℝ)))) =
          (10 * ((A : ℝ) + (t : ℝ) + 1) - 7 * ((B : ℝ) - 1)) ^ 2 +
            ((B : ℝ) - 1) * ((B : ℝ) + 99) := by dsimp only [W0, V]; ring
      nlinarith [sq_nonneg (10 * ((A : ℝ) + (t : ℝ) + 1) - 7 * ((B : ℝ) - 1)),
        mul_nonneg (show 0 ≤ (B : ℝ) - 1 by linarith) (show 0 ≤ (B : ℝ) + 99 by linarith)]
    exact hmono (29 * (B : ℝ) - 19) (29 * (B : ℝ) - 9) hyd2_pos hy_lo
      (regime2_case2_poly A B hB_ge).1 (regime2_case2_poly A B hB_ge).2

private lemma caCov_step_ineq {v₁ e₁ k m s : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) :
    let q := caStepProb v₁ e₁; let cw := caCovWeight v₁ e₁
    let x := caIterProb v₁ e₁ k s; let y := caIterProb v₁ e₁ k (s + 1) / x
    let d₀ := caIterDiff v₁ e₁ (k + m) s; let dr := caIterDiff v₁ e₁ (k + m) (s + 1) / d₀
    0 ≤ caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) y dr := by
  intro q cw x y d₀ dr
  have hq0p := caStepProb_pos hv hve (s := s); have hq1p := caStepProb_pos hv hve (s := s + 1)
  have hp0 : 0 ≤ 1 - q s := sub_nonneg.mpr (caStepProb_le_one hv he)
  have hp1 : 0 < 1 - q (s + 1) := sub_pos.mpr (caStepProb_lt_one_of_pos hv he (by omega))
  have hcw0 := caCovWeight_le_one hv (e₁ := e₁) (s := s)
  have hcw1 := caCovWeight_pos hv hve (s := s + 1)
  have hx := caIterProb_pos hv hve he k s; have hd0 := caIterDiff_pos hv hve he (k + m) s
  have hcone2 := caIterDiff_cone hv hve he (k + m) s
  have hL_le : caDiffLowerRatio v₁ s ≤ dr := (le_div_iff₀ hd0).mpr hcone2.1
  have hdr_le : dr ≤ 2 := (div_le_iff₀ hd0).mpr (by simpa [mul_comm] using hcone2.2)
  have hL_pos : 0 < caDiffLowerRatio v₁ s := by
    have : (0 : ℝ) < ((v₁ + s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s - 1)
    have : (0 : ℝ) < ((v₁ + s + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s + 2)
    dsimp only [caDiffLowerRatio]; positivity
  have hdr_pos := hL_pos.trans_le hL_le
  have hy_ge := (le_div_iff₀ hx).mpr (caStepRatioInf_mul_le_caIterProb_succ hv hve he k s)
  let C1 : ℝ := q s * cw (s + 1) * (1 - q (s + 1)) * dr +
    (1 - cw s) * q s * (1 - q s) * ((1 - q s) + q (s + 1) * dr)
  let C0 : ℝ := (1 - q s) ^ 2 * cw s - q s * (1 - q s) * ((1 - q s) + q (s + 1) * dr) -
    cw s * (1 - q s) ^ 2 * ((1 - q s) + q (s + 1) * dr)
  have hC1_pos : 0 < C1 := by
    have : 0 < q s * cw (s + 1) * (1 - q (s + 1)) * dr := by positivity
    have : 0 ≤ (1 - cw s) * q s * (1 - q s) * ((1 - q s) + q (s + 1) * dr) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hcw0) hq0p.le) hp0)
        (add_nonneg hp0 (mul_nonneg hq1p.le hdr_pos.le))
    linarith
  rw [show caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) y dr = C0 + C1 * y by
    dsimp only [caCovStepF, C0, C1]; ring]
  refine le_trans ?_ (by nlinarith : C0 + C1 * caStepRatioInf v₁ e₁ s ≤ C0 + C1 * y)
  rw [show C0 + C1 * caStepRatioInf v₁ e₁ s = C1 * (caStepRatioInf v₁ e₁ s - (-C0) / C1) by
    field_simp; ring]
  refine mul_nonneg hC1_pos.le (sub_nonneg.mpr (le_ciInf fun t ↦ ?_)); rw [div_le_iff₀ hC1_pos]
  suffices hgoal : 0 ≤ C0 + C1 * (q (s + t + 1) / q (s + t)) by linarith
  by_cases h2v : 2 * v₁ ≤ e₁
  · rw [show C0 + C1 * (q (s + t + 1) / q (s + t)) = (q s * (1 - q (s + 1)) *
        (q (s + t + 1) / q (s + t)) - (1 - q s) * q (s + 1)) * dr by
      dsimp only [C0, C1, cw, caCovWeight]; simp only [h2v, ↓reduceIte]; ring]
    exact mul_nonneg (caCov_regime1_corner hv he h2v) hdr_pos.le
  · have h2L : 0 < 2 - caDiffLowerRatio v₁ s := by
      have hb : (0 : ℝ) < ((v₁ + s + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v₁ + s + 2)
      dsimp only [caDiffLowerRatio]; rw [sub_pos, div_lt_iff₀ hb]
      exact_mod_cast (by omega : v₁ + s - 1 < 2 * (v₁ + s + 2))
    have hcs := caCov_regime2_corners (s := s) (t := t) hv hve he h2v
    let yt := q (s + t + 1) / q (s + t)
    exact nonneg_of_mul_nonneg_right (by
      rw [show (2 - caDiffLowerRatio v₁ s) * (C0 + C1 * yt) =
          (dr - caDiffLowerRatio v₁ s) * caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) yt 2 +
            (2 - dr) *
              caCovStepF (q s) (q (s + 1)) (cw s) (cw (s + 1)) yt (caDiffLowerRatio v₁ s) by
        dsimp only [C0, C1, caCovStepF]; ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hL_le) hcs.1)
        (mul_nonneg (sub_nonneg.mpr hdr_le) hcs.2)) h2L

private lemma caCovLower_mul_caIterDiff_le_caCovSurplus {v₁ e₁ m : ℕ} (hv : 3 ≤ v₁)
    (hve : v₁ ≤ e₁) (he : e₁ ≤ v₁ * (v₁ - 1) / 2) :
    ∀ k s : ℕ, caCovLower v₁ e₁ k s * caIterDiff v₁ e₁ (k + m) s ≤ caCovSurplus v₁ e₁ m k s
  | 0, s => by
    simp only [caCovLower, caIterProb_zero, zero_add, caCovSurplus_zero]
    have := (caStepProb_pos hv hve (s := s)).le; have := (caIterDiff_pos hv hve he m s).le
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have := caCovWeight_le_one hv (e₁ := e₁) (s := s)
    calc caCovWeight v₁ e₁ s * (1 - caStepProb v₁ e₁ s) * caStepProb v₁ e₁ s * caIterDiff v₁ e₁ m s
        ≤ 1 * (1 - caStepProb v₁ e₁ s) * caStepProb v₁ e₁ s * caIterDiff v₁ e₁ m s := by gcongr
      _ = caStepProb v₁ e₁ s * (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ m s := by ring
  | k + 1, s => by
    rw [caCovSurplus_succ]; have := (caStepProb_pos hv hve (s := s)).le
    have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
    have ih1 := caCovLower_mul_caIterDiff_le_caCovSurplus (m := m) hv hve he k (s + 1)
    have ih0 := caCovLower_mul_caIterDiff_le_caCovSurplus (m := m) hv hve he k s
    refine le_trans ?_ (by nlinarith :
      caStepProb v₁ e₁ s * (caCovLower v₁ e₁ k (s + 1) * caIterDiff v₁ e₁ (k + m) (s + 1)) +
          (1 - caStepProb v₁ e₁ s) * (caCovLower v₁ e₁ k s * caIterDiff v₁ e₁ (k + m) s) -
          caStepProb v₁ e₁ s * (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ k s *
            caIterDiff v₁ e₁ (k + 1 + m) s ≤ _)
    set x := caIterProb v₁ e₁ k s; set y := caIterProb v₁ e₁ k (s + 1) / x
    set d₀ := caIterDiff v₁ e₁ (k + m) s; set dr := caIterDiff v₁ e₁ (k + m) (s + 1) / d₀
    have hx_pos := caIterProb_pos hv hve he k s; have hd0_pos := caIterDiff_pos hv hve he (k + m) s
    have hxy : caIterProb v₁ e₁ k (s + 1) = x * y := (mul_div_cancel₀ _ hx_pos.ne').symm
    have hdr_eq : caIterDiff v₁ e₁ (k + m) (s + 1) = d₀ * dr := (mul_div_cancel₀ _ hd0_pos.ne').symm
    have hdk : caIterDiff v₁ e₁ k s = x - x * y := by rw [caIterDiff_def, hxy]
    have hid :
        caStepProb v₁ e₁ s * (caCovLower v₁ e₁ k (s + 1) * caIterDiff v₁ e₁ (k + m) (s + 1)) +
            (1 - caStepProb v₁ e₁ s) * (caCovLower v₁ e₁ k s * caIterDiff v₁ e₁ (k + m) s) -
            caStepProb v₁ e₁ s * (1 - caStepProb v₁ e₁ s) * caIterDiff v₁ e₁ k s *
              caIterDiff v₁ e₁ (k + 1 + m) s -
            caCovLower v₁ e₁ (k + 1) s * caIterDiff v₁ e₁ (k + 1 + m) s =
          x * d₀ * caCovStepF (caStepProb v₁ e₁ s) (caStepProb v₁ e₁ (s + 1))
            (caCovWeight v₁ e₁ s) (caCovWeight v₁ e₁ (s + 1)) y dr := by
      rw [show k + 1 + m = k + m + 1 by omega, caIterDiff_succ, caCovLower, caCovLower,
        caCovLower, caCovStepF, caIterProb_succ, hxy, hdk, hdr_eq]; dsimp only [x, d₀]; ring
    rw [← sub_nonneg, hid]
    exact mul_nonneg (mul_nonneg hx_pos.le hd0_pos.le) (caCov_step_ineq hv hve he)

/-- Nonnegativity `0 ≤ caCovSurplus v₁ e₁ m k s` for `3 ≤ v₁`, `v₁ ≤ e₁ ≤ v₁ * (v₁ - 1) / 2`. -/
theorem caCovSurplus_nonneg {v₁ e₁ : ℕ} (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) (m k s : ℕ) : 0 ≤ caCovSurplus v₁ e₁ m k s := by
  have := (caCovWeight_pos hv hve (s := s)).le
  have : 0 ≤ 1 - caStepProb v₁ e₁ s := sub_nonneg.mpr (caStepProb_le_one hv he)
  have := (caIterProb_pos hv hve he k s).le; have := (caIterDiff_pos hv hve he (k + m) s).le
  exact le_trans (by rw [caCovLower]; positivity)
    (caCovLower_mul_caIterDiff_le_caCovSurplus hv hve he k s)

end BackwardCovariance

section CylinderLawBridge

/-- Pure-birth cylinder law for a `1`-indexed event sequence `B : ℕ → Set Ω`. -/
@[expose] def HasPureBirthCylinderLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (v₁ e₁ : ℕ)
    (B : ℕ → Set Ω) : Prop :=
  (∀ n, 1 ≤ n → MeasurableSet (B n)) ∧ ∀ (n : ℕ) (b : Fin n → Bool),
    P.real (⋂ j : Fin n, if b j then B (j.1 + 1) else (B (j.1 + 1))ᶜ) = ∏ j : Fin n,
      if b j then caStepProb v₁ e₁ (#(Finset.univ.filter fun i : Fin n ↦ i < j ∧ b i = true))
      else 1 - caStepProb v₁ e₁ (#(Finset.univ.filter fun i : Fin n ↦ i < j ∧ b i = true))

/-- Definitional unfolding of `ProbabilityTheory.HasPureBirthCylinderLaw`. -/
lemma hasPureBirthCylinderLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v₁ e₁ : ℕ) (B : ℕ → Set Ω) : HasPureBirthCylinderLaw P v₁ e₁ B =
    ((∀ n, 1 ≤ n → MeasurableSet (B n)) ∧ ∀ (n : ℕ) (b : Fin n → Bool),
      P.real (⋂ j : Fin n, if b j then B (j.1 + 1) else (B (j.1 + 1))ᶜ) = ∏ j : Fin n,
        if b j then caStepProb v₁ e₁ (#(Finset.univ.filter fun i : Fin n ↦ i < j ∧ b i = true))
        else 1 - caStepProb v₁ e₁ (#(Finset.univ.filter fun i : Fin n ↦ i < j ∧ b i = true))) :=
  rfl

/-- Logical equivalence characterizing `ProbabilityTheory.HasPureBirthCylinderLaw`. -/
@[simp, grind =] lemma hasPureBirthCylinderLaw_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v₁ e₁ : ℕ} {B : ℕ → Set Ω} : HasPureBirthCylinderLaw P v₁ e₁ B ↔
    ((∀ n, 1 ≤ n → MeasurableSet (B n)) ∧ ∀ (n : ℕ) (b : Fin n → Bool),
      P.real (⋂ j : Fin n, if b j then B (j.1 + 1) else (B (j.1 + 1))ᶜ) = ∏ j : Fin n,
        if b j then caStepProb v₁ e₁ (#(Finset.univ.filter fun i : Fin n ↦ i < j ∧ b i = true))
        else 1 - caStepProb v₁ e₁ (#(Finset.univ.filter fun i : Fin n ↦ i < j ∧ b i = true))) :=
  Iff.rfl

/-- Measurability of `B n` for `1 ≤ n` under `HasPureBirthCylinderLaw`. -/
theorem HasPureBirthCylinderLaw.measurableSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v₁ e₁ : ℕ} {B : ℕ → Set Ω} (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (n : ℕ) (hn : 1 ≤ n) :
    MeasurableSet (B n) := hB.1 n hn

private def birthCyl {Ω : Type*} (B : ℕ → Set Ω) (n : ℕ) (b : Fin n → Bool) : Set Ω :=
  ⋂ j : Fin n, if b j then B (j.1 + 1) else (B (j.1 + 1))ᶜ

private def birthCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ b i = true)

private lemma birthCyl_snoc_true {Ω : Type*} (B : ℕ → Set Ω) {n : ℕ} (b : Fin n → Bool) :
    birthCyl B (n + 1) (Fin.snoc b true) = birthCyl B n b ∩ B (n + 1) := by
  ext ω; simp [birthCyl, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]

private lemma birthCyl_snoc_false {Ω : Type*} (B : ℕ → Set Ω) {n : ℕ} (b : Fin n → Bool) :
    birthCyl B (n + 1) (Fin.snoc b false) = birthCyl B n b \ B (n + 1) := by
  ext ω; simp [birthCyl, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]

private lemma birthCount_snoc {n : ℕ} (b : Fin n → Bool) (a : Bool) :
    birthCount (Fin.snoc b a) = birthCount b + if a = true then 1 else 0 := by
  simp only [birthCount, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]

private lemma birthPrefixCard_snoc_castSucc {n : ℕ} (b : Fin n → Bool) (a : Bool) (k : Fin n) :
    #(Finset.univ.filter fun i : Fin (n + 1) ↦
        i < k.castSucc ∧ (Fin.snoc b a : Fin (n + 1) → Bool) i = true) =
      #(Finset.univ.filter fun i : Fin n ↦ i < k ∧ b i = true) := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_lt_castSucc_iff]
  have hnot : ¬ (Fin.last n < k.castSucc) :=
    fun h ↦ absurd (Fin.castSucc_lt_last k) (not_lt_of_ge h.le)
  simp [hnot]

private lemma birthPrefixCard_snoc_last {n : ℕ} (b : Fin n → Bool) (a : Bool) :
    #(Finset.univ.filter fun i : Fin (n + 1) ↦
        i < Fin.last n ∧ (Fin.snoc b a : Fin (n + 1) → Bool) i = true) = birthCount b := by
  simp only [birthCount, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.castSucc_lt_last, true_and, lt_self_iff_false, false_and, ↓reduceIte,
    add_zero]

private lemma measureReal_birthCyl_snoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v₁ e₁ : ℕ} {B : ℕ → Set Ω} (hB : HasPureBirthCylinderLaw P v₁ e₁ B) {n : ℕ}
    (b : Fin n → Bool) (a : Bool) :
    P.real (birthCyl B (n + 1) (Fin.snoc b a)) = P.real (birthCyl B n b) *
      (if a then caStepProb v₁ e₁ (birthCount b) else 1 - caStepProb v₁ e₁ (birthCount b)) := by
  dsimp only [birthCyl]; rw [hB.2 (n + 1) (Fin.snoc b a), Fin.prod_univ_castSucc, hB.2 n b]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ by
    simp only [Fin.snoc_castSucc, birthPrefixCard_snoc_castSucc])
    (by simp only [Fin.snoc_last, birthPrefixCard_snoc_last])

private lemma measureReal_birthCyl_inter_eq_caIterProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) : ∀ (r k : ℕ) (b : Fin k → Bool),
      P.real (birthCyl B k b ∩ B (k + r + 1)) =
        P.real (birthCyl B k b) * caIterProb v₁ e₁ r (birthCount b)
  | 0, k, b => by
    rw [show birthCyl B k b ∩ B (k + 0 + 1) = birthCyl B (k + 1) (Fin.snoc b true) by
      rw [add_zero, birthCyl_snoc_true], measureReal_birthCyl_snoc hB b true]; simp
  | r + 1, k, b => by
    have hsplit := measureReal_inter_add_sdiff (μ := P) (s := birthCyl B k b ∩ B (k + (r + 1) + 1))
      (hB.measurableSet (k + 1) (by omega)) (measure_ne_top P _)
    have ih1 := measureReal_birthCyl_inter_eq_caIterProb hB r (k + 1) (Fin.snoc b true)
    have ih2 := measureReal_birthCyl_inter_eq_caIterProb hB r (k + 1) (Fin.snoc b false)
    rw [measureReal_birthCyl_snoc hB b true, birthCount_snoc] at ih1
    rw [measureReal_birthCyl_snoc hB b false, birthCount_snoc] at ih2
    simp only [↓reduceIte, Bool.false_eq_true, add_zero] at ih1 ih2
    rw [← hsplit, show (birthCyl B k b ∩ B (k + (r + 1) + 1)) ∩ B (k + 1) =
        birthCyl B (k + 1) (Fin.snoc b true) ∩ B ((k + 1) + r + 1) by
        rw [birthCyl_snoc_true, show k + (r + 1) + 1 = (k + 1) + r + 1 by omega]; ext; simp; tauto,
      show (birthCyl B k b ∩ B (k + (r + 1) + 1)) \ B (k + 1) =
        birthCyl B (k + 1) (Fin.snoc b false) ∩ B ((k + 1) + r + 1) by
        rw [birthCyl_snoc_false, show k + (r + 1) + 1 = (k + 1) + r + 1 by omega]; ext; simp; tauto,
      ih1, ih2, caIterProb_succ]; ring

private lemma measureReal_birthCyl_inter_inter_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (m : ℕ) : ∀ (k j : ℕ) (b : Fin j → Bool),
      P.real (birthCyl B j b ∩ B (j + k + 1) ∩ B (j + k + m + 2)) = P.real (birthCyl B j b) *
        (caIterProb v₁ e₁ k (birthCount b) * caIterProb v₁ e₁ (k + m + 1) (birthCount b) -
          caCovSurplus v₁ e₁ m k (birthCount b))
  | 0, j, b => by
    rw [show birthCyl B j b ∩ B (j + 0 + 1) ∩ B (j + 0 + m + 2) =
        birthCyl B (j + 1) (Fin.snoc b true) ∩ B ((j + 1) + m + 1) by
        rw [birthCyl_snoc_true, show j + 0 + 1 = j + 1 by omega,
          show j + 0 + m + 2 = (j + 1) + m + 1 by omega],
      measureReal_birthCyl_inter_eq_caIterProb hB m (j + 1) (Fin.snoc b true),
      measureReal_birthCyl_snoc hB b true, birthCount_snoc]
    simp only [↓reduceIte, caIterProb_zero, zero_add, caIterProb_succ, caCovSurplus_zero,
      caIterDiff_def]; ring
  | k + 1, j, b => by
    have hsplit := measureReal_inter_add_sdiff (μ := P)
      (s := birthCyl B j b ∩ B (j + (k + 1) + 1) ∩ B (j + (k + 1) + m + 2))
      (hB.measurableSet (j + 1) (by omega)) (measure_ne_top P _)
    have ih1 := measureReal_birthCyl_inter_inter_eq hB m k (j + 1) (Fin.snoc b true)
    have ih2 := measureReal_birthCyl_inter_inter_eq hB m k (j + 1) (Fin.snoc b false)
    rw [measureReal_birthCyl_snoc hB b true, birthCount_snoc] at ih1
    rw [measureReal_birthCyl_snoc hB b false, birthCount_snoc] at ih2
    simp only [↓reduceIte, Bool.false_eq_true, add_zero] at ih1 ih2
    rw [← hsplit, show (birthCyl B j b ∩ B (j + (k + 1) + 1) ∩ B (j + (k + 1) + m + 2)) ∩
        B (j + 1) = birthCyl B (j + 1) (Fin.snoc b true) ∩ B ((j + 1) + k + 1) ∩
        B ((j + 1) + k + m + 2) by
        rw [birthCyl_snoc_true, show j + (k + 1) + 1 = (j + 1) + k + 1 by omega,
          show j + (k + 1) + m + 2 = (j + 1) + k + m + 2 by omega]; ext; simp; tauto,
      show (birthCyl B j b ∩ B (j + (k + 1) + 1) ∩ B (j + (k + 1) + m + 2)) \ B (j + 1) =
        birthCyl B (j + 1) (Fin.snoc b false) ∩ B ((j + 1) + k + 1) ∩
        B ((j + 1) + k + m + 2) by
        rw [birthCyl_snoc_false, show j + (k + 1) + 1 = (j + 1) + k + 1 by omega,
          show j + (k + 1) + m + 2 = (j + 1) + k + m + 2 by omega]; ext; simp; tauto, ih1, ih2]
    conv_rhs =>
      rw [caCovSurplus_succ, caIterProb_succ, show k + 1 + m + 1 = (k + m + 1) + 1 by omega,
        caIterProb_succ, show k + 1 + m = k + m + 1 by omega, caIterDiff_def, caIterDiff_def]
    ring

/-- Marginal event probability formula `P.real (B n) = caIterProb v₁ e₁ (n - 1) 0` for `1 ≤ n`. -/
theorem HasPureBirthCylinderLaw.measureReal_eq_caIterProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) {n : ℕ} (hn : 1 ≤ n) :
    P.real (B n) = caIterProb v₁ e₁ (n - 1) 0 := by
  have h := measureReal_birthCyl_inter_eq_caIterProb hB (n - 1) 0 Fin.elim0
  rwa [show birthCyl B 0 Fin.elim0 = Set.univ by ext ω; simp [birthCyl],
    show birthCount (Fin.elim0 : Fin 0 → Bool) = 0 by simp [birthCount],
    show 0 + (n - 1) + 1 = n by omega, Set.univ_inter, probReal_univ, one_mul] at h

/-- Marginal lower bound `caStepProb v₁ e₁ (n - 1) ≤ P.real (B n)` for `2 ≤ n`. -/
theorem HasPureBirthCylinderLaw.caStepProb_le_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) {n : ℕ} (hn : 2 ≤ n) :
    caStepProb v₁ e₁ (n - 1) ≤ P.real (B n) :=
  (by simpa using caStepProb_add_le_caIterProb hv hve he (n - 1) 0 :
      caStepProb v₁ e₁ (n - 1) ≤ caIterProb v₁ e₁ (n - 1) 0).trans_eq
    (hB.measureReal_eq_caIterProb (by omega : 1 ≤ n)).symm

/-- Strict marginal lower bound `caStepProb v₁ e₁ (n - 1) < P.real (B n)` for `2 ≤ n` when
`3 ≤ n` or `e₁ < v₁ * (v₁ - 1) / 2`. -/
theorem HasPureBirthCylinderLaw.caStepProb_lt_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) {n : ℕ} (hn : 2 ≤ n)
    (hstrict : 3 ≤ n ∨ e₁ < v₁ * (v₁ - 1) / 2) : caStepProb v₁ e₁ (n - 1) < P.real (B n) := by
  rw [hB.measureReal_eq_caIterProb (by omega : 1 ≤ n)]
  rcases hstrict with hn3 | hlt_e
  · simpa using caStepProb_add_lt_caIterProb_of_two_le hv hve he (n - 1) 0 (by omega)
  · simpa using caStepProb_add_lt_caIterProb_of_pos_or_lt hv hve he (n - 1) 0 (by omega)
      (.inr hlt_e)

/-- Conditional probability identity `(P[|⋂ j : Fin (n - 1), B (j.1 + 1)]).real (B n)`. -/
theorem HasPureBirthCylinderLaw.cond_eq_caStepProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁) {n : ℕ}
    (hn : 1 ≤ n) : (P[|⋂ j : Fin (n - 1), B (j.1 + 1)]).real (B n) = caStepProb v₁ e₁ (n - 1) := by
  set H : Set Ω := ⋂ j : Fin (n - 1), B (j.1 + 1)
  have hH_cyl : H = birthCyl B (n - 1) (fun _ ↦ true) := by simp only [H, birthCyl, ↓reduceIte]
  have hH_meas : MeasurableSet H := MeasurableSet.iInter fun j ↦ hB.measurableSet _ (by omega)
  have hH_pos : 0 < P.real H := by
    rw [hH_cyl]; dsimp only [birthCyl]; rw [hB.2 (n - 1) (fun _ ↦ true)]
    exact Finset.prod_pos fun j _ ↦ by simp only [↓reduceIte]; exact caStepProb_pos hv hve
  have hinter : P.real (H ∩ B n) = P.real H * caStepProb v₁ e₁ (n - 1) := by
    have hsnoc := measureReal_birthCyl_snoc hB (fun _ : Fin (n - 1) ↦ true) true
    rw [birthCyl_snoc_true, ← hH_cyl, show birthCount (fun _ : Fin (n - 1) ↦ true) = n - 1 by
      simp [birthCount], show (n - 1) + 1 = n by omega] at hsnoc
    simpa only [↓reduceIte] using hsnoc
  rw [measureReal_def, cond_apply hH_meas P (B n), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hinter]; field_simp [hH_pos.ne']

/-- Strict conditional-versus-marginal inequality `(P[|⋂ j, B (j + 1)]).real (B n) < P.real (B n)`.
-/
theorem HasPureBirthCylinderLaw.cond_lt_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) {n : ℕ} (hn : 2 ≤ n) (hstrict : 3 ≤ n ∨ e₁ < v₁ * (v₁ - 1) / 2) :
    (P[|⋂ j : Fin (n - 1), B (j.1 + 1)]).real (B n) < P.real (B n) :=
  (hB.cond_eq_caStepProb hv hve (by omega)).trans_lt
    (hB.caStepProb_lt_measureReal hv hve he hn hstrict)

/-- Exact pairwise covariance surplus `P.real (B u) * P.real (B v) - P.real (B u ∩ B v)`. -/
theorem HasPureBirthCylinderLaw.measureReal_mul_sub_inter_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) :
    P.real (B u) * P.real (B v) - P.real (B u ∩ B v) =
      caCovSurplus v₁ e₁ (v - u - 1) (u - 1) 0 := by
  have h := measureReal_birthCyl_inter_inter_eq hB (v - u - 1) (u - 1) 0 Fin.elim0
  rw [show birthCyl B 0 Fin.elim0 = Set.univ by ext ω; simp [birthCyl],
    show birthCount (Fin.elim0 : Fin 0 → Bool) = 0 by simp [birthCount],
    show 0 + (u - 1) + 1 = u by omega, show 0 + (u - 1) + (v - u - 1) + 2 = v by omega,
    show (u - 1) + (v - u - 1) + 1 = v - 1 by omega, Set.univ_inter, probReal_univ, one_mul] at h
  rw [hB.measureReal_eq_caIterProb hu, hB.measureReal_eq_caIterProb (by omega : 1 ≤ v), h]; ring

/-- Pairwise negative correlation in real measure for `B_u` and `B_v` (`1 ≤ u, v`, `u ≠ v`). -/
theorem HasPureBirthCylinderLaw.pairwise_neg_corr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) {u v : ℕ} (hu : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u ≠ v) :
    P.real (B u ∩ B v) ≤ P.real (B u) * P.real (B v) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · linarith [hB.measureReal_mul_sub_inter_eq hu hlt,
      caCovSurplus_nonneg hv hve he (v - u - 1) (u - 1) 0]
  · rw [Set.inter_comm, mul_comm (P.real (B u))]
    linarith [hB.measureReal_mul_sub_inter_eq hv1 hgt,
      caCovSurplus_nonneg hv hve he (u - v - 1) (v - 1) 0]

/-- Pairwise negative correlation in `ℝ≥0∞` for `B_u` and `B_v` (`1 ≤ u, v`, `u ≠ v`). -/
theorem HasPureBirthCylinderLaw.pairwise_neg_corr_measure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) {u v : ℕ} (hu : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u ≠ v) :
    P (B u ∩ B v) ≤ P (B u) * P (B v) := by
  rw [← ofReal_measureReal (h := measure_ne_top P _),
    ← ofReal_measureReal (h := measure_ne_top P (B u)),
    ← ofReal_measureReal (h := measure_ne_top P (B v)), ← ENNReal.ofReal_mul measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (hB.pairwise_neg_corr hv hve he hu hv1 huv)

/-- Non-summability of `fun n ↦ P.real (B (n + 1))` under `HasPureBirthCylinderLaw`. -/
theorem HasPureBirthCylinderLaw.not_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ¬ Summable (fun n : ℕ ↦ P.real (B (n + 1))) := by
  refine fun hsum ↦ not_summable_caStepProb hv hve he
    (Summable.of_nonneg_of_le (fun _ ↦ (caStepProb_pos hv hve).le) (fun n ↦ ?_) hsum)
  rcases n with _ | n
  · rw [hB.measureReal_eq_caIterProb le_rfl]; simp
  · exact hB.caStepProb_le_measureReal hv hve he (Nat.succ_le_succ (Nat.succ_le_succ n.zero_le))

/-- Full-measure infinitely-often occurrence `P (Filter.limsup B Filter.atTop) = 1`. -/
theorem HasPureBirthCylinderLaw.measure_limsup_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : P (Filter.limsup B Filter.atTop) = 1 :=
  measure_limsup_eq_one_of_pairwise_neg_corr_one_based hB.1 (fun _ _ hu hv1 huv ↦
    hB.pairwise_neg_corr hv hve he hu hv1 huv) (hB.not_summable_measureReal hv hve he)

/-- Full real-measure infinitely-often occurrence `P.real (Filter.limsup B Filter.atTop) = 1`. -/
theorem HasPureBirthCylinderLaw.measureReal_limsup_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : P.real (Filter.limsup B Filter.atTop) = 1 :=
  measureReal_limsup_eq_one_of_pairwise_neg_corr_one_based hB.1 (fun _ _ hu hv1 huv ↦
    hB.pairwise_neg_corr hv hve he hu hv1 huv) (hB.not_summable_measureReal hv hve he)

/-- Almost-sure infinitely-often occurrence `∀ᵐ ω ∂P, ∃ᶠ n in Filter.atTop, ω ∈ B n`. -/
theorem HasPureBirthCylinderLaw.ae_frequently_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) : ∀ᵐ ω ∂P, ∃ᶠ n in Filter.atTop, ω ∈ B n :=
  ae_frequently_mem_of_pairwise_neg_corr_one_based hB.1 (fun _ _ hu hv1 huv ↦
    hB.pairwise_neg_corr hv hve he hu hv1 huv) (hB.not_summable_measureReal hv hve he)

/-- Logarithmic lower bound on `∑ j ∈ Finset.Icc 1 (n - 1), P.real (B j)` for `2 ≤ n`. -/
theorem HasPureBirthCylinderLaw.sum_measureReal_gt_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ e₁ : ℕ} {B : ℕ → Set Ω}
    (hB : HasPureBirthCylinderLaw P v₁ e₁ B) (hv : 3 ≤ v₁) (hve : v₁ ≤ e₁)
    (he : e₁ ≤ v₁ * (v₁ - 1) / 2) {n : ℕ} (hn : 2 ≤ n) :
    ((e₁ : ℝ) / (3 * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ))) * Real.log ((n : ℝ) - 1) <
      ∑ j ∈ Finset.Icc 1 (n - 1), P.real (B j) := by
  have hre : ∑ j ∈ Finset.Icc 3 (n + 1), caStepProb v₁ e₁ (j - 1) =
      ∑ j ∈ Finset.Icc 1 (n - 1), caStepProb v₁ e₁ (j + 1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      Order.succ_eq_add_one, show n + 1 + 1 - 3 = n - 1 + 1 - 1 by omega]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show 3 + k - 1 = 1 + k + 1 by omega]
  have hcmp : ∑ j ∈ Finset.Icc 1 (n - 1), caStepProb v₁ e₁ (j + 1) <
      ∑ j ∈ Finset.Icc 1 (n - 1), P.real (B j) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun j hj ↦ ?_
    have hstep := caStepProb_strictAnti (by omega : 2 ≤ v₁) hve
      (by have := (Finset.mem_Icc.mp hj).1; omega : j - 1 < j + 1)
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hj2
    · exact hstep.trans_le (by rw [hB.measureReal_eq_caIterProb le_rfl]; simp)
    · exact hstep.trans_le (hB.caStepProb_le_measureReal hv hve he hj2)
  linarith [sum_caStepProb_gt_log hv hve he hn]

end CylinderLawBridge

end Papers.arxiv_2401_11548
