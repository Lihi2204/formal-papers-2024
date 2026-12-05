module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Randomized Rounding for Maximum Coverage (Theory & Counterexample)

This file formalizes the probabilistic analysis of Lemma 1 (`lem:rounding`,
`main.tex:216-225, 534-543`) of Bui and Vu: independent `r`-draw randomized rounding in
expectation, a 1-round MPC expectation protocol, a public Case-1 counterexample to the unqualified
high-probability clause when `OPT_r / L` is unbounded, the sharp high-probability amplification
bound under `optCoverage S r ≤ C₀ * L`, and the data-independent uniform-bit inversion sampler
used by `RoundingMPC`.

## Main definitions

* `singleDrawPMF`, `roundingTrialPMF`, `selectedSets`: independent `r`-draw randomized rounding
  distribution over `Option (Fin m)` (supporting both exact `∑ y_j = r` and slack `∑ y_j ≤ r`).
* `roundingExpProtocol`: 1-round randomized MPC protocol for Lemma 1 Part 1 (expected coverage).
* `discreteDraw`, `discretizeCounts`: data-independent inversion sampler from uniform random bits
  `Fin D` matching `singleDrawPMF` on the discretized weights.

## Main results

* `lem_rounding_expectation`: unconditional expectation guarantee `E[coverage] ≥ (1 - e⁻¹) L`.
* `lem_rounding_exp_mpc`: 1-round `WithinStrictBandwidth` MPC protocol achieving expectation
  `≥ (1 - e⁻¹) L`.
* `exists_coverage_ge_of_lp`: deterministic corollary `(1 - e⁻¹) L ≤ optCoverage S r`.
* `rounding_unbounded_opt_counterexample`, `rounding_unbounded_opt_failure_ge_half`: explicit
  family (`m = 2, k = 1, L = 1, n ≥ 2`) proving that Lemma 1's unqualified high-probability claim
  fails when `OPT_r / L` is unbounded (`Pr[all R trials cover 0] = (1 - 1/n)^R`).
* `lem_rounding_single_fail`, `lem_rounding_hp_prob`: sharp amplification bound under
  `optCoverage S r ≤ C₀ * L`, giving failure probability `≤ exp (- R * ε / (2 * C₀))`.
* `map_uniform_discreteDraw`, `discretizeCounts_spec`: exact correspondence between uniform draws
  on `Fin D` and `singleDrawPMF` on discretized weights.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Independent Randomized Rounding Distribution (`main.tex:535`) -/

/-- Single draw from `{some 0, ..., some (m-1), none}` where `some j` has probability `y j / r`
and `none` absorbs any slack `1 - (∑ j, y j) / r` (which is `0` when `∑ j, y j = r`). -/
noncomputable def singleDrawPMF {m : ℕ} (y : Fin m → ℝ) (r : ℕ)
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) :
    PMF (Option (Fin m)) :=
  ⟨fun o ↦ match o with
    | some j => ENNReal.ofReal (y j / (r : ℝ))
    | none => ENNReal.ofReal (1 - (∑ j : Fin m, y j) / (r : ℝ)),
    by
      have hsum : ∑ o : Option (Fin m),
          (match o with
          | some j => ENNReal.ofReal (y j / (r : ℝ))
          | none => ENNReal.ofReal (1 - (∑ j : Fin m, y j) / (r : ℝ))) = 1 := by
        rw [Fintype.sum_option]
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
        have hnonneg : ∀ j : Fin m, 0 ≤ y j / (r : ℝ) := fun j ↦ div_nonneg (hy0 j) hr_pos.le
        have hslack : 0 ≤ 1 - (∑ j : Fin m, y j) / (r : ℝ) := by
          rw [sub_nonneg, div_le_one hr_pos]
          exact hySum
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnonneg j),
          ← ENNReal.ofReal_add hslack (Finset.sum_nonneg fun j _ ↦ hnonneg j)]
        rw [← Finset.sum_div, sub_add_cancel, ENNReal.ofReal_one]
      rw [← hsum]
      exact hasSum_fintype _⟩

/-- Evaluation of `singleDrawPMF` on `some j` in `ℝ≥0∞`. -/
theorem singleDrawPMF_apply_some {m : ℕ} {y : Fin m → ℝ} {r : ℕ}
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) (j : Fin m) :
    (singleDrawPMF y r hy0 hySum hr) (some j) = ENNReal.ofReal (y j / (r : ℝ)) := by rfl

/-- Evaluation of `singleDrawPMF` on `none` in `ℝ≥0∞`. -/
theorem singleDrawPMF_apply_none {m : ℕ} {y : Fin m → ℝ} {r : ℕ}
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) :
    (singleDrawPMF y r hy0 hySum hr) none = ENNReal.ofReal (1 - (∑ j : Fin m, y j) / (r : ℝ)) := by
  rfl

/-- Evaluation of `singleDrawPMF` on `some j` as a real number. -/
theorem singleDrawPMF_apply_some_toReal {m : ℕ} {y : Fin m → ℝ} {r : ℕ}
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) (j : Fin m) :
    ((singleDrawPMF y r hy0 hySum hr) (some j)).toReal = y j / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  exact ENNReal.toReal_ofReal (div_nonneg (hy0 j) hr_pos.le)

/-- Evaluation of `singleDrawPMF` on `none` as a real number. -/
theorem singleDrawPMF_apply_none_toReal {m : ℕ} {y : Fin m → ℝ} {r : ℕ}
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) :
    ((singleDrawPMF y r hy0 hySum hr) none).toReal = 1 - (∑ j : Fin m, y j) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hslack : 0 ≤ 1 - (∑ j : Fin m, y j) / (r : ℝ) := by
    rw [sub_nonneg, div_le_one hr_pos]
    exact hySum
  exact ENNReal.toReal_ofReal hslack

/-- One randomized rounding trial drawing `r` independent samples from `singleDrawPMF`. -/
noncomputable def roundingTrialPMF {m : ℕ} (y : Fin m → ℝ) (r : ℕ)
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) :
    PMF (Fin r → Option (Fin m)) :=
  pi (fun _ : Fin r ↦ singleDrawPMF y r hy0 hySum hr)

/-- Product-distribution characterization of `roundingTrialPMF`. -/
theorem roundingTrialPMF_eq_pi {m : ℕ} (y : Fin m → ℝ) (r : ℕ)
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) :
    roundingTrialPMF y r hy0 hySum hr =
      pi (fun _ : Fin r ↦ singleDrawPMF y r hy0 hySum hr) := by rfl

/-- Set of distinct indices selected by `r` draws `ω : Fin r → Option (Fin m)`. -/
@[expose] def selectedSets {m r : ℕ} (ω : Fin r → Option (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ ∃ t : Fin r, ω t = some j)

/-- Membership criterion for `selectedSets`. -/
theorem mem_selectedSets {m r : ℕ} (ω : Fin r → Option (Fin m)) (j : Fin m) :
    j ∈ selectedSets ω ↔ ∃ t : Fin r, ω t = some j := by
  simp [selectedSets]

/-- `r` independent draws select at most `r` distinct sets. -/
theorem card_selectedSets_le {m r : ℕ} (ω : Fin r → Option (Fin m)) :
    (selectedSets ω).card ≤ r := by
  have hcard : (selectedSets ω).card ≤ (Finset.univ.image ω).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ some j) ?_ ?_
    · intro j hj
      obtain ⟨t, ht⟩ := (mem_selectedSets ω j).mp hj
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
    · intro a _ b _ h
      exact Option.some.inj h
  exact hcard.trans (Finset.card_image_le.trans (by simp))

/-! ### Lemma 1 Part 1: Expected Coverage, 1-Round MPC Protocol, and Deterministic Corollary -/

/-- Probability that element `i` is not covered in one trial equals `(1 - q_i / r) ^ r`,
where `q_i = ∑_{j : i ∈ S j} y_j`. -/
theorem prob_not_covered_eq {n m r : ℕ} (S : Fin m → Finset (Fin n))
    {y : Fin m → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r)
    (i : Fin n) :
    ∑ ω : Fin r → Option (Fin m),
        ((roundingTrialPMF y r hy0 hySum hr) ω).toReal *
          (if i ∈ covered S (selectedSets ω) then (0 : ℝ) else 1) =
      (1 - (∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j) / (r : ℝ)) ^ r := by
  let p := singleDrawPMF y r hy0 hySum hr
  let good : Option (Fin m) → ℝ := fun o ↦
    match o with
    | none => 1
    | some j => if i ∈ S j then 0 else 1
  have hind : ∀ ω : Fin r → Option (Fin m),
      (if i ∈ covered S (selectedSets ω) then (0 : ℝ) else 1) = ∏ t : Fin r, good (ω t) := by
    intro ω
    by_cases hcov : i ∈ covered S (selectedSets ω)
    · simp only [hcov, ↓reduceIte]
      rw [mem_covered_iff] at hcov
      obtain ⟨j, hj, hiS⟩ := hcov
      obtain ⟨t, ht⟩ := (mem_selectedSets ω j).mp hj
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [good, ht, hiS])
    · simp only [hcov, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun t _ ↦ ?_
      cases hω : ω t with
      | none => rfl
      | some j =>
        have hi : i ∉ S j := fun hiS ↦ hcov (by
          rw [mem_covered_iff]; exact ⟨j, (mem_selectedSets ω j).mpr ⟨t, hω⟩, hiS⟩)
        simp [good, hi]
  have hprod : ∀ ω : Fin r → Option (Fin m),
      ((roundingTrialPMF y r hy0 hySum hr) ω).toReal *
          (if i ∈ covered S (selectedSets ω) then (0 : ℝ) else 1) =
        ∏ t : Fin r, (p (ω t)).toReal * good (ω t) := by
    intro ω
    rw [hind ω, roundingTrialPMF, pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin r) (o : Option (Fin m)) ↦ (p o).toReal * good o)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_option]
  simp only [good, mul_one, p, singleDrawPMF_apply_none_toReal hy0 hySum hr,
    singleDrawPMF_apply_some_toReal hy0 hySum hr]
  have hsplit :
      ∑ j : Fin m, y j / (r : ℝ) * (if i ∈ S j then (0 : ℝ) else 1) =
        (∑ j : Fin m, y j) / (r : ℝ) -
          (∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j) / (r : ℝ) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j ↦ i ∈ S j) (fun j ↦ y j / (r : ℝ))]
    have h1 :
        ∑ j : Fin m, y j / (r : ℝ) * (if i ∈ S j then (0 : ℝ) else 1) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ i ∈ S j), y j / (r : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [h1]
    ring
  linarith

/-- Convexity inequality `exp (-x) ≤ 1 - (1 - exp (-1)) * x` for `x ∈ [0, 1]`. -/
private theorem exp_neg_le_one_sub_one_sub_exp_neg_one_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - (1 - Real.exp (-1)) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

/-- Lemma 1 Part 1 (`lem:rounding`, `main.tex:216-225`):
randomized rounding produces at most `r` sets whose expected coverage is at least
`(1 - e⁻¹) * L`. Holds for both `∑ y_j = r` and `∑ y_j ≤ r`. -/
theorem lem_rounding_expectation {n m r : ℕ} (S : Fin m → Finset (Fin n))
    {x : Fin n → ℝ} {y : Fin m → ℝ} {L : ℝ}
    (hr : 0 < r)
    (hxL : L ≤ ∑ i : Fin n, x i)
    (hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j)
    (hySum : ∑ j : Fin m, y j ≤ (r : ℝ))
    (hbox : InUnitBox x y) :
    (1 - Real.exp (-1)) * L ≤
      ∑ ω : Fin r → Option (Fin m),
        ((roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr) ω).toReal *
          (coverage S (selectedSets ω) : ℝ) := by
  let μ := roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr
  have hsum_prob : ∑ ω : Fin r → Option (Fin m), (μ ω).toReal = 1 := by
    have ht := μ.tsum_coe
    rw [tsum_fintype] at ht
    rw [← ENNReal.toReal_sum (fun ω _ ↦ μ.apply_ne_top ω), ht, ENNReal.toReal_one]
  have hexp_eq :
      ∑ ω : Fin r → Option (Fin m), (μ ω).toReal * (coverage S (selectedSets ω) : ℝ) =
        ∑ i : Fin n,
          (1 - ∑ ω : Fin r → Option (Fin m),
            (μ ω).toReal * (if i ∈ covered S (selectedSets ω) then (0 : ℝ) else 1)) := by
    have hcov_sum : ∀ ω : Fin r → Option (Fin m),
        (coverage S (selectedSets ω) : ℝ) =
          ∑ i : Fin n, (if i ∈ covered S (selectedSets ω) then (1 : ℝ) else 0) := by
      intro ω
      exact coverage_eq_sum_boole S (selectedSets ω)
    simp_rw [hcov_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∀ ω : Fin r → Option (Fin m),
        (μ ω).toReal * (if i ∈ covered S (selectedSets ω) then (1 : ℝ) else 0) =
          (μ ω).toReal -
            (μ ω).toReal * (if i ∈ covered S (selectedSets ω) then (0 : ℝ) else 1) := by
      intro ω; split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, hsum_prob]
  rw [hexp_eq]
  have hterm : ∀ i : Fin n,
      (1 - Real.exp (-1)) * x i ≤
        1 - ∑ ω : Fin r → Option (Fin m),
          (μ ω).toReal * (if i ∈ covered S (selectedSets ω) then (0 : ℝ) else 1) := by
    intro i
    rw [prob_not_covered_eq S (fun j ↦ (hbox.2 j).1) hySum hr i]
    let q := ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hq_le_r : q ≤ (r : ℝ) :=
      (Finset.sum_le_univ_sum_of_nonneg (fun j ↦ (hbox.2 j).1)).trans hySum
    have hpow : (1 - q / (r : ℝ)) ^ r ≤ Real.exp (-q) :=
      Real.one_sub_pow_le_exp ((div_le_one hr_pos).mpr hq_le_r)
        (by rw [mul_div_cancel₀ q hr_pos.ne'])
    have hexp_mono : Real.exp (-q) ≤ Real.exp (-x i) :=
      Real.exp_le_exp.mpr (neg_le_neg (hcov i))
    have hconv := exp_neg_le_one_sub_one_sub_exp_neg_one_mul (hbox.1 i).1 (hbox.1 i).2
    linarith
  calc
    (1 - Real.exp (-1)) * L ≤ (1 - Real.exp (-1)) * ∑ i : Fin n, x i :=
      mul_le_mul_of_nonneg_left hxL (by
        have h1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith)
    _ = ∑ i : Fin n, (1 - Real.exp (-1)) * x i := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n,
          (1 - ∑ ω : Fin r → Option (Fin m),
            (μ ω).toReal * (if i ∈ covered S (selectedSets ω) then (0 : ℝ) else 1)) :=
      Finset.sum_le_sum fun i _ ↦ hterm i

/-- 1-round randomized MPC protocol for Lemma 1 Part 1 (`main.tex:224`): machine `0` draws `r`
independent sets from `singleDrawPMF` locally in `1` round with `0` communication and outputs the
encoded sub-collection `I` of cardinality `≤ r`. -/
@[expose] noncomputable def roundingExpProtocol (n m r : ℕ) (y : Fin m → ℝ)
    (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j : Fin m, y j ≤ (r : ℝ)) (hr : 0 < r) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  { init := fun _ setJ ↦ encodeFinset setJ
    steps :=
      [{ Coin := fun _ ↦ Fin r → Option (Fin m)
         coinDist := fun _ ↦ roundingTrialPMF y r hy0 hySum hr
         send := fun _ _ _ _ ↦ []
         update := fun v mem c _ ↦
           if v.val = 0 then encodeFinset (selectedSets c) else mem }]
    output := fun v mem ↦ if v.val = 0 then decodeFinset m mem else ∅ }

/-- Lemma 1 Part 1 in the MPC model (`main.tex:224`): `roundingExpProtocol` runs in `1` round with
`WithinStrictBandwidth (max n m)` bits, always outputs at most `r` sets on machine `0`, and
achieves expected coverage at least `(1 - e⁻¹) * L`. -/
theorem lem_rounding_exp_mpc {n m r : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin n))
    {x : Fin n → ℝ} {y : Fin m → ℝ} {L : ℝ}
    (hr : 0 < r)
    (hxL : L ≤ ∑ i : Fin n, x i)
    (hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j)
    (hySum : ∑ j : Fin m, y j ≤ (r : ℝ))
    (hbox : InUnitBox x y) :
    let proto := roundingExpProtocol n m r y (fun j ↦ (hbox.2 j).1) hySum hr
    proto.rounds = 1 ∧
    proto.WithinStrictBandwidth (max n m) S ∧
    (∀ out ∈ (proto.run S).support, (out ⟨0, hm⟩).card ≤ r) ∧
    (1 - Real.exp (-1)) * L ≤
      ∑' out, ((proto.run S) out).toReal * (coverage S (out ⟨0, hm⟩) : ℝ) := by
  intro proto
  let μ := roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr
  have hrun :
      proto.run S = μ.map (fun ω (v : Fin m) ↦ if v.val = 0 then selectedSets ω else ∅) := by
    rw [MPCProtocol.run_eq_map]
    unfold proto roundingExpProtocol
    dsimp only
    rw [runSteps_cons]
    have hnil : runSteps ([] : List (MPCRound m)) = PMF.pure := funext fun mem ↦ runSteps_nil mem
    rw [hnil, PMF.bind_pure]
    rw [MPCRound.step_eq_map]
    let r0 : MPCRound m :=
      { Coin := fun _ ↦ Fin r → Option (Fin m)
        coinDist := fun _ ↦ μ
        send := fun _ _ _ _ ↦ []
        update := fun v mem c _ ↦ if v.val = 0 then encodeFinset (selectedSets c) else mem }
    have hnm : r0.nextMem (fun u ↦ encodeFinset (S u)) =
        fun c v ↦ if v.val = 0 then encodeFinset (selectedSets (c v)) else encodeFinset (S v) :=
      funext fun c ↦ funext fun v ↦ MPCRound.nextMem_apply r0 _ c v
    change (PMF.map (r0.nextMem fun u ↦ encodeFinset (S u)) (pi r0.coinDist)).map _ = _
    rw [hnm]
    have heq :
        (fun c : Fin m → Fin r → Option (Fin m) ↦ fun v : Fin m ↦
          if v.val = 0 then encodeFinset (selectedSets (c v)) else encodeFinset (S v)) =
        (fun c ↦ fun v : Fin m ↦
          if v.val = 0 then encodeFinset (selectedSets (c ⟨0, hm⟩)) else encodeFinset (S v)) := by
      funext c v
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hm⟩ := Fin.ext hv; subst hv0; rfl
      · simp [hv]
    rw [heq, PMF.map_comp]
    have hfun :
        ((fun (mem : Fin m → List Bool) (u : Fin m) ↦
            if u.val = 0 then decodeFinset m (mem u) else ∅) ∘
          fun c (v : Fin m) ↦
            if v.val = 0 then encodeFinset (selectedSets (c ⟨0, hm⟩)) else encodeFinset (S v)) =
        (fun ω (v : Fin m) ↦ if v.val = 0 then selectedSets ω else ∅) ∘
          (fun c : Fin m → Fin r → Option (Fin m) ↦ c ⟨0, hm⟩) := by
      funext c v
      dsimp only [Function.comp_apply]
      split_ifs
      · exact decodeFinset_encodeFinset _
      · rfl
    rw [hfun, ← PMF.map_comp]
    have hpi : (pi (fun _ : Fin m ↦ μ)).map (fun c ↦ c ⟨0, hm⟩) = μ :=
      pi_map_eval (fun _ : Fin m ↦ μ) ⟨0, hm⟩
    exact congrArg (PMF.map _) hpi
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine ⟨fun u ↦ by simp [proto, roundingExpProtocol],
      fun c _ ↦ ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun v ↦ by
        rw [MPCRound.nextMem_apply]; simp only [proto, roundingExpProtocol]
        split_ifs <;> simp⟩⟩
  · intro out hout
    rw [hrun, PMF.mem_support_map_iff] at hout
    obtain ⟨ω, _, rfl⟩ := hout
    simpa using card_selectedSets_le ω
  · rw [hrun]
    have htsum := tsum_toReal_map_mul_natCast μ
      (fun ω (v : Fin m) ↦ if v.val = 0 then selectedSets ω else ∅)
      (fun out ↦ coverage S (out ⟨0, hm⟩))
    rw [htsum]
    simpa using lem_rounding_expectation S hr hxL hcov hySum hbox

/-- Deterministic integrality-gap corollary of Lemma 1 Part 1:
any fractional LP solution of value `L` with budget `∑ y_j ≤ r` certifies
`(1 - e⁻¹) * L ≤ optCoverage S r`. Used directly in Remark L131 (deterministic value
approximation). -/
theorem exists_coverage_ge_of_lp {n m r : ℕ} (S : Fin m → Finset (Fin n))
    {x : Fin n → ℝ} {y : Fin m → ℝ} {L : ℝ}
    (hr : 0 < r)
    (hxL : L ≤ ∑ i : Fin n, x i)
    (hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j)
    (hySum : ∑ j : Fin m, y j ≤ (r : ℝ))
    (hbox : InUnitBox x y) :
    (1 - Real.exp (-1)) * L ≤ (optCoverage S r : ℝ) := by
  let μ := roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr
  have hexp := lem_rounding_expectation S hr hxL hcov hySum hbox
  have hle :
      ∑ ω : Fin r → Option (Fin m), (μ ω).toReal * (coverage S (selectedSets ω) : ℝ) ≤
        (optCoverage S r : ℝ) := by
    have hupper : ∀ ω : Fin r → Option (Fin m),
        (coverage S (selectedSets ω) : ℝ) ≤ (optCoverage S r : ℝ) := fun ω ↦ by
      exact_mod_cast coverage_le_optCoverage S (card_selectedSets_le ω)
    exact sum_mul_le μ (fun ω ↦ (coverage S (selectedSets ω) : ℝ)) (optCoverage S r : ℝ) hupper
  exact hexp.trans hle

/-! ### Case-1 Counterexample to Unqualified Lemma 1 Part 2 (`main.tex:224-225, 534-538`) -/

/-- Public Case-1 disproof of the unqualified high-probability clause of Lemma 1
(`main.tex:224-225, 534-538`): on the valid instance `m = 2, k = 1, L = 1`, `S_0 = [n]`, `S_1 = ∅`,
`y = (1/n, 1 - 1/n)`, `x_i = 1/n`, all four hypotheses of Lemma 1 hold, yet `R` independent
rounding trials cover `0` elements with exact probability `(1 - 1 / n) ^ R`. -/
theorem rounding_unbounded_opt_counterexample (n R : ℕ) (hn : 2 ≤ n) :
    let S : Fin 2 → Finset (Fin n) := fun j ↦ if j.val = 0 then Finset.univ else ∅
    let x : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
    let y : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 / (n : ℝ) else 1 - 1 / (n : ℝ)
    (1 : ℝ) ≤ ∑ i : Fin n, x i ∧
    (∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j) ∧
    ∑ j : Fin 2, y j = 1 ∧
    InUnitBox x y ∧
    ∃ (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j, y j ≤ ((1 : ℕ) : ℝ)),
      ((pi (fun _ : Fin R ↦ roundingTrialPMF y 1 hy0 hySum Nat.one_pos)).toOuterMeasure
        {Ω | ∀ g : Fin R, coverage S (selectedSets (Ω g)) = 0}).toReal =
        (1 - 1 / (n : ℝ)) ^ R := by
  intro S x y
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1n_le1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
  have h1n_pos : 0 ≤ 1 / (n : ℝ) := by positivity
  have hxsum : ∑ i : Fin n, x i = 1 := by
    simp [x, div_eq_mul_inv, mul_inv_cancel₀ hn_pos.ne']
  have hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j := by
    intro i
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ i ∈ S j) = {⟨0, by decide⟩} := by
      ext j
      fin_cases j <;> simp [S]
    rw [hfilt, Finset.sum_singleton]
    simp [x, y]
  have hysum : ∑ j : Fin 2, y j = 1 := by
    rw [Fin.sum_univ_two]
    simp [y]
  have hysum1 : ∑ j : Fin 2, y j ≤ ((1 : ℕ) : ℝ) := by simpa using hysum.le
  have hbox : InUnitBox x y := by
    refine ⟨fun _ ↦ ⟨h1n_pos, h1n_le1⟩, fun j ↦ ?_⟩
    fin_cases j
    · exact ⟨h1n_pos, h1n_le1⟩
    · simp only [y, one_ne_zero, ↓reduceIte, Set.mem_Icc]
      constructor <;> linarith
  refine ⟨hxsum.ge, hcov, hysum, hbox, fun j ↦ (hbox.2 j).1, hysum1, ?_⟩
  let μ1 := roundingTrialPMF y 1 (fun j ↦ (hbox.2 j).1) hysum1 Nat.one_pos
  let μR := pi (fun _ : Fin R ↦ μ1)
  let ω1 : Fin 1 → Option (Fin 2) := fun _ ↦ some ⟨1, by decide⟩
  let Ω1 : Fin R → Fin 1 → Option (Fin 2) := fun _ ↦ ω1
  have hμ1_ω1 : (μ1 ω1).toReal = 1 - 1 / (n : ℝ) := by
    simp only [μ1, roundingTrialPMF, pi_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_one, ω1, singleDrawPMF_apply_some_toReal]
    simp [y]
  have hμ1_none : (μ1 (fun _ ↦ none)).toReal = 0 := by
    simp only [μ1, roundingTrialPMF, pi_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_one, singleDrawPMF_apply_none_toReal, hysum]
    norm_num
  have hsum_event :
      (μR.toOuterMeasure {Ω | ∀ g : Fin R, coverage S (selectedSets (Ω g)) = 0}).toReal =
        ∑ Ω : Fin R → Fin 1 → Option (Fin 2),
          if (∀ g : Fin R, coverage S (selectedSets (Ω g)) = 0) then (μR Ω).toReal else 0 := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun Ω _ ↦ ?_
    by_cases h : ∀ g : Fin R, coverage S (selectedSets (Ω g)) = 0 <;> simp [h]
  rw [hsum_event]
  have hsingle : ∀ Ω : Fin R → Fin 1 → Option (Fin 2),
      (if (∀ g : Fin R, coverage S (selectedSets (Ω g)) = 0) then (μR Ω).toReal else 0) =
        if Ω = Ω1 then (μR Ω1).toReal else 0 := by
    intro Ω
    by_cases hEq : Ω = Ω1
    · subst hEq
      have hcov0 : ∀ g : Fin R, coverage S (selectedSets (Ω1 g)) = 0 := by
        intro g
        have hsel : selectedSets (Ω1 g) = {⟨1, by decide⟩} := by
          ext j
          simp only [selectedSets, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Ω1, ω1]
          exact ⟨fun ⟨_, h⟩ ↦ (Option.some.inj h).symm, fun h ↦ ⟨0, by rw [h]⟩⟩
        rw [hsel]
        simp [coverage_eq_card_covered, covered_eq_biUnion, S]
      simp [hcov0]
    · simp only [hEq, ↓reduceIte]
      split_ifs with hzero
      · obtain ⟨g, hg⟩ : ∃ g : Fin R, Ω g ≠ ω1 := by
          by_contra hall
          push Not at hall
          exact hEq (funext hall)
        have hval : Ω g 0 ≠ some ⟨1, by decide⟩ := fun h ↦
          hg (funext fun t ↦ by rw [Fin.eq_zero t]; exact h)
        cases ho : Ω g 0 with
        | none =>
          have h0 : μ1 (Ω g) = 0 := by
            have heq : Ω g = fun _ ↦ none := funext fun t ↦ by rw [Fin.eq_zero t]; exact ho
            rw [heq]
            exact ((ENNReal.toReal_eq_zero_iff _).mp hμ1_none).resolve_right (μ1.apply_ne_top _)
          have hR0 : μR Ω = 0 := by
            rw [show μR Ω = ∏ g', μ1 (Ω g') from pi_apply _ _]
            exact Finset.prod_eq_zero (Finset.mem_univ g) h0
          simp [hR0]
        | some j =>
          fin_cases j
          · have hcov_n : coverage S (selectedSets (Ω g)) = n := by
              have h0mem : (⟨0, by decide⟩ : Fin 2) ∈ selectedSets (Ω g) :=
                (mem_selectedSets _ _).mpr ⟨0, ho⟩
              have huniv : covered S (selectedSets (Ω g)) = Finset.univ := by
                ext i
                simp only [mem_covered_iff, Finset.mem_univ, iff_true]
                exact ⟨⟨0, by decide⟩, h0mem, by simp [S]⟩
              simp [coverage_eq_card_covered, huniv]
            have := hzero g
            omega
          · exact absurd ho hval
      · rfl
  simp_rw [hsingle]
  rw [Finset.sum_ite_eq' Finset.univ Ω1]
  simp only [Finset.mem_univ, ↓reduceIte, μR, pi_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Ω1, ENNReal.toReal_pow, hμ1_ω1]

/-- Quantitative corollary of `rounding_unbounded_opt_counterexample`: for any trial count `R`,
choosing `n = 2 * R + 2` makes all `R` trials cover `0` elements with probability `≥ 1 / 2`. -/
theorem rounding_unbounded_opt_failure_ge_half (R : ℕ) :
    let n := 2 * R + 2
    let S : Fin 2 → Finset (Fin n) := fun j ↦ if j.val = 0 then Finset.univ else ∅
    let y : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 / (n : ℝ) else 1 - 1 / (n : ℝ)
    ∃ (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j, y j ≤ ((1 : ℕ) : ℝ)),
      (1 / 2 : ℝ) ≤
        ((pi (fun _ : Fin R ↦ roundingTrialPMF y 1 hy0 hySum Nat.one_pos)).toOuterMeasure
          {Ω | ∀ g : Fin R, coverage S (selectedSets (Ω g)) = 0}).toReal := by
  intro n S y
  obtain ⟨_, _, _, _, hy0, hySum, hprob⟩ := rounding_unbounded_opt_counterexample n R (by omega)
  refine ⟨hy0, hySum, ?_⟩
  rw [hprob]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbern : 1 - (R : ℝ) * (1 / (n : ℝ)) ≤ (1 - 1 / (n : ℝ)) ^ R := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (n : ℝ)) by
      have : (1 / (n : ℝ)) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (show 1 ≤ n by omega)
      linarith) R
    simpa [sub_eq_add_neg, mul_neg] using h1
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (R : ℝ) * (1 / (n : ℝ)) := by
    have h2R : (2 : ℝ) * (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * R ≤ n by omega)
    have hdiv : (R : ℝ) * (1 / (n : ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  linarith

/-! ### Sharp Repair of Lemma 1 Part 2 Under `optCoverage S r ≤ C₀ * L` -/

/-- Single-trial failure probability bound under `optCoverage S r ≤ C₀ * L`:
applying Markov's inequality to the nonnegative shortfall `U = C₀ * L - coverage(I)` yields
`Pr[coverage(I) < (1 - e⁻¹ - ε) * L] ≤ 1 - ε / (2 * C₀)`. -/
theorem lem_rounding_single_fail {n m r : ℕ} (S : Fin m → Finset (Fin n))
    {x : Fin n → ℝ} {y : Fin m → ℝ} {L C₀ ε : ℝ}
    (hr : 0 < r)
    (hxL : L ≤ ∑ i : Fin n, x i)
    (hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j)
    (hySum : ∑ j : Fin m, y j ≤ (r : ℝ))
    (hbox : InUnitBox x y)
    (hL_pos : 0 < L) (_hC₀_pos : 0 < C₀) (hε_pos : 0 < ε) (hε_le : ε ≤ C₀)
    (hopt_le : (optCoverage S r : ℝ) ≤ C₀ * L) :
    ((roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr).toOuterMeasure
      {ω | (coverage S (selectedSets ω) : ℝ) < (1 - Real.exp (-1) - ε) * L}).toReal ≤
      1 - ε / (2 * C₀) := by
  let μ := roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr
  let a := C₀ - 1 + Real.exp (-1)
  have h1e_le_C₀ : 1 - Real.exp (-1) ≤ C₀ := by
    have hdet := exists_coverage_ge_of_lp S hr hxL hcov hySum hbox
    nlinarith
  have ha_lt_C₀ : a < C₀ := by
    have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [a]; linarith
  have hb_pos : 0 < (a + ε) * L := mul_pos (by simp only [a]; linarith) hL_pos
  have hexp := lem_rounding_expectation S hr hxL hcov hySum hbox
  have hsum_prob : ∑ ω : Fin r → Option (Fin m), (μ ω).toReal = 1 := by
    have ht := μ.tsum_coe
    rw [tsum_fintype] at ht
    rw [← ENNReal.toReal_sum (fun ω _ ↦ μ.apply_ne_top ω), ht, ENNReal.toReal_one]
  let fail : Set (Fin r → Option (Fin m)) :=
    {ω | (coverage S (selectedSets ω) : ℝ) < (1 - Real.exp (-1) - ε) * L}
  have hmarkov :
      ((a + ε) * L) * (μ.toOuterMeasure fail).toReal ≤ a * L := by
    classical
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    have hU : ∀ ω : Fin r → Option (Fin m),
        0 ≤ C₀ * L - (coverage S (selectedSets ω) : ℝ) := fun ω ↦ by
      have hle : (coverage S (selectedSets ω) : ℝ) ≤ (optCoverage S r : ℝ) := by
        exact_mod_cast coverage_le_optCoverage S (card_selectedSets_le ω)
      linarith
    have hterm : ∀ ω : Fin r → Option (Fin m),
        ((a + ε) * L) * (if ω ∈ fail then (μ ω).toReal else 0) ≤
          (μ ω).toReal * (C₀ * L - (coverage S (selectedSets ω) : ℝ)) := by
      intro ω
      split_ifs with hω
      · have hlt : (coverage S (selectedSets ω) : ℝ) < (1 - Real.exp (-1) - ε) * L := hω
        have hgap : (a + ε) * L ≤ C₀ * L - (coverage S (selectedSets ω) : ℝ) := by
          simp only [a]; linarith
        nlinarith [ENNReal.toReal_nonneg (a := μ ω)]
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (hU ω)
    calc
      ∑ ω, ((a + ε) * L) * (if ω ∈ fail then (μ ω).toReal else 0)
          ≤ ∑ ω, (μ ω).toReal * (C₀ * L - (coverage S (selectedSets ω) : ℝ)) :=
            Finset.sum_le_sum fun ω _ ↦ hterm ω
      _ = C₀ * L * (∑ ω, (μ ω).toReal) -
            ∑ ω, (μ ω).toReal * (coverage S (selectedSets ω) : ℝ) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ (C₀ * L)]
      _ ≤ a * L := by
            rw [hsum_prob, mul_one]
            simp only [a]; linarith
  have hprob_le : (μ.toOuterMeasure fail).toReal ≤ a / (a + ε) := by
    have h1 : (μ.toOuterMeasure fail).toReal ≤ (a * L) / ((a + ε) * L) :=
      (le_div_iff₀ hb_pos).mpr (by linarith)
    rwa [mul_div_mul_right _ _ hL_pos.ne'] at h1
  have hab_le : a / (a + ε) ≤ 1 - ε / (2 * C₀) := by
    have hae_pos : 0 < a + ε := by simp only [a]; linarith
    rw [show a / (a + ε) = 1 - ε / (a + ε) by field_simp [hae_pos.ne']; ring]
    have hdiv : ε / (2 * C₀) ≤ ε / (a + ε) :=
      div_le_div_of_nonneg_left hε_pos.le hae_pos (by linarith)
    linarith
  exact hprob_le.trans hab_le

/-- Multi-trial failure probability bound: across `R` independent rounding trials, the probability
that every trial covers fewer than `(1 - e⁻¹ - ε) * L` elements is at most
`exp (- R * ε / (2 * C₀))`. -/
theorem lem_rounding_hp_prob {n m r : ℕ} (S : Fin m → Finset (Fin n))
    {x : Fin n → ℝ} {y : Fin m → ℝ} {L C₀ ε : ℝ} (R : ℕ)
    (hr : 0 < r)
    (hxL : L ≤ ∑ i : Fin n, x i)
    (hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j)
    (hySum : ∑ j : Fin m, y j ≤ (r : ℝ))
    (hbox : InUnitBox x y)
    (hL_pos : 0 < L) (hC₀_pos : 0 < C₀) (hε_pos : 0 < ε) (hε_le : ε ≤ C₀)
    (hopt_le : (optCoverage S r : ℝ) ≤ C₀ * L) :
    ((pi (fun _ : Fin R ↦ roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr)).toOuterMeasure
      {Ω | ∀ g : Fin R, (coverage S (selectedSets (Ω g)) : ℝ) <
        (1 - Real.exp (-1) - ε) * L}).toReal ≤
      Real.exp (-((R : ℝ) * ε / (2 * C₀))) := by
  let μ := roundingTrialPMF y r (fun j ↦ (hbox.2 j).1) hySum hr
  let fail : Set (Fin r → Option (Fin m)) :=
    {ω | (coverage S (selectedSets ω) : ℝ) < (1 - Real.exp (-1) - ε) * L}
  have hsingle : (μ.toOuterMeasure fail).toReal ≤ 1 - ε / (2 * C₀) :=
    lem_rounding_single_fail S hr hxL hcov hySum hbox hL_pos hC₀_pos hε_pos hε_le hopt_le
  have hprod_eq :
      ((pi (fun _ : Fin R ↦ μ)).toOuterMeasure {Ω | ∀ g : Fin R, Ω g ∈ fail}).toReal =
        ((μ.toOuterMeasure fail).toReal) ^ R := by
    classical
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    have hfactor : ∀ Ω : Fin R → Fin r → Option (Fin m),
        (if (∀ g : Fin R, Ω g ∈ fail) then (pi (fun _ : Fin R ↦ μ) Ω).toReal else 0) =
          ∏ g : Fin R, (if Ω g ∈ fail then (μ (Ω g)).toReal else 0) := by
      intro Ω
      by_cases hall : ∀ g : Fin R, Ω g ∈ fail
      · simp [hall, pi_apply, ENNReal.toReal_prod]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨g, hg⟩ := hall
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ g)
          (ite_eq_right_iff.mpr fun h ↦ absurd h hg)
    trans ∑ Ω : Fin R → Fin r → Option (Fin m),
        ∏ g : Fin R, (if Ω g ∈ fail then (μ (Ω g)).toReal else 0)
    · exact Finset.sum_congr rfl fun Ω _ ↦ by simpa using hfactor Ω
    rw [← Fintype.prod_sum (fun (_ : Fin R) (ω : Fin r → Option (Fin m)) ↦
      if ω ∈ fail then (μ ω).toReal else 0)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show {Ω : Fin R → Fin r → Option (Fin m) |
      ∀ g : Fin R, (coverage S (selectedSets (Ω g)) : ℝ) < (1 - Real.exp (-1) - ε) * L} =
      {Ω | ∀ g : Fin R, Ω g ∈ fail} from rfl, hprod_eq]
  have hpow_le : ((μ.toOuterMeasure fail).toReal) ^ R ≤ (1 - ε / (2 * C₀)) ^ R :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hsingle R
  have hexp_le : (1 - ε / (2 * C₀)) ^ R ≤ Real.exp (-((R : ℝ) * ε / (2 * C₀))) :=
    Real.one_sub_pow_le_exp
      (by
        have h1 : ε / (2 * C₀) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith)
      (by rw [mul_div_assoc])
  exact hpow_le.trans hexp_le

/-! ### Data-Independent Uniform-Bit Inversion Sampler -/

/-- Scan helper for `discreteDraw`: returns the first index `j` whose prefix sum exceeds `u`. -/
@[expose] def discreteDrawAux {m : ℕ} (counts : Fin m → ℕ) (u : ℕ) : ℕ → ℕ → Option (Fin m)
  | j, acc =>
    if hj : j < m then
      let acc' := acc + counts ⟨j, hj⟩
      if u < acc' then some ⟨j, hj⟩ else discreteDrawAux counts u (j + 1) acc'
    else none
termination_by j _ => m - j

/-- Map a uniform integer `u : Fin D` to `some j` with probability `counts j / D`
(and `none` with probability `1 - (∑ j, counts j) / D`). -/
@[expose] def discreteDraw {m : ℕ} (D : ℕ) (counts : Fin m → ℕ) (u : Fin D) : Option (Fin m) :=
  discreteDrawAux counts u.val 0 0

/-- Prefix sum of `counts` strictly below index `j`. -/
private def countPrefix {m : ℕ} (counts : Fin m → ℕ) (j : ℕ) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < j), counts l

private theorem countPrefix_succ {m : ℕ} (counts : Fin m → ℕ) (j : ℕ) (hj : j < m) :
    countPrefix counts (j + 1) = countPrefix counts j + counts ⟨j, hj⟩ := by
  unfold countPrefix
  have hfilt :
      Finset.univ.filter (fun l : Fin m ↦ l.val < j + 1) =
        insert ⟨j, hj⟩ (Finset.univ.filter (fun l : Fin m ↦ l.val < j)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨j, hj⟩ : Fin m) ∉ Finset.univ.filter (fun l : Fin m ↦ l.val < j) := by
    simp
  rw [hfilt, Finset.sum_insert hnot, add_comm]

private theorem discreteDrawAux_spec {m : ℕ} (counts : Fin m → ℕ) (u j : ℕ)
    (hge : countPrefix counts j ≤ u) :
    (∀ k : Fin m, discreteDrawAux counts u j (countPrefix counts j) = some k ↔
      j ≤ k.val ∧ countPrefix counts k.val ≤ u ∧ u < countPrefix counts (k.val + 1)) ∧
    (discreteDrawAux counts u j (countPrefix counts j) = none ↔
      ∑ l : Fin m, counts l ≤ u) := by
  induction hj_rem : m - j generalizing j with
  | zero =>
    have hjm : ¬ j < m := by omega
    rw [discreteDrawAux]; simp only [hjm, ↓reduceDIte]
    have hcp : countPrefix counts j = ∑ l : Fin m, counts l := by
      unfold countPrefix
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    refine ⟨fun k ↦ by simp; omega, ?_⟩
    simp only [true_iff]
    omega
  | succ rem ih =>
    have hjm : j < m := by omega
    rw [discreteDrawAux]; simp only [hjm, ↓reduceDIte]
    rw [← countPrefix_succ counts j hjm]
    by_cases hlt : u < countPrefix counts (j + 1)
    · simp only [hlt, ↓reduceIte]
      refine ⟨fun k ↦ ?_, ?_⟩
      · constructor
        · intro hk
          have hk' : k = ⟨j, hjm⟩ := (Option.some.inj hk).symm
          subst hk'
          exact ⟨le_rfl, hge, hlt⟩
        · rintro ⟨hjk, hlo, _⟩
          have hk_eq : k.val = j := by
            by_contra hne
            have hlt' : j + 1 ≤ k.val := by omega
            have hmono : countPrefix counts (j + 1) ≤ countPrefix counts k.val := by
              unfold countPrefix
              refine Finset.sum_le_sum_of_subset fun l hl ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              omega
            omega
          exact congrArg some (Fin.ext hk_eq.symm)
      · have hle_tot : countPrefix counts (j + 1) ≤ ∑ l : Fin m, counts l := by
          unfold countPrefix
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        simp only [reduceCtorEq, false_iff]
        omega
    · simp only [hlt, ↓reduceIte]
      have hge' : countPrefix counts (j + 1) ≤ u := by omega
      obtain ⟨ih_some, ih_none⟩ := ih (j + 1) hge' (by omega)
      refine ⟨fun k ↦ ?_, ih_none⟩
      rw [ih_some k]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hne : k.val ≠ j := by
          intro heq
          rw [heq] at h3
          omega
        exact ⟨by omega, h2, h3⟩

/-- `discreteDraw D counts` maps a uniform draw on `Fin D` to the exact distribution
`singleDrawPMF` with weights `y_j = counts j * r / D`. -/
theorem map_uniform_discreteDraw {m r D : ℕ} (counts : Fin m → ℕ)
    (hr : 0 < r) (hD : 0 < D) (hsum : ∑ j : Fin m, counts j ≤ D) :
    have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    let y : Fin m → ℝ := fun j ↦ (counts j : ℝ) * (r : ℝ) / (D : ℝ)
    have hy0 : ∀ j, 0 ≤ y j := fun j ↦ by positivity
    have hySum : ∑ j : Fin m, y j ≤ (r : ℝ) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      simp only [y, ← Finset.sum_div, ← Finset.sum_mul]
      rw [div_le_iff₀ hD_pos, mul_comm (r : ℝ) (D : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (Nat.cast_nonneg r)
    (uniformOfFintype (Fin D)).map (discreteDraw D counts) =
      singleDrawPMF y r hy0 hySum hr := by
  intro _ y hy0 hySum
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hcp0 : countPrefix counts 0 = 0 := by simp [countPrefix]
  ext o
  rw [uniformOfFintype_map_apply, Fintype.card_fin]
  cases o with
  | some j =>
    have hcard : Nat.card {u : Fin D // discreteDraw D counts u = some j} = counts j := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcp_le : countPrefix counts (j.val + 1) ≤ D := by
        have h1 : countPrefix counts (j.val + 1) ≤ ∑ l : Fin m, counts l := by
          unfold countPrefix
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        omega
      have hbij :
          (Finset.univ.filter (fun u : Fin D ↦ discreteDraw D counts u = some j)).card =
            (Finset.univ : Finset (Fin (counts j))).card := by
        refine Finset.card_bij
          (fun u hu ↦
            ⟨u.val - countPrefix counts j.val, by
              have hmem := (Finset.mem_filter.mp hu).2
              have hspec :=
                ((discreteDrawAux_spec counts u.val 0 (by rw [hcp0]; exact Nat.zero_le _)).1 j).mp
                  (by simpa [discreteDraw, hcp0] using hmem)
              rw [countPrefix_succ counts j.val j.isLt, Fin.eta] at hspec
              omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' :=
              ((discreteDrawAux_spec counts a.val 0 (by rw [hcp0]; exact Nat.zero_le _)).1 j).mp
                (by simpa [discreteDraw, hcp0] using (Finset.mem_filter.mp ha).2)
            have hb' :=
              ((discreteDrawAux_spec counts b.val 0 (by rw [hcp0]; exact Nat.zero_le _)).1 j).mp
                (by simpa [discreteDraw, hcp0] using (Finset.mem_filter.mp hb).2)
            have hv : a.val - countPrefix counts j.val = b.val - countPrefix counts j.val :=
              congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun t _ ↦
            ⟨⟨countPrefix counts j.val + t.val, by
                have := countPrefix_succ counts j.val j.isLt
                rw [Fin.eta] at this
                omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hspec := ((discreteDrawAux_spec counts (countPrefix counts j.val + t.val) 0
                  (by rw [hcp0]; exact Nat.zero_le _)).1 j).mpr
                  ⟨Nat.zero_le _, Nat.le_add_right _ _, by
                    rw [countPrefix_succ counts j.val j.isLt, Fin.eta]; omega⟩
                simpa [discreteDraw, hcp0] using hspec⟩,
              Fin.ext (by simp)⟩)
      simpa using hbij
    rw [hcard, singleDrawPMF_apply_some]
    simp only [y]
    rw [div_div, mul_comm (D : ℝ) (r : ℝ), ← div_div, mul_div_cancel_right₀ _ hr_pos.ne',
      ENNReal.ofReal_div_of_pos hD_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  | none =>
    have hcard :
        Nat.card {u : Fin D // discreteDraw D counts u = none} = D - ∑ l : Fin m, counts l := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hbij :
          (Finset.univ.filter (fun u : Fin D ↦ discreteDraw D counts u = none)).card =
            (Finset.univ : Finset (Fin (D - ∑ l : Fin m, counts l))).card := by
        refine Finset.card_bij
          (fun u hu ↦
            ⟨u.val - ∑ l : Fin m, counts l, by
              have hspec :=
                ((discreteDrawAux_spec counts u.val 0 (by rw [hcp0]; exact Nat.zero_le _)).2).mp
                  (by simpa [discreteDraw, hcp0] using (Finset.mem_filter.mp hu).2)
              omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' :=
              ((discreteDrawAux_spec counts a.val 0 (by rw [hcp0]; exact Nat.zero_le _)).2).mp
                (by simpa [discreteDraw, hcp0] using (Finset.mem_filter.mp ha).2)
            have hb' :=
              ((discreteDrawAux_spec counts b.val 0 (by rw [hcp0]; exact Nat.zero_le _)).2).mp
                (by simpa [discreteDraw, hcp0] using (Finset.mem_filter.mp hb).2)
            have hv : a.val - ∑ l : Fin m, counts l = b.val - ∑ l : Fin m, counts l :=
              congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun t _ ↦
            ⟨⟨(∑ l : Fin m, counts l) + t.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hspec := ((discreteDrawAux_spec counts ((∑ l : Fin m, counts l) + t.val) 0
                  (by rw [hcp0]; exact Nat.zero_le _)).2).mpr (Nat.le_add_right _ _)
                simpa [discreteDraw, hcp0] using hspec⟩,
              Fin.ext (by simp)⟩)
      simpa using hbij
    rw [hcard, singleDrawPMF_apply_none]
    simp only [y]
    have hsum_eq : (∑ j : Fin m, (counts j : ℝ) * (r : ℝ) / (D : ℝ)) / (r : ℝ) =
        ((∑ j : Fin m, counts j : ℕ) : ℝ) / (D : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, div_div, mul_comm (D : ℝ) (r : ℝ), ← div_div,
        mul_div_cancel_right₀ _ hr_pos.ne', Nat.cast_sum]
    rw [hsum_eq, show (1 : ℝ) - ((∑ j : Fin m, counts j : ℕ) : ℝ) / (D : ℝ) =
        ((D - ∑ j : Fin m, counts j : ℕ) : ℝ) / (D : ℝ) by
      rw [Nat.cast_sub hsum, sub_div, div_self hD_pos.ne']]
    rw [ENNReal.ofReal_div_of_pos hD_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Integer discretization of fractional weights `y` onto denominator `D`:
`discretizeCounts D r y j = ⌊(y j / r) * D⌋₊`. -/
@[expose] noncomputable def discretizeCounts {m : ℕ} (D r : ℕ) (y : Fin m → ℝ) : Fin m → ℕ :=
  fun j ↦ Nat.floor ((y j / (r : ℝ)) * (D : ℝ))

/-- Discretizing a fractional LP solution `(x, y)` onto grid denominator `D` preserves all Lemma 1
constraints with total value loss at most `n * r * m / D`. -/
theorem discretizeCounts_spec {n m r D : ℕ} (S : Fin m → Finset (Fin n))
    {x : Fin n → ℝ} {y : Fin m → ℝ} {L : ℝ}
    (hr : 0 < r) (hD : 0 < D)
    (hxL : L ≤ ∑ i : Fin n, x i)
    (hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j)
    (hySum : ∑ j : Fin m, y j ≤ (r : ℝ))
    (hbox : InUnitBox x y) :
    let counts := discretizeCounts D r y
    let yHat : Fin m → ℝ := fun j ↦ (counts j : ℝ) * (r : ℝ) / (D : ℝ)
    let xHat : Fin n → ℝ := fun i ↦ max 0 (x i - (r : ℝ) * (m : ℝ) / (D : ℝ))
    ∑ j : Fin m, counts j ≤ D ∧
    InUnitBox xHat yHat ∧
    (∀ i : Fin n, xHat i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), yHat j) ∧
    ∑ j : Fin m, yHat j ≤ (r : ℝ) ∧
    L - (n : ℝ) * (r : ℝ) * (m : ℝ) / (D : ℝ) ≤ ∑ i : Fin n, xHat i := by
  intro counts yHat xHat
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hle_y : ∀ j : Fin m, yHat j ≤ y j := by
    intro j
    have hfl : (counts j : ℝ) ≤ (y j / (r : ℝ)) * (D : ℝ) :=
      Nat.floor_le (mul_nonneg (div_nonneg (hbox.2 j).1 hr_pos.le) hD_pos.le)
    simp only [yHat]
    rw [div_le_iff₀ hD_pos]
    calc
      (counts j : ℝ) * (r : ℝ) ≤ ((y j / (r : ℝ)) * (D : ℝ)) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right hfl hr_pos.le
      _ = y j * (D : ℝ) := by field_simp [hr_pos.ne']
  have hge_y : ∀ j : Fin m, y j - (r : ℝ) / (D : ℝ) ≤ yHat j := by
    intro j
    have hfl := Nat.lt_floor_add_one ((y j / (r : ℝ)) * (D : ℝ))
    have h1 : (y j / (r : ℝ)) * (D : ℝ) - 1 ≤ (counts j : ℝ) := by
      simp only [counts, discretizeCounts]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hr_pos.le
    have h3 := div_le_div_of_nonneg_right h2 hD_pos.le
    have h4 : (((y j / (r : ℝ)) * (D : ℝ) - 1) * (r : ℝ)) / (D : ℝ) = y j - (r : ℝ) / (D : ℝ) := by
      field_simp [hr_pos.ne', hD_pos.ne']
    simpa [yHat, h4] using h3
  have hsum_counts : ∑ j : Fin m, counts j ≤ D := by
    have hreal : ((∑ j : Fin m, counts j : ℕ) : ℝ) ≤ (D : ℝ) := by
      rw [Nat.cast_sum]
      calc
        ∑ j : Fin m, (counts j : ℝ) ≤ ∑ j : Fin m, (y j / (r : ℝ)) * (D : ℝ) :=
          Finset.sum_le_sum fun j _ ↦
            Nat.floor_le (mul_nonneg (div_nonneg (hbox.2 j).1 hr_pos.le) hD_pos.le)
        _ = ((∑ j : Fin m, y j) / (r : ℝ)) * (D : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
        _ ≤ 1 * (D : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_one hr_pos).mpr hySum) hD_pos.le
        _ = (D : ℝ) := one_mul _
    exact_mod_cast hreal
  have hboxHat : InUnitBox xHat yHat := by
    refine ⟨fun i ↦ ⟨le_max_left _ _, max_le zero_le_one ?_⟩,
      fun j ↦ ⟨by positivity, (hle_y j).trans (hbox.2 j).2⟩⟩
    have hsub : 0 ≤ (r : ℝ) * (m : ℝ) / (D : ℝ) := by positivity
    linarith [(hbox.1 i).2]
  have hcovHat : ∀ i : Fin n, xHat i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), yHat j := by
    intro i
    refine max_le (Finset.sum_nonneg fun j _ ↦ by positivity) ?_
    calc
      x i - (r : ℝ) * (m : ℝ) / (D : ℝ)
          ≤ (∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j) -
              ((Finset.univ.filter (fun j ↦ i ∈ S j)).card : ℝ) * ((r : ℝ) / (D : ℝ)) := by
            have hcard : ((Finset.univ.filter (fun j ↦ i ∈ S j)).card : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
            have hmul :
                ((Finset.univ.filter (fun j ↦ i ∈ S j)).card : ℝ) * ((r : ℝ) / (D : ℝ)) ≤
                  (r : ℝ) * (m : ℝ) / (D : ℝ) := by
              calc
                ((Finset.univ.filter (fun j ↦ i ∈ S j)).card : ℝ) * ((r : ℝ) / (D : ℝ))
                    ≤ (m : ℝ) * ((r : ℝ) / (D : ℝ)) :=
                      mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = (r : ℝ) * (m : ℝ) / (D : ℝ) := by ring
            linarith [hcov i]
      _ = ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), (y j - (r : ℝ) / (D : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), yHat j :=
            Finset.sum_le_sum fun j _ ↦ hge_y j
  have hsumY : ∑ j : Fin m, yHat j ≤ (r : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ hle_y j).trans hySum
  have hsumX : L - (n : ℝ) * (r : ℝ) * (m : ℝ) / (D : ℝ) ≤ ∑ i : Fin n, xHat i := by
    calc
      L - (n : ℝ) * (r : ℝ) * (m : ℝ) / (D : ℝ)
          ≤ (∑ i : Fin n, x i) - (n : ℝ) * ((r : ℝ) * (m : ℝ) / (D : ℝ)) := by
            have : (n : ℝ) * (r : ℝ) * (m : ℝ) / (D : ℝ) =
                (n : ℝ) * ((r : ℝ) * (m : ℝ) / (D : ℝ)) := by ring
            linarith
      _ = ∑ i : Fin n, (x i - (r : ℝ) * (m : ℝ) / (D : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, xHat i := Finset.sum_le_sum fun i _ ↦ le_max_right _ _
  exact ⟨hsum_counts, hboxHat, hcovHat, hsumY, hsumX⟩

end Papers.arxiv_2411_11277

end
