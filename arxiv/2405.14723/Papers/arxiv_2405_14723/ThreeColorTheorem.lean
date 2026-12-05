module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.OneDimLongRangeUpper
public import Papers.arxiv_2405_14723.ThreeColorFences

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Three-Color Phase Theorem (`thm:3-color`)

Formalizes Theorem `thm:3-color` from `main.tex` (Section 5, lines
1233–1322) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Green wins when `p ≪ q` (`Part1GreenWins`)**:
   - `thm_3color_green_wins`: taking scale `m(p) = ⌊(p * q p)^(-1/4)⌋₊`, `[-m, m]^2` contains an
     initial `.green` site and `[-2m, 2m]^2` is free of `.blue` and `.red` sites with probability
     tending to `1`, so `stateAt3_green_of_box` yields `P_{p,p,q}(0 is eventually green) → 1`.
2. **Red/blue fences & empty phase when `q ≪ p` (`FenceProbabilityBounds`,
   `Part2EmptyWinsAndMainTheorem`)**:
   - `fenceScale`: `⌊(p^(-1/2) - 1) / 2⌋₊` so `fenceSide (fenceScale p)^2 * p → 1` as `p → 0⁺`.
   - `thm_3color_empty_wins`: combining `thm_1d_three_phases` (`ρ = τ = r = 1`, `q = p`),
     disjoint-neighborhood independence at grid spacing `3` for `isRedFence` / `isBlueFence`,
     and the `(R, B)`-then-`G` coupling (`map_redBlueThenGreenCombine_prod_eq_growth3Measure` +
     `foreverEmpty3_of_allFencesGood_and_no_green`), proves `P_{p,p,q}(0 is forever empty) → 1`.
   - `thm_3color`: bundles both phases (`p ≪ q` and `q ≪ p`, including `eventuallyGreen3 → 0`).
3. **Non-vacuity (`ThreeColorNonVacuity`)**:
   - `exists_threeColor_nonvacuity_witness`: explicit finite-box green witness (`m = 1`),
     two-stage fence enclosure witness, nontrivial `(0, 1)` probabilities under
     `growth3Measure (1 / 4) (1 / 4) (1 / 4)`, and concrete asymptotic rate families for both
     regimes of `thm_3color`.

## Source correspondence

Corresponds to `main.tex` (Section 5, Theorem `thm:3-color`, lines
1233–1322). For `p ≪ q` (`p / q p → 0`), `0 < q p` is included to guard Lean's `x / 0 = 0`
division convention (matching `thm_1d_three_phases`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section Part1GreenWins

private lemma probReal_inter_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have hc : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
  have h1 := probReal_compl_eq_one_sub (μ := μ) (hA.inter hB)
  have h2 := measureReal_union_le (μ := μ) Aᶜ Bᶜ
  rw [hc] at h1
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hB] at h2
  linarith

private lemma card_rectBox_symm (m : ℕ) :
    (rectBox (-(m : ℤ)) m (-(m : ℤ)) m).card = (2 * m + 1) ^ 2 := by
  rw [rectBox_def, Finset.card_product, Int.card_Icc]
  have h1 : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [h1, sq]

private lemma card_rectBox_symm_two (m : ℕ) :
    (rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m)).card = (4 * m + 1) ^ 2 := by
  rw [rectBox_def, Finset.card_product, Int.card_Icc]
  have h1 : (2 * (m : ℤ) + 1 - -(2 * (m : ℤ))).toNat = 4 * m + 1 := by omega
  rw [h1, sq]

private lemma measurableSet_exists_green_rectBox (m : ℕ) :
    MeasurableSet {ω : ℤ × ℤ → SiteColor3 |
      ∃ z ∈ rectBox (-(m : ℤ)) m (-(m : ℤ)) m, ω z = .green} := by
  let S := rectBox (-(m : ℤ)) m (-(m : ℤ)) m
  have heq : {ω : ℤ × ℤ → SiteColor3 | ∃ z ∈ S, ω z = .green} =
      ⋃ z ∈ S, (fun ω ↦ ω z) ⁻¹' {.green} := by ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biUnion S fun z _ ↦
    (measurableSet_singleton SiteColor3.green).preimage (measurable_pi_apply z)

private lemma measurableSet_forall_clear_rectBox (m : ℕ) :
    MeasurableSet {ω : ℤ × ℤ → SiteColor3 |
      ∀ z ∈ rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m),
        ω z ≠ .blue ∧ ω z ≠ .red} := by
  let S := rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m)
  have heq : {ω : ℤ × ℤ → SiteColor3 | ∀ z ∈ S, ω z ≠ .blue ∧ ω z ≠ .red} =
      (S : Set (ℤ × ℤ)).pi fun _ ↦ ({.blue, .red} : Set SiteColor3)ᶜ := by
    ext ω; simp [not_or]
  rw [heq]
  exact MeasurableSet.pi S.countable_toSet fun _ _ ↦
    ((measurableSet_singleton SiteColor3.red).insert .blue).compl

private lemma initConfig3Measure_real_exists_green {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 2 * p + q ≤ 1) (m : ℕ) :
    (initConfig3Measure p p q).real {ω |
      ∃ z ∈ rectBox (-(m : ℤ)) m (-(m : ℤ)) m, ω z = .green} =
      1 - (1 - q) ^ (2 * m + 1) ^ 2 := by
  have := isProbabilityMeasure_siteColor3Law hp hp hq (by linarith)
  have := isProbabilityMeasure_initConfig3Measure hp hp hq (by linarith)
  let S := rectBox (-(m : ℤ)) m (-(m : ℤ)) m
  let A : Set (ℤ × ℤ → SiteColor3) := {ω | ∃ z ∈ S, ω z = .green}
  have hcompl : Aᶜ = (S : Set (ℤ × ℤ)).pi fun _ ↦ ({.green} : Set SiteColor3)ᶜ := by
    ext ω; simp [A]
  have hlaw : siteColor3Law p p q ({.green} : Set SiteColor3)ᶜ = ENNReal.ofReal (1 - q) := by
    rw [measure_compl (measurableSet_singleton SiteColor3.green) (measure_ne_top _ _),
      measure_univ, siteColor3Law_green, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hq]
  have hpi : initConfig3Measure p p q Aᶜ = ENNReal.ofReal ((1 - q) ^ (2 * m + 1) ^ 2) := by
    rw [hcompl, initConfig3Measure_def, Measure.infinitePi_pi _ (fun _ _ ↦
      (measurableSet_singleton SiteColor3.green).compl), hlaw, Finset.prod_const,
      card_rectBox_symm, ← ENNReal.ofReal_pow (by linarith)]
  have hreal : (initConfig3Measure p p q).real Aᶜ = (1 - q) ^ (2 * m + 1) ^ 2 := by
    rw [measureReal_def, hpi, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  have hsub := probReal_compl_eq_one_sub (μ := initConfig3Measure p p q)
    (measurableSet_exists_green_rectBox m)
  change (initConfig3Measure p p q).real Aᶜ = 1 - (initConfig3Measure p p q).real A at hsub
  linarith

private lemma initConfig3Measure_real_forall_clear {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 2 * p + q ≤ 1) (m : ℕ) :
    (initConfig3Measure p p q).real {ω |
      ∀ z ∈ rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m),
        ω z ≠ .blue ∧ ω z ≠ .red} =
      (1 - 2 * p) ^ (4 * m + 1) ^ 2 := by
  have := isProbabilityMeasure_siteColor3Law hp hp hq (by linarith)
  let S := rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m)
  have heq : {ω : ℤ × ℤ → SiteColor3 | ∀ z ∈ S, ω z ≠ .blue ∧ ω z ≠ .red} =
      (S : Set (ℤ × ℤ)).pi fun _ ↦ ({.blue, .red} : Set SiteColor3)ᶜ := by
    ext ω; simp [not_or]
  have hbr : siteColor3Law p p q ({.blue, .red} : Set SiteColor3) = ENNReal.ofReal (2 * p) := by
    rw [show ({.blue, .red} : Set SiteColor3) = {.blue} ∪ {.red} by ext x; simp [or_comm],
      measure_union (Set.disjoint_singleton.mpr (by decide))
        (measurableSet_singleton SiteColor3.red),
      siteColor3Law_blue, siteColor3Law_red, ← ENNReal.ofReal_add hp hp, two_mul]
  have hmeas_br : MeasurableSet ({.blue, .red} : Set SiteColor3) :=
    (measurableSet_singleton SiteColor3.red).insert .blue
  have hlaw : siteColor3Law p p q ({.blue, .red} : Set SiteColor3)ᶜ =
      ENNReal.ofReal (1 - 2 * p) := by
    rw [measure_compl hmeas_br (measure_ne_top _ _), measure_univ, hbr, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ (by linarith)]
  rw [measureReal_def, heq, initConfig3Measure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ hmeas_br.compl), hlaw, Finset.prod_const,
    card_rectBox_symm_two, ← ENNReal.ofReal_pow (by linarith),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]

private noncomputable def greenScale (q : ℝ → ℝ) (p : ℝ) : ℕ :=
  ⌊(p * q p) ^ (-(1 / 4 : ℝ))⌋₊

private lemma greenScale_def (q : ℝ → ℝ) (p : ℝ) :
    greenScale q p = ⌊(p * q p) ^ (-(1 / 4 : ℝ))⌋₊ := by rfl

private lemma greenBox_scale_asymptotics {q : ℝ → ℝ}
    (hq_prob : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < q p ∧ 2 * p + q p ≤ 1)
    (hq_lim : Filter.Tendsto (fun p ↦ p / q p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (fun p ↦ q p * ((2 * greenScale q p + 1 : ℕ) : ℝ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto (fun p ↦ ((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 * (2 * p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev_p : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p := eventually_mem_nhdsWithin
  have hinv_top : Filter.Tendsto (fun p ↦ q p / p) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hgt : Filter.Tendsto (fun p ↦ p / q p)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hq_lim, by
        filter_upwards [hev_p, hq_prob] with p hp ⟨hq, _⟩
        exact Set.mem_Ioi.mpr (div_pos hp hq)⟩
    refine (tendsto_inv_nhdsGT_zero.comp hgt).congr' ?_
    filter_upwards [hev_p, hq_prob] with p _ _; simp [inv_div]
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atTop]
    intro M
    let M' : ℝ := max M 0
    have hM' : 0 ≤ M' := le_max_right M 0
    filter_upwards [hev_p, hq_prob, hinv_top.eventually_ge_atTop (M' ^ 2)] with p hp ⟨hq, _⟩ hqp
    have hs : 0 < p * q p := mul_pos hp hq
    let R : ℝ := (p * q p) ^ (-(1 / 4 : ℝ))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hs _
    have hR_lt : R < ((2 * greenScale q p + 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one R
      have hm0 : (0 : ℝ) ≤ (greenScale q p : ℝ) := Nat.cast_nonneg _
      rw [← greenScale_def q p] at hfl
      push_cast
      linarith
    have hR_sq : (p * q p) ^ (-(1 / 2 : ℝ)) ≤ ((2 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (p * q p) ^ (-(1 / 2 : ℝ)) = R ^ 2 := by
        dsimp only [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
        norm_num
      rw [h1]
      exact pow_le_pow_left₀ hR_pos.le hR_lt.le 2
    have hsq : M' ^ 2 ≤ (q p * ((2 * greenScale q p + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by
      have hle := mul_le_mul_of_nonneg_left hR_sq hq.le
      have hsq1 : (q p * (p * q p) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
          (q p * ((2 * greenScale q p + 1 : ℕ) : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      have hid : (q p * (p * q p) ^ (-(1 / 2 : ℝ))) ^ 2 = q p / p := by
        rw [mul_pow, ← Real.rpow_natCast ((p * q p) ^ _), ← Real.rpow_mul hs.le,
          show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hp.ne', hq.ne']
      rw [hid] at hsq1
      exact hqp.trans hsq1
    have hle_M' : M' ≤ q p * ((2 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 :=
      le_of_sq_le_sq hsq (by positivity)
    exact (le_max_left M 0).trans hle_M'
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have ht_div : Filter.Tendsto (fun p ↦ 2500 * (p / q p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2500 : ℝ))).mul hq_lim
    filter_upwards [hev_p, hq_prob, ht_div.eventually_lt_const (sq_pos_of_pos hε)] with
      p hp ⟨hq, hpq⟩ hsmall
    have hs : 0 < p * q p := mul_pos hp hq
    have hs1 : p * q p ≤ 1 := by nlinarith
    let R : ℝ := (p * q p) ^ (-(1 / 4 : ℝ))
    have hR_ge1 : 1 ≤ R := by
      dsimp only [R]
      calc (1 : ℝ) = (1 : ℝ) ^ (-(1 / 4 : ℝ)) := (Real.one_rpow _).symm
        _ ≤ (p * q p) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hs hs1 (by norm_num)
    have h4m : ((4 * greenScale q p + 1 : ℕ) : ℝ) ≤ 5 * R := by
      have hm_le : (greenScale q p : ℝ) ≤ R := by
        rw [greenScale_def]
        exact Nat.floor_le (by linarith)
      push_cast
      linarith
    have hsq_bd : (((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 * (2 * p)) ^ 2 ≤ 2500 * (p / q p) := by
      have h1 : ((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 * (2 * p) ≤
          50 * p * (p * q p) ^ (-(1 / 2 : ℝ)) := by
        have hR2 : R ^ 2 = (p * q p) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [R]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
          norm_num
        have hsq' : ((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 ≤ (5 * R) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4m 2
        calc ((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 * (2 * p)
          _ ≤ (5 * R) ^ 2 * (2 * p) := mul_le_mul_of_nonneg_right hsq' (by positivity)
          _ = 50 * p * R ^ 2 := by ring
          _ = 50 * p * (p * q p) ^ (-(1 / 2 : ℝ)) := by rw [hR2]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (50 * p * (p * q p) ^ (-(1 / 2 : ℝ))) ^ 2 = 2500 * (p / q p) := by
        rw [mul_pow, ← Real.rpow_natCast ((p * q p) ^ _), ← Real.rpow_mul hs.le,
          show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hp.ne', hq.ne']
        ring
      linarith
    have hlt_sq : (((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 * (2 * p)) ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt hsq_bd hsmall
    have hlt_ε : ((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 * (2 * p) < ε := by
      simpa [abs_of_pos hε] using (abs_lt.mp (sq_lt_sq.mp hlt_sq)).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hlt_ε

/-- Part 1 of `thm:3-color` (`p ≪ q`, green wins): if `0 < q p`, `2 * p + q p ≤ 1` eventually as
`p → 0⁺`, and `p / q p → 0`, then `(growth3Measure p p (q p)).real {0 is eventually green} → 1`.
Here `0 < q p` guards Lean's `x / 0 = 0` convention for `p / q p → 0` (matching
`thm_1d_three_phases`). -/
theorem thm_3color_green_wins {q : ℝ → ℝ}
    (hq_prob : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < q p ∧ 2 * p + q p ≤ 1)
    (hq_lim : Filter.Tendsto (fun p ↦ p / q p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto
      (fun p ↦ (growth3Measure p p (q p)).real
        {u | eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  obtain ⟨ht_top, ht_zero⟩ := greenBox_scale_asymptotics hq_prob hq_lim
  have ht_exp : Filter.Tendsto
      (fun p ↦ Real.exp (-(q p * ((2 * greenScale q p + 1 : ℕ) : ℝ) ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ht_top)
  have ht_low : Filter.Tendsto
      (fun p ↦ (1 - Real.exp (-(q p * ((2 * greenScale q p + 1 : ℕ) : ℝ) ^ 2))) +
        (1 - ((4 * greenScale q p + 1 : ℕ) : ℝ) ^ 2 * (2 * p)) - 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ht_exp
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub ht_zero
    have h12 := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show (1 - 0 + (1 - 0) - 1 : ℝ) = 1 by norm_num] at h12
    exact h12
  have hev_p : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p := eventually_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_p, hq_prob] with p hp ⟨hq, hpq⟩
    have := isProbabilityMeasure_initConfig3Measure hp.le hp.le hq.le (by linarith)
    have := isProbabilityMeasure_growth3Measure hp.le hp.le hq.le (by linarith)
    let m := greenScale q p
    let A := {ω : ℤ × ℤ → SiteColor3 |
      ∃ z ∈ rectBox (-(m : ℤ)) m (-(m : ℤ)) m, ω z = .green}
    let B := {ω : ℤ × ℤ → SiteColor3 |
      ∀ z ∈ rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m),
        ω z ≠ .blue ∧ ω z ≠ .red}
    have hA_ge : 1 - Real.exp (-(q p * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) ≤
        (initConfig3Measure p p (q p)).real A := by
      rw [initConfig3Measure_real_exists_green hp.le hq.le hpq]
      have hex := one_sub_pow_le_exp_neg (p := q p) (by linarith) ((2 * m + 1) ^ 2)
      push_cast at hex ⊢
      rw [neg_mul] at hex
      linarith
    have hB_ge : 1 - ((4 * m + 1 : ℕ) : ℝ) ^ 2 * (2 * p) ≤
        (initConfig3Measure p p (q p)).real B := by
      rw [initConfig3Measure_real_forall_clear hp.le hq.le hpq]
      have hbern := one_add_mul_le_pow (a := -(2 * p)) (by linarith) ((4 * m + 1) ^ 2)
      push_cast at hbern ⊢
      linarith [show (1 + -(2 * p)) ^ (4 * m + 1) ^ 2 = (1 - 2 * p) ^ (4 * m + 1) ^ 2 by ring]
    have hAB : (initConfig3Measure p p (q p)).real A + (initConfig3Measure p p (q p)).real B - 1 ≤
        (initConfig3Measure p p (q p)).real (A ∩ B) :=
      probReal_inter_ge (measurableSet_exists_green_rectBox m)
        (measurableSet_forall_clear_rectBox m)
    have hprod_eq : (initConfig3Measure p p (q p)).real (A ∩ B) =
        (growth3Measure p p (q p)).real ((A ∩ B) ×ˢ Set.univ) := by
      simp [measureReal_def, growth3Measure_def, Measure.prod_prod, measure_univ]
    have hsub : (A ∩ B) ×ˢ Set.univ ⊆
        {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
          eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)} := by
      rintro ⟨ω, tie⟩ ⟨⟨hg, hc⟩, _⟩
      exact eventuallyGreen3_of_box tie hg hc
    exact le_trans (by linarith) (hprod_eq ▸ measureReal_mono hsub)
  · filter_upwards [hev_p, hq_prob] with p hp ⟨hq, hpq⟩
    have := isProbabilityMeasure_growth3Measure hp.le hp.le hq.le (by linarith)
    exact measureReal_le_one

end Part1GreenWins

section FenceProbabilityBounds

/-- Box radius `M(p) = ⌊(p^(-1/2) - 1) / 2⌋₊` giving side length `2 * M(p) + 1 ≈ p^(-1/2)`. -/
noncomputable def fenceScale (p : ℝ) : ℕ :=
  ⌊(p ^ (-(1 / 2 : ℝ)) - 1) / 2⌋₊

lemma fenceScale_def (p : ℝ) :
    fenceScale p = ⌊(p ^ (-(1 / 2 : ℝ)) - 1) / 2⌋₊ := by rfl

private lemma tendsto_fenceSide_sq_mul_id :
    Filter.Tendsto (fun p : ℝ ↦ ((fenceSide (fenceScale p) : ℝ) ^ 2 * p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have ht_half : Filter.Tendsto (fun p : ℝ ↦ p ^ (1 / 2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    ht_id.rpow_const_nhds_zero (by norm_num)
  have ht_low : Filter.Tendsto (fun p : ℝ ↦ (1 - 2 * p ^ (1 / 2 : ℝ)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul ht_half)).pow 2
  have hev_p : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p := eventually_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_p, ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      ht_half.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hp hp1 hp_h
    have hpow_ge1 : 1 ≤ p ^ (-(1 / 2 : ℝ)) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (-(1 / 2 : ℝ)) := (Real.one_rpow _).symm
        _ ≤ p ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hp (by linarith) (by norm_num)
    have hfl : (p ^ (-(1 / 2 : ℝ)) - 1) / 2 - 1 < (fenceScale p : ℝ) := by
      rw [fenceScale_def]
      linarith [Nat.lt_floor_add_one ((p ^ (-(1 / 2 : ℝ)) - 1) / 2)]
    have hN_ge : p ^ (-(1 / 2 : ℝ)) - 2 ≤ (fenceSide (fenceScale p) : ℝ) := by
      rw [fenceSide_def]; push_cast; linarith
    have hp_h_pos : 0 < p ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
    have hprod_id : p ^ (-(1 / 2 : ℝ)) * p ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hp]; norm_num
    have hmul_ge : 1 - 2 * p ^ (1 / 2 : ℝ) ≤
        (fenceSide (fenceScale p) : ℝ) * p ^ (1 / 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hN_ge hp_h_pos.le
      have h2 : (p ^ (-(1 / 2 : ℝ)) - 2) * p ^ (1 / 2 : ℝ) = 1 - 2 * p ^ (1 / 2 : ℝ) := by
        rw [sub_mul, hprod_id]
      linarith
    have hsq := pow_le_pow_left₀ (by linarith) hmul_ge 2
    have hp_sq : (p ^ (1 / 2 : ℝ)) ^ 2 = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    linarith [show ((fenceSide (fenceScale p) : ℝ) * p ^ (1 / 2 : ℝ)) ^ 2 =
      (fenceSide (fenceScale p) : ℝ) ^ 2 * p by rw [mul_pow, hp_sq]]
  · filter_upwards [hev_p, ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with
      p hp hp1
    have hpow_ge1 : 1 ≤ p ^ (-(1 / 2 : ℝ)) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (-(1 / 2 : ℝ)) := (Real.one_rpow _).symm
        _ ≤ p ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hp (by linarith) (by norm_num)
    have hfl : (fenceScale p : ℝ) ≤ (p ^ (-(1 / 2 : ℝ)) - 1) / 2 := by
      rw [fenceScale_def]
      exact Nat.floor_le (by linarith)
    have hN_le : (fenceSide (fenceScale p) : ℝ) ≤ p ^ (-(1 / 2 : ℝ)) := by
      rw [fenceSide_def]; push_cast; linarith
    have hp_h_pos : 0 < p ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
    have hprod_id : p ^ (-(1 / 2 : ℝ)) * p ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hp]; norm_num
    have hmul_le : (fenceSide (fenceScale p) : ℝ) * p ^ (1 / 2 : ℝ) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hN_le hp_h_pos.le
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hmul_le 2
    have hp_sq : (p ^ (1 / 2 : ℝ)) ^ 2 = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    linarith [show ((fenceSide (fenceScale p) : ℝ) * p ^ (1 / 2 : ℝ)) ^ 2 =
      (fenceSide (fenceScale p) : ℝ) ^ 2 * p by rw [mul_pow, hp_sq]]

private lemma tendsto_one_sub_mul_pow_fenceSide (c : ℝ) (k : ℕ) :
    Filter.Tendsto
      (fun p : ℝ ↦ (1 - c * p) ^ (k * (fenceSide (fenceScale p)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-c * (k : ℝ)))) := by
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have ht_cp : Filter.Tendsto (fun p : ℝ ↦ c * p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul ht_id
  have ht_arg : Filter.Tendsto
      (fun p : ℝ ↦ ((k * (fenceSide (fenceScale p)) ^ 2 : ℕ) : ℝ) * (-c * p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c * (k : ℝ))) := by
    have h1 : Filter.Tendsto
        (fun p : ℝ ↦ (-c * (k : ℝ)) * ((fenceSide (fenceScale p) : ℝ) ^ 2 * p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c * (k : ℝ))) := by
      simpa using (tendsto_const_nhds (x := -c * (k : ℝ))).mul tendsto_fenceSide_sq_mul_id
    refine h1.congr (fun p ↦ ?_)
    push_cast
    ring
  have ht_div : Filter.Tendsto
      (fun p : ℝ ↦ (((k * (fenceSide (fenceScale p)) ^ 2 : ℕ) : ℝ) * (-c * p)) / (1 - c * p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c * (k : ℝ))) := by
    have h := (ht_arg.div ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_cp)
      (by norm_num)).congr (fun _ ↦ rfl)
    rw [show -c * (k : ℝ) / (1 - 0) = -c * (k : ℝ) by ring] at h
    exact h
  have ht_log : Filter.Tendsto
      (fun p : ℝ ↦ ((k * (fenceSide (fenceScale p)) ^ 2 : ℕ) : ℝ) * Real.log (1 - c * p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c * (k : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_div ht_arg ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin,
        ht_cp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hp hcp
      have hpos : 0 < 1 - c * p := by linarith
      have hlog : Real.log ((1 - c * p)⁻¹) ≤ (1 - c * p)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog
      have hsub_le : (-c * p) / (1 - c * p) ≤ Real.log (1 - c * p) := by
        have hid : (1 - c * p)⁻¹ - 1 = -((-c * p) / (1 - c * p)) := by
          field_simp [hpos.ne']
          ring
        linarith
      have hM : (0 : ℝ) ≤ ((k * (fenceSide (fenceScale p)) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hsub_le hM
      linarith [show ((k * (fenceSide (fenceScale p)) ^ 2 : ℕ) : ℝ) * ((-c * p) / (1 - c * p)) =
        (((k * (fenceSide (fenceScale p)) ^ 2 : ℕ) : ℝ) * (-c * p)) / (1 - c * p) by ring]
    · filter_upwards [eventually_mem_nhdsWithin,
        ht_cp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hp hcp
      have hpos : 0 < 1 - c * p := by linarith
      have hlog : Real.log (1 - c * p) ≤ (1 - c * p) - 1 := Real.log_le_sub_one_of_pos hpos
      have hM : (0 : ℝ) ≤ ((k * (fenceSide (fenceScale p)) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (by linarith : Real.log (1 - c * p) ≤ -c * p) hM
  have ht_exp := (Real.continuous_exp.tendsto (-c * (k : ℝ))).comp ht_log
  refine ht_exp.congr' ?_
  filter_upwards [ht_cp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hcp
  have hpos : 0 < 1 - c * p := by linarith
  dsimp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hpos]

private lemma initConfigMeasure_real_fence_ge {p : ℝ} (hp : 0 ≤ p) (hp2 : 2 * p ≤ 1)
    {c₁ c₂ : SiteColor} (hne : c₁ ≠ c₂) (hc₁ : c₁ ≠ .empty) (hc₂ : c₂ ≠ .empty)
    (M : ℕ) (i j : ℤ) :
    ((1 - p) ^ (fenceSide M) ^ 2 - (1 - 2 * p) ^ (fenceSide M) ^ 2) *
        (1 - p) ^ (4 * (fenceSide M) ^ 2) ≤
      (initConfigMeasure p p).real
        {ω | (∃ z ∈ fenceBox M i j, ω z = c₁) ∧ ∀ z ∈ fenceNbhd M i j, ω z ≠ c₂} := by
  have hp2' : p + p ≤ 1 := by linarith
  have := isProbabilityMeasure_siteColorLaw hp hp hp2'
  have := isProbabilityMeasure_initConfigMeasure hp hp hp2'
  let Fbox := fenceBox M i j
  let Fnbhd := fenceNbhd M i j
  let Frim := Fnbhd \ Fbox
  have hsub_fn : Fbox ⊆ Fnbhd := fenceBox_subset_fenceNbhd M i j
  have hunion : Fbox ∪ Frim = Fnbhd := Finset.union_sdiff_of_subset hsub_fn
  have hdisj : Disjoint (Fbox : Set (ℤ × ℤ)) (Frim : Set (ℤ × ℤ)) :=
    Finset.disjoint_coe.mpr Finset.disjoint_sdiff
  have hcard_rim : Frim.card ≤ 4 * (fenceSide M) ^ 2 := by
    have h1 := Finset.card_sdiff_of_subset hsub_fn
    have h2 := card_fenceNbhd_le M i j
    have h3 := card_fenceBox M i j
    change Frim.card = (fenceNbhd M i j).card - (fenceBox M i j).card at h1
    omega
  let A₁ : Set (ℤ × ℤ → SiteColor) :=
    {ω | (∃ z ∈ Fbox, ω z = c₁) ∧ ∀ z ∈ Fbox, ω z ≠ c₂}
  let A₂ : Set (ℤ × ℤ → SiteColor) := {ω | ∀ z ∈ Frim, ω z ≠ c₂}
  have hsplit : {ω : ℤ × ℤ → SiteColor |
      (∃ z ∈ Fbox, ω z = c₁) ∧ ∀ z ∈ Fnbhd, ω z ≠ c₂} = A₁ ∩ A₂ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A₁, A₂]
    constructor
    · rintro ⟨hex, hfn⟩
      exact ⟨⟨hex, fun z hz ↦ hfn z (hsub_fn hz)⟩,
        fun z hz ↦ hfn z (Finset.sdiff_subset hz)⟩
    · rintro ⟨⟨hex, hfb⟩, hfr⟩
      refine ⟨hex, fun z hz ↦ ?_⟩
      rw [← hunion, Finset.mem_union] at hz
      exact hz.elim (hfb z) (hfr z)
  have hm₁ : MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (Fbox : Set (ℤ × ℤ))] A₁ :=
    measurableSet_blockSigma_finset_siteColor fun ω₁ ω₂ h ↦ by
      simp only [Set.mem_ofPred_eq, A₁]
      exact and_congr (exists_congr fun z ↦ and_congr_right fun hz ↦ by rw [h z hz])
        (forall₂_congr fun z hz ↦ by rw [h z hz])
  have hm₂ : MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (Frim : Set (ℤ × ℤ))] A₂ :=
    measurableSet_blockSigma_finset_siteColor fun ω₁ ω₂ h ↦ by
      simp only [Set.mem_ofPred_eq, A₂]
      exact forall₂_congr fun z hz ↦ by rw [h z hz]
  have hind := initConfigMeasure_iIndepSet_of_disjoint (κ := Bool) p p hp hp hp2'
    (fun b ↦ if b then (Fbox : Set (ℤ × ℤ)) else (Frim : Set (ℤ × ℤ)))
    (fun a b hab ↦ by
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hdisj.symm
      · exact hdisj
      · exact absurd rfl hab)
    (fun b ↦ if b then A₁ else A₂)
    (fun b ↦ by cases b <;> assumption)
  have hmul_meas : (initConfigMeasure p p).real (A₁ ∩ A₂) =
      (initConfigMeasure p p).real A₁ * (initConfigMeasure p p).real A₂ := by
    have hbi := hind.meas_biInter ({true, false} : Finset Bool)
    have hset : (⋂ b ∈ ({true, false} : Finset Bool), if b then A₁ else A₂) = A₁ ∩ A₂ := by
      ext ω; simp [and_comm]
    have hprod : (∏ b ∈ ({true, false} : Finset Bool),
        initConfigMeasure p p (if b then A₁ else A₂)) =
        initConfigMeasure p p A₁ * initConfigMeasure p p A₂ := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]; simp
    rw [hset, hprod] at hbi
    simp only [measureReal_def, hbi, ENNReal.toReal_mul]
  have hc₁_law : siteColorLaw p p {c₁} = ENNReal.ofReal p := by
    cases c₁ with
    | blue => simp
    | red => simp
    | empty => exact absurd rfl hc₁
  have hc₂_law : siteColorLaw p p {c₂} = ENNReal.ofReal p := by
    cases c₂ with
    | blue => simp
    | red => simp
    | empty => exact absurd rfl hc₂
  have hc₂_compl : siteColorLaw p p ({c₂} : Set SiteColor)ᶜ = ENNReal.ofReal (1 - p) := by
    rw [measure_compl (measurableSet_singleton c₂) (measure_ne_top _ _), measure_univ, hc₂_law,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hp]
  have hpair_compl : ({c₁, c₂} : Set SiteColor)ᶜ = {.empty} := by
    ext c
    cases c₁ <;> cases c₂ <;> cases c <;> simp_all
  have hpair_law : siteColorLaw p p ({c₁, c₂} : Set SiteColor)ᶜ = ENNReal.ofReal (1 - 2 * p) := by
    rw [hpair_compl, siteColorLaw_empty, show 1 - p - p = 1 - 2 * p by ring]
  let B₀ : Set (ℤ × ℤ → SiteColor) := {ω | ∀ z ∈ Fbox, ω z ≠ c₂}
  let E₀ : Set (ℤ × ℤ → SiteColor) := {ω | ∀ z ∈ Fbox, ω z ≠ c₁ ∧ ω z ≠ c₂}
  have hE₀_sub : E₀ ⊆ B₀ := fun _ h z hz ↦ (h z hz).2
  have hA₁_diff : A₁ = B₀ \ E₀ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A₁, B₀, E₀]
    constructor
    · rintro ⟨⟨z, hz, hzc⟩, hnb⟩
      exact ⟨hnb, fun h ↦ absurd hzc (h z hz).1⟩
    · rintro ⟨hnb, hne⟩
      refine ⟨?_, hnb⟩
      by_contra hnone
      push Not at hnone
      exact hne fun z hz ↦ ⟨hnone z hz, hnb z hz⟩
  have hmE₀ : MeasurableSet E₀ := by
    rw [show E₀ = (Fbox : Set (ℤ × ℤ)).pi fun _ ↦ ({c₁, c₂} : Set SiteColor)ᶜ by
      ext ω; simp [E₀, not_or]]
    exact MeasurableSet.pi Fbox.countable_toSet fun _ _ ↦
      ((measurableSet_singleton c₂).insert c₁).compl
  have hB₀_real : (initConfigMeasure p p).real B₀ = (1 - p) ^ (fenceSide M) ^ 2 := by
    have heq : B₀ = (Fbox : Set (ℤ × ℤ)).pi fun _ ↦ ({c₂} : Set SiteColor)ᶜ := by
      ext ω; simp [B₀]
    rw [measureReal_def, heq, initConfigMeasure_def, Measure.infinitePi_pi _
      (fun _ _ ↦ (measurableSet_singleton c₂).compl), hc₂_compl, Finset.prod_const,
      card_fenceBox, ← ENNReal.ofReal_pow (by linarith),
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  have hE₀_real : (initConfigMeasure p p).real E₀ = (1 - 2 * p) ^ (fenceSide M) ^ 2 := by
    have heq : E₀ = (Fbox : Set (ℤ × ℤ)).pi fun _ ↦ ({c₁, c₂} : Set SiteColor)ᶜ := by
      ext ω; simp [E₀, not_or]
    rw [measureReal_def, heq, initConfigMeasure_def, Measure.infinitePi_pi _
      (fun _ _ ↦ ((measurableSet_singleton c₂).insert c₁).compl),
      hpair_law, Finset.prod_const, card_fenceBox, ← ENNReal.ofReal_pow (by linarith),
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  have hA₁_eq : (initConfigMeasure p p).real A₁ =
      (1 - p) ^ (fenceSide M) ^ 2 - (1 - 2 * p) ^ (fenceSide M) ^ 2 := by
    rw [hA₁_diff, measureReal_sdiff hE₀_sub hmE₀ (measure_ne_top _ _), hB₀_real, hE₀_real]
  have hA₂_real : (initConfigMeasure p p).real A₂ = (1 - p) ^ Frim.card := by
    have heq : A₂ = (Frim : Set (ℤ × ℤ)).pi fun _ ↦ ({c₂} : Set SiteColor)ᶜ := by
      ext ω; simp [A₂]
    rw [measureReal_def, heq, initConfigMeasure_def, Measure.infinitePi_pi _
      (fun _ _ ↦ (measurableSet_singleton c₂).compl), hc₂_compl, Finset.prod_const,
      ← ENNReal.ofReal_pow (by linarith), ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  have hA₂_ge : (1 - p) ^ (4 * (fenceSide M) ^ 2) ≤ (initConfigMeasure p p).real A₂ := by
    rw [hA₂_real]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard_rim
  rw [hsplit, hmul_meas, hA₁_eq]
  exact mul_le_mul_of_nonneg_left hA₂_ge (by rw [← hA₁_eq]; exact measureReal_nonneg)

private noncomputable def fenceAlpha : ℝ :=
  ((Real.exp (-1) - Real.exp (-2)) * Real.exp (-4)) / 2

private lemma fenceAlpha_pos : 0 < fenceAlpha := by
  dsimp only [fenceAlpha]
  have h1 : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  have h2 : 0 < Real.exp (-4) := Real.exp_pos _
  linarith [mul_pos (sub_pos.mpr h1) h2]

private lemma fenceAlpha_le_half : fenceAlpha ≤ 1 / 2 := by
  dsimp only [fenceAlpha]
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h2 : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
  have h3 : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h0 : 0 ≤ Real.exp (-4) := (Real.exp_pos _).le
  have hm : (Real.exp (-1) - Real.exp (-2)) * Real.exp (-4) ≤ 1 :=
    (mul_le_mul (by linarith) h3 h0 zero_le_one).trans_eq (one_mul 1)
  linarith

private lemma eventually_fence_prob_ge :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ p ∧ 2 * p ≤ 1 ∧
      ∀ i j : ℤ,
        fenceAlpha ≤ (initConfigMeasure p p).real {ω | isRedFence (fenceScale p) i j ω} ∧
        fenceAlpha ≤ (initConfigMeasure p p).real {ω | isBlueFence (fenceScale p) i j ω} := by
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have ht_1 := tendsto_one_sub_mul_pow_fenceSide 1 1
  have ht_2 := tendsto_one_sub_mul_pow_fenceSide 2 1
  have ht_4 := tendsto_one_sub_mul_pow_fenceSide 1 4
  have ht_prod : Filter.Tendsto
      (fun p : ℝ ↦ ((1 - p) ^ (fenceSide (fenceScale p)) ^ 2 -
          (1 - 2 * p) ^ (fenceSide (fenceScale p)) ^ 2) *
        (1 - p) ^ (4 * (fenceSide (fenceScale p)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * fenceAlpha)) := by
    have hlim : (Real.exp (-1) - Real.exp (-2)) * Real.exp (-4) = 2 * fenceAlpha := by
      dsimp only [fenceAlpha]; ring
    rw [← hlim]
    simpa [one_mul, neg_mul] using ((ht_1.sub ht_2).mul ht_4)
  have hev_p : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p := eventually_mem_nhdsWithin
  have hgt : fenceAlpha < 2 * fenceAlpha := by linarith [fenceAlpha_pos]
  filter_upwards [hev_p, ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    ht_prod.eventually (Ioi_mem_nhds hgt)] with p hp hp1 hlow
  refine ⟨hp.le, by linarith, fun i j ↦ ⟨?_, ?_⟩⟩
  · have hrb := initConfigMeasure_real_fence_ge hp.le (by linarith)
      (c₁ := .red) (c₂ := .blue) (by decide) (by decide) (by decide) (fenceScale p) i j
    simpa [isRedFence_def] using hlow.le.trans hrb
  · have hbr := initConfigMeasure_real_fence_ge hp.le (by linarith)
      (c₁ := .blue) (c₂ := .red) (by decide) (by decide) (by decide) (fenceScale p) i j
    simpa [isBlueFence_def] using hlow.le.trans hbr

private lemma initConfigMeasure_real_forall_not_fence_le {p α : ℝ} (hp : 0 ≤ p)
    (hp2 : 2 * p ≤ 1) (M K : ℕ) (P : ℤ → ℤ → (ℤ × ℤ → SiteColor) → Prop)
    (hmP : ∀ i j, MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (fenceNbhd M i j : Set (ℤ × ℤ))] {ω | P i j ω})
    (f : ℕ → ℤ × ℤ)
    (hsep : Pairwise fun a b ↦
      3 ≤ max ((f a).1 - (f b).1).natAbs ((f a).2 - (f b).2).natAbs)
    (hlb : ∀ s : ℕ, α ≤ (initConfigMeasure p p).real {ω | P (f s).1 (f s).2 ω}) :
    (initConfigMeasure p p).real
        {ω | ∀ s ∈ Finset.range K, ¬ P (f s).1 (f s).2 ω} ≤
      (1 - α) ^ K := by
  have hp2' : p + p ≤ 1 := by linarith
  have := isProbabilityMeasure_initConfigMeasure hp hp hp2'
  let A : ℕ → Set (ℤ × ℤ → SiteColor) := fun s ↦ {ω | ¬ P (f s).1 (f s).2 ω}
  have hind := initConfigMeasure_iIndepSet_of_disjoint p p hp hp hp2'
    (fun s ↦ (fenceNbhd M (f s).1 (f s).2 : Set (ℤ × ℤ)))
    (fun a b hab ↦ fenceNbhd_disjoint_of_max_ge_three (hsep hab))
    A (fun s ↦ (hmP (f s).1 (f s).2).compl)
  have hset : {ω : ℤ × ℤ → SiteColor |
      ∀ s ∈ Finset.range K, ¬ P (f s).1 (f s).2 ω} =
      ⋂ s ∈ Finset.range K, A s := by ext ω; simp [A]
  rw [hset, measureReal_def, hind.meas_biInter (Finset.range K), ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  have hterm : ∀ s ∈ Finset.range K, (initConfigMeasure p p).real (A s) ≤ 1 - α := fun s _ ↦ by
    have hm_full : MeasurableSet {ω : ℤ × ℤ → SiteColor | P (f s).1 (f s).2 ω} :=
      TauCeti.Probability.blockSigma_le (fenceNbhd M (f s).1 (f s).2 : Set (ℤ × ℤ))
        (fun _ _ ↦ measurable_pi_apply _) _ (hmP (f s).1 (f s).2)
    have hcomp := probReal_compl_eq_one_sub (μ := initConfigMeasure p p) hm_full
    change (initConfigMeasure p p).real (A s) = _ at hcomp
    linarith [hlb s]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) hterm).trans_eq
    (by simp [Finset.prod_const, Finset.card_range])

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (S : Finset ι) (E : ι → Set α) :
    μ.real (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, μ.real (E i) := by
  have h := measure_biUnion_finset_le (μ := μ) S E
  have htop : (∑ i ∈ S, μ (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (E i)
  simpa [measureReal_def, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ (E i))] using
    ENNReal.toReal_mono htop h

private lemma initConfigMeasure_real_not_allFencesGood_le {p α : ℝ} (hp : 0 ≤ p)
    (hp2 : 2 * p ≤ 1) {K : ℕ} (hK : 1 ≤ K) (M : ℕ)
    (hlb : ∀ i j : ℤ,
      α ≤ (initConfigMeasure p p).real {ω | isRedFence M i j ω} ∧
      α ≤ (initConfigMeasure p p).real {ω | isBlueFence M i j ω}) :
    (initConfigMeasure p p).real {ω | ¬ allFencesGood (3 * K) M ω} ≤
      ((4 + 4 * (2 * (3 * K) + 1) : ℕ) : ℝ) * (1 - α) ^ K := by
  have hp2' : p + p ≤ 1 := by linarith
  have := isProbabilityMeasure_initConfigMeasure hp hp hp2'
  let L : ℕ := 3 * K
  let I : Finset ℤ := Finset.Icc (-(L : ℤ)) L
  have hI_card : I.card = 2 * L + 1 := by
    rw [Int.card_Icc]
    have h1 : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
    exact h1
  let fRp : ℤ → ℕ → ℤ × ℤ := fun j s ↦ (1 + 3 * (s : ℤ), j)
  let fRm : ℤ → ℕ → ℤ × ℤ := fun j s ↦ (-(1 + 3 * (s : ℤ)), j)
  let fBp : ℤ → ℕ → ℤ × ℤ := fun i s ↦ (i, 1 + 3 * (s : ℤ))
  let fBm : ℤ → ℕ → ℤ × ℤ := fun i s ↦ (i, -(1 + 3 * (s : ℤ)))
  let gRp : ℤ → ℕ → ℤ × ℤ := fun j s ↦ ((L : ℤ) + 2 + 3 * (s : ℤ), j)
  let gRm : ℤ → ℕ → ℤ × ℤ := fun j s ↦ (-((L : ℤ) + 2 + 3 * (s : ℤ)), j)
  let gBp : ℤ → ℕ → ℤ × ℤ := fun i s ↦ (i, (L : ℤ) + 2 + 3 * (s : ℤ))
  let gBm : ℤ → ℕ → ℤ × ℤ := fun i s ↦ (i, -((L : ℤ) + 2 + 3 * (s : ℤ)))
  have hsep_add : ∀ (c k : ℤ), Pairwise fun a b : ℕ ↦
      3 ≤ max ((c + 3 * (a : ℤ)) - (c + 3 * (b : ℤ))).natAbs (k - k).natAbs := by
    intro c k a b hab; simp; omega
  have hsep_neg : ∀ (c k : ℤ), Pairwise fun a b : ℕ ↦
      3 ≤ max ((-(c + 3 * (a : ℤ))) - (-(c + 3 * (b : ℤ)))).natAbs (k - k).natAbs := by
    intro c k a b hab; simp; omega
  have hsep_add2 : ∀ (k c : ℤ), Pairwise fun a b : ℕ ↦
      3 ≤ max (k - k).natAbs ((c + 3 * (a : ℤ)) - (c + 3 * (b : ℤ))).natAbs := by
    intro k c a b hab; simp; omega
  have hsep_neg2 : ∀ (k c : ℤ), Pairwise fun a b : ℕ ↦
      3 ≤ max (k - k).natAbs ((-(c + 3 * (a : ℤ))) - (-(c + 3 * (b : ℤ)))).natAbs := by
    intro k c a b hab; simp; omega
  let E_r1 : Set (ℤ × ℤ → SiteColor) :=
    {ω | ∀ s ∈ Finset.range K, ¬ isRedFence M (fRp 0 s).1 (fRp 0 s).2 ω}
  let E_r2 : Set (ℤ × ℤ → SiteColor) :=
    {ω | ∀ s ∈ Finset.range K, ¬ isRedFence M (fRm 0 s).1 (fRm 0 s).2 ω}
  let E_b1 : Set (ℤ × ℤ → SiteColor) :=
    {ω | ∀ s ∈ Finset.range K, ¬ isBlueFence M (fBp 0 s).1 (fBp 0 s).2 ω}
  let E_b2 : Set (ℤ × ℤ → SiteColor) :=
    {ω | ∀ s ∈ Finset.range K, ¬ isBlueFence M (fBm 0 s).1 (fBm 0 s).2 ω}
  let E_Rp : ℤ → Set (ℤ × ℤ → SiteColor) := fun j ↦
    {ω | ∀ s ∈ Finset.range K, ¬ isRedFence M (gRp j s).1 (gRp j s).2 ω}
  let E_Rm : ℤ → Set (ℤ × ℤ → SiteColor) := fun j ↦
    {ω | ∀ s ∈ Finset.range K, ¬ isRedFence M (gRm j s).1 (gRm j s).2 ω}
  let E_Bp : ℤ → Set (ℤ × ℤ → SiteColor) := fun i ↦
    {ω | ∀ s ∈ Finset.range K, ¬ isBlueFence M (gBp i s).1 (gBp i s).2 ω}
  let E_Bm : ℤ → Set (ℤ × ℤ → SiteColor) := fun i ↦
    {ω | ∀ s ∈ Finset.range K, ¬ isBlueFence M (gBm i s).1 (gBm i s).2 ω}
  have hsub : {ω : ℤ × ℤ → SiteColor | ¬ allFencesGood L M ω} ⊆
      E_r1 ∪ (E_r2 ∪ (E_b1 ∪ (E_b2 ∪
        ((⋃ j ∈ I, E_Rp j) ∪ ((⋃ j ∈ I, E_Rm j) ∪
          ((⋃ i ∈ I, E_Bp i) ∪ (⋃ i ∈ I, E_Bm i))))))) := by
    intro ω hnot
    by_contra hnone
    dsimp only [E_r1, E_r2, E_b1, E_b2, E_Rp, E_Rm, E_Bp, E_Bm] at hnone
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_forall, not_not] at hnone
    rcases hnone with ⟨⟨s1, hs1, hr1⟩, ⟨s2, hs2, hr2⟩, ⟨s3, hs3, hb1⟩, ⟨s4, hs4, hb2⟩,
      hRp, hRm, hBp, hBm⟩
    rw [Finset.mem_range] at hs1 hs2 hs3 hs4
    apply hnot
    rw [allFencesGood_def]
    refine ⟨⟨1 + 3 * (s1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by dsimp [L]; omega⟩, hr1⟩,
      ⟨-(1 + 3 * (s2 : ℤ)), Finset.mem_Icc.mpr ⟨by dsimp [L]; omega, by omega⟩, hr2⟩,
      ⟨1 + 3 * (s3 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by dsimp [L]; omega⟩, hb1⟩,
      ⟨-(1 + 3 * (s4 : ℤ)), Finset.mem_Icc.mpr ⟨by dsimp [L]; omega, by omega⟩, hb2⟩,
      fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨s, hs, hrs⟩ := hRp j hj
      obtain ⟨s', hs', hrs'⟩ := hRm j hj
      rw [Finset.mem_range] at hs hs'
      exact ⟨⟨(L : ℤ) + 2 + 3 * (s : ℤ),
          Finset.mem_Icc.mpr ⟨by omega, by dsimp [L]; omega⟩, hrs⟩,
        ⟨-((L : ℤ) + 2 + 3 * (s' : ℤ)),
          Finset.mem_Icc.mpr ⟨by dsimp [L]; omega, by omega⟩, hrs'⟩⟩
    · obtain ⟨s, hs, hbs⟩ := hBp i hi
      obtain ⟨s', hs', hbs'⟩ := hBm i hi
      rw [Finset.mem_range] at hs hs'
      exact ⟨⟨(L : ℤ) + 2 + 3 * (s : ℤ),
          Finset.mem_Icc.mpr ⟨by omega, by dsimp [L]; omega⟩, hbs⟩,
        ⟨-((L : ℤ) + 2 + 3 * (s' : ℤ)),
          Finset.mem_Icc.mpr ⟨by dsimp [L]; omega, by omega⟩, hbs'⟩⟩
  have hb_r1 : (initConfigMeasure p p).real E_r1 ≤ (1 - α) ^ K :=
    initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isRedFence M)
      (measurableSet_blockSigma_isRedFence M) (fRp 0) (hsep_add 1 0) (fun s ↦ (hlb _ _).1)
  have hb_r2 : (initConfigMeasure p p).real E_r2 ≤ (1 - α) ^ K :=
    initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isRedFence M)
      (measurableSet_blockSigma_isRedFence M) (fRm 0) (hsep_neg 1 0) (fun s ↦ (hlb _ _).1)
  have hb_b1 : (initConfigMeasure p p).real E_b1 ≤ (1 - α) ^ K :=
    initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isBlueFence M)
      (measurableSet_blockSigma_isBlueFence M) (fBp 0) (hsep_add2 0 1) (fun s ↦ (hlb _ _).2)
  have hb_b2 : (initConfigMeasure p p).real E_b2 ≤ (1 - α) ^ K :=
    initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isBlueFence M)
      (measurableSet_blockSigma_isBlueFence M) (fBm 0) (hsep_neg2 0 1) (fun s ↦ (hlb _ _).2)
  have hb_Rp : (initConfigMeasure p p).real (⋃ j ∈ I, E_Rp j) ≤
      ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by
    refine (measureReal_biUnion_finset_le I E_Rp).trans ?_
    calc ∑ j ∈ I, (initConfigMeasure p p).real (E_Rp j)
      _ ≤ ∑ _ ∈ I, (1 - α) ^ K := Finset.sum_le_sum fun j _ ↦
          initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isRedFence M)
            (measurableSet_blockSigma_isRedFence M) (gRp j)
            (hsep_add ((L : ℤ) + 2) j) (fun s ↦ (hlb _ _).1)
      _ = ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by simp [hI_card]
  have hb_Rm : (initConfigMeasure p p).real (⋃ j ∈ I, E_Rm j) ≤
      ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by
    refine (measureReal_biUnion_finset_le I E_Rm).trans ?_
    calc ∑ j ∈ I, (initConfigMeasure p p).real (E_Rm j)
      _ ≤ ∑ _ ∈ I, (1 - α) ^ K := Finset.sum_le_sum fun j _ ↦
          initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isRedFence M)
            (measurableSet_blockSigma_isRedFence M) (gRm j)
            (hsep_neg ((L : ℤ) + 2) j) (fun s ↦ (hlb _ _).1)
      _ = ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by simp [hI_card]
  have hb_Bp : (initConfigMeasure p p).real (⋃ i ∈ I, E_Bp i) ≤
      ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by
    refine (measureReal_biUnion_finset_le I E_Bp).trans ?_
    calc ∑ i ∈ I, (initConfigMeasure p p).real (E_Bp i)
      _ ≤ ∑ _ ∈ I, (1 - α) ^ K := Finset.sum_le_sum fun i _ ↦
          initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isBlueFence M)
            (measurableSet_blockSigma_isBlueFence M) (gBp i)
            (hsep_add2 i ((L : ℤ) + 2)) (fun s ↦ (hlb _ _).2)
      _ = ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by simp [hI_card]
  have hb_Bm : (initConfigMeasure p p).real (⋃ i ∈ I, E_Bm i) ≤
      ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by
    refine (measureReal_biUnion_finset_le I E_Bm).trans ?_
    calc ∑ i ∈ I, (initConfigMeasure p p).real (E_Bm i)
      _ ≤ ∑ _ ∈ I, (1 - α) ^ K := Finset.sum_le_sum fun i _ ↦
          initConfigMeasure_real_forall_not_fence_le hp hp2 M K (isBlueFence M)
            (measurableSet_blockSigma_isBlueFence M) (gBm i)
            (hsep_neg2 i ((L : ℤ) + 2)) (fun s ↦ (hlb _ _).2)
      _ = ((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K := by simp [hI_card]
  have hu : (initConfigMeasure p p).real {ω | ¬ allFencesGood (3 * K) M ω} ≤
      (initConfigMeasure p p).real E_r1 +
        (initConfigMeasure p p).real (E_r2 ∪ (E_b1 ∪ (E_b2 ∪
          ((⋃ j ∈ I, E_Rp j) ∪ ((⋃ j ∈ I, E_Rm j) ∪
            ((⋃ i ∈ I, E_Bp i) ∪ (⋃ i ∈ I, E_Bm i))))))) :=
    (measureReal_mono hsub).trans (measureReal_union_le (μ := initConfigMeasure p p) _ _)
  have hu1 := measureReal_union_le (μ := initConfigMeasure p p) E_r2
    (E_b1 ∪ (E_b2 ∪ ((⋃ j ∈ I, E_Rp j) ∪ ((⋃ j ∈ I, E_Rm j) ∪
      ((⋃ i ∈ I, E_Bp i) ∪ (⋃ i ∈ I, E_Bm i))))))
  have hu2 := measureReal_union_le (μ := initConfigMeasure p p) E_b1
    (E_b2 ∪ ((⋃ j ∈ I, E_Rp j) ∪ ((⋃ j ∈ I, E_Rm j) ∪
      ((⋃ i ∈ I, E_Bp i) ∪ (⋃ i ∈ I, E_Bm i)))))
  have hu3 := measureReal_union_le (μ := initConfigMeasure p p) E_b2
    ((⋃ j ∈ I, E_Rp j) ∪ ((⋃ j ∈ I, E_Rm j) ∪
      ((⋃ i ∈ I, E_Bp i) ∪ (⋃ i ∈ I, E_Bm i))))
  have hu4 := measureReal_union_le (μ := initConfigMeasure p p) (⋃ j ∈ I, E_Rp j)
    ((⋃ j ∈ I, E_Rm j) ∪ ((⋃ i ∈ I, E_Bp i) ∪ (⋃ i ∈ I, E_Bm i)))
  have hu5 := measureReal_union_le (μ := initConfigMeasure p p) (⋃ j ∈ I, E_Rm j)
    ((⋃ i ∈ I, E_Bp i) ∪ (⋃ i ∈ I, E_Bm i))
  have hu6 := measureReal_union_le (μ := initConfigMeasure p p) (⋃ i ∈ I, E_Bp i)
    (⋃ i ∈ I, E_Bm i)
  have hcast : ((4 + 4 * (2 * (3 * K) + 1) : ℕ) : ℝ) * (1 - α) ^ K =
      4 * (1 - α) ^ K + 4 * (((2 * L + 1 : ℕ) : ℝ) * (1 - α) ^ K) := by
    dsimp only [L]; push_cast; ring
  linarith

private lemma exists_fence_K_lt {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 1 ≤ K ∧
      ((4 + 4 * (2 * (3 * K) + 1) : ℕ) : ℝ) * (1 - fenceAlpha) ^ K < η := by
  have hnorm : ‖1 - fenceAlpha‖ < 1 := by
    rw [Real.norm_of_nonneg (by linarith [fenceAlpha_le_half])]
    linarith [fenceAlpha_pos]
  have hs1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
  have hs0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - fenceAlpha)
    (by linarith [fenceAlpha_le_half]) (by linarith [fenceAlpha_pos])
  have ht : Filter.Tendsto
      (fun K : ℕ ↦ ((4 + 4 * (2 * (3 * K) + 1) : ℕ) : ℝ) * (1 - fenceAlpha) ^ K)
      Filter.atTop (nhds 0) := by
    have hrewrite :
        (fun K : ℕ ↦ ((4 + 4 * (2 * (3 * K) + 1) : ℕ) : ℝ) * (1 - fenceAlpha) ^ K) =
        fun K : ℕ ↦ 24 * ((K : ℝ) ^ 1 * (1 - fenceAlpha) ^ K) + 8 * (1 - fenceAlpha) ^ K := by
      ext K; push_cast; ring
    rw [hrewrite]
    simpa using ((tendsto_const_nhds (x := (24 : ℝ))).mul hs1).add
      ((tendsto_const_nhds (x := (8 : ℝ))).mul hs0)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const hη)
  exact ⟨max N 1, le_max_right N 1, hN _ (le_max_left N 1)⟩

end FenceProbabilityBounds

section Part2EmptyWinsAndMainTheorem

private lemma tendsto_twoColor_foreverEmpty_B3_R3 :
    Filter.Tendsto
      (fun p ↦ (growthMeasure p p).real {u | foreverEmpty B3 R3 1 u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h3 := (thm_1d_three_phases (ρ := 1) (τ := 1) le_rfl le_rfl one_pos).2.2.1
    (q := id) (F := nhdsWithin 0 (Set.Ioi 0)) le_rfl
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have hev_p : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p := eventually_mem_nhdsWithin
  have hq0 : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < id p ∧ p + id p ≤ 1 := by
    filter_upwards [hev_p, ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with
      p hp hp2
    exact ⟨hp, by dsimp [id]; linarith⟩
  have hq_lo : Filter.Tendsto
      (fun p : ℝ ↦ p ^ (1 / ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) / id p)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    refine (ht_id.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [hev_p] with p hp
    calc p ^ (1 / 2 : ℝ)
      _ = p ^ (3 / 2 - 1 : ℝ) := by norm_num
      _ = p ^ (3 / 2 : ℝ) / p ^ (1 : ℝ) := Real.rpow_sub hp _ _
      _ = p ^ (1 / ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) / id p := by
        rw [Real.rpow_one, show 1 / ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) =
          3 / 2 by norm_num]
        rfl
  have hq_hi : Filter.Tendsto
      (fun p : ℝ ↦
        id p / p ^ (1 / (1 / ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    refine (ht_id.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 3)).congr' ?_
    filter_upwards [hev_p] with p hp
    calc p ^ (1 / 3 : ℝ)
      _ = p ^ (1 - 2 / 3 : ℝ) := by norm_num
      _ = p ^ (1 : ℝ) / p ^ (2 / 3 : ℝ) := Real.rpow_sub hp _ _
      _ = id p / p ^ (1 / (1 / ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1))) := by
        rw [Real.rpow_one,
          show 1 / (1 / ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) =
            2 / 3 by norm_num]
        rfl
  refine (h3 hq0 hq_lo hq_hi).congr fun p ↦ ?_
  congr 1; ext u; exact (foreverEmpty_B3_R3_iff 1 u.1 u.2 (0, 0)).symm

private lemma card_rectBox_threeT (T : ℕ) :
    (rectBox (-(3 * (T : ℤ))) (3 * (T : ℤ)) (-(3 * (T : ℤ))) (3 * (T : ℤ))).card =
      (6 * T + 1) ^ 2 := by
  rw [rectBox_def, Finset.card_product, Int.card_Icc]
  have h1 : (3 * (T : ℤ) + 1 - -(3 * (T : ℤ))).toNat = 6 * T + 1 := by omega
  rw [h1, sq]

/-- Part 2 of `thm:3-color` (`q ≪ p`, origin forever empty): if `0 ≤ q p` and `2 * p + q p ≤ 1`
eventually as `p → 0⁺` with `q p / p → 0`, then
`(growth3Measure p p (q p)).real {0 is forever empty} → 1`. -/
theorem thm_3color_empty_wins {q : ℝ → ℝ}
    (hq_prob : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ q p ∧ 2 * p + q p ≤ 1)
    (hq_lim : Filter.Tendsto (fun p ↦ q p / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto
      (fun p ↦ (growth3Measure p p (q p)).real
        {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK1, hK_lt⟩ := exists_fence_K_lt (by positivity : 0 < η / 3)
  let L : ℕ := 3 * K
  have hL : 1 ≤ L := by omega
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have ht_green_err : Filter.Tendsto
      (fun p : ℝ ↦ (6 * (T_fence L (fenceScale p) : ℝ) + 1) ^ 2 * (q p / (1 - 2 * p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht_dom : Filter.Tendsto
        (fun p : ℝ ↦ ((24 * (L : ℝ) + 31) ^ 2) *
          ((fenceSide (fenceScale p) : ℝ) ^ 2 * p) * (q p / p) * (1 / (1 - 2 * p)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h12p : Filter.Tendsto (fun p : ℝ ↦ 1 / (1 - 2 * p))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (2 : ℝ))).mul ht_id))
          (by norm_num)).congr (fun _ ↦ rfl)
        rw [show (1 : ℝ) / (1 - 2 * 0) = 1 by norm_num] at h
        exact h
      have h := (((tendsto_const_nhds (x := (24 * (L : ℝ) + 31) ^ 2)).mul
        tendsto_fenceSide_sq_mul_id).mul hq_lim).mul h12p
      rw [show ((24 * (L : ℝ) + 31) ^ 2) * 1 * 0 * 1 = (0 : ℝ) by norm_num] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_dom ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin, hq_prob,
        ht_id.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with p _ ⟨hq, _⟩ hp4
      exact mul_nonneg (sq_nonneg _) (div_nonneg hq (by linarith))
    · filter_upwards [eventually_mem_nhdsWithin, hq_prob,
        ht_id.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with p hp ⟨hq, _⟩ hp4
      have hp_pos : 0 < p := Set.mem_Ioi.mp hp
      have hN1 : (1 : ℝ) ≤ fenceSide (fenceScale p) := by
        exact_mod_cast fenceSide_pos (fenceScale p)
      have hT_le : 6 * (T_fence L (fenceScale p) : ℝ) + 1 ≤
          (24 * (L : ℝ) + 31) * (fenceSide (fenceScale p) : ℝ) := by
        rw [T_fence_def]; push_cast; nlinarith
      have hT_sq : (6 * (T_fence L (fenceScale p) : ℝ) + 1) ^ 2 ≤
          (24 * (L : ℝ) + 31) ^ 2 * (fenceSide (fenceScale p) : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hT_le 2).trans_eq (by ring)
      have hqp_eq : (fenceSide (fenceScale p) : ℝ) ^ 2 * p * (q p / p) * (1 / (1 - 2 * p)) =
          (fenceSide (fenceScale p) : ℝ) ^ 2 * (q p / (1 - 2 * p)) := by
        field_simp [hp_pos.ne']
      calc (6 * (T_fence L (fenceScale p) : ℝ) + 1) ^ 2 * (q p / (1 - 2 * p))
        _ ≤ ((24 * (L : ℝ) + 31) ^ 2 * (fenceSide (fenceScale p) : ℝ) ^ 2) *
            (q p / (1 - 2 * p)) := mul_le_mul_of_nonneg_right hT_sq (div_nonneg hq (by linarith))
        _ = (24 * (L : ℝ) + 31) ^ 2 *
            ((fenceSide (fenceScale p) : ℝ) ^ 2 * p) * (q p / p) * (1 / (1 - 2 * p)) := by
          rw [mul_assoc ((24 * (L : ℝ) + 31) ^ 2), ← hqp_eq]; ring
  filter_upwards [eventually_mem_nhdsWithin, hq_prob,
    ht_id.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    tendsto_twoColor_foreverEmpty_B3_R3.eventually
      (Ioi_mem_nhds (by linarith : 1 - η / 3 < 1)),
    eventually_fence_prob_ge,
    ht_green_err.eventually_lt_const (by positivity : 0 < η / 3)] with
    p hp ⟨hq, hpq⟩ hp4 h2c_gt ⟨hp0, hp2, hfence_lb⟩ hgreen_lt
  have hp_pos : 0 < p := Set.mem_Ioi.mp hp
  have hp2_lt : 2 * p < 1 := by linarith
  have hp2' : p + p ≤ 1 := by linarith
  have hpq' : p + p + q p ≤ 1 := by linarith
  have := isProbabilityMeasure_siteColorLaw hp0 hp0 hp2'
  have := isProbabilityMeasure_initConfigMeasure hp0 hp0 hp2'
  have := isProbabilityMeasure_growthMeasure hp0 hp0 hp2'
  have := isProbabilityMeasure_growth3Measure hp0 hp0 hq hpq'
  let q'U : unitInterval :=
    ⟨q p / (1 - 2 * p), div_nonneg hq (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  let μ := ((initConfigMeasure p p).prod (bernoulliHomMeasure (ℤ × ℤ) q'U)).prod tiePerm3Measure
  let M : ℕ := fenceScale p
  let T : ℕ := T_fence L M
  let BoxG : Finset (ℤ × ℤ) :=
    rectBox (-(3 * (T : ℤ))) (3 * (T : ℤ)) (-(3 * (T : ℤ))) (3 * (T : ℤ))
  let Φ₁ : ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Equiv.Perm (Fin 3)) →
      (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) :=
    fun w ↦ (w.1.1, fun z ↦ perm3ToCoin (w.2 z))
  let Φ₂ : ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Equiv.Perm (Fin 3)) →
      (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) :=
    fun w ↦ (redBlueThenGreenCombine w.1.1 w.1.2, w.2)
  have hm_coin :
      Measurable (fun tie : ℤ × ℤ → Equiv.Perm (Fin 3) ↦ fun z ↦ perm3ToCoin (tie z)) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable perm3ToCoin).comp (measurable_pi_apply z)
  have hm_Φ₁ : Measurable Φ₁ :=
    (measurable_fst.comp measurable_fst).prodMk (hm_coin.comp measurable_snd)
  have hm_Φ₂ : Measurable Φ₂ :=
    (measurable_redBlueThenGreenCombine.comp measurable_fst).prodMk measurable_snd
  have hmap₁ : μ.map Φ₁ = growthMeasure p p := by
    let π₁₃ : ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Equiv.Perm (Fin 3)) →
        (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Equiv.Perm (Fin 3)) := Prod.map Prod.fst id
    have hm_π₁₃ : Measurable π₁₃ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hm_post : Measurable
        (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Equiv.Perm (Fin 3)) ↦
          (u.1, fun z ↦ perm3ToCoin (u.2 z))) :=
      measurable_fst.prodMk (hm_coin.comp measurable_snd)
    have hmap_π₁₃ : μ.map π₁₃ = (initConfigMeasure p p).prod tiePerm3Measure := by
      dsimp only [μ, π₁₃]
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
        Measure.map_fst_prod, measure_univ, one_smul]
    have hcomp : Φ₁ = (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Equiv.Perm (Fin 3)) ↦
        (u.1, fun z ↦ perm3ToCoin (u.2 z))) ∘ π₁₃ := rfl
    rw [hcomp, ← Measure.map_map hm_post hm_π₁₃, hmap_π₁₃,
      map_perm3ToCoin_prod_eq_growthMeasure hp0 hp0 hp2']
  have hmap₂ : μ.map Φ₂ = growth3Measure p p (q p) :=
    map_redBlueThenGreenCombine_prod_eq_growth3Measure hp0 hq hpq hp2_lt rfl
  let Bad₁ : Set (((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Equiv.Perm (Fin 3))) :=
    Φ₁ ⁻¹' {u | foreverEmpty B3 R3 1 u.1 u.2 (0, 0)}ᶜ
  let Bad₂ : Set (((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Equiv.Perm (Fin 3))) :=
    {w | ¬ allFencesGood L M w.1.1}
  let Bad₃ : Set (((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Equiv.Perm (Fin 3))) :=
    {w | ∃ z ∈ BoxG, w.1.2 z = true}
  have h2c_meas : MeasurableSet
      {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | foreverEmpty B3 R3 1 u.1 u.2 (0, 0)} := by
    have heq : {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | foreverEmpty B3 R3 1 u.1 u.2 (0, 0)} =
        {u | foreverEmpty (horizNbhd 1) (vertNbhd 1) 1 u.1 u.2 (0, 0)} := by
      ext u; exact foreverEmpty_B3_R3_iff 1 u.1 u.2 (0, 0)
    rw [heq]
    exact measurableSet_foreverEmpty _ _ one_pos (0, 0)
  have hBad₁_lt : μ.real Bad₁ < η / 3 := by
    have h1 : μ.real Bad₁ = (growthMeasure p p).real
        {u | foreverEmpty B3 R3 1 u.1 u.2 (0, 0)}ᶜ := by
      rw [← hmap₁, map_measureReal_apply hm_Φ₁ h2c_meas.compl]
    rw [h1, probReal_compl_eq_one_sub h2c_meas]
    linarith
  have hBad₂_le : μ.real Bad₂ ≤ η / 3 := by
    have hset : Bad₂ = ({ω : ℤ × ℤ → SiteColor | ¬ allFencesGood L M ω} ×ˢ Set.univ) ×ˢ
        Set.univ := by ext w; simp [Bad₂]
    have heq : μ.real Bad₂ = (initConfigMeasure p p).real {ω | ¬ allFencesGood L M ω} := by
      rw [hset, measureReal_def, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
        mul_one, mul_one, ← measureReal_def]
    rw [heq]
    exact (initConfigMeasure_real_not_allFencesGood_le hp0 hp2 hK1 M hfence_lb).trans hK_lt.le
  have hBad₃_lt : μ.real Bad₃ < η / 3 := by
    have hset : Bad₃ = (Set.univ ×ˢ {βG : ℤ × ℤ → Bool | ∃ z ∈ BoxG, βG z = true}) ×ˢ
        Set.univ := by ext w; simp [Bad₃]
    have heq : μ.real Bad₃ =
        (bernoulliHomMeasure (ℤ × ℤ) q'U).real {βG | ∃ z ∈ BoxG, βG z = true} := by
      rw [hset, measureReal_def, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
        mul_one, one_mul, ← measureReal_def]
    rw [heq, bernoulliHomMeasure_real_exists_true]
    have hbern := one_add_mul_le_pow (a := -(q'U : ℝ)) (by linarith [q'U.2.2]) BoxG.card
    have hsub : 1 - (1 - (q'U : ℝ)) ^ BoxG.card ≤ (BoxG.card : ℝ) * (q'U : ℝ) := by
      linarith [show (1 + -(q'U : ℝ)) ^ BoxG.card = (1 - (q'U : ℝ)) ^ BoxG.card by ring]
    have hcard : (BoxG.card : ℝ) * (q'U : ℝ) =
        (6 * (T : ℝ) + 1) ^ 2 * (q p / (1 - 2 * p)) := by
      dsimp only [BoxG, q'U]
      rw [card_rectBox_threeT T]
      push_cast
      rfl
    linarith
  let E_fe : Set ((ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3))) :=
    {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)}
  have hE_fe_meas : MeasurableSet E_fe := measurableSet_foreverEmpty3 B3 R3 G3 (0, 0)
  have hsub_bad : Φ₂ ⁻¹' E_feᶜ ⊆ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    intro w hw
    by_contra hnot
    dsimp only [Bad₁, Bad₂, Bad₃] at hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_or, not_not] at hnot hw
    rcases hnot with ⟨⟨h0, hfence⟩, hnog⟩
    have hnog' : ∀ z ∈ BoxG, w.1.2 z = false := fun z hz ↦ by
      cases hb : w.1.2 z
      · rfl
      · exact absurd ⟨z, hz, hb⟩ hnog
    exact hw (foreverEmpty3_of_allFencesGood_and_no_green hL hfence h0 hnog')
  have hc_lt : (growth3Measure p p (q p)).real E_feᶜ < η := by
    rw [← hmap₂, map_measureReal_apply hm_Φ₂ hE_fe_meas.compl]
    have hu1 := measureReal_mono (μ := μ) hsub_bad
    have hu2 := measureReal_union_le (μ := μ) (Bad₁ ∪ Bad₂) Bad₃
    have hu3 := measureReal_union_le (μ := μ) Bad₁ Bad₂
    linarith
  have hreal_gt : 1 - η < (growth3Measure p p (q p)).real E_fe := by
    have hcomp := probReal_compl_eq_one_sub (μ := growth3Measure p p (q p)) hE_fe_meas
    linarith
  have hreal_le : (growth3Measure p p (q p)).real E_fe ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Complete Theorem `thm:3-color` (`main.tex` lines 1233–1250):
- When `p ≪ q` (with `0 < q p` guarding `x / 0 = 0`), `P_{p,p,q}(0 is eventually green) → 1`;
- When `q ≪ p`, `P_{p,p,q}(0 is forever empty) → 1` and `P_{p,p,q}(0 is eventually green) → 0`. -/
theorem thm_3color {q : ℝ → ℝ}
    (hq_prob : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ q p ∧ 2 * p + q p ≤ 1) :
    ((∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < q p) →
      Filter.Tendsto (fun p ↦ p / q p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Filter.Tendsto
        (fun p ↦ (growth3Measure p p (q p)).real
          {u | eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
    (Filter.Tendsto (fun p ↦ q p / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Filter.Tendsto
        (fun p ↦ (growth3Measure p p (q p)).real
          {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto
        (fun p ↦ (growth3Measure p p (q p)).real
          {u | eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  refine ⟨fun hq_pos hq_lim ↦ ?_, fun hq_lim ↦ ?_⟩
  · exact thm_3color_green_wins (hq_pos.and hq_prob |>.mono fun _ h ↦ ⟨h.1, h.2.2⟩) hq_lim
  · have h_emp := thm_3color_empty_wins hq_prob hq_lim
    refine ⟨h_emp, ?_⟩
    have ht_zero : Filter.Tendsto
        (fun p ↦ 1 - (growth3Measure p p (q p)).real
          {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_emp
    have hev_p : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p := eventually_mem_nhdsWithin
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_zero ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
    · filter_upwards [hev_p, hq_prob] with p hp ⟨hq, hpq⟩
      have := isProbabilityMeasure_growth3Measure hp.le hp.le hq (by linarith)
      have hsub : {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
            eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)} ⊆
          {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)}ᶜ := fun u hg he ↦ by
        change eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0) at hg
        change foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0) at he
        rw [foreverEmpty3_iff_not_eventuallyNonempty3, eventuallyNonempty3_iff_or] at he
        exact he (Or.inr (Or.inr hg))
      have hm := measureReal_mono (μ := growth3Measure p p (q p)) hsub
      rwa [probReal_compl_eq_one_sub (measurableSet_foreverEmpty3 B3 R3 G3 (0, 0))] at hm

end Part2EmptyWinsAndMainTheorem

section ThreeColorNonVacuity

/-- Joint non-vacuity witness for `ThreeColorTheorem`:
1. Concrete `m = 1` green box where `(1, 1)` is `.green` and `[-2, 2]^2` has no `.blue`/`.red`,
   so `stateAt3 B3 R3 G3 ω tie 2 (0, 0) = .green`.
2. Concrete two-stage fence enclosure witness from `exists_threeColorFences_nonvacuity_witness`.
3. Under `growth3Measure (1 / 4) (1 / 4) (1 / 4)`, both `eventuallyGreen3` and `foreverEmpty3`
   at `(0, 0)` have probabilities strictly in `(0, 1)`.
4. Explicit rate families `q₁ p = p ^ (1 / 2)` (`p ≪ q₁`) and `q₂ p = p ^ 2` (`q₂ ≪ p`) satisfy
   all asymptotic hypotheses of `thm_3color`. -/
theorem exists_threeColor_nonvacuity_witness :
    (∃ (ωg : ℤ × ℤ → SiteColor3),
      stateAt3 B3 R3 G3 ωg (fun _ ↦ Equiv.refl _) 2 (0, 0) = .green ∧
      eventuallyGreen3 B3 R3 G3 ωg (fun _ ↦ Equiv.refl _) (0, 0)) ∧
    (∃ (ω₂ : ℤ × ℤ → SiteColor), allFencesGood 1 0 ω₂ ∧
      foreverEmpty3 B3 R3 G3 (redBlueThenGreenCombine ω₂ fun _ ↦ false)
        (fun _ ↦ Equiv.refl _) (0, 0)) ∧
    ((growth3Measure (1 / 4) (1 / 4) (1 / 4)).real
        {u | eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)} ∈ Set.Ioo 0 1 ∧
     (growth3Measure (1 / 4) (1 / 4) (1 / 4)).real
        {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)} ∈ Set.Ioo 0 1) ∧
    (let q₁ : ℝ → ℝ := fun p ↦ p ^ (1 / 2 : ℝ)
     let q₂ : ℝ → ℝ := fun p ↦ p ^ (2 : ℕ)
     (∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < q₁ p ∧ 2 * p + q₁ p ≤ 1) ∧
     Filter.Tendsto (fun p ↦ p / q₁ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
     (∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ q₂ p ∧ 2 * p + q₂ p ≤ 1) ∧
     Filter.Tendsto (fun p ↦ q₂ p / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  let ωg : ℤ × ℤ → SiteColor3 := fun z ↦ if z = (1, 1) then .green else .empty
  have hg2 : stateAt3 B3 R3 G3 ωg (fun _ ↦ Equiv.refl _) (2 * 1) (0, 0) = .green :=
    stateAt3_green_of_box (m := 1) (fun _ ↦ Equiv.refl _)
      ⟨(1, 1), mem_rectBox_iff.mpr (by omega), rfl⟩
      (fun z _ ↦ by dsimp [ωg]; split_ifs <;> decide)
  obtain ⟨_, ⟨ω₂, hfg, _, hfe⟩⟩ := exists_threeColorFences_nonvacuity_witness
  have := isProbabilityMeasure_siteColor3Law
    (pb := (1 / 4 : ℝ)) (pr := 1 / 4) (pg := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have := isProbabilityMeasure_initConfig3Measure
    (pb := (1 / 4 : ℝ)) (pr := 1 / 4) (pg := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have := isProbabilityMeasure_growth3Measure
    (pb := (1 / 4 : ℝ)) (pr := 1 / 4) (pg := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let μ := growth3Measure (1 / 4 : ℝ) (1 / 4) (1 / 4)
  have hsingle : ∀ (z : ℤ × ℤ) (c : SiteColor3),
      μ.real {u | u.1 z = c} = (siteColor3Law (1 / 4) (1 / 4) (1 / 4) {c}).toReal :=
    fun z c ↦ by
      rw [show {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) | u.1 z = c} =
          {ω : ℤ × ℤ → SiteColor3 | ω z = c} ×ˢ Set.univ by ext; simp]
      dsimp only [μ]
      rw [measureReal_def, growth3Measure_def, Measure.prod_prod, measure_univ, mul_one,
        show {ω : ℤ × ℤ → SiteColor3 | ω z = c} = (fun ω ↦ ω z) ⁻¹' {c} from rfl,
        ← Measure.map_apply (measurable_pi_apply z) (measurableSet_singleton c),
        initConfig3Measure_def, Measure.infinitePi_map_eval]
  have hgreen_ge : (1 / 4 : ℝ) ≤ μ.real {u | eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)} := by
    have hev : {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) | u.1 (0, 0) = .green} ⊆
        {u | eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)} := fun u h ↦
      (eventuallyGreen3_def _ _ _ _ _ _).mpr ⟨0, by simpa using h⟩
    have h1 := measureReal_mono (μ := μ) hev
    rw [hsingle (0, 0) .green, siteColor3Law_green] at h1
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] using h1
  have hgreen_le : μ.real {u | eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)} ≤ 3 / 4 := by
    have hsub : {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
          eventuallyGreen3 B3 R3 G3 u.1 u.2 (0, 0)} ⊆
        {u | u.1 (0, 0) = .blue}ᶜ := fun u hg hb ↦
      not_eventuallyBlue3_and_eventuallyGreen3
        ⟨(eventuallyBlue3_def _ _ _ _ _ _).mpr ⟨0, by simpa using hb⟩, hg⟩
    have hm_b : MeasurableSet
        {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) | u.1 (0, 0) = .blue} := by
      rw [show {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) | u.1 (0, 0) = .blue} =
          Prod.fst ⁻¹' ((fun ω : ℤ × ℤ → SiteColor3 ↦ ω (0, 0)) ⁻¹' {.blue}) from rfl]
      exact ((measurableSet_singleton SiteColor3.blue).preimage
        (measurable_pi_apply (0, 0))).preimage measurable_fst
    have h1 := (measureReal_mono (μ := μ) hsub).trans_eq (probReal_compl_eq_one_sub hm_b)
    rw [hsingle (0, 0) .blue, siteColor3Law_blue,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
    linarith
  have hemp_ge : (1 / 4 : ℝ) ^ 5 ≤ μ.real {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)} := by
    let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
    let cfn : ℤ × ℤ → SiteColor3 := fun z ↦
      if z = (0, 0) then .empty
      else if z = (1, 0) ∨ z = (-1, 0) then .red else .blue
    let F : Set (ℤ × ℤ → SiteColor3) := (S : Set (ℤ × ℤ)).pi fun z ↦ {cfn z}
    have hF_sub : F ×ˢ Set.univ ⊆
        {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
          foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)} := by
      rintro ⟨ω, tie⟩ ⟨hF, _⟩
      rw [Set.mem_ofPred_eq, foreverEmpty3_def]
      intro t
      have hz := fun z hz ↦ Set.mem_singleton_iff.mp (hF z hz)
      have h0 : ω (0, 0) = .empty := by simpa [cfn] using hz (0, 0) (by simp [S])
      have h10 : ω (1, 0) = .red := by simpa [cfn] using hz (1, 0) (by simp [S])
      have hm10 : ω (-1, 0) = .red := by simpa [cfn] using hz (-1, 0) (by simp [S])
      have h01 : ω (0, 1) = .blue := by simpa [cfn] using hz (0, 1) (by simp [S])
      have h0m1 : ω (0, -1) = .blue := by simpa [cfn] using hz (0, -1) (by simp [S])
      have hfrz : ∀ (t : ℕ) (z : ℤ × ℤ) (c : SiteColor3), ω z = c → c ≠ .empty →
          stateAt3 B3 R3 G3 ω tie t z = c := fun t z c hzc hc ↦ by
        rw [stateAt3_mono_time (Nat.zero_le t) (by simpa [hzc] using hc), stateAt3_zero, hzc]
      induction t with
      | zero => simpa using h0
      | succ k ih =>
        rw [stateAt3_succ, growthTick3_eq_empty_iff]
        refine ⟨ih, fun b hb ↦ ?_, fun u hu ↦ ?_, fun g hg ↦ ?_⟩
        · rw [mem_B3_iff, unitE1_def] at hb
          rcases hb with rfl | rfl
          · rw [show ((0 : ℤ), (0 : ℤ)) + (1, 0) = (1, 0) from rfl,
              hfrz k _ _ h10 (by decide)]
            decide
          · rw [show ((0 : ℤ), (0 : ℤ)) + -(1, 0) = (-1, 0) from by decide,
              hfrz k _ _ hm10 (by decide)]
            decide
        · rw [mem_R3_iff, unitE2_def] at hu
          rcases hu with rfl | rfl
          · rw [show ((0 : ℤ), (0 : ℤ)) + (0, 1) = (0, 1) from rfl,
              hfrz k _ _ h01 (by decide)]
            decide
          · rw [show ((0 : ℤ), (0 : ℤ)) + -(0, 1) = (0, -1) from by decide,
              hfrz k _ _ h0m1 (by decide)]
            decide
        · rw [mem_G3_iff, unitE1_def, unitE2_def] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · rw [show ((0 : ℤ), (0 : ℤ)) + (1, 0) = (1, 0) from rfl,
              hfrz k _ _ h10 (by decide)]
            decide
          · rw [show ((0 : ℤ), (0 : ℤ)) + -(1, 0) = (-1, 0) from by decide,
              hfrz k _ _ hm10 (by decide)]
            decide
          · rw [show ((0 : ℤ), (0 : ℤ)) + (0, 1) = (0, 1) from rfl,
              hfrz k _ _ h01 (by decide)]
            decide
          · rw [show ((0 : ℤ), (0 : ℤ)) + -(0, 1) = (0, -1) from by decide,
              hfrz k _ _ h0m1 (by decide)]
            decide
    have hmono := measureReal_mono (μ := μ) hF_sub
    have hF_eval : μ.real (F ×ˢ Set.univ) = (1 / 4 : ℝ) ^ 5 := by
      dsimp only [μ, F]
      rw [measureReal_def, growth3Measure_def, Measure.prod_prod, measure_univ, mul_one,
        initConfig3Measure_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_prod]
      have hterm : ∀ z ∈ S,
          (siteColor3Law (1 / 4) (1 / 4) (1 / 4) {cfn z}).toReal = 1 / 4 := fun z _ ↦ by
        dsimp only [cfn]
        split_ifs
        · rw [siteColor3Law_empty, ENNReal.toReal_ofReal (by norm_num)]; norm_num
        · rw [siteColor3Law_red, ENNReal.toReal_ofReal (by norm_num)]
        · rw [siteColor3Law_blue, ENNReal.toReal_ofReal (by norm_num)]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, show S.card = 5 by decide]
    linarith
  have hemp_le : μ.real {u | foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)} ≤ 3 / 4 := by
    have hsub : {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
          foreverEmpty3 B3 R3 G3 u.1 u.2 (0, 0)} ⊆
        {u | u.1 (0, 0) = .green}ᶜ := fun u he hg ↦ by
      rw [Set.mem_ofPred_eq, foreverEmpty3_def] at he
      have := he 0
      rw [stateAt3_zero, hg] at this
      cases this
    have hm_g : MeasurableSet
        {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) | u.1 (0, 0) = .green} := by
      rw [show {u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) | u.1 (0, 0) = .green} =
          Prod.fst ⁻¹' ((fun ω : ℤ × ℤ → SiteColor3 ↦ ω (0, 0)) ⁻¹' {.green}) from rfl]
      exact ((measurableSet_singleton SiteColor3.green).preimage
        (measurable_pi_apply (0, 0))).preimage measurable_fst
    have h1 := (measureReal_mono (μ := μ) hsub).trans_eq (probReal_compl_eq_one_sub hm_g)
    rw [hsingle (0, 0) .green, siteColor3Law_green,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
    linarith
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have ht_half : Filter.Tendsto (fun p : ℝ ↦ p ^ (1 / 2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    ht_id.rpow_const_nhds_zero (by norm_num)
  have hev_p : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p := eventually_mem_nhdsWithin
  refine ⟨⟨ωg, hg2, (eventuallyGreen3_def _ _ _ _ _ _).mpr ⟨2, hg2⟩⟩, ⟨ω₂, hfg, hfe⟩,
    ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [hev_p, ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      ht_half.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hp hp4 hph
    exact ⟨Real.rpow_pos_of_pos hp _, by linarith⟩
  · refine ht_half.congr' ?_
    filter_upwards [hev_p] with p hp
    calc p ^ (1 / 2 : ℝ)
      _ = p ^ (1 - 1 / 2 : ℝ) := by norm_num
      _ = p ^ (1 : ℝ) / p ^ (1 / 2 : ℝ) := Real.rpow_sub hp _ _
      _ = p / p ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  · filter_upwards [hev_p, ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with
      p hp hp4
    refine ⟨sq_nonneg p, ?_⟩
    nlinarith
  · refine ht_id.congr' ?_
    filter_upwards [hev_p] with p hp
    simp [sq, mul_div_cancel_left₀ _ hp.ne']

end ThreeColorNonVacuity

end Papers.arxiv_2405_14723
