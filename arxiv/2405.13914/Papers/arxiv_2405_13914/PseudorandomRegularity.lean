module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.DeletionMethod

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pseudorandom Regularity Event, Counterexamples, and Superpolynomial Failure Bounds

This module formalizes the pseudorandom regularity event `\cR` (`IsRegularGraph`), the canonical
slow-growth scale `regularScale`, counterexamples for the two boundary discrepancies in the
compiled regularity statements, exact binomial marginal laws for external neighborhoods in
`G(Fin n, q)`, and the superpolynomial failure bound `ℙ(¬\cR) = n^{-ω(1)}` under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2405.13914».IsRegularGraph`, `Papers.«arxiv-2405.13914».isRegularGraph_def`,
  `Papers.«arxiv-2405.13914».card_maxTriangleMatchingVerts_le_of_isRegularGraph`
- `Papers.«arxiv-2405.13914».regularScale`, `Papers.«arxiv-2405.13914».regularScale_def`,
  `Papers.«arxiv-2405.13914».regularScale_spec`
- `Papers.«arxiv-2405.13914».regular_literal_diag_empty_counterexample`,
  `Papers.«arxiv-2405.13914».regular_fast_omega_empty_counterexample`
- `Papers.«arxiv-2405.13914».extNeighborProb`,
  `Papers.«arxiv-2405.13914».hasLaw_card_extNeighbors_binomialRandom`,
  `Papers.«arxiv-2405.13914».isSuperpolyDecay_not_isRegularGraph_of_slowGrowth`,
  `Papers.«arxiv-2405.13914».isSuperpolyDecay_not_isRegularGraph`,
  `Papers.«arxiv-2405.13914».whpBinomialRandom_isRegularGraph`,
  `Papers.«arxiv-2405.13914».whpBinomialRandom_isRegularGraph_witnessProb`

## Source correspondence

Corresponds to Section 3 (lines 491–519) and Appendix A (lines 2217–2277) of `arXiv:2405.13914v2`:
- Section 3 (`\label{omega0}`, Definition 3.2, `\label{regular}`): `regularScale`,
  `regularScale_spec`, `IsRegularGraph`, `card_maxTriangleMatchingVerts_le_of_isRegularGraph`,
  `isSuperpolyDecay_not_isRegularGraph`, `whpBinomialRandom_isRegularGraph`.
- Appendix A (`\label{lem:appendix}`): `hasLaw_card_extNeighbors_binomialRandom`,
  `isSuperpolyDecay_not_isRegularGraph_of_slowGrowth`.

## Formalization notes

1. In `arXiv:2405.13914v2`, Section 3 (Definition 3.2(ii), line 503) and Appendix A
   (Lemma A.1(ii), line 2227), `|N(x) ∩ N(y)| ≤ ω₀` is quantified over all `x, y ∈ V(G)` without
   `x ≠ y`. At `x = y`, this bounds `|N(x)| ≤ ω₀`, contradicting property (iii) at `T = {x}`
   (`|N({x})| ≥ n q / 2`); `IsRegularGraph` restricts codegrees to `x ≠ y`, and
   `regular_literal_diag_empty_counterexample` certifies emptiness of the unrestricted event.
2. In `arXiv:2405.13914v2`, Appendix A (Lemma A.1, lines 2221–2238), the slow-growth condition on
   `ω₀` is abbreviated to `ω₀ → ∞` and `q ≥ ω₀³ n⁻¹ log n`. For `q(n) = n^{-4/5}` and
   `ω₀(n) = (2 / 5) log n`, these conditions (and `n² q³ ≤ e^{-ω₀}`) hold while `|T| = ⌊ω₀ / q⌋₊`
   exceeds `n e^{-q|T|/2}`, contradicting `|N(T)| ≤ n - |T|` in (iv)
   (`regular_fast_omega_empty_counterexample`); `isSuperpolyDecay_not_isRegularGraph_of_slowGrowth`
   includes `ω₀(n) ≤ (1 / 4) log (n q / log n)`, discharged on `regularScale` by
   `regularScale_spec`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Pseudorandom regularity event and canonical slow-growth scale -/

/-- Pseudorandom regularity event `\cR` on `SimpleGraph (Fin n)` with edge-probability parameter
`q` and growth scale `ω₀`. -/
def IsRegularGraph (n : ℕ) (q : unitInterval) (ω₀ : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  (cliqueNum 3 G : ℝ) ≤ (n : ℝ) ^ 3 * (q : ℝ) ^ 3 ∧
  (∀ x : Fin n, ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ) ≤ ω₀ * Real.log (n : ℝ)) ∧
  (∀ x y : Fin n, x ≠ y → ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) ≤ ω₀) ∧
  (∀ T : Finset (Fin n), (#T : ℝ) ≤ 1 / (q : ℝ) →
    (n : ℝ) * (q : ℝ) * (#T : ℝ) / 2 ≤ (#(extNeighbors G T) : ℝ) ∧
      (#(extNeighbors G T) : ℝ) ≤ 3 * (n : ℝ) * (q : ℝ) * (#T : ℝ) / 2) ∧
  (∀ T : Finset (Fin n), 1 ≤ (q : ℝ) * (#T : ℝ) → (q : ℝ) * (#T : ℝ) ≤ ω₀ →
    (1 - Real.exp (-(q : ℝ) * (#T : ℝ) / 2)) * (n : ℝ) ≤ (#(extNeighbors G T) : ℝ))

/-- Unfolding theorem for `IsRegularGraph`. -/
theorem isRegularGraph_def (n : ℕ) (q : unitInterval) (ω₀ : ℝ) (G : SimpleGraph (Fin n)) :
    IsRegularGraph n q ω₀ G ↔
      (cliqueNum 3 G : ℝ) ≤ (n : ℝ) ^ 3 * (q : ℝ) ^ 3 ∧
      (∀ x : Fin n, ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ) ≤ ω₀ * Real.log (n : ℝ)) ∧
      (∀ x y : Fin n, x ≠ y → ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) ≤ ω₀) ∧
      (∀ T : Finset (Fin n), (#T : ℝ) ≤ 1 / (q : ℝ) →
        (n : ℝ) * (q : ℝ) * (#T : ℝ) / 2 ≤ (#(extNeighbors G T) : ℝ) ∧
          (#(extNeighbors G T) : ℝ) ≤ 3 * (n : ℝ) * (q : ℝ) * (#T : ℝ) / 2) ∧
      (∀ T : Finset (Fin n), 1 ≤ (q : ℝ) * (#T : ℝ) → (q : ℝ) * (#T : ℝ) ≤ ω₀ →
        (1 - Real.exp (-(q : ℝ) * (#T : ℝ) / 2)) * (n : ℝ) ≤ (#(extNeighbors G T) : ℝ)) := by
  unfold IsRegularGraph; rfl

/-- On any graph satisfying `IsRegularGraph n q ω₀ G`, `#(maxTriangleMatchingVerts G) ≤ 3 n³ q³`. -/
theorem card_maxTriangleMatchingVerts_le_of_isRegularGraph {n : ℕ} {q : unitInterval} {ω₀ : ℝ}
    {G : SimpleGraph (Fin n)} (hG : IsRegularGraph n q ω₀ G) :
    (#(maxTriangleMatchingVerts G) : ℝ) ≤ 3 * (n : ℝ) ^ 3 * (q : ℝ) ^ 3 := by
  classical
  rw [isRegularGraph_def] at hG
  obtain ⟨M, hM, hcard, _⟩ := exists_isTriangleMatching_biUnion_eq_maxTriangleMatchingVerts G
  have hle : (maxTriangleMatchingSize G : ℝ) ≤ (cliqueNum 3 G : ℝ) := by
    exact_mod_cast (by
      rw [← hcard, cliqueNum_def]
      exact Finset.card_le_card fun t ht ↦ G.mem_cliqueFinset_iff.mpr (hM.2 t ht))
  rw [card_maxTriangleMatchingVerts, Nat.cast_mul, Nat.cast_ofNat]
  linarith [hG.1]

/-- Canonical slow-growth scale `ω₀(n)` for `G(Fin n, q n)` in `n⁻¹ log n ≪ q ≪ n^{-2/3}`. -/
noncomputable def regularScale (q : ℕ → unitInterval) (n : ℕ) : ℝ :=
  min ((1 / 4 : ℝ) * Real.log ((n : ℝ) * (q n : ℝ) / Real.log (n : ℝ)))
    ((1 / 2 : ℝ) * Real.log (1 / ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3)))

/-- Unfolding theorem for `regularScale`. -/
theorem regularScale_def (q : ℕ → unitInterval) (n : ℕ) :
    regularScale q n =
      min ((1 / 4 : ℝ) * Real.log ((n : ℝ) * (q n : ℝ) / Real.log (n : ℝ)))
        ((1 / 2 : ℝ) * Real.log (1 / ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3))) := by
  unfold regularScale; rfl

private lemma eventually_mul_div_log_ge {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) * (q n : ℝ) / Real.log (n : ℝ) := by
  let B : ℝ := max C 1
  have hB : 0 < B := lt_max_of_lt_right zero_lt_one
  filter_upwards [hlo.bound (one_div_pos.mpr hB), eventually_ge_atTop 3] with n hb hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (q n).2.1] at hb
  have hmul : B * Real.log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B * (n : ℝ))
    have h2 : B * (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) = B * Real.log (n : ℝ) := by
      field_simp [hn_pos.ne']
    have h3 : B * (n : ℝ) * (1 / B * (q n : ℝ)) = (n : ℝ) * (q n : ℝ) := by field_simp [hB.ne']
    linarith
  exact (le_max_left C 1).trans ((le_div_iff₀ hlog_pos).mpr hmul)

private lemma tendsto_sq_mul_cube_zero {q : ℕ → unitInterval}
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (q n : ℝ) ^ 3) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ ((q n : ℝ) / (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3) atTop (𝓝 0) := by
    simpa using hhi.tendsto_div_nhds_zero.pow 3
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(2 / 3 : ℝ))) 3, ← Real.rpow_mul hn_pos.le,
    show -(2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg hn_pos.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_inv_eq_mul, mul_comm]

/-- Asymptotic properties of `regularScale q` throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}`. -/
theorem regularScale_spec {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    Tendsto (regularScale q) atTop atTop ∧
    (∀ᶠ n : ℕ in atTop, (regularScale q n) ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 ≤ Real.exp (-regularScale q n)) ∧
    (∀ᶠ n : ℕ in atTop,
      regularScale q n ≤ (1 / 4 : ℝ) * Real.log ((n : ℝ) * (q n : ℝ) / Real.log (n : ℝ))) := by
  have ht1 : Tendsto (fun n : ℕ ↦
      (1 / 4 : ℝ) * Real.log ((n : ℝ) * (q n : ℝ) / Real.log (n : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_atTop.mpr (eventually_mul_div_log_ge hlo))).const_mul_atTop (by positivity)
  have ht2 : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * Real.log (1 / ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3))) atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [(tendsto_sq_mul_cube_zero hhi).eventually
        (gt_mem_nhds (Real.exp_pos (-(2 * M)))),
      eventually_mul_div_log_ge hlo 1, eventually_ge_atTop 3] with n hlt hR1 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnq_pos : 0 < (n : ℝ) * (q n : ℝ) := by linarith [(le_div_iff₀ hlog_pos).mp hR1]
    have hq_pos : 0 < (q n : ℝ) := pos_of_mul_pos_right hnq_pos hn_pos.le
    have hprod_pos : 0 < (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 := by positivity
    have hinv : Real.exp (2 * M) ≤ 1 / ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3) := by
      rw [le_div_iff₀ hprod_pos]
      have hm := mul_le_mul_of_nonneg_left hlt.le (Real.exp_pos (2 * M)).le
      rw [← Real.exp_add] at hm; simpa using hm
    have hlog := Real.log_le_log (Real.exp_pos (2 * M)) hinv
    rw [Real.log_exp] at hlog; linarith
  have hscale_top : Tendsto (regularScale q) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ ((tendsto_atTop.mp ht1 b).and (tendsto_atTop.mp ht2 b)).mono
      fun n ⟨h1, h2⟩ ↦ by rw [regularScale_def]; exact le_min h1 h2
  refine ⟨hscale_top, ?_, ?_,
    Eventually.of_forall fun n ↦ by rw [regularScale_def]; exact min_le_left _ _⟩
  · filter_upwards [tendsto_atTop.mp hscale_top 0, eventually_mul_div_log_ge hlo 1,
      eventually_ge_atTop 3] with n hω0 hR1 hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set R : ℝ := (n : ℝ) * (q n : ℝ) / Real.log (n : ℝ)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    set u : ℝ := Real.log R
    have hω_le : regularScale q n ≤ (1 / 4 : ℝ) * u := by
      rw [regularScale_def]; exact min_le_left _ _
    have hu0 : 0 ≤ u := by linarith
    have h2 := Real.pow_div_factorial_le_exp u hu0 3
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial], Real.exp_log hR_pos] at h2
    exact (le_div_iff₀ hlog_pos).mp ((pow_le_pow_left₀ hω0 hω_le 3).trans
      (le_trans (by have : 0 ≤ u ^ 3 := pow_nonneg hu0 3; linarith) h2))
  · filter_upwards [tendsto_atTop.mp hscale_top 0, eventually_mul_div_log_ge hlo 1,
      eventually_ge_atTop 3] with n hω0 hR1 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnq_pos : 0 < (n : ℝ) * (q n : ℝ) := by linarith [(le_div_iff₀ hlog_pos).mp hR1]
    have hq_pos : 0 < (q n : ℝ) := pos_of_mul_pos_right hnq_pos hn_pos.le
    set A : ℝ := (n : ℝ) ^ 2 * (q n : ℝ) ^ 3
    have hA_pos : 0 < A := by positivity
    have hω_le : regularScale q n ≤ (1 / 2 : ℝ) * Real.log (1 / A) := by
      rw [regularScale_def]; exact min_le_right _ _
    have hneg : Real.log A ≤ -regularScale q n := by
      have hinv : Real.log (1 / A) = -Real.log A := by rw [one_div, Real.log_inv]
      linarith
    exact (Real.exp_log hA_pos).symm.trans_le (Real.exp_le_exp.mpr hneg)

/-! ### 2. Counterexamples for boundary discrepancies in the source statements -/

private lemma log_two_gt : (43 / 64 : ℝ) < Real.log 2 := by
  have h1 : (63 / 64 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
  have h3 := pow_le_pow_left₀ (by norm_num) h1 43
  rw [← Real.exp_nat_mul, show ((43 : ℕ) : ℝ) * -(1 / 64 : ℝ) = -(43 / 64 : ℝ) by norm_num] at h3
  have h4 : (1 / 2 : ℝ) < Real.exp (-(43 / 64 : ℝ)) :=
    lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < (63 / 64 : ℝ) ^ 43) h3
  have h5 : Real.exp (43 / 64 : ℝ) < 2 := by
    have hm := mul_lt_mul_of_pos_right h4 (by positivity : 0 < 2 * Real.exp (43 / 64 : ℝ))
    rw [← mul_assoc, mul_comm _ (2 : ℝ), ← mul_assoc] at hm
    have hexp : Real.exp (-(43 / 64 : ℝ)) * Real.exp (43 / 64 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  simpa using Real.log_lt_log (Real.exp_pos _) h5

private lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
  push_cast; linarith [log_two_gt]

/-- **Counterexample to omitting `x ≠ y` in the codegree condition**:
requiring `|N(x) ∩ N(y)| ≤ ω₀` for all `x, y ∈ Fin n` (including `x = y`) makes the regularity
event empty whenever `8 ≤ n`, `1 ≤ ω₀`, and `ω₀³ log n ≤ n q`, and in particular eventually on
`(witnessProb, regularScale witnessProb)`. -/
theorem regular_literal_diag_empty_counterexample :
    (∀ (n : ℕ), 8 ≤ n → ∀ (q : unitInterval) (ω₀ : ℝ),
      1 ≤ ω₀ → ω₀ ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (q : ℝ) →
      {G : SimpleGraph (Fin n) | IsRegularGraph n q ω₀ G ∧
        ∀ x y : Fin n, ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) ≤ ω₀} = ∅) ∧
    (∀ᶠ n : ℕ in atTop,
      (G(Fin n, witnessProb n)).real {G : SimpleGraph (Fin n) | ¬ (
        IsRegularGraph n (witnessProb n) (regularScale witnessProb n) G ∧
        ∀ x y : Fin n, ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) ≤
          regularScale witnessProb n)} = 1) := by
  have hnot : ∀ {n : ℕ}, 8 ≤ n → ∀ {q : unitInterval} {ω₀ : ℝ},
      1 ≤ ω₀ → ω₀ ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (q : ℝ) →
      ∀ G : SimpleGraph (Fin n), ¬ (IsRegularGraph n q ω₀ G ∧
        ∀ x y : Fin n, ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) ≤ ω₀) := by
    intro n hn q ω₀ hω1 hω3 G ⟨hG, h2⟩
    rw [isRegularGraph_def] at hG
    let x₀ : Fin n := ⟨0, by omega⟩
    have hlog2 : 2 < Real.log (n : ℝ) :=
      lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by positivity) (by exact_mod_cast hn))
    have hω_le : ω₀ ≤ ω₀ ^ 3 := by simpa using pow_le_pow_right₀ hω1 (by decide : 1 ≤ 3)
    have hnq_gt : 2 * ω₀ < (n : ℝ) * (q : ℝ) := by nlinarith
    have hq_pos : 0 < (q : ℝ) := pos_of_mul_pos_right (by linarith) (by positivity : (0 : ℝ) ≤ n)
    have hcard_one : ((#({x₀} : Finset (Fin n)) : ℕ) : ℝ) ≤ 1 / (q : ℝ) := by
      rw [Finset.card_singleton, Nat.cast_one, le_div_iff₀ hq_pos, one_mul]; exact q.2.2
    have hexp_lo := (hG.2.2.2.1 {x₀} hcard_one).1
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at hexp_lo
    have hdiag := h2 x₀ x₀
    rw [Set.inter_self] at hdiag
    have hncard_eq : #(extNeighbors G {x₀}) = (G.neighborSet x₀).ncard := by
      rw [card_extNeighbors G {x₀}]; congr 1; ext v
      simp only [Finset.coe_singleton, mem_extNeighborSet, Set.mem_singleton_iff, mem_neighborSet]
      exact ⟨fun ⟨_, u, hu, hadj⟩ ↦ hu ▸ hadj,
        fun hv ↦ ⟨fun h ↦ G.loopless.irrefl x₀ (h ▸ hv), x₀, rfl, hv⟩⟩
    rw [← hncard_eq] at hdiag; linarith
  refine ⟨fun n hn q ω₀ hω1 hω3 ↦ Set.eq_empty_iff_forall_notMem.mpr (hnot hn hω1 hω3), ?_⟩
  obtain ⟨hscale_top, hcube, _, _⟩ :=
    regularScale_spec inv_mul_log_isLittleO_witnessProb witnessProb_isLittleO_rpow_neg_two_thirds
  filter_upwards [eventually_ge_atTop 8, tendsto_atTop.mp hscale_top 1, hcube] with n hn hω1 hω3
  have huniv : {G : SimpleGraph (Fin n) | ¬ (
      IsRegularGraph n (witnessProb n) (regularScale witnessProb n) G ∧
      ∀ x y : Fin n, ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) ≤
        regularScale witnessProb n)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr (hnot hn hω1 hω3)
  rw [huniv, probReal_univ]

/-- **Counterexample to omitting the slow-growth upper bound on `ω₀`**:
on `q = witnessProb` (`q(n) = n^{-4/5}`), `ω₀(n) = (2 / 5) log n` satisfies `ω₀ → ∞`,
`ω₀³ log n ≤ n q`, and `n² q³ ≤ exp (-ω₀)` eventually, yet `{G | IsRegularGraph n (q n) (ω₀ n) G}`
is eventually `∅` (`ℙ(¬IsRegularGraph) = 1`). -/
theorem regular_fast_omega_empty_counterexample :
    let ω₀ : ℕ → ℝ := fun n ↦ (2 / 5 : ℝ) * Real.log (n : ℝ)
    Tendsto ω₀ atTop atTop ∧
    (∀ᶠ n : ℕ in atTop, (ω₀ n) ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (witnessProb n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * (witnessProb n : ℝ) ^ 3 ≤ Real.exp (-ω₀ n)) ∧
    (∀ᶠ n : ℕ in atTop,
      {G : SimpleGraph (Fin n) | IsRegularGraph n (witnessProb n) (ω₀ n) G} = ∅ ∧
        (G(Fin n, witnessProb n)).real
          {G : SimpleGraph (Fin n) | ¬ IsRegularGraph n (witnessProb n) (ω₀ n) G} = 1) := by
  intro ω₀
  have hω_top : Tendsto ω₀ atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have hlog_o20 :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hlog_o5 :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hcube : ∀ᶠ n : ℕ in atTop,
      (ω₀ n) ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (witnessProb n : ℝ) := by
    filter_upwards [hlog_o20.eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop 2] with n hlt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow4 : (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
      (pow_le_pow_left₀ hlog_pos.le
        ((div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlt.le) 4).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num)
    have hnq : (n : ℝ) * (witnessProb n : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) := by
      have hq_eq : (witnessProb n : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
        coe_powerLawProb (by norm_num) (by omega)
      rw [hq_eq]
      calc
        (n : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hω_eq : (ω₀ n) ^ 3 * Real.log (n : ℝ) = (8 / 125 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      dsimp [ω₀]; ring
    linarith [pow_pos hlog_pos 4]
  have hexp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * (witnessProb n : ℝ) ^ 3 ≤ Real.exp (-ω₀ n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq_eq : (witnessProb n : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
      coe_powerLawProb (by norm_num) hn
    rw [hq_eq]
    have h1 : (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(4 / 5 : ℝ))) ^ 3 = (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
    have h2 : Real.exp (-ω₀ n) = (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp [ω₀]; ring
    linarith
  refine ⟨hω_top, hcube, hexp, ?_⟩
  filter_upwards [tendsto_atTop.mp hω_top 4, hlog_o5.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 2] with n hω4 hlt5 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_eq : (witnessProb n : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
    coe_powerLawProb (by norm_num) (by omega)
  have hq_pos : 0 < (witnessProb n : ℝ) := by rw [hq_eq]; exact Real.rpow_pos_of_pos hn_pos _
  have hdiv_eq : ω₀ n / (witnessProb n : ℝ) = ω₀ n * (n : ℝ) ^ (4 / 5 : ℝ) := by
    rw [hq_eq, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]; congr 2; norm_num
  set t : ℕ := ⌊ω₀ n / (witnessProb n : ℝ)⌋₊
  have ht_le_div : (t : ℝ) ≤ ω₀ n / (witnessProb n : ℝ) := Nat.floor_le (by positivity)
  have hdiv_lt_add : ω₀ n / (witnessProb n : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog_lt : Real.log (n : ℝ) < (n : ℝ) ^ (1 / 5 : ℝ) :=
    (div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hlt5
  have hdiv_lt_n : ω₀ n / (witnessProb n : ℝ) < (n : ℝ) := by
    rw [hdiv_eq]
    calc
      ω₀ n * (n : ℝ) ^ (4 / 5 : ℝ)
        = (2 / 5 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by dsimp [ω₀]
      _ < (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by gcongr
      _ = (2 / 5 : ℝ) * (n : ℝ) := by rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
      _ < (n : ℝ) := by linarith
  obtain ⟨T, -, hT_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using (by exact_mod_cast (ht_le_div.trans_lt hdiv_lt_n).le : t ≤ n))
  have hqt_hi : (witnessProb n : ℝ) * (#T : ℝ) ≤ ω₀ n := by
    rw [hT_card, mul_comm]; exact (le_div_iff₀ hq_pos).mp ht_le_div
  have hqt_gt_sub : ω₀ n - 1 < (witnessProb n : ℝ) * (#T : ℝ) := by
    rw [hT_card]
    have hm := mul_lt_mul_of_pos_left hdiv_lt_add hq_pos
    rw [mul_div_cancel₀ _ hq_pos.ne'] at hm; linarith [(witnessProb n).2.2]
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)))
      (by positivity : 0 ≤ 2 * Real.exp (1 / 2 : ℝ))
    rw [← mul_assoc, mul_comm _ (2 : ℝ), ← mul_assoc] at hm
    have hexp0 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hrhs_le : Real.exp (-(witnessProb n : ℝ) * (#T : ℝ) / 2) * (n : ℝ) ≤
      2 * (n : ℝ) ^ (4 / 5 : ℝ) := by
    have hexp_le : Real.exp (-(witnessProb n : ℝ) * (#T : ℝ) / 2) ≤
        Real.exp (1 / 2 : ℝ) * Real.exp (-ω₀ n / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hω_pow : Real.exp (-ω₀ n / 2) * (n : ℝ) = (n : ℝ) ^ (4 / 5 : ℝ) := by
      have he1 : Real.exp (-ω₀ n / 2) = (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp [ω₀]; ring
      rw [he1]
      calc
        (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ)
          = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_right hexp_le hn_pos.le).trans
      (by rw [mul_assoc, hω_pow]; exact mul_le_mul_of_nonneg_right hexp_half_le (by positivity))
  have ht_gt : 2 * (n : ℝ) ^ (4 / 5 : ℝ) < (t : ℝ) := by
    have h1_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h4_rpow : 4 * (n : ℝ) ^ (4 / 5 : ℝ) ≤ ω₀ n / (witnessProb n : ℝ) := by
      rw [hdiv_eq]; exact mul_le_mul_of_nonneg_right hω4 (by positivity)
    linarith
  have hnot : ∀ G : SimpleGraph (Fin n), ¬ IsRegularGraph n (witnessProb n) (ω₀ n) G := by
    intro G hG; rw [isRegularGraph_def] at hG
    have h4 := hG.2.2.2.2 T (by linarith) hqt_hi
    have hcard_le : #T + #(extNeighbors G T) ≤ n := by
      have hu := Finset.card_union_of_disjoint (disjoint_extNeighbors G T)
      have hle : #(T ∪ extNeighbors G T) ≤ n := by
        simpa using Finset.card_le_univ (T ∪ extNeighbors G T)
      omega
    have hcast : (#T : ℝ) + (#(extNeighbors G T) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_le
    rw [hT_card] at hcast; linarith
  have huniv : {G : SimpleGraph (Fin n) | ¬ IsRegularGraph n (witnessProb n) (ω₀ n) G} =
      Set.univ := Set.eq_univ_iff_forall.mpr hnot
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr hnot, ?_⟩
  rw [huniv, probReal_univ]

/-! ### 3. Exact binomial laws for external neighborhoods and MGF tail helper -/

/-- Probability `1 - (1 - q)^t` that an external vertex sends at least one edge into a
`t`-subset. -/
noncomputable def extNeighborProb (q : unitInterval) (t : ℕ) : unitInterval :=
  σ ⟨(1 - (q : ℝ)) ^ t, pow_nonneg (sub_nonneg.mpr q.2.2) t,
    pow_le_one₀ (sub_nonneg.mpr q.2.2) (by linarith [q.2.1])⟩

@[simp, grind =]
theorem coe_extNeighborProb (q : unitInterval) (t : ℕ) :
    (extNeighborProb q t : ℝ) = 1 - (1 - (q : ℝ)) ^ t := by
  unfold extNeighborProb; rfl

private def bipGraph {n : ℕ} (A B : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma ncard_edgeSet_bipGraph {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (bipGraph A B).edgeSet.ncard = #A * #B := by
  let f : A × B → Sym2 (Fin n) := fun p ↦ s(p.1.1, p.2.1)
  have hinj : Function.Injective f := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hAB ha₁ hb₂)
  have himg : (bipGraph A B).edgeSet = Set.range f := by
    ext e; induction e using Sym2.ind with | _ u v
    simp only [mem_edgeSet, bipGraph, Set.mem_range, Prod.exists, Subtype.exists, f]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨a, ha, b, hb, heq⟩ ↦ ?_⟩
    · rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨u, hu, v, hv, rfl⟩
      · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
    · have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, Or.inl ⟨ha, hb⟩⟩
      · exact ⟨hab.symm, Or.inr ⟨ha, hb⟩⟩
  rw [himg, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]

private lemma disjoint_extNeighbors_iff_bipGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    {T B : Finset (Fin n)} (hTB : Disjoint T B) :
    Disjoint (extNeighbors G T) B ↔ Disjoint (bipGraph T B).edgeSet G.edgeSet := by
  rw [Finset.disjoint_left, Set.disjoint_left]
  refine ⟨fun h e heB heG ↦ ?_, fun h v hvN hvB ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v
    rw [mem_edgeSet] at heB heG
    rcases heB.2 with ⟨huT, hvB⟩ | ⟨hvT, huB⟩
    · exact h (mem_extNeighbors.mpr ⟨Finset.disjoint_right.mp hTB hvB, u, huT, heG⟩) hvB
    · exact h (mem_extNeighbors.mpr ⟨Finset.disjoint_right.mp hTB huB, v, hvT, heG.symm⟩) huB
  · obtain ⟨_, u, huT, hadj⟩ := mem_extNeighbors.mp hvN
    exact h (show s(u, v) ∈ (bipGraph T B).edgeSet by
      rw [mem_edgeSet]; exact ⟨G.ne_of_adj hadj, Or.inl ⟨huT, hvB⟩⟩) (by rwa [mem_edgeSet])

private lemma measureReal_subset_extNeighbors_disjoint {n : ℕ} (T : Finset (Fin n))
    (q : unitInterval) {A : Finset (Fin n)} (hTA : Disjoint T A) :
    ∀ {B : Finset (Fin n)}, Disjoint T B → Disjoint A B →
      (G(Fin n, q)).real
        {G : SimpleGraph (Fin n) | A ⊆ extNeighbors G T ∧ Disjoint (extNeighbors G T) B} =
        (extNeighborProb q #T : ℝ) ^ #A * ((1 - (q : ℝ)) ^ #T) ^ #B := by
  induction A using Finset.induction_on with
  | empty =>
    intro B hTB _
    have heq : {G : SimpleGraph (Fin n) |
        ∅ ⊆ extNeighbors G T ∧ Disjoint (extNeighbors G T) B} =
        {G : SimpleGraph (Fin n) | ⊥ ≤ G ∧ Disjoint (bipGraph T B).edgeSet G.edgeSet} := by
      ext G; simp [disjoint_extNeighbors_iff_bipGraph hTB]
    rw [heq, binomialRandom_real_le_inter_disjoint q (Set.toFinite _) (Set.toFinite _) (by simp)]
    simp [ncard_edgeSet_bipGraph hTB, pow_mul]
  | insert a s ha ih =>
    intro B hTB hAB
    have haT : a ∉ T := Finset.disjoint_right.mp hTA (Finset.mem_insert_self a s)
    have hsT : Disjoint T s := hTA.mono_right (Finset.subset_insert a s)
    have haB : a ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self a s)
    have hsB : Disjoint s B := hAB.mono_left (Finset.subset_insert a s)
    have hTB' : Disjoint T (insert a B) := Finset.disjoint_insert_right.mpr ⟨haT, hTB⟩
    have hsB' : Disjoint s (insert a B) := Finset.disjoint_insert_right.mpr ⟨ha, hsB⟩
    let E₁ : Set (SimpleGraph (Fin n)) :=
      {G | insert a s ⊆ extNeighbors G T ∧ Disjoint (extNeighbors G T) B}
    let E₂ : Set (SimpleGraph (Fin n)) :=
      {G | s ⊆ extNeighbors G T ∧ Disjoint (extNeighbors G T) (insert a B)}
    have hunion : E₁ ∪ E₂ =
        {G : SimpleGraph (Fin n) | s ⊆ extNeighbors G T ∧ Disjoint (extNeighbors G T) B} := by
      ext G; simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, Finset.insert_subset_iff,
        Finset.disjoint_insert_right]
      by_cases haG : a ∈ extNeighbors G T <;> tauto
    have hdisjE : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      (Finset.disjoint_insert_right.mp h₂.2).1 (h₁.1 (Finset.mem_insert_self a s))
    have hadd := measureReal_union hdisjE (Set.toFinite E₂).measurableSet (μ := G(Fin n, q))
    rw [hunion, ih hsT hTB hsB, ih hsT hTB' hsB', Finset.card_insert_of_notMem haB] at hadd
    change (G(Fin n, q)).real E₁ = _
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    have hring : (extNeighborProb q #T : ℝ) ^ #s * (extNeighborProb q #T : ℝ) *
        ((1 - (q : ℝ)) ^ #T) ^ #B =
        (extNeighborProb q #T : ℝ) ^ #s * ((1 - (q : ℝ)) ^ #T) ^ #B -
          (extNeighborProb q #T : ℝ) ^ #s * ((1 - (q : ℝ)) ^ #T) ^ (#B + 1) := by
      nth_rw 2 [coe_extNeighborProb]
      rw [pow_succ]; ring
    linarith

private lemma measureReal_extNeighbors_eq {n : ℕ} (T A : Finset (Fin n)) (q : unitInterval)
    (hA : A ⊆ Finset.univ \ T) :
    (G(Fin n, q)).real {G : SimpleGraph (Fin n) | extNeighbors G T = A} =
      (extNeighborProb q #T : ℝ) ^ #A *
        (1 - (extNeighborProb q #T : ℝ)) ^ (n - #T - #A) := by
  let U : Finset (Fin n) := Finset.univ \ T
  have hTA : Disjoint T A :=
    Finset.disjoint_left.mpr fun x hxT hxA ↦ (Finset.mem_sdiff.mp (hA hxA)).2 hxT
  have hTB : Disjoint T (U \ A) :=
    Finset.disjoint_left.mpr fun x hxT hxB ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxB).1).2 hxT
  have heq : {G : SimpleGraph (Fin n) | extNeighbors G T = A} =
      {G : SimpleGraph (Fin n) | A ⊆ extNeighbors G T ∧ Disjoint (extNeighbors G T) (U \ A)} := by
    ext G; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨Finset.Subset.rfl, disjoint_sdiff_self_right⟩
    · rintro ⟨hsub, hdisj⟩
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) hsub
      have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (mem_extNeighbors.mp hx).1⟩
      by_contra hxA
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mpr ⟨hxU, hxA⟩)
  rw [heq, measureReal_subset_extNeighbors_disjoint T q hTA hTB disjoint_sdiff_self_right,
    Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Finset.card_fin, coe_extNeighborProb]
  ring_nf

/-- **Exact binomial marginal law of `#(extNeighbors G T)`** under `G(Fin n, q)`. -/
theorem hasLaw_card_extNeighbors_binomialRandom {n : ℕ} (T : Finset (Fin n)) (q : unitInterval) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ #(extNeighbors G T))
      Bin(n - #T, extNeighborProb q #T) G(Fin n, q) := by
  refine ⟨(measurable_of_fintype_simpleGraph _).aemeasurable,
    Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply (measurable_of_fintype_simpleGraph _) (measurableSet_singleton k),
    binomial_real_singleton]
  let U : Finset (Fin n) := Finset.univ \ T
  have hU : #U = n - #T := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_fin]
  have hpre : (fun G : SimpleGraph (Fin n) ↦ #(extNeighbors G T)) ⁻¹' {k} =
      ⋃ A ∈ U.powersetCard k, {G : SimpleGraph (Fin n) | extNeighbors G T = A} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Set.mem_ofPred_eq]
    exact ⟨fun hk ↦ ⟨extNeighbors G T, ⟨fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, (mem_extNeighbors.mp hx).1⟩, hk⟩, rfl⟩,
      fun ⟨A, ⟨_, hAc⟩, hGA⟩ ↦ by rw [hGA, hAc]⟩
  have hdisj : Set.PairwiseDisjoint (↑(U.powersetCard k) : Set (Finset (Fin n)))
      (fun A ↦ {G : SimpleGraph (Fin n) | extNeighbors G T = A}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpre, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ A ∈ U.powersetCard k,
      (G(Fin n, q)).real {G : SimpleGraph (Fin n) | extNeighbors G T = A} =
        (extNeighborProb q #T : ℝ) ^ k * (1 - (extNeighborProb q #T : ℝ)) ^ (n - #T - k) := by
    intro A hA; obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.mp hA
    rw [measureReal_extNeighbors_eq T A q hAU, hAc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hU]
  ring

private lemma hasLaw_sub_card_extNeighbors_binomialRandom {n : ℕ} (T : Finset (Fin n))
    (q : unitInterval) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (n - #T) - #(extNeighbors G T))
      Bin(n - #T, σ (extNeighborProb q #T)) G(Fin n, q) := by
  refine ⟨(measurable_of_fintype_simpleGraph _).aemeasurable,
    Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply (measurable_of_fintype_simpleGraph _) (measurableSet_singleton k),
    binomial_real_singleton]
  have hcard_le : ∀ G : SimpleGraph (Fin n), #(extNeighbors G T) ≤ n - #T := fun G ↦ by
    have hc := Finset.card_le_card (s := extNeighbors G T) (t := Finset.univ \ T) fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (mem_extNeighbors.mp hx).1⟩
    rwa [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_fin] at hc
  by_cases hk : k ≤ n - #T
  · have hpre : (fun G : SimpleGraph (Fin n) ↦ (n - #T) - #(extNeighbors G T)) ⁻¹' {k} =
        (fun G : SimpleGraph (Fin n) ↦ #(extNeighbors G T)) ⁻¹' {n - #T - k} := by
      ext G; simp only [Set.mem_preimage, Set.mem_singleton_iff]; have := hcard_le G; omega
    have hlaw := hasLaw_card_extNeighbors_binomialRandom T q
    rw [hpre, ← map_measureReal_apply (measurable_of_fintype_simpleGraph _)
      (measurableSet_singleton _), hlaw.map_eq, binomial_real_singleton, Nat.choose_symm hk,
      show n - #T - (n - #T - k) = k by omega, coe_symm_eq]
    ring
  · push Not at hk
    have hemp : (fun G : SimpleGraph (Fin n) ↦ (n - #T) - #(extNeighbors G T)) ⁻¹' {k} = ∅ := by
      ext G; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have := hcard_le G; omega
    rw [hemp, measureReal_empty, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, zero_mul]

private lemma measureReal_ge_le_exp_mgf_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℕ} {M : ℕ} {p : unitInterval} (hX : HasLaw X Bin(M, p) P) {s L : ℝ} (hs : 0 ≤ s) :
    P.real {ω | L ≤ (X ω : ℝ)} ≤
      Real.exp (-s * L + ((p : ℝ) * (M : ℝ)) * (Real.exp s - 1)) := by
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ)) (Measure.map Nat.cast Bin(M, p)) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) (Measure.map Nat.cast Bin(M, p)) Bin(M, p)).fun_comp hX
  calc
    P.real {ω | L ≤ (X ω : ℝ)}
      ≤ Real.exp (-s * L) * mgf (fun ω ↦ (X ω : ℝ)) P s :=
        measure_ge_le_exp_mul_mgf L hs (integrable_exp_mul_of_hasLaw_map_cast_binomial hcast s)
    _ ≤ Real.exp (-s * L) * Real.exp (((p : ℝ) * (M : ℝ)) * (Real.exp s - 1)) := by
        gcongr; exact mgf_le_exp_of_hasLaw_map_cast_binomial hcast s
    _ = Real.exp (-s * L + ((p : ℝ) * (M : ℝ)) * (Real.exp s - 1)) := (Real.exp_add _ _).symm

/-! ### 4. Superpolynomial failure-event bounds and `whp` regularity -/

private lemma two_mul_choose_three_le_cube : ∀ n : ℕ, 2 * n.choose 3 ≤ n ^ 3
  | 0 => by simp
  | n + 1 => by
    have ih := two_mul_choose_three_le_cube n
    have h2 : n.choose 2 ≤ n ^ 2 :=
      (Nat.choose_le_descFactorial n 2).trans (Nat.descFactorial_le_pow n 2)
    rw [Nat.choose_succ_succ n 2]; nlinarith

private lemma isSuperpolyDecay_bad1 {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) :
    IsSuperpolyDecay (fun n : ℕ ↦
      (G(Fin n, q n)).real
        {G : SimpleGraph (Fin n) | (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 < (cliqueNum 3 G : ℝ)}) := by
  obtain ⟨c, hc_pos, htail⟩ := exists_triangleCount_upper_tail_lt_exp zero_lt_one
  refine (isSuperpolyDecay_exp_neg (g := fun n : ℕ ↦ c * (n : ℝ) ^ 2 * (q n : ℝ) ^ 2) ?_)
    |>.of_eventually_abs_le ?_
  · intro C hC
    filter_upwards [eventually_mul_div_log_ge hlo (C / c + 1), eventually_ge_atTop 8] with n hR hn
    have hlog2 : 2 < Real.log (n : ℝ) :=
      lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by positivity) (by exact_mod_cast hn))
    have hnq : (C / c + 1) * Real.log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ) :=
      (le_div_iff₀ (by linarith)).mp hR
    have h1 : C / c ≤ (n : ℝ) * (q n : ℝ) := by nlinarith [div_pos hC hc_pos]
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ) := by nlinarith [div_pos hC hc_pos]
    have hm := mul_le_mul h1 h2 (by linarith) (by linarith [div_pos hC hc_pos])
    have hcm := mul_le_mul_of_nonneg_left hm hc_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne'] at hcm
    linarith [show c * ((n : ℝ) * (q n : ℝ) * ((n : ℝ) * (q n : ℝ))) =
      c * (n : ℝ) ^ 2 * (q n : ℝ) ^ 2 by ring]
  · filter_upwards [eventually_mul_div_log_ge hlo 2, eventually_ge_atTop 8] with n hR2 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_gt : (n : ℝ)⁻¹ * Real.log (n : ℝ) < (q n : ℝ) :=
      (inv_mul_lt_iff₀ hn_pos).mpr (by linarith [(le_div_iff₀ hlog_pos).mp hR2])
    have hμ_eq : ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n) =
        (n.choose 3 : ℝ) * (q n : ℝ) ^ 3 := by
      simpa [show (3 : ℕ).choose 2 = 3 by decide] using
        integral_card_cliqueFinset_binomialRandom n 3 (q n)
    have h2μ_le : (1 + 1) * (∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) ≤
        (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by
      rw [hμ_eq]
      have hch : 2 * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
        exact_mod_cast two_mul_choose_three_le_cube n
      nlinarith [pow_nonneg (q n).2.1 3]
    have hsub : {G : SimpleGraph (Fin n) | (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 < (cliqueNum 3 G : ℝ)} ⊆
        {G : SimpleGraph (Fin n) |
          (1 + 1) * (∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) < (cliqueNum 3 G : ℝ)} :=
      fun _ hG ↦ h2μ_le.trans_lt hG
    rw [abs_of_nonneg measureReal_nonneg, abs_of_pos (Real.exp_pos _)]
    have heq_exp : Real.exp (-c * (n : ℝ) ^ 2 * (q n : ℝ) ^ 2) =
        Real.exp (-(c * (n : ℝ) ^ 2 * (q n : ℝ) ^ 2)) := by congr 1; ring
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((htail n (q n) hq_gt).le.trans_eq heq_exp)

private lemma ncard_induce_neighborSet_eq {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}
    {A : Finset (Fin n)} (hA : extNeighbors G {x} = A) :
    (G.induce (G.neighborSet x)).edgeSet.ncard = (G.edgeSet ∩ (cliqueGraph A).edgeSet).ncard := by
  let S : Set (Fin n) := G.neighborSet x
  have hSA : S = (A : Set (Fin n)) := by
    ext y; rw [Finset.mem_coe, ← hA, mem_extNeighbors]
    change G.Adj x y ↔ _
    refine ⟨fun hy ↦ ⟨Finset.notMem_singleton.mpr (G.ne_of_adj hy).symm, x,
      Finset.mem_singleton_self x, hy⟩, fun ⟨_, u, hu, hadj⟩ ↦ ?_⟩
    rwa [Finset.mem_singleton.mp hu] at hadj
  let emb : Sym2 S ↪ Sym2 (Fin n) :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have himg : emb '' (G.induce S).edgeSet = G.edgeSet ∩ (cliqueGraph A).edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v
    simp only [Set.mem_image, mem_edgeSet, induce_adj, Set.mem_inter_iff, cliqueGraph_adj,
      Sym2.exists, Subtype.exists, emb, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun ⟨hadj, _, huA, hvA⟩ ↦
      ⟨u, hSA.symm ▸ Finset.mem_coe.mpr huA, v, hSA.symm ▸ Finset.mem_coe.mpr hvA, hadj, rfl⟩⟩
    rintro ⟨a, ha, b, hb, hadj, heq⟩
    change (s(a, b) : Sym2 (Fin n)) = s(u, v) at heq
    have hab : a ≠ b := G.ne_of_adj hadj
    have haA : a ∈ A := Finset.mem_coe.mp (hSA ▸ ha)
    have hbA : b ∈ A := Finset.mem_coe.mp (hSA ▸ hb)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, hab, haA, hbA⟩
    · exact ⟨hadj.symm, hab.symm, hbA, haA⟩
  rw [← Set.ncard_image_of_injective _ emb.injective, himg]

private lemma measureReal_extNeighbors_singleton_inter_le {n : ℕ} (q : unitInterval) (x : Fin n)
    {A : Finset (Fin n)} (hAU : A ⊆ Finset.univ \ {x}) (k : ℕ) :
    (G(Fin n, q)).real {G : SimpleGraph (Fin n) | extNeighbors G {x} = A ∧
        k ≤ (G.edgeSet ∩ (cliqueGraph A).edgeSet).ncard} ≤
      (G(Fin n, q)).real {G : SimpleGraph (Fin n) | extNeighbors G {x} = A} *
        (((#A).choose 2 : ℝ) * (q : ℝ)) ^ k := by
  classical
  let U : Finset (Fin n) := Finset.univ \ {x}
  have hxA : x ∉ A := fun hx ↦ (Finset.mem_sdiff.mp (hAU hx)).2 (Finset.mem_singleton_self x)
  have hxUA : x ∉ U \ A :=
    fun hx ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (Finset.mem_singleton_self x)
  let EA : Finset (Sym2 (Fin n)) := (Set.toFinite (cliqueGraph A).edgeSet).toFinset
  have hEA_coe : (EA : Set (Sym2 (Fin n))) = (cliqueGraph A).edgeSet :=
    Set.Finite.coe_toFinset _
  have hEA_card : #EA = (#A).choose 2 := by
    rw [← Set.ncard_coe_finset, hEA_coe, ncard_edgeSet_cliqueGraph]
  have hB_edge : ∀ {B : Finset (Sym2 (Fin n))}, B ⊆ EA →
      (fromEdgeSet (B : Set (Sym2 (Fin n)))).edgeSet = (B : Set (Sym2 (Fin n))) := fun hBEA ↦ by
    rw [edgeSet_fromEdgeSet]
    refine Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun e heB hdiag ↦ ?_)
    have heC : e ∈ (cliqueGraph A).edgeSet :=
      hEA_coe ▸ Finset.mem_coe.mpr (hBEA (Finset.mem_coe.mp heB))
    exact (cliqueGraph A).not_isDiag_of_mem_edgeSet heC (Sym2.mem_diagSet.mp hdiag)
  have hcovB : {G : SimpleGraph (Fin n) | extNeighbors G {x} = A ∧
      k ≤ (G.edgeSet ∩ (cliqueGraph A).edgeSet).ncard} ⊆
      ⋃ B ∈ EA.powersetCard k,
        {G | (bipGraph {x} A ⊔ fromEdgeSet (B : Set (Sym2 (Fin n)))) ≤ G ∧
          Disjoint (bipGraph {x} (U \ A)).edgeSet G.edgeSet} := by
    intro G ⟨hGA, hGk⟩
    let BG : Finset (Sym2 (Fin n)) :=
      (Set.toFinite (G.edgeSet ∩ (cliqueGraph A).edgeSet)).toFinset
    have hBG_coe : (BG : Set (Sym2 (Fin n))) = G.edgeSet ∩ (cliqueGraph A).edgeSet :=
      Set.Finite.coe_toFinset _
    have hk_BG : k ≤ #BG := by rwa [← Set.ncard_coe_finset, hBG_coe]
    obtain ⟨B, hB_BG, hBk⟩ := Finset.exists_subset_card_eq hk_BG
    have hBEA : B ⊆ EA := by
      rw [← Finset.coe_subset, hEA_coe]
      exact (Finset.coe_subset.mpr hB_BG).trans (hBG_coe ▸ Set.inter_subset_right)
    rw [Set.mem_iUnion₂]
    refine ⟨B, Finset.mem_powersetCard.mpr ⟨hBEA, hBk⟩, sup_le_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro u v ⟨_, h⟩
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · obtain ⟨_, w, hw, hadj⟩ := mem_extNeighbors.mp (hGA ▸ hv)
        rwa [Finset.mem_singleton.mp hu, ← Finset.mem_singleton.mp hw]
      · obtain ⟨_, w, hw, hadj⟩ := mem_extNeighbors.mp (hGA ▸ hu)
        rw [Finset.mem_singleton.mp hv, ← Finset.mem_singleton.mp hw]; exact hadj.symm
    · rw [← edgeSet_subset_edgeSet, hB_edge hBEA]
      exact (Finset.coe_subset.mpr hB_BG).trans (hBG_coe ▸ Set.inter_subset_left)
    · rw [← disjoint_extNeighbors_iff_bipGraph (Finset.disjoint_singleton_left.mpr hxUA), hGA]
      exact disjoint_sdiff_self_right
  have hB_prob : ∀ B ∈ EA.powersetCard k,
      (G(Fin n, q)).real {G | (bipGraph {x} A ⊔ fromEdgeSet (B : Set (Sym2 (Fin n)))) ≤ G ∧
        Disjoint (bipGraph {x} (U \ A)).edgeSet G.edgeSet} =
      (G(Fin n, q)).real {G | extNeighbors G {x} = A} * (q : ℝ) ^ k := by
    intro B hB
    obtain ⟨hBEA, hBk⟩ := Finset.mem_powersetCard.mp hB
    have hB_sub : (B : Set (Sym2 (Fin n))) ⊆ (cliqueGraph A).edgeSet :=
      hEA_coe ▸ Finset.coe_subset.mpr hBEA
    have hstar_disj : ∀ W : Finset (Fin n),
        Disjoint (bipGraph {x} W).edgeSet (B : Set (Sym2 (Fin n))) :=
      fun W ↦ Set.disjoint_left.mpr fun e he1 he2 ↦ by
        have heC := hB_sub he2
        induction e using Sym2.ind with | _ u v
        rw [mem_edgeSet] at he1; rw [mem_edgeSet, cliqueGraph_adj] at heC
        rcases he1.2 with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact hxA ((Finset.mem_singleton.mp hu) ▸ heC.2.1)
        · exact hxA ((Finset.mem_singleton.mp hv) ▸ heC.2.2)
    have hd_star : Disjoint (bipGraph {x} A).edgeSet (bipGraph {x} (U \ A)).edgeSet := by
      refine Set.disjoint_left.mpr fun e he1 he2 ↦ ?_
      induction e using Sym2.ind with | _ u v
      rw [mem_edgeSet] at he1 he2
      rcases he1.2 with ⟨_, hvA⟩ | ⟨_, huA⟩ <;> rcases he2.2 with ⟨hu', hvB⟩ | ⟨hv', huB⟩
      · exact (Finset.mem_sdiff.mp hvB).2 hvA
      · exact hxA ((Finset.mem_singleton.mp hv') ▸ hvA)
      · exact hxA ((Finset.mem_singleton.mp hu') ▸ huA)
      · exact (Finset.mem_sdiff.mp huB).2 huA
    have hd_all : Disjoint (bipGraph {x} A ⊔ fromEdgeSet (B : Set (Sym2 (Fin n)))).edgeSet
        (bipGraph {x} (U \ A)).edgeSet := by
      rw [edgeSet_sup, hB_edge hBEA, Set.disjoint_union_left]
      exact ⟨hd_star, (hstar_disj (U \ A)).symm⟩
    rw [binomialRandom_real_le_inter_disjoint q (Set.toFinite _) (Set.toFinite _) hd_all,
      edgeSet_sup, hB_edge hBEA,
      Set.ncard_union_eq (hstar_disj A) (Set.toFinite _) (Set.toFinite _),
      ncard_edgeSet_bipGraph (Finset.disjoint_singleton_left.mpr hxA),
      ncard_edgeSet_bipGraph (Finset.disjoint_singleton_left.mpr hxUA),
      Finset.card_singleton, one_mul, one_mul, Set.ncard_coe_finset, hBk,
      measureReal_extNeighbors_eq {x} A q hAU, Finset.card_singleton,
      Finset.card_sdiff_of_subset hAU,
      Finset.card_sdiff_of_subset (Finset.subset_univ {x}), Finset.card_fin,
      Finset.card_singleton, coe_extNeighborProb, pow_one, pow_add]
    ring_nf
  have hcardB : (#(EA.powersetCard k) : ℝ) ≤ ((#A).choose 2 : ℝ) ^ k := by
    rw [Finset.card_powersetCard, hEA_card]
    exact_mod_cast (Nat.choose_le_descFactorial _ k).trans (Nat.descFactorial_le_pow _ k)
  calc
    (G(Fin n, q)).real _
      ≤ ∑ B ∈ EA.powersetCard k, (G(Fin n, q)).real _ :=
        (measureReal_mono hcovB (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ = (G(Fin n, q)).real {G | extNeighbors G {x} = A} *
          ((#(EA.powersetCard k) : ℝ) * (q : ℝ) ^ k) := by
        rw [Finset.sum_congr rfl hB_prob, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (G(Fin n, q)).real {G | extNeighbors G {x} = A} *
          (((#A).choose 2 : ℝ) * (q : ℝ)) ^ k := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcardB (pow_nonneg q.2.1 k)) measureReal_nonneg

private lemma isSuperpolyDecay_bad2a {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ω₀ : ℕ → ℝ} (hω_top : Tendsto ω₀ atTop atTop) :
    IsSuperpolyDecay (fun n : ℕ ↦
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) | ∃ x : Fin n,
        ω₀ n * Real.log (n : ℝ) < ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ)}) := by
  have hd1 : IsSuperpolyDecay (fun n : ℕ ↦
      (n : ℝ) * Real.exp (-((11 / 32 : ℝ) * (n : ℝ) * (q n : ℝ)))) := by
    refine IsSuperpolyDecay.mul_natCast (isSuperpolyDecay_exp_neg ?_)
    intro C _
    filter_upwards [eventually_mul_div_log_ge hlo ((32 / 11 : ℝ) * C),
      eventually_ge_atTop 3] with n hR hn
    linarith [(le_div_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))).mp hR]
  have hd2 : IsSuperpolyDecay (fun n : ℕ ↦
      (n : ℝ) * Real.exp (-(ω₀ n * Real.log (n : ℝ)))) := by
    refine IsSuperpolyDecay.mul_natCast (isSuperpolyDecay_exp_neg ?_)
    intro C _
    filter_upwards [tendsto_atTop.mp hω_top C, eventually_ge_atTop 3] with n hω hn
    exact mul_le_mul_of_nonneg_right hω (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  refine (hd1.add hd2).of_eventually_abs_le ?_
  filter_upwards [(tendsto_sq_mul_cube_zero hhi).eventually
      (gt_mem_nhds (by positivity : 0 < (1 / 4 : ℝ) * Real.exp (-1))),
    tendsto_atTop.mp hω_top 0, eventually_ge_atTop 3] with n hn2q3 hω0 hn
  classical
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (by positivity)]
  have hlog2_pos : 0 ≤ Real.log 2 := (lt_trans (by positivity) log_two_gt).le
  have hexp_log2 : Real.exp (Real.log 2) - 1 = 1 := by rw [Real.exp_log zero_lt_two]; norm_num
  set L : ℝ := ω₀ n * Real.log (n : ℝ)
  set k : ℕ := ⌊L⌋₊ + 1
  have hL0 : 0 ≤ L := mul_nonneg hω0 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  have hL_le_k : L ≤ (k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one L).le
  have hx_bound : ∀ x : Fin n,
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        L < ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ)} ≤
      Real.exp (-((11 / 32 : ℝ) * (n : ℝ) * (q n : ℝ))) + Real.exp (-L) := by
    intro x
    let U : Finset (Fin n) := Finset.univ \ {x}
    let Aset : Finset (Finset (Fin n)) :=
      U.powerset.filter fun A ↦ (#A : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)
    have hcov : {G : SimpleGraph (Fin n) | L < ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ)} ⊆
        {G | 2 * (n : ℝ) * (q n : ℝ) ≤ (#(extNeighbors G {x}) : ℝ)} ∪
          ⋃ A ∈ Aset, {G | extNeighbors G {x} = A ∧
            k ≤ (G.edgeSet ∩ (cliqueGraph A).edgeSet).ncard} := by
      intro G hG
      by_cases hdeg : (#(extNeighbors G {x}) : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)
      · right; rw [Set.mem_iUnion₂]
        have hnc := ncard_induce_neighborSet_eq (rfl : extNeighbors G {x} = _)
        have hG' : L < ((G.edgeSet ∩ (cliqueGraph (extNeighbors G {x})).edgeSet).ncard : ℝ) := by
          rw [← hnc]
          exact hG
        exact ⟨extNeighbors G {x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun y hy ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (mem_extNeighbors.mp hy).1⟩, hdeg⟩, rfl,
          Nat.succ_le_of_lt ((Nat.floor_lt hL0).mpr hG')⟩
      · left; exact le_of_not_ge hdeg
    have hp_deg : (G(Fin n, q n)).real
        {G | 2 * (n : ℝ) * (q n : ℝ) ≤ (#(extNeighbors G {x}) : ℝ)} ≤
        Real.exp (-((11 / 32 : ℝ) * (n : ℝ) * (q n : ℝ))) := by
      have hm := measureReal_ge_le_exp_mgf_of_hasLaw_binomial
        (hasLaw_card_extNeighbors_binomialRandom {x} (q n))
        (L := 2 * (n : ℝ) * (q n : ℝ)) hlog2_pos
      refine hm.trans (Real.exp_le_exp.mpr ?_)
      have hp1 : (extNeighborProb (q n) #{x} : ℝ) = (q n : ℝ) := by simp
      have hn1 : ((n - #{x} : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n #{x}
      rw [hexp_log2, mul_one, hp1]
      have h2nq_nn : 0 ≤ 2 * (n : ℝ) * (q n : ℝ) :=
        mul_nonneg (by positivity) (q n).2.1
      have hlog_mul := mul_le_mul_of_nonneg_right log_two_gt.le h2nq_nn
      have hqn := mul_le_mul_of_nonneg_left hn1 (q n).2.1
      linarith
    have hA_le : ∀ A ∈ Aset,
        (G(Fin n, q n)).real {G | extNeighbors G {x} = A ∧
          k ≤ (G.edgeSet ∩ (cliqueGraph A).edgeSet).ncard} ≤
        (G(Fin n, q n)).real {G | extNeighbors G {x} = A} * Real.exp (-L) := by
      intro A hA
      obtain ⟨hAU_mem, hAc⟩ := Finset.mem_filter.mp hA
      refine (measureReal_extNeighbors_singleton_inter_le (q n) x
        (Finset.mem_powerset.mp hAU_mem) k).trans
        (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
      have h1 : ((#A).choose 2 : ℝ) ≤ 4 * (n : ℝ) ^ 2 * (q n : ℝ) ^ 2 := by
        have hc1 : ((#A).choose 2 : ℝ) ≤ (#A : ℝ) ^ 2 := by
          exact_mod_cast (Nat.choose_le_descFactorial #A 2).trans (Nat.descFactorial_le_pow #A 2)
        have hc2 := pow_le_pow_left₀ (Nat.cast_nonneg #A) hAc 2
        linarith
      have hprod : ((#A).choose 2 : ℝ) * (q n : ℝ) ≤ Real.exp (-1) := by
        have hm := mul_le_mul_of_nonneg_right h1 (q n).2.1
        linarith [show 4 * (n : ℝ) ^ 2 * (q n : ℝ) ^ 2 * (q n : ℝ) =
          4 * ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3) by ring]
      exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (q n).2.1) hprod k).trans
        ((by rw [← Real.exp_nat_mul]; ring_nf :
          (Real.exp (-1)) ^ k = Real.exp (-(k : ℝ))).trans_le
          (Real.exp_le_exp.mpr (neg_le_neg hL_le_k)))
    have hsum_A : ∑ A ∈ Aset, (G(Fin n, q n)).real {G | extNeighbors G {x} = A} ≤ 1 := by
      have hdA : Set.PairwiseDisjoint (↑Aset : Set (Finset (Fin n)))
          (fun A ↦ {G : SimpleGraph (Fin n) | extNeighbors G {x} = A}) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
      rw [← measureReal_biUnion_finset hdA (fun _ _ ↦ (Set.toFinite _).measurableSet)]
      exact measureReal_le_one
    have hp_cond : (G(Fin n, q n)).real (⋃ A ∈ Aset,
        {G | extNeighbors G {x} = A ∧ k ≤ (G.edgeSet ∩ (cliqueGraph A).edgeSet).ncard}) ≤
        Real.exp (-L) :=
      (measureReal_biUnion_finset_le Aset _).trans
        ((Finset.sum_le_sum hA_le).trans
          (by rw [← Finset.sum_mul]; simpa using
            mul_le_mul_of_nonneg_right hsum_A (Real.exp_pos _).le))
    exact (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add hp_deg hp_cond))
  have hunion : {G : SimpleGraph (Fin n) |
      ∃ x : Fin n, L < ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ)} =
      ⋃ x ∈ (Finset.univ : Finset (Fin n)), {G |
        L < ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ)} := by ext G; simp
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun x _ ↦ hx_bound x).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_fin]; linarith

private lemma isSuperpolyDecay_bad2b {q : ℕ → unitInterval}
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ω₀ : ℕ → ℝ} (hω_top : Tendsto ω₀ atTop atTop) :
    IsSuperpolyDecay (fun n : ℕ ↦
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        ∃ x y : Fin n, x ≠ y ∧ ω₀ n < ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ)}) := by
  intro c hc
  filter_upwards [hhi.bound zero_lt_one, tendsto_atTop.mp hω_top (3 * (c + 2)),
    eventually_ge_atTop 2] with n hqb hω hn
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Real.norm_of_nonneg (q n).2.1, Real.norm_of_nonneg (by positivity), one_mul] at hqb
  set k : ℕ := ⌊ω₀ n⌋₊ + 1
  have hω0 : 0 ≤ ω₀ n := by linarith
  have hk_ge : 3 * (c + 2) ≤ (k : ℝ) := by
    have : ω₀ n < (k : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (ω₀ n)
    linarith
  let Pset : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  have hpair_prob : ∀ p ∈ Pset,
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        ω₀ n < ((G.neighborSet p.1 ∩ G.neighborSet p.2).ncard : ℝ)} ≤
      ((n : ℝ) * (q n : ℝ) ^ 2) ^ k := by
    intro p hp
    have hxy : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let W : Finset (Fin n) := (Finset.univ.erase p.1).erase p.2
    have hcov : {G : SimpleGraph (Fin n) |
        ω₀ n < ((G.neighborSet p.1 ∩ G.neighborSet p.2).ncard : ℝ)} ⊆
        ⋃ K ∈ W.powersetCard k, {G | bipGraph {p.1, p.2} K ≤ G} := by
      intro G hG
      let S : Finset (Fin n) := Finset.univ.filter fun z ↦ G.Adj p.1 z ∧ G.Adj p.2 z
      have hScard : #S = (G.neighborSet p.1 ∩ G.neighborSet p.2).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [S]
      have hG' : ω₀ n < (#S : ℝ) := by simpa [hScard] using hG
      obtain ⟨K, hKS, hKcard⟩ := Finset.exists_subset_card_eq
        (Nat.succ_le_of_lt ((Nat.floor_lt hω0).mpr hG'))
      have hSW : S ⊆ W := fun z hz ↦ by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj h2).symm,
          Finset.mem_erase.mpr ⟨(G.ne_of_adj h1).symm, Finset.mem_univ z⟩⟩
      rw [Set.mem_iUnion₂]
      refine ⟨K, Finset.mem_powersetCard.mpr ⟨hKS.trans hSW, hKcard⟩, fun u v ⟨_, h⟩ ↦ ?_⟩
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (hKS hv)
        rcases Finset.mem_insert.mp hu with rfl | hu2
        · exact h1
        · rw [Finset.mem_singleton.mp hu2]; exact h2
      · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (hKS hu)
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact h1.symm
        · rw [Finset.mem_singleton.mp hv2]; exact h2.symm
    have hK_prob : ∀ K ∈ W.powersetCard k,
        (G(Fin n, q n)).real {G : SimpleGraph (Fin n) | bipGraph {p.1, p.2} K ≤ G} =
          (q n : ℝ) ^ (2 * k) := by
      intro K hK; obtain ⟨hKW, hKc⟩ := Finset.mem_powersetCard.mp hK
      have hd : Disjoint {p.1, p.2} K := Finset.disjoint_left.mpr fun u hu huK ↦ by
        have hw := hKW huK
        rcases Finset.mem_insert.mp hu with rfl | hu2
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 rfl
        · exact (Finset.mem_erase.mp hw).1 (Finset.mem_singleton.mp hu2)
      rw [binomialRandom_real_le (q n) (Set.toFinite _), ncard_edgeSet_bipGraph hd,
        Finset.card_pair hxy, hKc]
    have hW_card : (#(W.powersetCard k) : ℝ) ≤ (n : ℝ) ^ k := by
      rw [Finset.card_powersetCard]
      exact_mod_cast ((Nat.choose_le_choose k ((Finset.card_le_univ W).trans (by simp))).trans
        (Nat.choose_le_descFactorial n k)).trans (Nat.descFactorial_le_pow n k)
    calc
      (G(Fin n, q n)).real _
        ≤ ∑ K ∈ W.powersetCard k, (G(Fin n, q n)).real {G | bipGraph {p.1, p.2} K ≤ G} :=
          (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ = (#(W.powersetCard k) : ℝ) * (q n : ℝ) ^ (2 * k) := by
          rw [Finset.sum_congr rfl hK_prob, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) * (q n : ℝ) ^ 2) ^ k := by
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_right hW_card (pow_nonneg (q n).2.1 _)
  have hunion : {G : SimpleGraph (Fin n) |
      ∃ x y : Fin n, x ≠ y ∧ ω₀ n < ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ)} ⊆
      ⋃ p ∈ Pset, {G | ω₀ n < ((G.neighborSet p.1 ∩ G.neighborSet p.2).ncard : ℝ)} := by
    intro G ⟨x, y, hxy, hG⟩; rw [Set.mem_iUnion₂]
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x,
      Finset.mem_univ y⟩, hxy⟩, hG⟩
  have hnq2 : (n : ℝ) * (q n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    calc
      (n : ℝ) * (q n : ℝ) ^ 2
        ≤ (n : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q n).2.1 hqb 2) hn_pos.le
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
          rw [Real.rpow_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 2; norm_num
      _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hP_card : (#Pset : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : #Pset ≤ n ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [sq])
    exact_mod_cast hle
  rw [abs_of_nonneg measureReal_nonneg]
  calc
    (G(Fin n, q n)).real _
      ≤ ∑ p ∈ Pset, (G(Fin n, q n)).real _ :=
        (measureReal_mono hunion (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ Pset, ((n : ℝ) * (q n : ℝ) ^ 2) ^ k := Finset.sum_le_sum hpair_prob
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul hP_card (pow_le_pow_left₀ (mul_nonneg hn_pos.le (sq_nonneg _)) hnq2 k)
          (by positivity) (by positivity)
    _ = (n : ℝ) ^ (2 - (k : ℝ) / 3) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ k, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    _ ≤ (n : ℝ) ^ (-c) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

private lemma measureReal_biUnion_powerset_le {n : ℕ} (hn : 1 ≤ n) (q : unitInterval)
    (Pred : Finset (Fin n) → Prop) (Bad : Finset (Fin n) → Set (SimpleGraph (Fin n))) {B : ℝ}
    (hB0 : 0 ≤ B) (h0 : ∀ G : SimpleGraph (Fin n), ¬ (Pred ∅ ∧ G ∈ Bad ∅))
    (hT : ∀ T : Finset (Fin n), 1 ≤ #T → Pred T →
      Real.exp ((#T : ℝ) * Real.log (n : ℝ)) * (G(Fin n, q)).real (Bad T) ≤ B) :
    (G(Fin n, q)).real {G | ∃ T : Finset (Fin n), Pred T ∧ G ∈ Bad T} ≤ (n : ℝ) * B := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let Fset : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun T ↦ 1 ≤ #T ∧ Pred T
  have hunion : {G : SimpleGraph (Fin n) | ∃ T : Finset (Fin n), Pred T ∧ G ∈ Bad T} ⊆
      ⋃ t ∈ Finset.Icc 1 n, ⋃ T ∈ Fset.filter (fun T ↦ #T = t), Bad T := by
    intro G ⟨T, hPT, hGT⟩
    by_cases hT0 : #T = 0
    · exact False.elim (h0 G (Finset.card_eq_zero.mp hT0 ▸ ⟨hPT, hGT⟩))
    · rw [Set.mem_iUnion₂]
      refine ⟨#T, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hT0,
        (Finset.card_le_univ T).trans (by simp)⟩, ?_⟩
      rw [Set.mem_iUnion₂]
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ T),
          Nat.one_le_iff_ne_zero.mpr hT0, hPT⟩, rfl⟩, hGT⟩
  have ht_sum : ∀ t ∈ Finset.Icc 1 n,
      ∑ T ∈ Fset.filter (fun T ↦ #T = t), (G(Fin n, q)).real (Bad T) ≤ B := by
    intro t _
    have hcard_le : (#(Fset.filter fun T ↦ #T = t) : ℝ) ≤
        Real.exp ((t : ℝ) * Real.log (n : ℝ)) := by
      have hsub : Fset.filter (fun T ↦ #T = t) ⊆ (Finset.univ : Finset (Fin n)).powersetCard t :=
        fun T hT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_filter.mp hT).2⟩
      have hnat : #(Fset.filter fun T ↦ #T = t) ≤ n ^ t :=
        ((Finset.card_le_card hsub).trans (by simp)).trans
          ((Nat.choose_le_descFactorial n t).trans (Nat.descFactorial_le_pow n t))
      exact (by exact_mod_cast hnat : (#(Fset.filter fun T ↦ #T = t) : ℝ) ≤ (n : ℝ) ^ t).trans_eq
        (by rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]; simp [Real.exp_log hn_pos])
    have hterm : ∀ T ∈ Fset.filter (fun T ↦ #T = t),
        (G(Fin n, q)).real (Bad T) ≤ B * Real.exp (-((t : ℝ) * Real.log (n : ℝ))) := by
      intro T hTF
      obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hTF
      obtain ⟨_, h1, hP⟩ := Finset.mem_filter.mp hF
      have hm := mul_le_mul_of_nonneg_right (hT T h1 hP)
        (Real.exp_pos (-((#T : ℝ) * Real.log (n : ℝ)))).le
      rwa [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
    calc
      ∑ T ∈ Fset.filter (fun T ↦ #T = t), (G(Fin n, q)).real (Bad T)
        ≤ (#(Fset.filter fun T ↦ #T = t) : ℝ) *
            (B * Real.exp (-((t : ℝ) * Real.log (n : ℝ)))) := by
          refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((t : ℝ) * Real.log (n : ℝ)) *
            (B * Real.exp (-((t : ℝ) * Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = B := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc
    (G(Fin n, q)).real _
      ≤ ∑ t ∈ Finset.Icc 1 n, ∑ T ∈ Fset.filter (fun T ↦ #T = t), (G(Fin n, q)).real (Bad T) :=
        (measureReal_mono hunion (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ _t ∈ Finset.Icc 1 n, B := Finset.sum_le_sum ht_sum
    _ ≤ (n : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        exact mul_le_mul_of_nonneg_right (by simp) hB0

private lemma one_sub_pow_one_sub_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ t : ℕ, 1 - (1 - x) ^ t ≤ (t : ℝ) * x
  | 0 => by simp
  | t + 1 => by
    have ih := one_sub_pow_one_sub_le_mul hx0 hx1 t
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 1 - (1 - x) ^ t * (1 - x) = x + (1 - x) * (1 - (1 - x) ^ t) := by ring
    rw [h1]
    have h2 : (1 - x) * (1 - (1 - x) ^ t) ≤ 1 * ((t : ℝ) * x) :=
      mul_le_mul (by linarith) ih (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
        zero_le_one
    linarith

private lemma five_ninths_mul_le_extNeighborProb {q : unitInterval} {t : ℕ}
    (hut : (q : ℝ) * (t : ℝ) ≤ 1) :
    (5 / 9 : ℝ) * (q : ℝ) * (t : ℝ) ≤ (extNeighborProb q t : ℝ) := by
  set u : ℝ := (q : ℝ) * (t : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg q.2.1 (Nat.cast_nonneg t)
  have h1q : 1 - (q : ℝ) ≤ Real.exp (-(q : ℝ)) := by linarith [Real.add_one_le_exp (-(q : ℝ))]
  have hpow : (1 - (q : ℝ)) ^ t ≤ Real.exp (-u) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr q.2.2) h1q t).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; ring)
  have hconv := ProbabilityTheory.exp_mul_le_one_add_mul_exp_sub_one ⟨hu0, hut⟩ (-1)
  have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num) h32 2
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at hp
  have h94 : (9 / 4 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num : (9 / 4 : ℝ) ≤ (3 / 2) ^ 2) hp
  have hm := mul_le_mul_of_nonneg_right h94 (Real.exp_pos (-1)).le
  have hexp0 : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by rw [← Real.exp_add]; simp
  rw [coe_extNeighborProb]
  rw [show (-1 : ℝ) * u = -u by ring] at hconv
  nlinarith

private lemma isSuperpolyDecay_bad3 {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) :
    IsSuperpolyDecay (fun n : ℕ ↦
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        ∃ T : Finset (Fin n), (#T : ℝ) ≤ 1 / (q n : ℝ) ∧
          ¬ ((n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#(extNeighbors G T) : ℝ) ∧
            (#(extNeighbors G T) : ℝ) ≤ 3 * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2)}) := by
  intro c hc
  filter_upwards [eventually_mul_div_log_ge hlo (1400 * (c + 3)),
    eventually_ge_atTop 8] with n hR hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 1 ≤ n := by omega
  have hlog2 : 2 < Real.log (n : ℝ) :=
    lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have hnq_ge : 1400 * (c + 3) * Real.log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ) :=
    (le_div_iff₀ (by linarith)).mp hR
  have hnq_20 : 20 ≤ (n : ℝ) * (q n : ℝ) := by nlinarith
  have hq_pos : 0 < (q n : ℝ) := pos_of_mul_pos_right (by linarith) hn_pos.le
  rw [abs_of_nonneg measureReal_nonneg]
  refine (measureReal_biUnion_powerset_le hn1 (q n)
    (fun T ↦ (#T : ℝ) ≤ 1 / (q n : ℝ))
    (fun T ↦ {G | ¬ ((n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#(extNeighbors G T) : ℝ) ∧
      (#(extNeighbors G T) : ℝ) ≤ 3 * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2)})
    (B := (n : ℝ) ^ (-(c + 1))) (by positivity) (by intro G; simp) ?_).trans ?_
  · intro T hT1 hT_le
    have ht_le_n : #T ≤ n := (Finset.card_le_univ T).trans (by simp)
    have hqt_le1 : (q n : ℝ) * (#T : ℝ) ≤ 1 := by
      rw [mul_comm]; exact (le_div_iff₀ hq_pos).mp hT_le
    have ht_le_20 : (#T : ℝ) ≤ (n : ℝ) / 20 := by
      have h1 := mul_le_mul_of_nonneg_right hT_le hq_pos.le
      rw [one_div_mul_cancel hq_pos.ne'] at h1
      have hm := mul_le_mul_of_nonneg_left hnq_20 (Nat.cast_nonneg #T)
      nlinarith
    set μT : ℝ := (extNeighborProb (q n) #T : ℝ) * ((n - #T : ℕ) : ℝ)
    have hnt_lo : (19 / 20 : ℝ) * (n : ℝ) ≤ ((n - #T : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht_le_n]; linarith
    have hμ_lo : (19 / 36 : ℝ) * (n : ℝ) * (q n : ℝ) * (#T : ℝ) ≤ μT := by
      have hm := mul_le_mul (five_ninths_mul_le_extNeighborProb hqt_le1) hnt_lo (by positivity)
        (extNeighborProb (q n) #T).2.1
      dsimp [μT]; linarith
    have hμ_hi : μT ≤ (n : ℝ) * (q n : ℝ) * (#T : ℝ) := by
      have hp_hi : (extNeighborProb (q n) #T : ℝ) ≤ (#T : ℝ) * (q n : ℝ) := by
        rw [coe_extNeighborProb]; exact one_sub_pow_one_sub_le_mul (q n).2.1 (q n).2.2 #T
      have hnt_le : ((n - #T : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n #T
      have hm := mul_le_mul hp_hi hnt_le (Nat.cast_nonneg _) (by positivity)
      dsimp [μT]; linarith
    have hlaw := hasLaw_card_extNeighbors_binomialRandom T (q n)
    have hcov : {G : SimpleGraph (Fin n) |
        ¬ ((n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#(extNeighbors G T) : ℝ) ∧
          (#(extNeighbors G T) : ℝ) ≤ 3 * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2)} ⊆
        {G | (#(extNeighbors G T) : ℝ) ≤ (1 - 1 / 19 : ℝ) * μT} ∪
          {G | (1 + 1 / 2 : ℝ) * μT ≤ (#(extNeighbors G T) : ℝ)} := by
      intro G hG; simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hG
      rcases hG with hloG | hhiG
      · left; simp only [Set.mem_ofPred_eq]; linarith
      · right; simp only [Set.mem_ofPred_eq]; linarith
    have h1 : (G(Fin n, q n)).real {G | (#(extNeighbors G T) : ℝ) ≤ (1 - 1 / 19 : ℝ) * μT} ≤
        Real.exp (-(1 / 1400 : ℝ) * (n : ℝ) * (q n : ℝ) * (#T : ℝ)) := by
      refine (measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw
        (by norm_num : (0 : ℝ) ≤ 1 / 19)).trans (Real.exp_le_exp.mpr ?_)
      change -μT * (1 / 19 : ℝ) ^ 2 / 2 ≤ _
      linarith
    have h2 : (G(Fin n, q n)).real {G | (1 + 1 / 2 : ℝ) * μT ≤ (#(extNeighbors G T) : ℝ)} ≤
        Real.exp (-(1 / 1400 : ℝ) * (n : ℝ) * (q n : ℝ) * (#T : ℝ)) := by
      refine (measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hlaw
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
      change -μT * (1 / 2 : ℝ) ^ 2 / 3 ≤ _
      linarith
    have hpT : (G(Fin n, q n)).real _ ≤
        2 * Real.exp (-(1 / 1400 : ℝ) * (n : ℝ) * (q n : ℝ) * (#T : ℝ)) :=
      (measureReal_mono hcov (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
    have ht1_r : (1 : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hT1
    have hexp_le : (#T : ℝ) * Real.log (n : ℝ) -
        (1 / 1400 : ℝ) * (n : ℝ) * (q n : ℝ) * (#T : ℝ) ≤ -(c + 2) * Real.log (n : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hnq_ge (by positivity : 0 ≤ (#T : ℝ) / 1400)
      have hm2 : (c + 2) * Real.log (n : ℝ) ≤ ((c + 2) * Real.log (n : ℝ)) * (#T : ℝ) :=
        le_mul_of_one_le_right (by positivity) ht1_r
      linarith
    have h2n : (2 : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := by
      rw [Real.exp_log hn_pos]; exact_mod_cast (by omega : 2 ≤ n)
    calc
      Real.exp ((#T : ℝ) * Real.log (n : ℝ)) * (G(Fin n, q n)).real _
        ≤ Real.exp ((#T : ℝ) * Real.log (n : ℝ)) *
            (2 * Real.exp (-(1 / 1400 : ℝ) * (n : ℝ) * (q n : ℝ) * (#T : ℝ))) :=
          mul_le_mul_of_nonneg_left hpT (by positivity)
      _ = 2 * Real.exp ((#T : ℝ) * Real.log (n : ℝ) -
            (1 / 1400 : ℝ) * (n : ℝ) * (q n : ℝ) * (#T : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Real.log (n : ℝ)) * Real.exp (-(c + 2) * Real.log (n : ℝ)) :=
          mul_le_mul h2n (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
      _ = (n : ℝ) ^ (-(c + 1)) := by rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos]; congr 1; ring
  · exact le_of_eq <| by
      calc
        (n : ℝ) * (n : ℝ) ^ (-(c + 1))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-c) := by rw [← Real.rpow_add hn_pos]; congr 1; ring

private lemma isSuperpolyDecay_bad4 {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    {ω₀ : ℕ → ℝ}
    (hω_slow : ∀ᶠ n : ℕ in atTop,
      ω₀ n ≤ (1 / 4 : ℝ) * Real.log ((n : ℝ) * (q n : ℝ) / Real.log (n : ℝ))) :
    IsSuperpolyDecay (fun n : ℕ ↦
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        ∃ T : Finset (Fin n), 1 ≤ (q n : ℝ) * (#T : ℝ) ∧ (q n : ℝ) * (#T : ℝ) ≤ ω₀ n ∧
          (#(extNeighbors G T) : ℝ) <
            (1 - Real.exp (-(q n : ℝ) * (#T : ℝ) / 2)) * (n : ℝ)}) := by
  intro c hc
  have hlog78 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).tendsto_div_nhds_zero
  have hR_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ) / Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop.mpr (eventually_mul_div_log_ge hlo)
  filter_upwards [hω_slow, eventually_mul_div_log_ge hlo 2,
    (hlog78.comp hR_top).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 4 / 150)),
    (hlog78.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity : 0 < 1 / (150 * (c + 1)))),
    eventually_ge_atTop 8] with n hω_le hR2 hR_small hn_small hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 1 ≤ n := by omega
  have hlog2 : 2 < Real.log (n : ℝ) :=
    lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set R : ℝ := (n : ℝ) * (q n : ℝ) / Real.log (n : ℝ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_two hR2
  have hq_pos : 0 < (q n : ℝ) :=
    pos_of_mul_pos_right (by linarith [(le_div_iff₀ hlog_pos).mp hR2]) hn_pos.le
  have hR_le_n : R ≤ (n : ℝ) := (div_le_iff₀ hlog_pos).mpr
    ((mul_le_mul_of_nonneg_left (q n).2.2 hn_pos.le).trans
      (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le))
  have hexp_fifth : Real.exp (1 / 5 : ℝ) - 1 ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)))
      (by positivity : 0 ≤ (5 / 4 : ℝ) * Real.exp (1 / 5 : ℝ))
    rw [← mul_assoc, mul_comm _ (5 / 4 : ℝ), ← mul_assoc] at hm
    have hexp0 : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5 : ℝ) = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hexp_mhalf : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ))
      (by positivity : 0 ≤ (2 / 3 : ℝ) * Real.exp (-(1 / 2 : ℝ)))
    rw [← mul_assoc, mul_comm _ (2 / 3 : ℝ), ← mul_assoc] at hm
    have hexp0 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  rw [abs_of_nonneg measureReal_nonneg]
  have hassoc : {G : SimpleGraph (Fin n) |
      ∃ T : Finset (Fin n), 1 ≤ (q n : ℝ) * (#T : ℝ) ∧ (q n : ℝ) * (#T : ℝ) ≤ ω₀ n ∧
        (#(extNeighbors G T) : ℝ) <
          (1 - Real.exp (-(q n : ℝ) * (#T : ℝ) / 2)) * (n : ℝ)} =
      {G | ∃ T : Finset (Fin n),
        (1 ≤ (q n : ℝ) * (#T : ℝ) ∧ (q n : ℝ) * (#T : ℝ) ≤ ω₀ n) ∧
          G ∈ {G' : SimpleGraph (Fin n) | (#(extNeighbors G' T) : ℝ) <
            (1 - Real.exp (-(q n : ℝ) * (#T : ℝ) / 2)) * (n : ℝ)}} := by
    ext G; simp only [Set.mem_ofPred_eq, and_assoc]
  rw [hassoc]
  refine (measureReal_biUnion_powerset_le hn1 (q n)
    (fun T ↦ 1 ≤ (q n : ℝ) * (#T : ℝ) ∧ (q n : ℝ) * (#T : ℝ) ≤ ω₀ n)
    (fun T ↦ {G | (#(extNeighbors G T) : ℝ) <
      (1 - Real.exp (-(q n : ℝ) * (#T : ℝ) / 2)) * (n : ℝ)})
    (B := (n : ℝ) ^ (-(c + 1))) (by positivity) (by intro G; simp) ?_).trans ?_
  · intro T _ ⟨hqt1, hqt_ω⟩
    set E : ℝ := Real.exp (-(q n : ℝ) * (#T : ℝ) / 2) * (n : ℝ)
    have hE_lo : (n : ℝ) * R ^ (-(1 / 8 : ℝ)) ≤ E := by
      have hexp_lo : R ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(q n : ℝ) * (#T : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos hR_pos]; exact Real.exp_le_exp.mpr (by linarith)
      simpa [E, mul_comm] using mul_le_mul_of_nonneg_left hexp_lo hn_pos.le
    have htlog_le : (#T : ℝ) * Real.log (n : ℝ) ≤ (1 / 150 : ℝ) * E := by
      have hlogR := (div_lt_iff₀ (Real.rpow_pos_of_pos hR_pos _)).mp hR_small
      have hnq_eq : (n : ℝ) * (q n : ℝ) = R * Real.log (n : ℝ) :=
        (div_mul_cancel₀ ((n : ℝ) * (q n : ℝ)) hlog_pos.ne').symm
      have h1 : ((#T : ℝ) * Real.log (n : ℝ) * R) * (q n : ℝ) ≤
          ((1 / 150 : ℝ) * (n : ℝ) * R ^ (7 / 8 : ℝ)) * (q n : ℝ) := by
        have hmul1 : ((#T : ℝ) * Real.log (n : ℝ) * R) * (q n : ℝ) =
            ((q n : ℝ) * (#T : ℝ)) * ((n : ℝ) * (q n : ℝ)) := by rw [hnq_eq]; ring
        rw [hmul1]
        have hnq_nn : 0 ≤ (n : ℝ) * (q n : ℝ) := mul_nonneg hn_pos.le (q n).2.1
        have hle := mul_le_mul_of_nonneg_right (hqt_ω.trans hω_le) hnq_nn
        have hle2 := mul_le_mul_of_nonneg_right
          (by linarith : (1 / 4 : ℝ) * Real.log R ≤ (1 / 150 : ℝ) * R ^ (7 / 8 : ℝ)) hnq_nn
        linarith
      have h2 := (le_div_iff₀ hR_pos).mpr (le_of_mul_le_mul_right h1 hq_pos)
      refine h2.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hE_lo (by positivity)))
      calc
        (1 / 150 : ℝ) * (n : ℝ) * R ^ (7 / 8 : ℝ) / R
          = (1 / 150 : ℝ) * (n : ℝ) * (R ^ (7 / 8 : ℝ) / R ^ (1 : ℝ)) := by
            rw [mul_div_assoc, Real.rpow_one]
        _ = (1 / 150 : ℝ) * ((n : ℝ) * R ^ (-(1 / 8 : ℝ))) := by
            rw [← Real.rpow_sub hR_pos, mul_assoc]; congr 3; norm_num
    have hclog_le : (c + 1) * Real.log (n : ℝ) ≤ (1 / 150 : ℝ) * E := by
      have hE_n78 : (n : ℝ) ^ (7 / 8 : ℝ) ≤ E := by
        have hr1 := Real.rpow_le_rpow_of_nonpos hR_pos hR_le_n (by norm_num : -(1 / 8 : ℝ) ≤ 0)
        calc
          (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
          _ = (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_one]
          _ ≤ (n : ℝ) * R ^ (-(1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hr1 hn_pos.le
          _ ≤ E := hE_lo
      have hl := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hn_small
      have hm := mul_le_mul_of_nonneg_left hl.le (by positivity : 0 ≤ c + 1)
      have hs : (c + 1) * (1 / (150 * (c + 1)) * (n : ℝ) ^ (7 / 8 : ℝ)) =
          (1 / 150 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) := by field_simp [(by positivity : (c + 1 : ℝ) ≠ 0)]
      linarith
    have ht_le : (#T : ℝ) ≤ (1 / 10 : ℝ) * E := by
      have : (#T : ℝ) * 1 ≤ (#T : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg #T)
      linarith [Real.exp_pos (-(q n : ℝ) * (#T : ℝ) / 2)]
    set L : ℝ := E - (#T : ℝ)
    have hcov : {G : SimpleGraph (Fin n) |
        (#(extNeighbors G T) : ℝ) < (1 - Real.exp (-(q n : ℝ) * (#T : ℝ) / 2)) * (n : ℝ)} ⊆
        {G | L ≤ (((n - #T) - #(extNeighbors G T) : ℕ) : ℝ)} := by
      intro G hG; simp only [Set.mem_ofPred_eq] at hG ⊢
      have hcard_le : #(extNeighbors G T) ≤ n - #T := by
        have hc' := Finset.card_le_card (s := extNeighbors G T) (t := Finset.univ \ T) fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (mem_extNeighbors.mp hx).1⟩
        rwa [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_fin] at hc'
      rw [Nat.cast_sub hcard_le, Nat.cast_sub ((Finset.card_le_univ T).trans (by simp))]
      dsimp [L, E]; linarith
    have hmgf := measureReal_ge_le_exp_mgf_of_hasLaw_binomial
      (hasLaw_sub_card_extNeighbors_binomialRandom T (q n)) (L := L)
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have hμZ_le : ((σ (extNeighborProb (q n) #T) : ℝ) * ((n - #T : ℕ) : ℝ)) ≤ (2 / 3 : ℝ) * E := by
      have h1q : 1 - (q n : ℝ) ≤ Real.exp (-(q n : ℝ)) := by
        linarith [Real.add_one_le_exp (-(q n : ℝ))]
      have hpow_exp : (1 - (q n : ℝ)) ^ #T ≤
          Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(q n : ℝ) * (#T : ℝ) / 2) := by
        calc
          (1 - (q n : ℝ)) ^ #T
            ≤ (Real.exp (-(q n : ℝ))) ^ #T :=
              pow_le_pow_left₀ (sub_nonneg.mpr (q n).2.2) h1q #T
          _ = Real.exp ((#T : ℝ) * (-(q n : ℝ))) := (Real.exp_nat_mul (-(q n : ℝ)) #T).symm
          _ ≤ Real.exp (-(1 / 2 : ℝ) + (-(q n : ℝ) * (#T : ℝ) / 2)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(q n : ℝ) * (#T : ℝ) / 2) :=
              Real.exp_add _ _
      have hnt_le : ((n - #T : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n #T
      rw [coe_symm_eq, coe_extNeighborProb, sub_sub_cancel]
      exact (mul_le_mul hpow_exp hnt_le (Nat.cast_nonneg _) (by positivity)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hexp_mhalf (by positivity))
    have hpT : (G(Fin n, q n)).real {G | (#(extNeighbors G T) : ℝ) <
        (1 - Real.exp (-(q n : ℝ) * (#T : ℝ) / 2)) * (n : ℝ)} ≤
        Real.exp (-(1 / 75 : ℝ) * E) := by
      refine (measureReal_mono hcov (measure_ne_top _ _)).trans
        (hmgf.trans (Real.exp_le_exp.mpr ?_))
      have hm1 := mul_le_mul hμZ_le hexp_fifth
        (by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]) (by positivity)
      dsimp [L] at *; linarith
    calc
      Real.exp ((#T : ℝ) * Real.log (n : ℝ)) * (G(Fin n, q n)).real _
        ≤ Real.exp ((#T : ℝ) * Real.log (n : ℝ)) * Real.exp (-(1 / 75 : ℝ) * E) :=
          mul_le_mul_of_nonneg_left hpT (by positivity)
      _ ≤ Real.exp (-(c + 1) * Real.log (n : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(c + 1)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  · exact le_of_eq <| by
      calc
        (n : ℝ) * (n : ℝ) ^ (-(c + 1))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-c) := by rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- **Superpolynomial failure decay for `IsRegularGraph` under explicit slow growth**:
if `n⁻¹ log n ≪ q ≪ n^{-2/3}`, `ω₀ → ∞`, and `ω₀ ≤ (1 / 4) log (n q / log n)` eventually, then
`ℙ(¬IsRegularGraph n (q n) (ω₀ n) G) = n^{-ω(1)}`. -/
theorem isSuperpolyDecay_not_isRegularGraph_of_slowGrowth {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ω₀ : ℕ → ℝ} (hω_top : Tendsto ω₀ atTop atTop)
    (hω_slow : ∀ᶠ n : ℕ in atTop,
      ω₀ n ≤ (1 / 4 : ℝ) * Real.log ((n : ℝ) * (q n : ℝ) / Real.log (n : ℝ))) :
    IsSuperpolyDecay (fun n : ℕ ↦
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) | ¬ IsRegularGraph n (q n) (ω₀ n) G}) := by
  refine (((((isSuperpolyDecay_bad1 hlo).add (isSuperpolyDecay_bad2a hlo hhi hω_top)).add
    (isSuperpolyDecay_bad2b hhi hω_top)).add (isSuperpolyDecay_bad3 hlo)).add
    (isSuperpolyDecay_bad4 hlo hω_slow)).of_eventually_abs_le
    (Eventually.of_forall fun n ↦ ?_)
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)
      measureReal_nonneg) measureReal_nonneg) measureReal_nonneg)]
  let B₁ : Set (SimpleGraph (Fin n)) := {G | (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 < (cliqueNum 3 G : ℝ)}
  let B₂ : Set (SimpleGraph (Fin n)) :=
    {G | ∃ x : Fin n, ω₀ n * Real.log (n : ℝ) < ((G.induce (G.neighborSet x)).edgeSet.ncard : ℝ)}
  let B₃ : Set (SimpleGraph (Fin n)) :=
    {G | ∃ x y : Fin n, x ≠ y ∧ ω₀ n < ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ)}
  let B₄ : Set (SimpleGraph (Fin n)) :=
    {G | ∃ T : Finset (Fin n), (#T : ℝ) ≤ 1 / (q n : ℝ) ∧
      ¬ ((n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#(extNeighbors G T) : ℝ) ∧
        (#(extNeighbors G T) : ℝ) ≤ 3 * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2)}
  let B₅ : Set (SimpleGraph (Fin n)) :=
    {G | ∃ T : Finset (Fin n), 1 ≤ (q n : ℝ) * (#T : ℝ) ∧ (q n : ℝ) * (#T : ℝ) ≤ ω₀ n ∧
      (#(extNeighbors G T) : ℝ) < (1 - Real.exp (-(q n : ℝ) * (#T : ℝ) / 2)) * (n : ℝ)}
  have hcov : {G : SimpleGraph (Fin n) | ¬ IsRegularGraph n (q n) (ω₀ n) G} ⊆
      (((B₁ ∪ B₂) ∪ B₃) ∪ B₄) ∪ B₅ := by
    intro G hG
    rw [Set.mem_ofPred_eq, isRegularGraph_def] at hG
    simp only [B₁, B₂, B₃, B₄, B₅, Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    exact hG ⟨hnot.1.1.1.1, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2⟩
  have hm0 := measureReal_mono hcov (measure_ne_top (G(Fin n, q n)) _)
  have hm1 := measureReal_union_le (((B₁ ∪ B₂) ∪ B₃) ∪ B₄) B₅ (μ := G(Fin n, q n))
  have hm2 := measureReal_union_le ((B₁ ∪ B₂) ∪ B₃) B₄ (μ := G(Fin n, q n))
  have hm3 := measureReal_union_le (B₁ ∪ B₂) B₃ (μ := G(Fin n, q n))
  have hm4 := measureReal_union_le B₁ B₂ (μ := G(Fin n, q n))
  linarith

/-- **Superpolynomial failure decay for `IsRegularGraph` at `regularScale q`**:
throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}`,
`ℙ(¬IsRegularGraph n (q n) (regularScale q n) G) = n^{-ω(1)}`. -/
theorem isSuperpolyDecay_not_isRegularGraph {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    IsSuperpolyDecay (fun n : ℕ ↦
      (G(Fin n, q n)).real
        {G : SimpleGraph (Fin n) | ¬ IsRegularGraph n (q n) (regularScale q n) G}) := by
  obtain ⟨htop, _, _, hslow⟩ := regularScale_spec hlo hhi
  exact isSuperpolyDecay_not_isRegularGraph_of_slowGrowth hlo hhi htop hslow

/-- **With-high-probability pseudorandom regularity**: throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}`,
`IsRegularGraph n (q n) (regularScale q n)` holds with high probability in `G(Fin n, q n)`. -/
theorem whpBinomialRandom_isRegularGraph {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    WhpBinomialRandom q (fun n G ↦ IsRegularGraph n (q n) (regularScale q n) G) :=
  (whpBinomialRandom_iff_tendsto_compl_zero q _).mpr
    (isSuperpolyDecay_not_isRegularGraph hlo hhi).tendsto_zero

/-- Concrete joint-regime witness: `IsRegularGraph` holds with high probability along
`witnessProb` (`q(n) = n^{-4/5}`). -/
theorem whpBinomialRandom_isRegularGraph_witnessProb :
    WhpBinomialRandom witnessProb
      (fun n G ↦ IsRegularGraph n (witnessProb n) (regularScale witnessProb n) G) :=
  whpBinomialRandom_isRegularGraph inv_mul_log_isLittleO_witnessProb
    witnessProb_isLittleO_rpow_neg_two_thirds

end Papers.arxiv_2405_13914
