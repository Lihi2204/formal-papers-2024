module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v1),
   https://arxiv.org/abs/2404.05733v1, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.StratifiedMinimax
public import PaperLib.Analysis.Real.NikeExtrema
public import PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 2 Preliminaries, Repaired Theorems, and Errata (`arXiv:2404.05733v1`)

This module formalizes Section 2 of Banjac, Malešević, Mićović, Mihailović, and Savatović
(`arXiv:2404.05733v1`), covering:

1. **Refutations of the literal open-interval minimax claims**: explicit piecewise
   families `counterexampleThm7` and `counterexampleThm7'` (with exact right-endpoint limits
   `counterexampleThm7Boundary` and `counterexampleThm7'Boundary` across all of `Set.Ioi 0`)
   satisfying every literal hypothesis of the stated increasing and decreasing minimax theorems,
   while admitting no equioscillating minimax parameter `p₀ ∈ Set.Ioi 0`.
2. **Repaired minimax theorems and non-vacuity**: `theorem7_repaired` and `theorem7'_repaired`
   delegating to `PaperLib.Analysis.Real.StratifiedMinimax`, together with concrete non-vacuity
   witnesses in `stratifiedMinimax_repaired_nonvacuous`.
3. **Nike and Second Nike theorems on `(0, c)`**: `nike_theorem_of_zero` and
   `second_nike_theorem_of_zero` wrapping `PaperLib.Analysis.Real.NikeExtrema`.
4. **Section 2.2 MTP tools and typographical errata**: `table1_product_to_sum`,
   `lemma1_mtp_tejlor`, `eq2_literal_sign_false`, and `eq_star_literal_strict_false`.

## Main declarations

* `Papers.arxiv_2404_05733.counterexampleThm7`,
  `Papers.arxiv_2404_05733.counterexampleThm7Boundary`,
  `Papers.arxiv_2404_05733.theorem7_literal_false`:
  refutation of literal open-`(c, d)` Theorem 7.
* `Papers.arxiv_2404_05733.counterexampleThm7'`,
  `Papers.arxiv_2404_05733.counterexampleThm7'Boundary`,
  `Papers.arxiv_2404_05733.theorem7'_literal_false`:
  refutation of literal open-`(c, d)` Theorem 7'.
* `Papers.arxiv_2404_05733.theorem7_repaired`,
  `Papers.arxiv_2404_05733.theorem7'_repaired`,
  `Papers.arxiv_2404_05733.stratifiedMinimax_repaired_nonvacuous`: repaired minimax theorems and
  concrete non-vacuity witnesses.
* `Papers.arxiv_2404_05733.nike_theorem_of_zero`,
  `Papers.arxiv_2404_05733.second_nike_theorem_of_zero`: Nike and Second Nike theorems on
  `(0, c)`.
* `Papers.arxiv_2404_05733.table1_product_to_sum`,
  `Papers.arxiv_2404_05733.eq2_literal_sign_false`,
  `Papers.arxiv_2404_05733.lemma1_mtp_tejlor`,
  `Papers.arxiv_2404_05733.eq_star_literal_strict_false`: Section 2.2 results and errata.

## Source correspondence

* `arXiv.TeX` (`arXiv:2404.05733v1`):
  * Theorem 7 (`\label{Existence_and_Uniqueness}`, lines 211–239):
    `theorem7_literal_false`, `theorem7_repaired`
  * Theorem 7' (lines 246–272): `theorem7'_literal_false`, `theorem7'_repaired`
  * Theorem 8 (`\label{nike_theorem}`, lines 275–297) & Remark 1 (lines 340–342):
    `nike_theorem_of_zero`
  * Second Nike Theorem (lines 302–338) & Remark 1 (lines 340–342):
    `second_nike_theorem_of_zero`
  * Table 1 (lines 399–444): `table1_product_to_sum`
  * Eq. (2) (`\label{MTP_function_2}`, lines 449–473): `eq2_literal_sign_false`
  * Lemma 1 (`\label{mtp_tejlor}`, lines 504–565): `lemma1_mtp_tejlor`
  * Eq. `(*)` (lines 572–584): `eq_star_literal_strict_false`

## Formalization Notes

* **Open-interval minimax formulation (irreparable without added closed-interval hypotheses)**:
  Theorem 7 and Theorem 7' require parameterwise continuity of `φ p x` and `φ_b p` only on open
  `(c, d)`, omit boundary comparisons between `|φ_c|, |φ_d|` and `φ_b`, and claim uniqueness over
  all `p ∈ ℝ⁺`. Both fail on `counterexampleThm7` and `counterexampleThm7'`.
* **Typographical discrepancies in Section 2.2**: Eq. (2) and Eq. `(*)` misprint `(q_i - r_i - 2k)x`
  in place of `(q_i + r_i - 2k)x`; Eq. `(*)` additionally writes `T(x)` in place of `T(t)`, writes
  strict `>` / `<` where equality holds at `t = 0`, and omits Lemma 1's sign/radius conditions.
-/

public section

namespace Papers.arxiv_2404_05733

open Filter Real Set
open scoped Topology

/-! ### 1. Elementary extremum and piecewise helpers -/

private lemma quad_not_isLocalExtr_of_ne {f : ℝ → ℝ} {A t u : ℝ} (hA : 0 < A) (hut : u ≠ t)
    (hquad : ∀ x : ℝ, f x - f t = A * (x - t) ^ 2) : ¬ IsLocalExtr f u := by
  intro hex
  have habs_pos : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr hut.symm)
  rcases hex with hu_min | hu_max
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hu_min
    let r : ℝ := min (1 / 2) (δ / (2 * |t - u|))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_lt : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let z : ℝ := u + r * (t - u)
    have hz_dist : dist z u < δ := by
      rw [Real.dist_eq, show z - u = r * (t - u) by dsimp [z]; ring, abs_mul,
        abs_of_pos hr_pos]
      calc r * |t - u| ≤ (δ / (2 * |t - u|)) * |t - u| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) habs_pos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    have h1 : (z - t) ^ 2 = (1 - r) ^ 2 * (u - t) ^ 2 := by dsimp [z]; ring
    have h2 : (1 - r) ^ 2 < 1 := by nlinarith
    have hle : f u ≤ f z := hδ hz_dist
    have hneg : f z - f u = A * ((1 - r) ^ 2 - 1) * (u - t) ^ 2 := by
      have hz := hquad z; have hu := hquad u; rw [h1] at hz; linarith
    have hpos_sq : 0 < (u - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hut)
    have hlt_zero : A * ((1 - r) ^ 2 - 1) * (u - t) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (sub_neg.mpr h2)) hpos_sq
    linarith
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hu_max
    let r : ℝ := δ / (2 * |t - u|)
    have hr_pos : 0 < r := by positivity
    let z : ℝ := u - r * (t - u)
    have hz_dist : dist z u < δ := by
      rw [Real.dist_eq, show z - u = -(r * (t - u)) by dsimp [z]; ring, abs_neg, abs_mul,
        abs_of_pos hr_pos]
      calc r * |t - u| = δ / 2 := by dsimp [r]; field_simp
        _ < δ := half_lt_self hδ_pos
    have h1 : (z - t) ^ 2 = (1 + r) ^ 2 * (u - t) ^ 2 := by dsimp [z]; ring
    have h2 : 1 < (1 + r) ^ 2 := by nlinarith
    have hle : f z ≤ f u := hδ hz_dist
    have hpos : f z - f u = A * ((1 + r) ^ 2 - 1) * (u - t) ^ 2 := by
      have hz := hquad z; have hu := hquad u; rw [h1] at hz; linarith
    have hpos_sq : 0 < (u - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hut)
    have hgt_zero : 0 < A * ((1 + r) ^ 2 - 1) * (u - t) ^ 2 :=
      mul_pos (mul_pos hA (sub_pos.mpr h2)) hpos_sq
    linarith

private lemma strictMono_not_isLocalExtr {f : ℝ → ℝ} (hf : StrictMono f) (u : ℝ) :
    ¬ IsLocalExtr f u := by
  intro hex
  rcases hex with hmin | hmax
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmin
    have hdist : dist (u - δ / 2) u < δ := by
      rw [Real.dist_eq, show u - δ / 2 - u = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    exact absurd (hf (by linarith : u - δ / 2 < u)) (not_lt_of_ge (hδ hdist))
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmax
    have hdist : dist (u + δ / 2) u < δ := by
      rw [Real.dist_eq, show u + δ / 2 - u = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    exact absurd (hf (by linarith : u < u + δ / 2)) (not_lt_of_ge (hδ hdist))

private lemma quad_unique_min_Ioo {f : ℝ → ℝ} {A : ℝ} (hA : 1 / 2 < A)
    (hf : ∀ x : ℝ, f x = -x + A * x ^ 2) :
    let t : ℝ := 1 / (2 * A)
    t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsLocalMin f t ∧
      (∀ u ∈ Set.Ioo 0 1, IsLocalExtr f u → u = t) ∧ f t = -1 / (4 * A) := by
  intro t
  have hA0 : 0 < A := by linarith
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [t]; positivity, by dsimp [t]; rw [div_lt_one (by linarith)]; linarith⟩
  have hquad : ∀ x : ℝ, f x - f t = A * (x - t) ^ 2 := fun x ↦ by
    rw [hf x, hf t]; dsimp [t]; field_simp; ring
  have hmin : IsLocalMin f t := Filter.Eventually.of_forall fun x ↦ by
    linarith [hquad x, mul_nonneg hA0.le (sq_nonneg (x - t))]
  have hextr : ∀ u ∈ Set.Ioo 0 1, IsLocalExtr f u → u = t := fun u _ hexu ↦
    by_contra fun hut ↦ quad_not_isLocalExtr_of_ne hA0 hut hquad hexu
  have hval : f t = -1 / (4 * A) := by
    rw [hf t]; dsimp [t]; field_simp; ring
  exact ⟨ht_mem, hmin, hextr, hval⟩

private lemma quad_right_neg_Ioo {f : ℝ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hf : ∀ x : ℝ, f x = -x + A * x ^ 2) :
    ∃ δ > 0, (0 : ℝ) + δ ≤ 1 ∧ ∀ x ∈ Set.Ioo 0 (0 + δ), f x < 0 := by
  have hA0 : 0 < A := by linarith
  refine ⟨1 / A, by positivity, ?_, fun x hx ↦ ?_⟩
  · rw [zero_add, div_le_one hA0]; exact hA
  · simp only [zero_add] at hx
    have hlt : A * x < 1 := by
      calc A * x < A * (1 / A) := mul_lt_mul_of_pos_left hx.2 hA0
        _ = 1 := mul_one_div_cancel hA0.ne'
    rw [hf x]; nlinarith [hx.1]

/-! ### 2. Counterexamples and refutations of the literal open-interval minimax theorems -/

/-- Piecewise counterexample family `φ p x` on `(0, 1)` refuting the literal open-`(c, d)`
formulation of the increasing stratified minimax theorem. -/
noncomputable def counterexampleThm7 (p x : ℝ) : ℝ :=
  if p ≤ 1 then (p - 2) * x * (1 - x)
  else if p < 2 then -x + (p + 9) * x ^ 2
  else (p + 9) * x

/-- Definitional expansion of `counterexampleThm7`. -/
theorem counterexampleThm7_def :
    counterexampleThm7 = fun p x ↦
      if p ≤ 1 then (p - 2) * x * (1 - x)
      else if p < 2 then -x + (p + 9) * x ^ 2
      else (p + 9) * x := by
  rfl

/-- Pointwise evaluation of `counterexampleThm7`. -/
@[simp]
theorem counterexampleThm7_apply (p x : ℝ) :
    counterexampleThm7 p x =
      if p ≤ 1 then (p - 2) * x * (1 - x)
      else if p < 2 then -x + (p + 9) * x ^ 2
      else (p + 9) * x := by
  rfl

/-- Exact right-endpoint limit `x ↦ 1⁻` of `counterexampleThm7 p` across all `p ∈ Set.Ioi 0`. -/
noncomputable def counterexampleThm7Boundary (p : ℝ) : ℝ :=
  if p ≤ 1 then 0 else if p < 2 then p + 8 else p + 9

/-- Definitional expansion of `counterexampleThm7Boundary`. -/
theorem counterexampleThm7Boundary_def :
    counterexampleThm7Boundary = fun p ↦ if p ≤ 1 then 0 else if p < 2 then p + 8 else p + 9 := by
  rfl

/-- Pointwise evaluation of `counterexampleThm7Boundary`. -/
@[simp]
theorem counterexampleThm7Boundary_apply (p : ℝ) :
    counterexampleThm7Boundary p = if p ≤ 1 then 0 else if p < 2 then p + 8 else p + 9 := by
  rfl

/-- Piecewise counterexample family `φ' p x` on `(0, 1)` refuting the literal open-`(c, d)`
formulation of the decreasing stratified minimax theorem. -/
noncomputable def counterexampleThm7' (p x : ℝ) : ℝ :=
  if p ≤ 1 then (11 - p) * x
  else if p < 2 then -x + (11 - p) * x ^ 2
  else -(p - 1) * x * (1 - x)

/-- Definitional expansion of `counterexampleThm7'`. -/
theorem counterexampleThm7'_def :
    counterexampleThm7' = fun p x ↦
      if p ≤ 1 then (11 - p) * x
      else if p < 2 then -x + (11 - p) * x ^ 2
      else -(p - 1) * x * (1 - x) := by
  rfl

/-- Pointwise evaluation of `counterexampleThm7'`. -/
@[simp]
theorem counterexampleThm7'_apply (p x : ℝ) :
    counterexampleThm7' p x =
      if p ≤ 1 then (11 - p) * x
      else if p < 2 then -x + (11 - p) * x ^ 2
      else -(p - 1) * x * (1 - x) := by
  rfl

/-- Exact right-endpoint limit `x ↦ 1⁻` of `counterexampleThm7' p` across all `p ∈ Set.Ioi 0`. -/
noncomputable def counterexampleThm7'Boundary (p : ℝ) : ℝ :=
  if p ≤ 1 then 11 - p else if p < 2 then 10 - p else 0

/-- Definitional expansion of `counterexampleThm7'Boundary`. -/
theorem counterexampleThm7'Boundary_def :
    counterexampleThm7'Boundary = fun p ↦
      if p ≤ 1 then 11 - p else if p < 2 then 10 - p else 0 := by
  rfl

/-- Pointwise evaluation of `counterexampleThm7'Boundary`. -/
@[simp]
theorem counterexampleThm7'Boundary_apply (p : ℝ) :
    counterexampleThm7'Boundary p =
      if p ≤ 1 then 11 - p else if p < 2 then 10 - p else 0 := by
  rfl

private lemma counterexampleThm7_continuous (p : ℝ) : Continuous (counterexampleThm7 p) := by
  by_cases hp1 : p ≤ 1
  · rw [show counterexampleThm7 p = fun x ↦ (p - 2) * x * (1 - x) by ext x; simp [hp1]]
    exact (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
  · by_cases hp2 : p < 2
    · rw [show counterexampleThm7 p = fun x ↦ -x + (p + 9) * x ^ 2 by ext x; simp [hp1, hp2]]
      exact continuous_neg.add (continuous_const.mul (continuous_pow 2))
    · rw [show counterexampleThm7 p = fun x ↦ (p + 9) * x by ext x; simp [hp1, hp2]]
      exact continuous_const.mul continuous_id

private lemma counterexampleThm7'_continuous (p : ℝ) : Continuous (counterexampleThm7' p) := by
  by_cases hp1 : p ≤ 1
  · rw [show counterexampleThm7' p = fun x ↦ (11 - p) * x by ext x; simp [hp1]]
    exact continuous_const.mul continuous_id
  · by_cases hp2 : p < 2
    · rw [show counterexampleThm7' p = fun x ↦ -x + (11 - p) * x ^ 2 by ext x; simp [hp1, hp2]]
      exact continuous_neg.add (continuous_const.mul (continuous_pow 2))
    · rw [show counterexampleThm7' p = fun x ↦ -(p - 1) * x * (1 - x) by ext x; simp [hp1, hp2]]
      exact (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)

/-- Refutation of the literal open-`(c, d)` increasing stratified minimax theorem:
`counterexampleThm7` and `counterexampleThm7Boundary` satisfy every stated hypothesis on
`(a, b) = (0, 1)` and `(c, d) = (1, 2)` (including endpoint limits on all of `Set.Ioi 0`), yet no
`p₀ ∈ Set.Ioi 0` solves `|φ p₀ t₀| = φ_b p₀` with a unique interior local extremum `t₀`. -/
theorem theorem7_literal_false :
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 2
    let φ := counterexampleThm7
    let φ_b := counterexampleThm7Boundary
    a < b ∧ 0 < c ∧ c < d ∧
    (∀ p ∈ Set.Ioi 0, ContinuousOn (φ p) (Set.Ioo a b)) ∧
    IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b) ∧
    (∀ p ∈ Set.Ioi 0, Tendsto (φ p) (𝓝[>] a) (𝓝 0)) ∧
    (∀ p ∈ Set.Ioi 0, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p))) ∧
    (∀ x ∈ Set.Ioo a b, φ c x < 0) ∧
    (∀ x ∈ Set.Ioo a b, 0 < φ d x) ∧
    Tendsto (φ c) (𝓝[>] a) (𝓝 0) ∧
    Tendsto (φ c) (𝓝[<] b) (𝓝 0) ∧
    Tendsto (φ d) (𝓝[>] a) (𝓝 0) ∧
    Tendsto (φ d) (𝓝[<] b) (𝓝 (φ_b d)) ∧
    0 < φ_b d ∧
    (∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Ioo c d)) ∧
    ContinuousOn φ_b (Set.Ioo c d) ∧
    (∀ p ∈ Set.Ioo c d, ∃ δ > 0, a + δ ≤ b ∧ ∀ x ∈ Set.Ioo a (a + δ), φ p x < 0) ∧
    (∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t) ∧
    ¬ ∃ p₀ ∈ Set.Ioi 0, ∃ t₀ ∈ Set.Ioo a b,
      (IsLocalMin (φ p₀) t₀ ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧
      |φ p₀ t₀| = φ_b p₀ := by
  intro a b c d φ φ_b
  have ha0 : ∀ p : ℝ, Tendsto (φ p) (𝓝[>] 0) (𝓝 0) := fun p ↦ by
    have h0 : φ p 0 = 0 := by simp [φ]
    have ht : Tendsto (φ p) (𝓝[>] 0) (𝓝 (φ p 0)) :=
      ((counterexampleThm7_continuous p).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [h0] at ht
  have hb1 : ∀ p : ℝ, Tendsto (φ p) (𝓝[<] 1) (𝓝 (φ_b p)) := fun p ↦ by
    have h1 : φ p 1 = φ_b p := by simp [φ, φ_b]; split_ifs <;> ring
    have ht : Tendsto (φ p) (𝓝[<] 1) (𝓝 (φ p 1)) :=
      ((counterexampleThm7_continuous p).continuousAt (x := 1)).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [h1] at ht
  have hstrat : IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo 0 1) := by
    rw [isIncreasinglyStratified_iff]
    intro x hx p₁ hp₁ p₂ hp₂
    have hmono : ∀ (q₁ q₂ : ℝ), q₁ ∈ Set.Ioi 0 → q₂ ∈ Set.Ioi 0 → q₁ < q₂ →
        φ q₁ x < φ q₂ x := by
      intro q₁ q₂ hq₁ _ hq
      have hq₁_pos : 0 < q₁ := Set.mem_Ioi.mp hq₁
      dsimp [φ]; simp only [counterexampleThm7_apply]
      by_cases h11 : q₁ ≤ 1 <;> by_cases h21 : q₂ ≤ 1
      · simp only [h11, h21, ↓reduceIte]
        have : 0 < (q₂ - q₁) * x * (1 - x) :=
          mul_pos (mul_pos (sub_pos.mpr hq) hx.1) (sub_pos.mpr hx.2)
        linarith
      · by_cases h22 : q₂ < 2
        · simp only [h11, h21, h22, ↓reduceIte]
          have hpos1 : 0 < (q₁ + q₂ + 7) * x + (1 - q₁) :=
            add_pos_of_pos_of_nonneg (mul_pos (by linarith) hx.1) (by linarith)
          have : 0 < x * ((q₁ + q₂ + 7) * x + (1 - q₁)) := mul_pos hx.1 hpos1
          linarith
        · simp only [h11, h21, h22, ↓reduceIte]
          have hpos2 : 0 < (q₂ + 9) + (2 - q₁) * (1 - x) :=
            add_pos_of_pos_of_nonneg (by linarith)
              (mul_nonneg (by linarith) (sub_nonneg.mpr hx.2.le))
          have : 0 < x * ((q₂ + 9) + (2 - q₁) * (1 - x)) := mul_pos hx.1 hpos2
          linarith
      · linarith
      · by_cases h12 : q₁ < 2 <;> by_cases h22 : q₂ < 2
        · simp only [h11, h12, h21, h22, ↓reduceIte]
          have : 0 < (q₂ - q₁) * x ^ 2 := mul_pos (sub_pos.mpr hq) (sq_pos_of_pos hx.1)
          linarith
        · simp only [h11, h12, h21, h22, ↓reduceIte]
          have h1 : (q₁ + 9) * x < q₁ + 9 := by
            simpa using mul_lt_mul_of_pos_left hx.2 (by linarith : 0 < q₁ + 9)
          have : 0 < x * ((q₂ + 10) - (q₁ + 9) * x) := mul_pos hx.1 (by linarith)
          linarith
        · linarith
        · simp only [h11, h12, h21, h22, ↓reduceIte]
          have : 0 < (q₂ - q₁) * x := mul_pos (sub_pos.mpr hq) hx.1
          linarith
    refine ⟨fun h ↦ hmono p₁ p₂ hp₁ hp₂ h, fun h ↦ ?_⟩
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (hmono p₂ p₁ hp₂ hp₁ hgt)) (lt_irrefl _)
  have hfc_neg : ∀ x ∈ Set.Ioo 0 1, φ 1 x < 0 := fun x hx ↦ by
    simp only [φ, counterexampleThm7_apply, le_refl, ↓reduceIte]; nlinarith [hx.1, hx.2]
  have hfd_pos : ∀ x ∈ Set.Ioo 0 1, 0 < φ 2 x := fun x hx ↦ by
    simp only [φ, counterexampleThm7_apply, show ¬((2 : ℝ) ≤ 1) by norm_num,
      show ¬((2 : ℝ) < 2) by norm_num, ↓reduceIte]
    nlinarith [hx.1]
  have hφb_d : φ_b 2 = 11 := by simp [φ_b]; norm_num
  have hcont_p : ∀ x ∈ Set.Ioo 0 1, ContinuousOn (fun p ↦ φ p x) (Set.Ioo 1 2) := fun x _ ↦
    ((continuous_const.add ((continuous_id.add continuous_const).mul
      continuous_const) : Continuous fun p : ℝ ↦ -x + (p + 9) * x ^ 2).continuousOn).congr
      fun p hp ↦ by simp [φ, not_le.mpr hp.1, hp.2]
  have hcont_b : ContinuousOn φ_b (Set.Ioo 1 2) :=
    ((continuous_id.add continuous_const : Continuous fun p : ℝ ↦ p + 8).continuousOn).congr
      fun p hp ↦ by simp [φ_b, not_le.mpr hp.1, hp.2]
  have hc_right : ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∃ δ > 0, 0 + δ ≤ 1 ∧
      ∀ x ∈ Set.Ioo 0 (0 + δ), φ p x < 0 := fun p hp ↦
    quad_right_neg_Ioo (f := φ p) (A := p + 9) (by linarith [hp.1]) fun x ↦ by
      simp [φ, not_le.mpr hp.1, hp.2]
  have hd_extr : ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∃ t ∈ Set.Ioo 0 1,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p) u → u = t := fun p hp ↦ by
    obtain ⟨ht, hmin, hextr, _⟩ := quad_unique_min_Ioo (f := φ p) (A := p + 9)
      (by linarith [hp.1]) fun x ↦ by simp [φ, not_le.mpr hp.1, hp.2]
    exact ⟨_, ht, hmin, hextr⟩
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun p _ ↦ (counterexampleThm7_continuous p).continuousOn,
    hstrat, fun p _ ↦ ha0 p, fun p _ ↦ hb1 p, hfc_neg, hfd_pos,
    ha0 1, by simpa [φ_b] using hb1 1, ha0 2, hb1 2,
    by rw [hφb_d]; norm_num, hcont_p, hcont_b, hc_right, hd_extr, ?_⟩
  rintro ⟨p₀, hp₀, t₀, ht₀, ⟨hmin₀, hextr₀⟩, heq₀⟩
  by_cases hp1 : p₀ ≤ 1
  · have hmin_half : IsLocalMin (φ p₀) (1 / 2) := Filter.Eventually.of_forall fun x ↦ by
      simp only [φ, counterexampleThm7_apply, hp1, ↓reduceIte]
      linarith [mul_nonneg (by linarith : 0 ≤ 2 - p₀) (sq_nonneg (x - 1 / 2))]
    rw [← hextr₀ (1 / 2) (by norm_num) (Or.inl hmin_half)] at heq₀
    have hval : φ p₀ (1 / 2) = (p₀ - 2) / 4 := by
      simp only [φ, counterexampleThm7_apply, hp1, ↓reduceIte]; ring
    have hbd : φ_b p₀ = 0 := by simp [φ_b, hp1]
    rw [abs_of_neg (by rw [hval]; linarith), hval, hbd] at heq₀
    linarith
  · push Not at hp1
    by_cases hp2 : p₀ < 2
    · obtain ⟨_, hmin_c, _, hval⟩ := quad_unique_min_Ioo (f := φ p₀) (A := p₀ + 9)
        (by linarith) fun x ↦ by simp [φ, not_le.mpr hp1, hp2]
      rw [← hextr₀ _ ⟨div_pos zero_lt_one (by linarith),
        by rw [div_lt_one (by linarith)]; linarith⟩ (Or.inl hmin_c)] at heq₀
      have hneg : φ p₀ (1 / (2 * (p₀ + 9))) < 0 := by
        rw [hval]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
      have hbd : φ_b p₀ = p₀ + 8 := by simp [φ_b, not_le.mpr hp1, hp2]
      have hlt_one : 1 / (4 * (p₀ + 9)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      rw [abs_of_neg hneg, hval, hbd, neg_div, neg_neg] at heq₀
      linarith
    · have hmono : StrictMono (φ p₀) := fun x y hxy ↦ by
        simp only [φ, counterexampleThm7_apply, not_le.mpr hp1, hp2, ↓reduceIte]
        exact mul_lt_mul_of_pos_left hxy (by linarith)
      exact strictMono_not_isLocalExtr hmono t₀ (Or.inl hmin₀)

/-- Refutation of the literal open-`(c, d)` decreasing stratified minimax theorem:
`counterexampleThm7'` and `counterexampleThm7'Boundary` satisfy every stated hypothesis on
`(a, b) = (0, 1)` and `(c, d) = (1, 2)` (including endpoint limits on all of `Set.Ioi 0`), yet no
`p₀ ∈ Set.Ioi 0` solves `|φ p₀ t₀| = φ_b p₀` with a unique interior local extremum `t₀`. -/
theorem theorem7'_literal_false :
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 2
    let φ := counterexampleThm7'
    let φ_b := counterexampleThm7'Boundary
    a < b ∧ 0 < c ∧ c < d ∧
    (∀ p ∈ Set.Ioi 0, ContinuousOn (φ p) (Set.Ioo a b)) ∧
    IsDecreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b) ∧
    (∀ p ∈ Set.Ioi 0, Tendsto (φ p) (𝓝[>] a) (𝓝 0)) ∧
    (∀ p ∈ Set.Ioi 0, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p))) ∧
    (∀ x ∈ Set.Ioo a b, 0 < φ c x) ∧
    (∀ x ∈ Set.Ioo a b, φ d x < 0) ∧
    Tendsto (φ c) (𝓝[>] a) (𝓝 0) ∧
    Tendsto (φ c) (𝓝[<] b) (𝓝 (φ_b c)) ∧
    0 < φ_b c ∧
    Tendsto (φ d) (𝓝[>] a) (𝓝 0) ∧
    Tendsto (φ d) (𝓝[<] b) (𝓝 0) ∧
    (∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Ioo c d)) ∧
    ContinuousOn φ_b (Set.Ioo c d) ∧
    (∀ p ∈ Set.Ioo c d, ∃ δ > 0, a + δ ≤ b ∧ ∀ x ∈ Set.Ioo a (a + δ), φ p x < 0) ∧
    (∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t) ∧
    ¬ ∃ p₀ ∈ Set.Ioi 0, ∃ t₀ ∈ Set.Ioo a b,
      (IsLocalMin (φ p₀) t₀ ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧
      |φ p₀ t₀| = φ_b p₀ := by
  intro a b c d φ φ_b
  have ha0 : ∀ p : ℝ, Tendsto (φ p) (𝓝[>] 0) (𝓝 0) := fun p ↦ by
    have h0 : φ p 0 = 0 := by simp [φ]
    have ht : Tendsto (φ p) (𝓝[>] 0) (𝓝 (φ p 0)) :=
      ((counterexampleThm7'_continuous p).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [h0] at ht
  have hb1 : ∀ p : ℝ, Tendsto (φ p) (𝓝[<] 1) (𝓝 (φ_b p)) := fun p ↦ by
    have h1 : φ p 1 = φ_b p := by simp [φ, φ_b]; split_ifs <;> ring
    have ht : Tendsto (φ p) (𝓝[<] 1) (𝓝 (φ p 1)) :=
      ((counterexampleThm7'_continuous p).continuousAt (x := 1)).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [h1] at ht
  have hstrat : IsDecreasinglyStratified φ (Set.Ioi 0) (Set.Ioo 0 1) := by
    rw [isDecreasinglyStratified_iff]
    intro x hx p₁ hp₁ p₂ hp₂
    have hanti : ∀ (q₁ q₂ : ℝ), q₁ ∈ Set.Ioi 0 → q₂ ∈ Set.Ioi 0 → q₁ < q₂ →
        φ q₂ x < φ q₁ x := by
      intro q₁ q₂ _ _ hq
      dsimp [φ]; simp only [counterexampleThm7'_apply]
      by_cases h11 : q₁ ≤ 1 <;> by_cases h21 : q₂ ≤ 1
      · simp only [h11, h21, ↓reduceIte]
        have : 0 < (q₂ - q₁) * x := mul_pos (sub_pos.mpr hq) hx.1
        linarith
      · by_cases h22 : q₂ < 2
        · simp only [h11, h21, h22, ↓reduceIte]
          have h1 : (11 - q₂) * x < 11 - q₂ := by
            simpa using mul_lt_mul_of_pos_left hx.2 (by linarith : 0 < 11 - q₂)
          have : 0 < x * ((12 - q₁) - (11 - q₂) * x) := mul_pos hx.1 (by linarith)
          linarith
        · simp only [h11, h21, h22, ↓reduceIte]
          have : 0 < (11 - q₁) * x := mul_pos (by linarith) hx.1
          have : 0 < (q₂ - 1) * x * (1 - x) :=
            mul_pos (mul_pos (by linarith) hx.1) (sub_pos.mpr hx.2)
          linarith
      · linarith
      · by_cases h12 : q₁ < 2 <;> by_cases h22 : q₂ < 2
        · simp only [h11, h12, h21, h22, ↓reduceIte]
          have : 0 < (q₂ - q₁) * x ^ 2 := mul_pos (sub_pos.mpr hq) (sq_pos_of_pos hx.1)
          linarith
        · simp only [h11, h12, h21, h22, ↓reduceIte]
          have h1 : 0 ≤ (q₂ - 2) * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.mpr hx.2.le)
          have h2 : 0 < (10 - q₁) * x := mul_pos (by linarith) hx.1
          have : 0 < x * ((q₂ - 2) * (1 - x) + (10 - q₁) * x) := mul_pos hx.1 (by linarith)
          linarith
        · linarith
        · simp only [h11, h12, h21, h22, ↓reduceIte]
          have : 0 < (q₂ - q₁) * x * (1 - x) :=
            mul_pos (mul_pos (sub_pos.mpr hq) hx.1) (sub_pos.mpr hx.2)
          linarith
    refine ⟨fun h ↦ hanti p₁ p₂ hp₁ hp₂ h, fun h ↦ ?_⟩
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (hanti p₂ p₁ hp₂ hp₁ hgt)) (lt_irrefl _)
  have hfc_pos : ∀ x ∈ Set.Ioo 0 1, 0 < φ 1 x := fun x hx ↦ by
    simp only [φ, counterexampleThm7'_apply, le_refl, ↓reduceIte]; nlinarith [hx.1]
  have hfd_neg : ∀ x ∈ Set.Ioo 0 1, φ 2 x < 0 := fun x hx ↦ by
    simp only [φ, counterexampleThm7'_apply, show ¬((2 : ℝ) ≤ 1) by norm_num,
      show ¬((2 : ℝ) < 2) by norm_num, ↓reduceIte]
    nlinarith [hx.1, hx.2]
  have hφb_c : φ_b 1 = 10 := by simp [φ_b]; norm_num
  have hcont_p : ∀ x ∈ Set.Ioo 0 1, ContinuousOn (fun p ↦ φ p x) (Set.Ioo 1 2) := fun x _ ↦
    ((continuous_const.add ((continuous_const.sub continuous_id).mul
      continuous_const) : Continuous fun p : ℝ ↦ -x + (11 - p) * x ^ 2).continuousOn).congr
      fun p hp ↦ by simp [φ, not_le.mpr hp.1, hp.2]
  have hcont_b : ContinuousOn φ_b (Set.Ioo 1 2) :=
    ((continuous_const.sub continuous_id : Continuous fun p : ℝ ↦ 10 - p).continuousOn).congr
      fun p hp ↦ by simp [φ_b, not_le.mpr hp.1, hp.2]
  have hc_right : ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∃ δ > 0, 0 + δ ≤ 1 ∧
      ∀ x ∈ Set.Ioo 0 (0 + δ), φ p x < 0 := fun p hp ↦
    quad_right_neg_Ioo (f := φ p) (A := 11 - p) (by linarith [hp.2]) fun x ↦ by
      simp [φ, not_le.mpr hp.1, hp.2]
  have hd_extr : ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∃ t ∈ Set.Ioo 0 1,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p) u → u = t := fun p hp ↦ by
    obtain ⟨ht, hmin, hextr, _⟩ := quad_unique_min_Ioo (f := φ p) (A := 11 - p)
      (by linarith [hp.2]) fun x ↦ by simp [φ, not_le.mpr hp.1, hp.2]
    exact ⟨_, ht, hmin, hextr⟩
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun p _ ↦ (counterexampleThm7'_continuous p).continuousOn,
    hstrat, fun p _ ↦ ha0 p, fun p _ ↦ hb1 p, hfc_pos, hfd_neg,
    ha0 1, hb1 1, by rw [hφb_c]; norm_num, ha0 2, by simpa [φ_b] using hb1 2,
    hcont_p, hcont_b, hc_right, hd_extr, ?_⟩
  rintro ⟨p₀, hp₀, t₀, ht₀, ⟨hmin₀, hextr₀⟩, heq₀⟩
  by_cases hp1 : p₀ ≤ 1
  · have hmono : StrictMono (φ p₀) := fun x y hxy ↦ by
      simp only [φ, counterexampleThm7'_apply, hp1, ↓reduceIte]
      exact mul_lt_mul_of_pos_left hxy (by linarith)
    exact strictMono_not_isLocalExtr hmono t₀ (Or.inl hmin₀)
  · push Not at hp1
    by_cases hp2 : p₀ < 2
    · obtain ⟨_, hmin_c, _, hval⟩ := quad_unique_min_Ioo (f := φ p₀) (A := 11 - p₀)
        (by linarith) fun x ↦ by simp [φ, not_le.mpr hp1, hp2]
      rw [← hextr₀ _ ⟨div_pos zero_lt_one (by linarith),
        by rw [div_lt_one (by linarith)]; linarith⟩ (Or.inl hmin_c)] at heq₀
      have hneg : φ p₀ (1 / (2 * (11 - p₀))) < 0 := by
        rw [hval]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
      have hbd : φ_b p₀ = 10 - p₀ := by simp [φ_b, not_le.mpr hp1, hp2]
      have hlt_one : 1 / (4 * (11 - p₀)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      rw [abs_of_neg hneg, hval, hbd, neg_div, neg_neg] at heq₀
      linarith
    · have hmin_half : IsLocalMin (φ p₀) (1 / 2) := Filter.Eventually.of_forall fun x ↦ by
        simp only [φ, counterexampleThm7'_apply, not_le.mpr hp1, hp2, ↓reduceIte]
        linarith [mul_nonneg (by linarith : 0 ≤ p₀ - 1) (sq_nonneg (x - 1 / 2))]
      rw [← hextr₀ (1 / 2) (by norm_num) (Or.inl hmin_half)] at heq₀
      have hval : φ p₀ (1 / 2) = -(p₀ - 1) / 4 := by
        simp only [φ, counterexampleThm7'_apply, not_le.mpr hp1, hp2, ↓reduceIte]; ring
      have hbd : φ_b p₀ = 0 := by simp [φ_b, not_le.mpr hp1, hp2]
      rw [abs_of_neg (by rw [hval]; linarith), hval, hbd] at heq₀
      linarith

/-! ### 3. Repaired minimax theorems and concrete non-vacuity witnesses -/

/-- Repaired minimax existence, uniqueness on `Set.Ioo c d`, equioscillation bounds, and global
`Set.Ioi 0` optimality for an increasingly stratified family under closed `Set.Icc c d`
parameter continuity and boundary comparisons. -/
theorem theorem7_repaired {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hc_lt : ∃ x ∈ Set.Ioo a b, φ c x < -φ_b c) (hd_pos : 0 < φ_b d)
    (hd_lt : ∀ x ∈ Set.Ioo a b, -φ_b d < φ d x) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      0 < φ_b p₀ ∧ φ p₀ t₀ < 0 ∧ (∀ x ∈ Set.Ioo a b, |φ p₀ x| ≤ φ_b p₀) ∧
      sSup ((fun x ↦ |φ p₀ x|) '' Set.Ioo a b) = φ_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo a b, |φ p x| ≤ M) → φ_b p₀ ≤ M)) :=
  existsUnique_minimax_of_increasinglyStratified hab hc hcd hstrat hcont_x hcont_p ha_c ha_d
    hb hcont_b hlextr hc_lt hd_pos hd_lt

/-- Repaired minimax existence, uniqueness on `Set.Ioo c d`, equioscillation bounds, and global
`Set.Ioi 0` optimality for a decreasingly stratified family under closed `Set.Icc c d`
parameter continuity and boundary comparisons. -/
theorem theorem7'_repaired {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsDecreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hd_lt : ∃ x ∈ Set.Ioo a b, φ d x < -φ_b d) (hc_pos : 0 < φ_b c)
    (hc_lt : ∀ x ∈ Set.Ioo a b, -φ_b c < φ c x) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      0 < φ_b p₀ ∧ φ p₀ t₀ < 0 ∧ (∀ x ∈ Set.Ioo a b, |φ p₀ x| ≤ φ_b p₀) ∧
      sSup ((fun x ↦ |φ p₀ x|) '' Set.Ioo a b) = φ_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo a b, |φ p x| ≤ M) → φ_b p₀ ≤ M)) :=
  existsUnique_minimax_of_decreasinglyStratified hab hc hcd hstrat hcont_x hcont_p ha_c ha_d
    hb hcont_b hlextr hd_lt hc_pos hc_lt

private lemma stratifiedMinimax_poly_witness_local :
    let φ : ℝ → ℝ → ℝ := fun p x ↦ -x + p * x ^ 2
    let p₀ : ℝ := (1 + Real.sqrt 2) / 2
    let t₀ : ℝ := Real.sqrt 2 - 1
    let d₀ : ℝ := (Real.sqrt 2 - 1) / 2
    IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo 0 1) ∧
    p₀ ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    IsLocalMin (φ p₀) t₀ ∧ (∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p₀) u → u = t₀) ∧
    |φ p₀ t₀| = d₀ ∧
    (∀ p₁ ∈ Set.Ioo (1 / 2 : ℝ) 2, (∃ t₁ ∈ Set.Ioo 0 1, IsLocalMin (φ p₁) t₁ ∧
      (∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p₁) u → u = t₁) ∧ |φ p₁ t₁| = p₁ - 1) → p₁ = p₀) ∧
    ENNReal.ofReal d₀ = ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo 0 1, ENNReal.ofReal |φ p x| := by
  let φ : ℝ → ℝ → ℝ := fun p x ↦ -x + p * x ^ 2
  let φ_b : ℝ → ℝ := fun p ↦ p - 1
  have hcont_fn : ∀ p : ℝ, Continuous (φ p) :=
    fun p ↦ continuous_neg.add (continuous_const.mul (continuous_pow 2))
  have hstrat : IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo 0 1) := by
    rw [isIncreasinglyStratified_iff]
    intro x hx p₁ _ p₂ _
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlextr : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 2, ∃ t ∈ Set.Ioo 0 1,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p) u → u = t := fun p hp ↦ by
    obtain ⟨ht, hmin, hextr, _⟩ := quad_unique_min_Ioo hp.1 fun _ ↦ rfl
    exact ⟨_, ht, hmin, hextr⟩
  obtain ⟨⟨p₀_ex, _, huniq⟩, henn⟩ := minimax_iInf_iSup_ennreal_of_increasinglyStratified
    (φ_b := φ_b) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 2) hstrat (fun p _ ↦ (hcont_fn p).continuousOn)
    (fun _ _ ↦ (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
    (by simpa [φ] using
      ((hcont_fn (1 / 2)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa [φ] using
      ((hcont_fn 2).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    (fun p _ ↦ by
      have h1 : φ p 1 = φ_b p := by dsimp [φ, φ_b]; ring
      simpa [h1] using
        ((hcont_fn p).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds)
    (continuous_id.sub continuous_const).continuousOn hlextr
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [φ, φ_b]; norm_num⟩
    (by dsimp [φ, φ_b]; norm_num)
    (fun x _ ↦ by dsimp [φ, φ_b]; nlinarith [sq_nonneg (x - 1 / 4)])
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_lt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt_2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let p₀ : ℝ := (1 + Real.sqrt 2) / 2
  let t₀ : ℝ := Real.sqrt 2 - 1
  let d₀ : ℝ := (Real.sqrt 2 - 1) / 2
  have hp₀_mem : p₀ ∈ Set.Ioo (1 / 2 : ℝ) 2 := ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  obtain ⟨t₀', _, _, hextr₀'⟩ := hlextr p₀ hp₀_mem
  have ht₀_eq_1div : t₀ = 1 / (2 * p₀) := by
    dsimp [p₀, t₀]; rw [eq_div_iff (by linarith)]; nlinarith [hsq2]
  have hφ_p₀_t₀ : φ p₀ t₀ = -d₀ := by dsimp [φ, p₀, t₀, d₀]; nlinarith [hsq2]
  have hφ_b_p₀ : φ_b p₀ = d₀ := by dsimp [φ_b, p₀, d₀]; ring
  have hquad₀ : ∀ x : ℝ, φ p₀ x - φ p₀ t₀ = p₀ * (x - t₀) ^ 2 := fun x ↦ by
    rw [ht₀_eq_1div]; dsimp [φ]; field_simp [show p₀ ≠ 0 by linarith [hp₀_mem.1]]; ring
  have hmin₀ : IsLocalMin (φ p₀) t₀ := Filter.Eventually.of_forall fun x ↦
    by linarith [hquad₀ x, mul_nonneg (by linarith [hp₀_mem.1] : 0 ≤ p₀) (sq_nonneg (x - t₀))]
  have hextr₀ : ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p₀) u → u = t₀ :=
    fun u hu hex ↦ (hextr₀' u hu hex).trans (hextr₀' t₀ ht₀_mem (Or.inl hmin₀)).symm
  have h_abs : |φ p₀ t₀| = d₀ := by
    rw [hφ_p₀_t₀, abs_of_neg (by dsimp [d₀]; linarith), neg_neg]
  have heq₀ : |φ p₀ t₀| = φ_b p₀ := by rw [h_abs, hφ_b_p₀]
  have hinf_eq := henn p₀ hp₀_mem t₀ ht₀_mem hmin₀ hextr₀ heq₀
  have hp₀_eq : p₀ = p₀_ex := huniq p₀ ⟨hp₀_mem, t₀, ht₀_mem, hmin₀, hextr₀, heq₀⟩
  refine ⟨hstrat, hp₀_mem, ht₀_mem, hmin₀, hextr₀, ?_, ?_, ?_⟩
  · change |φ p₀ t₀| = d₀
    exact h_abs
  · intro p₁ hp₁ ⟨t₁, ht₁, hmin₁, hextr₁, heq₁⟩
    exact (huniq p₁ ⟨hp₁, t₁, ht₁, hmin₁, hextr₁, heq₁⟩).trans hp₀_eq.symm
  · change ENNReal.ofReal d₀ = ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo 0 1, ENNReal.ofReal |φ p x|
    rw [← h_abs]
    exact hinf_eq

/-- Joint non-vacuity witness for both repaired stratified minimax theorems:
`φ p x = -x + p * x ^ 2` realizes the increasing case with `p₀ = (1 + √2) / 2`, and
`ψ p x = -x + (3 - p) * x ^ 2` realizes the decreasing case with `q₀ = (5 - √2) / 2`, both
attaining minimax error `d₀ = (√2 - 1) / 2` on `Set.Ioo 0 1`. -/
theorem stratifiedMinimax_repaired_nonvacuous :
    let φ : ℝ → ℝ → ℝ := fun p x ↦ -x + p * x ^ 2
    let ψ : ℝ → ℝ → ℝ := fun p x ↦ -x + (3 - p) * x ^ 2
    let p₀ : ℝ := (1 + Real.sqrt 2) / 2
    let q₀ : ℝ := (5 - Real.sqrt 2) / 2
    let t₀ : ℝ := Real.sqrt 2 - 1
    let d₀ : ℝ := (Real.sqrt 2 - 1) / 2
    (IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo 0 1) ∧
      p₀ ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsLocalMin (φ p₀) t₀ ∧ (∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p₀) u → u = t₀) ∧
      |φ p₀ t₀| = d₀ ∧
      ENNReal.ofReal d₀ = ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo 0 1, ENNReal.ofReal |φ p x|) ∧
    (IsDecreasinglyStratified ψ (Set.Ioi 0) (Set.Ioo 0 1) ∧
      q₀ ∈ Set.Ioo (1 : ℝ) (5 / 2) ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsLocalMin (ψ q₀) t₀ ∧ (∀ u ∈ Set.Ioo 0 1, IsLocalExtr (ψ q₀) u → u = t₀) ∧
      |ψ q₀ t₀| = d₀ ∧
      (∀ q₁ ∈ Set.Ioo (1 : ℝ) (5 / 2), (∃ t₁ ∈ Set.Ioo 0 1, IsLocalMin (ψ q₁) t₁ ∧
        (∀ u ∈ Set.Ioo 0 1, IsLocalExtr (ψ q₁) u → u = t₁) ∧ |ψ q₁ t₁| = 2 - q₁) → q₁ = q₀) ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo 0 1, |ψ p x| ≤ M) → d₀ ≤ M)) := by
  intro φ ψ p₀ q₀ t₀ d₀
  obtain ⟨hstrat_φ, hp₀_mem, ht₀_mem, hmin_φ, hextr_φ, h_abs_φ, _, henn_φ⟩ :=
    stratifiedMinimax_poly_witness_local
  have hcont_ψ : ∀ p : ℝ, Continuous (ψ p) :=
    fun p ↦ continuous_neg.add (continuous_const.mul (continuous_pow 2))
  have hstrat_ψ : IsDecreasinglyStratified ψ (Set.Ioi 0) (Set.Ioo 0 1) := by
    rw [isDecreasinglyStratified_iff]
    intro x hx p₁ _ p₂ _
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlextr_ψ : ∀ p ∈ Set.Ioo (1 : ℝ) (5 / 2), ∃ t ∈ Set.Ioo 0 1,
      IsLocalMin (ψ p) t ∧ ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (ψ p) u → u = t := fun p hp ↦ by
    obtain ⟨ht, hmin, hextr, _⟩ :=
      quad_unique_min_Ioo (by linarith [hp.2] : 1 / 2 < 3 - p) fun _ ↦ rfl
    exact ⟨_, ht, hmin, hextr⟩
  have ha_ψ : ∀ p : ℝ, Tendsto (ψ p) (𝓝[>] 0) (𝓝 0) := fun p ↦ by
    have h0 : ψ p 0 = 0 := by dsimp [ψ]; ring
    have ht : Tendsto (ψ p) (𝓝[>] 0) (𝓝 (ψ p 0)) :=
      ((hcont_ψ p).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hb_ψ : ∀ p : ℝ, Tendsto (ψ p) (𝓝[<] 1) (𝓝 (2 - p)) := fun p ↦ by
    have h1 : ψ p 1 = 2 - p := by dsimp [ψ]; ring
    have ht : Tendsto (ψ p) (𝓝[<] 1) (𝓝 (ψ p 1)) :=
      ((hcont_ψ p).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h1] at ht
  obtain ⟨⟨q₀_ex, _, huniq_ψ⟩, hprop_ψ⟩ := theorem7'_repaired (φ := ψ) (φ_b := fun p ↦ 2 - p)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5 / 2)
    hstrat_ψ (fun p _ ↦ (hcont_ψ p).continuousOn)
    (fun x _ ↦ ((continuous_const.add ((continuous_const.sub continuous_id).mul
      continuous_const) : Continuous fun p : ℝ ↦ -x + (3 - p) * x ^ 2).continuousOn))
    (ha_ψ 1) (ha_ψ (5 / 2)) (fun p _ ↦ hb_ψ p)
    (continuous_const.sub continuous_id).continuousOn hlextr_ψ
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [ψ]; norm_num⟩
    (by norm_num)
    (fun x _ ↦ by dsimp [ψ]; nlinarith [sq_nonneg (x - 1 / 4)])
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_lt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt_2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hq₀_mem : q₀ ∈ Set.Ioo (1 : ℝ) (5 / 2) :=
    ⟨by dsimp [q₀]; linarith, by dsimp [q₀]; linarith⟩
  obtain ⟨t₀', _, _, hextr₀'⟩ := hlextr_ψ q₀ hq₀_mem
  have ht₀_eq : t₀ = 1 / (2 * (3 - q₀)) := by
    dsimp [q₀, t₀]; rw [eq_div_iff (by linarith)]; nlinarith [hsq2]
  have hψ_val : ψ q₀ t₀ = -d₀ := by dsimp [ψ, q₀, t₀, d₀]; nlinarith [hsq2]
  have hψ_b_val : (2 - q₀) = d₀ := by dsimp [q₀, d₀]; ring
  have hquad₀ : ∀ x : ℝ, ψ q₀ x - ψ q₀ t₀ = (3 - q₀) * (x - t₀) ^ 2 := fun x ↦ by
    rw [ht₀_eq]; dsimp [ψ]; field_simp [show 3 - q₀ ≠ 0 by linarith [hq₀_mem.2]]; ring
  have hmin_ψ : IsLocalMin (ψ q₀) t₀ := Filter.Eventually.of_forall fun x ↦
    by linarith [hquad₀ x, mul_nonneg (by linarith [hq₀_mem.2] : 0 ≤ 3 - q₀) (sq_nonneg (x - t₀))]
  have hextr_ψ : ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (ψ q₀) u → u = t₀ :=
    fun u hu hex ↦ (hextr₀' u hu hex).trans (hextr₀' t₀ ht₀_mem (Or.inl hmin_ψ)).symm
  have h_abs_ψ : |ψ q₀ t₀| = d₀ := by
    rw [hψ_val, abs_of_neg (by dsimp [d₀]; linarith), neg_neg]
  have heq₀ : |ψ q₀ t₀| = 2 - q₀ := by rw [h_abs_ψ, hψ_b_val]
  obtain ⟨_, _, _, _, hopt_ψ⟩ := hprop_ψ q₀ hq₀_mem t₀ ht₀_mem hmin_ψ hextr_ψ heq₀
  have hq₀_eq : q₀ = q₀_ex := huniq_ψ q₀ ⟨hq₀_mem, t₀, ht₀_mem, hmin_ψ, hextr_ψ, heq₀⟩
  refine ⟨⟨hstrat_φ, hp₀_mem, ht₀_mem, hmin_φ, hextr_φ, h_abs_φ, henn_φ⟩,
    ⟨hstrat_ψ, hq₀_mem, ht₀_mem, hmin_ψ, hextr_ψ, h_abs_ψ, ?_, ?_⟩⟩
  · intro q₁ hq₁ ⟨t₁, ht₁, hmin₁, hextr₁, heq₁⟩
    exact (huniq_ψ q₁ ⟨hq₁, t₁, ht₁, hmin₁, hextr₁, heq₁⟩).trans hq₀_eq.symm
  · simpa [hψ_b_val] using hopt_ψ

/-! ### 4. Nike and Second Nike theorems on `(0, c)` -/

/-- Nike theorem on `(0, c)` (`0 < c`, `m ≥ 2`): positivity of `f^{(m)}` on `(0, c)`, negative
derivatives of order `< m` near `0⁺`, and positive derivatives of order `< m` near `c⁻` yield a
unique zero `x₀ ∈ (0, c)` and a unique interior local extremum `t ∈ (0, x₀)` (the strict global
minimum on `(0, c)`). -/
theorem nike_theorem_of_zero {f : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hc : 0 < c) (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 c))
    (hm_pos : ∀ x ∈ Set.Ioo 0 c, 0 < iteratedDeriv m f x)
    (hleft : ∀ᶠ x in 𝓝[>] 0, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] c, ∀ k < m, 0 < iteratedDeriv k f x) :
    ∃ x₀ ∈ Set.Ioo 0 c,
      (∀ x ∈ Set.Ioo 0 x₀, f x < 0) ∧
      f x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ c, 0 < f x) ∧
      (∀ x ∈ Set.Ioo 0 c, f x = 0 → x = x₀) ∧
      ∃ t ∈ Set.Ioo 0 x₀,
        (∀ x ∈ Set.Ioo 0 c, x ≠ t → f t < f x) ∧
        f t < 0 ∧
        IsLocalMin f t ∧
        (∀ u ∈ Set.Ioo 0 c, IsLocalExtr f u → u = t) :=
  nike_unique_zero_and_min_of_zero hc hm hdiff hm_pos hleft hright

/-- Second Nike theorem on `(0, c)` (`0 < c`, `m ≥ 2`): if `f^{(m)}` changes sign once from
positive to negative at `x_m ∈ (0, c)`, derivatives of order `< m` are negative near `0⁺`, and
derivatives of order `< m` are positive near `c⁻`, then `f` has a unique zero `x₀ ∈ (0, c)` and a
unique interior local extremum `t ∈ (0, x₀)` (the strict global minimum on `(0, c)`). -/
theorem second_nike_theorem_of_zero {f : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hc : 0 < c) (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 c))
    (hm_sign : ∃ x_m ∈ Set.Ioo 0 c,
      (∀ x ∈ Set.Ioo 0 x_m, 0 < iteratedDeriv m f x) ∧
      iteratedDeriv m f x_m = 0 ∧
      (∀ x ∈ Set.Ioo x_m c, iteratedDeriv m f x < 0) ∧
      (∀ x ∈ Set.Ioo 0 c, iteratedDeriv m f x = 0 → x = x_m))
    (hleft : ∀ᶠ x in 𝓝[>] 0, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] c, ∀ k < m, 0 < iteratedDeriv k f x) :
    ∃ x₀ ∈ Set.Ioo 0 c,
      (∀ x ∈ Set.Ioo 0 x₀, f x < 0) ∧
      f x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ c, 0 < f x) ∧
      (∀ x ∈ Set.Ioo 0 c, f x = 0 → x = x₀) ∧
      ∃ t ∈ Set.Ioo 0 x₀,
        (∀ x ∈ Set.Ioo 0 c, x ≠ t → f t < f x) ∧
        f t < 0 ∧
        IsLocalMin f t ∧
        (∀ u ∈ Set.Ioo 0 c, IsLocalExtr f u → u = t) :=
  second_nike_unique_zero_and_min_of_zero hc hm hdiff hm_sign hleft hright

/-! ### 5. Section 2.2 MTP identities, Maclaurin bounds, and typographical errata -/

/-- Exact multiple-angle power-reduction identities across all four exponent parity pairs
`(2a, 2b)`, `(2a + 1, 2b)`, `(2a, 2b + 1)`, and `(2a + 1, 2b + 1)` using `(n + m - 2k) * x`. -/
theorem table1_product_to_sum (a b : ℕ) (x : ℝ) :
    (cos x ^ (2 * a) * sin x ^ (2 * b) =
      (∑ k ∈ Finset.range (a + b), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a).choose j : ℝ) * ((2 * b).choose (k - j) : ℝ) *
          cos (((2 * a + 2 * b - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (2 * a + 2 * b - 1)) +
      ∑ j ∈ Finset.range (a + b + 1),
        (-1 : ℝ) ^ (a + j) * ((2 * a).choose j : ℝ) *
          ((2 * b).choose (a + b - j) : ℝ) / (2 : ℝ) ^ (2 * a + 2 * b)) ∧
    (cos x ^ (2 * a + 1) * sin x ^ (2 * b) =
      ∑ k ∈ Finset.range (a + b + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a + 1).choose j : ℝ) * ((2 * b).choose (k - j) : ℝ) *
          cos (((2 * a + 1 + 2 * b - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (2 * a + 2 * b)) ∧
    (cos x ^ (2 * a) * sin x ^ (2 * b + 1) =
      ∑ k ∈ Finset.range (a + b + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a).choose j : ℝ) * ((2 * b + 1).choose (k - j) : ℝ) *
          sin (((2 * a + (2 * b + 1) - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (2 * a + 2 * b)) ∧
    (cos x ^ (2 * a + 1) * sin x ^ (2 * b + 1) =
      ∑ k ∈ Finset.range (a + b + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a + 1).choose j : ℝ) *
          ((2 * b + 1).choose (k - j) : ℝ) *
          sin (((2 * a + 1 + (2 * b + 1) - 2 * k : ℕ) : ℝ) * x) /
            (2 : ℝ) ^ (2 * a + 2 * b + 1)) :=
  ⟨cos_pow_mul_sin_pow_even_even a b x, cos_pow_mul_sin_pow_odd_even a b x,
    cos_pow_mul_sin_pow_even_odd a b x, cos_pow_mul_sin_pow_odd_odd a b x⟩

/-- Counterexample to the misprinted multiple-angle formula with `(q - r - 2k) * x`: for
`(q, r) = (0, 3)` at `x = π / 4 ∈ (0, π / 2)`, replacing `(q + r - 2k) * x` by `(q - r - 2k) * x`
yields `√2 / 2 ≠ √2 / 4 = cos x ^ 0 * sin x ^ 3`, whereas `(q + r - 2k) * x` holds identically. -/
theorem eq2_literal_sign_false :
    let x : ℝ := Real.pi / 4
    x ∈ Set.Ioo 0 (Real.pi / 2) ∧
    (∑ k ∈ Finset.range 2, ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (1 + k + j) * ((0 : ℕ).choose j : ℝ) * ((3 : ℕ).choose (k - j) : ℝ) *
        sin ((((0 : ℤ) - 3 - 2 * (k : ℤ) : ℤ) : ℝ) * x) / (2 : ℝ) ^ 2) ≠
      cos x ^ 0 * sin x ^ 3 ∧
    (∀ y : ℝ,
      (∑ k ∈ Finset.range 2, ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (1 + k + j) * ((0 : ℕ).choose j : ℝ) * ((3 : ℕ).choose (k - j) : ℝ) *
          sin (((0 + 3 - 2 * k : ℕ) : ℝ) * y) / (2 : ℝ) ^ 2) =
        cos y ^ 0 * sin y ^ 3) := by
  intro x
  have hx_mem : x ∈ Set.Ioo 0 (Real.pi / 2) := by
    dsimp [x]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hx_mem, ?_, fun y ↦ (cos_pow_mul_sin_pow_even_odd 0 1 y).symm⟩
  have hsin3 : sin (3 * x) = Real.sqrt 2 / 2 := by
    have h : 3 * x = Real.pi - Real.pi / 4 := by dsimp [x]; ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsin5 : sin (5 * x) = -(Real.sqrt 2 / 2) := by
    have h : 5 * x = Real.pi / 4 + Real.pi := by dsimp [x]; ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_four]
  have hlhs :
      (∑ k ∈ Finset.range 2, ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (1 + k + j) * ((0 : ℕ).choose j : ℝ) * ((3 : ℕ).choose (k - j) : ℝ) *
          sin ((((0 : ℤ) - 3 - 2 * (k : ℤ) : ℤ) : ℝ) * x) / (2 : ℝ) ^ 2) =
        Real.sqrt 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    rw [hsin3, hsin5]
    ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs : cos x ^ 0 * sin x ^ 3 = Real.sqrt 2 / 4 := by
    dsimp [x]
    rw [pow_zero, one_mul, Real.sin_pi_div_four]
    calc (Real.sqrt 2 / 2) ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 / 8 := by ring
      _ = 2 * Real.sqrt 2 / 8 := by rw [hsq2]
      _ = Real.sqrt 2 / 4 := by ring
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hlhs, hrhs]
  linarith

/-- Alternating Maclaurin polynomial bounds and endpoint equalities for `Real.sin` and `Real.cos`
across all four degree residues modulo `4` (`4k + 1`, `4k + 3`, `4k`, `4k + 2`). -/
theorem lemma1_mtp_tejlor (k : ℕ) :
    (let m := 2 * k + 1
     let R : ℝ := (4 * k + 4 : ℝ) * (4 * k + 5)
     (∀ t ∈ Set.Icc 0 (Real.sqrt R),
       sin t ≤ sinMaclaurinPoly (m + 2) t ∧ sinMaclaurinPoly (m + 2) t ≤ sinMaclaurinPoly m t) ∧
     (∀ t ∈ Set.Icc (-Real.sqrt R) 0,
       sinMaclaurinPoly m t ≤ sinMaclaurinPoly (m + 2) t ∧ sinMaclaurinPoly (m + 2) t ≤ sin t) ∧
     (sinMaclaurinPoly m 0 = 0 ∧ sinMaclaurinPoly (m + 2) 0 = 0 ∧ sin 0 = 0) ∧
     (sinMaclaurinPoly (m + 2) (Real.sqrt R) = sinMaclaurinPoly m (Real.sqrt R) ∧
       sinMaclaurinPoly (m + 2) (-Real.sqrt R) = sinMaclaurinPoly m (-Real.sqrt R))) ∧
    (let m := 2 * k + 2
     let R : ℝ := (4 * k + 6 : ℝ) * (4 * k + 7)
     (∀ t ∈ Set.Icc 0 (Real.sqrt R),
       sinMaclaurinPoly m t ≤ sinMaclaurinPoly (m + 2) t ∧ sinMaclaurinPoly (m + 2) t ≤ sin t) ∧
     (∀ t ∈ Set.Icc (-Real.sqrt R) 0,
       sin t ≤ sinMaclaurinPoly (m + 2) t ∧ sinMaclaurinPoly (m + 2) t ≤ sinMaclaurinPoly m t) ∧
     (sinMaclaurinPoly m 0 = 0 ∧ sinMaclaurinPoly (m + 2) 0 = 0 ∧ sin 0 = 0) ∧
     (sinMaclaurinPoly (m + 2) (Real.sqrt R) = sinMaclaurinPoly m (Real.sqrt R) ∧
       sinMaclaurinPoly (m + 2) (-Real.sqrt R) = sinMaclaurinPoly m (-Real.sqrt R))) ∧
    (let m := 2 * k + 1
     let R : ℝ := (4 * k + 3 : ℝ) * (4 * k + 4)
     (∀ t ∈ Set.Icc (-Real.sqrt R) (Real.sqrt R),
       cos t ≤ cosMaclaurinPoly (m + 2) t ∧ cosMaclaurinPoly (m + 2) t ≤ cosMaclaurinPoly m t) ∧
     (cosMaclaurinPoly m 0 = 1 ∧ cosMaclaurinPoly (m + 2) 0 = 1 ∧ cos 0 = 1) ∧
     (cosMaclaurinPoly (m + 2) (Real.sqrt R) = cosMaclaurinPoly m (Real.sqrt R) ∧
       cosMaclaurinPoly (m + 2) (-Real.sqrt R) = cosMaclaurinPoly m (-Real.sqrt R))) ∧
    (let m := 2 * k + 2
     let R : ℝ := (4 * k + 5 : ℝ) * (4 * k + 6)
     (∀ t ∈ Set.Icc (-Real.sqrt R) (Real.sqrt R),
       cosMaclaurinPoly m t ≤ cosMaclaurinPoly (m + 2) t ∧ cosMaclaurinPoly (m + 2) t ≤ cos t) ∧
     (cosMaclaurinPoly m 0 = 1 ∧ cosMaclaurinPoly (m + 2) 0 = 1 ∧ cos 0 = 1) ∧
     (cosMaclaurinPoly (m + 2) (Real.sqrt R) = cosMaclaurinPoly m (Real.sqrt R) ∧
       cosMaclaurinPoly (m + 2) (-Real.sqrt R) = cosMaclaurinPoly m (-Real.sqrt R))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m R
    have hR : R = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3) := by dsimp [m, R]; push_cast; ring
    have hsq_pos : (Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3) := by
      rw [← hR, Real.sq_sqrt (by dsimp [R]; positivity)]
    have hsq_neg : (-Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3) := by
      rw [neg_sq]; exact hsq_pos
    refine ⟨fun t ht ↦ sin_le_sinMaclaurin_add_two_le_sinMaclaurin (⟨k, rfl⟩ : Odd m)
        (by rwa [← hR]),
      fun t ht ↦ sinMaclaurin_le_sinMaclaurin_add_two_le_sin_of_nonpos (⟨k, rfl⟩ : Odd m)
        (by rwa [← hR]),
      ⟨sinMaclaurinPoly_eval_zero m, sinMaclaurinPoly_eval_zero (m + 2), sin_zero⟩,
      ⟨sinMaclaurinPoly_add_two_eq_of_sq_eq hsq_pos,
        sinMaclaurinPoly_add_two_eq_of_sq_eq hsq_neg⟩⟩
  · intro m R
    have hR : R = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3) := by dsimp [m, R]; push_cast; ring
    have hsq_pos : (Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3) := by
      rw [← hR, Real.sq_sqrt (by dsimp [R]; positivity)]
    have hsq_neg : (-Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3) := by
      rw [neg_sq]; exact hsq_pos
    refine ⟨fun t ht ↦ sinMaclaurin_le_sinMaclaurin_add_two_le_sin
        (⟨k + 1, by dsimp [m]; omega⟩ : Even m) (by rwa [← hR]),
      fun t ht ↦ sin_le_sinMaclaurin_add_two_le_sinMaclaurin_of_nonpos
        (⟨k + 1, by dsimp [m]; omega⟩ : Even m) (by rwa [← hR]),
      ⟨sinMaclaurinPoly_eval_zero m, sinMaclaurinPoly_eval_zero (m + 2), sin_zero⟩,
      ⟨sinMaclaurinPoly_add_two_eq_of_sq_eq hsq_pos,
        sinMaclaurinPoly_add_two_eq_of_sq_eq hsq_neg⟩⟩
  · intro m R
    have hR : R = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by dsimp [m, R]; push_cast; ring
    have hsq_pos : (Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by
      rw [← hR, Real.sq_sqrt (by dsimp [R]; positivity)]
    have hsq_neg : (-Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by
      rw [neg_sq]; exact hsq_pos
    refine ⟨fun t ht ↦ cos_le_cosMaclaurin_add_two_le_cosMaclaurin (⟨k, rfl⟩ : Odd m)
        (by rwa [← hR]),
      ⟨cosMaclaurinPoly_eval_zero (by dsimp [m]; omega),
        cosMaclaurinPoly_eval_zero (by dsimp [m]; omega), cos_zero⟩,
      ⟨cosMaclaurinPoly_add_two_eq_of_sq_eq hsq_pos,
        cosMaclaurinPoly_add_two_eq_of_sq_eq hsq_neg⟩⟩
  · intro m R
    have hR : R = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by dsimp [m, R]; push_cast; ring
    have hsq_pos : (Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by
      rw [← hR, Real.sq_sqrt (by dsimp [R]; positivity)]
    have hsq_neg : (-Real.sqrt R) ^ 2 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by
      rw [neg_sq]; exact hsq_pos
    refine ⟨fun t ht ↦ cosMaclaurin_le_cosMaclaurin_add_two_le_cos
        (⟨k + 1, by dsimp [m]; omega⟩ : Even m) (by rwa [← hR]),
      ⟨cosMaclaurinPoly_eval_zero (by dsimp [m]; omega),
        cosMaclaurinPoly_eval_zero (by dsimp [m]; omega), cos_zero⟩,
      ⟨cosMaclaurinPoly_add_two_eq_of_sq_eq hsq_pos,
        cosMaclaurinPoly_add_two_eq_of_sq_eq hsq_neg⟩⟩

/-- Refutation of the literal strict Maclaurin approximation inequalities:
1. At `t = 0`, equality holds in all four alternating Maclaurin bounds for every order index.
2. Evaluating at `x = 1` instead of `t = 2` reverses `cos t > cosMaclaurinPoly 2 x`.
3. On `t = -1 < 0`, both sine inequalities reverse (`sin (-1) < sinMaclaurinPoly 2 (-1)` and
   `sinMaclaurinPoly 1 (-1) < sin (-1)`). -/
theorem eq_star_literal_strict_false :
    (∀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℕ,
      ¬ (cosMaclaurinPoly (2 * ℓ₁ + 2) 0 < cos 0) ∧
      ¬ (cos 0 < cosMaclaurinPoly (2 * ℓ₂ + 1) 0) ∧
      ¬ (sinMaclaurinPoly (2 * ℓ₃ + 2) 0 < sin 0) ∧
      ¬ (sin 0 < sinMaclaurinPoly (2 * ℓ₄ + 1) 0)) ∧
    cos 2 < cosMaclaurinPoly 2 1 ∧
    sin (-1) < sinMaclaurinPoly 2 (-1) ∧
    sinMaclaurinPoly 1 (-1) < sin (-1) := by
  refine ⟨fun ℓ₁ ℓ₂ ℓ₃ ℓ₄ ↦ ?_, ?_, ?_, ?_⟩
  · simp [cosMaclaurinPoly_eval_zero (by omega : 1 ≤ 2 * ℓ₁ + 2),
      cosMaclaurinPoly_eval_zero (by omega : 1 ≤ 2 * ℓ₂ + 1)]
  · have hcos2 : cos 2 ≤ cosMaclaurinPoly 3 2 :=
      cos_le_cosMaclaurin (⟨1, rfl⟩ : Odd 3) (by norm_num)
    have hpoly3 : cosMaclaurinPoly 3 2 = -1 / 3 := by simp; norm_num
    have hpoly2 : cosMaclaurinPoly 2 1 = 1 / 2 := by simp; norm_num
    linarith
  · have hsin1 : sinMaclaurinPoly 2 1 < sin 1 :=
      sinMaclaurin_lt_sin ⟨1, rfl⟩ (by norm_num) (by norm_num)
    rw [sin_neg, sinMaclaurinPoly_neg]
    linarith
  · have hsin1 : sin 1 < sinMaclaurinPoly 1 1 :=
      sin_lt_sinMaclaurin ⟨0, rfl⟩ (by norm_num) (by norm_num)
    rw [sin_neg, sinMaclaurinPoly_neg]
    linarith

end Papers.arxiv_2404_05733
