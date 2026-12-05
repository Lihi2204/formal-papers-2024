module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CubeEquidistribution
public import Papers.arxiv_2405_04391.AddedConditionExamples
public import Papers.arxiv_2405_04391.DensityReducing
public import Papers.arxiv_2405_04391.Preliminaries
public import Papers.arxiv_2405_04391.SunflowerBalls

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Counterexamples and Formalization Notes (`arXiv:2405.04391v1`)

This module records compiling counterexamples and formalization notes on genuine carriers
satisfying all standing assumptions of Thomas Karam, *On small densities defined without
pseudorandomness* (`arXiv:2405.04391v1`), verified under standard Lean axioms and corresponding to
the statement discrepancies addressed across the formalization:

1. **Unshifted sumset threshold in Theorem `\ref{Main result}` (`line 139`) and Proposition
   `\ref{sunflower case}` (`line 270`)**:
   `not_main_result_of_sumsetThreshold` and
   `not_cubeDensity_sunflower_of_sumsetThreshold_zmod_three` show over `ZMod 3`
   (`S = {0, 1}`, `E _ = {1, 2}`) that `Finset.sumsetThreshold S {1, 2} = 0` while the cube
   density stays at least `1 / 2` (or `1 / 4`), refuting the unshifted bounds.
2. **Threshold `p ^ r * r! * t ^ r ≤ k` and center shift in Proposition
   `\ref{sunflowers from balls}` (`lines 284–292`)**:
   `not_exists_sunflower_same_center_zmod_three`, `not_exists_sunflower_pow_r_at_zero_zmod_three`,
   and `not_exists_sunflower_pow_r_at_one_zmod_five` verify that the center `φ₀` must be allowed
   to shift, that `r = 0` requires `t ≤ k`, and that `24` `1`-sparse forms on `Fin 3 → ZMod 5`
   (`5 ^ 1 * 1! * 4 ^ 1 = 20 ≤ 24`) contain no `4`-element sunflower around any center `φ₀'`.
3. **Pairwise separation in Corollary `\ref{corollary after balls case}` (`lines 296–298`)**:
   `not_cubeDensity_ball_without_sep_zmod_three` shows that omitting pairwise support separation
   allows `300` identical `1`-sparse forms on `Fin 1 → ZMod 3` to maintain cube density `1 / 2`.
4. **Reversed `≤` sufficiency inequality (`line 312` / `\eqref{four terms}`)**:
   `not_four_terms_reversed_ineq` shows that `k = 1`, `p = 3`, `S = {0, 1}`, `E₀ = {0}`,
   `φ₀ = proj 0`, and `ε = 1 / 4` satisfy the literal `≤` condition while having cube density
   `1 / 2 > ε`.
5. **Example 2 upper summation index (`line 208`)**:
   `example2_literal_psi_vanishes` verifies that the literal upper bound `2 * i * q` makes
   `blockProjSum p n (2 * i * q) (2 * i * q) = 0`, collapsing `φ_new` to `0`.
6. **Section 4.2 codomain of `F` (`line 364`) and `S = F_p` edge cases (`line 376`)**:
   `not_coordZero_densityReducing_natCodomain` shows that `Filter.Tendsto F atTop (𝓝 0)` for
   `F : ℕ → ℕ` forces `F k = 0` eventually whereas `satisfyingSetDensity` for the
   coordinate-zeroing family is `2⁻¹ ^ k > 0`; `isDensityReducing_finite_compatible_trivial` and
   `not_isDensityReducing_infinite_span_with_repeats` illustrate the two literal edge cases of
   `IsDensityReducing` for finite-support linear forms over `ZMod p`.
7. **Section 4.1 Conjecture core-agreement quantifier (`line 351`)**:
   `not_sunflower_all_k_coincide_on_core` shows that requiring `v_1, ..., v_k` to coincide on `X₀`
   for all `i, j : Fin k` (rather than `i, j ∈ I`) fails for every `p ≥ 2` and `r = 1`.

All declarations in this module live in `Papers.arxiv_2405_04391`.

## Main declarations

* `not_main_result_of_sumsetThreshold`, `not_cubeDensity_sunflower_of_sumsetThreshold_zmod_three`.
* `not_exists_sunflower_same_center_zmod_three`, `not_exists_sunflower_pow_r_at_zero_zmod_three`,
  `not_exists_sunflower_pow_r_at_one_zmod_five`.
* `not_cubeDensity_ball_without_sep_zmod_three`.
* `not_four_terms_reversed_ineq`.
* `example2_literal_psi_vanishes`.
* `not_coordZero_densityReducing_natCodomain`, `isDensityReducing_finite_compatible_trivial`,
  `not_isDensityReducing_infinite_span_with_repeats`.
* `not_sunflower_all_k_coincide_on_core`.

## Source correspondence

* Section 1.2, Theorem `\ref{Main result}` (`line 139`): `not_main_result_of_sumsetThreshold`.
* Section 2.1, Example 2 (`line 208`): `example2_literal_psi_vanishes`.
* Section 3.1, Proposition `\ref{sunflower case}` (`line 270`):
  `not_cubeDensity_sunflower_of_sumsetThreshold_zmod_three`.
* Section 3.2, Proposition `\ref{sunflowers from balls}` (`lines 284–292`):
  `not_exists_sunflower_same_center_zmod_three`, `not_exists_sunflower_pow_r_at_zero_zmod_three`,
  `not_exists_sunflower_pow_r_at_one_zmod_five`.
* Section 3.2, Corollary `\ref{corollary after balls case}` (`lines 296–298`):
  `not_cubeDensity_ball_without_sep_zmod_three`.
* Section 3.3, `\eqref{four terms}` (`line 312`): `not_four_terms_reversed_ineq`.
* Section 4.1, Conjecture (`line 351`): `not_sunflower_all_k_coincide_on_core`.
* Section 4.2, density-reducing definition (`line 364`):
  `not_coordZero_densityReducing_natCodomain`.
* Section 4.2, `S = F_p` characterization (`line 376`):
  `isDensityReducing_finite_compatible_trivial`,
  `not_isDensityReducing_infinite_span_with_repeats`.
-/

public section

namespace Papers.arxiv_2405_04391

open Function LinearMap
open scoped BigOperators Topology

/-! ### Section 1.2 and Section 3 Discrepancy Counterexamples -/

section MainAndBallsErrata

local instance instFactPrimeThreeErrata : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFiveErrata : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma quarter_le_cubeDensity_proj_eq {n : ℕ} (i₀ : Fin n) (v : ZMod 3)
    (hv : v ∈ ({0, 1} : Finset (ZMod 3))) :
    (1 / 4 : ℝ) ≤ Finset.cubeDensity ({0, 1} : Finset (ZMod 3))
      (fun x : Fin n → ZMod 3 ↦ x i₀ = v) := by
  let ψ : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin n ↦ ZMod 3) i₀
  have hnz : Finset.cubeDensity ({0, 1} : Finset (ZMod 3)) (fun x ↦ ψ x = v) ≠ 0 := by
    rw [ne_eq, Finset.cubeDensity_eq_zero_iff]; push Not
    exact ⟨fun _ ↦ v, Fintype.mem_piFinset.mpr fun _ ↦ hv, rfl⟩
  have hge := (cubeDensity_eq_zero_or_ge (by decide) ψ v).resolve_left hnz
  rw [Finset.minNonzeroCubeProb_bool 3] at hge
  exact (by norm_num : (1 / 4 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (3 - 1)).trans hge

/-- Counterexample on `ZMod 3` (`S = {0, 1}`, `E _ = {1, 2}`, `n = k + 1`,
`φ i = proj 0 + proj i.succ`) showing that using the unshifted `Finset.sumsetThreshold` in the
main density bound fails: `sumsetThreshold S {1, 2} = 0`, every distinct pair `i ≠ j` satisfies
`2 * max 1 (sup t, sumsetThreshold S (E t)) - 1 ≤ (φ j - φ i).zmodSupport.card`, and the cube
density remains at least `1 / 2` for all `k ≥ 1`, refuting any `C * k ^ (-a / log (log k))`
upper bound. -/
theorem not_main_result_of_sumsetThreshold :
    let S : Finset (ZMod 3) := {0, 1}
    let E : ∀ k : ℕ, Fin k → Finset (ZMod 3) := fun _ _ ↦ {1, 2}
    let φ : ∀ k : ℕ, Fin k → (Fin (k + 1) → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      fun k i ↦ LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin (k + 1) ↦ ZMod 3) 0 +
        LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin (k + 1) ↦ ZMod 3) i.succ
    2 ≤ S.card ∧
    Finset.sumsetThreshold S {1, 2} = 0 ∧
    (∀ k ≥ 1, (∀ t, E k t ≠ Finset.univ) ∧
      (∀ i j, i ≠ j →
        2 * max 1 (Finset.univ.sup fun t ↦ Finset.sumsetThreshold S (E k t)) - 1 ≤
          (φ k j - φ k i).zmodSupport.card) ∧
      (1 / 2 : ℝ) ≤ Finset.cubeDensity S (fun x ↦ ∀ i, φ k i x ∈ E k i)) ∧
    ¬ ∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ k ≥ 3,
      Finset.cubeDensity S (fun x ↦ ∀ i, φ k i x ∈ E k i) ≤
        C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) := by
  intro S E φ
  have hL0 : Finset.sumsetThreshold S {1, 2} = 0 :=
    Finset.sumsetThreshold_eq_zero_of_zero_notMem_of_zero_mem_S (by decide) (by decide)
  have hdens : ∀ k ≥ 1,
      (1 / 2 : ℝ) ≤ Finset.cubeDensity S (fun x ↦ ∀ i, φ k i x ∈ E k i) := by
    intro k _
    have hcoord : Finset.cubeDensity S
        (fun x : Fin (k + 1) → ZMod 3 ↦ ∀ j ∈ ({0} : Finset (Fin (k + 1))), x j = 1) =
        1 / 2 := by
      rw [Finset.cubeDensity_forall_mem_eq (S := S) ⟨0, by decide⟩ ({0} : Finset (Fin (k + 1)))
        (fun _ ↦ 1) (fun _ _ ↦ by decide)]
      have hScard : S.card = 2 := by decide
      rw [hScard, Finset.card_singleton]; norm_num
    rw [← hcoord]
    refine Finset.cubeDensity_mono fun x hx hx0 i ↦ ?_
    have hx0' : x 0 = 1 := hx0 0 (Finset.mem_singleton_self 0)
    have hxi := Fintype.mem_piFinset.mp hx i.succ
    dsimp only [S] at hxi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
    dsimp only [φ, E]; rw [LinearMap.add_apply, LinearMap.proj_apply, LinearMap.proj_apply, hx0']
    rcases hxi with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
  refine ⟨by decide, hL0, fun k hk ↦ ⟨fun _ ↦ by decide, fun i j hij ↦ ?_, hdens k hk⟩, ?_⟩
  · have hsup0 : (Finset.univ.sup fun t ↦ Finset.sumsetThreshold S (E k t)) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ hL0.le)
    rw [hsup0, max_eq_left (Nat.zero_le 1)]; norm_num
    refine ⟨j.succ, (mem_zmodSupport_iff _ _).mpr ?_⟩
    have hij_succ : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
    simp [φ, hij_succ]
  · rintro ⟨a, ha, C, hC, hbound⟩
    let B : ℝ := max 1 (Real.log (4 * C))
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog4C_le : Real.log (4 * C) ≤ B := le_max_right _ _
    have hexp_le : Real.exp (-B) ≤ (4 * C)⁻¹ := by
      have h1 : Real.exp (-B) ≤ Real.exp (-Real.log (4 * C)) :=
        Real.exp_le_exp.mpr (neg_le_neg hlog4C_le)
      rwa [Real.exp_neg (Real.log (4 * C)), Real.exp_log (by positivity)] at h1
    let δ : ℝ := a / B
    have hδ_pos : 0 < δ := div_pos ha hB_pos
    have htend : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        3 ≤ k ∧ ‖Real.log (Real.log (k : ℝ))‖ ≤ δ * ‖Real.log (k : ℝ)‖ :=
      (Filter.eventually_ge_atTop 3).and
        ((Real.isLittleO_log_id_atTop.comp_tendsto htend).bound hδ_pos)
    obtain ⟨k, hk3, hk_o⟩ := hev.exists
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hexp1_lt : Real.exp 1 < (k : ℝ) := by
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith [Real.exp_one_lt_d9]
    have hlogk_gt : 1 < Real.log (k : ℝ) := (Real.lt_log_iff_exp_lt hk_pos).mpr hexp1_lt
    have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlogk_gt
    rw [Real.norm_of_nonneg hloglog_pos.le, Real.norm_of_nonneg (by linarith)] at hk_o
    have hmul_le : B * Real.log (Real.log (k : ℝ)) ≤ a * Real.log (k : ℝ) := by
      have h1 : Real.log (Real.log (k : ℝ)) * B ≤ (a / B * Real.log (k : ℝ)) * B :=
        mul_le_mul_of_nonneg_right hk_o hB_pos.le
      have h2 : a / B * Real.log (k : ℝ) * B = a * Real.log (k : ℝ) := by
        field_simp [hB_pos.ne']
      linarith
    have hpow_le : Real.log (k : ℝ) * (-a / Real.log (Real.log (k : ℝ))) ≤ -B := by
      rw [neg_div, mul_neg, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ hloglog_pos]
      linarith
    have hrpow_le : (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) ≤ (4 * C)⁻¹ := by
      rw [Real.rpow_def_of_pos hk_pos]
      exact (Real.exp_le_exp.mpr hpow_le).trans hexp_le
    have hupper : C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) ≤ 1 / 4 := by
      calc C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ)))
          ≤ C * (4 * C)⁻¹ := mul_le_mul_of_nonneg_left hrpow_le hC.le
        _ = 1 / 4 := by field_simp [hC.ne']
    have hlower : (1 / 2 : ℝ) ≤ C * (k : ℝ) ^ (-a / Real.log (Real.log (k : ℝ))) :=
      (hdens k (by omega)).trans (hbound k hk3)
    linarith

/-- Counterexample on `ZMod 3` (`S = {0, 1}`, `k = 9`, `n = 10`, `E _ = {1, 2}`) showing that
replacing `Finset.transSumsetThreshold` by the unshifted `Finset.sumsetThreshold` in
`cubeDensity_fin_le_of_sunflower` violates the upper bound `3 * (1 - β) ^ 9`. -/
theorem not_cubeDensity_sunflower_of_sumsetThreshold_zmod_three :
    let S : Finset (ZMod 3) := {0, 1}
    let E : Fin 9 → Finset (ZMod 3) := fun _ ↦ {1, 2}
    let φ₀ : (Fin 10 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 10 ↦ ZMod 3) 0
    let φ : Fin 9 → (Fin 10 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      fun i ↦ LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 10 ↦ ZMod 3) i.succ
    2 ≤ S.card ∧ (∀ i, E i ≠ Finset.univ) ∧
      IsLinearFormSunflower Finset.univ φ₀ (fun i ↦ φ₀ + φ i) ∧
      (∀ i, (Finset.univ.sup fun j ↦ Finset.sumsetThreshold S (E j)) ≤
        (φ i).zmodSupport.card) ∧
      ¬ (Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) ≤
          (3 : ℝ) * (1 - Finset.minNonzeroCubeProb 3 S) ^ 9) := by
  intro S E φ₀ φ
  have hsun : IsLinearFormSunflower Finset.univ φ₀ (fun i ↦ φ₀ + φ i) :=
    IsLinearFormSunflower.of_add fun i _ j _ hij ↦ by
      simp only [φ, zmodSupport_proj, Finset.disjoint_singleton]
      exact fun h ↦ hij (Fin.succ_inj.mp h)
  have hL0 : Finset.sumsetThreshold S {1, 2} = 0 :=
    Finset.sumsetThreshold_eq_zero_of_zero_notMem_of_zero_mem_S (by decide) (by decide)
  refine ⟨by decide, fun _ ↦ by decide, hsun, fun _ ↦ (Finset.sup_le fun _ _ ↦ hL0.le).trans
    (Nat.zero_le _), ?_⟩
  have hge : (1 / 4 : ℝ) ≤ Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) :=
    (quarter_le_cubeDensity_proj_eq (0 : Fin 10) 1 (by decide)).trans <|
      Finset.cubeDensity_mono fun x hx hx0 i ↦ by
        have hxi := Fintype.mem_piFinset.mp hx i.succ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
        simp only [φ₀, φ, E, LinearMap.add_apply, LinearMap.proj_apply, hx0]
        rcases hxi with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
  rw [Finset.minNonzeroCubeProb_bool 3]
  have hlt : (3 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (3 - 1)) ^ 9 < 1 / 4 := by norm_num
  linarith

/-- Counterexample on `ZMod 3` (`t = 2`, `r = 1`, `k = 12`) showing that in
`exists_sunflower_from_ball` the extracted sunflower cannot in general keep the original
center `φ₀ = 0`. -/
theorem not_exists_sunflower_same_center_zmod_three :
    let φ₀ : (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := 0
    let φ : Fin 12 → (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      fun _ ↦ LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 1 ↦ ZMod 3) 0
    (∀ i, (φ i).zmodSupport.card ≤ 1) ∧ 3 ^ 1 * (1 : ℕ).factorial * 2 ^ (1 + 1) ≤ 12 ∧
      ¬ ∃ I : Finset (Fin 12), 2 ≤ I.card ∧
          IsLinearFormSunflower I φ₀ (fun i ↦ φ₀ + φ i) := by
  intro φ₀ φ
  refine ⟨fun _ ↦ by simp [φ], by norm_num, fun ⟨I, hI, hsun⟩ ↦ ?_⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hdisj := (isLinearFormSunflower_iff I φ₀ (fun k ↦ φ₀ + φ k)).mp hsun hi hj hij
  simp [φ₀, φ] at hdisj

/-- Counterexample at `r = 0` (`p = 3`, `t = 2`, `k = 1`) showing that `p ^ r * r! * t ^ r ≤ k`
is insufficient to extract a `t`-element subset of `Fin k`. -/
theorem not_exists_sunflower_pow_r_at_zero_zmod_three :
    let φ₀ : (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := 0
    let φ : Fin 1 → (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := fun _ ↦ 0
    (∀ i, (φ i).zmodSupport.card ≤ 0) ∧ 3 ^ 0 * (0 : ℕ).factorial * 2 ^ 0 ≤ 1 ∧
      ¬ ∃ (I : Finset (Fin 1)) (φ₀' : (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3),
          2 ≤ I.card ∧ IsLinearFormSunflower I φ₀' (fun i ↦ φ₀ + φ i) := by
  intro φ₀ φ
  refine ⟨fun _ ↦ by simp [φ], by norm_num, fun ⟨I, _, hI, _⟩ ↦ ?_⟩
  have hle : I.card ≤ 1 := (Finset.card_le_univ I).trans_eq (Fintype.card_fin 1)
  omega

private lemma zmodFive_mem_bounds {c : ZMod 5}
    (hc : c ∈ ({1, 2, 3, 4} : Finset (ZMod 5))) :
    c ≠ 0 ∧ 1 ≤ c.val ∧ c.val ≤ 4 := by
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · exact ⟨by decide, by decide⟩
  · rcases Finset.mem_insert.mp hc' with rfl | hc''
    · exact ⟨by decide, by decide⟩
    · rcases Finset.mem_insert.mp hc'' with rfl | hc'''
      · exact ⟨by decide, by decide⟩
      · rw [Finset.mem_singleton.mp hc''']; exact ⟨by decide, by decide⟩

private lemma not_sunflower_zmodFive_aux
    (φ : Fin 24 → (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5)
    (zFun : Fin 24 → Fin 3) (cFun : Fin 24 → ZMod 5)
    (hc_ne : ∀ i : Fin 24, cFun i ≠ 0)
    (hsupp_eq : ∀ i : Fin 24, (φ i).zmodSupport = {zFun i})
    (hphi_def : ∀ i : Fin 24,
      φ i = cFun i • LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 3 ↦ ZMod 5) (zFun i))
    (hphi_eq_iff : ∀ (i : Fin 24) (z : Fin 3) (c : ZMod 5), c ≠ 0 →
      (φ i = c • LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 3 ↦ ZMod 5) z ↔
        zFun i = z ∧ cFun i = c))
    (hz_eq_nat : ∀ i : Fin 24, (zFun i).1 = i.1 / 8)
    (hc_eq_nat : ∀ i : Fin 24, (cFun i).val = (i.1 % 8) / 2 + 1)
    {I : Finset (Fin 24)} {φ₀' : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5}
    (hI4 : 4 ≤ I.card) (hsun : IsLinearFormSunflower I φ₀' φ) : False := by
  classical
  rw [isLinearFormSunflower_iff] at hsun
  by_cases h0 : φ₀'.zmodSupport.card = 0
  · have hφ₀ : φ₀' = 0 := (zmodSupport_eq_empty_iff φ₀').mp (Finset.card_eq_zero.mp h0)
    have hlt : (Finset.univ : Finset (Fin 3)).card < I.card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, hi, j, hj, hij, hz⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := zFun) hlt (fun _ _ ↦ Finset.mem_univ _)
    have hdisj := hsun hi hj hij
    rw [hφ₀, sub_zero, sub_zero, hsupp_eq i, hsupp_eq j, hz] at hdisj
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
  · by_cases h1 : φ₀'.zmodSupport.card = 1
    · obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp h1
      let Ieq : Finset (Fin 24) := I.filter fun i ↦ φ i = φ₀'
      have hIeq_le : Ieq.card ≤ 2 := by
        by_contra hgt
        have h3 : 2 < Ieq.card := by omega
        obtain ⟨i₁, hi₁, _⟩ := Finset.one_lt_card.mp (by omega : 1 < Ieq.card)
        let J := Ieq.erase i₁
        have hJ_card : 1 < J.card := by rw [Finset.card_erase_of_mem hi₁]; omega
        obtain ⟨i₂, hi₂, i₃, hi₃, h23⟩ := Finset.one_lt_card.mp hJ_card
        obtain ⟨h12, hi₂'⟩ := Finset.mem_erase.mp hi₂
        obtain ⟨h13, hi₃'⟩ := Finset.mem_erase.mp hi₃
        have heq12 : φ i₁ =
            cFun i₂ • LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 3 ↦ ZMod 5) (zFun i₂) :=
          ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂').2.symm).trans
            (hphi_def i₂)
        have heq13 : φ i₁ =
            cFun i₃ • LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 3 ↦ ZMod 5) (zFun i₃) :=
          ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₃').2.symm).trans
            (hphi_def i₃)
        obtain ⟨hz12, hc12⟩ := (hphi_eq_iff i₁ (zFun i₂) (cFun i₂) (hc_ne i₂)).mp heq12
        obtain ⟨hz13, hc13⟩ := (hphi_eq_iff i₁ (zFun i₃) (cFun i₃) (hc_ne i₃)).mp heq13
        have hz12' : i₁.1 / 8 = i₂.1 / 8 := by
          have := congrArg Fin.val hz12; rwa [hz_eq_nat i₁, hz_eq_nat i₂] at this
        have hz13' : i₁.1 / 8 = i₃.1 / 8 := by
          have := congrArg Fin.val hz13; rwa [hz_eq_nat i₁, hz_eq_nat i₃] at this
        have hc12' : (i₁.1 % 8) / 2 = (i₂.1 % 8) / 2 := by
          have hv := congrArg ZMod.val hc12; rw [hc_eq_nat i₁, hc_eq_nat i₂] at hv; omega
        have hc13' : (i₁.1 % 8) / 2 = (i₃.1 % 8) / 2 := by
          have hv := congrArg ZMod.val hc13; rw [hc_eq_nat i₁, hc_eq_nat i₃] at hv; omega
        have hn12 : i₁.1 ≠ i₂.1 := fun h ↦ h12.symm (Fin.ext h)
        have hn13 : i₁.1 ≠ i₃.1 := fun h ↦ h13.symm (Fin.ext h)
        have hn23 : i₂.1 ≠ i₃.1 := fun h ↦ h23 (Fin.ext h)
        omega
      have hsplit : (I \ Ieq).card + Ieq.card = I.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I)
      have hdiff_card : 1 < (I \ Ieq).card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hdiff_card
      have hz₀_mem : ∀ k ∈ I \ Ieq, z₀ ∈ (φ k - φ₀').zmodSupport := fun k hk ↦ by
        have hne_k : φ k ≠ φ₀' := fun heq ↦
          (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk).1, heq⟩)
        rw [mem_zmodSupport_iff, LinearMap.sub_apply]
        intro hsub0
        have hev0 : φ k (Pi.single z₀ 1) = φ₀' (Pi.single z₀ 1) := sub_eq_zero.mp hsub0
        have hφ₀_ne : φ₀' (Pi.single z₀ 1) ≠ 0 :=
          (mem_zmodSupport_iff φ₀' z₀).mp (hz₀ ▸ Finset.mem_singleton_self z₀)
        have hz_in : z₀ ∈ (φ k).zmodSupport :=
          (mem_zmodSupport_iff (φ k) z₀).mpr (hev0 ▸ hφ₀_ne)
        rw [hsupp_eq k, Finset.mem_singleton] at hz_in
        apply hne_k; refine LinearMap.ext fun x ↦ ?_
        rw [linearForm_apply_eq_sum_zmodSupport (φ k),
          linearForm_apply_eq_sum_zmodSupport φ₀', hsupp_eq k, hz₀, ← hz_in,
          Finset.sum_singleton, Finset.sum_singleton, hev0]
      have hdisj := hsun (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 hij
      exact Finset.disjoint_left.mp hdisj (hz₀_mem i hi) (hz₀_mem j hj)
    · have h2 : 2 ≤ φ₀'.zmodSupport.card := by omega
      obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp h2
      have hcover : ∀ i : Fin 24,
          z₁ ∈ (φ i - φ₀').zmodSupport ∨ z₂ ∈ (φ i - φ₀').zmodSupport := fun i ↦ by
        have hmem : ∀ z ∈ φ₀'.zmodSupport, z ∉ (φ i).zmodSupport →
            z ∈ (φ i - φ₀').zmodSupport := fun z hzp hzi ↦ by
          rw [mem_zmodSupport_iff, LinearMap.sub_apply]
          have hzi0 : φ i (Pi.single z 1) = 0 :=
            not_ne_iff.mp ((mem_zmodSupport_iff (φ i) z).not.mp hzi)
          rw [hzi0, zero_sub, neg_ne_zero]
          exact (mem_zmodSupport_iff φ₀' z).mp hzp
        by_cases h1i : z₁ ∈ (φ i).zmodSupport
        · right; refine hmem z₂ hz₂ fun h2i ↦ hz12 ?_
          rw [hsupp_eq i, Finset.mem_singleton] at h1i h2i
          exact h1i.trans h2i.symm
        · left; exact hmem z₁ hz₁ h1i
      have hlt : (Finset.univ : Finset Bool).card < I.card := by
        rw [Finset.card_univ, Fintype.card_bool]; omega
      obtain ⟨i, hi, j, hj, hij, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
        (fun _ _ ↦ Finset.mem_univ _)
        (f := fun k ↦ decide (z₁ ∈ (φ k - φ₀').zmodSupport))
      have hdisj := hsun hi hj hij
      by_cases hbi : z₁ ∈ (φ i - φ₀').zmodSupport
      · have hbj : z₁ ∈ (φ j - φ₀').zmodSupport := by
          have := congrArg (· = true) hfeq; simpa [hbi] using this
        exact Finset.disjoint_left.mp hdisj hbi hbj
      · have hbj : z₁ ∉ (φ j - φ₀').zmodSupport := by
          have := congrArg (· = true) hfeq; simpa [hbi] using this
        exact Finset.disjoint_left.mp hdisj
          ((hcover i).resolve_left hbi) ((hcover j).resolve_left hbj)

/-- Counterexample on `ZMod 5` (`r = 1`, `t = 4`, `k = 24`, `n = 3`) showing that the threshold
`p ^ r * r! * t ^ r ≤ k` does not guarantee a `t`-element sunflower even allowing an arbitrary
shifted center `φ₀'`: repeating each of the `12` nonzero `1`-sparse forms `c • proj z`
(`z : Fin 3`, `c ∈ {1, 2, 3, 4}`) twice yields `24 ≥ 5 ^ 1 * 1! * 4 ^ 1` forms of support size
`1` with no `4`-element sunflower. -/
theorem not_exists_sunflower_pow_r_at_one_zmod_five :
    let φ : Fin 24 → (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      fun i ↦ (((i.1 % 8) / 2 + 1 : ℕ) : ZMod 5) •
        LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 3 ↦ ZMod 5) ⟨i.1 / 8, by omega⟩
    (∀ i, (φ i).zmodSupport.card ≤ 1) ∧
    (∀ (z : Fin 3) (c : ZMod 5), c ∈ ({1, 2, 3, 4} : Finset (ZMod 5)) →
      ∃ i₁ i₂ : Fin 24, i₁ ≠ i₂ ∧ ∀ i : Fin 24,
        φ i = c • LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 3 ↦ ZMod 5) z ↔
          i = i₁ ∨ i = i₂) ∧
    5 ^ 1 * (1 : ℕ).factorial * 4 ^ 1 ≤ 24 ∧
    ¬ ∃ (I : Finset (Fin 24)) (φ₀' : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5),
      4 ≤ I.card ∧ IsLinearFormSunflower I φ₀' φ := by
  intro φ
  let zFun : Fin 24 → Fin 3 := fun i ↦ ⟨i.1 / 8, by omega⟩
  let cFun : Fin 24 → ZMod 5 := fun i ↦ (((i.1 % 8) / 2 + 1 : ℕ) : ZMod 5)
  have hc_ne : ∀ i : Fin 24, cFun i ≠ 0 := fun i ↦ by
    have hlt : (i.1 % 8) / 2 + 1 < 5 := by omega
    have hpos : 0 < (i.1 % 8) / 2 + 1 := Nat.succ_pos _
    intro h0
    exact Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff _ 5).mp h0)
  have hsupp_eq : ∀ i : Fin 24, (φ i).zmodSupport = {zFun i} := fun i ↦ by
    change (cFun i • LinearMap.proj (R := ZMod 5)
      (φ := fun _ : Fin 3 ↦ ZMod 5) (zFun i)).zmodSupport = {zFun i}
    rw [zmodSupport_smul (hc_ne i), zmodSupport_proj]
  have hphi_eq_iff : ∀ (i : Fin 24) (z : Fin 3) (c : ZMod 5), c ≠ 0 →
      (φ i = c • LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 3 ↦ ZMod 5) z ↔
        zFun i = z ∧ cFun i = c) := fun i z c hc ↦ by
    constructor
    · intro heq
      have hsup := congrArg zmodSupport heq
      rw [hsupp_eq i, zmodSupport_smul hc, zmodSupport_proj] at hsup
      have hsup' : zFun i = z := Finset.singleton_injective hsup
      have heval := congrArg (fun f : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5 ↦ f (Pi.single z 1)) heq
      simp only [φ, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at heval
      have hz_eq : (⟨i.1 / 8, by omega⟩ : Fin 3) = z := hsup'
      rw [hz_eq, Pi.single_eq_same, mul_one, mul_one] at heval
      exact ⟨hsup', heval⟩
    · rintro ⟨rfl, rfl⟩; rfl
  refine ⟨fun i ↦ by rw [hsupp_eq i, Finset.card_singleton], ?_, by norm_num, ?_⟩
  · intro z c hc
    obtain ⟨hc_ne0, hc1, hc4⟩ := zmodFive_mem_bounds hc
    let m : ℕ := c.val - 1
    have hm4 : m < 4 := by omega
    have hm_cast : ((m + 1 : ℕ) : ZMod 5) = c := by
      rw [show m + 1 = c.val by omega, ZMod.natCast_zmod_val]
    let i₁ : Fin 24 := ⟨8 * z.1 + 2 * m, by have := z.isLt; omega⟩
    let i₂ : Fin 24 := ⟨8 * z.1 + 2 * m + 1, by have := z.isLt; omega⟩
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
    refine ⟨i₁, i₂, hi₁₂, fun i ↦ ?_⟩
    rw [hphi_eq_iff i z c hc_ne0]
    constructor
    · rintro ⟨hz, hc_eq⟩
      have hz_val : i.1 / 8 = z.1 := congrArg Fin.val hz
      have hc_nat : (i.1 % 8) / 2 + 1 = m + 1 := by
        have hv := congrArg ZMod.val (hc_eq.trans hm_cast.symm)
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      rcases Nat.even_or_odd (i.1 % 8) with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; exact Fin.ext (by dsimp [i₁]; omega)
      · right; exact Fin.ext (by dsimp [i₂]; omega)
    · rintro (rfl | rfl)
      · refine ⟨Fin.ext (by dsimp [zFun, i₁]; omega), ?_⟩
        rw [← hm_cast]; dsimp [cFun, i₁]; congr 1; omega
      · refine ⟨Fin.ext (by dsimp [zFun, i₂]; omega), ?_⟩
        rw [← hm_cast]; dsimp [cFun, i₂]; congr 1; omega
  · rintro ⟨I, φ₀', hI4, hsun⟩
    exact not_sunflower_zmodFive_aux φ zFun cFun hc_ne hsupp_eq (fun _ ↦ rfl) hphi_eq_iff
      (fun _ ↦ rfl) (fun i ↦ by dsimp [cFun]; rw [ZMod.val_natCast_of_lt (by omega)]) hI4 hsun

/-- Counterexample on `ZMod 3` (`S = {0, 1}`, `r = 1`, `k = 300`, `E _ = {0}`) showing that
omitting pairwise support separation in `cubeDensity_le_pow_of_ball` fails even when every form
satisfies `transSumsetThreshold S (E i) ≤ (φ i).zmodSupport.card ≤ r`. -/
theorem not_cubeDensity_ball_without_sep_zmod_three :
    let S : Finset (ZMod 3) := {0, 1}
    let E : Fin 300 → Finset (ZMod 3) := fun _ ↦ {0}
    let φ₀ : (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := 0
    let φ : Fin 300 → (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      fun _ ↦ LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 1 ↦ ZMod 3) 0
    2 ≤ S.card ∧ (∀ i, E i ≠ Finset.univ) ∧
      (∀ i, (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) ≤
        (φ i).zmodSupport.card ∧ (φ i).zmodSupport.card ≤ 1) ∧
      ¬ (Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) ≤
          (3 : ℝ) * (1 - Finset.minNonzeroCubeProb 3 S) ^ 9) := by
  intro S E φ₀ φ
  have hL_le : Finset.transSumsetThreshold S {0} ≤ 1 := Finset.transSumsetThreshold_le_card S {0}
  refine ⟨by decide, fun _ ↦ by decide, fun i ↦ ?_, ?_⟩
  · rw [show (φ i).zmodSupport.card = 1 by simp [φ]]
    exact ⟨Finset.sup_le fun _ _ ↦ hL_le, le_rfl⟩
  · have hge : (1 / 4 : ℝ) ≤ Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) := by
      rw [Finset.cubeDensity_congr (Q := fun x : Fin 1 → ZMod 3 ↦ x 0 = 0)
        (fun x _ ↦ ⟨fun h ↦ by simpa [φ₀, φ, E] using h 0, fun hx0 _ ↦ by simp [φ₀, φ, E, hx0]⟩)]
      exact quarter_le_cubeDensity_proj_eq 0 0 (by decide)
    rw [Finset.minNonzeroCubeProb_bool 3]
    have hlt : (3 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (3 - 1)) ^ 9 < 1 / 4 := by norm_num
    linarith

/-- Counterexample on `ZMod 3` (`S = {0, 1}`, `E₀ = {0}`, `φ₀ = proj 0`, `k = 1`, `ε = 1 / 4`)
showing that the reversed `≤` sufficiency inequality (`line 312` of `arXiv:2405.04391v1`) holds
while `Finset.cubeDensity S (fun x ↦ φ₀ x ∈ E₀) = 1 / 2 > ε`. -/
theorem not_four_terms_reversed_ineq :
    let S : Finset (ZMod 3) := {0, 1}
    let E₀ : Finset (ZMod 3) := {0}
    let φ₀ : (Fin 1 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 1 ↦ ZMod 3) 0
    let ε : ℝ := 1 / 4
    let u : ℕ := Nat.ceil (3 * Real.log (2 / ε))
    let r : ℕ := Nat.floor (5 * (3 : ℝ) ^ 4 * Real.log (2 / ε))
    E₀ ≠ Finset.univ ∧
    (1 : ℝ) ≤ 2 * (3 : ℝ) ^ (u + r) * (r.factorial : ℝ) *
      ((Finset.minNonzeroCubeProb 3 S)⁻¹ * Real.log (3 / ε)) ^ r ∧
    Finset.cubeDensity S (fun x ↦ φ₀ x ∈ E₀) = 1 / 2 ∧
    ε < Finset.cubeDensity S (fun x ↦ φ₀ x ∈ E₀) := by
  intro S E₀ φ₀ ε u r
  have hmin : Finset.minNonzeroCubeProb 3 S = 1 / 4 := by
    rw [Finset.minNonzeroCubeProb_bool 3]; norm_num
  have hlog : 1 < Real.log (3 / ε) := by
    rw [Real.lt_log_iff_exp_lt (by dsimp [ε]; norm_num)]
    dsimp [ε]; linarith [Real.exp_one_lt_d9]
  have hterm : 1 ≤ (Finset.minNonzeroCubeProb 3 S)⁻¹ * Real.log (3 / ε) := by
    rw [hmin]; nlinarith
  have hineq : (1 : ℝ) ≤ 2 * (3 : ℝ) ^ (u + r) * (r.factorial : ℝ) *
      ((Finset.minNonzeroCubeProb 3 S)⁻¹ * Real.log (3 / ε)) ^ r := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (u + r) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have h3 : (1 : ℝ) ≤ ((Finset.minNonzeroCubeProb 3 S)⁻¹ * Real.log (3 / ε)) ^ r :=
      one_le_pow₀ hterm
    have h12 : (1 : ℝ) ≤ 2 * (3 : ℝ) ^ (u + r) := by linarith
    have h123 : (1 : ℝ) ≤ 2 * (3 : ℝ) ^ (u + r) * (r.factorial : ℝ) := by nlinarith
    nlinarith
  have hdens : Finset.cubeDensity S (fun x ↦ φ₀ x ∈ E₀) = 1 / 2 := by
    rw [Finset.cubeDensity_congr (Q := fun x ↦ ∀ j ∈ ({0} : Finset (Fin 1)), x j = 0)
      (fun x _ ↦ by simp [φ₀, E₀]),
      Finset.cubeDensity_forall_mem_eq (S := S) ⟨0, by decide⟩ ({0} : Finset (Fin 1))
        (fun _ ↦ 0) (fun _ _ ↦ by decide)]
    have hScard : S.card = 2 := by decide
    rw [hScard, Finset.card_singleton]; norm_num
  exact ⟨by decide, hineq, hdens, by rw [hdens]; dsimp [ε]; norm_num⟩

end MainAndBallsErrata

/-! ### Section 2.1 Example 2 Upper Limit Discrepancy -/

section Example2Errata

/-- Formalization note for Example 2 (`arXiv:2405.04391v1`, line 208): with the literal upper
index `2 * i * q` (matching `2(i - 1)q`), every half-block `blockProjSum p n (2 * i * q)
(2 * i * q)` vanishes, so `φ_new = 0` and at `a = 0` the combination `φ_new - ∑ i, a i • φ i`
has coordinate support cardinality `0 < r` whenever `1 ≤ r`. -/
theorem example2_literal_psi_vanishes {p r n : ℕ} (hr : 1 ≤ r) :
    let q : ℕ := (p - 1) / 2
    let k : ℕ := r ⌈/⌉ q
    let ψ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      fun i ↦ blockProjSum p n (2 * i.1 * q) (2 * i.1 * q)
    let ρ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      fun i ↦ blockProjSum p n ((2 * i.1 + 1) * q) ((2 * i.1 + 2) * q)
    let φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun i ↦ ψ i + ρ i
    let φ_new : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := ∑ i : Fin k, ψ i
    let a : Fin k → ZMod p := 0
    (∀ i, ψ i = 0) ∧
    φ_new = 0 ∧
    (φ_new - ∑ i, a i • φ i).zmodSupport.card = 0 ∧
    (φ_new - ∑ i, a i • φ i).zmodSupport.card < r := by
  intro q k ψ ρ φ φ_new a
  have hψ : ∀ i, ψ i = 0 := fun i ↦ LinearMap.ext fun x ↦ by
    rw [blockProjSum_apply]
    exact Finset.sum_eq_zero fun j hj ↦ by
      exfalso; have := (Finset.mem_filter.mp hj).2; omega
  have hnew : φ_new = 0 := Finset.sum_eq_zero fun i _ ↦ hψ i
  have hcomb : φ_new - ∑ i, a i • φ i = 0 := by
    rw [hnew, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [a]
  have hcard : (φ_new - ∑ i, a i • φ i).zmodSupport.card = 0 := by
    rw [hcomb, zmodSupport_zero, Finset.card_empty]
  exact ⟨hψ, hnew, hcard, hcard ▸ hr⟩

end Example2Errata

/-! ### Section 4 Discrepancy Counterexamples -/

section OpenQuestionsErrata

private lemma finsuppFormProj_single_zero {p N : ℕ} (hN : 0 < N) (x : Fin N → ZMod p) :
    finsuppFormProj N (Finsupp.single 0 (1 : ZMod p)) x = x ⟨0, hN⟩ := by
  rw [finsuppFormProj_apply, Finset.sum_eq_single ⟨0, hN⟩]
  · simp
  · intro j _ hj
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Formalization note on the density-reducing definition (`arXiv:2405.04391v1`, line 364): for
the coordinate-zeroing family `φ i = Finsupp.single i 1`, `E _ = {0}` on `S = {0, 1} ⊆ ZMod 3`,
every finite subfamily `I'` has `satisfyingSetDensity S φ E I' = 2⁻¹ ^ I'.card > 0`, refuting any
upper bound `F I'.card` with `F : ℕ → ℕ` tending to `0` at infinity (`Filter.Tendsto F atTop
(𝓝 0)`). -/
theorem not_coordZero_densityReducing_natCodomain :
    let S : Finset (ZMod 3) := {0, 1}
    let φ : ℕ → ℕ →₀ ZMod 3 := fun i ↦ Finsupp.single i 1
    let E : ℕ → Finset (ZMod 3) := fun _ ↦ {0}
    (∀ I' : Finset ℕ, satisfyingSetDensity S φ E I' = (2 : ℝ)⁻¹ ^ I'.card) ∧
    (∀ I' : Finset ℕ, (0 : ℝ) < satisfyingSetDensity S φ E I') ∧
    ¬ ∃ F : ℕ → ℕ, Filter.Tendsto F Filter.atTop (𝓝 0) ∧
      ∀ I' : Finset ℕ, satisfyingSetDensity S φ E I' ≤ (F I'.card : ℝ) := by
  classical
  intro S φ E
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hdens : ∀ I' : Finset ℕ, satisfyingSetDensity S φ E I' = (2 : ℝ)⁻¹ ^ I'.card := fun I' ↦ by
    let N : ℕ := finsuppSupportBound φ I'
    have hN : ∀ i ∈ I', i < N := fun i hi ↦ (finsuppSupportBound_le_iff φ I' N).mp le_rfl i hi i
      (Finsupp.mem_support_iff.mpr (by simp [φ, h10]))
    let J : Finset (Fin N) := I'.attach.image fun i ↦ ⟨i.1, hN i.1 i.2⟩
    have hJ_card : J.card = I'.card :=
      (Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (congrArg Fin.val h)).trans
        Finset.card_attach
    have hproj_single : ∀ i (hi : i < N) (x : Fin N → ZMod 3),
        finsuppFormProj N (φ i) x = x ⟨i, hi⟩ := fun i hi x ↦ by
      rw [finsuppFormProj_apply, Finset.sum_eq_single ⟨i, hi⟩
        (fun k _ hki ↦ by simp [φ, Fin.ext_iff.not.mp hki])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp [φ]
    have hcongr : Finset.cubeDensity S (fun x : Fin N → ZMod 3 ↦
        ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i) =
        Finset.cubeDensity S (fun x : Fin N → ZMod 3 ↦ ∀ j ∈ J, x j = 0) :=
      Finset.cubeDensity_congr fun x _ ↦ ⟨fun hx j hj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        simpa [E, hproj_single i.1 (hN i.1 i.2) x] using hx i.1 i.2,
        fun hx i hi ↦ by
          have hxj := hx ⟨i, hN i hi⟩ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
          simp [E, hproj_single i (hN i hi) x, hxj]⟩
    rw [satisfyingSetDensity_def, hcongr,
      Finset.cubeDensity_forall_mem_eq (S := S) ⟨0, by decide⟩ J (fun _ ↦ 0)
        (fun _ _ ↦ by decide)]
    have hcard : S.card = 2 := by decide
    rw [hcard, hJ_card, zpow_neg, zpow_natCast, inv_pow]
    norm_num
  have hpos : ∀ I' : Finset ℕ, (0 : ℝ) < satisfyingSetDensity S φ E I' := fun I' ↦ by
    rw [hdens I']; positivity
  refine ⟨hdens, hpos, ?_⟩
  rintro ⟨F, hF_tend, hF_le⟩
  have h0_nhds : ({0} : Set ℕ) ∈ 𝓝 (0 : ℕ) := (isOpen_discrete _).mem_nhds rfl
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hF_tend h0_nhds)
  have hFK : F K = 0 := Set.mem_singleton_iff.mp (hK K le_rfl)
  have hle := hF_le (Finset.range K)
  rw [Finset.card_range, hFK, Nat.cast_zero] at hle
  exact absurd (lt_of_lt_of_le (hpos (Finset.range K)) hle) (lt_irrefl 0)

private lemma tri_succ (m : ℕ) : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  rw [show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
    Nat.add_mul_div_left _ _ Nat.zero_lt_two]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))

private lemma tri_add_inj {m₁ m₂ t₁ t₂ : ℕ} (ht₁ : t₁ < m₁ + 1) (ht₂ : t₂ < m₂ + 1)
    (heq : m₁ * (m₁ + 1) / 2 + t₁ = m₂ * (m₂ + 1) / 2 + t₂) : m₁ = m₂ ∧ t₁ = t₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : m₁ * (m₁ + 1) / 2 + t₁ < (m₁ + 1) * (m₁ + 2) / 2 := by rw [tri_succ]; omega
      have h2 : (m₁ + 1) * (m₁ + 2) / 2 ≤ m₂ * (m₂ + 1) / 2 := tri_mono hlt
      omega
    · have h1 : m₂ * (m₂ + 1) / 2 + t₂ < (m₂ + 1) * (m₂ + 2) / 2 := by rw [tri_succ]; omega
      have h2 : (m₂ + 1) * (m₂ + 2) / 2 ≤ m₁ * (m₁ + 1) / 2 := tri_mono hlt
      omega
  subst hm
  exact ⟨rfl, by omega⟩

private lemma finsuppFormProj_single_at {p N c : ℕ} (hc : c < N) (x : Fin N → ZMod p) :
    finsuppFormProj N (Finsupp.single c (1 : ZMod p)) x = x ⟨c, hc⟩ := by
  rw [finsuppFormProj_apply, Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro j _ hj
    have hjc : (j : ℕ) ≠ c := fun h ↦ hj (Fin.ext h)
    simp [hjc]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Counterexample for the Section 4.2 bounded-ball criterion (`arXiv:2405.04391v1`, line 368):
over `ZMod 3`, `S = {0, 1}`, `E _ = {0, 1}`, the injective family `φ ⟨m, j⟩ = σ m + single (odd) 1`
(where `σ m` sums `m + 1` disjoint even coordinates) has every individual ball of every radius
`r : ℕ` finite (hence `Set.range φ` cannot be covered by finitely many balls of any radius `r`),
yet fails `IsDensityReducing` because `satisfyingSetDensity` on each `m`-th block stays at least
`1 / 4`. -/
theorem not_isDensityReducing_of_no_finite_ball_cover :
    let S : Finset (ZMod 3) := {0, 1}
    let ι := Σ m : ℕ, Fin (m + 1)
    let σ : ℕ → (ℕ →₀ ZMod 3) :=
      fun m ↦ ∑ t : Fin (m + 1), Finsupp.single (2 * (m * (m + 1) / 2 + t.1)) 1
    let φ : ι → (ℕ →₀ ZMod 3) :=
      fun ⟨m, j⟩ ↦ σ m + Finsupp.single (2 * (m * (m + 1) / 2 + j.1) + 1) 1
    let E : ι → Finset (ZMod 3) := fun _ ↦ {0, 1}
    (∀ i, E i ≠ Finset.univ) ∧
    Function.Injective φ ∧
    (∀ (r : ℕ) (ψ : ℕ →₀ ZMod 3), ({i : ι | (φ i - ψ).support.card ≤ r} : Set ι).Finite) ∧
    (∀ (r : ℕ) (C : Finset (ℕ →₀ ZMod 3)),
      ¬ (Set.range φ ⊆ ⋃ ψ ∈ C, {f : ℕ →₀ ZMod 3 | (f - ψ).support.card ≤ r})) ∧
    ¬ IsDensityReducing S φ E := by
  intro S ι σ φ E
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hE : ∀ i, E i ≠ Finset.univ := fun i heq ↦ by
    have hmem : (2 : ZMod 3) ∈ E i := heq.symm ▸ Finset.mem_univ 2
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hmem
    revert hmem; decide
  have hσ_odd : ∀ m k, (σ m) (2 * k + 1) = 0 := fun m k ↦ by
    dsimp [σ]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun t _ ↦ Finsupp.single_eq_of_ne (by omega)
  have hσ_even : ∀ m (t₀ : Fin (m + 1)),
      (σ m) (2 * (m * (m + 1) / 2 + t₀.1)) = 1 := fun m t₀ ↦ by
    dsimp [σ]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single t₀]
    · exact Finsupp.single_eq_same
    · intro t _ hne
      have hne_val : t.1 ≠ t₀.1 := Fin.val_ne_of_ne hne
      exact Finsupp.single_eq_of_ne (by omega)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hinj : Function.Injective φ := by
    rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ hφ
    have hval := congrFun (congrArg DFunLike.coe hφ) (2 * (m₁ * (m₁ + 1) / 2 + j₁.1) + 1)
    dsimp [φ] at hval
    rw [hσ_odd, hσ_odd, zero_add, zero_add, Finsupp.single_eq_same] at hval
    have heq_coord : 2 * (m₂ * (m₂ + 1) / 2 + j₂.1) + 1 =
        2 * (m₁ * (m₁ + 1) / 2 + j₁.1) + 1 := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hval
      exact h10 hval
    have htri := tri_add_inj j₂.isLt j₁.isLt (by omega)
    rcases htri with ⟨hm, hj⟩
    subst hm
    exact congrArg (Sigma.mk m₂) (Fin.ext hj.symm)
  have hball_fin : ∀ (r : ℕ) (ψ : ℕ →₀ ZMod 3),
      ({i : ι | (φ i - ψ).support.card ≤ r} : Set ι).Finite := fun r ψ ↦ by
    let B : Finset ι :=
      (Finset.range (r + ψ.support.card + 1)).sigma fun m ↦ (Finset.univ : Finset (Fin (m + 1)))
    refine (B.finite_toSet).subset fun ⟨m, j⟩ hm ↦ ?_
    have hsupp_ge : m + 1 ≤ (φ ⟨m, j⟩).support.card := by
      let f : Fin (m + 1) → ℕ := fun t ↦ 2 * (m * (m + 1) / 2 + t.1)
      have hf_inj : Function.Injective f := fun a b hab ↦
        Fin.ext (by dsimp [f] at hab; omega)
      have hf_mem : ∀ t : Fin (m + 1), f t ∈ (φ ⟨m, j⟩).support := fun t ↦ by
        rw [Finsupp.mem_support_iff]
        dsimp [φ, f]
        rw [hσ_even m t, Finsupp.single_eq_of_ne (by omega), add_zero]
        exact h10
      calc
        m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := (Finset.card_fin _).symm
        _ ≤ (φ ⟨m, j⟩).support.card :=
            Finset.card_le_card_of_injOn f (fun t _ ↦ hf_mem t) (fun a _ b _ h ↦ hf_inj h)
    have hsub_add : (φ ⟨m, j⟩).support ⊆ (φ ⟨m, j⟩ - ψ).support ∪ ψ.support := by
      simpa only [sub_add_cancel] using (Finsupp.support_add :
        ((φ ⟨m, j⟩ - ψ) + ψ).support ⊆ (φ ⟨m, j⟩ - ψ).support ∪ ψ.support)
    have hcard_le : (φ ⟨m, j⟩).support.card ≤ r + ψ.support.card :=
      (Finset.card_le_card hsub_add).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hm _))
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (show m < r + ψ.support.card + 1 by omega), Finset.mem_univ _⟩)
  have hno_cover : ∀ (r : ℕ) (C : Finset (ℕ →₀ ZMod 3)),
      ¬ (Set.range φ ⊆ ⋃ ψ ∈ C, {f : ℕ →₀ ZMod 3 | (f - ψ).support.card ≤ r}) := by
    intro r C hcov
    have huniv : (Set.univ : Set ι) ⊆ ⋃ ψ ∈ C, {i : ι | (φ i - ψ).support.card ≤ r} := by
      intro i _
      obtain ⟨ψ, hψC, hball⟩ := Set.mem_iUnion₂.mp (hcov ⟨i, rfl⟩)
      exact Set.mem_biUnion hψC hball
    have hfin_univ : (Set.univ : Set ι).Finite :=
      ((C.finite_toSet).biUnion fun ψ _ ↦ hball_fin r ψ).subset huniv
    have hinf_ι : (Set.univ : Set ι).Infinite := by
      let g : ℕ → ι := fun m ↦ ⟨m, ⟨0, Nat.zero_lt_succ m⟩⟩
      have hg : Function.Injective g := fun a b hab ↦ congrArg Sigma.fst hab
      exact (Set.infinite_range_of_injective hg).mono (Set.subset_univ _)
    exact hinf_ι hfin_univ
  refine ⟨hE, hinj, hball_fin, hno_cover, ?_⟩
  intro hdr
  obtain ⟨k, hk⟩ := (isDensityReducing_iff_forall_pos S φ E).mp hdr (1 / 8) (by norm_num)
  let I' : Finset ι := (Finset.univ : Finset (Fin (k + 1))).image fun j ↦ ⟨k, j⟩
  have hI'_card : k ≤ I'.card := by
    have hinj_j : Function.Injective (fun j : Fin (k + 1) ↦ (⟨k, j⟩ : ι)) := fun a b h ↦
      Fin.ext (by simpa using congrArg (fun x : ι ↦ x.2.1) h)
    rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    omega
  let N : ℕ := 2 * ((k + 1) * (k + 2) / 2)
  have hN_supp : ∀ i ∈ I', ∀ c ∈ (φ i).support, c < N := fun i hi c hc ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_union.mp (Finsupp.support_add hc) with hcσ | hcs
    · have hcσ_nz : (σ k) c ≠ 0 := Finsupp.mem_support_iff.mp hcσ
      by_contra hge
      apply hcσ_nz
      dsimp [σ]
      rw [Finsupp.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun t _ ↦ Finsupp.single_eq_of_ne (by
        have hlt : 2 * (k * (k + 1) / 2 + t.1) < N := by
          dsimp [N]; rw [tri_succ]; have := t.isLt; omega
        omega)
    · have hcs_nz : (Finsupp.single (2 * (k * (k + 1) / 2 + j.1) + 1) (1 : ZMod 3)) c ≠ 0 :=
        Finsupp.mem_support_iff.mp hcs
      by_contra hge
      apply hcs_nz
      exact Finsupp.single_eq_of_ne (by
        have hlt : 2 * (k * (k + 1) / 2 + j.1) + 1 < N := by
          dsimp [N]; rw [tri_succ]; have := j.isLt; omega
        omega)
  have hSne : S.Nonempty := ⟨0, by decide⟩
  have hdens_ge : (1 / 4 : ℝ) ≤ satisfyingSetDensity S φ E I' := by
    rw [satisfyingSetDensity_eq_cubeDensity_of_forall_lt hSne φ E I' hN_supp]
    have hmono : Finset.cubeDensity S (fun x : Fin N → ZMod 3 ↦ finsuppFormProj N (σ k) x = 0) ≤
        Finset.cubeDensity S
          (fun x : Fin N → ZMod 3 ↦ ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i) := by
      refine Finset.cubeDensity_mono fun x hx hσ0 i hi ↦ ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      have hlt : 2 * (k * (k + 1) / 2 + j.1) + 1 < N := by
        dsimp [N]; rw [tri_succ]; have := j.isLt; omega
      have hval : finsuppFormProj N (φ ⟨k, j⟩) x = x ⟨2 * (k * (k + 1) / 2 + j.1) + 1, hlt⟩ := by
        dsimp [φ]
        rw [map_add, LinearMap.add_apply, hσ0, zero_add, finsuppFormProj_single_at hlt]
      rw [hval]
      exact Fintype.mem_piFinset.mp hx _
    have hnz :
        Finset.cubeDensity S (fun x : Fin N → ZMod 3 ↦ finsuppFormProj N (σ k) x = 0) ≠ 0 := by
      rw [ne_eq, Finset.cubeDensity_eq_zero_iff]; push Not
      exact ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_insert_self 0 _, map_zero _⟩
    have hge := (cubeDensity_eq_zero_or_ge (by decide) (finsuppFormProj N (σ k)) 0).resolve_left hnz
    rw [Finset.minNonzeroCubeProb_bool 3] at hge
    have hquarter : (1 / 4 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (3 - 1) := by norm_num
    exact (hquarter.trans hge).trans hmono
  have hle := hk I' hI'_card
  linarith

/-- Edge case (i)/(ii) discrepancy for `S = ZMod p` (`arXiv:2405.04391v1`, line 376): any finite,
compatible family (here `ι = Fin 1`, `φ 0 = single 0 1`, `E 0 = {0}`) satisfies
`IsDensityReducing` via `F m = if m ≤ 1 then 1 else 0`, even though its linear span is
finite-dimensional (`Module.Finite`) and its satisfying set is nonempty (both in `ℕ → ZMod p` via
`finsuppFormEval` and on finite prefixes via `finsuppFormProj`) with `satisfyingSetDensity`
equal to `p⁻¹`. -/
theorem isDensityReducing_finite_compatible_trivial {p : ℕ} [Fact p.Prime] :
    let S : Finset (ZMod p) := Finset.univ
    let φ : Fin 1 → (ℕ →₀ ZMod p) := fun _ ↦ Finsupp.single 0 1
    let E : Fin 1 → Finset (ZMod p) := fun _ ↦ {0}
    (∀ i, E i ≠ Finset.univ) ∧
    (∀ i j, i ≠ j → (φ i, E i) ≠ (φ j, E j)) ∧
    IsDensityReducing S φ E ∧
    Module.Finite (ZMod p) (Submodule.span (ZMod p) (Set.range φ)) ∧
    (∃ x : ℕ → ZMod p, ∀ i, finsuppFormEval (φ i) x ∈ E i) ∧
    satisfyingSetDensity S φ E Finset.univ = (p : ℝ)⁻¹ ∧
    (∀ N : ℕ, (∀ i : Fin 1, ∀ j ∈ (φ i).support, j < N) →
      ∃ x ∈ Fintype.piFinset (fun _ : Fin N ↦ S),
        (∀ i, finsuppFormProj N (φ i) x ∈ E i) ∧
        Finset.cubeDensity S (fun y : Fin N → ZMod p ↦ ∀ i, finsuppFormProj N (φ i) y ∈ E i) =
          (p : ℝ)⁻¹) := by
  intro S φ E
  have hE : ∀ i, E i ≠ Finset.univ := fun i heq ↦ by
    have hmem : (1 : ZMod p) ∈ E i := heq.symm ▸ Finset.mem_univ 1
    simp only [E, Finset.mem_singleton] at hmem
    exact one_ne_zero hmem
  have hdr : IsDensityReducing S φ E := by
    rw [isDensityReducing_iff]
    refine ⟨fun m ↦ if m ≤ 1 then 1 else 0,
      tendsto_atTop_of_eventually_const (i₀ := 2) fun m hm ↦ by simp [show ¬ m ≤ 1 by omega],
      fun I' ↦ ?_⟩
    rw [satisfyingSetDensity_def]
    have hcard : I'.card ≤ 1 := (Finset.card_le_univ I').trans_eq (Fintype.card_fin 1)
    simp only [hcard, ↓reduceIte]
    exact Finset.cubeDensity_le_one S _
  have hprefix : ∀ N : ℕ, (∀ i : Fin 1, ∀ j ∈ (φ i).support, j < N) →
      ∃ x ∈ Fintype.piFinset (fun _ : Fin N ↦ S),
        (∀ i, finsuppFormProj N (φ i) x ∈ E i) ∧
        Finset.cubeDensity S (fun y : Fin N → ZMod p ↦ ∀ i, finsuppFormProj N (φ i) y ∈ E i) =
          (p : ℝ)⁻¹ := fun N hN ↦ by
    have h0_supp : (0 : ℕ) ∈ (φ 0).support := by
      dsimp [φ]; rw [Finsupp.support_single 0 one_ne_zero]; exact Finset.mem_singleton_self 0
    have hN_pos : 0 < N := hN 0 0 h0_supp
    refine ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _,
      fun _ ↦ by simp [E], ?_⟩
    rw [Finset.cubeDensity_congr
        (Q := fun y : Fin N → ZMod p ↦ ∀ j ∈ ({⟨0, hN_pos⟩} : Finset (Fin N)), y j = 0)
        (fun y _ ↦ by
          simp only [Finset.mem_singleton, forall_eq, φ, E, finsuppFormProj_single_zero hN_pos]
          exact ⟨fun h ↦ h 0, fun hy0 _ ↦ hy0⟩),
      Finset.cubeDensity_forall_mem_eq (S := S) ⟨0, Finset.mem_univ 0⟩ {⟨0, hN_pos⟩}
        (fun _ ↦ 0) (fun _ _ ↦ Finset.mem_univ 0)]
    rw [Finset.card_singleton, Finset.card_univ, ZMod.card]; simp
  have hdens_univ : satisfyingSetDensity S φ E Finset.univ = (p : ℝ)⁻¹ := by
    have hbound : ∀ i : Fin 1, ∀ j ∈ (φ i).support, j < finsuppSupportBound φ Finset.univ :=
      fun i j hj ↦
        (finsuppSupportBound_le_iff φ Finset.univ _).mp le_rfl i (Finset.mem_univ i) j hj
    obtain ⟨_, _, _, hdens⟩ := hprefix (finsuppSupportBound φ Finset.univ) hbound
    rw [satisfyingSetDensity_def,
      Finset.cubeDensity_congr (Q := fun y ↦ ∀ i : Fin 1,
        finsuppFormProj (finsuppSupportBound φ Finset.univ) (φ i) y ∈ E i)
        (fun _ _ ↦ by simp)]
    exact hdens
  exact ⟨hE, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, hdr,
    Module.Finite.span_of_finite (ZMod p) (Set.finite_range φ),
    ⟨0, fun _ ↦ by simp [E]⟩, hdens_univ, hprefix⟩

/-- Edge case (i) discrepancy for `S = ZMod p` (`arXiv:2405.04391v1`, line 376): repeating the
condition `(single 0 1, {0})` infinitely often alongside coordinate forms `single (m + 1) 1`
produces a family `{(φ i, E i) | i : ℕ}` whose linear span is all of `ℕ →₀ ZMod p`
(infinite-dimensional, i.e. `¬ Module.Finite`), yet fails `IsDensityReducing` because every
`k`-element subset of even indices has `satisfyingSetDensity` equal to `p⁻¹`. -/
theorem not_isDensityReducing_infinite_span_with_repeats {p : ℕ} [Fact p.Prime] :
    let S : Finset (ZMod p) := Finset.univ
    let φ : ℕ → (ℕ →₀ ZMod p) :=
      fun i ↦ if i % 2 = 0 then Finsupp.single 0 1 else Finsupp.single (i / 2 + 1) 1
    let E : ℕ → Finset (ZMod p) := fun _ ↦ {0}
    (∀ i, E i ≠ Finset.univ) ∧
    (∀ i, (E i).Nonempty) ∧
    ¬ Module.Finite (ZMod p) (Submodule.span (ZMod p) (Set.range φ)) ∧
    ¬ IsDensityReducing S φ E := by
  intro S φ E
  have hE : ∀ i, E i ≠ Finset.univ := fun i heq ↦ by
    have hmem : (1 : ZMod p) ∈ E i := heq.symm ▸ Finset.mem_univ 1
    simp only [E, Finset.mem_singleton] at hmem
    exact one_ne_zero hmem
  have hinf : ¬ Module.Finite (ZMod p) (Submodule.span (ZMod p) (Set.range φ)) := by
    intro hfin
    obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := Submodule.span (ZMod p) (Set.range φ))).mp hfin
    let M : ℕ := 1 + s.sup fun f ↦ f.support.sup fun n : ℕ ↦ n
    have hvanish : ∀ g ∈ Submodule.span (ZMod p) (s : Set (ℕ →₀ ZMod p)), g M = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem f hf =>
        by_contra hnz
        have hM_supp : M ∈ f.support := Finsupp.mem_support_iff.mpr hnz
        have hM_le : M ≤ s.sup fun f ↦ f.support.sup fun n : ℕ ↦ n :=
          (Finset.le_sup (f := fun n : ℕ ↦ n) hM_supp).trans
            (Finset.le_sup (f := fun f ↦ f.support.sup fun n : ℕ ↦ n) (Finset.mem_coe.mp hf))
        omega
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    have hM_mem : Finsupp.single M (1 : ZMod p) ∈ Submodule.span (ZMod p) (Set.range φ) := by
      refine Submodule.subset_span ?_
      rcases Nat.eq_zero_or_pos M with hM0 | hM_pos
      · exact ⟨0, by rw [hM0]; rfl⟩
      · refine ⟨2 * (M - 1) + 1, ?_⟩
        have hmod : (2 * (M - 1) + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * (M - 1) + 1) / 2 + 1 = M := by omega
        have hphi : φ (2 * (M - 1) + 1) = Finsupp.single ((2 * (M - 1) + 1) / 2 + 1) 1 :=
          ite_eq_right hmod
        rwa [hdiv] at hphi
    rw [← hs] at hM_mem
    have h10 : (1 : ZMod p) = 0 := by simpa using hvanish _ hM_mem
    exact one_ne_zero h10
  refine ⟨hE, fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩, hinf, ?_⟩
  rw [isDensityReducing_iff]
  rintro ⟨F, hF_tend, hF_le⟩
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k ∧ F k < (p : ℝ)⁻¹ :=
    (Filter.eventually_ge_atTop 1).and (hF_tend.eventually (gt_mem_nhds hp_inv_pos))
  obtain ⟨k, hk1, hFk⟩ := hev.exists
  let I' : Finset ℕ := (Finset.range k).image (2 * ·)
  have hI'_card : I'.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  have hI'_supp : ∀ i ∈ I', ∀ j ∈ (φ i).support, j < 1 := fun i hi j hj ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    have hphi : φ (2 * m) = Finsupp.single 0 1 := by simp [φ]
    rw [hphi, Finsupp.support_single 0 one_ne_zero, Finset.mem_singleton] at hj
    omega
  have hSne : S.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hdens : satisfyingSetDensity S φ E I' = (p : ℝ)⁻¹ := by
    rw [satisfyingSetDensity_eq_cubeDensity_of_forall_lt hSne φ E I' hI'_supp]
    have h0_mem : 0 ∈ I' := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk1, mul_zero 2⟩
    have hcongr : ∀ x : Fin 1 → ZMod p,
        (∀ i ∈ I', finsuppFormProj 1 (φ i) x ∈ E i) ↔
          ∀ j ∈ ({0} : Finset (Fin 1)), x j = 0 := fun x ↦ by
      simp only [Finset.mem_singleton, forall_eq]
      constructor
      · intro hx
        have hx0 := hx 0 h0_mem
        have hphi0 : φ 0 = Finsupp.single 0 1 := by simp [φ]
        rw [hphi0, finsuppFormProj_single_zero Nat.zero_lt_one] at hx0
        exact Finset.mem_singleton.mp hx0
      · intro hx0 i hi
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
        have hphi : φ (2 * m) = Finsupp.single 0 1 := by simp [φ]
        rw [hphi, finsuppFormProj_single_zero Nat.zero_lt_one]
        exact Finset.mem_singleton.mpr hx0
    rw [Finset.cubeDensity_congr (fun x _ ↦ hcongr x),
      Finset.cubeDensity_forall_mem_eq (S := S) ⟨0, Finset.mem_univ 0⟩ ({0} : Finset (Fin 1))
        (fun _ ↦ 0) (fun _ _ ↦ Finset.mem_univ 0)]
    rw [Finset.card_singleton, Finset.card_univ, ZMod.card]; simp
  have hle := hF_le I'
  rw [hdens, hI'_card] at hle
  linarith

/-- Counterexample for the literal core-agreement quantifier in Section 4.1 (`arXiv:2405.04391v1`,
line 351): for any `p ≥ 2` and `r = 1`, requiring all vectors `v 0, ..., v (k - 1)` in `Fin k`
(rather than only `v i` for `i ∈ I`) to coincide on the sunflower core `X₀` fails for `n = 1`,
`t = 3`, and `v i _ = if i.1 = 0 then 0 else 1`. -/
theorem not_sunflower_all_k_coincide_on_core {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
        ∀ (v : Fin k → Fin n → ZMod p),
          (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ 1) →
          ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
            I.card = t ∧
            (∀ i ∈ I, Disjoint X₀ (X i)) ∧
            (I : Set (Fin k)).PairwiseDisjoint X ∧
            (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
            (∀ (i j : Fin k), ∀ x ∈ X₀, v i x = v j x) := by
  rintro ⟨c₁, c₂, _, _, h⟩
  let k : ℕ := max 3 (Nat.ceil (c₁ * (3 : ℝ) ^ c₂))
  have hk3 : 3 ≤ k := le_max_left 3 _
  have hkt : c₁ * (3 : ℝ) ^ c₂ ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 (Nat.ceil (c₁ * (3 : ℝ) ^ c₂)))
  let v : Fin k → Fin 1 → ZMod p := fun i _ ↦ if i.1 = 0 then 0 else 1
  have hv : ∀ i, (Finset.univ.filter fun j : Fin 1 ↦ v i j ≠ 0).card ≤ 1 := fun i ↦
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 1)
  obtain ⟨I, X₀, X, hIcard, _, hpair, hsupp, hcoinc⟩ :=
    h 1 k 3 (by omega) (by decide) hkt v hv
  let i₀ : Fin k := ⟨0, by omega⟩
  have herase_card : 1 < (I.erase i₀).card := by
    have hle : I.card - 1 ≤ (I.erase i₀).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨i₁, hi₁e, i₂, hi₂e, hne⟩ := Finset.one_lt_card.mp herase_card
  obtain ⟨hi₁0, hi₁⟩ := Finset.mem_erase.mp hi₁e
  obtain ⟨hi₂0, hi₂⟩ := Finset.mem_erase.mp hi₂e
  have : NeZero p := ⟨by omega⟩
  have h10 : (1 : ZMod p) ≠ 0 := by
    intro h0
    have hval : ((1 : ℕ) : ZMod p).val = ((0 : ℕ) : ZMod p).val := by
      rw [Nat.cast_one, Nat.cast_zero, h0]
    rw [ZMod.val_natCast_of_lt (by omega : 1 < p),
      ZMod.val_natCast_of_lt (by omega : 0 < p)] at hval
    omega
  have hnz : ∀ i : Fin k, i ≠ i₀ → (0 : Fin 1) ∈ Finset.univ.filter fun j ↦ v i j ≠ 0 :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hi1 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simpa [v, hi1] using h10⟩
  have h0₁ : (0 : Fin 1) ∈ X₀ ∪ X i₁ := hsupp i₁ hi₁ ▸ hnz i₁ hi₁0
  have h0₂ : (0 : Fin 1) ∈ X₀ ∪ X i₂ := hsupp i₂ hi₂ ▸ hnz i₂ hi₂0
  by_cases hx₀ : (0 : Fin 1) ∈ X₀
  · have heq := hcoinc i₀ i₁ 0 hx₀
    have hi₁1 : i₁.1 ≠ 0 := fun h0 ↦ hi₁0 (Fin.ext h0)
    simp only [v, i₀, ↓reduceIte, hi₁1] at heq
    exact h10 heq.symm
  · have hx₁ : (0 : Fin 1) ∈ X i₁ := (Finset.mem_union.mp h0₁).resolve_left hx₀
    have hx₂ : (0 : Fin 1) ∈ X i₂ := (Finset.mem_union.mp h0₂).resolve_left hx₀
    exact (Finset.disjoint_left.mp (hpair hi₁ hi₂ hne) hx₁) hx₂

end OpenQuestionsErrata

end Papers.arxiv_2405_04391
