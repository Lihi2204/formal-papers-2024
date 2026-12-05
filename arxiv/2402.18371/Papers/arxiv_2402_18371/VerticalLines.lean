module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Paul Großkopf, Benoît Loridant,
and Wolfgang Steiner, "Intersecting the Twin dragon with rational lines", arXiv:2402.18371 (v1),
https://arxiv.org/abs/2402.18371v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2402_18371.Boundary

import Mathlib.Topology.Connected.PathConnected

/-!
# Vertical Line Segment Intersections with the Knuth Twin Dragon

This module formalizes Theorem 3.1 and parameter bounds for Theorem 3.2 of
Section 3 of Shigeki Akiyama, Paul Großkopf, Benoît Loridant, and Wolfgang Steiner,
*Intersecting the Twin dragon with rational lines* (`arXiv:2402.18371v1`):

For any binary sequence `a : ℕ → Fin 2` not ending in `(01)^ω`, with parameter
`r = ∑' k, 2 * a_k / (-4)^(k+1)` satisfying `-8/15 < r < 2/15`, the boundary intersection
`∂K ∩ Δ_{1,0,r}` consists of the two points `r + (r - 2/5)i` and `r + (r + 3/5)i`, and
`K ∩ Δ_{1,0,r}` is the closed vertical line segment joining them.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2402_18371`:

* `EndsInAltZeroOne`, `endsInAltZeroOne_def`, `endsInAltZeroOne_iff`,
  `endsInAltZeroOne_iff_eventually_ne_succ`, `vertLineParam`, `vertLineParam_def`,
  `vertLineParam_mem_Icc`, `vertLineParam_mem_Ioo`.
* `frontier_twinDragon_inter_planarLine_vert`, `twinDragon_inter_planarLine_vert`,
  `twinDragon_inter_planarLine_vert_eq_segment`,
  `frontier_subtype_twinDragon_inter_planarLine_vert`.
* Non-vacuity witnesses: `not_endsInAltZeroOne_zero`, `vertLineParam_zero`,
  `not_endsInAltZeroOne_single`, `vertLineParam_single`.

## Source correspondence

* `arXiv:2402.18371v1`, Section 3, Theorem 3.1 (`\label{vert}`, lines 244–301) and parameter
  bounds in the proof of Theorem 3.2 (lines 355–362).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_18371

open Computability
open scoped Pointwise Topology

/-! ### Section 1: Binary Sequences Not Ending in `(01)^ω` and Parameter Bounds -/

/-- Predicate asserting that `a : ℕ → Fin 2` eventually ends in the alternating period-2 cycle
`0, 1, 0, 1, ...` (`(01)^ω`). -/
@[expose] def EndsInAltZeroOne (a : ℕ → Fin 2) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, a (N + 2 * m) = 0 ∧ a (N + 2 * m + 1) = 1

theorem endsInAltZeroOne_def (a : ℕ → Fin 2) :
    EndsInAltZeroOne a = ∃ N : ℕ, ∀ m : ℕ, a (N + 2 * m) = 0 ∧ a (N + 2 * m + 1) = 1 := rfl

@[simp] theorem endsInAltZeroOne_iff {a : ℕ → Fin 2} :
    EndsInAltZeroOne a ↔ ∃ N : ℕ, ∀ m : ℕ, a (N + 2 * m) = 0 ∧ a (N + 2 * m + 1) = 1 :=
  Iff.rfl

/-- `EndsInAltZeroOne a` is equivalent to `a` eventually alternating between `0` and `1` at every
step (`a (k + 1) ≠ a k`). -/
theorem endsInAltZeroOne_iff_eventually_ne_succ (a : ℕ → Fin 2) :
    EndsInAltZeroOne a ↔ ∃ N : ℕ, ∀ k ≥ N, a (k + 1) ≠ a k := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    have hm : ∃ m r, k - N = 2 * m + r ∧ r < 2 := ⟨(k - N) / 2, (k - N) % 2, by omega, by omega⟩
    rcases hm with ⟨m, r, hkr, hr⟩
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl
    · have hk0 : k = N + 2 * m := by omega
      rw [hk0, (hN m).1, (hN m).2]; decide
    · have hk1 : k = N + 2 * m + 1 := by omega
      have hk2 : k + 1 = N + 2 * (m + 1) := by omega
      rw [hk2, hk1, (hN (m + 1)).1, (hN m).2]; decide
  · rintro ⟨N, hN⟩
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hfin2_ne : ∀ x y : Fin 2, y ≠ x → (x = 0 → y = 1) ∧ (x = 1 → y = 0) := by decide
    have hstep : ∀ N₀ : ℕ, a N₀ = 0 → (∀ k ≥ N₀, a (k + 1) ≠ a k) →
        ∀ m : ℕ, a (N₀ + 2 * m) = 0 ∧ a (N₀ + 2 * m + 1) = 1 := by
      intro N₀ h0 halt m
      induction m with
      | zero =>
        exact ⟨by simpa using h0, (hfin2_ne _ _ (halt N₀ le_rfl)).1 h0⟩
      | succ m ih =>
        have h1 : a (N₀ + 2 * (m + 1)) = 0 := by
          have hne := halt (N₀ + 2 * m + 1) (by omega)
          rw [show N₀ + 2 * (m + 1) = (N₀ + 2 * m + 1) + 1 by omega]
          exact (hfin2_ne _ _ hne).2 ih.2
        have h2 : a (N₀ + 2 * (m + 1) + 1) = 1 :=
          (hfin2_ne _ _ (halt (N₀ + 2 * (m + 1)) (by omega))).1 h1
        exact ⟨h1, h2⟩
    rcases hfin2 (a N) with h0 | h0
    · exact ⟨N, hstep N h0 hN⟩
    · have ha1 : a (N + 1) = 0 := (hfin2_ne _ _ (hN N le_rfl)).2 h0
      exact ⟨N + 1, hstep (N + 1) ha1 fun k hk ↦ hN k (by omega)⟩

/-- Real line parameter `r = ∑_{k=1}^∞ 2 a_k / (-4)^k` for `a : ℕ → Fin 2`. -/
@[expose] noncomputable def vertLineParam (a : ℕ → Fin 2) : ℝ :=
  ∑' k : ℕ, 2 * ((a k : ℕ) : ℝ) / (-4 : ℝ) ^ (k + 1)

theorem vertLineParam_def (a : ℕ → Fin 2) :
    vertLineParam a = ∑' k : ℕ, 2 * ((a k : ℕ) : ℝ) / (-4 : ℝ) ^ (k + 1) := rfl

private lemma summable_real_div_negFour_of_bdd {x : ℕ → ℝ} {M : ℝ} (hx : ∀ k, |x k| ≤ M) :
    Summable (fun k : ℕ ↦ x k / (-4 : ℝ) ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ ↦ M * (1 / 4 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left M
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
    div_eq_mul_inv, one_div, inv_pow]
  exact mul_le_mul_of_nonneg_right (hx k) (by positivity)

private lemma summable_vertLineParam (a : ℕ → Fin 2) :
    Summable (fun k : ℕ ↦ 2 * ((a k : ℕ) : ℝ) / (-4 : ℝ) ^ (k + 1)) :=
  summable_real_div_negFour_of_bdd (M := 2) fun k ↦ by
    have hk : (a k : ℕ) ≤ 1 := Nat.le_of_lt_succ (a k).isLt
    have hk' : ((a k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hk
    rw [abs_of_nonneg (by positivity)]
    linarith

private lemma tsum_inv_sixteen_vert : (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) = 1 / 15 := by
  have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1)
  have hshift : (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) =
      (1 / 16 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ m := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  rw [hshift, h]; norm_num

private lemma tsum_pair_negFour {x : ℕ → ℝ}
    (hx : Summable (fun k : ℕ ↦ x k / (-4 : ℝ) ^ (k + 1))) :
    (∑' k : ℕ, x k / (-4 : ℝ) ^ (k + 1)) =
      ∑' m : ℕ, ((-4 * x (2 * m) + x (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)) := by
  let f : ℕ → ℝ := fun k ↦ x k / (-4 : ℝ) ^ (k + 1)
  let g : ℕ → ℝ := fun m ↦ (-4 * x (2 * m) + x (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)
  have hpair : ∀ m : ℕ, f (2 * m) + f (2 * m + 1) = g m := fun m ↦ by
    dsimp [f, g]
    have h1 : (-4 : ℝ) ^ (2 * m + 1) = -(4 * (16 : ℝ) ^ m) := by rw [pow_succ', pow_mul]; norm_num
    have h2 : (-4 : ℝ) ^ (2 * m + 2) = 16 * (16 : ℝ) ^ m := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, pow_succ']; norm_num
    have h3 : (1 / 16 : ℝ) ^ (m + 1) = 1 / (16 * (16 : ℝ) ^ m) := by
      rw [one_div, inv_pow, pow_succ', one_div]
    rw [h1, h2, h3]
    have hpos : (16 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hpos]; ring
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), f k = ∑ m ∈ Finset.range N, g m := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, ← hpair N]; ring
  have hg : Summable g :=
    ((hx.comp_injective fun a b hab ↦ by omega).add
      (hx.comp_injective fun a b hab ↦ by omega)).congr hpair
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N ↦ by dsimp; omega) Filter.tendsto_id
  have htf : Filter.Tendsto (fun N ↦ ∑ m ∈ Finset.range N, g m) Filter.atTop (nhds (∑' k, f k)) :=
    (hx.hasSum.tendsto_sum_nat.comp h2N).congr hpartial
  exact tendsto_nhds_unique htf hg.hasSum.tendsto_sum_nat

private lemma summable_pair_inv_sixteen {y : ℕ → ℝ} {M : ℝ} (hy : ∀ m, |y m| ≤ M) :
    Summable (fun m : ℕ ↦ y m * (1 / 16 : ℝ) ^ (m + 1)) := by
  have hgeom : Summable (fun m : ℕ ↦ M * (1 / 16 : ℝ) ^ (m + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_right
        (1 / 16 : ℝ)).mul_left M
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  have hnn : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (hy m) hnn

/-- Closed-interval bound `-8 / 15 ≤ vertLineParam a ≤ 2 / 15` for any `a : ℕ → Fin 2`. -/
theorem vertLineParam_mem_Icc (a : ℕ → Fin 2) :
    vertLineParam a ∈ Set.Icc (-8 / 15 : ℝ) (2 / 15) := by
  have hsum := summable_vertLineParam a
  rw [vertLineParam_def, tsum_pair_negFour hsum]
  let g : ℕ → ℝ := fun m ↦
    (-4 * (2 * ((a (2 * m) : ℕ) : ℝ)) + 2 * ((a (2 * m + 1) : ℕ) : ℝ)) * (1 / 16 : ℝ) ^ (m + 1)
  have hbd : ∀ m : ℕ, -8 ≤ -4 * (2 * ((a (2 * m) : ℕ) : ℝ)) + 2 * ((a (2 * m + 1) : ℕ) : ℝ) ∧
      -4 * (2 * ((a (2 * m) : ℕ) : ℝ)) + 2 * ((a (2 * m + 1) : ℕ) : ℝ) ≤ 2 := fun m ↦ by
    have h0 := (a (2 * m)).isLt; have h1 := (a (2 * m + 1)).isLt
    have h0' : (0 : ℝ) ≤ ((a (2 * m) : ℕ) : ℝ) ∧ ((a (2 * m) : ℕ) : ℝ) ≤ 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ h0⟩
    have h1' : (0 : ℝ) ≤ ((a (2 * m + 1) : ℕ) : ℝ) ∧ ((a (2 * m + 1) : ℕ) : ℝ) ≤ 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ h1⟩
    constructor <;> linarith
  have hg : Summable g := summable_pair_inv_sixteen (M := 8) fun m ↦
    abs_le.mpr ⟨by linarith [(hbd m).1], by linarith [(hbd m).2]⟩
  have h16 : Summable (fun m : ℕ ↦ (1 / 16 : ℝ) ^ (m + 1)) := by
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_right
        (1 / 16 : ℝ)
  constructor
  · calc (-8 / 15 : ℝ)
      _ = (-8 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := by rw [tsum_inv_sixteen_vert]; ring
      _ = ∑' m : ℕ, (-8 : ℝ) * (1 / 16 : ℝ) ^ (m + 1) := tsum_mul_left.symm
      _ ≤ ∑' m : ℕ, g m := Summable.tsum_le_tsum
          (fun m ↦ mul_le_mul_of_nonneg_right (hbd m).1 (by positivity))
          (h16.mul_left _) hg
  · calc ∑' m : ℕ, g m
      _ ≤ ∑' m : ℕ, (2 : ℝ) * (1 / 16 : ℝ) ^ (m + 1) := Summable.tsum_le_tsum
          (fun m ↦ mul_le_mul_of_nonneg_right (hbd m).2 (by positivity))
          hg (h16.mul_left _)
      _ = (2 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := tsum_mul_left
      _ = 2 / 15 := by rw [tsum_inv_sixteen_vert]; ring

/-- Strict bounds `-8 / 15 < vertLineParam a < 2 / 15` whenever `a` does not end in `(01)^ω`. -/
theorem vertLineParam_mem_Ioo {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    -8 / 15 < vertLineParam a ∧ vertLineParam a < 2 / 15 := by
  have hicc := vertLineParam_mem_Icc a
  have hsum := summable_vertLineParam a
  let y : ℕ → ℝ := fun m ↦
    -4 * (2 * ((a (2 * m) : ℕ) : ℝ)) + 2 * ((a (2 * m + 1) : ℕ) : ℝ)
  have hbd : ∀ m : ℕ, -8 ≤ y m ∧ y m ≤ 2 := fun m ↦ by
    have h0 := (a (2 * m)).isLt; have h1 := (a (2 * m + 1)).isLt
    have h0' : (0 : ℝ) ≤ ((a (2 * m) : ℕ) : ℝ) ∧ ((a (2 * m) : ℕ) : ℝ) ≤ 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ h0⟩
    have h1' : (0 : ℝ) ≤ ((a (2 * m + 1) : ℕ) : ℝ) ∧ ((a (2 * m + 1) : ℕ) : ℝ) ≤ 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ h1⟩
    dsimp only [y]; constructor <;> linarith
  have hg : Summable (fun m ↦ y m * (1 / 16 : ℝ) ^ (m + 1)) :=
    summable_pair_inv_sixteen (M := 8) fun m ↦
      abs_le.mpr ⟨by linarith [(hbd m).1], by linarith [(hbd m).2]⟩
  have h16 : Summable (fun m : ℕ ↦ (1 / 16 : ℝ) ^ (m + 1)) := by
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_right
        (1 / 16 : ℝ)
  constructor
  · refine lt_of_le_of_ne hicc.1 ?_
    intro heq
    have hdiff : Summable (fun m : ℕ ↦ (y m + 8) * (1 / 16 : ℝ) ^ (m + 1)) :=
      (hg.add (h16.mul_left 8)).congr fun m ↦ by ring
    have hts : (∑' m : ℕ, (y m + 8) * (1 / 16 : ℝ) ^ (m + 1)) = 0 := by
      have h1 : (∑' m : ℕ, (y m + 8) * (1 / 16 : ℝ) ^ (m + 1)) =
          (∑' m : ℕ, y m * (1 / 16 : ℝ) ^ (m + 1)) + 8 * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := by
        rw [← tsum_mul_left, ← hg.tsum_add (h16.mul_left 8)]
        exact tsum_congr fun m ↦ by ring
      rw [h1, ← tsum_pair_negFour hsum, ← vertLineParam_def, ← heq, tsum_inv_sixteen_vert]
      ring
    have hzero : ∀ m : ℕ, (y m + 8) * (1 / 16 : ℝ) ^ (m + 1) = 0 := fun m ↦ by
      simpa only [Pi.zero_apply] using congr_fun ((hasSum_zero_iff_of_nonneg fun m ↦
        mul_nonneg (by linarith [(hbd m).1]) (by positivity)).mp (hts ▸ hdiff.hasSum)) m
    apply ha
    refine ⟨1, fun m ↦ ?_⟩
    have hy0 : y m = -8 := by
      have hne : (1 / 16 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp (hzero m)).resolve_right hne]
    have h0 : (a (2 * m) : ℕ) = 1 ∧ (a (2 * m + 1) : ℕ) = 0 := by
      dsimp only [y] at hy0
      have hlt0 := (a (2 * m)).isLt; have hlt1 := (a (2 * m + 1)).isLt
      have hy0' : -4 * (2 * ((a (2 * m) : ℕ) : ℤ)) + 2 * ((a (2 * m + 1) : ℕ) : ℤ) = -8 := by
        exact_mod_cast hy0
      omega
    have ha0' : a (1 + 2 * m) = 0 := by
      rw [show 1 + 2 * m = 2 * m + 1 by omega]
      exact Fin.ext h0.2
    have ha1' : a (1 + 2 * m + 1) = 1 := by
      rw [show 1 + 2 * m + 1 = 2 * (m + 1) by omega]
      have hnext := hzero (m + 1)
      have hne : (1 / 16 : ℝ) ^ (m + 1 + 1) ≠ 0 := by positivity
      have hy1 : y (m + 1) = -8 := by linarith [(mul_eq_zero.mp hnext).resolve_right hne]
      dsimp only [y] at hy1
      have hlt0 := (a (2 * (m + 1))).isLt; have hlt1 := (a (2 * (m + 1) + 1)).isLt
      have hy1' : -4 * (2 * ((a (2 * (m + 1)) : ℕ) : ℤ)) +
          2 * ((a (2 * (m + 1) + 1) : ℕ) : ℤ) = -8 := by
        exact_mod_cast hy1
      exact Fin.ext (by omega)
    exact ⟨ha0', ha1'⟩
  · refine lt_of_le_of_ne hicc.2 ?_
    intro heq
    have hdiff : Summable (fun m : ℕ ↦ (2 - y m) * (1 / 16 : ℝ) ^ (m + 1)) :=
      ((h16.mul_left 2).sub hg).congr fun m ↦ by ring
    have hts : (∑' m : ℕ, (2 - y m) * (1 / 16 : ℝ) ^ (m + 1)) = 0 := by
      have h1 : (∑' m : ℕ, (2 - y m) * (1 / 16 : ℝ) ^ (m + 1)) =
          2 * (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) - ∑' m : ℕ, y m * (1 / 16 : ℝ) ^ (m + 1) := by
        rw [← tsum_mul_left, ← (h16.mul_left 2).tsum_sub hg]
        exact tsum_congr fun m ↦ by ring
      rw [h1, ← tsum_pair_negFour hsum, ← vertLineParam_def, heq, tsum_inv_sixteen_vert]
      ring
    have hzero : ∀ m : ℕ, (2 - y m) * (1 / 16 : ℝ) ^ (m + 1) = 0 := fun m ↦ by
      simpa only [Pi.zero_apply] using congr_fun ((hasSum_zero_iff_of_nonneg fun m ↦
        mul_nonneg (by linarith [(hbd m).2]) (by positivity)).mp (hts ▸ hdiff.hasSum)) m
    apply ha
    refine ⟨0, fun m ↦ ?_⟩
    simp only [zero_add]
    have hy0 : y m = 2 := by
      have hne : (1 / 16 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp (hzero m)).resolve_right hne]
    dsimp only [y] at hy0
    have hlt0 := (a (2 * m)).isLt; have hlt1 := (a (2 * m + 1)).isLt
    have hy0' : -4 * (2 * ((a (2 * m) : ℕ) : ℤ)) + 2 * ((a (2 * m + 1) : ℕ) : ℤ) = 2 := by
      exact_mod_cast hy0
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-! ### Section 2: Uniqueness of Base-`(-4)` Real-Part Expansions and Theorem 3.1 (`vert`) -/

private lemma tsum_shift_negFour_eq_neg_int {c : ℕ → ℤ}
    (hc : ∀ k, |c k| ≤ 3) (hsum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0) (n : ℕ) :
    (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) =
      ((-∑ k ∈ Finset.range n, c k * (-4 : ℤ) ^ (n - 1 - k) : ℤ) : ℝ) := by
  have hs : Summable (fun k : ℕ ↦ (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) :=
    summable_real_div_negFour_of_bdd (M := 3) fun k ↦ by exact_mod_cast hc k
  have hs' : Summable (fun j : ℕ ↦ (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) :=
    summable_real_div_negFour_of_bdd (M := 3) fun j ↦ by exact_mod_cast hc (n + j)
  have hsplit := hs.sum_add_tsum_nat_add n
  have hmul : (-4 : ℝ) ^ n * (∑ i ∈ Finset.range n, (c i : ℝ) / (-4 : ℝ) ^ (i + 1) +
      ∑' i : ℕ, (c (i + n) : ℝ) / (-4 : ℝ) ^ (i + n + 1)) = 0 := by
    rw [hsplit, hsum, mul_zero]
  have hhead : (-4 : ℝ) ^ n * ∑ i ∈ Finset.range n, (c i : ℝ) / (-4 : ℝ) ^ (i + 1) =
      ((∑ k ∈ Finset.range n, c k * (-4 : ℤ) ^ (n - 1 - k) : ℤ) : ℝ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hpow : (-4 : ℝ) ^ n = (-4 : ℝ) ^ (k + 1) * (-4 : ℝ) ^ (n - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    have hne : (-4 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow]; field_simp [hne]; push_cast; ring
  have htail : (-4 : ℝ) ^ n * ∑' i : ℕ, (c (i + n) : ℝ) / (-4 : ℝ) ^ (i + n + 1) =
      ∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hpow : (-4 : ℝ) ^ (j + n + 1) = (-4 : ℝ) ^ n * (-4 : ℝ) ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, add_comm j n, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero n (by norm_num))]
  rw [mul_add, hhead, htail] at hmul
  push_cast at hmul ⊢; linarith

private lemma tail_negFour_abs_le_one {c : ℕ → ℤ} (hc : ∀ k, |c k| ≤ 3) (n : ℕ) :
    |∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)| ≤ 1 := by
  have hs : Summable (fun j : ℕ ↦ (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) :=
    summable_real_div_negFour_of_bdd (M := 3) fun j ↦ by exact_mod_cast hc (n + j)
  have hgeom : Summable (fun j : ℕ ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left 3
  have hts_geom : (∑' j : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) = 1 := by
    rw [tsum_mul_left]
    have h14 : (∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1)) = 1 / 3 := by
      have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      have hshift : (∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1)) =
          (1 / 4 : ℝ) * ∑' j : ℕ, (1 / 4 : ℝ) ^ j := by
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
      rw [hshift, h]; norm_num
    rw [h14]; norm_num
  have hle : ‖∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)‖ ≤
      ∑' j : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
    refine (norm_tsum_le_tsum_norm hs.norm).trans (Summable.tsum_le_tsum (fun j ↦ ?_) hs.norm hgeom)
    rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
      div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc (n + j)) (by positivity)
  rw [← Real.norm_eq_abs, ← hts_geom]; exact hle

private lemma eq_zero_of_tsum_negFour_eq_zero {c : ℕ → ℤ}
    (hc : ∀ k, |c k| ≤ 3) (hsum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0)
    (halt : ∀ n : ℕ,
      (¬ ∀ j : ℕ, c (n + j) = if j % 2 = 0 then -3 else 3) ∧
      (¬ ∀ j : ℕ, c (n + j) = if j % 2 = 0 then 3 else -3)) :
    ∀ k : ℕ, c k = 0 := by
  have hgeom : Summable (fun j : ℕ ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left 3
  have hts_geom : (∑' j : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) = 1 := by
    rw [tsum_mul_left]
    have h14 : (∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1)) = 1 / 3 := by
      have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      have hshift : (∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1)) =
          (1 / 4 : ℝ) * ∑' j : ℕ, (1 / 4 : ℝ) ^ j := by
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
      rw [hshift, h]; norm_num
    rw [h14]; norm_num
  have htail0 : ∀ n : ℕ, (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) = 0 := by
    intro n
    have hs : Summable (fun j : ℕ ↦ (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) :=
      summable_real_div_negFour_of_bdd (M := 3) fun j ↦ by exact_mod_cast hc (n + j)
    have hle1 := tail_negFour_abs_le_one hc n
    have hint := tsum_shift_negFour_eq_neg_int hc hsum n
    set M := -∑ k ∈ Finset.range n, c k * (-4 : ℤ) ^ (n - 1 - k)
    have hM_le : |M| ≤ 1 := by exact_mod_cast (hint ▸ hle1)
    have hM_ne1 : M ≠ 1 := by
      intro hM1
      have hts1 : (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) = 1 := by
        rw [hint, hM1]; norm_num
      have hdiff : (∑' j : ℕ, ((3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) -
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1))) = 0 := by
        rw [hgeom.tsum_sub hs, hts_geom, hts1, sub_self]
      have hnn : ∀ j : ℕ, 0 ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) -
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := fun j ↦ by
        have habs : |(c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)| ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
          rw [abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num, div_eq_mul_inv, one_div, inv_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc (n + j)) (by positivity)
        linarith [(abs_le.mp habs).2]
      have hzero : ∀ j : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) -
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) = 0 := fun j ↦ by
        simpa using congr_fun ((hasSum_zero_iff_of_nonneg hnn).mp (hdiff ▸ (hgeom.sub hs).hasSum)) j
      apply (halt n).1
      intro j
      have hj := hzero j
      have hpow4 : (-4 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1) := by
        rw [← mul_pow]; norm_num
      have hcj : ((c (n + j) : ℝ) / (-1 : ℝ) ^ (j + 1)) = 3 := by
        rw [hpow4, one_div, inv_pow] at hj
        have hmul0 : (3 - (c (n + j) : ℝ) / (-1 : ℝ) ^ (j + 1)) * ((4 : ℝ) ^ (j + 1))⁻¹ = 0 := by
          linarith [show (c (n + j) : ℝ) / ((-1 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1)) =
            (c (n + j) : ℝ) / (-1 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (j + 1))⁻¹ by ring]
        have hinv : ((4 : ℝ) ^ (j + 1))⁻¹ ≠ 0 := by positivity
        linarith [(mul_eq_zero.mp hmul0).resolve_right hinv]
      have hc_eq : c (n + j) = 3 * (-1 : ℤ) ^ (j + 1) := by
        have : (c (n + j) : ℝ) = 3 * (-1 : ℝ) ^ (j + 1) := by
          rw [← hcj, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
        exact_mod_cast this
      rw [hc_eq]
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hmod : (m + m) % 2 = 0 := by omega
        have hpow : (-1 : ℤ) ^ (m + m + 1) = -1 := by
          rw [pow_succ, show m + m = 2 * m by omega, pow_mul]; norm_num
        simp [hmod, hpow]
      · have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hpow : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        simp [hmod, hpow]
    have hM_ne_neg1 : M ≠ -1 := by
      intro hM1
      have hts1 : (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) = -1 := by
        rw [hint, hM1]; norm_num
      have hdiff : (∑' j : ℕ, ((3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) +
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1))) = 0 := by
        rw [hgeom.tsum_add hs, hts_geom, hts1]; norm_num
      have hnn : ∀ j : ℕ, 0 ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) +
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := fun j ↦ by
        have habs : |(c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)| ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
          rw [abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num, div_eq_mul_inv, one_div, inv_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc (n + j)) (by positivity)
        linarith [(abs_le.mp habs).1]
      have hzero : ∀ j : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) +
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) = 0 := fun j ↦ by
        simpa using congr_fun ((hasSum_zero_iff_of_nonneg hnn).mp (hdiff ▸ (hgeom.add hs).hasSum)) j
      apply (halt n).2
      intro j
      have hj := hzero j
      have hpow4 : (-4 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1) := by
        rw [← mul_pow]; norm_num
      have hcj : ((c (n + j) : ℝ) / (-1 : ℝ) ^ (j + 1)) = -3 := by
        rw [hpow4, one_div, inv_pow] at hj
        have hmul0 : (3 + (c (n + j) : ℝ) / (-1 : ℝ) ^ (j + 1)) * ((4 : ℝ) ^ (j + 1))⁻¹ = 0 := by
          linarith [show (c (n + j) : ℝ) / ((-1 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1)) =
            (c (n + j) : ℝ) / (-1 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (j + 1))⁻¹ by ring]
        have hinv : ((4 : ℝ) ^ (j + 1))⁻¹ ≠ 0 := by positivity
        linarith [(mul_eq_zero.mp hmul0).resolve_right hinv]
      have hc_eq : c (n + j) = -3 * (-1 : ℤ) ^ (j + 1) := by
        have : (c (n + j) : ℝ) = -3 * (-1 : ℝ) ^ (j + 1) := by
          rw [← hcj, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
        exact_mod_cast this
      rw [hc_eq]
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hmod : (m + m) % 2 = 0 := by omega
        have hpow : (-1 : ℤ) ^ (m + m + 1) = -1 := by
          rw [pow_succ, show m + m = 2 * m by omega, pow_mul]; norm_num
        simp [hmod, hpow]
      · have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hpow : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        simp [hmod, hpow]
    obtain ⟨hM1, hM2⟩ := abs_le.mp hM_le
    have hM0 : M = 0 := by omega
    rw [hint, hM0]; simp
  intro k
  have hs : Summable (fun j : ℕ ↦ (c (k + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) :=
    summable_real_div_negFour_of_bdd (M := 3) fun j ↦ by exact_mod_cast hc (k + j)
  have hsplit := hs.tsum_eq_zero_add
  rw [htail0 k] at hsplit
  have htail_next : (∑' j : ℕ, (c (k + (j + 1)) : ℝ) / (-4 : ℝ) ^ (j + 1 + 1)) =
      (-4 : ℝ)⁻¹ * ∑' j : ℕ, (c ((k + 1) + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [show k + (j + 1) = (k + 1) + j by omega, pow_succ']; ring
  rw [htail_next, htail0 (k + 1), mul_zero, add_zero, pow_one] at hsplit
  have hck : (c k : ℝ) = 0 := by
    have := congr_arg (· * (-4 : ℝ)) hsplit.symm
    simpa using this
  exact_mod_cast hck

private lemma digit_re_eq_of_vert {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a)
    {b : ℕ → ℂ} (hb : ∀ k, b k ∈ twinDragonDigits)
    (hre : (negFourSeries b).re = vertLineParam a) :
    ∀ k : ℕ, (b k).re = 2 * ((a k : ℕ) : ℝ) := by
  have hb_sum : HasSum (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) (negFourSeries b) :=
    (summable_negFourSeries hb).hasSum
  have hcast : ∀ k : ℕ, (-4 : ℂ) ^ (k + 1) = (((-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := fun k ↦ by
    push_cast; rfl
  have hre_sum : HasSum (fun k : ℕ ↦ (b k).re / (-4 : ℝ) ^ (k + 1)) (negFourSeries b).re := by
    convert Complex.hasSum_re hb_sum using 1
    ext k; rw [hcast k, Complex.div_ofReal_re]
  have ha_sum : HasSum (fun k : ℕ ↦ 2 * ((a k : ℕ) : ℝ) / (-4 : ℝ) ^ (k + 1)) (vertLineParam a) :=
    (summable_vertLineParam a).hasSum
  have hdiff_sum : (∑' k : ℕ, ((2 * ((a k : ℕ) : ℝ) - (b k).re) / (-4 : ℝ) ^ (k + 1))) = 0 := by
    have hsub := ha_sum.sub hre_sum
    have h0 : vertLineParam a - (negFourSeries b).re = 0 := by linarith
    rw [h0] at hsub
    simpa [sub_div] using hsub.tsum_eq
  choose bre hbre using fun k ↦ show ∃ m : ℤ, (b k).re = (m : ℝ) ∧ m ∈ ({-1, 0, 1, 2, 3} : Set ℤ) by
    have hm := re_mem_of_mem_twinDragonDigits (hb k)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h | h | h
    · exact ⟨-1, by simpa using h, by simp⟩
    · exact ⟨0, by simpa using h, by simp⟩
    · exact ⟨1, by simpa using h, by simp⟩
    · exact ⟨2, by simpa using h, by simp⟩
    · exact ⟨3, by simpa using h, by simp⟩
  let c : ℕ → ℤ := fun k ↦ 2 * (a k : ℤ) - bre k
  have hc_bd : ∀ k, |c k| ≤ 3 := fun k ↦ by
    have ha_bd := (a k).isLt
    rcases (hbre k).2 with h | h | h | h | h <;> dsimp only [c] <;> rw [h] <;>
      exact abs_le.mpr ⟨by omega, by omega⟩
  have hc_sum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0 := by
    convert hdiff_sum using 1
    congr 1; ext k
    dsimp only [c]; rw [(hbre k).1]; push_cast; ring
  have hc_halt : ∀ n : ℕ,
      (¬ ∀ j : ℕ, c (n + j) = if j % 2 = 0 then -3 else 3) ∧
      (¬ ∀ j : ℕ, c (n + j) = if j % 2 = 0 then 3 else -3) := fun n ↦ by
    constructor
    · intro hneg
      apply ha
      refine ⟨n, fun m ↦ ?_⟩
      have h2m := hneg (2 * m)
      have h2m1 := hneg (2 * m + 1)
      have hmod0 : (2 * m) % 2 = 0 := by omega
      have hmod1 : (2 * m + 1) % 2 = 1 := by omega
      simp only [hmod0, ↓reduceIte, hmod1, one_ne_zero] at h2m h2m1
      have h1 : a (n + 2 * m) = 0 := by
        have hc0 : 2 * (a (n + 2 * m) : ℤ) - bre (n + 2 * m) = -3 := h2m
        have ha_lt := (a (n + 2 * m)).isLt
        rcases (hbre (n + 2 * m)).2 with h | h | h | h | h <;> rw [h] at hc0 <;>
          exact Fin.ext (by omega)
      have h2 : a (n + 2 * m + 1) = 1 := by
        have hc1 : 2 * (a (n + 2 * m + 1) : ℤ) - bre (n + 2 * m + 1) = 3 := by
          rw [show n + 2 * m + 1 = n + (2 * m + 1) by omega]; exact h2m1
        have ha_lt := (a (n + 2 * m + 1)).isLt
        rcases (hbre (n + 2 * m + 1)).2 with h | h | h | h | h <;> rw [h] at hc1 <;>
          exact Fin.ext (by omega)
      exact ⟨h1, h2⟩
    · intro hpos
      apply ha
      refine ⟨n + 1, fun m ↦ ?_⟩
      have h2m := hpos (2 * m + 1)
      have h2m1 := hpos (2 * m + 2)
      have hmod1 : (2 * m + 1) % 2 = 1 := by omega
      have hmod2 : (2 * m + 2) % 2 = 0 := by omega
      simp only [hmod1, one_ne_zero, ↓reduceIte, hmod2] at h2m h2m1
      have h1 : a (n + 1 + 2 * m) = 0 := by
        have hc0 : 2 * (a (n + 1 + 2 * m) : ℤ) - bre (n + 1 + 2 * m) = -3 := by
          rw [show n + 1 + 2 * m = n + (2 * m + 1) by omega]; exact h2m
        have ha_lt := (a (n + 1 + 2 * m)).isLt
        rcases (hbre (n + 1 + 2 * m)).2 with h | h | h | h | h <;> rw [h] at hc0 <;>
          exact Fin.ext (by omega)
      have h2 : a (n + 1 + 2 * m + 1) = 1 := by
        have hc1 : 2 * (a (n + 1 + 2 * m + 1) : ℤ) - bre (n + 1 + 2 * m + 1) = 3 := by
          rw [show n + 1 + 2 * m + 1 = n + (2 * m + 2) by omega]; exact h2m1
        have ha_lt := (a (n + 1 + 2 * m + 1)).isLt
        rcases (hbre (n + 1 + 2 * m + 1)).2 with h | h | h | h | h <;> rw [h] at hc1 <;>
          exact Fin.ext (by omega)
      exact ⟨h1, h2⟩
  have hc0 := eq_zero_of_tsum_negFour_eq_zero hc_bd hc_sum hc_halt
  intro k
  have hck := hc0 k
  dsimp only [c] at hck
  rw [(hbre k).1]
  have : (bre k : ℝ) = 2 * ((a k : ℕ) : ℝ) := by exact_mod_cast show bre k = 2 * (a k : ℤ) by omega
  exact this

private lemma blockDigit_re_eq_two_mul_iff (w : Fin 4 → Fin 2) (a : Fin 2) :
    (blockDigit w).re = 2 * ((a : ℕ) : ℝ) ↔ w 0 = a ∧ w 2 = w 3 := by
  rw [blockDigit_re]
  constructor
  · intro h
    have hz : 2 * ((w 0 : ℕ) : ℤ) - ((w 2 : ℕ) : ℤ) + ((w 3 : ℕ) : ℤ) = 2 * (a : ℤ) := by
      exact_mod_cast h
    have h0 := (w 0).isLt; have h2 := (w 2).isLt; have h3 := (w 3).isLt; have ha := a.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨h0, h23⟩
    rw [h0, h23]; ring

private lemma outer_fourStep_invariant (q₀ : Fin 6) :
    ∀ (w : Fin 4 → Fin 2) (q₁ : Fin 6),
      w 2 = w 3 → boundaryAlphaPathBool q₀ (List.ofFn w) q₁ = true →
      (q₀ = 0 ∨ q₀ = 4 → w 0 = 0 ∧ (q₁ = 1 ∨ q₁ = 5)) ∧
      (q₀ = 1 ∨ q₀ = 5 → w 0 = 1 ∧ (q₁ = 0 ∨ q₁ = 4)) := by
  fin_cases q₀ <;> decide

private lemma inner_fourStep_2 :
    ∀ (w : Fin 4 → Fin 2) (q₁ : Fin 6),
      w 2 = w 3 → (q₁ = 2 ∨ q₁ = 3) → boundaryAlphaPathBool 2 (List.ofFn w) q₁ = true →
      q₁ = 3 ∧ w 1 = 1 ∧ w 2 = 0 ∧ w 3 = 0 := by
  decide

private lemma inner_fourStep_3 :
    ∀ (w : Fin 4 → Fin 2) (q₁ : Fin 6),
      w 2 = w 3 → (q₁ = 2 ∨ q₁ = 3) → boundaryAlphaPathBool 3 (List.ofFn w) q₁ = true →
      q₁ = 2 ∧ w 1 = 0 ∧ w 2 = 1 ∧ w 3 = 1 := by
  decide

private lemma path_100 (a : Fin 2) :
    boundaryAlphaPathBool 2 (List.ofFn ![a, 1, 0, 0]) 3 = true := by
  fin_cases a <;> decide

private lemma path_011 (a : Fin 2) :
    boundaryAlphaPathBool 3 (List.ofFn ![a, 0, 1, 1]) 2 = true := by
  fin_cases a <;> decide

private lemma blockDigit_a100 (a : Fin 2) :
    blockDigit ![a, 1, 0, 0] = ((a : ℕ) : ℂ) * (2 + 2 * Complex.I) - 2 * Complex.I := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]
  simp; ring

private lemma blockDigit_a011 (a : Fin 2) :
    blockDigit ![a, 0, 1, 1] = ((a : ℕ) : ℂ) * (2 + 2 * Complex.I) + Complex.I := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]
  simp; ring

private lemma blockDigit_a000 (a : Fin 2) :
    blockDigit ![a, 0, 0, 0] = ((a : ℕ) : ℂ) * (2 + 2 * Complex.I) := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]
  simp

private lemma negFour_pair_sum_complex (c₀ c₁ : ℂ) :
    (∑' m : ℕ, (c₀ / (-4 : ℂ) ^ (2 * m + 1) + c₁ / (-4 : ℂ) ^ (2 * m + 2))) =
      (-4 * c₀ + c₁) / 15 := by
  have h16 : (∑' m : ℕ, (1 / 16 : ℂ) ^ (m + 1)) = 1 / 15 := by
    have heq : (∑' m : ℕ, (1 / 16 : ℂ) ^ (m + 1)) =
        (((∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun m ↦ by push_cast; rfl
    rw [heq, tsum_inv_sixteen_vert]; push_cast; rfl
  have hterm : ∀ m : ℕ, c₀ / (-4 : ℂ) ^ (2 * m + 1) + c₁ / (-4 : ℂ) ^ (2 * m + 2) =
      (-4 * c₀ + c₁) * (1 / 16 : ℂ) ^ (m + 1) := fun m ↦ by
    have hp1 : (-4 : ℂ) ^ (2 * m + 1) = -(4 * (16 : ℂ) ^ m) := by rw [pow_succ', pow_mul]; norm_num
    have hp2 : (-4 : ℂ) ^ (2 * m + 2) = 16 * (16 : ℂ) ^ m := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, pow_succ']; norm_num
    have hp3 : (1 / 16 : ℂ) ^ (m + 1) = 1 / (16 * (16 : ℂ) ^ m) := by
      rw [one_div, inv_pow, pow_succ', one_div]
    rw [hp1, hp2, hp3]
    have hne : (16 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hne]; ring
  simp_rw [hterm, tsum_mul_left, h16]
  ring

private lemma negFourSeries_pair_eval {a : ℕ → Fin 2} {c₀ c₁ : ℂ}
    {b : ℕ → ℂ} (hb_even : ∀ m, b (2 * m) = ((a (2 * m) : ℕ) : ℂ) * (2 + 2 * Complex.I) + c₀)
    (hb_odd : ∀ m, b (2 * m + 1) = ((a (2 * m + 1) : ℕ) : ℂ) * (2 + 2 * Complex.I) + c₁) :
    negFourSeries b =
      (vertLineParam a : ℂ) * (1 + Complex.I) + (-4 * c₀ + c₁) / 15 := by
  let g₁ : ℕ → ℂ := fun k ↦ ((a k : ℕ) : ℂ) * (2 + 2 * Complex.I) / (-4 : ℂ) ^ (k + 1)
  let g₂ : ℕ → ℂ := fun k ↦ (if k % 2 = 0 then c₀ else c₁) / (-4 : ℂ) ^ (k + 1)
  have hs₁ : Summable g₁ := summable_negFourSeries_of_norm_bounded
    (M := ‖(2 + 2 * Complex.I : ℂ)‖) fun k ↦ by
      rw [norm_mul, Complex.norm_natCast]
      have hk : ((a k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (a k).isLt
      exact mul_le_of_le_one_left (norm_nonneg _) hk
  have hs₂ : Summable g₂ := summable_negFourSeries_of_norm_bounded (M := max ‖c₀‖ ‖c₁‖) fun k ↦ by
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hsum_eq : negFourSeries b = (∑' k : ℕ, g₁ k) + ∑' k : ℕ, g₂ k := by
    rw [negFourSeries_def, ← hs₁.tsum_add hs₂]
    refine tsum_congr fun k ↦ ?_
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, hb_even m]
      dsimp only [g₁, g₂]; simp only [Nat.mul_mod_right, ↓reduceIte]; ring
    · rw [hb_odd m]
      dsimp only [g₁, g₂]
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]; ring
  have hg₁_val : (∑' k : ℕ, g₁ k) = (vertLineParam a : ℂ) * (1 + Complex.I) := by
    have heq : (fun k : ℕ ↦ g₁ k) =
        fun k : ℕ ↦ (1 + Complex.I) * (((2 * ((a k : ℕ) : ℝ) / (-4 : ℝ) ^ (k + 1)) : ℝ) : ℂ) := by
      ext k; dsimp only [g₁]; push_cast; ring
    rw [heq, tsum_mul_left, ← Complex.ofReal_tsum, ← vertLineParam_def, mul_comm]
  have hg₂_val : (∑' k : ℕ, g₂ k) = (-4 * c₀ + c₁) / 15 := by
    let p : ℕ → ℂ := fun m ↦ g₂ (2 * m) + g₂ (2 * m + 1)
    have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), g₂ k = ∑ m ∈ Finset.range N, p m := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ]; dsimp only [p]; ring
    have hp_sum : Summable p :=
      (hs₂.comp_injective fun a b hab ↦ by omega).add
        (hs₂.comp_injective fun a b hab ↦ by omega)
    have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (f := id) (fun N ↦ by dsimp; omega) Filter.tendsto_id
    have htf : Filter.Tendsto (fun N ↦ ∑ m ∈ Finset.range N, p m) Filter.atTop
        (nhds (∑' k, g₂ k)) := (hs₂.hasSum.tendsto_sum_nat.comp h2N).congr hpartial
    rw [tendsto_nhds_unique htf hp_sum.hasSum.tendsto_sum_nat]
    have hp_eq : p = fun m ↦ c₀ / (-4 : ℂ) ^ (2 * m + 1) + c₁ / (-4 : ℂ) ^ (2 * m + 2) := by
      ext m; dsimp only [p, g₂]
      simp [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega]
    rw [hp_eq, negFour_pair_sum_complex]
  rw [hsum_eq, hg₁_val, hg₂_val]

private lemma vert_boundary_point_g3 {a : ℕ → Fin 2} :
    let d : ℕ → Fin 2 := fun n ↦
      if n % 8 = 0 then a (n / 4)
      else if n % 8 = 1 then 1
      else if n % 8 = 2 then 0
      else if n % 8 = 3 then 0
      else if n % 8 = 4 then a (n / 4)
      else if n % 8 = 5 then 0
      else 1
    let r : ℕ → Fin 6 := fun n ↦
      if n % 8 = 0 then 2
      else if n % 8 = 1 then 1
      else if n % 8 = 2 then 0
      else if n % 8 = 3 then 2
      else if n % 8 = 4 then 3
      else if n % 8 = 5 then 4
      else if n % 8 = 6 then 5
      else 3
    boundaryAutomatonAlpha.IsInfiniteRun d r ∧
      alphaCoding d = (vertLineParam a : ℂ) + ((vertLineParam a + 3 / 5 : ℝ) : ℂ) * Complex.I := by
  intro d r
  constructor
  · rw [NBA.isInfiniteRun_iff]
    intro k
    rw [mem_boundaryAutomatonAlpha_step_iff]
    have ha_lt := (a (k / 4)).isLt
    have ha_cases : a (k / 4) = 0 ∨ a (k / 4) = 1 := by
      rcases (show (a (k / 4) : ℕ) = 0 ∨ (a (k / 4) : ℕ) = 1 by omega) with h' | h' <;>
        [left; right] <;> exact Fin.ext h'
    have hq : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
    rcases hq with h | h | h | h | h | h | h | h
    · have h1 : (k + 1) % 8 = 1 := by omega
      rcases ha_cases with ha0 | ha0 <;> simp [d, r, h, h1, ha0, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 2 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 3 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 4 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 5 := by omega
      rcases ha_cases with ha0 | ha0 <;> simp [d, r, h, h1, ha0, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 6 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 7 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 0 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
  · rw [alphaCoding_eq_negFourCoding, negFourCoding_def]
    have heval := negFourSeries_pair_eval (a := a) (c₀ := -2 * Complex.I) (c₁ := Complex.I)
      (b := fun k ↦ (blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)) : ℂ))
      (fun m ↦ by
        rw [coe_blockDigitEquiv]
        have hw : (fun j : Fin 4 ↦ d (4 * (2 * m) + j)) = ![a (2 * m), 1, 0, 0] := by
          ext j; fin_cases j <;> dsimp only [d] <;>
            simp [show (4 * (2 * m)) % 8 = 0 by omega, show (4 * (2 * m) + 1) % 8 = 1 by omega,
              show (4 * (2 * m) + 2) % 8 = 2 by omega, show (4 * (2 * m) + 3) % 8 = 3 by omega,
              show (4 * (2 * m)) / 4 = 2 * m by omega]
        rw [hw, blockDigit_a100]; ring)
      (fun m ↦ by
        rw [coe_blockDigitEquiv]
        have hw : (fun j : Fin 4 ↦ d (4 * (2 * m + 1) + j)) = ![a (2 * m + 1), 0, 1, 1] := by
          ext j; fin_cases j <;> dsimp only [d] <;>
            simp [show (4 * (2 * m + 1)) % 8 = 4 by omega,
              show (4 * (2 * m + 1) + 1) % 8 = 5 by omega,
              show (4 * (2 * m + 1) + 2) % 8 = 6 by omega,
              show (4 * (2 * m + 1) + 3) % 8 = 7 by omega,
              show (4 * (2 * m + 1)) / 4 = 2 * m + 1 by omega]
        rw [hw, blockDigit_a011])
    rw [heval]
    apply Complex.ext
    · simp
    · simp; ring

private lemma vert_boundary_point_g4 {a : ℕ → Fin 2} :
    let d : ℕ → Fin 2 := fun n ↦
      if n % 8 = 0 then a (n / 4)
      else if n % 8 = 1 then 0
      else if n % 8 = 2 then 1
      else if n % 8 = 3 then 1
      else if n % 8 = 4 then a (n / 4)
      else if n % 8 = 5 then 1
      else 0
    let r : ℕ → Fin 6 := fun n ↦
      if n % 8 = 0 then 3
      else if n % 8 = 1 then 4
      else if n % 8 = 2 then 5
      else if n % 8 = 3 then 3
      else if n % 8 = 4 then 2
      else if n % 8 = 5 then 1
      else if n % 8 = 6 then 0
      else 2
    boundaryAutomatonAlpha.IsInfiniteRun d r ∧
      alphaCoding d = (vertLineParam a : ℂ) + ((vertLineParam a - 2 / 5 : ℝ) : ℂ) * Complex.I := by
  intro d r
  constructor
  · rw [NBA.isInfiniteRun_iff]
    intro k
    rw [mem_boundaryAutomatonAlpha_step_iff]
    have ha_lt := (a (k / 4)).isLt
    have ha_cases : a (k / 4) = 0 ∨ a (k / 4) = 1 := by
      rcases (show (a (k / 4) : ℕ) = 0 ∨ (a (k / 4) : ℕ) = 1 by omega) with h' | h' <;>
        [left; right] <;> exact Fin.ext h'
    have hq : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
    rcases hq with h | h | h | h | h | h | h | h
    · have h1 : (k + 1) % 8 = 1 := by omega
      rcases ha_cases with ha0 | ha0 <;> simp [d, r, h, h1, ha0, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 2 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 3 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 4 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 5 := by omega
      rcases ha_cases with ha0 | ha0 <;> simp [d, r, h, h1, ha0, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 6 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 7 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
    · have h1 : (k + 1) % 8 = 0 := by omega
      simp [d, r, h, h1, boundaryAlphaEdgeBool_def]
  · rw [alphaCoding_eq_negFourCoding, negFourCoding_def]
    have heval := negFourSeries_pair_eval (a := a) (c₀ := Complex.I) (c₁ := -2 * Complex.I)
      (b := fun k ↦ (blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)) : ℂ))
      (fun m ↦ by
        rw [coe_blockDigitEquiv]
        have hw : (fun j : Fin 4 ↦ d (4 * (2 * m) + j)) = ![a (2 * m), 0, 1, 1] := by
          ext j; fin_cases j <;> dsimp only [d] <;>
            simp [show (4 * (2 * m)) % 8 = 0 by omega, show (4 * (2 * m) + 1) % 8 = 1 by omega,
              show (4 * (2 * m) + 2) % 8 = 2 by omega, show (4 * (2 * m) + 3) % 8 = 3 by omega,
              show (4 * (2 * m)) / 4 = 2 * m by omega]
        rw [hw, blockDigit_a011])
      (fun m ↦ by
        rw [coe_blockDigitEquiv]
        have hw : (fun j : Fin 4 ↦ d (4 * (2 * m + 1) + j)) = ![a (2 * m + 1), 1, 0, 0] := by
          ext j; fin_cases j <;> dsimp only [d] <;>
            simp [show (4 * (2 * m + 1)) % 8 = 4 by omega,
              show (4 * (2 * m + 1) + 1) % 8 = 5 by omega,
              show (4 * (2 * m + 1) + 2) % 8 = 6 by omega,
              show (4 * (2 * m + 1) + 3) % 8 = 7 by omega,
              show (4 * (2 * m + 1)) / 4 = 2 * m + 1 by omega]
        rw [hw, blockDigit_a100]; ring)
    rw [heval]
    apply Complex.ext
    · simp
    · simp; ring

/-- Every infinite run `(d, r)` in `boundaryAutomatonAlpha` whose base-`α` coding has real part
`vertLineParam a` (for `a` not ending in `(01)^ω`) starts at state `2` with coding
`r + (r + 3/5)i` or at state `3` with coding `r + (r - 2/5)i` (`r = vertLineParam a`). -/
theorem boundary_path_vert_endpoints {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a)
    {d : ℕ → Fin 2} {r : ℕ → Fin 6} (hr : boundaryAutomatonAlpha.IsInfiniteRun d r)
    (hre : (alphaCoding d).re = vertLineParam a) :
    (r 0 = 2 ∧
      alphaCoding d = (vertLineParam a : ℂ) + ((vertLineParam a + 3 / 5 : ℝ) : ℂ) * Complex.I) ∨
    (r 0 = 3 ∧
      alphaCoding d = (vertLineParam a : ℂ) + ((vertLineParam a - 2 / 5 : ℝ) : ℂ) * Complex.I) := by
  let w : ℕ → Fin 4 → Fin 2 := fun k j ↦ d (4 * k + j)
  let b : ℕ → ℂ := fun k ↦ blockDigit (w k)
  have hb_mem : ∀ k, b k ∈ twinDragonDigits := fun k ↦ blockDigit_mem_twinDragonDigits (w k)
  have hcod : alphaCoding d = negFourSeries b := by
    rw [alphaCoding_eq_negFourCoding, negFourCoding_def]; rfl
  rw [hcod] at hre
  have hbre := digit_re_eq_of_vert ha hb_mem hre
  have hw_cond : ∀ k, w k 0 = a k ∧ w k 2 = w k 3 := fun k ↦
    (blockDigit_re_eq_two_mul_iff (w k) (a k)).mp (hbre k)
  have hpath4 : ∀ k, boundaryAlphaPathBool (r (4 * k)) (List.ofFn (w k)) (r (4 * (k + 1))) = true :=
    fun k ↦ by
      rw [← hasFiniteRun_boundaryAutomatonAlpha_iff, show 4 * (k + 1) = 4 * k + 4 by omega]
      simpa [w] using hr.hasFiniteRun_ofFn (4 * k) 4
  have hinner : ∀ k, r (4 * k) = 2 ∨ r (4 * k) = 3 := fun k ↦ by
    by_contra hnot
    have houter : r (4 * k) = 0 ∨ r (4 * k) = 1 ∨ r (4 * k) = 4 ∨ r (4 * k) = 5 := by omega
    have hstep : ∀ n : ℕ, (r (4 * (k + n)) = 0 ∨ r (4 * (k + n)) = 4) ∨
        (r (4 * (k + n)) = 1 ∨ r (4 * (k + n)) = 5) := fun n ↦ by
      induction n with
      | zero => rcases houter with h | h | h | h <;> simp [h]
      | succ n ih =>
        have hinv := outer_fourStep_invariant (r (4 * (k + n))) (w (k + n))
          (r (4 * (k + n + 1))) (hw_cond (k + n)).2 (hpath4 (k + n))
        rcases ih with h04 | h15
        · right; exact (hinv.1 h04).2
        · left; exact (hinv.2 h15).2
    have hfin : ∃ N₀ : ℕ, ∀ m : ℕ, a (N₀ + 2 * m) = 0 ∧ a (N₀ + 2 * m + 1) = 1 := by
      rcases hstep 0 with h04 | h15
      · refine ⟨k, fun m ↦ ?_⟩
        have hev : ∀ m : ℕ, (r (4 * (k + 2 * m)) = 0 ∨ r (4 * (k + 2 * m)) = 4) ∧
            (r (4 * (k + 2 * m + 1)) = 1 ∨ r (4 * (k + 2 * m + 1)) = 5) := fun m ↦ by
          induction m with
          | zero =>
            refine ⟨h04, ?_⟩
            exact ((outer_fourStep_invariant _ _ _ (hw_cond (k + 0)).2
              (hpath4 (k + 0))).1 h04).2
          | succ m ihm =>
            have h04' := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 2 * m + 1)).2
              (hpath4 (k + 2 * m + 1))).2 ihm.2).2
            rw [show k + 2 * (m + 1) = k + 2 * m + 1 + 1 by omega]
            refine ⟨h04', ?_⟩
            have h15' := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 2 * m + 1 + 1)).2
              (hpath4 (k + 2 * m + 1 + 1))).1 h04').2
            rwa [show k + 2 * m + 1 + 1 + 1 = k + 2 * (m + 1) + 1 by omega] at h15'
        have h0 := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 2 * m)).2
          (hpath4 (k + 2 * m))).1 (hev m).1).1
        have h1 := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 2 * m + 1)).2
          (hpath4 (k + 2 * m + 1))).2 (hev m).2).1
        rw [← (hw_cond (k + 2 * m)).1, ← (hw_cond (k + 2 * m + 1)).1]
        exact ⟨h0, h1⟩
      · refine ⟨k + 1, fun m ↦ ?_⟩
        have h04 : r (4 * (k + 1)) = 0 ∨ r (4 * (k + 1)) = 4 :=
          ((outer_fourStep_invariant _ _ _ (hw_cond k).2 (hpath4 k)).2 h15).2
        have hev : ∀ m : ℕ, (r (4 * (k + 1 + 2 * m)) = 0 ∨ r (4 * (k + 1 + 2 * m)) = 4) ∧
            (r (4 * (k + 1 + 2 * m + 1)) = 1 ∨ r (4 * (k + 1 + 2 * m + 1)) = 5) := fun m ↦ by
          induction m with
          | zero =>
            refine ⟨h04, ?_⟩
            exact ((outer_fourStep_invariant _ _ _ (hw_cond (k + 1)).2 (hpath4 (k + 1))).1 h04).2
          | succ m ihm =>
            have h04' := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 1 + 2 * m + 1)).2
              (hpath4 (k + 1 + 2 * m + 1))).2 ihm.2).2
            rw [show k + 1 + 2 * (m + 1) = k + 1 + 2 * m + 1 + 1 by omega]
            refine ⟨h04', ?_⟩
            have h15' := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 1 + 2 * m + 1 + 1)).2
              (hpath4 (k + 1 + 2 * m + 1 + 1))).1 h04').2
            rwa [show k + 1 + 2 * m + 1 + 1 + 1 = k + 1 + 2 * (m + 1) + 1 by omega] at h15'
        have h0 := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 1 + 2 * m)).2
          (hpath4 (k + 1 + 2 * m))).1 (hev m).1).1
        have h1 := ((outer_fourStep_invariant _ _ _ (hw_cond (k + 1 + 2 * m + 1)).2
          (hpath4 (k + 1 + 2 * m + 1))).2 (hev m).2).1
        rw [← (hw_cond (k + 1 + 2 * m)).1, ← (hw_cond (k + 1 + 2 * m + 1)).1]
        exact ⟨h0, h1⟩
    exact ha hfin
  have hw_vec : ∀ k, w k = ![w k 0, w k 1, w k 2, w k 3] := fun k ↦ by
    ext j; fin_cases j <;> rfl
  rcases hinner 0 with h0 | h0
  · left
    have h0' : r 0 = 2 := by simpa using h0
    have halt_st : ∀ m : ℕ, r (4 * (2 * m)) = 2 ∧ r (4 * (2 * m + 1)) = 3 := fun m ↦ by
      induction m with
      | zero =>
        refine ⟨h0', ?_⟩
        exact (inner_fourStep_2 (w 0) (r 4) (hw_cond 0).2 (hinner 1)
          (by simpa [h0'] using hpath4 0)).1
      | succ m ih =>
        have hr2 : r (4 * (2 * (m + 1))) = 2 := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
          exact (inner_fourStep_3 (w (2 * m + 1)) (r (4 * (2 * m + 1 + 1)))
            (hw_cond _).2 (hinner _) (by simpa [ih.2] using hpath4 (2 * m + 1))).1
        have hr3 : r (4 * (2 * (m + 1) + 1)) = 3 :=
          (inner_fourStep_2 (w (2 * (m + 1))) (r (4 * (2 * (m + 1) + 1)))
            (hw_cond _).2 (hinner _) (by simpa [hr2] using hpath4 (2 * (m + 1)))).1
        exact ⟨hr2, hr3⟩
    have hb_even : ∀ m : ℕ, b (2 * m) = ((a (2 * m) : ℕ) : ℂ) * (2 + 2 * Complex.I) +
        (-2 * Complex.I) := fun m ↦ by
      have hi := inner_fourStep_2 (w (2 * m)) (r (4 * (2 * m + 1))) (hw_cond _).2 (hinner _)
        (by simpa [(halt_st m).1] using hpath4 (2 * m))
      dsimp only [b]
      rw [hw_vec, (hw_cond (2 * m)).1, hi.2.1, hi.2.2.1, hi.2.2.2, blockDigit_a100]; ring
    have hb_odd : ∀ m : ℕ, b (2 * m + 1) = ((a (2 * m + 1) : ℕ) : ℂ) * (2 + 2 * Complex.I) +
        Complex.I := fun m ↦ by
      have hi := inner_fourStep_3 (w (2 * m + 1)) (r (4 * (2 * m + 1 + 1))) (hw_cond _).2
        (hinner _) (by simpa [(halt_st m).2] using hpath4 (2 * m + 1))
      dsimp only [b]
      rw [hw_vec, (hw_cond (2 * m + 1)).1, hi.2.1, hi.2.2.1, hi.2.2.2, blockDigit_a011]
    have heval := negFourSeries_pair_eval (a := a) (c₀ := -2 * Complex.I) (c₁ := Complex.I)
      hb_even hb_odd
    refine ⟨h0', ?_⟩
    rw [hcod, heval]
    apply Complex.ext
    · simp
    · simp; ring
  · right
    have h0' : r 0 = 3 := by simpa using h0
    have halt_st : ∀ m : ℕ, r (4 * (2 * m)) = 3 ∧ r (4 * (2 * m + 1)) = 2 := fun m ↦ by
      induction m with
      | zero =>
        refine ⟨h0', ?_⟩
        exact (inner_fourStep_3 (w 0) (r 4) (hw_cond 0).2 (hinner 1)
          (by simpa [h0'] using hpath4 0)).1
      | succ m ih =>
        have hr3 : r (4 * (2 * (m + 1))) = 3 := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
          exact (inner_fourStep_2 (w (2 * m + 1)) (r (4 * (2 * m + 1 + 1)))
            (hw_cond _).2 (hinner _) (by simpa [ih.2] using hpath4 (2 * m + 1))).1
        have hr2 : r (4 * (2 * (m + 1) + 1)) = 2 :=
          (inner_fourStep_3 (w (2 * (m + 1))) (r (4 * (2 * (m + 1) + 1)))
            (hw_cond _).2 (hinner _) (by simpa [hr3] using hpath4 (2 * (m + 1)))).1
        exact ⟨hr3, hr2⟩
    have hb_even : ∀ m : ℕ, b (2 * m) = ((a (2 * m) : ℕ) : ℂ) * (2 + 2 * Complex.I) +
        Complex.I := fun m ↦ by
      have hi := inner_fourStep_3 (w (2 * m)) (r (4 * (2 * m + 1))) (hw_cond _).2 (hinner _)
        (by simpa [(halt_st m).1] using hpath4 (2 * m))
      dsimp only [b]
      rw [hw_vec, (hw_cond (2 * m)).1, hi.2.1, hi.2.2.1, hi.2.2.2, blockDigit_a011]
    have hb_odd : ∀ m : ℕ, b (2 * m + 1) = ((a (2 * m + 1) : ℕ) : ℂ) * (2 + 2 * Complex.I) +
        (-2 * Complex.I) := fun m ↦ by
      have hi := inner_fourStep_2 (w (2 * m + 1)) (r (4 * (2 * m + 1 + 1))) (hw_cond _).2
        (hinner _) (by simpa [(halt_st m).2] using hpath4 (2 * m + 1))
      dsimp only [b]
      rw [hw_vec, (hw_cond (2 * m + 1)).1, hi.2.1, hi.2.2.1, hi.2.2.2, blockDigit_a100]; ring
    have heval := negFourSeries_pair_eval (a := a) (c₀ := Complex.I) (c₁ := -2 * Complex.I)
      hb_even hb_odd
    refine ⟨h0', ?_⟩
    rw [hcod, heval]
    apply Complex.ext
    · simp
    · simp; ring

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `∂K ∩ Δ_{1, 0, vertLineParam a}` consists of the
two points `r + (r - 2/5)i` and `r + (r + 3/5)i`, where `r = vertLineParam a`. -/
theorem frontier_twinDragon_inter_planarLine_vert {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    frontier twinDragon ∩ planarLine 1 0 (vertLineParam a) =
      {(vertLineParam a : ℂ) + ((vertLineParam a - 2 / 5 : ℝ) : ℂ) * Complex.I,
       (vertLineParam a : ℂ) + ((vertLineParam a + 3 / 5 : ℝ) : ℂ) * Complex.I} := by
  ext z
  simp only [Set.mem_inter_iff, frontier_twinDragon_eq_image_alpha, Set.mem_image,
    NBA.mem_language_iff_of_accept_eq_univ boundaryAutomatonAlpha_accept,
    boundaryAutomatonAlpha_start, Set.mem_univ, true_and, mem_planarLine_iff, one_mul, zero_mul,
    add_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨d, ⟨r, hr⟩, rfl⟩, hre⟩
    rcases boundary_path_vert_endpoints ha hr hre with ⟨_, h3⟩ | ⟨_, h4⟩
    · right; exact h3
    · left; exact h4
  · rintro (rfl | rfl)
    · obtain ⟨hr, hcod⟩ := vert_boundary_point_g4 (a := a)
      exact ⟨⟨_, ⟨_, hr⟩, hcod⟩, by simp⟩
    · obtain ⟨hr, hcod⟩ := vert_boundary_point_g3 (a := a)
      exact ⟨⟨_, ⟨_, hr⟩, hcod⟩, by simp⟩

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `K ∩ Δ_{1, 0, vertLineParam a}` equals the vertical
coordinate interval `{z : ℂ | z.re = r ∧ z.im ∈ [r - 2/5, r + 3/5]}` for `r = vertLineParam a`. -/
theorem twinDragon_inter_planarLine_vert {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 1 0 (vertLineParam a) =
      {z : ℂ | z.re = vertLineParam a ∧
        z.im ∈ Set.Icc (vertLineParam a - 2 / 5) (vertLineParam a + 3 / 5)} := by
  let r := vertLineParam a
  have hsub : twinDragon ∩ planarLine 1 0 r ⊆
      {z : ℂ | z.re = r ∧ z.im ∈ Set.Icc (r - 2 / 5) (r + 3 / 5)} := by
    rintro z ⟨hzK, hzL⟩
    rw [mem_planarLine_iff, one_mul, zero_mul, add_zero] at hzL
    refine ⟨hzL, ?_⟩
    rw [mem_twinDragon_iff_baseNegFour_tsum] at hzK
    rcases hzK with ⟨b, hb, rfl⟩
    have hre := digit_re_eq_of_vert ha hb hzL
    have hw : ∀ k, ∃ w : Fin 4 → Fin 2, blockDigit w = b k ∧ w 0 = a k ∧ w 2 = w 3 := fun k ↦ by
      let w := blockDigitEquiv.symm ⟨b k, hb k⟩
      have hw_eq : blockDigit w = b k := blockDigit_blockDigitEquiv_symm ⟨b k, hb k⟩
      refine ⟨w, hw_eq, (blockDigit_re_eq_two_mul_iff w (a k)).mp (hw_eq.symm ▸ hre k)⟩
    choose w hw_eq hw0 hw23 using hw
    have him_eq : ∀ k, (b k).im = 2 * ((a k : ℕ) : ℝ) +
        ((w k 2 : ℕ) : ℝ) - 2 * ((w k 1 : ℕ) : ℝ) := fun k ↦ by
      rw [← hw_eq k, blockDigit_im, hw0 k]; ring
    let δ : ℕ → ℝ := fun k ↦ ((w k 2 : ℕ) : ℝ) - 2 * ((w k 1 : ℕ) : ℝ)
    have hδ_bd : ∀ k, δ k ∈ Set.Icc (-2 : ℝ) 1 := fun k ↦ by
      have h1 := (w k 1).isLt; have h2 := (w k 2).isLt
      have h1' : (0 : ℝ) ≤ ((w k 1 : ℕ) : ℝ) ∧ ((w k 1 : ℕ) : ℝ) ≤ 1 :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ h1⟩
      have h2' : (0 : ℝ) ≤ ((w k 2 : ℕ) : ℝ) ∧ ((w k 2 : ℕ) : ℝ) ≤ 1 :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ h2⟩
      dsimp only [δ]; constructor <;> linarith
    have hs_b : HasSum (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) (negFourSeries b) :=
      (summable_negFourSeries hb).hasSum
    have hs_im : HasSum (fun k : ℕ ↦ (b k).im / (-4 : ℝ) ^ (k + 1)) (negFourSeries b).im := by
      have hcast : ∀ k : ℕ, (-4 : ℂ) ^ (k + 1) = (((-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := fun k ↦ by
        push_cast; rfl
      convert Complex.hasSum_im hs_b using 1
      ext k; rw [hcast k, Complex.div_ofReal_im]
    have hs_δ : Summable (fun k : ℕ ↦ δ k / (-4 : ℝ) ^ (k + 1)) :=
      summable_real_div_negFour_of_bdd (M := 2) fun k ↦
        abs_le.mpr ⟨by linarith [(hδ_bd k).1], by linarith [(hδ_bd k).2]⟩
    have him_split : (negFourSeries b).im =
        r + ∑' k : ℕ, δ k / (-4 : ℝ) ^ (k + 1) := by
      rw [← hs_im.tsum_eq]
      dsimp only [r]
      rw [vertLineParam_def, ← (summable_vertLineParam a).tsum_add hs_δ]
      refine tsum_congr fun k ↦ ?_
      rw [him_eq k]; dsimp only [δ]; ring
    have hpair_δ : (∑' k : ℕ, δ k / (-4 : ℝ) ^ (k + 1)) ∈ Set.Icc (-2 / 5 : ℝ) (3 / 5) := by
      rw [tsum_pair_negFour hs_δ]
      let g : ℕ → ℝ := fun m ↦ (-4 * δ (2 * m) + δ (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)
      have hg : Summable g := summable_pair_inv_sixteen (M := 9) fun m ↦ by
        rcases hδ_bd (2 * m) with ⟨hL0, hU0⟩; rcases hδ_bd (2 * m + 1) with ⟨hL1, hU1⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h16 : Summable (fun m : ℕ ↦ (1 / 16 : ℝ) ^ (m + 1)) := by
        simpa [pow_succ] using
          (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_right
            (1 / 16 : ℝ)
      constructor
      · calc (-2 / 5 : ℝ)
          _ = (-6 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := by rw [tsum_inv_sixteen_vert]; ring
          _ = ∑' m : ℕ, (-6 : ℝ) * (1 / 16 : ℝ) ^ (m + 1) := tsum_mul_left.symm
          _ ≤ ∑' m : ℕ, g m := Summable.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
              (by linarith [(hδ_bd (2 * m)).2, (hδ_bd (2 * m + 1)).1]) (by positivity))
              (h16.mul_left _) hg
      · calc ∑' m : ℕ, g m
          _ ≤ ∑' m : ℕ, (9 : ℝ) * (1 / 16 : ℝ) ^ (m + 1) := Summable.tsum_le_tsum (fun m ↦
              mul_le_mul_of_nonneg_right
                (by linarith [(hδ_bd (2 * m)).1, (hδ_bd (2 * m + 1)).2]) (by positivity))
              hg (h16.mul_left _)
          _ = (9 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := tsum_mul_left
          _ = 3 / 5 := by rw [tsum_inv_sixteen_vert]; ring
    rw [him_split]
    exact ⟨by linarith [hpair_δ.1], by linarith [hpair_δ.2]⟩
  refine Set.Subset.antisymm hsub ?_
  rintro z ⟨hz_re, hz_im⟩
  let φ : ℝ → ℂ := fun y ↦ (r : ℂ) + (y : ℂ) * Complex.I
  have hφ_cont : Continuous φ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let S : Set ℝ := φ ⁻¹' twinDragon
  have hS_closed : IsClosed S := isClosed_twinDragon.preimage hφ_cont
  have hlow_mem : r - 2 / 5 ∈ S := by
    have hfr := frontier_twinDragon_inter_planarLine_vert ha
    have hmem : (r : ℂ) + ((r - 2 / 5 : ℝ) : ℂ) * Complex.I ∈
        frontier twinDragon ∩ planarLine 1 0 r := by
      rw [hfr]; exact Or.inl rfl
    exact isClosed_twinDragon.frontier_subset hmem.1
  have hhigh_mem : r + 3 / 5 ∈ S := by
    have hfr := frontier_twinDragon_inter_planarLine_vert ha
    have hmem : (r : ℂ) + ((r + 3 / 5 : ℝ) : ℂ) * Complex.I ∈
        frontier twinDragon ∩ planarLine 1 0 r := by
      rw [hfr]; exact Or.inr rfl
    exact isClosed_twinDragon.frontier_subset hmem.1
  have hmid_mem : r ∈ S := by
    let d : ℕ → Fin 2 := fun n ↦ if n % 4 = 0 then a (n / 4) else 0
    have hcod : alphaCoding d = (r : ℂ) * (1 + Complex.I) := by
      rw [alphaCoding_eq_negFourCoding, negFourCoding_def]
      exact negFourSeries_pair_eval (a := a) (c₀ := 0) (c₁ := 0)
        (b := fun k ↦ (blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)) : ℂ))
        (fun m ↦ by
          rw [coe_blockDigitEquiv]
          have hw : (fun j : Fin 4 ↦ d (4 * (2 * m) + j)) = ![a (2 * m), 0, 0, 0] := by
            ext j; fin_cases j <;> dsimp only [d] <;>
              simp [show (4 * (2 * m)) % 4 = 0 by omega,
                show (4 * (2 * m) + 1) % 4 = 1 by omega,
                show (4 * (2 * m) + 2) % 4 = 2 by omega,
                show (4 * (2 * m) + 3) % 4 = 3 by omega,
                show (4 * (2 * m)) / 4 = 2 * m by omega]
          rw [hw, blockDigit_a000]; ring)
        (fun m ↦ by
          rw [coe_blockDigitEquiv]
          have hw : (fun j : Fin 4 ↦ d (4 * (2 * m + 1) + j)) = ![a (2 * m + 1), 0, 0, 0] := by
            ext j; fin_cases j <;> dsimp only [d] <;>
              simp [show (4 * (2 * m + 1)) % 4 = 0 by omega,
                show (4 * (2 * m + 1) + 1) % 4 = 1 by omega,
                show (4 * (2 * m + 1) + 2) % 4 = 2 by omega,
                show (4 * (2 * m + 1) + 3) % 4 = 3 by omega,
                show (4 * (2 * m + 1)) / 4 = 2 * m + 1 by omega]
          rw [hw, blockDigit_a000]; ring) |>.trans (by ring)
    have hmemK : (r : ℂ) * (1 + Complex.I) ∈ twinDragon := by
      rw [← hcod, ← range_alphaCoding]; exact ⟨d, rfl⟩
    change φ r ∈ twinDragon
    rw [show φ r = (r : ℂ) * (1 + Complex.I) by simp [φ]; ring]
    exact hmemK
  have hIoo_sub : Set.Ioo (r - 2 / 5) (r + 3 / 5) ⊆ S := by
    let U : Set ℝ := S ∩ Set.Ioo (r - 2 / 5) (r + 3 / 5)
    have hU_open : IsOpen U := by
      have heq : U = (φ ⁻¹' interior twinDragon) ∩ Set.Ioo (r - 2 / 5) (r + 3 / 5) := by
        ext y; simp only [U, Set.mem_inter_iff, S, Set.mem_preimage, Set.mem_Ioo]
        constructor
        · rintro ⟨hyS, hy1, hy2⟩
          refine ⟨?_, hy1, hy2⟩
          by_contra hnot
          have hfr : φ y ∈ frontier twinDragon ∩ planarLine 1 0 r :=
            ⟨isClosed_twinDragon.frontier_eq ▸ ⟨hyS, hnot⟩, by simp [φ]⟩
          rw [frontier_twinDragon_inter_planarLine_vert ha] at hfr
          rcases hfr with h | h <;> have him := congr_arg Complex.im h <;> simp [φ] at him <;>
            linarith
        · rintro ⟨hyint, hy1, hy2⟩
          exact ⟨interior_subset hyint, hy1, hy2⟩
      rw [heq]
      exact (isOpen_interior.preimage hφ_cont).inter isOpen_Ioo
    have hU_clopen : IsClosed ({y : Set.Ioo (r - 2 / 5) (r + 3 / 5) | (y : ℝ) ∈ U}) ∧
        IsOpen ({y : Set.Ioo (r - 2 / 5) (r + 3 / 5) | (y : ℝ) ∈ U}) := by
      constructor
      · have hcl : {y : Set.Ioo (r - 2 / 5) (r + 3 / 5) | (y : ℝ) ∈ U} =
            Subtype.val ⁻¹' S := by
          ext y; simp [U]
        rw [hcl]
        exact hS_closed.preimage continuous_subtype_val
      · exact hU_open.preimage continuous_subtype_val
    have : PreconnectedSpace (Set.Ioo (r - 2 / 5) (r + 3 / 5)) :=
      Subtype.preconnectedSpace isPreconnected_Ioo
    have hU_ne : ({y : Set.Ioo (r - 2 / 5) (r + 3 / 5) | (y : ℝ) ∈ U}).Nonempty :=
      ⟨⟨r, by norm_num, by norm_num⟩, hmid_mem, by norm_num, by norm_num⟩
    have hU_univ := isClopen_iff.mp ⟨hU_clopen.1, hU_clopen.2⟩ |>.resolve_left hU_ne.ne_empty
    intro y hy
    have hyU : (⟨y, hy⟩ : Set.Ioo (r - 2 / 5) (r + 3 / 5)) ∈
        {y : Set.Ioo (r - 2 / 5) (r + 3 / 5) | (y : ℝ) ∈ U} := by rw [hU_univ]; trivial
    exact hyU.1
  have hz_eq : φ z.im = z := Complex.ext (by simp [φ, hz_re]; rfl) (by simp [φ])
  rw [← hz_eq]
  have hzS : z.im ∈ S := by
    rcases eq_or_lt_of_le hz_im.1 with h | h
    · rw [← h]; exact hlow_mem
    · rcases eq_or_lt_of_le hz_im.2 with h' | h'
      · rw [h']; exact hhigh_mem
      · exact hIoo_sub ⟨h, h'⟩
  exact ⟨hzS, by simp [φ]; rfl⟩

/-- When `L : ℝ → ℂ` linearly reparametrizes `[a, b]` (`a ≤ b`) from `z₁ = L a` to `z₂ = L b`,
the Euclidean segment `segment ℝ z₁ z₂` equals `L '' Set.Icc a b`. -/
theorem segment_eq_Icc_map {z₁ z₂ : ℂ} {L : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hL : ∀ t : ℝ, L t = ((1 - (t - a) / (b - a)) • z₁ + ((t - a) / (b - a)) • z₂))
    (h1 : L a = z₁) (h2 : L b = z₂) :
    segment ℝ z₁ z₂ = L '' Set.Icc a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Set.Icc_self, Set.image_singleton, ← h1, ← h2, segment_same]
  · rw [segment_eq_image_lineMap]
    ext z; simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨a + s * (b - a), ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
      rw [hL]
      have hsub : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      simp only [AffineMap.lineMap_apply_module]
      rw [show (a + s * (b - a) - a) / (b - a) = s by field_simp [hsub]; ring]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le,
         div_le_one_of_le₀ (by linarith [ht.2]) (sub_pos.mpr hlt).le⟩, ?_⟩
      rw [hL]; simp [AffineMap.lineMap_apply_module]

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `K ∩ Δ_{1, 0, vertLineParam a}` is the closed
Euclidean segment from `r + (r - 2/5)i` to `r + (r + 3/5)i` (`r = vertLineParam a`). -/
theorem twinDragon_inter_planarLine_vert_eq_segment {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 1 0 (vertLineParam a) =
      segment ℝ
        ((vertLineParam a : ℂ) + ((vertLineParam a - 2 / 5 : ℝ) : ℂ) * Complex.I)
        ((vertLineParam a : ℂ) + ((vertLineParam a + 3 / 5 : ℝ) : ℂ) * Complex.I) := by
  let r := vertLineParam a
  let φ : ℝ → ℂ := fun y ↦ (r : ℂ) + (y : ℂ) * Complex.I
  have hseg := segment_eq_Icc_map (L := φ) (a := r - 2 / 5) (b := r + 3 / 5) (by linarith)
    (fun t ↦ by
      apply Complex.ext
      · simp only [φ, Complex.real_smul, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      · simp only [φ, Complex.real_smul, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
    rfl rfl
  rw [twinDragon_inter_planarLine_vert ha, hseg]
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨z.im, him, Complex.ext (by simp [φ, hre]; rfl) (by simp [φ])⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simp [φ]; rfl, by simpa [φ] using hy⟩

/-- Under a homeomorphism `e : ℝ ≃ₜ planarLine p q r` identifying `K ∩ Δ_{p,q,r}` with `Set.Icc a b`
(`a ≤ b`), the relative frontier of `K ∩ Δ_{p,q,r}` inside `Δ_{p,q,r}` maps to `{e a, e b}`. -/
theorem frontier_subtype_of_homeomorph_Icc {p q r : ℝ} (e : ℝ ≃ₜ planarLine p q r)
    {a b : ℝ} (hab : a ≤ b)
    (hpre : e ⁻¹' {z : planarLine p q r | (z : ℂ) ∈ twinDragon} = Set.Icc a b) :
    Subtype.val '' frontier {z : planarLine p q r | (z : ℂ) ∈ twinDragon} =
      {(e a : ℂ), (e b : ℂ)} := by
  have himg : {z : planarLine p q r | (z : ℂ) ∈ twinDragon} = e '' Set.Icc a b := by
    rw [← hpre, Set.image_preimage_eq _ e.surjective]
  rw [himg, ← e.image_frontier, frontier_Icc hab, Set.image_pair, Set.image_pair]

/-- Relative 1D boundary characterization `∂(K ∩ Δ_{1,0,r}) = {r + (r - 2/5)i, r + (r + 3/5)i}`
inside the vertical line subtype `planarLine 1 0 r`. -/
theorem frontier_subtype_twinDragon_inter_planarLine_vert {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    Subtype.val '' frontier {z : planarLine 1 0 (vertLineParam a) | (z : ℂ) ∈ twinDragon} =
      {(vertLineParam a : ℂ) + ((vertLineParam a - 2 / 5 : ℝ) : ℂ) * Complex.I,
       (vertLineParam a : ℂ) + ((vertLineParam a + 3 / 5 : ℝ) : ℂ) * Complex.I} := by
  let r := vertLineParam a
  let e : ℝ ≃ₜ planarLine 1 0 r :=
    { toFun := fun y ↦ ⟨(r : ℂ) + (y : ℂ) * Complex.I, by simp⟩
      invFun := fun z ↦ (z : ℂ).im
      left_inv := fun y ↦ by simp
      right_inv := fun ⟨z, hz⟩ ↦ by
        rw [mem_planarLine_iff, one_mul, zero_mul, add_zero] at hz
        exact Subtype.ext (Complex.ext (by simp [hz]) (by simp))
      continuous_toFun := (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        ).subtype_mk fun _ ↦ by simp
      continuous_invFun := Complex.continuous_im.comp continuous_subtype_val }
  refine frontier_subtype_of_homeomorph_Icc e (by linarith) ?_
  ext y
  have hmem : (e y : ℂ) ∈ twinDragon ↔ (e y : ℂ) ∈ twinDragon ∩ planarLine 1 0 r :=
    ⟨fun h ↦ ⟨h, (e y).prop⟩, fun h ↦ h.1⟩
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hmem]
  dsimp only [r]
  rw [twinDragon_inter_planarLine_vert ha]
  simp [e, r]


/-- The constant zero sequence does not end in `(01)^ω`. -/
theorem not_endsInAltZeroOne_zero : ¬ EndsInAltZeroOne (fun _ ↦ (0 : Fin 2)) := by
  rintro ⟨N, hN⟩; have := (hN 0).2; simp at this

/-- Parameter value `vertLineParam (fun _ ↦ 0) = 0`, recovering the `y`-axis case. -/
theorem vertLineParam_zero : vertLineParam (fun _ ↦ (0 : Fin 2)) = 0 := by
  simp [vertLineParam_def]

/-- A single-one sequence `k ↦ if k = 0 then 1 else 0` does not end in `(01)^ω`. -/
theorem not_endsInAltZeroOne_single :
    ¬ EndsInAltZeroOne (fun k ↦ if k = 0 then (1 : Fin 2) else 0) := by
  rintro ⟨N, hN⟩; have := (hN 1).2; simp at this

/-- Non-degenerate parameter evaluation `vertLineParam (fun k ↦ if k = 0 then 1 else 0) = -1/2`. -/
theorem vertLineParam_single :
    vertLineParam (fun k ↦ if k = 0 then (1 : Fin 2) else 0) = -1 / 2 := by
  rw [vertLineParam_def, tsum_eq_single 0]
  · simp; norm_num
  · intro k hk; simp [hk]

end Papers.arxiv_2402_18371
