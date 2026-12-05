module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cubic $B_3$ Sidon Rank-One Construction and Column Separation

Constructs an explicit cubic $B_3$ Sidon cutting-and-stacking rank-one transformation
`cubicSidonParams` with wide grid scale `cubicGridScale j = 32 * 2 ^ j`, cutting count
`cubicCutCount j h = 8 * 2 ^ j * h`, and cubic base `cubicB r = 5 * r ^ 3`. Proves the structural
height and column-offset formulas for `cubicSidonParams`, three-term $B_3$ Sidon injectivity
(`cubic_sidon3_inj`, `cubic_sidon3_perm`), three-term integer column-sum separation
(`cubic_colDiff3_sep`), and the two-term column-difference separation corollary
(`cubic_colDiff_sep`).

## Main declarations

- `Papers.«arxiv-2410.11787».cubicGridScale`, `cubicCutCount`, `cubicB`, `cubicBasePos`,
  `cubicSpacers` (in `Papers.«arxiv-2410.11787»`): explicit cubic $B_3$ Sidon grid and spacer
  parameters.
- `Papers.«arxiv-2410.11787».cubicSidonParams`: cutting-and-stacking `RankOneParams` with cubic
  $B_3$ Sidon column offsets, plus `cubicSidonParams_r_eq`, `cubicSidonParams_colStart_eq`,
  `cubicSidonParams_spacer_ge`, `cubicSidonParams_eight_mul_height_le`,
  `cubicSidonParams_height_strictMono`, `cubicSidonParams_colStart_lt_height`,
  `cubicSidonParams_sum_three_height_le`, and `cubicSidonParams_stage_for_shift`.
- `Papers.«arxiv-2410.11787».cubic_sidon3_inj`, `cubic_sidon3_inj_perm`, `cubic_sidon3_perm`,
  `cubic_colDiff3_sep`, `cubic_colDiff_sep` (in `Papers.«arxiv-2410.11787»`): three-term $B_3$
  Sidon uniqueness and quantitative column-offset separation bounds.

## Source correspondence

Formalizes the cubic $B_3$ Sidon rank-one construction refining the Sidon construction mentioned
in Section 4 (`main.tex` line 204, citing Ryzhikov, *Mat. Sb.* 215:7 (2024)) of
`arXiv:2410.11787`.
-/

public section

noncomputable section

open Filter

namespace Papers.arxiv_2410_11787

/-! ### 1. Cubic $B_3$ Sidon Grid Parameters and Spacer Geometry -/

section CubicSidonParameters

/-- Stage-`j` grid scale `32 * 2 ^ j` separating cubic $B_3$ column-offset sums. -/
def cubicGridScale (j : ℕ) : ℕ := 32 * 2 ^ j

/-- Function-valued unfolding lemma for `cubicGridScale`. -/
theorem cubicGridScale_def : cubicGridScale = fun j ↦ 32 * 2 ^ j := by rfl

/-- Evaluation formula for `cubicGridScale`. -/
@[simp] theorem cubicGridScale_apply (j : ℕ) : cubicGridScale j = 32 * 2 ^ j := by rfl

private lemma cubicGridScale_ge (j : ℕ) : 32 ≤ cubicGridScale j := by
  rw [cubicGridScale_apply]; exact Nat.le_mul_of_pos_right 32 (Nat.two_pow_pos j)

/-- Number of columns `8 * 2 ^ j * h` cut at stage `j` from a tower of height `h`. -/
def cubicCutCount (j h : ℕ) : ℕ := 8 * 2 ^ j * h

/-- Function-valued unfolding lemma for `cubicCutCount`. -/
theorem cubicCutCount_def : cubicCutCount = fun j h ↦ 8 * 2 ^ j * h := by rfl

/-- Evaluation formula for `cubicCutCount`. -/
theorem cubicCutCount_apply (j h : ℕ) : cubicCutCount j h = 8 * 2 ^ j * h := by rfl

private lemma cubicCutCount_ge_eight (j : ℕ) {h : ℕ} (hh : 1 ≤ h) : 8 ≤ cubicCutCount j h := by
  rw [cubicCutCount_apply]; have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow; nlinarith

/-- Base radix `5 * r ^ 3` encoding distinct cubic power-sum triples `(∑ c, ∑ c^2, ∑ c^3)`. -/
def cubicB (r : ℕ) : ℕ := 5 * r ^ 3

/-- Function-valued unfolding lemma for `cubicB`. -/
theorem cubicB_def : cubicB = fun r ↦ 5 * r ^ 3 := by rfl

/-- Evaluation formula for `cubicB`. -/
@[simp] theorem cubicB_apply (r : ℕ) : cubicB r = 5 * r ^ 3 := by rfl

/-- Unscaled column base offset for column `c` at stage `j` with `r` columns. -/
def cubicBasePos (j r c : ℕ) : ℕ :=
  cubicGridScale j * (cubicB r ^ 2 * c + cubicB r * c ^ 2 + c ^ 3)

/-- Function-valued unfolding lemma for `cubicBasePos`. -/
theorem cubicBasePos_def :
    cubicBasePos =
      fun j r c ↦ cubicGridScale j * (cubicB r ^ 2 * c + cubicB r * c ^ 2 + c ^ 3) := by rfl

/-- Evaluation formula for `cubicBasePos`. -/
theorem cubicBasePos_apply (j r c : ℕ) :
    cubicBasePos j r c = cubicGridScale j * (cubicB r ^ 2 * c + cubicB r * c ^ 2 + c ^ 3) := by
  rfl

/-- Value of `cubicBasePos` at column `0`. -/
@[simp] theorem cubicBasePos_zero (j r : ℕ) : cubicBasePos j r 0 = 0 := by
  simp [cubicBasePos_apply]

/-- Strict monotonicity of `cubicBasePos j r` in the column index `c`. -/
theorem cubicBasePos_strictMono (j r : ℕ) : StrictMono (cubicBasePos j r) := by
  refine strictMono_nat_of_lt_succ fun c ↦ ?_
  simp only [cubicBasePos_apply]
  exact Nat.mul_lt_mul_of_pos_left (by nlinarith)
    (lt_of_lt_of_le (by decide) (cubicGridScale_ge j))

/-- Spacer count placed above column `c` at stage `j` when tower height is `h`. -/
def cubicSpacers (j h : ℕ) (c : Fin (cubicCutCount j h)) : ℕ :=
  (cubicBasePos j (cubicCutCount j h) (c.1 + 1) -
    cubicBasePos j (cubicCutCount j h) c.1 - 1) * h + 1

/-- Function-valued unfolding lemma for `cubicSpacers`. -/
theorem cubicSpacers_def :
    cubicSpacers = fun j h c ↦
      (cubicBasePos j (cubicCutCount j h) (c.1 + 1) -
        cubicBasePos j (cubicCutCount j h) c.1 - 1) * h + 1 := by rfl

/-- Evaluation formula for `cubicSpacers`. -/
theorem cubicSpacers_apply (j h : ℕ) (c : Fin (cubicCutCount j h)) :
    cubicSpacers j h c =
      (cubicBasePos j (cubicCutCount j h) (c.1 + 1) -
        cubicBasePos j (cubicCutCount j h) c.1 - 1) * h + 1 := by rfl

private lemma cubicSpacers_ge_mul_height (j h : ℕ) (c : Fin (cubicCutCount j h)) :
    31 * h + 1 ≤ cubicSpacers j h c := by
  rw [cubicSpacers_apply]
  let P : ℕ → ℕ := fun k ↦
    cubicB (cubicCutCount j h) ^ 2 * k + cubicB (cubicCutCount j h) * k ^ 2 + k ^ 3
  have hpoly : P c.1 < P (c.1 + 1) := by dsimp only [P]; nlinarith
  have hs_ge : 32 ≤ cubicGridScale j := cubicGridScale_ge j
  have hdiff : 32 ≤ cubicBasePos j (cubicCutCount j h) (c.1 + 1) -
      cubicBasePos j (cubicCutCount j h) c.1 := by
    simp only [cubicBasePos_apply]; rw [← Nat.mul_sub]
    have hq : 1 ≤ P (c.1 + 1) - P c.1 := by omega
    nlinarith
  have hmul := Nat.mul_le_mul_right h (show 31 ≤ cubicBasePos j (cubicCutCount j h) (c.1 + 1) -
    cubicBasePos j (cubicCutCount j h) c.1 - 1 by omega)
  omega

private lemma colStartNat_cubicSpacers (j h : ℕ) {c : ℕ} (hc : c ≤ cubicCutCount j h) :
    colStartNat h (cubicCutCount j h) (cubicSpacers j h) c =
      cubicBasePos j (cubicCutCount j h) c * h + c := by
  induction c with
  | zero => change 0 = cubicBasePos j (cubicCutCount j h) 0 * h + 0; simp
  | succ m ih =>
    have hm_lt : m < cubicCutCount j h := hc
    rw [colStartNat_succ, dite_eq_left hm_lt, ih hm_lt.le, cubicSpacers_apply]; dsimp only
    let B := cubicBasePos j (cubicCutCount j h)
    have hstep : B m + 1 ≤ B (m + 1) :=
      (cubicBasePos_strictMono j (cubicCutCount j h)).lt_iff_lt.mpr (Nat.lt_succ_self m)
    have hsub : (B (m + 1) - B m - 1) * h + h = (B (m + 1) - B m) * h := by
      cases h with | zero => simp | succ h' => rw [← Nat.succ_mul]; congr 1; omega
    have hadd : B m * h + (B (m + 1) - B m) * h = B (m + 1) * h := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    change B m * h + m + h + ((B (m + 1) - B m - 1) * h + 1) = B (m + 1) * h + (m + 1)
    omega

private lemma colStartNat_eq_mul_add_sum (h r : ℕ) (s : Fin r → ℕ) :
    colStartNat h r s r = r * h + ∑ c : Fin r, s c := by
  have hgen : ∀ k ≤ r,
      colStartNat h r s k = k * h + ∑ c : Fin r, if (c : ℕ) < k then s c else 0 := by
    intro k hk; induction k with
    | zero => change 0 = 0 * h + ∑ c : Fin r, if (c : ℕ) < 0 then s c else 0; simp
    | succ k ihk =>
      rw [colStartNat_succ, dite_eq_left (Nat.lt_of_succ_le hk), ihk (Nat.le_of_succ_le hk)]
      have hterm : ∀ c : Fin r, (if (c : ℕ) < k + 1 then s c else 0) =
          (if (c : ℕ) < k then s c else 0) + if (c : ℕ) = k then s c else 0 := fun c ↦ by
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single ⟨k, hk⟩
        (fun c _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hc)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (rfl : (⟨k, hk⟩ : Fin r).1 = k) h, Nat.succ_mul]
      omega
  simpa using hgen r le_rfl

end CubicSidonParameters

/-! ### 2. Cubic Sidon Rank-One Parameters and Stage Bounds -/

section CubicSidonParams

private def cubicHeightRec : ℕ → ℕ
  | 0 => 1
  | j + 1 => colStartNat (cubicHeightRec j) (cubicCutCount j (cubicHeightRec j))
      (cubicSpacers j (cubicHeightRec j)) (cubicCutCount j (cubicHeightRec j))

private lemma cubicHeightRec_pos (j : ℕ) : 1 ≤ cubicHeightRec j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [cubicHeightRec]; rw [colStartNat_cubicSpacers j _ le_rfl]
    have hp := (cubicBasePos_strictMono j (cubicCutCount j (cubicHeightRec j))).lt_iff_lt.mpr
      (lt_of_lt_of_le (by decide : 0 < 8) (cubicCutCount_ge_eight j ih))
    have h0 := cubicBasePos_zero j (cubicCutCount j (cubicHeightRec j)); nlinarith

/-- Explicit cubic $B_3$ Sidon cutting-and-stacking parameters `(r, s)` on
`(PhaseSpace, phaseVol)`. -/
def cubicSidonParams : RankOneParams where
  r j := cubicCutCount j (cubicHeightRec j)
  hr j := le_trans (by decide) (cubicCutCount_ge_eight j (cubicHeightRec_pos j))
  s j := cubicSpacers j (cubicHeightRec j)
  hs_top j := by
    have hge := cubicSpacers_ge_mul_height j (cubicHeightRec j)
      ⟨cubicCutCount j (cubicHeightRec j) - 1, Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 8)
        (cubicCutCount_ge_eight j (cubicHeightRec_pos j))) Nat.zero_lt_one⟩
    omega
  htend := by
    let rFn : ℕ → ℕ := fun k ↦ cubicCutCount k (cubicHeightRec k)
    let sFn : ∀ k, Fin (rFn k) → ℕ := fun k ↦ cubicSpacers k (cubicHeightRec k)
    have hr_pos : ∀ j : ℕ, (0 : ℝ) < rFn j := fun j ↦ by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8)
        (cubicCutCount_ge_eight j (cubicHeightRec_pos j))
    have hheight : ∀ j : ℕ, (stageRec rFn sFn j).height = cubicHeightRec j := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        change rFn j * (stageRec rFn sFn j).height + ∑ c : Fin (rFn j), sFn j c = _
        rw [ih]; exact (colStartNat_eq_mul_add_sum (cubicHeightRec j) (rFn j) (sFn j)).symm
    have htot_eq : ∀ j : ℕ, (stageRec rFn sFn j).totalLen =
        (cubicHeightRec j : ℝ) * (stageRec rFn sFn j).floorLen := fun j ↦ by
      induction j with
      | zero => change (1 : ℝ) = (cubicHeightRec 0 : ℝ) * 1; simp [cubicHeightRec]
      | succ j ih =>
        let g := stageRec rFn sFn j
        have hh_next : (nextStageGeom (rFn j) (sFn j) g).height = cubicHeightRec (j + 1) :=
          hheight (j + 1)
        have hstep : (nextStageGeom (rFn j) (sFn j) g).height =
            rFn j * g.height + ∑ c : Fin (rFn j), sFn j c := rfl
        change g.totalLen + ((∑ c : Fin (rFn j), sFn j c : ℕ) : ℝ) * (g.floorLen / (rFn j : ℝ)) =
          (cubicHeightRec (j + 1) : ℝ) * (g.floorLen / (rFn j : ℝ))
        rw [ih, ← hh_next, hstep, hheight j]; push_cast
        rw [add_mul, mul_comm (rFn j : ℝ), mul_assoc, mul_div_cancel₀ _ (hr_pos j).ne']
    have hL_pos : ∀ j : ℕ, 0 < (stageRec rFn sFn j).floorLen := fun j ↦ by
      induction j with | zero => exact zero_lt_one | succ j ih => exact div_pos ih (hr_pos j)
    have hlin : ∀ j : ℕ, (j + 1 : ℝ) ≤ (stageRec rFn sFn j).totalLen := fun j ↦ by
      induction j with
      | zero => change ((0 : ℕ) + 1 : ℝ) ≤ 1; norm_num
      | succ j ih =>
        let g := stageRec rFn sFn j
        have hsum_ge : (rFn j : ℝ) * (cubicHeightRec j : ℝ) ≤ ∑ x : Fin (rFn j), (sFn j x : ℝ) := by
          exact_mod_cast show rFn j * cubicHeightRec j ≤ ∑ c : Fin (rFn j), sFn j c by
            simpa using Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
              show cubicHeightRec j ≤ sFn j c by
                have hge := cubicSpacers_ge_mul_height j (cubicHeightRec j) c
                dsimp only [sFn]; omega
        have h1 : (1 : ℝ) ≤ (∑ x : Fin (rFn j), (sFn j x : ℝ)) * (g.floorLen / (rFn j : ℝ)) := by
          have hr_mul : ((rFn j : ℝ) * (cubicHeightRec j : ℝ)) * (g.floorLen / (rFn j : ℝ)) =
              (cubicHeightRec j : ℝ) * g.floorLen := by
            rw [mul_comm (rFn j : ℝ), mul_assoc, mul_div_cancel₀ _ (hr_pos j).ne']
          have h1g : (1 : ℝ) ≤ (cubicHeightRec j : ℝ) * g.floorLen := by
            rw [← htot_eq j]; linarith [Nat.cast_nonneg (α := ℝ) j]
          exact le_trans (hr_mul ▸ h1g)
            (mul_le_mul_of_nonneg_right hsum_ge (div_nonneg (hL_pos j).le (hr_pos j).le))
        change g.totalLen + ((∑ x : Fin (rFn j), sFn j x : ℕ) : ℝ) *
          (g.floorLen / (rFn j : ℝ)) ≥ _
        push_cast; linarith
    exact tendsto_atTop_mono hlin
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp)

private lemma cubicSidonParams_height_eq (j : ℕ) :
    cubicSidonParams.height j = cubicHeightRec j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [RankOneParams.height_succ, ih]
    change cubicCutCount j (cubicHeightRec j) * cubicHeightRec j +
      ∑ c : Fin (cubicCutCount j (cubicHeightRec j)), cubicSpacers j (cubicHeightRec j) c =
      cubicHeightRec (j + 1)
    exact (colStartNat_eq_mul_add_sum (cubicHeightRec j)
      (cubicCutCount j (cubicHeightRec j)) (cubicSpacers j (cubicHeightRec j))).symm

/-- Cutting multiplicity `r_j = 8 * 2 ^ j * h_j` for `cubicSidonParams`. -/
theorem cubicSidonParams_r_eq (j : ℕ) :
    cubicSidonParams.r j = 8 * 2 ^ j * cubicSidonParams.height j := by
  change cubicCutCount j (cubicHeightRec j) = 8 * 2 ^ j * cubicSidonParams.height j
  rw [cubicCutCount_apply, cubicSidonParams_height_eq j]

/-- Exact column-start formula for `cubicSidonParams` in terms of `cubicBasePos`. -/
theorem cubicSidonParams_colStart_eq (j : ℕ) {c : ℕ} (hc : c ≤ cubicSidonParams.r j) :
    cubicSidonParams.colStart j c =
      cubicBasePos j (cubicSidonParams.r j) c * cubicSidonParams.height j + c := by
  rw [RankOneParams.colStart_def, cubicSidonParams_height_eq j]
  exact colStartNat_cubicSpacers j (cubicHeightRec j) hc

/-- Every spacer block in `cubicSidonParams` at stage `j` has length at least `2 * height j`. -/
theorem cubicSidonParams_spacer_ge (j c : ℕ) (hc : c < cubicSidonParams.r j) :
    2 * cubicSidonParams.height j ≤ cubicSidonParams.s j ⟨c, hc⟩ := by
  have hge := cubicSpacers_ge_mul_height j (cubicHeightRec j) ⟨c, hc⟩
  change 2 * cubicSidonParams.height j ≤ cubicSpacers j (cubicHeightRec j) ⟨c, hc⟩
  rw [cubicSidonParams_height_eq j]; omega

/-- Stage heights grow by at least a factor of `8` at each step. -/
theorem cubicSidonParams_eight_mul_height_le (j : ℕ) :
    8 * cubicSidonParams.height j ≤ cubicSidonParams.height (j + 1) := by
  have hle : cubicSidonParams.r j * cubicSidonParams.height j ≤
      cubicSidonParams.height (j + 1) := by
    rw [cubicSidonParams.height_succ j]; exact Nat.le_add_right _ _
  rw [cubicSidonParams_r_eq j] at hle
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hh : 1 ≤ cubicSidonParams.height j := cubicSidonParams.height_pos j
  exact le_trans (Nat.mul_le_mul_right _ (show 8 ≤ 8 * 2 ^ j * cubicSidonParams.height j by
    nlinarith)) hle

/-- Stage heights of `cubicSidonParams` are strictly increasing. -/
theorem cubicSidonParams_height_strictMono : StrictMono cubicSidonParams.height := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hh := cubicSidonParams.height_pos j; have h8 := cubicSidonParams_eight_mul_height_le j; omega

/-- Every column start at stage `j` lies strictly below `height (j + 1)`. -/
theorem cubicSidonParams_colStart_lt_height (j : ℕ) {c : ℕ} (hc : c < cubicSidonParams.r j) :
    cubicSidonParams.colStart j c < cubicSidonParams.height (j + 1) := by
  have hlt := cubicSidonParams.colStart_add_lt_top j ⟨c, hc⟩ (cubicSidonParams.height_pos j)
  dsimp only at hlt; omega

/-- Geometric telescoping bound on triples of earlier-stage heights:
`∑ k < k', 3 * height (k + 1) ≤ 4 * height k'`. -/
theorem cubicSidonParams_sum_three_height_le (k' : ℕ) :
    ∑ k ∈ Finset.range k', 3 * cubicSidonParams.height (k + 1) ≤
      4 * cubicSidonParams.height k' := by
  induction k' with
  | zero => simp
  | succ k' ih =>
    rw [Finset.sum_range_succ]; have h8 := cubicSidonParams_eight_mul_height_le k'; omega

/-- Every positive shift `n` lies in a unique stage height interval `[height j, height (j + 1))`. -/
theorem cubicSidonParams_stage_for_shift {n : ℕ} (hn : 1 ≤ n) :
    ∃ j : ℕ, cubicSidonParams.height j ≤ n ∧ n < cubicSidonParams.height (j + 1) := by
  have hex : ∃ j : ℕ, n < cubicSidonParams.height j :=
    (cubicSidonParams_height_strictMono.tendsto_atTop.eventually (eventually_gt_atTop n)).exists
  let J := Nat.find hex
  have hJ_gt : n < cubicSidonParams.height J := Nat.find_spec hex
  have hJ_ne : J ≠ 0 := fun h0 ↦ by rw [h0, cubicSidonParams.height_zero] at hJ_gt; omega
  obtain ⟨j, hjJ⟩ := Nat.exists_eq_succ_of_ne_zero hJ_ne
  rw [hjJ] at hJ_gt
  exact ⟨j, Nat.not_lt.mp (Nat.find_min hex (show j < J by omega)), hJ_gt⟩

end CubicSidonParams

/-! ### 3. Cubic $B_3$ Sidon Uniqueness and Column-Sum Separation -/

section CubicSidonSeparation

private lemma cubic_vieta_poly_id (X c₁ c₂ c₃ : ℤ) :
    6 * ((X - c₁) * (X - c₂) * (X - c₃)) =
      6 * X ^ 3 - 6 * (c₁ + c₂ + c₃) * X ^ 2 +
        3 * ((c₁ + c₂ + c₃) ^ 2 - (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2)) * X -
        ((c₁ + c₂ + c₃) ^ 3 - 3 * (c₁ + c₂ + c₃) * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) +
          2 * (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3)) := by ring

private lemma quad_vieta_poly_id (X u₁ u₂ : ℤ) :
    2 * ((X - u₁) * (X - u₂)) =
      2 * X ^ 2 - 2 * (u₁ + u₂) * X + ((u₁ + u₂) ^ 2 - (u₁ ^ 2 + u₂ ^ 2)) := by ring

private lemma int_mul_eq_neg_of_lt {B k d : ℤ} (hB : 0 < B) (h : B * k = -d)
    (hd1 : -B < d) (hd2 : d < B) : k = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · nlinarith [show k ≤ -1 by omega]
  · nlinarith [show 1 ≤ k by omega]

private lemma cubic_power_sums_eq_of_cubicB_eq {r c₁ c₂ c₃ d₁ d₂ d₃ : ℕ} (hr : 1 ≤ r)
    (hc₁ : c₁ < r) (hc₂ : c₂ < r) (hc₃ : c₃ < r)
    (hd₁ : d₁ < r) (hd₂ : d₂ < r) (hd₃ : d₃ < r)
    (heq : (cubicB r ^ 2 * c₁ + cubicB r * c₁ ^ 2 + c₁ ^ 3) +
        (cubicB r ^ 2 * c₂ + cubicB r * c₂ ^ 2 + c₂ ^ 3) +
        (cubicB r ^ 2 * c₃ + cubicB r * c₃ ^ 2 + c₃ ^ 3) =
      (cubicB r ^ 2 * d₁ + cubicB r * d₁ ^ 2 + d₁ ^ 3) +
        (cubicB r ^ 2 * d₂ + cubicB r * d₂ ^ 2 + d₂ ^ 3) +
        (cubicB r ^ 2 * d₃ + cubicB r * d₃ ^ 2 + d₃ ^ 3)) :
    (c₁ : ℤ) + c₂ + c₃ = d₁ + d₂ + d₃ ∧
      (c₁ : ℤ) ^ 2 + c₂ ^ 2 + c₃ ^ 2 = d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 ∧
      (c₁ : ℤ) ^ 3 + c₂ ^ 3 + c₃ ^ 3 = d₁ ^ 3 + d₂ ^ 3 + d₃ ^ 3 := by
  have heqz : ((cubicB r ^ 2 * c₁ + cubicB r * c₁ ^ 2 + c₁ ^ 3) +
        (cubicB r ^ 2 * c₂ + cubicB r * c₂ ^ 2 + c₂ ^ 3) +
        (cubicB r ^ 2 * c₃ + cubicB r * c₃ ^ 2 + c₃ ^ 3) : ℤ) =
      ((cubicB r ^ 2 * d₁ + cubicB r * d₁ ^ 2 + d₁ ^ 3) +
        (cubicB r ^ 2 * d₂ + cubicB r * d₂ ^ 2 + d₂ ^ 3) +
        (cubicB r ^ 2 * d₃ + cubicB r * d₃ ^ 2 + d₃ ^ 3) : ℤ) := by exact_mod_cast heq
  set B : ℤ := (cubicB r : ℤ)
  set s₁ : ℤ := (c₁ : ℤ) + c₂ + c₃; set t₁ : ℤ := (d₁ : ℤ) + d₂ + d₃
  set s₂ : ℤ := (c₁ : ℤ) ^ 2 + c₂ ^ 2 + c₃ ^ 2; set t₂ : ℤ := (d₁ : ℤ) ^ 2 + d₂ ^ 2 + d₃ ^ 2
  set s₃ : ℤ := (c₁ : ℤ) ^ 3 + c₂ ^ 3 + c₃ ^ 3; set t₃ : ℤ := (d₁ : ℤ) ^ 3 + d₂ ^ 3 + d₃ ^ 3
  have hB_eq : B = 5 * (r : ℤ) ^ 3 := by simp [B, cubicB_apply]
  have hr3 : (1 : ℤ) ≤ (r : ℤ) ^ 3 := one_le_pow₀ (by exact_mod_cast hr)
  have hB_pos : 0 < B := by linarith
  have hpoly : B * (B * (s₁ - t₁) + (s₂ - t₂)) = -(s₃ - t₃) := by
    have hlin : B ^ 2 * s₁ + B * s₂ + s₃ = B ^ 2 * t₁ + B * t₂ + t₃ := by
      calc B ^ 2 * s₁ + B * s₂ + s₃
          = (B ^ 2 * (c₁ : ℤ) + B * (c₁ : ℤ) ^ 2 + (c₁ : ℤ) ^ 3) +
            (B ^ 2 * (c₂ : ℤ) + B * (c₂ : ℤ) ^ 2 + (c₂ : ℤ) ^ 3) +
            (B ^ 2 * (c₃ : ℤ) + B * (c₃ : ℤ) ^ 2 + (c₃ : ℤ) ^ 3) := by ring
        _ = (B ^ 2 * (d₁ : ℤ) + B * (d₁ : ℤ) ^ 2 + (d₁ : ℤ) ^ 3) +
            (B ^ 2 * (d₂ : ℤ) + B * (d₂ : ℤ) ^ 2 + (d₂ : ℤ) ^ 3) +
            (B ^ 2 * (d₃ : ℤ) + B * (d₃ : ℤ) ^ 2 + (d₃ : ℤ) ^ 3) := heqz
        _ = B ^ 2 * t₁ + B * t₂ + t₃ := by ring
    calc B * (B * (s₁ - t₁) + (s₂ - t₂)) = (B ^ 2 * s₁ + B * s₂) - (B ^ 2 * t₁ + B * t₂) := by ring
      _ = -(s₃ - t₃) := by linarith
  have hlt3 : ∀ {x : ℕ}, x < r → (x : ℤ) ^ 3 < (r : ℤ) ^ 3 := fun hx ↦ by
    exact_mod_cast Nat.pow_lt_pow_left hx (by decide : 3 ≠ 0)
  have hlt2 : ∀ {x : ℕ}, x < r → (x : ℤ) ^ 2 < (r : ℤ) ^ 3 := fun hx ↦ by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0))
      (Nat.pow_le_pow_right hr (by decide : 2 ≤ 3))
  have hs3_lt : s₃ < B := by linarith [hlt3 hc₁, hlt3 hc₂, hlt3 hc₃]
  have ht3_lt : t₃ < B := by linarith [hlt3 hd₁, hlt3 hd₂, hlt3 hd₃]
  have hs2_lt : s₂ < B := by linarith [hlt2 hc₁, hlt2 hc₂, hlt2 hc₃]
  have ht2_lt : t₂ < B := by linarith [hlt2 hd₁, hlt2 hd₂, hlt2 hd₃]
  have hnn : 0 ≤ s₃ ∧ 0 ≤ t₃ ∧ 0 ≤ s₂ ∧ 0 ≤ t₂ :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hk3 : B * (s₁ - t₁) + (s₂ - t₂) = 0 :=
    int_mul_eq_neg_of_lt hB_pos hpoly (by linarith) (by linarith)
  have h3_eq : s₃ = t₃ := by rw [hk3, mul_zero] at hpoly; linarith
  have hpoly2 : B * (s₁ - t₁) = -(s₂ - t₂) := by linarith
  have hk1 : s₁ - t₁ = 0 := int_mul_eq_neg_of_lt hB_pos hpoly2 (by linarith) (by linarith)
  exact ⟨by linarith, by rw [hk1, mul_zero] at hpoly2; linarith, h3_eq⟩

private lemma nat_pair_eq_cases_of_three_sums (u₀ u₁ u₂ v₀ v₁ v₂ : ℕ) (h0 : u₀ = v₀)
    (h1 : (u₀ : ℤ) + u₁ + u₂ = v₀ + v₁ + v₂)
    (h2 : (u₀ : ℤ) ^ 2 + u₁ ^ 2 + u₂ ^ 2 = v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2) :
    (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) := by
  have hsq0 : (u₀ : ℤ) ^ 2 = (v₀ : ℤ) ^ 2 := by rw [h0]
  have hzero : 2 * (((v₁ : ℤ) - u₁) * ((v₁ : ℤ) - u₂)) = 0 := by
    have hid : 2 * (((v₁ : ℤ) - u₁) * ((v₁ : ℤ) - u₂)) =
        2 * (((v₁ : ℤ) - v₁) * ((v₁ : ℤ) - v₂)) := by
      rw [quad_vieta_poly_id (v₁ : ℤ) u₁ u₂, quad_vieta_poly_id (v₁ : ℤ) v₁ v₂,
        show (u₁ : ℤ) + u₂ = v₁ + v₂ by omega, show (u₁ : ℤ) ^ 2 + u₂ ^ 2 = v₁ ^ 2 + v₂ ^ 2 by
          linarith]
    simpa using hid
  rcases mul_eq_zero.mp (by omega : ((v₁ : ℤ) - u₁) * ((v₁ : ℤ) - u₂) = 0) with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Permutation characterization of three-term cubic $B_3$ Sidon injectivity on triples. -/
theorem cubic_sidon3_inj_perm {r c₁ c₂ c₃ d₁ d₂ d₃ : ℕ} (hr : 1 ≤ r)
    (hc₁ : c₁ < r) (hc₂ : c₂ < r) (hc₃ : c₃ < r)
    (hd₁ : d₁ < r) (hd₂ : d₂ < r) (hd₃ : d₃ < r)
    (heq : (cubicB r ^ 2 * c₁ + cubicB r * c₁ ^ 2 + c₁ ^ 3) +
        (cubicB r ^ 2 * c₂ + cubicB r * c₂ ^ 2 + c₂ ^ 3) +
        (cubicB r ^ 2 * c₃ + cubicB r * c₃ ^ 2 + c₃ ^ 3) =
      (cubicB r ^ 2 * d₁ + cubicB r * d₁ ^ 2 + d₁ ^ 3) +
        (cubicB r ^ 2 * d₂ + cubicB r * d₂ ^ 2 + d₂ ^ 3) +
        (cubicB r ^ 2 * d₃ + cubicB r * d₃ ^ 2 + d₃ ^ 3)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, ![d₁, d₂, d₃] i = ![c₁, c₂, c₃] (σ i) := by
  obtain ⟨h1, h2, h3⟩ := cubic_power_sums_eq_of_cubicB_eq hr hc₁ hc₂ hc₃ hd₁ hd₂ hd₃ heq
  have hzero : 6 * (((d₁ : ℤ) - c₁) * ((d₁ : ℤ) - c₂) * ((d₁ : ℤ) - c₃)) = 0 := by
    have hid : 6 * (((d₁ : ℤ) - c₁) * ((d₁ : ℤ) - c₂) * ((d₁ : ℤ) - c₃)) =
        6 * (((d₁ : ℤ) - d₁) * ((d₁ : ℤ) - d₂) * ((d₁ : ℤ) - d₃)) := by
      rw [cubic_vieta_poly_id (d₁ : ℤ) c₁ c₂ c₃, cubic_vieta_poly_id (d₁ : ℤ) d₁ d₂ d₃,
        h1, h2, h3]
    simpa using hid
  rcases mul_eq_zero.mp (by omega : ((d₁ : ℤ) - c₁) * ((d₁ : ℤ) - c₂) * ((d₁ : ℤ) - c₃) = 0)
    with h12 | h13
  · rcases mul_eq_zero.mp h12 with hc1 | hc2
    · obtain rfl : c₁ = d₁ := by omega
      rcases nat_pair_eq_cases_of_three_sums c₁ c₂ c₃ c₁ d₂ d₃ rfl h1 h2
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, fun i ↦ by fin_cases i <;> rfl⟩
      · exact ⟨Equiv.swap 1 2, fun i ↦ by fin_cases i <;> rfl⟩
    · obtain rfl : c₂ = d₁ := by omega
      rcases nat_pair_eq_cases_of_three_sums c₂ c₁ c₃ c₂ d₂ d₃ rfl (by linarith) (by linarith)
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> rfl⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i ↦ by fin_cases i <;> rfl⟩
  · obtain rfl : c₃ = d₁ := by omega
    rcases nat_pair_eq_cases_of_three_sums c₃ c₁ c₂ c₃ d₂ d₃ rfl (by linarith) (by linarith)
        with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun i ↦ by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 2, fun i ↦ by fin_cases i <;> rfl⟩

/-- Three-term cubic $B_3$ Sidon injectivity up to permutation of the triple. -/
theorem cubic_sidon3_inj {r c₁ c₂ c₃ d₁ d₂ d₃ : ℕ} (hr : 1 ≤ r)
    (hc₁ : c₁ < r) (hc₂ : c₂ < r) (hc₃ : c₃ < r)
    (hd₁ : d₁ < r) (hd₂ : d₂ < r) (hd₃ : d₃ < r)
    (heq : (cubicB r ^ 2 * c₁ + cubicB r * c₁ ^ 2 + c₁ ^ 3) +
        (cubicB r ^ 2 * c₂ + cubicB r * c₂ ^ 2 + c₂ ^ 3) +
        (cubicB r ^ 2 * c₃ + cubicB r * c₃ ^ 2 + c₃ ^ 3) =
      (cubicB r ^ 2 * d₁ + cubicB r * d₁ ^ 2 + d₁ ^ 3) +
        (cubicB r ^ 2 * d₂ + cubicB r * d₂ ^ 2 + d₂ ^ 3) +
        (cubicB r ^ 2 * d₃ + cubicB r * d₃ ^ 2 + d₃ ^ 3)) :
    Multiset.ofList [c₁, c₂, c₃] = Multiset.ofList [d₁, d₂, d₃] := by
  obtain ⟨σ, hσ⟩ := cubic_sidon3_inj_perm hr hc₁ hc₂ hc₃ hd₁ hd₂ hd₃ heq
  have hsum : ∀ x y z : ℕ,
      Multiset.ofList [x, y, z] = ∑ i : Fin 3, ({![x, y, z] i} : Multiset ℕ) := fun x y z ↦ by
    rw [Fin.sum_univ_three, add_assoc, Multiset.singleton_add, Multiset.singleton_add]; rfl
  rw [hsum c₁ c₂ c₃, hsum d₁ d₂ d₃,
    ← Equiv.sum_comp σ (fun i ↦ ({![c₁, c₂, c₃] i} : Multiset ℕ))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hσ i]

/-- Permutation characterization of three-term cubic $B_3$ Sidon injectivity for maps
`Fin 3 → ℕ`. -/
theorem cubic_sidon3_perm {r : ℕ} (hr : 1 ≤ r) (c d : Fin 3 → ℕ)
    (hc : ∀ i, c i < r) (hd : ∀ i, d i < r)
    (heq : ∑ i : Fin 3, (cubicB r ^ 2 * c i + cubicB r * c i ^ 2 + c i ^ 3) =
      ∑ i : Fin 3, (cubicB r ^ 2 * d i + cubicB r * d i ^ 2 + d i ^ 3)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, d i = c (σ i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at heq
  obtain ⟨σ, hσ⟩ := cubic_sidon3_inj_perm hr (hc 0) (hc 1) (hc 2) (hd 0) (hd 1) (hd 2) heq
  have hd_eq : ∀ k : Fin 3, ![d 0, d 1, d 2] k = d k := fun k ↦ by fin_cases k <;> rfl
  have hc_eq : ∀ k : Fin 3, ![c 0, c 1, c 2] k = c k := fun k ↦ by fin_cases k <;> rfl
  exact ⟨σ, fun i ↦ by rw [← hd_eq i, ← hc_eq (σ i)]; exact hσ i⟩

/-- Quantitative integer separation `≥ 8 * height j` between sums of three column starts from
distinct index multisets at stage `j`. -/
theorem cubic_colDiff3_sep (j : ℕ) {c₁ c₂ c₃ d₁ d₂ d₃ : ℕ}
    (hc₁ : c₁ < cubicSidonParams.r j) (hc₂ : c₂ < cubicSidonParams.r j)
    (hc₃ : c₃ < cubicSidonParams.r j) (hd₁ : d₁ < cubicSidonParams.r j)
    (hd₂ : d₂ < cubicSidonParams.r j) (hd₃ : d₃ < cubicSidonParams.r j)
    (hne : Multiset.ofList [c₁, c₂, c₃] ≠ Multiset.ofList [d₁, d₂, d₃]) :
    8 * (cubicSidonParams.height j : ℤ) ≤
      |(cubicSidonParams.colStart j c₁ + cubicSidonParams.colStart j c₂ +
          cubicSidonParams.colStart j c₃ : ℤ) -
        (cubicSidonParams.colStart j d₁ + cubicSidonParams.colStart j d₂ +
          cubicSidonParams.colStart j d₃ : ℤ)| := by
  let r := cubicSidonParams.r j; let h := cubicSidonParams.height j
  have hrz : (r : ℤ) = 8 * (2 ^ j : ℤ) * (h : ℤ) := by exact_mod_cast cubicSidonParams_r_eq j
  have hr_pos : 1 ≤ r := le_trans (by decide : 1 ≤ 2) (cubicSidonParams.hr j)
  let Q : ℕ → ℕ := fun c ↦ cubicB r ^ 2 * c + cubicB r * c ^ 2 + c ^ 3
  have hQz_ne : ((Q c₁ + Q c₂ + Q c₃ : ℕ) : ℤ) ≠ ((Q d₁ + Q d₂ + Q d₃ : ℕ) : ℤ) := by
    exact_mod_cast fun heq ↦ hne (cubic_sidon3_inj hr_pos hc₁ hc₂ hc₃ hd₁ hd₂ hd₃ heq)
  have hcol_z : ∀ {c : ℕ}, c ≤ r →
      (cubicSidonParams.colStart j c : ℤ) = 32 * (2 ^ j : ℤ) * (h : ℤ) * (Q c : ℤ) + (c : ℤ) := by
    intro c hc; rw [cubicSidonParams_colStart_eq j hc, cubicBasePos_apply, cubicGridScale_apply]
    dsimp only [Q, r, h]; push_cast; ring
  have hdiff_eq : (cubicSidonParams.colStart j c₁ + cubicSidonParams.colStart j c₂ +
        cubicSidonParams.colStart j c₃ : ℤ) - (cubicSidonParams.colStart j d₁ +
        cubicSidonParams.colStart j d₂ + cubicSidonParams.colStart j d₃ : ℤ) =
      32 * (2 ^ j : ℤ) * (h : ℤ) * (((Q c₁ + Q c₂ + Q c₃ : ℕ) : ℤ) -
        ((Q d₁ + Q d₂ + Q d₃ : ℕ) : ℤ)) + (((c₁ : ℤ) + c₂ + c₃) - ((d₁ : ℤ) + d₂ + d₃)) := by
    push_cast; rw [hcol_z hc₁.le, hcol_z hc₂.le, hcol_z hc₃.le,
      hcol_z hd₁.le, hcol_z hd₂.le, hcol_z hd₃.le]; ring
  have hp_ge : (1 : ℤ) ≤ (2 ^ j : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have h2jh_nn : (0 : ℤ) ≤ (2 ^ j : ℤ) * (h : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
  have hrem : -3 * (r : ℤ) ≤ ((c₁ : ℤ) + c₂ + c₃) - ((d₁ : ℤ) + d₂ + d₃) ∧
      ((c₁ : ℤ) + c₂ + c₃) - ((d₁ : ℤ) + d₂ + d₃) ≤ 3 * (r : ℤ) := ⟨by omega, by omega⟩
  have h8 : 8 * (h : ℤ) ≤ 8 * (2 ^ j : ℤ) * (h : ℤ) := by nlinarith
  rw [hdiff_eq]
  rcases lt_or_gt_of_ne hQz_ne with hlt | hgt
  · have : 32 * (2 ^ j : ℤ) * (h : ℤ) * (((Q c₁ + Q c₂ + Q c₃ : ℕ) : ℤ) -
        ((Q d₁ + Q d₂ + Q d₃ : ℕ) : ℤ)) ≤ -(32 * (2 ^ j : ℤ) * (h : ℤ)) := by nlinarith
    exact le_abs.mpr (Or.inr (by linarith))
  · have : 32 * (2 ^ j : ℤ) * (h : ℤ) ≤ 32 * (2 ^ j : ℤ) * (h : ℤ) *
        (((Q c₁ + Q c₂ + Q c₃ : ℕ) : ℤ) - ((Q d₁ + Q d₂ + Q d₃ : ℕ) : ℤ)) := by nlinarith
    exact le_abs.mpr (Or.inl (by linarith))

/-- Two-term column-difference separation `≥ 2 * height j` for distinct ordered pairs `(c₁, c₂)`
and `(c₁', c₂')` at stage `j`. -/
theorem cubic_colDiff_sep (j : ℕ) {c₁ c₂ c₁' c₂' : ℕ}
    (hc₁ : c₁ < c₂) (hc₂ : c₂ < cubicSidonParams.r j)
    (hc₁' : c₁' < c₂') (hc₂' : c₂' < cubicSidonParams.r j)
    (hne : (c₁, c₂) ≠ (c₁', c₂')) :
    2 * (cubicSidonParams.height j : ℤ) ≤
      |((cubicSidonParams.colStart j c₂ : ℤ) - cubicSidonParams.colStart j c₁) -
        ((cubicSidonParams.colStart j c₂' : ℤ) - cubicSidonParams.colStart j c₁')| := by
  have h0_lt : 0 < cubicSidonParams.r j := lt_of_lt_of_le (by decide) (cubicSidonParams.hr j)
  have hne_ms : Multiset.ofList [c₂, c₁', 0] ≠ Multiset.ofList [c₂', c₁, 0] := by
    intro heq
    have hswap : ∀ x y : ℕ, Multiset.ofList [x, y, 0] = 0 ::ₘ x ::ₘ ({y} : Multiset ℕ) :=
      fun x y ↦ ((Multiset.cons_swap 0 x {y}).trans
        (congrArg (x ::ₘ ·) (Multiset.cons_swap 0 y 0))).symm
    rw [hswap c₂ c₁', hswap c₂' c₁] at heq
    have hpair : c₂ ::ₘ ({c₁'} : Multiset ℕ) = c₂' ::ₘ ({c₁} : Multiset ℕ) :=
      (Multiset.cons_inj_right 0).mp heq
    rcases Multiset.mem_cons.mp (hpair ▸ Multiset.mem_cons_self c₂ {c₁'}) with rfl | hmem1
    · exact hne (Prod.ext (Multiset.singleton_inj.mp ((Multiset.cons_inj_right c₂).mp hpair)).symm
        rfl)
    · have : c₂ = c₁ := Multiset.mem_singleton.mp hmem1; omega
  have hsep := cubic_colDiff3_sep j hc₂ (lt_trans hc₁' hc₂') h0_lt hc₂' (lt_trans hc₁ hc₂)
    h0_lt hne_ms
  have hh_nn : (0 : ℤ) ≤ (cubicSidonParams.height j : ℤ) := Nat.cast_nonneg _
  rw [show (cubicSidonParams.colStart j c₂ + cubicSidonParams.colStart j c₁' +
        cubicSidonParams.colStart j 0 : ℤ) - (cubicSidonParams.colStart j c₂' +
        cubicSidonParams.colStart j c₁ + cubicSidonParams.colStart j 0 : ℤ) =
      ((cubicSidonParams.colStart j c₂ : ℤ) - cubicSidonParams.colStart j c₁) -
        ((cubicSidonParams.colStart j c₂' : ℤ) - cubicSidonParams.colStart j c₁') by
    rw [cubicSidonParams.colStart_zero j]; ring] at hsep
  linarith

end CubicSidonSeparation

end Papers.arxiv_2410_11787
