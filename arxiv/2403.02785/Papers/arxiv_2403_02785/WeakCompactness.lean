module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v1),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.Consistency
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Step Reconstructions and Arzelà–Ascoli Compactness for Discrete Values

This module provides the step-function and continuous piecewise-linear reconstructions of discrete
Semi-Lagrangian iterates, Cantor diagonal subsequence extraction, and Arzelà–Ascoli uniform
convergence on compact sets for discrete value functions used in Section 7.2 (`Proposition 7.7`
`\label{prop:convergence}` and `Remark 7.8`, lines 1586–1666) of `arXiv:2403.02785v1`, proved in
Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02785.stepGridDensity`, `Papers.arxiv_2403_02785.stepGridValue`,
  `Papers.arxiv_2403_02785.stepGridPrice`, `Papers.arxiv_2403_02785.interpGridValue`,
  `Papers.arxiv_2403_02785.discreteSpacetimeMeasure`: piecewise-constant and continuous
  reconstructions of discrete grids `(m, u, ϖ)`.
* `Papers.arxiv_2403_02785.stepGridDensity_eq_on_cell`,
  `Papers.arxiv_2403_02785.stepGridPrice_eq_on_cell`,
  `Papers.arxiv_2403_02785.measurable_stepGridDensity`,
  `Papers.arxiv_2403_02785.measurable_stepGridPrice`: cell evaluation and measurability.
* `Papers.arxiv_2403_02785.abs_interpGridValue_space_sub_le`,
  `Papers.arxiv_2403_02785.abs_interpGridValue_time_sub_le`,
  `Papers.arxiv_2403_02785.abs_stepGridValue_sub_interpGridValue_le`: spatial/temporal
  Lipschitz estimates and comparison on compact boxes.
* `Papers.arxiv_2403_02785.exists_subseq_diagonal`: Cantor diagonal subsequence extraction for
  nested compact-box properties.
* `Papers.arxiv_2403_02785.exists_subseq_tendsto_interpGridValue`: Arzelà–Ascoli uniform
  convergence on every compact box `[-K, K] × [0, T]` for `interpGridValue` and `stepGridValue`.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

/-! ### Section 1: Piecewise-Constant Reconstructions, `interpGridValue`, and Diagonal Extraction -/

/-- Piecewise-constant spacetime step density taking value `m k i` on
`[i * ρ, (i + 1) * ρ) × [k * h, (k + 1) * h)` (`0 ≤ k < N`) and `0` elsewhere. -/
@[expose] noncomputable def stepGridDensity (ρ h : ℝ) (N : ℕ) (m : ℕ → ℤ → ℝ) (x t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < (N : ℝ) * h then m (Nat.floor (t / h)) ⌊x / ρ⌋ else 0

theorem stepGridDensity_def (ρ h : ℝ) (N : ℕ) (m : ℕ → ℤ → ℝ) :
    stepGridDensity ρ h N m =
      fun x t ↦ if 0 ≤ t ∧ t < (N : ℝ) * h then m (Nat.floor (t / h)) ⌊x / ρ⌋ else 0 := rfl

@[simp, grind =] theorem stepGridDensity_apply (ρ h : ℝ) (N : ℕ) (m : ℕ → ℤ → ℝ) (x t : ℝ) :
    stepGridDensity ρ h N m x t =
      if 0 ≤ t ∧ t < (N : ℝ) * h then m (Nat.floor (t / h)) ⌊x / ρ⌋ else 0 := rfl

/-- Piecewise-constant spacetime step value function taking value `u k i` on
`[i * ρ, (i + 1) * ρ) × [k * h, (k + 1) * h)` (`0 ≤ k < N`) and `u N i` outside `[0, N * h)`. -/
@[expose] noncomputable def stepGridValue (ρ h : ℝ) (N : ℕ) (u : ℕ → ℤ → ℝ) (x t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < (N : ℝ) * h then u (Nat.floor (t / h)) ⌊x / ρ⌋ else u N ⌊x / ρ⌋

theorem stepGridValue_def (ρ h : ℝ) (N : ℕ) (u : ℕ → ℤ → ℝ) :
    stepGridValue ρ h N u =
      fun x t ↦ if 0 ≤ t ∧ t < (N : ℝ) * h then u (Nat.floor (t / h)) ⌊x / ρ⌋ else u N ⌊x / ρ⌋ :=
  rfl

@[simp, grind =] theorem stepGridValue_apply (ρ h : ℝ) (N : ℕ) (u : ℕ → ℤ → ℝ) (x t : ℝ) :
    stepGridValue ρ h N u x t =
      if 0 ≤ t ∧ t < (N : ℝ) * h then u (Nat.floor (t / h)) ⌊x / ρ⌋ else u N ⌊x / ρ⌋ := rfl

/-- Piecewise-constant temporal step price taking value `ϖ k` on `[k * h, (k + 1) * h)`
(`0 ≤ k < N`) and `0` elsewhere. -/
@[expose] noncomputable def stepGridPrice (h : ℝ) (N : ℕ) (ϖ : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < (N : ℝ) * h then ϖ (Nat.floor (t / h)) else 0

theorem stepGridPrice_def (h : ℝ) (N : ℕ) (ϖ : ℕ → ℝ) :
    stepGridPrice h N ϖ =
      fun t ↦ if 0 ≤ t ∧ t < (N : ℝ) * h then ϖ (Nat.floor (t / h)) else 0 := rfl

@[simp, grind =] theorem stepGridPrice_apply (h : ℝ) (N : ℕ) (ϖ : ℕ → ℝ) (t : ℝ) :
    stepGridPrice h N ϖ t =
      if 0 ≤ t ∧ t < (N : ℝ) * h then ϖ (Nat.floor (t / h)) else 0 := rfl

/-- Continuous spacetime reconstruction of a value grid `u`: `p1Interp ρ (u k)` interpolated
linearly in time across `[k * h, (k + 1) * h]`, constant before `0` and after `N * h`. -/
@[expose] noncomputable def interpGridValue (ρ h : ℝ) (N : ℕ) (u : ℕ → ℤ → ℝ) (x t : ℝ) : ℝ :=
  if t ≤ 0 then p1Interp ρ (u 0) x
  else if (N : ℝ) * h ≤ t then p1Interp ρ (u N) x
  else
    let k := Nat.floor (t / h)
    let θ := (t - (k : ℝ) * h) / h
    (1 - θ) * p1Interp ρ (u k) x + θ * p1Interp ρ (u (k + 1)) x

theorem interpGridValue_def (ρ h : ℝ) (N : ℕ) (u : ℕ → ℤ → ℝ) (x t : ℝ) :
    interpGridValue ρ h N u x t =
      if t ≤ 0 then p1Interp ρ (u 0) x
      else if (N : ℝ) * h ≤ t then p1Interp ρ (u N) x
      else
        let k := Nat.floor (t / h)
        let θ := (t - (k : ℝ) * h) / h
        (1 - θ) * p1Interp ρ (u k) x + θ * p1Interp ρ (u (k + 1)) x := rfl

/-- Spacetime finite measure induced by `stepGridDensity ρ h N m` on `ℝ × [0, T]`. -/
@[expose] noncomputable def discreteSpacetimeMeasure (ρ h T : ℝ) (N : ℕ) (m : ℕ → ℤ → ℝ) :
    Measure (ℝ × ℝ) :=
  spacetimeDensityMeasure T (stepGridDensity ρ h N m)

theorem discreteSpacetimeMeasure_def (ρ h T : ℝ) (N : ℕ) (m : ℕ → ℤ → ℝ) :
    discreteSpacetimeMeasure ρ h T N m = spacetimeDensityMeasure T (stepGridDensity ρ h N m) := rfl

private lemma nat_floor_div_eq_of_mem_Ico {h t : ℝ} {k : ℕ} (hh : 0 < h)
    (ht_lo : gridT h k ≤ t) (ht_hi : t < gridT h (k + 1)) : Nat.floor (t / h) = k := by
  rw [Nat.floor_eq_iff (div_nonneg ((gridT_nonneg hh.le k).trans ht_lo) hh.le)]
  rw [gridT_apply] at ht_lo ht_hi
  refine ⟨(le_div_iff₀ hh).mpr ht_lo, (div_lt_iff₀ hh).mpr ?_⟩
  push_cast at ht_hi; exact ht_hi

private lemma int_floor_div_eq_of_mem_Ico {ρ x : ℝ} {i : ℤ} (hρ : 0 < ρ)
    (hx_lo : gridX ρ i ≤ x) (hx_hi : x < gridX ρ (i + 1)) : ⌊x / ρ⌋ = i := by
  refine Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hρ).mpr (by simpa [gridX_apply] using hx_lo),
    (div_lt_iff₀ hρ).mpr ?_⟩
  simpa [gridX_apply, Int.cast_add, Int.cast_one, add_mul, one_mul] using hx_hi

theorem stepGridDensity_eq_on_cell {ρ h : ℝ} {N k : ℕ} (m : ℕ → ℤ → ℝ) {i : ℤ} {x t : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hk : k < N)
    (hx : x ∈ Set.Ico (gridX ρ i) (gridX ρ (i + 1)))
    (ht : t ∈ Set.Ico (gridT h k) (gridT h (k + 1))) :
    stepGridDensity ρ h N m x t = m k i := by
  have ht0 : 0 ≤ t := (gridT_nonneg hh.le k).trans ht.1
  have htN : t < (N : ℝ) * h := ht.2.trans_le <| by
    rw [gridT_apply]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
  rw [stepGridDensity_apply, ite_eq_left_iff.mpr (fun hneg ↦ absurd ⟨ht0, htN⟩ hneg),
    nat_floor_div_eq_of_mem_Ico hh ht.1 ht.2, int_floor_div_eq_of_mem_Ico hρ hx.1 hx.2]

theorem stepGridPrice_eq_on_cell {h : ℝ} {N k : ℕ} (ϖ : ℕ → ℝ) {t : ℝ} (hh : 0 < h) (hk : k < N)
    (ht : t ∈ Set.Ico (gridT h k) (gridT h (k + 1))) :
    stepGridPrice h N ϖ t = ϖ k := by
  have ht0 : 0 ≤ t := (gridT_nonneg hh.le k).trans ht.1
  have htN : t < (N : ℝ) * h := ht.2.trans_le <| by
    rw [gridT_apply]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
  rw [stepGridPrice_apply, ite_eq_left_iff.mpr (fun hneg ↦ absurd ⟨ht0, htN⟩ hneg),
    nat_floor_div_eq_of_mem_Ico hh ht.1 ht.2]

theorem measurable_stepGridDensity (ρ h : ℝ) (N : ℕ) (m : ℕ → ℤ → ℝ) :
    Measurable (Function.uncurry (stepGridDensity ρ h N m)) := by
  have h1 : Measurable fun p : ℝ × ℝ ↦ m (Nat.floor (p.2 / h)) ⌊p.1 / ρ⌋ :=
    (Measurable.of_discrete (f := Function.uncurry m)).comp
      ((Nat.measurable_floor.comp (continuous_snd.div_const h).measurable).prodMk
        (Int.measurable_floor.comp (continuous_fst.div_const ρ).measurable))
  exact h1.ite ((measurableSet_Ici.preimage measurable_snd).inter
    (measurableSet_Iio.preimage measurable_snd)) measurable_const

theorem measurable_stepGridPrice (h : ℝ) (N : ℕ) (ϖ : ℕ → ℝ) :
    Measurable (stepGridPrice h N ϖ) :=
  ((Measurable.of_discrete (f := ϖ)).comp (Nat.measurable_floor.comp
    (continuous_id'.div_const h).measurable)).ite (measurableSet_Ici.inter measurableSet_Iio)
    measurable_const

/-- Clamped affine cell representation of `interpGridValue`, exposing global continuity and
temporal Lipschitz properties. -/
theorem interpGridValue_eq_sum {ρ h : ℝ} (hh : 0 < h) (N : ℕ) (u : ℕ → ℤ → ℝ) (x t : ℝ) :
    interpGridValue ρ h N u x t = p1Interp ρ (u 0) x + ∑ k ∈ Finset.range N,
      (p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x) *
        max 0 (min 1 ((t - (k : ℝ) * h) / h)) := by
  let g : ℕ → ℝ := fun k ↦ p1Interp ρ (u k) x
  let r : ℕ → ℝ := fun k ↦ max 0 (min 1 ((t - (k : ℝ) * h) / h))
  have hr_zero : ∀ k : ℕ, t ≤ (k : ℝ) * h → max 0 (min 1 ((t - (k : ℝ) * h) / h)) = 0 :=
    fun k hle ↦ by
      have h1 : (t - (k : ℝ) * h) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
      rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  have hr_one : ∀ k : ℕ, ((k : ℝ) + 1) * h ≤ t → max 0 (min 1 ((t - (k : ℝ) * h) / h)) = 1 :=
    fun k hge ↦ by
      have h1 : 1 ≤ (t - (k : ℝ) * h) / h := (one_le_div hh).mpr (by linarith)
      rw [min_eq_left h1, max_eq_right zero_le_one]
  rw [interpGridValue_def]; split_ifs with ht0 htN
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [hr_zero k (ht0.trans (mul_nonneg (Nat.cast_nonneg k) hh.le)), mul_zero], add_zero]
  · have hsum : (∑ k ∈ Finset.range N, (g (k + 1) - g k) * r k) = g N - g 0 := by
      have h1 : ∑ k ∈ Finset.range N, (g (k + 1) - g k) * r k =
          ∑ k ∈ Finset.range N, (g (k + 1) - g k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          dsimp only [r]
          rw [hr_one k ((mul_le_mul_of_nonneg_right hk1 hh.le).trans htN), mul_one]
      rw [h1, Finset.sum_range_sub g N]
    dsimp only [g, r] at hsum ⊢; rw [hsum]; ring
  · rw [not_le] at ht0 htN; set k₀ := Nat.floor (t / h)
    have hk₀_le : (k₀ : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht0.le hh.le))
    have ht_lt : t < ((k₀ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    have hk₀_ltN : k₀ < N := by
      by_contra hge
      have hNle : (N : ℝ) * h ≤ (k₀ : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hge)) hh.le
      linarith
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk₀_ltN)]
    have hpre : ∑ k ∈ Finset.range (k₀ + 1), (g (k + 1) - g k) * r k =
        (∑ k ∈ Finset.range k₀, (g (k + 1) - g k)) + (g (k₀ + 1) - g k₀) * r k₀ := by
      rw [Finset.sum_range_succ]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      dsimp only [r]
      rw [hr_one k ((mul_le_mul_of_nonneg_right hk1 hh.le).trans hk₀_le), mul_one]
    have hpost : ∑ k ∈ Finset.Ico (k₀ + 1) N, (g (k + 1) - g k) * r k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        dsimp only [r]
        rw [hr_zero k (ht_lt.le.trans (mul_le_mul_of_nonneg_right hk1 hh.le)), mul_zero]
    have hr_k₀ : r k₀ = (t - (k₀ : ℝ) * h) / h := by
      dsimp only [r]
      have h0 : 0 ≤ (t - (k₀ : ℝ) * h) / h := div_nonneg (sub_nonneg.mpr hk₀_le) hh.le
      have h1 : (t - (k₀ : ℝ) * h) / h ≤ 1 := (div_le_one hh).mpr (by linarith)
      rw [min_eq_right h1, max_eq_right h0]
    dsimp only; rw [hpre, Finset.sum_range_sub g k₀, hpost, add_zero, hr_k₀]
    dsimp only [g, r]; ring

private lemma sum_clamp_cell_eq {h : ℝ} (hh : 0 ≤ h) (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range N, max 0 (min h (t - (k : ℝ) * h)) = max 0 (min ((N : ℝ) * h) t) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    rcases le_total t 0 with ht | ht
    · rw [min_eq_right ht, max_eq_left ht]
    · rw [min_eq_left ht, max_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases le_total t ((N : ℝ) * h) with ht | ht
    · have h1 : min ((N : ℝ) * h + h) t = min ((N : ℝ) * h) t := by
        rw [min_eq_right (ht.trans (by linarith)), min_eq_right ht]
      have h2 : max 0 (min h (t - (N : ℝ) * h)) = 0 := by
        have ht0 : t - (N : ℝ) * h ≤ 0 := by linarith
        rw [min_eq_right (ht0.trans hh), max_eq_left ht0]
      rw [h1, h2, add_zero]
    · have hN0 : 0 ≤ (N : ℝ) * h := mul_nonneg (Nat.cast_nonneg N) hh
      rw [min_eq_left ht, max_eq_right hN0]
      rcases le_total (t - (N : ℝ) * h) h with hlt | hge
      · have hlt' : t ≤ (N : ℝ) * h + h := by linarith
        rw [min_eq_right hlt', min_eq_right hlt, max_eq_right (hN0.trans ht),
          max_eq_right (sub_nonneg.mpr ht)]; ring
      · have hge' : (N : ℝ) * h + h ≤ t := by linarith
        rw [min_eq_left hge', min_eq_left hge, max_eq_right hh, max_eq_right (by positivity)]

private lemma continuous_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuous_interpGridValue {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (N : ℕ)
    (u : ℕ → ℤ → ℝ) : Continuous (Function.uncurry (interpGridValue ρ h N u)) := by
  have heq : Function.uncurry (interpGridValue ρ h N u) = fun p : ℝ × ℝ ↦
      p1Interp ρ (u 0) p.1 + ∑ k ∈ Finset.range N,
        (p1Interp ρ (u (k + 1)) p.1 - p1Interp ρ (u k) p.1) *
          max 0 (min 1 ((p.2 - (k : ℝ) * h) / h)) := by
    ext ⟨x, t⟩; exact interpGridValue_eq_sum hh N u x t
  rw [heq]
  refine ((continuous_p1Interp hρ (u 0)).comp continuous_fst).add
    (continuous_finset_sum _ fun k _ ↦ ?_)
  exact (((continuous_p1Interp hρ (u (k + 1))).comp continuous_fst).sub
    ((continuous_p1Interp hρ (u k)).comp continuous_fst)).mul
    (continuous_const.max
      (continuous_const.min ((continuous_snd.sub continuous_const).div_const h)))

theorem abs_interpGridValue_space_sub_le {ρ h L_x : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (N : ℕ)
    {u : ℕ → ℤ → ℝ} (hu_lip : ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L_x * |gridX ρ i - gridX ρ j|)
    (t x₁ x₂ : ℝ) :
    |interpGridValue ρ h N u x₁ t - interpGridValue ρ h N u x₂ t| ≤ L_x * |x₁ - x₂| := by
  have h1 : ∀ k ≤ N, |p1Interp ρ (u k) x₁ - p1Interp ρ (u k) x₂| ≤ L_x * |x₁ - x₂| := fun k hk ↦
    abs_p1Interp_sub_le_of_gridLipschitz hρ (hu_lip k hk) x₁ x₂
  rw [interpGridValue_def, interpGridValue_def]; split_ifs with ht0 htN
  · exact h1 0 (Nat.zero_le N)
  · exact h1 N le_rfl
  · rw [not_le] at ht0 htN; set k := Nat.floor (t / h); set θ := (t - (k : ℝ) * h) / h
    have hk_le : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht0.le hh.le))
    have ht_lt : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    have hk_ltN : k < N := by
      by_contra hge
      have hNle : (N : ℝ) * h ≤ (k : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hge)) hh.le
      linarith
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hk_le) hh.le
    have hθ1 : θ ≤ 1 := (div_le_one hh).mpr (by linarith)
    have hd : ((1 - θ) * p1Interp ρ (u k) x₁ + θ * p1Interp ρ (u (k + 1)) x₁) -
        ((1 - θ) * p1Interp ρ (u k) x₂ + θ * p1Interp ρ (u (k + 1)) x₂) =
        (1 - θ) * (p1Interp ρ (u k) x₁ - p1Interp ρ (u k) x₂) +
          θ * (p1Interp ρ (u (k + 1)) x₁ - p1Interp ρ (u (k + 1)) x₂) := by ring
    dsimp only; rw [hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    have ha := mul_le_mul_of_nonneg_left (h1 k hk_ltN.le) (sub_nonneg.mpr hθ1)
    have hb := mul_le_mul_of_nonneg_left (h1 (k + 1) (Nat.succ_le_of_lt hk_ltN)) hθ0
    linarith

theorem abs_interpGridValue_time_sub_le {ρ h R L_t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 < h)
    (hLt : 0 ≤ L_t) (N : ℕ) {u : ℕ → ℤ → ℝ}
    (hu_dt : ∀ k < N, ∀ i : ℤ, |gridX ρ i| ≤ R + 1 → |u k i - u (k + 1) i| ≤ L_t * h)
    {x : ℝ} (hx : |x| ≤ R) (t₁ t₂ : ℝ) :
    |interpGridValue ρ h N u x t₁ - interpGridValue ρ h N u x t₂| ≤ L_t * |t₁ - t₂| := by
  have hk_step : ∀ k < N, |p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x| ≤ L_t * h := by
    intro k hk; rw [← p1Interp_sub hρ, p1Interp_eq_cell hρ]
    set j : ℤ := ⌊x / ρ⌋
    have hj_lo : gridX ρ j ≤ x := (le_div_iff₀ hρ).mp (Int.floor_le (x / ρ))
    have hj_hi : x < gridX ρ (j + 1) := by
      simpa only [gridX_apply, Int.cast_add, Int.cast_one, add_mul, one_mul] using
        (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (x / ρ))
    have hj_eq : gridX ρ (j + 1) = gridX ρ j + ρ := by simp [gridX_apply]; ring
    rw [hj_eq] at hj_hi
    have hj_abs : |gridX ρ j| ≤ R + 1 := by
      rw [abs_le]; constructor <;> linarith [abs_le.mp hx, hj_lo, hj_hi, hρ1]
    have hj1_abs : |gridX ρ (j + 1)| ≤ R + 1 := by
      rw [hj_eq, abs_le]; constructor <;> linarith [abs_le.mp hx, hj_lo, hj_hi, hρ1]
    have hb0 := p1Basis_nonneg ρ j x; have hb1 := p1Basis_nonneg ρ (j + 1) x
    have hsum : p1Basis ρ j x + p1Basis ρ (j + 1) x = 1 :=
      p1Basis_floor_add_p1Basis_floor_add_one hρ x
    have d0 : |(u (k + 1) - u k) j| ≤ L_t * h := by
      rw [Pi.sub_apply, abs_sub_comm]; exact hu_dt k hk j hj_abs
    have d1 : |(u (k + 1) - u k) (j + 1)| ≤ L_t * h := by
      rw [Pi.sub_apply, abs_sub_comm]; exact hu_dt k hk (j + 1) hj1_abs
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1]
    calc |(u (k + 1) - u k) j| * p1Basis ρ j x +
          |(u (k + 1) - u k) (j + 1)| * p1Basis ρ (j + 1) x
        ≤ (L_t * h) * p1Basis ρ j x + (L_t * h) * p1Basis ρ (j + 1) x :=
          add_le_add (mul_le_mul_of_nonneg_right d0 hb0) (mul_le_mul_of_nonneg_right d1 hb1)
      _ = L_t * h := by rw [← mul_add, hsum, mul_one]
  suffices hord : ∀ a b : ℝ, a ≤ b →
      |interpGridValue ρ h N u x b - interpGridValue ρ h N u x a| ≤ L_t * (b - a) by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_sub_comm, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hord t₁ t₂ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]; exact hord t₂ t₁ h21
  intro a b hab
  rw [interpGridValue_eq_sum hh, interpGridValue_eq_sum hh]
  let r : ℕ → ℝ → ℝ := fun k t ↦ max 0 (min 1 ((t - (k : ℝ) * h) / h))
  let ℓ : ℕ → ℝ → ℝ := fun k t ↦ max 0 (min h (t - (k : ℝ) * h))
  have hr_eq : ∀ k t, h * r k t = ℓ k t := fun k t ↦ by
    dsimp only [r, ℓ]
    have h1 : h * max 0 (min 1 ((t - (k : ℝ) * h) / h)) =
        max (h * 0) (h * min 1 ((t - (k : ℝ) * h) / h)) := mul_max_of_nonneg _ _ hh.le
    rw [h1, mul_zero, mul_min_of_nonneg _ _ hh.le, mul_one, mul_div_cancel₀ _ hh.ne']
  have hℓ_mono : ∀ k, ℓ k a ≤ ℓ k b := fun k ↦
    max_le_max_left 0 (min_le_min_left h (sub_le_sub_right hab _))
  have hdiff_eq : (p1Interp ρ (u 0) x + ∑ k ∈ Finset.range N,
        (p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x) * r k b) -
      (p1Interp ρ (u 0) x + ∑ k ∈ Finset.range N,
        (p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x) * r k a) =
      ∑ k ∈ Finset.range N,
        ((p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x) / h) * (ℓ k b - ℓ k a) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hr_eq k b, ← hr_eq k a]; field_simp [hh.ne']
  change |(p1Interp ρ (u 0) x + ∑ k ∈ Finset.range N,
        (p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x) * r k b) -
      (p1Interp ρ (u 0) x + ∑ k ∈ Finset.range N,
        (p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x) * r k a)| ≤ _
  rw [hdiff_eq]
  have hsum_ℓ : ∑ k ∈ Finset.range N, (ℓ k b - ℓ k a) ≤ b - a := by
    rw [Finset.sum_sub_distrib]; dsimp only [ℓ]
    rw [sum_clamp_cell_eq hh.le, sum_clamp_cell_eq hh.le]
    rcases le_total 0 (min ((N : ℝ) * h) a) with ha0 | ha0
    · rw [max_eq_right ha0, max_eq_right (ha0.trans (min_le_min_left _ hab))]
      rcases le_total ((N : ℝ) * h) a with hna | hna
      · rw [min_eq_left hna, min_eq_left (hna.trans hab), sub_self]; exact sub_nonneg.mpr hab
      · rw [min_eq_right hna]; linarith [min_le_right ((N : ℝ) * h) b]
    · rw [max_eq_left ha0, sub_zero]
      rcases le_total ((N : ℝ) * h) a with hna | hna
      · have hN0 : 0 ≤ (N : ℝ) * h := mul_nonneg (Nat.cast_nonneg N) hh.le
        rw [min_eq_left hna] at ha0
        have hN_zero : (N : ℝ) * h = 0 := le_antisymm ha0 hN0
        exact max_le (sub_nonneg.mpr hab) ((min_le_left _ _).trans (by linarith))
      · rw [min_eq_right hna] at ha0
        exact max_le (sub_nonneg.mpr hab) ((min_le_right _ _).trans (by linarith))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range N,
        |((p1Interp ρ (u (k + 1)) x - p1Interp ρ (u k) x) / h) * (ℓ k b - ℓ k a)|
      ≤ ∑ k ∈ Finset.range N, L_t * (ℓ k b - ℓ k a) := Finset.sum_le_sum fun k hk ↦ by
        rw [abs_mul, abs_div, abs_of_pos hh, abs_of_nonneg (sub_nonneg.mpr (hℓ_mono k))]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hh).mpr (hk_step k (Finset.mem_range.mp hk)))
          (sub_nonneg.mpr (hℓ_mono k))
    _ = L_t * ∑ k ∈ Finset.range N, (ℓ k b - ℓ k a) := (Finset.mul_sum _ _ _).symm
    _ ≤ L_t * (b - a) := mul_le_mul_of_nonneg_left hsum_ℓ hLt

private lemma interpGridValue_node {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) {N k : ℕ} (hk : k ≤ N)
    (u : ℕ → ℤ → ℝ) (i : ℤ) :
    interpGridValue ρ h N u (gridX ρ i) (gridT h k) = u k i := by
  rw [interpGridValue_def]; split_ifs with htk0 htkN
  · have hk0 : k = 0 := by
      by_contra hne
      have : 0 < (k : ℝ) * h := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) hh
      rw [gridT_apply] at htk0; linarith
    subst hk0; rw [p1Interp_gridX hρ]
  · have hkN : k = N := by
      have h1 : (N : ℝ) * h ≤ (k : ℝ) * h := by simpa [gridT_apply] using htkN
      exact le_antisymm hk (Nat.cast_le.mp (le_of_mul_le_mul_right h1 hh))
    subst hkN; rw [p1Interp_gridX hρ]
  · rw [not_le] at htk0 htkN
    have hfloor : Nat.floor (gridT h k / h) = k := by
      rw [gridT_apply, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
    dsimp only; rw [hfloor]
    have hθ : (gridT h k - (k : ℝ) * h) / h = 0 := by rw [gridT_apply, sub_self, zero_div]
    rw [hθ, sub_zero, one_mul, zero_mul, add_zero, p1Interp_gridX hρ]

/-- Comparison between the piecewise-constant `stepGridValue` and continuous `interpGridValue`
on `[-R, R] × [0, T]` (`Remark 7.8`). -/
theorem abs_stepGridValue_sub_interpGridValue_le {ρ h T R L_x L_t : ℝ} {N : ℕ} {u : ℕ → ℤ → ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 < h) (hNh : (N : ℝ) * h = T) (hLx : 0 ≤ L_x) (hLt : 0 ≤ L_t)
    (hu_lip : ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L_x * |gridX ρ i - gridX ρ j|)
    (hu_dt : ∀ k < N, ∀ i : ℤ, |gridX ρ i| ≤ R + 1 → |u k i - u (k + 1) i| ≤ L_t * h)
    {x t : ℝ} (hx : |x| ≤ R) (ht : t ∈ Set.Icc 0 T) :
    |stepGridValue ρ h N u x t - interpGridValue ρ h N u x t| ≤ L_x * ρ + L_t * h := by
  set i : ℤ := ⌊x / ρ⌋
  have hi_lo : gridX ρ i ≤ x := (le_div_iff₀ hρ).mp (Int.floor_le (x / ρ))
  have hi_hi : x < gridX ρ (i + 1) := by
    simpa only [gridX_apply, Int.cast_add, Int.cast_one, add_mul, one_mul] using
      (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (x / ρ))
  have hxi_dist : |gridX ρ i - x| ≤ ρ := by
    have h1 : gridX ρ (i + 1) = gridX ρ i + ρ := by simp [gridX_apply]; ring
    rw [abs_le]; constructor <;> linarith
  rcases lt_or_ge t T with ht_lt | ht_ge
  · set k := Nat.floor (t / h)
    have htk_lo : gridT h k ≤ t := by
      rw [gridT_apply]; exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht.1 hh.le))
    have htk_hi : t < gridT h (k + 1) := by
      rw [gridT_apply]; push_cast; exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    have hk_lt : k < N := by
      by_contra hge
      have hNle : (N : ℝ) * h ≤ (k : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hge)) hh.le
      rw [gridT_apply] at htk_lo; linarith [hNh, ht_lt]
    have hstep_val : stepGridValue ρ h N u x t = u k i := by
      rw [stepGridValue_apply, ite_eq_left_iff.mpr fun hneg ↦ absurd ⟨ht.1, hNh.symm ▸ ht_lt⟩ hneg]
    rw [hstep_val, ← interpGridValue_node hρ hh hk_lt.le u i]
    have h1 := abs_interpGridValue_space_sub_le hρ hh N hu_lip (gridT h k) (gridX ρ i) x
    have h2 := abs_interpGridValue_time_sub_le hρ hρ1 hh hLt N hu_dt hx (gridT h k) t
    have ht_dist : |gridT h k - t| ≤ h := by
      rw [show gridT h (k + 1) = gridT h k + h by rw [gridT_succ]] at htk_hi
      rw [abs_le]; constructor <;> linarith
    exact (abs_sub_le _ (interpGridValue ρ h N u x (gridT h k)) _).trans
      (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hxi_dist hLx))
        (h2.trans (mul_le_mul_of_nonneg_left ht_dist hLt)))
  · have ht_eq : t = T := le_antisymm ht.2 ht_ge
    have hstep_val : stepGridValue ρ h N u x t = u N i := by
      rw [stepGridValue_apply,
        ite_eq_right_iff.mpr fun hneg ↦ absurd (hNh.symm ▸ ht_eq ▸ hneg.2) (lt_irrefl _)]
    rw [hstep_val, ht_eq, ← hNh, ← gridT_apply, ← interpGridValue_node hρ hh le_rfl u i]
    exact ((abs_interpGridValue_space_sub_le hρ hh N hu_lip ((N : ℝ) * h) (gridX ρ i) x).trans
      (mul_le_mul_of_nonneg_left hxi_dist hLx)).trans
      (le_add_of_nonneg_right (mul_nonneg hLt hh.le))

/-- Elementary Cantor diagonal subsequence extraction: given properties `P m` closed under
passing to further strictly monotone subsequences (`∀ m χ τ, StrictMono τ → P m χ → P m (χ ∘ τ)`)
such that every `StrictMono` index sequence admits a further `StrictMono` subsequence satisfying
`P m`, there exists a single strictly monotone subsequence `φ` satisfying `P m φ` for all `m`. -/
theorem exists_subseq_diagonal (P : ℕ → (ℕ → ℕ) → Prop)
    (h_mono : ∀ (m : ℕ) (χ τ : ℕ → ℕ), StrictMono τ → P m χ → P m (χ ∘ τ))
    (h_shift : ∀ (m : ℕ) (χ : ℕ → ℕ), P m (fun k ↦ χ (k + m)) → P m χ)
    (h_step : ∀ m (ψ : ℕ → ℕ), StrictMono ψ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P m (ψ ∘ τ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P m φ := by
  have hrec : ∃ seq : ℕ → (ℕ → ℕ), StrictMono (seq 0) ∧
      (∀ m, ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq (m + 1) = seq m ∘ τ ∧ P m (seq (m + 1))) := by
    let step : ∀ m, {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
      fun m ⟨ψ, hψ⟩ ↦
        let τ := Classical.choose (h_step m ψ hψ)
        ⟨ψ ∘ τ, hψ.comp (Classical.choose_spec (h_step m ψ hψ)).1⟩
    let seqSub : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ step
    refine ⟨fun m ↦ (seqSub m).1, (seqSub 0).2, fun m ↦ ?_⟩
    let τ := Classical.choose (h_step m (seqSub m).1 (seqSub m).2)
    have hτ := Classical.choose_spec (h_step m (seqSub m).1 (seqSub m).2)
    exact ⟨τ, hτ.1, rfl, hτ.2⟩
  rcases hrec with ⟨seq, hseq0, hstep⟩
  have hseq_mono : ∀ m, StrictMono (seq m) := fun m ↦ by
    induction m with
    | zero => exact hseq0
    | succ m ih => obtain ⟨τ, hτ, heq, _⟩ := hstep m; rw [heq]; exact ih.comp hτ
  have hcomp : ∀ a b : ℕ, a ≤ b →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ seq b = seq a ∘ χ := fun a b hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨χ, hχ, heq⟩ := ih (Nat.le_add_right a d)
      obtain ⟨τ, hτ, hstep_eq, _⟩ := hstep (a + d)
      refine ⟨χ ∘ τ, hχ.comp hτ, ?_⟩
      rw [← add_assoc, hstep_eq, heq]; rfl
  let φ : ℕ → ℕ := fun n ↦ seq (n + 1) n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [φ]
    obtain ⟨τ, hτ, heq, _⟩ := hstep (n + 1)
    rw [heq]; change seq (n + 1) n < seq (n + 1) (τ (n + 1))
    exact (hseq_mono (n + 1)) (lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  obtain ⟨τm, _, _, hPm⟩ := hstep m
  let tail : ℕ → ℕ := fun k ↦ Classical.choose (hcomp (m + 1) (k + m + 1) (by omega)) (k + m)
  have htail_eq : ∀ k, φ (k + m) = seq (m + 1) (tail k) := fun k ↦ by
    dsimp only [φ, tail]
    have hc := (Classical.choose_spec (hcomp (m + 1) (k + m + 1) (by omega))).2
    exact congrFun hc (k + m)
  have htail_mono : StrictMono tail := strictMono_nat_of_lt_succ fun k ↦ by
    have hlt : φ (k + m) < φ (k + 1 + m) := hφ_mono (by omega)
    rw [htail_eq k, htail_eq (k + 1)] at hlt
    exact (hseq_mono (m + 1)).lt_iff_lt.mp hlt
  have hP_shift : P m (fun k ↦ φ (k + m)) := by
    rw [show (fun k ↦ φ (k + m)) = seq (m + 1) ∘ tail from funext htail_eq]
    exact h_mono m (seq (m + 1)) tail htail_mono hPm
  exact h_shift m φ hP_shift

/-! ### Section 2: Arzelà–Ascoli Compactness for Discrete Value Reconstructions -/

private lemma abs_interpGridValue_le_on_Icc {ρ h C_u R : ℝ} {N : ℕ} {u : ℕ → ℤ → ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 < h)
    (hu_bd : ∀ k ≤ N, ∀ i : ℤ, |gridX ρ i| ≤ R + 2 → |u k i| ≤ C_u)
    {x t : ℝ} (hx : |x| ≤ R + 1) : |interpGridValue ρ h N u x t| ≤ C_u := by
  have hp_bd : ∀ k ≤ N, |p1Interp ρ (u k) x| ≤ C_u := fun k hk ↦ by
    rw [p1Interp_eq_cell hρ]; set j : ℤ := ⌊x / ρ⌋
    have hj_lo : gridX ρ j ≤ x := (le_div_iff₀ hρ).mp (Int.floor_le (x / ρ))
    have hj_hi : x < gridX ρ (j + 1) := by
      simpa only [gridX_apply, Int.cast_add, Int.cast_one, add_mul, one_mul] using
        (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (x / ρ))
    have hj_eq : gridX ρ (j + 1) = gridX ρ j + ρ := by simp [gridX_apply]; ring
    rw [hj_eq] at hj_hi
    have hj_abs : |gridX ρ j| ≤ R + 2 := by
      rw [abs_le]; constructor <;> linarith [abs_le.mp hx, hj_lo, hj_hi, hρ1]
    have hj1_abs : |gridX ρ (j + 1)| ≤ R + 2 := by
      rw [hj_eq, abs_le]; constructor <;> linarith [abs_le.mp hx, hj_lo, hj_hi, hρ1]
    have hb0 := p1Basis_nonneg ρ j x; have hb1 := p1Basis_nonneg ρ (j + 1) x
    have hsum : p1Basis ρ j x + p1Basis ρ (j + 1) x = 1 :=
      p1Basis_floor_add_p1Basis_floor_add_one hρ x
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1]
    have d0 := hu_bd k hk j hj_abs; have d1 := hu_bd k hk (j + 1) hj1_abs
    calc |u k j| * p1Basis ρ j x + |u k (j + 1)| * p1Basis ρ (j + 1) x
        ≤ C_u * p1Basis ρ j x + C_u * p1Basis ρ (j + 1) x :=
          add_le_add (mul_le_mul_of_nonneg_right d0 hb0) (mul_le_mul_of_nonneg_right d1 hb1)
      _ = C_u := by rw [← mul_add, hsum, mul_one]
  rw [interpGridValue_def]; split_ifs with ht0 htN
  · exact hp_bd 0 (Nat.zero_le N)
  · exact hp_bd N le_rfl
  · rw [not_le] at ht0 htN; set k := Nat.floor (t / h); set θ := (t - (k : ℝ) * h) / h
    have hk_le : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht0.le hh.le))
    have ht_lt : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    have hk_ltN : k < N := by
      by_contra hge
      have hNle : (N : ℝ) * h ≤ (k : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hge)) hh.le
      linarith
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hk_le) hh.le
    have hθ1 : θ ≤ 1 := (div_le_one hh).mpr (by linarith)
    dsimp only; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    have d0 := hp_bd k hk_ltN.le; have d1 := hp_bd (k + 1) (Nat.succ_le_of_lt hk_ltN)
    calc (1 - θ) * |p1Interp ρ (u k) x| + θ * |p1Interp ρ (u (k + 1)) x|
        ≤ (1 - θ) * C_u + θ * C_u :=
          add_le_add (mul_le_mul_of_nonneg_left d0 (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left d1 hθ0)
      _ = C_u := by ring

/-- **Locally uniform convergence of discrete values (`Remark 7.8`)**: given vanishing meshes
`(ρ_n, h_n) → 0` with `N_n h_n = T`, uniform global spatial grid-Lipschitz bound `L_x`, and local
uniform boundedness and temporal Lipschitz bounds on compact intervals, there exist a strictly
monotone subsequence `φ` and a globally continuous limit `u` (locally bounded on `[-K, K] × [0, T]`)
such that both `interpGridValue` and `stepGridValue` converge uniformly to `u` on every compact
box `[-K, K] × [0, T]` (and on grid points `|gridX| ≤ K`). -/
theorem exists_subseq_tendsto_interpGridValue {T L_x : ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {uSeq : ℕ → ℕ → ℤ → ℝ} (hT : 0 < T) (hLx : 0 ≤ L_x)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0))
    (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hu_lip : ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
      |uSeq n k i - uSeq n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j|)
    (hu_box : ∀ R ≥ 0, ∃ C_u ≥ 0, ∃ L_t ≥ 0, ∀ n,
      (∀ k ≤ N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R + 2 → |uSeq n k i| ≤ C_u) ∧
      (∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R + 2 → |uSeq n k i - uSeq n (k + 1) i| ≤ L_t * h n)) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → ℝ → ℝ), StrictMono φ ∧
      Continuous (Function.uncurry u) ∧
      (∀ K ≥ 0, ∃ M_u : ℝ, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ M_u) ∧
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε ∧
        |stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε) ∧
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ k ≤ N (φ n), ∀ i : ℤ,
        |gridX (ρ (φ n)) i| ≤ K →
          |uSeq (φ n) k i - u (gridX (ρ (φ n)) i) (gridT (h (φ n)) k)| < ε) := by
  let B : ℕ → Set (ℝ × ℝ) := fun m ↦ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ×ˢ Set.Icc 0 T
  have hB_comp : ∀ m, IsCompact (B m) := fun _ ↦ isCompact_Icc.prod isCompact_Icc
  let P : ℕ → (ℕ → ℕ) → Prop := fun m χ ↦ ∃ g : ↥(B m) → ℝ, Continuous g ∧
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ z : ↥(B m),
      |interpGridValue (ρ (χ n)) (h (χ n)) (N (χ n)) (uSeq (χ n)) z.1.1 z.1.2 - g z| < ε
  have h_mono : ∀ (m : ℕ) (χ τ : ℕ → ℕ), StrictMono τ → P m χ → P m (χ ∘ τ) := by
    rintro m χ τ hτ ⟨g, hg, hlim⟩
    refine ⟨g, hg, fun ε hε ↦ ?_⟩
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlim ε hε)
    exact Filter.eventually_atTop.mpr ⟨K₀, fun n hn ↦ hK₀ (τ n) (hn.trans (hτ.id_le n))⟩
  have h_shift : ∀ (m : ℕ) (χ : ℕ → ℕ), P m (fun k ↦ χ (k + m)) → P m χ := by
    rintro m χ ⟨g, hg, hlim⟩
    refine ⟨g, hg, fun ε hε ↦ ?_⟩
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlim ε hε)
    refine Filter.eventually_atTop.mpr ⟨K₀ + m, fun n hn ↦ ?_⟩
    simpa [Nat.sub_add_cancel (by omega : m ≤ n)] using hK₀ (n - m) (by omega)
  have h_step : ∀ m (ψ : ℕ → ℕ), StrictMono ψ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P m (ψ ∘ τ) := by
    intro m ψ hψ
    obtain ⟨C_u, _, L_t, hLt0, hbox⟩ := hu_box (m : ℝ) (Nat.cast_nonneg m)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hρ0).2 1 zero_lt_one)
    let idx : ℕ → ℕ := fun k ↦ ψ (k + N₀)
    have hidx_le : ∀ k, N₀ ≤ idx k := fun k ↦
      (Nat.le_add_left N₀ k).trans (hψ.id_le (k + N₀))
    have : CompactSpace ↥(B m) := isCompact_iff_compactSpace.mp (hB_comp m)
    let F : ℕ → ↥(B m) →ᵇ ℝ := fun k ↦ BoundedContinuousFunction.mkOfCompact
      ⟨fun z : ↥(B m) ↦
          interpGridValue (ρ (idx k)) (h (idx k)) (N (idx k)) (uSeq (idx k)) z.1.1 z.1.2,
        (continuous_interpGridValue (hρ (idx k)) (hh (idx k)) (N (idx k))
          (uSeq (idx k))).comp continuous_subtype_val⟩
    have hF_bd : ∀ (f : ↥(B m) →ᵇ ℝ) (z : ↥(B m)), f ∈ Set.range F →
        f z ∈ Set.Icc (-C_u) C_u := by
      rintro f z ⟨k, rfl⟩
      have hρ1 := (hN₀ (idx k) (hidx_le k)).le
      have hz1 : |z.1.1| ≤ (m : ℝ) + 1 := abs_le.mpr z.2.1
      exact abs_le.mp (abs_interpGridValue_le_on_Icc (hρ (idx k)) hρ1 (hh (idx k))
        (hbox (idx k)).1 hz1)
    have hF_equi : Equicontinuous ((↑) : Set.range F → ↥(B m) → ℝ) := by
      refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr ?_)
      intro ε hε
      refine ⟨ε / (L_x + L_t + 1), div_pos hε (by positivity), ?_⟩
      rintro z₁ z₂ hz ⟨_, k, rfl⟩
      change dist (F k z₁) (F k z₂) < ε
      rw [Real.dist_eq]
      have hρ1 := (hN₀ (idx k) (hidx_le k)).le
      have hz₂_x : |z₂.1.1| ≤ (m : ℝ) + 1 := abs_le.mpr z₂.2.1
      have hsp := abs_interpGridValue_space_sub_le (hρ (idx k)) (hh (idx k)) (N (idx k))
        (hu_lip (idx k)) z₁.1.2 z₁.1.1 z₂.1.1
      have htm := abs_interpGridValue_time_sub_le (hρ (idx k)) hρ1 (hh (idx k)) hLt0 (N (idx k))
        (fun l hl i hi ↦ (hbox (idx k)).2 l hl i (by linarith)) hz₂_x z₁.1.2 z₂.1.2
      have hdx : |z₁.1.1 - z₂.1.1| ≤ dist z₁ z₂ :=
        (le_max_left _ _).trans_eq
          (by rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq])
      have hdt : |z₁.1.2 - z₂.1.2| ≤ dist z₁ z₂ :=
        (le_max_right _ _).trans_eq
          (by rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq])
      have htri := abs_sub_le (F k z₁)
        (interpGridValue (ρ (idx k)) (h (idx k)) (N (idx k)) (uSeq (idx k)) z₂.1.1 z₁.1.2)
        (F k z₂)
      have h1 : |F k z₁ -
          interpGridValue (ρ (idx k)) (h (idx k)) (N (idx k)) (uSeq (idx k)) z₂.1.1 z₁.1.2| ≤
          L_x * dist z₁ z₂ := by
        change |interpGridValue _ _ _ _ z₁.1.1 z₁.1.2 -
          interpGridValue _ _ _ _ z₂.1.1 z₁.1.2| ≤ _
        exact hsp.trans (mul_le_mul_of_nonneg_left hdx hLx)
      have h2 : |interpGridValue (ρ (idx k)) (h (idx k)) (N (idx k)) (uSeq (idx k)) z₂.1.1 z₁.1.2 -
          F k z₂| ≤ L_t * dist z₁ z₂ := by
        change |interpGridValue _ _ _ _ z₂.1.1 z₁.1.2 -
          interpGridValue _ _ _ _ z₂.1.1 z₂.1.2| ≤ _
        exact htm.trans (mul_le_mul_of_nonneg_left hdt hLt0)
      have htot : |F k z₁ - F k z₂| ≤ (L_x + L_t) * dist z₁ z₂ := by linarith
      have hlt : (L_x + L_t) * dist z₁ z₂ < (L_x + L_t + 1) * (ε / (L_x + L_t + 1)) :=
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt
          (mul_lt_mul_of_pos_left hz (by positivity))
      rw [mul_div_cancel₀ _ (by positivity)] at hlt
      exact htot.trans_lt hlt
    have hcomp := BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C_u) C_u) isCompact_Icc
      (Set.range F) hF_bd hF_equi
    obtain ⟨g, _, σ, hσ_mono, hσ_lim⟩ :=
      hcomp.isSeqCompact (fun k ↦ subset_closure (Set.mem_range_self k))
    refine ⟨fun k ↦ σ k + N₀, fun a b hab ↦ Nat.add_lt_add_right (hσ_mono hab) N₀,
      g, g.continuous, fun ε hε ↦ ?_⟩
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hσ_lim ε hε
    refine Filter.eventually_atTop.mpr ⟨M₁, fun n hn z ↦ ?_⟩
    have hdist := (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (hM₁ n hn)
    rw [Real.dist_eq] at hdist
    exact hdist
  obtain ⟨φ, hφ_mono, hP⟩ := exists_subseq_diagonal P h_mono h_shift h_step
  choose gm hgm_cont hgm_lim using hP
  have hgm_agree : ∀ m₁ m₂ (z : ℝ × ℝ) (h1 : z ∈ B m₁) (h2 : z ∈ B m₂),
      gm m₁ ⟨z, h1⟩ = gm m₂ ⟨z, h2⟩ := fun m₁ m₂ z h1 h2 ↦ by
    by_contra hne
    set d := |gm m₁ ⟨z, h1⟩ - gm m₂ ⟨z, h2⟩|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hgm_lim m₁ (d / 3) (by positivity))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hgm_lim m₂ (d / 3) (by positivity))
    have e1 := hN₁ (max N₁ N₂) (le_max_left _ _) ⟨z, h1⟩
    have e2 := hN₂ (max N₁ N₂) (le_max_right _ _) ⟨z, h2⟩
    linarith [abs_sub_le (gm m₁ ⟨z, h1⟩)
      (interpGridValue (ρ (φ (max N₁ N₂))) (h (φ (max N₁ N₂))) (N (φ (max N₁ N₂)))
        (uSeq (φ (max N₁ N₂))) z.1 z.2) (gm m₂ ⟨z, h2⟩),
      abs_sub_comm (gm m₁ ⟨z, h1⟩)
        (interpGridValue (ρ (φ (max N₁ N₂))) (h (φ (max N₁ N₂))) (N (φ (max N₁ N₂)))
          (uSeq (φ (max N₁ N₂))) z.1 z.2)]
  let clampT : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hclampT_mem : ∀ t, clampT t ∈ Set.Icc 0 T := fun t ↦
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclampT_eq : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → clampT t = t := fun ht ↦ by
    dsimp only [clampT]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hmem_B : ∀ x t : ℝ, (x, clampT t) ∈ B (Nat.ceil |x|) := fun x t ↦
    ⟨⟨by linarith [neg_abs_le x, Nat.le_ceil |x|], by linarith [le_abs_self x, Nat.le_ceil |x|]⟩,
      hclampT_mem t⟩
  let u : ℝ → ℝ → ℝ := fun x t ↦ gm (Nat.ceil |x|) ⟨(x, clampT t), hmem_B x t⟩
  have hu_on_B : ∀ (m : ℕ) (x t : ℝ) (hx : |x| ≤ (m : ℝ) + 1) (ht : t ∈ Set.Icc 0 T),
      u x t = gm m ⟨(x, t), ⟨abs_le.mp hx, ht⟩⟩ := fun m x t hx ht ↦ by
    have heq : (x, clampT t) = (x, t) := Prod.ext rfl (hclampT_eq ht)
    dsimp only [u]
    refine (hgm_agree (Nat.ceil |x|) m (x, clampT t) (hmem_B x t)
      ⟨abs_le.mp hx, hclampT_mem t⟩).trans ?_
    exact congrArg (gm m) (Subtype.ext heq)
  have hu_on_clamp : ∀ (m : ℕ) (x t : ℝ) (hx : |x| ≤ (m : ℝ) + 1),
      u x t = gm m ⟨(x, clampT t), ⟨abs_le.mp hx, hclampT_mem t⟩⟩ := fun m x t hx ↦
    hgm_agree (Nat.ceil |x|) m (x, clampT t) (hmem_B x t) ⟨abs_le.mp hx, hclampT_mem t⟩
  have hu_cont : Continuous (Function.uncurry u) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
    set m : ℕ := Nat.ceil |x₀| + 1
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < (m : ℝ) + 1}
    have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hx₀_mem : (x₀, t₀) ∈ U := by
      change |x₀| < ((Nat.ceil |x₀| + 1 : ℕ) : ℝ) + 1
      push_cast; linarith [Nat.le_ceil |x₀|]
    have hcont_U : ContinuousOn (Function.uncurry u) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      let f_map : ↥U → ↥(B m) := fun p ↦
        ⟨(p.1.1, clampT p.1.2), ⟨abs_le.mp (show |p.1.1| ≤ (m : ℝ) + 1 from p.2.le),
          hclampT_mem p.1.2⟩⟩
      have hf_cont : Continuous f_map := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_const.max (continuous_const.min continuous_id')).comp
            (continuous_snd.comp continuous_subtype_val))) _
      exact ((hgm_cont m).comp hf_cont).congr fun p ↦
        (hu_on_clamp m p.1.1 p.1.2 p.2.le).symm
    exact hcont_U.continuousAt (hU_open.mem_nhds hx₀_mem)
  refine ⟨φ, u, hφ_mono, hu_cont, fun K hK ↦ ?_, fun K hK ε hε ↦ ?_, fun K hK ε hε ↦ ?_⟩
  · obtain ⟨M_u, hMu⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Set.Icc (-K) K ×ˢ Set.Icc 0 T) hu_cont.continuousOn
    exact ⟨M_u, fun x hx t ht ↦ by simpa [Real.norm_eq_abs] using hMu (x, t) ⟨hx, ht⟩⟩
  · set m : ℕ := Nat.ceil K
    obtain ⟨C_u, _, L_t, hLt0, hbox⟩ := hu_box (m : ℝ) (Nat.cast_nonneg m)
    have hK_le_m1 : K ≤ (m : ℝ) + 1 := by linarith [Nat.le_ceil K]
    filter_upwards [hgm_lim m ε hε,
      (tendsto_order.mp (hρ0.comp hφ_mono.tendsto_atTop)).2 1 zero_lt_one,
      (tendsto_order.mp (hρ0.comp hφ_mono.tendsto_atTop)).2
        (ε / (4 * (L_x + 1))) (div_pos hε (by positivity)),
      (tendsto_order.mp (hh0.comp hφ_mono.tendsto_atTop)).2
        (ε / (4 * (L_t + 1))) (div_pos hε (by positivity)),
      hgm_lim m (ε / 2) (half_pos hε)] with n hgm_1 hρ1 hρ_eps hh_eps hgm_half x hx t ht
    have hx_m1 : |x| ≤ (m : ℝ) + 1 := (abs_le.mpr hx).trans hK_le_m1
    have hz_B : (x, t) ∈ B m := ⟨abs_le.mp hx_m1, ht⟩
    rw [hu_on_B m x t hx_m1 ht]
    refine ⟨hgm_1 ⟨(x, t), hz_B⟩, ?_⟩
    have hstep_le := abs_stepGridValue_sub_interpGridValue_le (hρ (φ n)) hρ1.le (hh (φ n))
      (hNh (φ n)) hLx hLt0 (hu_lip (φ n))
      (fun k hk i hi ↦ (hbox (φ n)).2 k hk i (by linarith)) hx_m1 ht
    have h1 : L_x * ρ (φ n) < ε / 4 := by
      have hmul : L_x * ρ (φ n) ≤ L_x * (ε / (4 * (L_x + 1))) :=
        mul_le_mul_of_nonneg_left hρ_eps.le hLx
      have hle : L_x * (ε / (4 * (L_x + 1))) < ε / 4 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hε]
      exact hmul.trans_lt hle
    have h2 : L_t * h (φ n) < ε / 4 := by
      have hmul : L_t * h (φ n) ≤ L_t * (ε / (4 * (L_t + 1))) :=
        mul_le_mul_of_nonneg_left hh_eps.le hLt0
      have hle : L_t * (ε / (4 * (L_t + 1))) < ε / 4 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hε]
      exact hmul.trans_lt hle
    linarith [abs_sub_le
      (stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t)
      (interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t)
      (gm m ⟨(x, t), hz_B⟩), hgm_half ⟨(x, t), hz_B⟩]
  · set m : ℕ := Nat.ceil K
    have hK_le_m1 : K ≤ (m : ℝ) + 1 := by linarith [Nat.le_ceil K]
    filter_upwards [hgm_lim m ε hε] with n hgm_n k hk i hi
    have hi_m1 : |gridX (ρ (φ n)) i| ≤ (m : ℝ) + 1 := hi.trans hK_le_m1
    have ht_Icc := gridT_mem_Icc (hh (φ n)) (hNh (φ n)) hk
    have hnode := interpGridValue_node (hρ (φ n)) (hh (φ n)) hk (uSeq (φ n)) i
    rw [hu_on_B m (gridX (ρ (φ n)) i) (gridT (h (φ n)) k) hi_m1 ht_Icc, ← hnode]
    exact hgm_n ⟨(gridX (ρ (φ n)) i, gridT (h (φ n)) k), ⟨abs_le.mp hi_m1, ht_Icc⟩⟩

end Papers.arxiv_2403_02785
