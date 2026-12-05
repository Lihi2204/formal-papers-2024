module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad H. Kazma, Ahmad F. Taha,
   "Multilinear Extensions in Submodular Optimization for Optimal Sensor Scheduling in Nonlinear
   Networks", arXiv:2408.03833, https://arxiv.org/abs/2408.03833. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03833.SubmodularObservability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Switching Continuous-Greedy and Partition-Matroid Pipage Rounding Witnesses

This module provides non-degenerate joint non-vacuity witnesses for the piecewise-differentiable
continuous greedy theorems and general matroid pipage rounding guarantees of
`Papers.arxiv_2408_03833.SubmodularObservability` under standard Lean axioms:

- `continuous_greedy_varObsRankFn_switching_witness`: non-modular 3-sensor rank instance (`r = 2`)
  with a genuine greedy argmax switch from `{0, 1}` to `{0, 2}` at `t = 1 / 2` and fractional
  endpoint `x 1 = ![1, 1 / 2, 1 / 2]`.
- `continuous_greedy_varObsRegLogDetFn_switching_witness`: non-modular 3-sensor regularized
  log-determinant instance (`r = 2`, `A₀ = I₂`) with irrational switching time
  `tStar = Real.log (20 / 13) / Real.log (25 / 9) ∈ (0, 1)` and fractional endpoint
  `x 1 = ![1, tStar, 1 - tStar]`.
- `continuous_greedy_varObsTraceFn_switching_witness`: tied-sensor 3-sensor trace instance (`r = 1`)
  switching from sensor `0` to sensor `1` at `t = 1 / 2` with fractional endpoint
  `x 1 = ![1 / 2, 1 / 2, 0]`.
- `pipage_rounding_partition_matroid_witness`: non-uniform `Fin 4` partition matroid
  `U₁({0, 1}) ⊕ U₁({2, 3})` at `x = (1 / 2, 1 / 2, 1 / 2, 1 / 2)` for a non-modular `varObsRankFn`
  objective.
-/

public section

namespace Papers.arxiv_2408_03833

open Filter Matrix PaperLib.Optimization.Submodular Topology

section SwitchingAndMatroidWitnesses

private lemma hasDerivAt_min_const_of_lt {a t : ℝ} (ht : t < a) :
    HasDerivAt (fun s : ℝ ↦ min s a) 1 t := by
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_id' t) ?_
  filter_upwards [eventually_lt_nhds ht] with s hs
  exact min_eq_left hs.le

private lemma hasDerivAt_min_const_of_gt {a t : ℝ} (ht : a < t) :
    HasDerivAt (fun s : ℝ ↦ min s a) 0 t := by
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t a) ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact min_eq_right hs.le

private lemma hasDerivAt_max_sub_zero_of_lt {a t : ℝ} (ht : t < a) :
    HasDerivAt (fun s : ℝ ↦ max (s - a) 0) 0 t := by
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (0 : ℝ)) ?_
  filter_upwards [eventually_lt_nhds ht] with s hs
  exact max_eq_right (sub_nonpos.mpr hs.le)

private lemma hasDerivAt_max_sub_zero_of_gt {a t : ℝ} (ht : a < t) :
    HasDerivAt (fun s : ℝ ↦ max (s - a) 0) 1 t := by
  refine HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_id' t).sub_const a) ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact max_eq_left (sub_nonneg.mpr hs.le)

private lemma switchingPath2_spec {a : ℝ} (ha : 0 < a) :
    let x : ℝ → Fin 3 → ℝ := fun t ↦ ![t, min t a, max (t - a) 0]
    let v : ℝ → Fin 3 → ℝ := fun t ↦ if t < a then ![(1 : ℝ), 1, 0] else ![1, 0, 1]
    ContinuousOn x (Set.Icc 0 1) ∧ x 0 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {a}, v t ∈ snsRelaxedFeasible (Fin 3) 2) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {a}, HasDerivAt x (v t) t) := by
  intro x v
  refine ⟨(continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_id
    · exact continuous_id.min continuous_const
    · exact (continuous_id.sub continuous_const).max continuous_const).continuousOn, ?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [x]
    · simp [x, min_eq_left ha.le]
    · simp [x, max_eq_right (neg_nonpos.mpr ha.le)]
  · intro t _; rw [mem_snsRelaxedFeasible_iff]
    by_cases ht : t < a
    · exact ⟨fun i ↦ by fin_cases i <;> simp [v, ht], by simp [v, ht, Fin.sum_univ_three]; norm_num⟩
    · exact ⟨fun i ↦ by fin_cases i <;> simp [v, ht], by simp [v, ht, Fin.sum_univ_three]; norm_num⟩
  · intro t ht; refine hasDerivAt_pi.mpr fun i ↦ ?_
    rcases lt_or_gt_of_ne (ht.2 : t ≠ a) with hlt | hgt
    · fin_cases i
      · simpa [x, v, hlt] using hasDerivAt_id' t
      · simpa [x, v, hlt] using hasDerivAt_min_const_of_lt hlt
      · simpa [x, v, hlt] using hasDerivAt_max_sub_zero_of_lt hlt
    · have hnot : ¬ t < a := not_lt.mpr hgt.le
      fin_cases i
      · simpa [x, v, hnot] using hasDerivAt_id' t
      · simpa [x, v, hnot] using hasDerivAt_min_const_of_gt hgt
      · simpa [x, v, hnot] using hasDerivAt_max_sub_zero_of_gt hgt

private lemma switchingPath1_spec {a : ℝ} (ha : 0 < a) :
    let x : ℝ → Fin 3 → ℝ := fun t ↦ ![min t a, max (t - a) 0, 0]
    let v : ℝ → Fin 3 → ℝ := fun t ↦ if t < a then ![(1 : ℝ), 0, 0] else ![0, 1, 0]
    ContinuousOn x (Set.Icc 0 1) ∧ x 0 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {a}, v t ∈ snsRelaxedFeasible (Fin 3) 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {a}, HasDerivAt x (v t) t) := by
  intro x v
  refine ⟨(continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_id.min continuous_const
    · exact (continuous_id.sub continuous_const).max continuous_const
    · exact continuous_const).continuousOn, ?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [x, min_eq_left ha.le]
    · simp [x, max_eq_right (neg_nonpos.mpr ha.le)]
    · simp [x]
  · intro t _; rw [mem_snsRelaxedFeasible_iff]
    by_cases ht : t < a
    · exact ⟨fun i ↦ by fin_cases i <;> simp [v, ht], by simp [v, ht, Fin.sum_univ_three]⟩
    · exact ⟨fun i ↦ by fin_cases i <;> simp [v, ht], by simp [v, ht, Fin.sum_univ_three]⟩
  · intro t ht; refine hasDerivAt_pi.mpr fun i ↦ ?_
    rcases lt_or_gt_of_ne (ht.2 : t ≠ a) with hlt | hgt
    · fin_cases i
      · simpa [x, v, hlt] using hasDerivAt_min_const_of_lt hlt
      · simpa [x, v, hlt] using hasDerivAt_max_sub_zero_of_lt hlt
      · simpa [x, v, hlt] using hasDerivAt_const t (0 : ℝ)
    · have hnot : ¬ t < a := not_lt.mpr hgt.le
      fin_cases i
      · simpa [x, v, hnot] using hasDerivAt_min_const_of_gt hgt
      · simpa [x, v, hnot] using hasDerivAt_max_sub_zero_of_gt hgt
      · simpa [x, v, hnot] using hasDerivAt_const t (0 : ℝ)

private lemma sum_fin3_le_two_top {g : Fin 3 → ℝ} (h0 : 0 ≤ g 0) (h1 : 0 ≤ g 1) (h2 : 0 ≤ g 2)
    {O : Finset (Fin 3)} (hcard : O.card ≤ 2) :
    (g 2 ≤ g 0 ∧ g 2 ≤ g 1 → ∑ s ∈ O, g s ≤ g 0 + g 1) ∧
      (g 1 ≤ g 0 ∧ g 1 ≤ g 2 → ∑ s ∈ O, g s ≤ g 0 + g 2) := by
  have hsum : ∑ s ∈ O, g s =
      (if (0 : Fin 3) ∈ O then g 0 else 0) + (if (1 : Fin 3) ∈ O then g 1 else 0) +
        (if (2 : Fin 3) ∈ O then g 2 else 0) := by
    have h1 : ∑ s ∈ O, g s = ∑ s : Fin 3, if s ∈ O then g s else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext s; simp
    rw [h1, Fin.sum_univ_three]
  have hcard_eq : O.card =
      (if (0 : Fin 3) ∈ O then 1 else 0) + (if (1 : Fin 3) ∈ O then 1 else 0) +
        (if (2 : Fin 3) ∈ O then 1 else 0) := by
    have h2 : O.card = ∑ s : Fin 3, if s ∈ O then 1 else 0 := by simp
    rw [h2, Fin.sum_univ_three]
  rw [hsum]
  rw [hcard_eq] at hcard
  constructor
  · rintro ⟨h20, h21⟩; split_ifs at hcard ⊢ <;> linarith
  · rintro ⟨h10, h12⟩; split_ifs at hcard ⊢ <;> linarith

private lemma multilinearPartialDeriv_fin3_zero (f : Finset (Fin 3) → ℝ) (x : Fin 3 → ℝ) :
    Optimization.multilinearPartialDeriv f 0 x =
      (f {0} - f ∅) * (1 - x 1) * (1 - x 2) + (f {0, 1} - f {1}) * x 1 * (1 - x 2) +
      (f {0, 2} - f {2}) * (1 - x 1) * x 2 + (f {0, 1, 2} - f {1, 2}) * x 1 * x 2 := by
  rw [Optimization.multilinearPartialDeriv_def,
    show (Finset.univ : Finset (Finset (Fin 3))).filter (fun T ↦ (0 : Fin 3) ∉ T) =
      {∅, {1}, {2}, {1, 2}} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    Finset.sum_insert (by decide : (∅ : Finset (Fin 3)) ∉ _),
    Finset.sum_insert (by decide : ({1} : Finset (Fin 3)) ∉ _),
    Finset.sum_insert (by decide : ({2} : Finset (Fin 3)) ∉ _), Finset.sum_singleton]
  simp only [show ({1, 2} : Finset (Fin 3)) \ ∅ = {1, 2} by decide,
    show ({1, 2} : Finset (Fin 3)) \ {1} = {2} by decide,
    show ({1, 2} : Finset (Fin 3)) \ {2} = {1} by decide,
    show ({1, 2} : Finset (Fin 3)) \ {1, 2} = ∅ by decide,
    show insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} by decide,
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  ring

private lemma multilinearPartialDeriv_fin3_one (f : Finset (Fin 3) → ℝ) (x : Fin 3 → ℝ) :
    Optimization.multilinearPartialDeriv f 1 x =
      (f {1} - f ∅) * (1 - x 0) * (1 - x 2) + (f {0, 1} - f {0}) * x 0 * (1 - x 2) +
      (f {1, 2} - f {2}) * (1 - x 0) * x 2 + (f {0, 1, 2} - f {0, 2}) * x 0 * x 2 := by
  rw [Optimization.multilinearPartialDeriv_def,
    show (Finset.univ : Finset (Finset (Fin 3))).filter (fun T ↦ (1 : Fin 3) ∉ T) =
      {∅, {0}, {2}, {0, 2}} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    Finset.sum_insert (by decide : (∅ : Finset (Fin 3)) ∉ _),
    Finset.sum_insert (by decide : ({0} : Finset (Fin 3)) ∉ _),
    Finset.sum_insert (by decide : ({2} : Finset (Fin 3)) ∉ _), Finset.sum_singleton]
  simp only [show ({0, 2} : Finset (Fin 3)) \ ∅ = {0, 2} by decide,
    show ({0, 2} : Finset (Fin 3)) \ {0} = {2} by decide,
    show ({0, 2} : Finset (Fin 3)) \ {2} = {0} by decide,
    show ({0, 2} : Finset (Fin 3)) \ {0, 2} = ∅ by decide,
    show insert (1 : Fin 3) (∅ : Finset (Fin 3)) = {1} by decide,
    show insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} by decide,
    show insert (1 : Fin 3) ({0, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
  ring

private lemma multilinearPartialDeriv_fin3_two (f : Finset (Fin 3) → ℝ) (x : Fin 3 → ℝ) :
    Optimization.multilinearPartialDeriv f 2 x =
      (f {2} - f ∅) * (1 - x 0) * (1 - x 1) + (f {0, 2} - f {0}) * x 0 * (1 - x 1) +
      (f {1, 2} - f {1}) * (1 - x 0) * x 1 + (f {0, 1, 2} - f {0, 1}) * x 0 * x 1 := by
  rw [Optimization.multilinearPartialDeriv_def,
    show (Finset.univ : Finset (Finset (Fin 3))).filter (fun T ↦ (2 : Fin 3) ∉ T) =
      {∅, {0}, {1}, {0, 1}} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
    Finset.sum_insert (by decide : (∅ : Finset (Fin 3)) ∉ _),
    Finset.sum_insert (by decide : ({0} : Finset (Fin 3)) ∉ _),
    Finset.sum_insert (by decide : ({1} : Finset (Fin 3)) ∉ _), Finset.sum_singleton]
  simp only [show ({0, 1} : Finset (Fin 3)) \ ∅ = {0, 1} by decide,
    show ({0, 1} : Finset (Fin 3)) \ {0} = {1} by decide,
    show ({0, 1} : Finset (Fin 3)) \ {1} = {0} by decide,
    show ({0, 1} : Finset (Fin 3)) \ {0, 1} = ∅ by decide,
    show insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} by decide,
    show insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} by decide,
    show insert (2 : Fin 3) ({1} : Finset (Fin 3)) = {1, 2} by decide,
    show insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  ring

private lemma rank_diagonal_fin3 {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Matrix.diagonal ![a, b, 0] : Matrix (Fin 3) (Fin 3) ℝ).rank = 2 ∧
      (Matrix.diagonal ![0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).rank = 1 ∧
      (Matrix.diagonal ![a, b, c] : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by
  have hcard : ∀ w : Fin 3 → ℝ,
      (Matrix.diagonal w).rank = (Finset.univ.filter fun i : Fin 3 ↦ w i ≠ 0).card := fun w ↦ by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcard, show (Finset.univ.filter fun i : Fin 3 ↦ (![a, b, 0] : Fin 3 → ℝ) i ≠ 0) =
      {0, 1} by ext i; fin_cases i <;> simp [ha, hb]]; decide
  · rw [hcard, show (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, c] : Fin 3 → ℝ) i ≠ 0) =
      {2} by ext i; fin_cases i <;> simp [hc]]; decide
  · rw [hcard, show (Finset.univ.filter fun i : Fin 3 ↦ (![a, b, c] : Fin 3 → ℝ) i ≠ 0) =
      Finset.univ by ext i; fin_cases i <;> simp [ha, hb, hc]]; decide

private lemma rankSwitch_atoms :
    let fTilde : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ ![z 1 - z 0, z 0 - z 1, 0]
    let c : Fin 3 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    sensorGramianAtom fTilde c 0 2 0 = Matrix.diagonal ![(1 : ℝ), 1, 0] ∧
      sensorGramianAtom fTilde c 0 2 1 = Matrix.diagonal ![(1 : ℝ), 1, 0] ∧
      sensorGramianAtom fTilde c 0 2 2 = Matrix.diagonal ![(0 : ℝ), 0, 2] := by
  intro fTilde c
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hfTilde : fTilde = fun z ↦ (A - 1) *ᵥ z := by
    ext z i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    fin_cases i <;> simp [fTilde, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hPhi1 : varStateTransition fTilde 0 1 = A := by
    rw [hfTilde, varStateTransition_of_lti]; simp
  have hmul : ∀ j : Fin 3,
      sensorGramianAtom fTilde c 0 2 j =
        Matrix.vecMulVec (c j) (c j) + Aᵀ * Matrix.vecMulVec (c j) (c j) * A := fun j ↦ by
    rw [sensorGramianAtom_def, Finset.sum_range_succ, Finset.sum_range_one,
      varStateTransition_zero, hPhi1]
    simp
  have hconj : ∀ (j p q : Fin 3),
      (Aᵀ * Matrix.vecMulVec (c j) (c j) * A) p q =
        ∑ k : Fin 3, (∑ l : Fin 3, A l p * (c j l * c j k)) * A k q := fun j p q ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_apply]; congr 1
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul 0]; ext i j; rw [Matrix.add_apply, hconj]
    fin_cases i <;> fin_cases j <;> simp [A, c, Fin.sum_univ_three]
  · rw [hmul 1]; ext i j; rw [Matrix.add_apply, hconj]
    fin_cases i <;> fin_cases j <;> simp [A, c, Fin.sum_univ_three]
  · rw [hmul 2]; ext i j; rw [Matrix.add_apply, hconj]
    (fin_cases i <;> fin_cases j <;> simp [A, c, Fin.sum_univ_three]); norm_num

/-- **Non-degenerate switching continuous-greedy witness for `varObsRankFn` (`r = 2`)**:
instantiates `continuous_greedy_varObsRankFn_approx` on a non-modular 3-sensor rank instance
with a genuine greedy argmax switch from `{0, 1}` to `{0, 2}` at `t = 1 / 2` and fractional
endpoint `x 1 = ![1, 1 / 2, 1 / 2]`. -/
theorem continuous_greedy_varObsRankFn_switching_witness :
    let fTilde : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ ![z 1 - z 0, z 0 - z 1, 0]
    let c : Fin 3 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    let x : ℝ → Fin 3 → ℝ := fun t ↦ ![t, min t (1 / 2 : ℝ), max (t - (1 / 2 : ℝ)) 0]
    let v : ℝ → Fin 3 → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then ![(1 : ℝ), 1, 0] else ![1, 0, 1]
    ContinuousOn x (Set.Icc (0 : ℝ) 1) ∧
      x 0 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, v t ∈ snsRelaxedFeasible (Fin 3) 2) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, HasDerivAt x (v t) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, ∀ O ∈ snsFeasible Finset.univ 2,
        ∑ s ∈ O, Optimization.multilinearPartialDeriv (varObsRankFn fTilde c 0 2) s (x t) ≤
          ∑ s : Fin 3,
            v t s * Optimization.multilinearPartialDeriv (varObsRankFn fTilde c 0 2) s (x t)) ∧
      (∃ t₁ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)},
        v t₁ ≠ v t₂) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRankFn fTilde c 0 2) Finset.univ 2 ≤
        Optimization.multilinearExtension (varObsRankFn fTilde c 0 2) (x 1) ∧
      x 1 ∈ snsRelaxedFeasible (Fin 3) 2 ∧
      cardPipageRound (varObsRankFn fTilde c 0 2) 2 (x 1) ∈ snsFeasible Finset.univ 2 ∧
      Optimization.multilinearExtension (varObsRankFn fTilde c 0 2) (x 1) ≤
        varObsRankFn fTilde c 0 2
          (cardPipageRound (varObsRankFn fTilde c 0 2) 2 (x 1)) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRankFn fTilde c 0 2) Finset.univ 2 ≤
        varObsRankFn fTilde c 0 2
          (cardPipageRound (varObsRankFn fTilde c 0 2) 2 (x 1)) ∧
      x 1 = ![(1 : ℝ), 1 / 2, 1 / 2] := by
  intro fTilde c x v
  let f := varObsRankFn fTilde c 0 2
  obtain ⟨ha0, ha1, ha2⟩ := rankSwitch_atoms
  have h112 := rank_diagonal_fin3 (a := (1 : ℝ)) (b := 1) (c := 2) one_ne_zero one_ne_zero
    (by norm_num)
  have h222 := rank_diagonal_fin3 (a := (2 : ℝ)) (b := 2) (c := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have hf_empty : f ∅ = 0 := varObsRankFn_empty fTilde c 0 2
  have hf0 : f {0} = 2 := by
    dsimp only [f]; rw [varObsRankFn_apply, paramVarObsGramian_singleton, ha0, h112.1]; norm_num
  have hf1 : f {1} = 2 := by
    dsimp only [f]; rw [varObsRankFn_apply, paramVarObsGramian_singleton, ha1, h112.1]; norm_num
  have hf2 : f {2} = 1 := by
    dsimp only [f]; rw [varObsRankFn_apply, paramVarObsGramian_singleton, ha2, h112.2.1]; norm_num
  have hf01 : f {0, 1} = 2 := by
    dsimp only [f]
    rw [varObsRankFn_apply, (show paramVarObsGramian fTilde c 0 2 {0, 1} =
      Matrix.diagonal ![(2 : ℝ), 2, 0] by
      rw [paramVarObsGramian_def, Finset.sum_pair (by decide), ha0, ha1]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num), h222.1]; norm_num
  have hf02 : f {0, 2} = 3 := by
    dsimp only [f]
    rw [varObsRankFn_apply, (show paramVarObsGramian fTilde c 0 2 {0, 2} =
      Matrix.diagonal ![(1 : ℝ), 1, 2] by
      rw [paramVarObsGramian_def, Finset.sum_pair (by decide), ha0, ha2]
      ext i j; fin_cases i <;> fin_cases j <;> simp), h112.2.2]; norm_num
  have hf12 : f {1, 2} = 3 := by
    have hEq : paramVarObsGramian fTilde c 0 2 {1, 2} = paramVarObsGramian fTilde c 0 2 {0, 2} := by
      rw [paramVarObsGramian_def, paramVarObsGramian_def, Finset.sum_pair (by decide),
        Finset.sum_pair (by decide), ha0, ha1]
    dsimp only [f]; rw [varObsRankFn_apply, hEq, ← varObsRankFn_apply]; exact hf02
  have hf012 : f {0, 1, 2} = 3 := by
    dsimp only [f]
    rw [varObsRankFn_apply, (show paramVarObsGramian fTilde c 0 2 {0, 1, 2} =
      Matrix.diagonal ![(2 : ℝ), 2, 2] by
      rw [paramVarObsGramian_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        ha0, ha1, ha2]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num), h222.2.2]; norm_num
  have hpd0 : ∀ y : Fin 3 → ℝ, Optimization.multilinearPartialDeriv f 0 y = 2 * (1 - y 1) := by
    intro y; rw [multilinearPartialDeriv_fin3_zero, hf_empty, hf0, hf1, hf2, hf01, hf02, hf12,
      hf012]; ring
  have hpd1 : ∀ y : Fin 3 → ℝ, Optimization.multilinearPartialDeriv f 1 y = 2 * (1 - y 0) := by
    intro y; rw [multilinearPartialDeriv_fin3_one, hf_empty, hf0, hf1, hf2, hf01, hf02, hf12,
      hf012]; ring
  have hpd2 : ∀ y : Fin 3 → ℝ, Optimization.multilinearPartialDeriv f 2 y = 1 := by
    intro y; rw [multilinearPartialDeriv_fin3_two, hf_empty, hf0, hf1, hf2, hf01, hf02, hf12,
      hf012]; ring
  obtain ⟨hx_cont, hx0, hv_feas, hx_deriv⟩ := switchingPath2_spec (a := (1 / 2 : ℝ)) (by norm_num)
  have hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)},
      ∀ O ∈ snsFeasible (Finset.univ : Finset (Fin 3)) 2,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s : Fin 3, v t s * Optimization.multilinearPartialDeriv f s (x t) := by
    intro t ht O hO
    have ht1 : t < 1 := ht.1.2
    have hOcard : O.card ≤ 2 := ((mem_snsFeasible_iff O Finset.univ 2).mp hO).2
    have hg0 : Optimization.multilinearPartialDeriv f 0 (x t) = 2 * (1 - min t (1 / 2 : ℝ)) := by
      simpa [x] using hpd0 (x t)
    have hg1 : Optimization.multilinearPartialDeriv f 1 (x t) = 2 * (1 - t) := by
      simpa [x] using hpd1 (x t)
    have hg2 : Optimization.multilinearPartialDeriv f 2 (x t) = 1 := hpd2 (x t)
    have hnn0 : 0 ≤ Optimization.multilinearPartialDeriv f 0 (x t) := by
      rw [hg0]; have : min t (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right t (1 / 2); linarith
    have hnn1 : 0 ≤ Optimization.multilinearPartialDeriv f 1 (x t) := by rw [hg1]; linarith
    have hnn2 : 0 ≤ Optimization.multilinearPartialDeriv f 2 (x t) := by rw [hg2]; norm_num
    have htop := sum_fin3_le_two_top (g := fun s ↦ Optimization.multilinearPartialDeriv f s (x t))
      hnn0 hnn1 hnn2 hOcard
    rw [Fin.sum_univ_three]
    rcases lt_or_gt_of_ne (ht.2 : t ≠ 1 / 2) with hlt | hgt
    · have hv_eq : v t = ![(1 : ℝ), 1, 0] := by
        dsimp only [v]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      simp only [hv_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero]
      exact htop.1 ⟨by rw [hg0, hg2, min_eq_left hlt.le]; linarith, by rw [hg1, hg2]; linarith⟩
    · have hv_eq : v t = ![(1 : ℝ), 0, 1] := by
        dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)
      simp only [hv_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero]
      exact htop.2 ⟨by rw [hg0, hg1, min_eq_right hgt.le]; linarith, by rw [hg1, hg2]; linarith⟩
  have hv_switch : ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)},
      ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, v t₁ ≠ v t₂ := by
    refine ⟨1 / 4, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
      3 / 4, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    intro h
    have h1 := congrFun h 1
    norm_num [v] at h1
  have hmain := continuous_greedy_varObsRankFn_approx fTilde c 0 2 2
    (Set.finite_singleton (1 / 2 : ℝ)) hx_cont hx0 hv_feas hx_deriv hgreedy
  have hx1 : x 1 = ![(1 : ℝ), 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [x] <;> norm_num
  exact ⟨hx_cont, hx0, hv_feas, hx_deriv, hgreedy, hv_switch,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, hx1⟩

private lemma logDetSwitch_atoms :
    let fTilde : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    let c : Fin 3 → Fin 2 → ℝ := ![ ![2, 0], ![2, 0], ![0, 3 / 2] ]
    sensorGramianAtom fTilde c 0 1 0 = Matrix.diagonal ![(4 : ℝ), 0] ∧
      sensorGramianAtom fTilde c 0 1 1 = Matrix.diagonal ![(4 : ℝ), 0] ∧
      sensorGramianAtom fTilde c 0 1 2 = Matrix.diagonal ![(0 : ℝ), 9 / 4] := by
  intro fTilde c
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [sensorGramianAtom_def, Finset.sum_range_one, varStateTransition_zero]
     ext i j; (fin_cases i <;> fin_cases j <;> simp [c]); norm_num)

/-- **Non-degenerate switching continuous-greedy witness for `varObsRegLogDetFn` (`r = 2`)**:
instantiates `continuous_greedy_varObsRegLogDetFn_approx` on a non-modular 3-sensor regularized
log-det instance (`A₀ = I₂`) with an irrational switching time
`tStar = Real.log (20 / 13) / Real.log (25 / 9) ∈ (0, 1)` and genuinely fractional endpoint
`x 1 = ![1, tStar, 1 - tStar]`. -/
theorem continuous_greedy_varObsRegLogDetFn_switching_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let fTilde : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    let c : Fin 3 → Fin 2 → ℝ := ![ ![2, 0], ![2, 0], ![0, 3 / 2] ]
    let tStar : ℝ := Real.log (20 / 13) / Real.log (25 / 9)
    let x : ℝ → Fin 3 → ℝ := fun t ↦ ![t, min t tStar, max (t - tStar) 0]
    let v : ℝ → Fin 3 → ℝ := fun t ↦ if t < tStar then ![(1 : ℝ), 1, 0] else ![1, 0, 1]
    ContinuousOn x (Set.Icc (0 : ℝ) 1) ∧
      x 0 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {tStar}, v t ∈ snsRelaxedFeasible (Fin 3) 2) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {tStar}, HasDerivAt x (v t) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {tStar}, ∀ O ∈ snsFeasible Finset.univ 2,
        ∑ s ∈ O,
          Optimization.multilinearPartialDeriv (varObsRegLogDetFn A₀ fTilde c 0 1) s (x t) ≤
          ∑ s : Fin 3,
            v t s *
              Optimization.multilinearPartialDeriv (varObsRegLogDetFn A₀ fTilde c 0 1) s (x t)) ∧
      (∃ t₁ ∈ Set.Ioo (0 : ℝ) 1 \ {tStar}, ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1 \ {tStar}, v t₁ ≠ v t₂) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRegLogDetFn A₀ fTilde c 0 1) Finset.univ 2 ≤
        Optimization.multilinearExtension (varObsRegLogDetFn A₀ fTilde c 0 1) (x 1) ∧
      x 1 ∈ snsRelaxedFeasible (Fin 3) 2 ∧
      cardPipageRound (varObsRegLogDetFn A₀ fTilde c 0 1) 2 (x 1) ∈ snsFeasible Finset.univ 2 ∧
      Optimization.multilinearExtension (varObsRegLogDetFn A₀ fTilde c 0 1) (x 1) ≤
        varObsRegLogDetFn A₀ fTilde c 0 1
          (cardPipageRound (varObsRegLogDetFn A₀ fTilde c 0 1) 2 (x 1)) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRegLogDetFn A₀ fTilde c 0 1) Finset.univ 2 ≤
        varObsRegLogDetFn A₀ fTilde c 0 1
          (cardPipageRound (varObsRegLogDetFn A₀ fTilde c 0 1) 2 (x 1)) ∧
      0 < x 1 1 ∧ x 1 1 < 1 ∧ 0 < x 1 2 ∧ x 1 2 < 1 := by
  intro A₀ fTilde c tStar x v
  let f := varObsRegLogDetFn A₀ fTilde c 0 1
  obtain ⟨ha0, ha1, ha2⟩ := logDetSwitch_atoms
  have hdet_diag : ∀ a b : ℝ,
      (A₀ + Matrix.diagonal ![a, b]).det = (1 + a) * (1 + b) := fun a b ↦ by
    have hM : A₀ + Matrix.diagonal ![a, b] = Matrix.diagonal ![1 + a, 1 + b] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hf_val : ∀ S : Finset (Fin 3), ∀ a b : ℝ,
      paramVarObsGramian fTilde c 0 1 S = Matrix.diagonal ![a, b] →
      f S = Real.log ((1 + a) * (1 + b)) := fun S a b hS ↦ by
    dsimp only [f]
    rw [varObsRegLogDetFn_apply, hS, hdet_diag, Matrix.det_one, Real.log_one, sub_zero]
  have hf_empty : f ∅ = 0 := varObsRegLogDetFn_empty A₀ fTilde c 0 1
  have hf0 : f {0} = Real.log 5 := by
    rw [hf_val {0} 4 0 (by rw [paramVarObsGramian_singleton, ha0])]; norm_num
  have hf1 : f {1} = Real.log 5 := by
    rw [hf_val {1} 4 0 (by rw [paramVarObsGramian_singleton, ha1])]; norm_num
  have hf2 : f {2} = Real.log (13 / 4) := by
    rw [hf_val {2} 0 (9 / 4) (by rw [paramVarObsGramian_singleton, ha2])]; norm_num
  have hf01 : f {0, 1} = Real.log 9 := by
    rw [hf_val {0, 1} 8 0 (by
      rw [paramVarObsGramian_def, Finset.sum_pair (by decide), ha0, ha1]
      ext i j; (fin_cases i <;> fin_cases j <;> simp); norm_num)]; norm_num
  have hf02 : f {0, 2} = Real.log (65 / 4) := by
    rw [hf_val {0, 2} 4 (9 / 4) (by
      rw [paramVarObsGramian_def, Finset.sum_pair (by decide), ha0, ha2]
      ext i j; fin_cases i <;> fin_cases j <;> simp)]; norm_num
  have hf12 : f {1, 2} = Real.log (65 / 4) := by
    have hEq : paramVarObsGramian fTilde c 0 1 {1, 2} = paramVarObsGramian fTilde c 0 1 {0, 2} := by
      rw [paramVarObsGramian_def, paramVarObsGramian_def, Finset.sum_pair (by decide),
        Finset.sum_pair (by decide), ha0, ha1]
    dsimp only [f]; rw [varObsRegLogDetFn_apply, hEq, ← varObsRegLogDetFn_apply]; exact hf02
  have hf012 : f {0, 1, 2} = Real.log (117 / 4) := by
    rw [hf_val {0, 1, 2} 8 (9 / 4) (by
      rw [paramVarObsGramian_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        ha0, ha1, ha2]
      ext i j; (fin_cases i <;> fin_cases j <;> simp); norm_num)]; norm_num
  have hlog65 : Real.log (65 / 4 : ℝ) = Real.log 5 + Real.log (13 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog117 : Real.log (117 / 4 : ℝ) = Real.log 9 + Real.log (13 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog25_9 : Real.log (25 / 9 : ℝ) = 2 * Real.log 5 - Real.log 9 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]; ring
  have hlog20_13 : Real.log (20 / 13 : ℝ) = Real.log 5 - Real.log (13 / 4) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlog25_9_pos : 0 < Real.log (25 / 9 : ℝ) := Real.log_pos (by norm_num)
  have hlog20_13_pos : 0 < Real.log (20 / 13 : ℝ) := Real.log_pos (by norm_num)
  have htStar_pos : 0 < tStar := div_pos hlog20_13_pos hlog25_9_pos
  have htStar_lt_one : tStar < 1 :=
    (div_lt_one hlog25_9_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hlog13_4_pos : 0 < Real.log (13 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hlog9_5_pos : 0 < Real.log 9 - Real.log 5 := by
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) < 9)]
  have htStar_eq : Real.log 5 - tStar * Real.log (25 / 9) = Real.log (13 / 4) := by
    rw [div_mul_cancel₀ _ hlog25_9_pos.ne', hlog20_13]; ring
  have hpd0 : ∀ y : Fin 3 → ℝ,
      Optimization.multilinearPartialDeriv f 0 y = Real.log 5 - y 1 * Real.log (25 / 9) := by
    intro y
    rw [multilinearPartialDeriv_fin3_zero, hf_empty, hf0, hf1, hf2, hf01, hf02, hf12, hf012,
      hlog65, hlog117, hlog25_9]; ring
  have hpd1 : ∀ y : Fin 3 → ℝ,
      Optimization.multilinearPartialDeriv f 1 y = Real.log 5 - y 0 * Real.log (25 / 9) := by
    intro y
    rw [multilinearPartialDeriv_fin3_one, hf_empty, hf0, hf1, hf2, hf01, hf02, hf12, hf012,
      hlog65, hlog117, hlog25_9]; ring
  have hpd2 : ∀ y : Fin 3 → ℝ,
      Optimization.multilinearPartialDeriv f 2 y = Real.log (13 / 4) := by
    intro y
    rw [multilinearPartialDeriv_fin3_two, hf_empty, hf0, hf1, hf2, hf01, hf02, hf12, hf012,
      hlog65, hlog117]; ring
  obtain ⟨hx_cont, hx0, hv_feas, hx_deriv⟩ := switchingPath2_spec htStar_pos
  have hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {tStar},
      ∀ O ∈ snsFeasible (Finset.univ : Finset (Fin 3)) 2,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s : Fin 3, v t s * Optimization.multilinearPartialDeriv f s (x t) := by
    intro t ht O hO
    have ht1 : t < 1 := ht.1.2
    have hOcard : O.card ≤ 2 := ((mem_snsFeasible_iff O Finset.univ 2).mp hO).2
    have hg0 : Optimization.multilinearPartialDeriv f 0 (x t) =
        Real.log 5 - min t tStar * Real.log (25 / 9) := by simpa [x] using hpd0 (x t)
    have hg1 : Optimization.multilinearPartialDeriv f 1 (x t) =
        Real.log 5 - t * Real.log (25 / 9) := by simpa [x] using hpd1 (x t)
    have hg2 : Optimization.multilinearPartialDeriv f 2 (x t) = Real.log (13 / 4) := hpd2 (x t)
    have hnn0 : 0 ≤ Optimization.multilinearPartialDeriv f 0 (x t) := by
      rw [hg0]; have : min t tStar ≤ tStar := min_le_right t tStar; nlinarith
    have hnn1 : 0 ≤ Optimization.multilinearPartialDeriv f 1 (x t) := by
      rw [hg1]
      have hle : t * Real.log (25 / 9) ≤ 1 * Real.log (25 / 9) :=
        mul_le_mul_of_nonneg_right ht1.le hlog25_9_pos.le
      linarith
    have hnn2 : 0 ≤ Optimization.multilinearPartialDeriv f 2 (x t) := by
      rw [hg2]; exact hlog13_4_pos.le
    have htop := sum_fin3_le_two_top (g := fun s ↦ Optimization.multilinearPartialDeriv f s (x t))
      hnn0 hnn1 hnn2 hOcard
    rw [Fin.sum_univ_three]
    rcases lt_or_gt_of_ne (ht.2 : t ≠ tStar) with hlt | hgt
    · have hv_eq : v t = ![(1 : ℝ), 1, 0] := by
        dsimp only [v]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      simp only [hv_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero]
      exact htop.1 ⟨by rw [hg0, hg2, min_eq_left hlt.le]; nlinarith, by rw [hg1, hg2]; nlinarith⟩
    · have hv_eq : v t = ![(1 : ℝ), 0, 1] := by
        dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)
      simp only [hv_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero]
      exact htop.2 ⟨by rw [hg0, hg1, min_eq_right hgt.le]; nlinarith, by rw [hg1, hg2]; nlinarith⟩
  have hv_switch : ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1 \ {tStar},
      ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1 \ {tStar}, v t₁ ≠ v t₂ := by
    have hlt1 : tStar / 2 < tStar := by linarith
    have hgt2 : tStar < (tStar + 1) / 2 := by linarith
    refine ⟨tStar / 2, ⟨⟨by linarith, by linarith⟩, by simp [hlt1.ne]⟩,
      (tStar + 1) / 2, ⟨⟨by linarith, by linarith⟩, by simp [hgt2.ne']⟩, ?_⟩
    intro h
    have h1 := congrFun h 1
    simp [v, hlt1, not_lt.mpr hgt2.le] at h1
  have hmain := continuous_greedy_varObsRegLogDetFn_approx (Matrix.PosDef.one : A₀.PosDef)
    fTilde c 0 1 2 (Set.finite_singleton tStar) hx_cont hx0 hv_feas hx_deriv hgreedy
  have hx1_1 : x 1 1 = tStar := by simp [x, min_eq_right htStar_lt_one.le]
  have hx1_2 : x 1 2 = 1 - tStar := by simp [x, max_eq_left (sub_nonneg.mpr htStar_lt_one.le)]
  exact ⟨hx_cont, hx0, hv_feas, hx_deriv, hgreedy, hv_switch,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2,
    by rw [hx1_1]; exact htStar_pos, by rw [hx1_1]; exact htStar_lt_one,
    by rw [hx1_2]; linarith, by rw [hx1_2]; linarith⟩

/-- **Non-degenerate switching continuous-greedy witness for `varObsTraceFn` (`r = 1`)**:
instantiates `continuous_greedy_varObsTraceFn_approx` on a tied-sensor 3-sensor trace instance
switching from sensor `0` to sensor `1` at `t = 1 / 2`, producing the fractional endpoint
`x 1 = ![1 / 2, 1 / 2, 0]`. -/
theorem continuous_greedy_varObsTraceFn_switching_witness :
    let fTilde : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    let c : Fin 3 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1], ![0, 0] ]
    let x : ℝ → Fin 3 → ℝ := fun t ↦ ![min t (1 / 2 : ℝ), max (t - (1 / 2 : ℝ)) 0, 0]
    let v : ℝ → Fin 3 → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then ![(1 : ℝ), 0, 0] else ![0, 1, 0]
    ContinuousOn x (Set.Icc (0 : ℝ) 1) ∧
      x 0 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, v t ∈ snsRelaxedFeasible (Fin 3) 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, HasDerivAt x (v t) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, ∀ O ∈ snsFeasible Finset.univ 1,
        ∑ s ∈ O, Optimization.multilinearPartialDeriv (varObsTraceFn fTilde c 0 1) s (x t) ≤
          ∑ s : Fin 3,
            v t s * Optimization.multilinearPartialDeriv (varObsTraceFn fTilde c 0 1) s (x t)) ∧
      (∃ t₁ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)},
        v t₁ ≠ v t₂) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsTraceFn fTilde c 0 1) Finset.univ 1 ≤
        Optimization.multilinearExtension (varObsTraceFn fTilde c 0 1) (x 1) ∧
      x 1 ∈ snsRelaxedFeasible (Fin 3) 1 ∧
      cardPipageRound (varObsTraceFn fTilde c 0 1) 1 (x 1) ∈ snsFeasible Finset.univ 1 ∧
      Optimization.multilinearExtension (varObsTraceFn fTilde c 0 1) (x 1) ≤
        varObsTraceFn fTilde c 0 1
          (cardPipageRound (varObsTraceFn fTilde c 0 1) 1 (x 1)) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsTraceFn fTilde c 0 1) Finset.univ 1 ≤
        varObsTraceFn fTilde c 0 1
          (cardPipageRound (varObsTraceFn fTilde c 0 1) 1 (x 1)) ∧
      x 1 = ![(1 / 2 : ℝ), 1 / 2, 0] := by
  intro fTilde c x v
  let f := varObsTraceFn fTilde c 0 1
  have hsingle : ∀ s : Fin 3, f {s} = (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) s := by
    intro s
    dsimp only [f]
    rw [varObsTraceFn_apply, paramVarObsGramian_singleton, sensorGramianAtom_def,
      Finset.sum_range_one, varStateTransition_zero]
    fin_cases s <;> simp [c, Matrix.trace, Fin.sum_univ_two]
  have hpd : ∀ s : Fin 3, ∀ y : Fin 3 → ℝ,
      Optimization.multilinearPartialDeriv f s y = (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) s := by
    intro s y
    rw [Optimization.multilinearPartialDeriv_eq_expectation]
    have hdiff : ∀ S : Finset (Fin 3), f (insert s S) - f (S.erase s) = f {s} := by
      intro S
      have hins : insert s S = insert s (S.erase s) := by simp
      simp only [f, varObsTraceFn_apply, paramVarObsGramian_def, trace_sum]
      rw [hins, Finset.sum_insert (Finset.notMem_erase s S), Finset.sum_singleton,
        add_sub_cancel_right]
    simp_rw [hdiff]
    rw [← Finset.sum_mul, Optimization.sum_bernoulliSetDist, one_mul, hsingle s]
  obtain ⟨hx_cont, hx0, hv_feas, hx_deriv⟩ := switchingPath1_spec (a := (1 / 2 : ℝ)) (by norm_num)
  have hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)},
      ∀ O ∈ snsFeasible (Finset.univ : Finset (Fin 3)) 1,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s : Fin 3, v t s * Optimization.multilinearPartialDeriv f s (x t) := by
    intro t _ O hO
    have hOcard : O.card ≤ 1 := ((mem_snsFeasible_iff O Finset.univ 1).mp hO).2
    simp_rw [hpd]
    have hrhs : (∑ s : Fin 3, v t s * (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) s) = 1 := by
      by_cases ht : t < (1 / 2 : ℝ)
      · have hv_eq : v t = ![(1 : ℝ), 0, 0] := by
          dsimp only [v]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
        rw [hv_eq, Fin.sum_univ_three]; simp
      · have hv_eq : v t = ![(0 : ℝ), 1, 0] := by
          dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht
        rw [hv_eq, Fin.sum_univ_three]; simp
    rw [hrhs]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hOcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton]; fin_cases s <;> norm_num
  have hv_switch : ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)},
      ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, v t₁ ≠ v t₂ := by
    refine ⟨1 / 4, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
      3 / 4, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    intro h
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hmain := continuous_greedy_varObsTraceFn_approx fTilde c 0 1 1
    (Set.finite_singleton (1 / 2 : ℝ)) hx_cont hx0 hv_feas hx_deriv hgreedy
  have hx1 : x 1 = ![(1 / 2 : ℝ), 1 / 2, 0] := by
    ext i; fin_cases i <;> simp [x] <;> norm_num
  exact ⟨hx_cont, hx0, hv_feas, hx_deriv, hgreedy, hv_switch,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, hx1⟩

/-- **Non-degenerate partition-matroid deterministic pipage rounding witness**: instantiates
`pipage_rounding_matroid_base_guarantee` on the `Fin 4` partition matroid
`U₁({0, 1}) ⊕ U₁({2, 3})` at the uniform fractional vector `x = (1 / 2, 1 / 2, 1 / 2, 1 / 2)` for
a non-modular `varObsRankFn` objective, producing a partition-matroid base distinct from the
infeasible pair `{0, 1}` with objective value at least `F(x)`. -/
theorem pipage_rounding_partition_matroid_witness :
    let M : Matroid (Fin 4) :=
      (Matroid.unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum
        (Matroid.unifOn ({2, 3} : Set (Fin 4)) 1)
        (Set.disjoint_left.mpr fun a ha hb ↦ by
          fin_cases a <;> simp at ha hb)
    let f : Finset (Fin 4) → ℝ :=
      varObsRankFn (fun _ : Fin 2 → ℝ ↦ 0) ![ ![1, 0], ![1, 0], ![0, 1], ![0, 1] ] 0 1
    let x : Fin 4 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    x ∈ basePolyhedron (fun S : Finset (Fin 4) ↦ (M.finsetRk S : ℝ)) ∧
      M.IsBase (matroidPipageRound f M x : Set (Fin 4)) ∧
      matroidPipageRound f M x ≠ ({0, 1} : Finset (Fin 4)) ∧
      Optimization.multilinearExtension f x ≤ f (matroidPipageRound f M x) := by
  intro M f x
  have hE1 : (1 : ℕ) ≤ ({(0 : Fin 4), 1} : Set (Fin 4)).encard := by
    rw [Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)]; norm_num
  have hE2 : (1 : ℕ) ≤ ({(2 : Fin 4), 3} : Set (Fin 4)).encard := by
    rw [Set.encard_pair (by decide : (2 : Fin 4) ≠ 3)]; norm_num
  have hB_pair : ∀ (a b : Fin 4), a ∈ ({0, 1} : Set (Fin 4)) → b ∈ ({2, 3} : Set (Fin 4)) →
      M.IsBase ({a, b} : Set (Fin 4)) := by
    intro a b ha hb
    rw [Matroid.disjointSum_isBase_iff]
    refine ⟨(Matroid.unifOn_isBase_iff_of_le hE1).mpr ?_,
      (Matroid.unifOn_isBase_iff_of_le hE2).mpr ?_, ?_⟩
    · change ({a, b} : Set (Fin 4)) ∩ {0, 1} ⊆ {0, 1} ∧
        (({a, b} : Set (Fin 4)) ∩ {0, 1}).encard = (1 : ℕ)
      have hint : ({a, b} : Set (Fin 4)) ∩ {0, 1} = {a} := by
        ext u; fin_cases a <;> fin_cases b <;> fin_cases u <;> simp at ha hb ⊢
      rw [hint]; exact ⟨Set.singleton_subset_iff.mpr ha, Set.encard_singleton a⟩
    · change ({a, b} : Set (Fin 4)) ∩ {2, 3} ⊆ {2, 3} ∧
        (({a, b} : Set (Fin 4)) ∩ {2, 3}).encard = (1 : ℕ)
      have hint : ({a, b} : Set (Fin 4)) ∩ {2, 3} = {b} := by
        ext u; fin_cases a <;> fin_cases b <;> fin_cases u <;> simp at ha hb ⊢
      rw [hint]; exact ⟨Set.singleton_subset_iff.mpr hb, Set.encard_singleton b⟩
    · intro u hu; fin_cases a <;> fin_cases b <;> fin_cases u <;> simp at ha hb hu ⊢
  have hInd_mem : ∀ B : Finset (Fin 4), M.IsBase (B : Set (Fin 4)) →
      Set.indicator (B : Set (Fin 4)) (1 : Fin 4 → ℝ) ∈
        basePolyhedron (fun S : Finset (Fin 4) ↦ (M.finsetRk S : ℝ)) := by
    intro B hB
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    have hsum : ∀ S : Finset (Fin 4),
        ∑ e ∈ S, Set.indicator (B : Set (Fin 4)) (1 : Fin 4 → ℝ) e = ((S ∩ B).card : ℝ) := by
      intro S
      have : ∑ e ∈ S, Set.indicator (B : Set (Fin 4)) (1 : Fin 4 → ℝ) e =
          ∑ e ∈ S, if e ∈ B then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by by_cases he : e ∈ B <;> simp [he]
      rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter]
    refine ⟨fun S ↦ ?_, ?_⟩
    · rw [hsum S]
      have hind : M.Indep ((S ∩ B : Finset (Fin 4)) : Set (Fin 4)) :=
        hB.indep.subset (by norm_cast; exact Finset.inter_subset_right)
      exact_mod_cast hind.card_le_finsetRk_of_subset Finset.inter_subset_left
    · rw [hsum Finset.univ, Finset.univ_inter]
      exact_mod_cast hB.card_eq_finsetRk_univ
  have hx_mem : x ∈ basePolyhedron (fun S : Finset (Fin 4) ↦ (M.finsetRk S : ℝ)) := by
    have hx_eq : x = (1 / 2 : ℝ) • Set.indicator (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) 1 +
        (1 / 2 : ℝ) • Set.indicator (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) 1 := by
      ext i; fin_cases i <;> simp [x]
    rw [hx_eq]
    exact convex_basePolyhedron _
      (hInd_mem {0, 2} (by simpa using hB_pair 0 2 (by simp) (by simp)))
      (hInd_mem {1, 3} (by simpa using hB_pair 1 3 (by simp) (by simp)))
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hbase, hval⟩ := pipage_rounding_matroid_base_guarantee M
    (isSubmodular_varObsRankFn (fun _ : Fin 2 → ℝ ↦ 0) ![ ![1, 0], ![1, 0], ![0, 1], ![0, 1] ] 0 1)
    hx_mem
  have hne : matroidPipageRound f M x ≠ ({0, 1} : Finset (Fin 4)) := by
    intro heq
    have h01 : M.IsBase (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by rwa [← heq]
    rw [Matroid.disjointSum_isBase_iff] at h01
    have hcard : (({0, 1} : Set (Fin 4)) ∩ {0, 1}).encard = (1 : ℕ) := by
      simpa using ((Matroid.unifOn_isBase_iff_of_le hE1).mp h01.1).2
    rw [Set.inter_self, Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)] at hcard
    norm_num at hcard
  exact ⟨hx_mem, hbase, hne, hval⟩

end SwitchingAndMatroidWitnesses

end Papers.arxiv_2408_03833
