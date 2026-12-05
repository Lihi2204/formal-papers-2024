module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11319.PeriodicDynamics

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real-Root Branches for the Eventually-All-One Periodic Dichotomy

This module formalizes the tail third-order recurrence, projective ratio convergence and
accumulation-point helpers, and the non-negative discriminant (`D = 0` and `D > 0`) branches of
the eventually-all-one case (`∀ n ≥ m, u n = 1`) in Theorem 6.5 of Miska,
Sobolewski, and Ulas (`arXiv:2412.11319v2`).

## Main declarations

* `metaFib_all_one_rec`: third-order linear recurrence `f(t + k + 3) = a f(t + k + 1) + b f(t + k)`
  starting at `t = periodPreperiod u m = m - 3` whenever `u n = 1` for all `n ≥ m`.
* `projRatioSeq_eq_of_mul_real`: invariance of `projRatioSeq` under common nonzero real scaling.
* `periodic_one_of_geometric`: period-`1` tail projective ratios for geometric sequences.
* `single_accPt_of_tendsto_tail`: single accumulation point and Kepler-set cardinality bound `≤ 1`
  from convergence of the tail projective ratios.
* `tendsto_tail_of_scaled`: convergence of `projRatioSeq f (t + k)` from scaled numerator and
  denominator limits.
* `rec3_unique`: uniqueness of real solutions to `g(k + 3) = a g(k + 1) + b g(k)`.
* `periodic_all_one_double_root`: `D = 0` (double real root) branch.
* `periodic_all_one_three_real_roots`: `D > 0` (three distinct real roots) branch.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5 (`\label{period}`, lines 509–518).

## Formalization notes

None.
-/

public section

open scoped OnePoint Topology

namespace Papers.arxiv_2412_11319

/-- When `u n = 1` for all `n ≥ m`, the sequence `metaFib a b u` satisfies the third-order linear
recurrence `f (t + k + 3) = a * f (t + k + 1) + b * f (t + k)` from `t = periodPreperiod u m`. -/
theorem metaFib_all_one_rec (a b : ℤ) (u : ℕ → Fin 2) (m : ℕ) (h1 : ∀ n ≥ m, u n = 1) (k : ℕ) :
    metaFib a b u (periodPreperiod u m + k + 3) =
      a * metaFib a b u (periodPreperiod u m + k + 1) +
        b * metaFib a b u (periodPreperiod u m + k) := by
  have ht : periodPreperiod u m = m - 3 := periodPreperiod_of_all_one h1
  have hge3 : 3 ≤ periodPreperiod u m + k + 3 := by omega
  have hgem : m ≤ periodPreperiod u m + k + 3 := by omega
  rw [metaFib_of_eq_one a b u hge3 (h1 _ hgem)]
  simp only [show periodPreperiod u m + k + 3 - 2 = periodPreperiod u m + k + 1 by omega,
    show periodPreperiod u m + k + 3 - 3 = periodPreperiod u m + k by omega]

/-- If `(f (n + p) : ℝ) = c * f n` and `(f (n + p + 1) : ℝ) = c * f (n + 1)` with `c ≠ 0`, then
`projRatioSeq f (n + p) = projRatioSeq f n`. -/
theorem projRatioSeq_eq_of_mul_real {f : ℕ → ℤ} {n p : ℕ} {c : ℝ} (hc : c ≠ 0)
    (h0 : (f (n + p) : ℝ) = c * (f n : ℝ))
    (h1 : (f (n + p + 1) : ℝ) = c * (f (n + 1) : ℝ)) :
    projRatioSeq f (n + p) = projRatioSeq f n := by
  rw [projRatioSeq_def, projRatioSeq_def]
  by_cases hfn : f n = 0
  · have hfn_r : (f n : ℝ) = 0 := by exact_mod_cast hfn
    have hfp : f (n + p) = 0 := by
      have : (f (n + p) : ℝ) = 0 := by rw [h0, hfn_r, mul_zero]
      exact_mod_cast this
    simp only [hfn, hfp, ↓reduceIte]
    by_cases hfn1 : f (n + 1) = 0
    · have hfn1_r : (f (n + 1) : ℝ) = 0 := by exact_mod_cast hfn1
      have hfp1 : f (n + p + 1) = 0 := by
        have : (f (n + p + 1) : ℝ) = 0 := by rw [h1, hfn1_r, mul_zero]
        exact_mod_cast this
      simp [hfn1, hfp1]
    · have hfn1_r : (f (n + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfn1
      have hfp1 : f (n + p + 1) ≠ 0 := by
        intro hzero
        have : (f (n + p + 1) : ℝ) = 0 := by exact_mod_cast hzero
        rw [h1] at this
        exact mul_ne_zero hc hfn1_r this
      simp [hfn1, hfp1]
  · have hfn_r : (f n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfn
    have hfp : f (n + p) ≠ 0 := by
      intro hzero
      have : (f (n + p) : ℝ) = 0 := by exact_mod_cast hzero
      rw [h0] at this
      exact mul_ne_zero hc hfn_r this
    simp only [hfn, hfp, ↓reduceIte]
    congr 1
    rw [h0, h1, mul_div_mul_left _ _ hc]

/-- If `(f (t + k) : ℝ) = γ * α ^ k` with `α ≠ 0`, then `projRatioSeq f` has period `1` from `t`
onward. -/
theorem periodic_one_of_geometric {f : ℕ → ℤ} {t : ℕ} {γ α : ℝ} (hα : α ≠ 0)
    (hgeom : ∀ k : ℕ, (f (t + k) : ℝ) = γ * α ^ k) :
    ∀ n ≥ t, projRatioSeq f (n + 1) = projRatioSeq f n := by
  intro n hn
  have h0 : (f (n + 1) : ℝ) = α * (f n : ℝ) := by
    have hk := hgeom (n - t)
    have hk1 := hgeom (n - t + 1)
    rw [show t + (n - t) = n by omega] at hk
    rw [show t + (n - t + 1) = n + 1 by omega] at hk1
    rw [hk1, hk, pow_succ]
    ring
  have h1 : (f (n + 1 + 1) : ℝ) = α * (f (n + 1) : ℝ) := by
    have hk1 := hgeom (n - t + 1)
    have hk2 := hgeom (n - t + 2)
    rw [show t + (n - t + 1) = n + 1 by omega] at hk1
    rw [show t + (n - t + 2) = n + 1 + 1 by omega] at hk2
    rw [hk2, hk1, pow_succ]
    ring
  exact projRatioSeq_eq_of_mul_real hα h0 h1

/-- Convergence of the tail `k ↦ projRatioSeq f (t + k)` to `p` bounds both `accPtSetOnePoint`
and `keplerSet f` to cardinality at most `1`. -/
theorem single_accPt_of_tendsto_tail {f : ℕ → ℤ} {t : ℕ} {p : OnePoint ℝ}
    (htend : Filter.Tendsto (fun k ↦ projRatioSeq f (t + k)) Filter.atTop (𝓝 p)) :
    (accPtSetOnePoint (realSeqRatioSet f)).Finite ∧
      (accPtSetOnePoint (realSeqRatioSet f)).ncard ≤ 1 ∧
      (keplerSet f).Finite ∧ (keplerSet f).ncard ≤ 1 := by
  have hk := keplerSet_ncard_le_of_tendsto_mod (f := f) (t := t) (l := 1) one_pos
    (p := fun _ ↦ p) (fun i ↦ by
      have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
      simpa [hi] using htend)
  let S_fin : Set ℝ := {x : ℝ | ∃ n < t, f n ≠ 0 ∧ x = (f (n + 1) : ℝ) / (f n : ℝ)}
  let S_tail : Set ℝ :=
    {x : ℝ | ∃ k : ℕ, f (t + k) ≠ 0 ∧ x = (f (t + k + 1) : ℝ) / (f (t + k) : ℝ)}
  have hunion : realSeqRatioSet f = S_fin ∪ S_tail := by
    ext x
    simp only [mem_realSeqRatioSet_iff, Set.mem_union, Set.mem_ofPred_eq, S_fin, S_tail]
    constructor
    · rintro ⟨n, hfn, rfl⟩
      by_cases hlt : n < t
      · exact Or.inl ⟨n, hlt, hfn, rfl⟩
      · refine Or.inr ⟨n - t, ?_, ?_⟩
        · rwa [show t + (n - t) = n by omega]
        · rw [show t + (n - t) = n by omega]
    · rintro (⟨n, _, hfn, rfl⟩ | ⟨k, hfk, rfl⟩)
      · exact ⟨n, hfn, rfl⟩
      · exact ⟨t + k, hfk, rfl⟩
  have hS_fin : S_fin.Finite := by
    refine ((Set.finite_Iio t).image (fun n ↦ (f (n + 1) : ℝ) / (f n : ℝ))).subset ?_
    rintro x ⟨n, hn, _, rfl⟩
    exact ⟨n, hn, rfl⟩
  have hS_tail_sub : accPtSetOnePoint S_tail ⊆ {p} :=
    accPtSetOnePoint_subset_singleton_of_tendsto htend fun x ⟨k, hfk, hx⟩ ↦
      ⟨k, by rw [hx, projRatioSeq_of_ne_zero hfk]⟩
  have hacc_sub : accPtSetOnePoint (realSeqRatioSet f) ⊆ {p} := by
    rw [hunion, accPtSetOnePoint_union, accPtSetOnePoint_of_finite hS_fin, Set.empty_union]
    exact hS_tail_sub
  have hacc_fin : (accPtSetOnePoint (realSeqRatioSet f)).Finite :=
    (Set.finite_singleton p).subset hacc_sub
  have hacc_card : (accPtSetOnePoint (realSeqRatioSet f)).ncard ≤ 1 :=
    (Set.ncard_le_ncard hacc_sub (Set.finite_singleton p)).trans_eq (Set.ncard_singleton p)
  exact ⟨hacc_fin, hacc_card, hk.2.1, hk.2.2⟩

/-- Tail projective ratio convergence from scaled numerator and denominator limits with nonzero
denominator limit `L₂`. -/
theorem tendsto_tail_of_scaled {f : ℕ → ℤ} {t : ℕ} {scale num den : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hL₂ : L₂ ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (hnum_eq : ∀ k, num k = (f (t + k + 1) : ℝ) / scale k)
    (hden_eq : ∀ k, den k = (f (t + k) : ℝ) / scale k)
    (hnum : Filter.Tendsto num Filter.atTop (𝓝 L₁))
    (hden : Filter.Tendsto den Filter.atTop (𝓝 L₂)) :
    Filter.Tendsto (fun k ↦ projRatioSeq f (t + k)) Filter.atTop
      (𝓝 (((L₁ / L₂ : ℝ) : OnePoint ℝ))) := by
  have h := tendsto_projRatio_onePoint (Or.inr hL₂) hnum hden
    (seq := fun k ↦ projRatioSeq f (t + k))
    (fun k hk ↦ by
      have hfk : f (t + k) ≠ 0 := by
        intro h0
        apply hk
        rw [hden_eq k, h0, Int.cast_zero, zero_div]
      rw [projRatioSeq_of_ne_zero hfk, hnum_eq k, hden_eq k,
        div_div_div_cancel_right₀ (hscale k)])
    (fun k hdk hnk ↦ by
      have hfk : f (t + k) = 0 := by
        rw [hden_eq k, div_eq_zero_iff] at hdk
        exact_mod_cast hdk.resolve_right (hscale k)
      have hfk1 : f (t + k + 1) ≠ 0 := by
        intro h0
        apply hnk
        rw [hnum_eq k, h0, Int.cast_zero, zero_div]
      exact projRatioSeq_of_eq_zero_of_ne_zero hfk hfk1)
  simpa [hL₂] using h

/-- Two real solutions to `g(k + 3) = a * g(k + 1) + b * g k` with identical values at `0, 1, 2`
coincide everywhere. -/
theorem rec3_unique {g h : ℕ → ℝ} {a b : ℝ}
    (hg : ∀ k, g (k + 3) = a * g (k + 1) + b * g k)
    (hh : ∀ k, h (k + 3) = a * h (k + 1) + b * h k)
    (h0 : g 0 = h 0) (h1 : g 1 = h 1) (h2 : g 2 = h 2) :
    ∀ k, g k = h k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | j + 3 =>
      rw [hg j, hh j, ih (j + 1) (by omega), ih j (by omega)]

private lemma tendsto_nat_mul_neg_half_pow :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * (-1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
  have hsq : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | _ | m
      · norm_num
      · norm_num
      · norm_num
      · have hm : (3 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 m
        have hpow : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by ring
        have hstep : ((m + 4 : ℕ) : ℝ) ^ 2 ≤ 2 * ((m + 3 : ℕ) : ℝ) ^ 2 := by
          push_cast at hm ⊢
          nlinarith
        linarith
  have hle : ∀ k : ℕ, 1 ≤ k → ‖(k : ℝ) * (-1 / 2 : ℝ) ^ k‖ ≤ 2 / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hk_pos]
    have habs : |(-1 / 2 : ℝ)| = (2 : ℝ)⁻¹ := by norm_num
    rw [habs, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2pos hk_pos]
    linarith [hsq k]
  refine squeeze_zero_norm' (a := fun k : ℕ ↦ 2 / (k : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact hle k hk
  · simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop

/-- Double-root discriminant branch (`4 * a^3 - 27 * b^2 = 0`, `a ≠ 0`, `b ≠ 0`) of the
eventually-all-one case in Theorem 6.5. -/
theorem periodic_all_one_double_root {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {u : ℕ → Fin 2} {m : ℕ} (h1 : ∀ n ≥ m, u n = 1)
    (hD : 4 * (a : ℝ) ^ 3 - 27 * (b : ℝ) ^ 2 = 0) :
    let f := metaFib a b u
    let t := periodPreperiod u m
    (∀ n ≥ t, projRatioSeq f (n + 1) = projRatioSeq f n) ∨
      ∃ p : OnePoint ℝ, Filter.Tendsto (fun k ↦ projRatioSeq f (t + k)) Filter.atTop (𝓝 p) := by
  intro f t
  have ha_r : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb_r : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  set α₁ : ℝ := -3 * (b : ℝ) / (2 * (a : ℝ))
  set α₂ : ℝ := -2 * α₁
  have hα₁_ne : α₁ ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hb_r) (mul_ne_zero two_ne_zero ha_r)
  have hα₂_ne : α₂ ≠ 0 := mul_ne_zero (by norm_num) hα₁_ne
  have hroot1 : α₁ ^ 3 - (a : ℝ) * α₁ - (b : ℝ) = 0 := by
    dsimp only [α₁]
    field_simp [ha_r]
    linear_combination (b : ℝ) * hD
  have hderiv1 : 3 * α₁ ^ 2 - (a : ℝ) = 0 := by
    dsimp only [α₁]
    field_simp [ha_r]
    linear_combination -hD
  have hroot2 : α₂ ^ 3 - (a : ℝ) * α₂ - (b : ℝ) = 0 := by
    dsimp only [α₂]
    linear_combination hroot1 - 3 * α₁ * hderiv1
  set y₀ : ℝ := (f t : ℝ)
  set y₁ : ℝ := (f (t + 1) : ℝ)
  set y₂ : ℝ := (f (t + 2) : ℝ)
  set γ₂ : ℝ := (y₂ / α₁ ^ 2 - 2 * y₁ / α₁ + y₀) / 9
  set γ₁ : ℝ := y₀ - γ₂
  set δ₁ : ℝ := 3 * γ₂ + y₁ / α₁ - y₀
  have hclosed : ∀ k : ℕ, (f (t + k) : ℝ) = (γ₁ + δ₁ * (k : ℝ)) * α₁ ^ k + γ₂ * α₂ ^ k := by
    refine rec3_unique (a := (a : ℝ)) (b := (b : ℝ))
      (fun k ↦ by exact_mod_cast metaFib_all_one_rec a b u m h1 k)
      (fun k ↦ ?_) ?_ ?_ ?_
    · push_cast
      linear_combination (γ₁ + δ₁ * (k : ℝ)) * α₁ ^ k * hroot1 +
        δ₁ * α₁ ^ (k + 1) * hderiv1 + γ₂ * α₂ ^ k * hroot2
    · simp [y₀, γ₁]
    · simp only [Nat.cast_one, mul_one, pow_one]
      dsimp only [α₂, γ₁, δ₁]
      field_simp [hα₁_ne]
      ring
    · simp only [Nat.cast_ofNat]
      dsimp only [α₂, γ₁, δ₁, γ₂]
      field_simp [hα₁_ne]
      ring
  by_cases hγ₂ : γ₂ = 0
  · by_cases hδ₁ : δ₁ = 0
    · left
      exact periodic_one_of_geometric (γ := γ₁) hα₁_ne fun k ↦ by
        rw [hclosed k, hγ₂, hδ₁]; ring
    · right
      refine ⟨(((δ₁ * α₁ / δ₁ : ℝ) : OnePoint ℝ)), ?_⟩
      refine tendsto_tail_of_scaled hδ₁
        (scale := fun k ↦ ((k : ℝ) + 1) * α₁ ^ k)
        (num := fun k ↦ (γ₁ / ((k : ℝ) + 1) + δ₁) * α₁)
        (den := fun k ↦ (γ₁ - δ₁) / ((k : ℝ) + 1) + δ₁)
        (fun k ↦ mul_ne_zero (by positivity) (pow_ne_zero k hα₁_ne))
        (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rw [show t + k + 1 = t + (k + 1) by omega, hclosed (k + 1), hγ₂]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hpow : α₁ ^ k ≠ 0 := pow_ne_zero k hα₁_ne
        push_cast
        rw [pow_succ]
        field_simp [hk1, hpow]
        ring
      · rw [hclosed k, hγ₂]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hpow : α₁ ^ k ≠ 0 := pow_ne_zero k hα₁_ne
        field_simp [hk1, hpow]
        ring
      · have hinv : Filter.Tendsto (fun k : ℕ ↦ γ₁ / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (hinv.add tendsto_const_nhds).mul_const α₁
      · have hinv : Filter.Tendsto (fun k : ℕ ↦ (γ₁ - δ₁) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hinv.add tendsto_const_nhds
  · by_cases hboth : γ₁ = 0 ∧ δ₁ = 0
    · left
      exact periodic_one_of_geometric (γ := γ₂) hα₂_ne fun k ↦ by
        rw [hclosed k, hboth.1, hboth.2]; ring
    · right
      refine ⟨(((γ₂ * α₂ / γ₂ : ℝ) : OnePoint ℝ)), ?_⟩
      have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (-1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
      refine tendsto_tail_of_scaled hγ₂
        (scale := fun k ↦ α₂ ^ k)
        (num := fun k ↦ ((γ₁ + δ₁) * α₁) * (-1 / 2 : ℝ) ^ k +
          (δ₁ * α₁) * ((k : ℝ) * (-1 / 2 : ℝ) ^ k) + γ₂ * α₂)
        (den := fun k ↦ γ₁ * (-1 / 2 : ℝ) ^ k + δ₁ * ((k : ℝ) * (-1 / 2 : ℝ) ^ k) + γ₂)
        (fun k ↦ pow_ne_zero k hα₂_ne)
        (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rw [show t + k + 1 = t + (k + 1) by omega, hclosed (k + 1)]
        have hdiv : α₁ ^ k / α₂ ^ k = (-1 / 2 : ℝ) ^ k := by
          rw [← div_pow]; congr 1; dsimp only [α₂]; field_simp [hα₁_ne]
        have hpow : α₂ ^ k ≠ 0 := pow_ne_zero k hα₂_ne
        push_cast
        rw [pow_succ, pow_succ, add_div,
          show γ₂ * (α₂ ^ k * α₂) / α₂ ^ k = γ₂ * α₂ by field_simp [hpow],
          show (γ₁ + δ₁ * ((k : ℝ) + 1)) * (α₁ ^ k * α₁) / α₂ ^ k =
            ((γ₁ + δ₁) * α₁ + δ₁ * α₁ * (k : ℝ)) * (α₁ ^ k / α₂ ^ k) by ring, hdiv]
        ring
      · rw [hclosed k]
        have hdiv : α₁ ^ k / α₂ ^ k = (-1 / 2 : ℝ) ^ k := by
          rw [← div_pow]; congr 1; dsimp only [α₂]; field_simp [hα₁_ne]
        have hpow : α₂ ^ k ≠ 0 := pow_ne_zero k hα₂_ne
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hpow, hdiv]
        ring
      · simpa using (((tendsto_const_nhds.mul hpow0).add
          (tendsto_const_nhds.mul tendsto_nat_mul_neg_half_pow)).add tendsto_const_nhds)
      · simpa using (((tendsto_const_nhds.mul hpow0).add
          (tendsto_const_nhds.mul tendsto_nat_mul_neg_half_pow)).add tendsto_const_nhds)

private lemma exists_three_real_roots_of_pos_disc {a b : ℝ} (hb : b ≠ 0)
    (hD : 0 < 4 * a ^ 3 - 27 * b ^ 2) :
    ∃ α₁ α₂ α₃ : ℝ,
      α₁ ^ 3 - a * α₁ - b = 0 ∧ α₂ ^ 3 - a * α₂ - b = 0 ∧ α₃ ^ 3 - a * α₃ - b = 0 ∧
      |α₃| < |α₂| ∧ |α₂| < |α₁| ∧ 0 < |α₃| := by
  have hb_sq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have ha_pos : 0 < a := by
    by_contra hle
    push Not at hle
    have : a ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
    linarith
  set P : ℝ → ℝ := fun x ↦ x ^ 3 - a * x - b
  have hP_cont : Continuous P := by fun_prop
  set s : ℝ := Real.sqrt (a / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = a / 3 := Real.sq_sqrt (by linarith)
  have h2s3_gt : |b| < 2 * s ^ 3 := by
    have hsq : b ^ 2 < (2 * s ^ 3) ^ 2 := by
      have h6 : (2 * s ^ 3) ^ 2 = 4 * (s ^ 2) ^ 3 := by ring
      rw [h6, hs_sq]
      linarith
    nlinarith [sq_abs b, abs_nonneg b, pow_pos hs_pos 3]
  have hP_ns : 0 < P (-s) := by
    have : P (-s) = 2 * s ^ 3 - b := by dsimp only [P]; linear_combination -s * (3 * hs_sq)
    linarith [le_abs_self b]
  have hP_ps : P s < 0 := by
    have : P s = -(2 * s ^ 3) - b := by dsimp only [P]; linear_combination s * (3 * hs_sq)
    linarith [neg_le_abs b]
  set M : ℝ := |a| + |b| + 2
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg b]
  have hM_gt_s : s < M := by
    have hsq : s ^ 2 < M ^ 2 := by
      rw [hs_sq]
      dsimp only [M]
      nlinarith [le_abs_self a, abs_nonneg a, abs_nonneg b]
    nlinarith
  have hM2 : |a| + |b| + 1 < M ^ 2 := by
    dsimp only [M]
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hP_M : 0 < P M := by
    have h1 : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    have h2 : M ^ 3 = M * M ^ 2 := by ring
    dsimp only [P]
    nlinarith [h1, h2, hM2, hM_ge2, le_abs_self b, abs_nonneg b]
  have hP_nM : P (-M) < 0 := by
    have h1 : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    have h2 : (-M) ^ 3 = -(M * M ^ 2) := by ring
    dsimp only [P]
    nlinarith [h1, h2, hM2, hM_ge2, neg_le_abs b, abs_nonneg b]
  obtain ⟨r₁, hr₁_mem, hr₁⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ -s) hP_cont.continuousOn ⟨hP_nM.le, hP_ns.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂⟩ :=
    intermediate_value_Icc' (by linarith : -s ≤ s) hP_cont.continuousOn ⟨hP_ps.le, hP_ns.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃⟩ :=
    intermediate_value_Icc (by linarith : s ≤ M) hP_cont.continuousOn ⟨hP_ps.le, hP_M.le⟩
  have hr₁_lt : r₁ < -s := lt_of_le_of_ne hr₁_mem.2 fun h ↦ by rw [h] at hr₁; linarith
  have hr₂_gt : -s < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by rw [← h] at hr₂; linarith
  have hr₂_lt : r₂ < s := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by rw [h] at hr₂; linarith
  have hr₃_gt : s < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h ↦ by rw [← h] at hr₃; linarith
  have h12 : r₁ ≠ r₂ := by linarith
  have h13 : r₁ ≠ r₃ := by linarith
  have h23 : r₂ ≠ r₃ := by linarith
  have hsum12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - a = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h12) (by linear_combination hr₁ - hr₂)
  have hsum13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - a = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h13) (by linear_combination hr₁ - hr₃)
  have hvieta1 : r₁ + r₂ + r₃ = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h23) (by linear_combination hsum12 - hsum13)
  have hr₁_ne : r₁ ≠ 0 := fun h ↦ hb (by linear_combination -hr₁ + (r₁ ^ 2 - a) * h)
  have hr₂_ne : r₂ ≠ 0 := fun h ↦ hb (by linear_combination -hr₂ + (r₂ ^ 2 - a) * h)
  have hr₃_ne : r₃ ≠ 0 := fun h ↦ hb (by linear_combination -hr₃ + (r₃ ^ 2 - a) * h)
  have habs_ne : ∀ x y z : ℝ, x + y + z = 0 → x ≠ y → z ≠ 0 → |x| ≠ |y| := by
    intro x y z hxyz hxy hz habs
    rcases abs_eq_abs.mp habs with rfl | hneg
    · exact hxy rfl
    · exact hz (by linarith)
  have ha12 : |r₁| ≠ |r₂| := habs_ne r₁ r₂ r₃ hvieta1 h12 hr₃_ne
  have ha13 : |r₁| ≠ |r₃| := habs_ne r₁ r₃ r₂ (by linarith) h13 hr₂_ne
  have ha23 : |r₂| ≠ |r₃| := habs_ne r₂ r₃ r₁ (by linarith) h23 hr₁_ne
  rcases lt_or_gt_of_ne ha12 with h12' | h12' <;>
    rcases lt_or_gt_of_ne ha13 with h13' | h13' <;>
    rcases lt_or_gt_of_ne ha23 with h23' | h23'
  · exact ⟨r₃, r₂, r₁, hr₃, hr₂, hr₁, h12', h23', abs_pos.mpr hr₁_ne⟩
  · exact ⟨r₂, r₃, r₁, hr₂, hr₃, hr₁, h13', h23', abs_pos.mpr hr₁_ne⟩
  · linarith
  · exact ⟨r₂, r₁, r₃, hr₂, hr₁, hr₃, h13', h12', abs_pos.mpr hr₃_ne⟩
  · exact ⟨r₃, r₁, r₂, hr₃, hr₁, hr₂, h12', h13', abs_pos.mpr hr₂_ne⟩
  · linarith
  · exact ⟨r₁, r₃, r₂, hr₁, hr₃, hr₂, h23', h13', abs_pos.mpr hr₂_ne⟩
  · exact ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, h23', h12', abs_pos.mpr hr₃_ne⟩

/-- Positive-discriminant branch (`4 * a^3 - 27 * b^2 > 0`, `b ≠ 0`) of the eventually-all-one case
in Theorem 6.5: three distinct real roots with distinct absolute values. -/
theorem periodic_all_one_three_real_roots {a b : ℤ} (hb : b ≠ 0)
    {u : ℕ → Fin 2} {m : ℕ} (h1 : ∀ n ≥ m, u n = 1)
    (hD : 0 < 4 * (a : ℝ) ^ 3 - 27 * (b : ℝ) ^ 2) :
    let f := metaFib a b u
    let t := periodPreperiod u m
    (∀ n ≥ t, projRatioSeq f (n + 1) = projRatioSeq f n) ∨
      ∃ p : OnePoint ℝ, Filter.Tendsto (fun k ↦ projRatioSeq f (t + k)) Filter.atTop (𝓝 p) := by
  intro f t
  obtain ⟨α₁, α₂, α₃, hr₁, hr₂, hr₃, h32, h21, h3pos⟩ :=
    exists_three_real_roots_of_pos_disc (Int.cast_ne_zero.mpr hb) hD
  have hα₁_ne : α₁ ≠ 0 := abs_pos.mp (by linarith)
  have hα₂_ne : α₂ ≠ 0 := abs_pos.mp (by linarith)
  have hα₃_ne : α₃ ≠ 0 := abs_pos.mp h3pos
  have h12 : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at h21; exact lt_irrefl _ h21
  have h13 : α₁ - α₃ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at h21; linarith
  have h23 : α₂ - α₃ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at h32; exact lt_irrefl _ h32
  set y₀ : ℝ := (f t : ℝ)
  set y₁ : ℝ := (f (t + 1) : ℝ)
  set y₂ : ℝ := (f (t + 2) : ℝ)
  set γ₁ : ℝ := (y₂ - (α₂ + α₃) * y₁ + α₂ * α₃ * y₀) / ((α₁ - α₂) * (α₁ - α₃))
  set γ₂ : ℝ := (y₂ - (α₁ + α₃) * y₁ + α₁ * α₃ * y₀) / ((α₂ - α₁) * (α₂ - α₃))
  set γ₃ : ℝ := (y₂ - (α₁ + α₂) * y₁ + α₁ * α₂ * y₀) / ((α₃ - α₁) * (α₃ - α₂))
  have h21' : α₂ - α₁ ≠ 0 := fun h ↦ h12 (by linarith)
  have h31' : α₃ - α₁ ≠ 0 := fun h ↦ h13 (by linarith)
  have h32' : α₃ - α₂ ≠ 0 := fun h ↦ h23 (by linarith)
  have hclosed : ∀ k : ℕ, (f (t + k) : ℝ) = γ₁ * α₁ ^ k + γ₂ * α₂ ^ k + γ₃ * α₃ ^ k := by
    refine rec3_unique (a := (a : ℝ)) (b := (b : ℝ))
      (fun k ↦ by exact_mod_cast metaFib_all_one_rec a b u m h1 k)
      (fun k ↦ ?_) ?_ ?_ ?_
    · linear_combination γ₁ * α₁ ^ k * hr₁ + γ₂ * α₂ ^ k * hr₂ + γ₃ * α₃ ^ k * hr₃
    · simp only [add_zero, pow_zero, mul_one]
      dsimp only [γ₁, γ₂, γ₃, y₀, y₁, y₂]
      field_simp [h12, h13, h23, h21', h31', h32']
      ring
    · simp only [pow_one]
      dsimp only [γ₁, γ₂, γ₃, y₀, y₁, y₂]
      field_simp [h12, h13, h23, h21', h31', h32']
      ring
    · dsimp only [γ₁, γ₂, γ₃, y₀, y₁, y₂]
      field_simp [h12, h13, h23, h21', h31', h32']
      ring
  by_cases hγ₁ : γ₁ = 0
  · by_cases hγ₂ : γ₂ = 0
    · left
      exact periodic_one_of_geometric (γ := γ₃) hα₃_ne fun k ↦ by rw [hclosed k, hγ₁, hγ₂]; ring
    · right
      have hrat32 : |α₃ / α₂| < 1 := by
        rw [abs_div, div_lt_one (by linarith)]; exact h32
      have hpow32 : Filter.Tendsto (fun k : ℕ ↦ (α₃ / α₂) ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat32
      refine ⟨(((γ₂ * α₂ / γ₂ : ℝ) : OnePoint ℝ)), ?_⟩
      refine tendsto_tail_of_scaled hγ₂
        (scale := fun k ↦ α₂ ^ k)
        (num := fun k ↦ γ₂ * α₂ + (γ₃ * α₃) * (α₃ / α₂) ^ k)
        (den := fun k ↦ γ₂ + γ₃ * (α₃ / α₂) ^ k)
        (fun k ↦ pow_ne_zero k hα₂_ne)
        (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rw [show t + k + 1 = t + (k + 1) by omega, hclosed (k + 1), hγ₁, zero_mul, zero_add,
          pow_succ, pow_succ, add_div,
          show γ₂ * (α₂ ^ k * α₂) / α₂ ^ k = γ₂ * α₂ by field_simp [pow_ne_zero k hα₂_ne],
          div_pow]
        ring
      · rw [hclosed k, hγ₁, zero_mul, zero_add, add_div,
          mul_div_cancel_right₀ _ (pow_ne_zero k hα₂_ne), div_pow]
        ring
      · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow32)
      · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow32)
  · right
    have hrat21 : |α₂ / α₁| < 1 := by
      rw [abs_div, div_lt_one (by linarith)]; exact h21
    have hrat31 : |α₃ / α₁| < 1 := by
      rw [abs_div, div_lt_one (by linarith)]; linarith
    have hpow21 : Filter.Tendsto (fun k : ℕ ↦ (α₂ / α₁) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat21
    have hpow31 : Filter.Tendsto (fun k : ℕ ↦ (α₃ / α₁) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat31
    refine ⟨(((γ₁ * α₁ / γ₁ : ℝ) : OnePoint ℝ)), ?_⟩
    refine tendsto_tail_of_scaled hγ₁
      (scale := fun k ↦ α₁ ^ k)
      (num := fun k ↦ γ₁ * α₁ + (γ₂ * α₂) * (α₂ / α₁) ^ k + (γ₃ * α₃) * (α₃ / α₁) ^ k)
      (den := fun k ↦ γ₁ + γ₂ * (α₂ / α₁) ^ k + γ₃ * (α₃ / α₁) ^ k)
      (fun k ↦ pow_ne_zero k hα₁_ne)
      (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
    · rw [show t + k + 1 = t + (k + 1) by omega, hclosed (k + 1), pow_succ, pow_succ, pow_succ,
        add_div, add_div,
        show γ₁ * (α₁ ^ k * α₁) / α₁ ^ k = γ₁ * α₁ by field_simp [pow_ne_zero k hα₁_ne],
        div_pow, div_pow]
      ring
    · rw [hclosed k, add_div, add_div, mul_div_cancel_right₀ _ (pow_ne_zero k hα₁_ne),
        div_pow, div_pow]
      ring
    · simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow21)).add
        (tendsto_const_nhds.mul hpow31)
    · simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow21)).add
        (tendsto_const_nhds.mul hpow31)

end Papers.arxiv_2412_11319
