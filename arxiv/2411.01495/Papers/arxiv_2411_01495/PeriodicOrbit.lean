module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, "Interval maps mimicking circle
   rotations", arXiv:2411.01495, https://arxiv.org/abs/2411.01495. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01495.BasicIntervals
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Attracting Periodic Orbit of Period $n$ (Lemma 3.1)

This module formalizes backward itinerary recovery of the upper lap endpoint $v$ and **Lemma
3.1** of Bielawski, Chotibut, Falniowski, Misiurewicz, and Piliouras, *Interval maps
mimicking circle rotations* (`arXiv:2411.01495`), establishing the existence and uniqueness of an
attracting periodic orbit of minimal period $n$ in $(b - 1, b)$ lying in the first and third
laps whose immediate basin contains both critical points $y_-$ and $y_+$.

## Main declarations

- `Papers.arxiv_2411_01495.IsRotationMimickingMap.exists_upper_orbit_endpoint`: backward
  itinerary recovery of $v > 1/(2n)$ with $F^{j^*}(v) = y_-$ and $F^n(v) < v$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.periodic_orbit_cell_drift`: uniform cell-drift
  estimate $|(F^r(z) - c_r / n) - z| < 1/(2n)$ along the periodic orbit in $[y_+, v]$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.lemma_3_1_attracting_periodic_orbit`:
  existence and uniqueness of the attracting period-$n$ orbit in the first and third laps whose
  immediate basin contains both critical points $y_+$ and $y_-$.

## Source correspondence

- `rotation-arXiv.tex`, Section `Section3`:
  - Lemma `le` (lines 329–387):
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.lemma_3_1_attracting_periodic_orbit`

## Formalization notes

None.
-/

public section

open Filter Topology Set

namespace Papers.arxiv_2411_01495

private lemma nat_sub_one_cast_real {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma nat_mul_eps_le_sub_one {m n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (heps : 0 ≤ ε) :
    (m : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
  have : (m : ℝ) ≤ (n : ℝ) - 1 := by
    rw [← nat_sub_one_cast_real hn]; exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this heps

private lemma cell_div_le_neg_two_div {c : ℤ} {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (hc : c ≤ -2) :
    (c : ℝ) / (n : ℝ) ≤ (-2 : ℝ) / (n : ℝ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast hc) hn.le

namespace IsRotationMimickingMap

variable {k n : ℕ} {g : ℝ → ℝ} {yMinus yPlus ε : ℝ}

/-- Continuity of $g$ extends condition (C2) to the closed half-line $[1/(2n), \infty)$. -/
private lemma one_sub_eps_le_g_of_ge (h : IsRotationMimickingMap k n g yMinus yPlus ε)
    {x : ℝ} (hx : 1 / (2 * (n : ℝ)) ≤ x) :
    1 - ε ≤ g x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact (h.one_sub_eps_lt_g x hlt).le
  · by_contra hlt'
    push Not at hlt'
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (h.g_contDiff.continuous.continuousAt (x := 1 / (2 * (n : ℝ))))
      ((1 - ε - g (1 / (2 * (n : ℝ)))) / 2) (by linarith)
    have h1 := hball (x := 1 / (2 * (n : ℝ)) + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    have h2 := h.one_sub_eps_lt_g (1 / (2 * (n : ℝ)) + δ / 2) (by linarith)
    rw [Real.dist_eq, abs_lt] at h1
    linarith

/-- Backward recovery of $v \in (1/(2n), 1/n + j^* \varepsilon)$ with $F^{j^*}(v) = y_-$ and
forward propagation to $r = n$ yielding $F^n(v) < v$. -/
theorem exists_upper_orbit_endpoint (h : IsRotationMimickingMap k n g yMinus yPlus ε)
    {jStar : ℕ} (hj1 : 1 ≤ jStar) (hj2 : jStar ≤ n - 1)
    (hcj : rotationCellIndex k n jStar = -1) :
    ∃ v : ℝ,
      yPlus < 1 / (2 * (n : ℝ)) ∧
      1 / (2 * (n : ℝ)) < v ∧
      v < 1 / (n : ℝ) + (jStar : ℝ) * ε ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[jStar] v = yMinus ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[n] v < v ∧
      (∀ r ≤ n - 1,
        (rotationCellIndex k n r < 0 →
          (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v ≤ yMinus) ∧
        (0 ≤ rotationCellIndex k n r →
          1 / (2 * (n : ℝ)) < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v)) ∧
      (∀ r ≤ n - 1,
        (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v -
          (rotationCellIndex k n r : ℝ) / (n : ℝ) < 3 / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := h.n_pos
  have hk_lt_n := h.k_lt_n
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.two_le_n
  have heps_pos : 0 < ε := h.eps_pos
  have hhalf_eq : 1 / (n : ℝ) - 1 / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by field_simp; ring
  have hne_eps : ((n : ℝ) - 1) * ε < 1 / (2 * (n : ℝ)) := by
    have h2 : 0 < 1 - g yPlus + yPlus := by linarith [(h.g_mem_Ioo yPlus).2, h.yPlus_pos]
    linarith [h.c3_second]
  have huniq_jStar : ∀ r < n, rotationCellIndex k n r = -1 → r = jStar := fun r hr hcr ↦
    rotationCellIndex_injOn h.coprime_kn hr (by omega : jStar < n) (hcr.trans hcj.symm)
  set F := intervalMap ((k : ℝ) / (n : ℝ)) g
  have hback_step : ∀ d < jStar, ∀ w1 : ℝ,
      1 / (2 * (n : ℝ)) + ((jStar - d : ℕ) : ℝ) * ε <
        w1 - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) →
      w1 - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) <
        1 / (n : ℝ) + (d : ℝ) * ε →
      ∃ w0 : ℝ, F w0 = w1 ∧
        1 / (2 * (n : ℝ)) + ((jStar - (d + 1) : ℕ) : ℝ) * ε <
          w0 - (rotationCellIndex k n (jStar - (d + 1)) : ℝ) / (n : ℝ) ∧
        w0 - (rotationCellIndex k n (jStar - (d + 1)) : ℝ) / (n : ℝ) <
          1 / (n : ℝ) + ((d + 1 : ℕ) : ℝ) * ε := by
    intro d hd w1 hw1_lo hw1_hi
    set r := jStar - (d + 1)
    rw [show jStar - d = r + 1 by omega] at hw1_lo hw1_hi
    set aL := (rotationCellIndex k n r : ℝ) / (n : ℝ) + 1 / (2 * (n : ℝ)) + (r : ℝ) * ε
    set aR := (rotationCellIndex k n r : ℝ) / (n : ℝ) + 1 / (n : ℝ) + ((d + 1 : ℕ) : ℝ) * ε
    have hcast_r : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    have hcast_d : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    have ha_le : aL ≤ aR := by
      dsimp [aL, aR]
      have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
      have h2 : (r : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
        have : (r : ℝ) ≤ (n : ℝ) - 1 := by
          rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]; exact_mod_cast (by omega : r ≤ n - 1)
        exact mul_le_mul_of_nonneg_right this heps_pos.le
      have h3 : 0 ≤ ((d + 1 : ℕ) : ℝ) * ε := by positivity
      linarith
    have hd1_le : ((d + 1 : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
      have : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]; exact_mod_cast (by omega : d + 1 ≤ n - 1)
      exact mul_le_mul_of_nonneg_right this heps_pos.le
    have hFa : F aL < w1 ∧ w1 < F aR := by
      by_cases hneg : rotationCellIndex k n r < 0
      · have hne_neg1 : rotationCellIndex k n r ≠ -1 := fun h1 ↦ by
          have := huniq_jStar r (by omega) h1; omega
        have hcr_le := cell_div_le_neg_two_div hn_pos (by omega : rotationCellIndex k n r ≤ -2)
        have hdiv : (-2 : ℝ) / (n : ℝ) + 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) =
            -(1 / (2 * (n : ℝ))) := by field_simp; ring
        have haR_lt : aR < -(1 / (2 * (n : ℝ))) := by dsimp [aR]; linarith
        have hgaL : 0 < g aL := (h.g_mem_Ioo aL).1
        have hgaR : g aR < ε := h.g_lt_eps aR haR_lt
        have hFaL_sub : F aL - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
            1 / (2 * (n : ℝ)) + (r : ℝ) * ε - g aL := by
          change intervalMap ((k : ℝ) / (n : ℝ)) g aL -
              (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) = _
          rw [cell_step_sub_of_neg hn_pos hk_lt_n g r hneg]; dsimp [aL]; ring
        have hFaR_sub : F aR - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
            1 / (n : ℝ) + ((d + 1 : ℕ) : ℝ) * ε - g aR := by
          change intervalMap ((k : ℝ) / (n : ℝ)) g aR -
              (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) = _
          rw [cell_step_sub_of_neg hn_pos hk_lt_n g r hneg]; dsimp [aR]; ring
        rw [hcast_r] at hw1_lo
        rw [hcast_d] at hFaR_sub
        exact ⟨by linarith, by linarith⟩
      · have hnonneg : 0 ≤ rotationCellIndex k n r := not_lt.mp hneg
        have haL_ge : 1 / (2 * (n : ℝ)) ≤ aL := by
          dsimp [aL]
          have : 0 ≤ (rotationCellIndex k n r : ℝ) / (n : ℝ) :=
            div_nonneg (Int.cast_nonneg_iff.mpr hnonneg) hn_pos.le
          have : 0 ≤ (r : ℝ) * ε := by positivity
          linarith
        have hgaL : 1 - g aL ≤ ε := by linarith [h.one_sub_eps_le_g_of_ge haL_ge]
        have hgaR : 0 < 1 - g aR := by linarith [(h.g_mem_Ioo aR).2]
        have hFaL_sub : F aL - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
            1 / (2 * (n : ℝ)) + (r : ℝ) * ε + (1 - g aL) := by
          change intervalMap ((k : ℝ) / (n : ℝ)) g aL -
              (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) = _
          rw [cell_step_sub_of_nonneg hn_pos hk_lt_n g r hnonneg]; dsimp [aL]; ring
        have hFaR_sub : F aR - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
            1 / (n : ℝ) + ((d + 1 : ℕ) : ℝ) * ε + (1 - g aR) := by
          change intervalMap ((k : ℝ) / (n : ℝ)) g aR -
              (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) = _
          rw [cell_step_sub_of_nonneg hn_pos hk_lt_n g r hnonneg]; dsimp [aR]; ring
        rw [hcast_r] at hw1_lo
        rw [hcast_d] at hFaR_sub
        exact ⟨by linarith, by linarith⟩
    obtain ⟨w0, hw0_mem, hw0_eq⟩ :=
      intermediate_value_Icc ha_le h.continuous_F.continuousOn ⟨hFa.1.le, hFa.2.le⟩
    have hw0_gt_aL :
        (rotationCellIndex k n r : ℝ) / (n : ℝ) + 1 / (2 * (n : ℝ)) + (r : ℝ) * ε < w0 :=
      lt_of_le_of_ne hw0_mem.1 (by rintro rfl; linarith [hFa.1, hw0_eq])
    have hw0_lt_aR :
        w0 < (rotationCellIndex k n r : ℝ) / (n : ℝ) + 1 / (n : ℝ) + ((d + 1 : ℕ) : ℝ) * ε :=
      lt_of_le_of_ne hw0_mem.2 (by rintro rfl; linarith [hFa.2, hw0_eq])
    exact ⟨w0, hw0_eq, by linarith, by linarith⟩
  have hw0_bounds :
      1 / (2 * (n : ℝ)) + ((jStar - 0 : ℕ) : ℝ) * ε <
        yMinus - (rotationCellIndex k n (jStar - 0) : ℝ) / (n : ℝ) ∧
      yMinus - (rotationCellIndex k n (jStar - 0) : ℝ) / (n : ℝ) <
        1 / (n : ℝ) + ((0 : ℕ) : ℝ) * ε := by
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [hcj]
    have hjs_le : (jStar : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]; exact_mod_cast hj2
    have hmul : (jStar : ℝ) * ε ≤ ((n : ℝ) - 1) * ε :=
      mul_le_mul_of_nonneg_right hjs_le heps_pos.le
    have hdiv : yMinus - ((-1 : ℤ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + yMinus := by
      push_cast; field_simp; ring
    rw [hdiv]
    exact ⟨by linarith [h.c4_second, (h.g_mem_Ioo yMinus).1, hmul, hhalf_eq],
      by linarith [h.yMinus_neg]⟩
  let w : ℕ → ℝ := Nat.rec yMinus fun d wd ↦
    if h :
        d < jStar ∧
        1 / (2 * (n : ℝ)) + ((jStar - d : ℕ) : ℝ) * ε <
          wd - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) ∧
        wd - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) <
          1 / (n : ℝ) + (d : ℝ) * ε
    then Classical.choose (hback_step d h.1 wd h.2.1 h.2.2)
    else yMinus
  have hw_spec : ∀ d ≤ jStar,
      (0 < d → F (w d) = w (d - 1)) ∧
      1 / (2 * (n : ℝ)) + ((jStar - d : ℕ) : ℝ) * ε <
        w d - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) ∧
      w d - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) <
        1 / (n : ℝ) + (d : ℝ) * ε := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, IsEmpty.forall_iff, true_and]
      exact hw0_bounds
    | succ d ih =>
      intro hd
      obtain ⟨_, hlo, hhi⟩ := ih (by omega)
      have hcond : d < jStar ∧
          1 / (2 * (n : ℝ)) + ((jStar - d : ℕ) : ℝ) * ε <
            w d - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) ∧
          w d - (rotationCellIndex k n (jStar - d) : ℝ) / (n : ℝ) <
            1 / (n : ℝ) + (d : ℝ) * ε := ⟨by omega, hlo, hhi⟩
      have hw_succ : w (d + 1) =
          Classical.choose (hback_step d hcond.1 (w d) hcond.2.1 hcond.2.2) := by
        change (if h : _ then _ else _) = _
        rw [dite_eq_left hcond]
      obtain ⟨hFeq, hlo', hhi'⟩ :=
        Classical.choose_spec (hback_step d hcond.1 (w d) hcond.2.1 hcond.2.2)
      rw [← hw_succ] at hFeq hlo' hhi'
      simp only [Nat.add_sub_cancel]
      exact ⟨fun _ ↦ hFeq, hlo', hhi'⟩
  set v := w jStar
  have hv_iter : ∀ r ≤ jStar, F^[r] v = w (jStar - r) := by
    intro r
    induction r with
    | zero => intro _; simp [v]
    | succ r ih =>
      intro hr
      rw [Function.iterate_succ_apply', ih (by omega)]
      have heq := (hw_spec (jStar - r) (by omega)).1 (by omega)
      rwa [show jStar - r - 1 = jStar - (r + 1) by omega] at heq
  have hv_jStar : F^[jStar] v = yMinus := by
    rw [hv_iter jStar le_rfl, Nat.sub_self]; rfl
  obtain ⟨_, hv_lo, hv_hi⟩ := hw_spec jStar le_rfl
  rw [Nat.sub_self, rotationCellIndex_zero h.k_pos hk_lt_n] at hv_lo hv_hi
  simp only [Nat.cast_zero, zero_mul, add_zero, Int.cast_zero, zero_div, sub_zero] at hv_lo hv_hi
  have hfwd : ∀ m ≤ n - jStar,
      1 / (2 * (n : ℝ)) + ((n - (jStar + m) : ℕ) : ℝ) * ε <
        F^[jStar + m] v - (rotationCellIndex k n (jStar + m) : ℝ) / (n : ℝ) ∧
      (1 ≤ m →
        F^[jStar + m] v - (rotationCellIndex k n (jStar + m) : ℝ) / (n : ℝ) ≤
          1 / (n : ℝ) - (g yMinus - yMinus) + ((m - 1 : ℕ) : ℝ) * ε) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, fun hm0 ↦ (Nat.not_succ_le_zero 0 hm0).elim⟩
      simp only [add_zero]
      rw [hv_jStar, hcj]
      have hsub_le : ((n - jStar : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
        exact_mod_cast (by omega : n - jStar ≤ n - 1)
      have hmul : ((n - jStar : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε :=
        mul_le_mul_of_nonneg_right hsub_le heps_pos.le
      have hdiv : yMinus - ((-1 : ℤ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + yMinus := by
        push_cast; field_simp; ring
      rw [hdiv]
      linarith [h.c4_second, (h.g_mem_Ioo yMinus).1, hmul, hhalf_eq]
    | succ m ih =>
      intro hm
      obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
      set r := jStar + m
      rw [show jStar + (m + 1) = r + 1 by omega]
      have hr_lt_n : r < n := by omega
      have hsub_step : ((n - r : ℕ) : ℝ) = ((n - (r + 1) : ℕ) : ℝ) + 1 := by
        rw [show n - r = (n - (r + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rcases Nat.eq_zero_or_pos m with h0 | hm_pos
      · subst h0
        have hr_eq : r = jStar := Nat.add_zero jStar
        rw [hr_eq] at ih_lo ⊢
        rw [Function.iterate_succ_apply', hv_jStar]
        have hstep_eq : F yMinus - (rotationCellIndex k n (jStar + 1) : ℝ) / (n : ℝ) =
            1 / (n : ℝ) - (g yMinus - yMinus) := by
          change intervalMap ((k : ℝ) / (n : ℝ)) g yMinus -
              (rotationCellIndex k n (jStar + 1) : ℝ) / (n : ℝ) = _
          rw [cell_step_sub_of_neg hn_pos hk_lt_n g jStar (by omega), hcj]
          push_cast; field_simp; ring
        rw [hstep_eq]
        simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
        refine ⟨?_, fun _ ↦ le_refl _⟩
        have hsub_le : ((n - (jStar + 1) : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
          rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
          exact_mod_cast (by omega : n - (jStar + 1) ≤ n - 1)
        have hmul : ((n - (jStar + 1) : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε :=
          mul_le_mul_of_nonneg_right hsub_le heps_pos.le
        linarith [h.c4_second, hhalf_eq]
      · have ih_hi' := ih_hi hm_pos
        have hm_sub_le : ((m - 1 : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
          have : ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
            rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
            exact_mod_cast (by omega : m - 1 ≤ n - 1)
          exact mul_le_mul_of_nonneg_right this heps_pos.le
        have hgym_sub : 0 < g yMinus - yMinus := by linarith [(h.g_mem_Ioo yMinus).1, h.yMinus_neg]
        have h32 : 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) = 3 / (2 * (n : ℝ)) := by field_simp; ring
        have hcell_hi : F^[r] v - (rotationCellIndex k n r : ℝ) / (n : ℝ) <
            3 / (2 * (n : ℝ)) := by linarith
        have hcell_lo : 1 / (2 * (n : ℝ)) <
            F^[r] v - (rotationCellIndex k n r : ℝ) / (n : ℝ) := by
          have : 0 ≤ ((n - r : ℕ) : ℝ) * ε := by positivity
          linarith
        have hm_succ_sub : ((m + 1 - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [Function.iterate_succ_apply']
        set x := F^[r] v
        by_cases hneg : rotationCellIndex k n r < 0
        · have hne_neg1 : rotationCellIndex k n r ≠ -1 := fun h1 ↦ by
            have := huniq_jStar r hr_lt_n h1; omega
          have hcr_le := cell_div_le_neg_two_div hn_pos (by omega : rotationCellIndex k n r ≤ -2)
          have hdiv : (-2 : ℝ) / (n : ℝ) + 3 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := by
            field_simp; ring
          have hx_lt : x < -(1 / (2 * (n : ℝ))) := by linarith
          have hgx_pos : 0 < g x := (h.g_mem_Ioo x).1
          have hgx_lt : g x < ε := h.g_lt_eps x hx_lt
          have hstep_eq : F x - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
              (x - (rotationCellIndex k n r : ℝ) / (n : ℝ)) - g x := by
            dsimp [F]; exact cell_step_sub_of_neg hn_pos hk_lt_n g r hneg x
          rw [hstep_eq, hsub_step] at *
          exact ⟨by linarith, fun _ ↦ by rw [hm_succ_sub]; linarith⟩
        · have hnonneg : 0 ≤ rotationCellIndex k n r := not_lt.mp hneg
          have hcr_nonneg : 0 ≤ (rotationCellIndex k n r : ℝ) / (n : ℝ) :=
            div_nonneg (by exact_mod_cast hnonneg) hn_pos.le
          have hx_gt : 1 / (2 * (n : ℝ)) < x := by linarith
          have hgx_gt : 1 - ε < g x := h.one_sub_eps_lt_g x hx_gt
          have hgx_lt1 : g x < 1 := (h.g_mem_Ioo x).2
          have hstep_eq : F x - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
              (x - (rotationCellIndex k n r : ℝ) / (n : ℝ)) + (1 - g x) := by
            dsimp [F]; exact cell_step_sub_of_nonneg hn_pos hk_lt_n g r hnonneg x
          rw [hstep_eq, hsub_step] at *
          exact ⟨by linarith, fun _ ↦ by rw [hm_succ_sub]; linarith⟩
  have hv_cell_upper : ∀ r ≤ n - 1,
      F^[r] v - (rotationCellIndex k n r : ℝ) / (n : ℝ) < 3 / (2 * (n : ℝ)) := by
    intro r hr
    have h32 : 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) = 3 / (2 * (n : ℝ)) := by field_simp; ring
    by_cases hr_lt : r < jStar
    · obtain ⟨_, _, hhi⟩ := hw_spec (jStar - r) (by omega)
      rw [show jStar - (jStar - r) = r by omega, ← hv_iter r (by omega)] at hhi
      have hjs_le : ((jStar - r : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
        have : ((jStar - r : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
          rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
          exact_mod_cast (by omega : jStar - r ≤ n - 1)
        exact mul_le_mul_of_nonneg_right this heps_pos.le
      linarith
    · rcases eq_or_lt_of_le (not_lt.mp hr_lt) with rfl | hr_gt
      · rw [hcj, hv_jStar]
        have hdiv : yMinus - ((-1 : ℤ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + yMinus := by
          push_cast; field_simp; ring
        rw [hdiv]
        linarith [h.yMinus_neg, show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
      · obtain ⟨_, hhi⟩ := hfwd (r - jStar) (by omega)
        rw [show jStar + (r - jStar) = r by omega] at hhi
        have hhi' := hhi (by omega : 1 ≤ r - jStar)
        have hsub_le : ((r - jStar - 1 : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
          have : ((r - jStar - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
            rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
            exact_mod_cast (by omega : r - jStar - 1 ≤ n - 1)
          exact mul_le_mul_of_nonneg_right this heps_pos.le
        have hgym_sub : 0 < g yMinus - yMinus := by linarith [(h.g_mem_Ioo yMinus).1, h.yMinus_neg]
        linarith
  have hv_lap : ∀ r ≤ n - 1,
      (rotationCellIndex k n r < 0 → F^[r] v ≤ yMinus) ∧
      (0 ≤ rotationCellIndex k n r → 1 / (2 * (n : ℝ)) < F^[r] v) := by
    intro r hr
    by_cases hr_lt : r < jStar
    · obtain ⟨_, hlo, hhi⟩ := hw_spec (jStar - r) (by omega)
      rw [show jStar - (jStar - r) = r by omega, ← hv_iter r (by omega)] at hlo hhi
      refine ⟨fun hneg ↦ ?_, fun hnonneg ↦ ?_⟩
      · have hne_neg1 : rotationCellIndex k n r ≠ -1 := fun h1 ↦ by
          have := huniq_jStar r (by omega) h1; omega
        have hcr_le := cell_div_le_neg_two_div hn_pos (by omega : rotationCellIndex k n r ≤ -2)
        have hjs_le : ((jStar - r : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
          have : ((jStar - r : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
            rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
            exact_mod_cast (by omega : jStar - r ≤ n - 1)
          exact mul_le_mul_of_nonneg_right this heps_pos.le
        have hdiv : (-2 : ℝ) / (n : ℝ) + 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) =
            -(1 / (2 * (n : ℝ))) := by field_simp; ring
        exact (by linarith [h.neg_half_inv_n_lt_yMinus] : F^[r] v < yMinus).le
      · have hcr_nonneg : 0 ≤ (rotationCellIndex k n r : ℝ) / (n : ℝ) :=
          div_nonneg (by exact_mod_cast hnonneg) hn_pos.le
        have : 0 ≤ (r : ℝ) * ε := by positivity
        linarith
    · rcases eq_or_lt_of_le (not_lt.mp hr_lt) with rfl | hr_gt
      · rw [hcj, hv_jStar]
        exact ⟨fun _ ↦ le_rfl, fun hnonneg ↦ by omega⟩
      · obtain ⟨hlo, hhi⟩ := hfwd (r - jStar) (by omega)
        rw [show jStar + (r - jStar) = r by omega] at hlo hhi
        have hhi' := hhi (by omega : 1 ≤ r - jStar)
        have hsub_le : ((r - jStar - 1 : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
          have : ((r - jStar - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
            rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
            exact_mod_cast (by omega : r - jStar - 1 ≤ n - 1)
          exact mul_le_mul_of_nonneg_right this heps_pos.le
        have hgym_sub : 0 < g yMinus - yMinus := by linarith [(h.g_mem_Ioo yMinus).1, h.yMinus_neg]
        have h32 : 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) = 3 / (2 * (n : ℝ)) := by field_simp; ring
        refine ⟨fun hneg ↦ ?_, fun hnonneg ↦ ?_⟩
        · have hne_neg1 : rotationCellIndex k n r ≠ -1 := fun h1 ↦ by
            have := huniq_jStar r (by omega) h1; omega
          have hcr_le := cell_div_le_neg_two_div hn_pos (by omega : rotationCellIndex k n r ≤ -2)
          have hdiv : (-2 : ℝ) / (n : ℝ) + 3 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := by
            field_simp; ring
          exact (by linarith [h.neg_half_inv_n_lt_yMinus] : F^[r] v < yMinus).le
        · have hcr_nonneg : 0 ≤ (rotationCellIndex k n r : ℝ) / (n : ℝ) :=
            div_nonneg (by exact_mod_cast hnonneg) hn_pos.le
          have : 0 ≤ ((n - r : ℕ) : ℝ) * ε := by positivity
          linarith
  have htele : ∀ m ≤ n,
      F^[m] v - (rotationCellIndex k n m : ℝ) / (n : ℝ) ≤
        v + (m : ℝ) * ε - (if jStar < m then g yMinus + ε else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Function.iterate_zero_apply, rotationCellIndex_zero h.k_pos hk_lt_n]
      simp
    | succ m ih =>
      intro hm
      have ih_m := ih (by omega)
      obtain ⟨hlap_neg, hlap_nonneg⟩ := hv_lap m (by omega)
      rw [Function.iterate_succ_apply']
      set x := F^[m] v
      have hdiff_step : F x - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) ≤
          (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) +
            (if m = jStar then -g yMinus else ε) := by
        by_cases hm_eq : m = jStar
        · subst hm_eq
          have hx_eq : x = yMinus := hv_jStar
          rw [hx_eq, ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)]
          have heq : F yMinus - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) =
              (yMinus - (rotationCellIndex k n m : ℝ) / (n : ℝ)) - g yMinus := by
            dsimp [F]; exact cell_step_sub_of_neg hn_pos hk_lt_n g m (by omega) yMinus
          rw [heq]
          exact le_of_eq (by ring)
        · rw [ite_eq_right_iff.mpr (fun heq ↦ (hm_eq heq).elim)]
          by_cases hneg : rotationCellIndex k n m < 0
          · have hx_le : x ≤ yMinus := hlap_neg hneg
            have hgx_pos : 0 < g x := (h.g_mem_Ioo x).1
            have heq : F x - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) =
                (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) - g x := by
              dsimp [F]; exact cell_step_sub_of_neg hn_pos hk_lt_n g m hneg x
            rw [heq]; linarith
          · have hnonneg : 0 ≤ rotationCellIndex k n m := not_lt.mp hneg
            have hx_gt : 1 / (2 * (n : ℝ)) < x := hlap_nonneg hnonneg
            have hgx_gt : 1 - ε < g x := h.one_sub_eps_lt_g x hx_gt
            have heq : F x - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) =
                (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) + (1 - g x) := by
              dsimp [F]; exact cell_step_sub_of_nonneg hn_pos hk_lt_n g m hnonneg x
            rw [heq]; linarith
      have hcast_m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast_m]
      split_ifs at ih_m hdiff_step ⊢
      all_goals try omega
      all_goals linarith
  have hFn_v : F^[n] v < v := by
    have ht := htele n le_rfl
    rw [rotationCellIndex_period_n h.k_pos h.k_lt_n h.coprime_kn,
      ite_eq_left_iff.mpr (by omega)] at ht
    simp only [Int.cast_zero, zero_div, sub_zero] at ht
    have hn_eq : (n : ℝ) * ε - (g yMinus + ε) = ((n - 1 : ℕ) : ℝ) * ε - g yMinus := by
      rw [nat_sub_one_cast_real (by omega : 1 ≤ n)]; ring
    linarith [h.c4_first]
  exact ⟨v, h.yPlus_lt_half_inv_n, hv_lo, hv_hi, hv_jStar, hFn_v, hv_lap, hv_cell_upper⟩

private lemma deriv_F_bounds_of_le_yMinus (h : IsRotationMimickingMap k n g yMinus yPlus ε)
    {x : ℝ} (hx : x ≤ yMinus) :
    0 ≤ deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x ∧
      deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x < 1 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact ⟨(h.deriv_F_Ioo_left hlt).1.le, (h.deriv_F_Ioo_left hlt).2⟩
  · rw [h.deriv_F, h.deriv_g_yMinus]
    norm_num

private lemma deriv_F_bounds_of_ge_yPlus (h : IsRotationMimickingMap k n g yMinus yPlus ε)
    {x : ℝ} (hx : yPlus ≤ x) :
    0 ≤ deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x ∧
      deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x < 1 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact ⟨(h.deriv_F_Ioo_right hlt).1.le, (h.deriv_F_Ioo_right hlt).2⟩
  · rw [h.deriv_F, h.deriv_g_yPlus]
    norm_num

private lemma strictMonoOn_image_Icc_and_Ioo {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hmono : StrictMonoOn φ (Set.Icc a b)) :
    φ '' Set.Icc a b = Set.Icc (φ a) (φ b) ∧ φ '' Set.Ioo a b = Set.Ioo (φ a) (φ b) := by
  refine ⟨?_, ?_⟩
  · refine Set.Subset.antisymm ?_ (intermediate_value_Icc hab hcont)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab) hx hx.1,
      hmono.monotoneOn hx (right_mem_Icc.mpr hab) hx.2⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1,
        hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab hcont ⟨hy.1.le, hy.2.le⟩
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
      · intro hxa
        subst hxa
        exact lt_irrefl _ hy.1
      · intro hxb
        subst hxb
        exact lt_irrefl _ hy.2

/-- Uniform cell-drift bound `|(F^[r] z - c_r / n) - z| < 1 / (2 * n)` for `0 ≤ r ≤ n` along
the periodic orbit in `[yPlus, v]`. -/
theorem periodic_orbit_cell_drift (h : IsRotationMimickingMap k n g yMinus yPlus ε)
    {jStar : ℕ} (hj1 : 1 ≤ jStar) (hj2 : jStar ≤ n - 1)
    (hcj : rotationCellIndex k n jStar = -1)
    {v z : ℝ} (hyp_lt : yPlus < 1 / (2 * (n : ℝ))) (hv_gt : 1 / (2 * (n : ℝ)) < v)
    (hz_mem : z ∈ Set.Icc yPlus v)
    (hz_fix : (intervalMap ((k : ℝ) / (n : ℝ)) g)^[n] z = z)
    (hlap_props : ∀ r ≤ n - 1,
      StrictMonoOn ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r]) (Set.Icc yPlus v) ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] '' Set.Icc yPlus v =
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ∧
      (rotationCellIndex k n r < 0 →
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ⊆ Set.Iic yMinus) ∧
      (0 ≤ rotationCellIndex k n r →
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ⊆ Set.Ici yPlus) ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v -
        (rotationCellIndex k n r : ℝ) / (n : ℝ) < 3 / (2 * (n : ℝ)))
    (hz_orbit_bounds : ∀ j < n,
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z ∈
        Set.Ioo ((k : ℝ) / (n : ℝ) - 1) ((k : ℝ) / (n : ℝ)) ∧
      (rotationCellIndex k n j < 0 →
        (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z < yMinus) ∧
      (0 ≤ rotationCellIndex k n j →
        yPlus < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z)) :
    ∀ r ≤ n,
      |((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] z -
        (rotationCellIndex k n r : ℝ) / (n : ℝ)) - z| < 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := h.n_pos
  have hn_ge1 : 1 ≤ n := lt_trans h.k_pos h.k_lt_n
  have hyp_lt_v : yPlus < v := hyp_lt.trans hv_gt
  have hdiv2 : (-2 : ℝ) / (n : ℝ) + 3 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := by field_simp; ring
  set F := intervalMap ((k : ℝ) / (n : ℝ)) g
  have hstep_bound : ∀ m : ℕ, 1 ≤ m → m ≤ n - 1 →
      |(F^[m + 1] z - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ)) -
        (F^[m] z - (rotationCellIndex k n m : ℝ) / (n : ℝ))| ≤
        if m = jStar then g yMinus else ε := by
    intro m hm1 hm2
    rw [Function.iterate_succ_apply']
    set x := F^[m] z
    by_cases hm_eq : m = jStar
    · subst hm_eq
      have hx_lt_ym : x < yMinus := (hz_orbit_bounds m (by omega)).2.1 (by omega)
      have hgx_pos : 0 < g x := (h.g_mem_Ioo x).1
      have hgx_lt : g x < g yMinus := h.strictMono_g hx_lt_ym
      rw [ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)]
      have heq : F x - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) -
          (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) = -g x := by
        change intervalMap ((k : ℝ) / (n : ℝ)) g x -
          (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) -
          (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) = -g x
        rw [cell_step_sub_of_neg hn_pos h.k_lt_n g m (by omega)]; ring
      rw [heq, abs_neg, abs_of_pos hgx_pos]
      exact hgx_lt.le
    · rw [ite_eq_right_iff.mpr (fun heq ↦ (hm_eq heq).elim)]
      by_cases hneg : rotationCellIndex k n m < 0
      · have hx_le_v : F^[m] z ≤ F^[m] v :=
          (hlap_props m hm2).1.monotoneOn hz_mem (right_mem_Icc.mpr hyp_lt_v.le) hz_mem.2
        have hm_lt_n : m < n := by omega
        have hj_lt_n : jStar < n := by omega
        have hne_neg1 : rotationCellIndex k n m ≠ -1 := fun h1 ↦ by
          have := rotationCellIndex_injOn h.coprime_kn hm_lt_n hj_lt_n (h1.trans hcj.symm)
          omega
        have hcr_le := cell_div_le_neg_two_div hn_pos (by omega : rotationCellIndex k n m ≤ -2)
        have hv_cell := (hlap_props m hm2).2.2.2.2
        have hx_lt_half : F^[m] z < -(1 / (2 * (n : ℝ))) := by linarith
        have hgx_pos : 0 < g x := (h.g_mem_Ioo x).1
        have hgx_lt : g x < ε := h.g_lt_eps x hx_lt_half
        have heq : F x - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) -
            (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) = -g x := by
          change intervalMap ((k : ℝ) / (n : ℝ)) g x -
            (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) -
            (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) = -g x
          rw [cell_step_sub_of_neg hn_pos h.k_lt_n g m hneg]; ring
        rw [heq, abs_neg, abs_of_pos hgx_pos]
        exact hgx_lt.le
      · have hnonneg : 0 ≤ rotationCellIndex k n m := not_lt.mp hneg
        have hu_le_x : F^[m] yPlus ≤ F^[m] z :=
          (hlap_props m hm2).1.monotoneOn (left_mem_Icc.mpr hyp_lt_v.le) hz_mem hz_mem.1
        have hu_gt_half : 1 / (2 * (n : ℝ)) < F^[m] yPlus :=
          ((h.yPlus_iterate_lap hm2).2 hnonneg).2 hm1
        have hx_gt_half : 1 / (2 * (n : ℝ)) < x := lt_of_lt_of_le hu_gt_half hu_le_x
        have hgx_gt : 1 - ε < g x := h.one_sub_eps_lt_g x hx_gt_half
        have hgx_lt1 : g x < 1 := (h.g_mem_Ioo x).2
        have heq : F x - (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) -
            (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) = 1 - g x := by
          change intervalMap ((k : ℝ) / (n : ℝ)) g x -
            (rotationCellIndex k n (m + 1) : ℝ) / (n : ℝ) -
            (x - (rotationCellIndex k n m : ℝ) / (n : ℝ)) = 1 - g x
          rw [cell_step_sub_of_nonneg hn_pos h.k_lt_n g m hnonneg]; ring
        rw [heq, abs_of_pos (by linarith)]
        linarith
  have hback_drift : ∀ d ≤ n - 1,
      |(F^[n - d] z - (rotationCellIndex k n (n - d) : ℝ) / (n : ℝ)) - z| ≤
        (if n - d ≤ jStar then g yMinus else 0) + (d : ℝ) * ε := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, rotationCellIndex_period_n h.k_pos h.k_lt_n h.coprime_kn,
        Int.cast_zero, zero_div, sub_zero, hz_fix, sub_self, abs_zero, Nat.cast_zero,
        zero_mul, add_zero]
      split_ifs
      · exact (h.g_mem_Ioo yMinus).1.le
      · exact le_rfl
    | succ d ih =>
      intro hd
      have ih_d := ih (by omega)
      set r := n - (d + 1)
      rw [show n - d = r + 1 by omega] at ih_d
      have hstep := hstep_bound r (by omega) (by omega)
      have htri : |(F^[r] z - (rotationCellIndex k n r : ℝ) / (n : ℝ)) - z| ≤
          |(F^[r + 1] z - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ)) - z| +
            |(F^[r + 1] z - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ)) -
              (F^[r] z - (rotationCellIndex k n r : ℝ) / (n : ℝ))| := by
        have heq : (F^[r] z - (rotationCellIndex k n r : ℝ) / (n : ℝ)) - z =
            ((F^[r + 1] z - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ)) - z) -
              ((F^[r + 1] z - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ)) -
                (F^[r] z - (rotationCellIndex k n r : ℝ) / (n : ℝ))) := by ring
        rw [heq]; exact abs_sub _ _
      rw [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring]
      split_ifs at ih_d hstep ⊢
      all_goals try omega
      all_goals linarith [(h.g_mem_Ioo yMinus).1, h.eps_pos]
  intro r hr
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [Function.iterate_zero_apply, rotationCellIndex_zero h.k_pos h.k_lt_n]
    simp only [Int.cast_zero, zero_div, sub_zero, sub_self, abs_zero]
    positivity
  · have hb := hback_drift (n - r) (by omega)
    rw [show n - (n - r) = r by omega] at hb
    have hsub_le : ((n - r : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε := by
      have : ((n - r : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← nat_sub_one_cast_real hn_ge1]; exact_mod_cast (by omega : n - r ≤ n - 1)
      exact mul_le_mul_of_nonneg_right this h.eps_pos.le
    have hgym_pos : 0 < g yMinus := (h.g_mem_Ioo yMinus).1
    have hc4 := h.c4_second
    have hym_neg := h.yMinus_neg
    split_ifs at hb
    all_goals linarith

/-- **Lemma 3.1 (`le`)**: for every $F \in \mathfrak{F}$, there exist $v > 1/(2n) > y_+$ and a
unique fixed point $z \in (y_+, v)$ of $F^n$ generating an attracting periodic orbit of minimal
period $n$ contained in $(b - 1, b)$ and in the first and third laps $(-\infty, y_-) \cup
(y_+, \infty)$, whose immediate basin contains both critical points $y_+$ and $y_-$. -/
theorem lemma_3_1_attracting_periodic_orbit
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let b := (k : ℝ) / (n : ℝ)
    let F := intervalMap b g
    ∃ v z : ℝ,
      yPlus < 1 / (2 * (n : ℝ)) ∧
      1 / (2 * (n : ℝ)) < v ∧
      z ∈ Set.Ioo yPlus v ∧
      (∀ r ≤ n - 1,
        StrictMonoOn (F^[r]) (Set.Icc yPlus v) ∧
        F^[r] '' Set.Icc yPlus v = Set.Icc (F^[r] yPlus) (F^[r] v) ∧
        (rotationCellIndex k n r < 0 → Set.Icc (F^[r] yPlus) (F^[r] v) ⊆ Set.Iic yMinus) ∧
        (0 ≤ rotationCellIndex k n r → Set.Icc (F^[r] yPlus) (F^[r] v) ⊆ Set.Ici yPlus) ∧
        F^[r] v - (rotationCellIndex k n r : ℝ) / (n : ℝ) < 3 / (2 * (n : ℝ))) ∧
      (∀ x ∈ Set.Ioo yPlus v, 0 < deriv (F^[n]) x ∧ deriv (F^[n]) x < 1) ∧
      (∀ x ∈ Set.Icc yPlus v, 0 ≤ deriv (F^[n]) x ∧ deriv (F^[n]) x < 1) ∧
      F^[n] z = z ∧
      (∀ z' ∈ Set.Icc yPlus v, F^[n] z' = z' → z' = z) ∧
      0 < deriv (F^[n]) z ∧
      deriv (F^[n]) z < 1 ∧
      (∀ i : ℕ, 1 ≤ i → i < n → F^[i] z ≠ z) ∧
      (∀ j < n,
        F^[j] z ∈ Set.Ioo (b - 1) b ∧
        (rotationCellIndex k n j < 0 → F^[j] z < yMinus) ∧
        (0 ≤ rotationCellIndex k n j → yPlus < F^[j] z)) ∧
      (∀ j < n, ∀ w ∈ Set.Icc (F^[j] yPlus) (F^[j] v),
        Tendsto (fun m : ℕ ↦ F^[m * n] w) atTop (𝓝 (F^[j] z))) ∧
      yPlus ∈ ⋃ j < n, Set.Icc (F^[j] yPlus) (F^[j] v) ∧
      yMinus ∈ ⋃ j < n, Set.Icc (F^[j] yPlus) (F^[j] v) := by
  intro b F
  obtain ⟨jStar, ⟨hj1, hj2, hcj⟩, _⟩ :=
    exists_unique_rotationCellIndex_eq_neg_one h.k_pos h.k_lt_n h.coprime_kn
  obtain ⟨v, hyp_lt, hv_gt, _, hv_jStar, hFn_v, hv_lap, hv_cell_upper⟩ :=
    h.exists_upper_orbit_endpoint hj1 hj2 hcj
  have hyp_lt_v : yPlus < v := hyp_lt.trans hv_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := h.n_pos
  have hn_ge1 : 1 ≤ n := lt_trans h.k_pos h.k_lt_n
  have hlap_both : ∀ r ≤ n - 1,
      (rotationCellIndex k n r < 0 →
        Set.Icc (F^[r] yPlus) (F^[r] v) ⊆ Set.Iic yMinus ∧
        Set.Ioo (F^[r] yPlus) (F^[r] v) ⊆ Set.Iio yMinus) ∧
      (0 ≤ rotationCellIndex k n r →
        Set.Icc (F^[r] yPlus) (F^[r] v) ⊆ Set.Ici yPlus ∧
        Set.Ioo (F^[r] yPlus) (F^[r] v) ⊆ Set.Ioi yPlus) := by
    intro r hr
    obtain ⟨hu_neg, hu_nonneg⟩ := h.yPlus_iterate_lap hr
    obtain ⟨hv_neg, hv_nonneg⟩ := hv_lap r hr
    refine ⟨fun hneg ↦ ?_, fun hnonneg ↦ ?_⟩
    · have h1 := hu_neg hneg
      have h2 := hv_neg hneg
      exact ⟨fun _ hx ↦ le_trans hx.2 h2, fun _ hx ↦ lt_of_lt_of_le hx.2 h2⟩
    · have h1 := hu_nonneg hnonneg
      exact ⟨fun _ hx ↦ le_trans h1.1 hx.1, fun _ hx ↦ lt_of_le_of_lt h1.1 hx.1⟩
  have hiter_props : ∀ r ≤ n,
      StrictMonoOn (F^[r]) (Set.Icc yPlus v) ∧
      F^[r] '' Set.Icc yPlus v = Set.Icc (F^[r] yPlus) (F^[r] v) ∧
      F^[r] '' Set.Ioo yPlus v = Set.Ioo (F^[r] yPlus) (F^[r] v) ∧
      (∀ x ∈ Set.Icc yPlus v, 0 ≤ deriv (F^[r]) x ∧ (1 ≤ r → deriv (F^[r]) x < 1)) ∧
      (∀ x ∈ Set.Ioo yPlus v, 0 < deriv (F^[r]) x ∧ (1 ≤ r → deriv (F^[r]) x < 1)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨strictMonoOn_id, Set.image_id _, Set.image_id _, ?_, ?_⟩
      · intro x _; simp
      · intro x _; simp
    | succ r ih =>
      intro hr
      obtain ⟨ih_mono, ih_Icc, ih_Ioo, ih_dIcc, ih_dIoo⟩ := ih (by omega)
      have hr_le : r ≤ n - 1 := by omega
      have hF_mono : StrictMonoOn F (Set.Icc (F^[r] yPlus) (F^[r] v)) := by
        by_cases hneg : rotationCellIndex k n r < 0
        · exact h.strictMonoOn_F_left.mono ((hlap_both r hr_le).1 hneg).1
        · exact h.strictMonoOn_F_right.mono ((hlap_both r hr_le).2 (not_lt.mp hneg)).1
      have hmono_succ : StrictMonoOn (F^[r + 1]) (Set.Icc yPlus v) := by
        simpa only [Function.iterate_succ'] using
          hF_mono.comp ih_mono (fun x hx ↦ ih_Icc ▸ Set.mem_image_of_mem _ hx)
      obtain ⟨hIcc_succ, hIoo_succ⟩ := strictMonoOn_image_Icc_and_Ioo hyp_lt_v.le
        (h.continuous_F.iterate (r + 1)).continuousOn hmono_succ
      have hd_step_Icc : ∀ x ∈ Set.Icc yPlus v,
          0 ≤ deriv F (F^[r] x) ∧ deriv F (F^[r] x) < 1 := by
        intro x hx
        have hmem : F^[r] x ∈ Set.Icc (F^[r] yPlus) (F^[r] v) := ih_Icc ▸ Set.mem_image_of_mem _ hx
        by_cases hneg : rotationCellIndex k n r < 0
        · exact h.deriv_F_bounds_of_le_yMinus (((hlap_both r hr_le).1 hneg).1 hmem)
        · exact h.deriv_F_bounds_of_ge_yPlus (((hlap_both r hr_le).2 (not_lt.mp hneg)).1 hmem)
      have hd_step_Ioo : ∀ x ∈ Set.Ioo yPlus v,
          0 < deriv F (F^[r] x) ∧ deriv F (F^[r] x) < 1 := by
        intro x hx
        have hmem : F^[r] x ∈ Set.Ioo (F^[r] yPlus) (F^[r] v) := ih_Ioo ▸ Set.mem_image_of_mem _ hx
        by_cases hneg : rotationCellIndex k n r < 0
        · exact h.deriv_F_Ioo_left (((hlap_both r hr_le).1 hneg).2 hmem)
        · exact h.deriv_F_Ioo_right (((hlap_both r hr_le).2 (not_lt.mp hneg)).2 hmem)
      have hchain : ∀ x : ℝ, deriv (F^[r + 1]) x = deriv F (F^[r] x) * deriv (F^[r]) x := by
        intro x
        rw [Function.iterate_succ']
        exact deriv_comp x (h.differentiable_F (F^[r] x)) (h.differentiable_F.iterate r x)
      refine ⟨hmono_succ, hIcc_succ, hIoo_succ, ?_, ?_⟩
      · intro x hx
        obtain ⟨hd1, hd2⟩ := hd_step_Icc x hx
        obtain ⟨ih1, ih2⟩ := ih_dIcc x hx
        have ih_le1 : deriv (F^[r]) x ≤ 1 := by
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · simp
          · exact (ih2 hr_pos).le
        rw [hchain x]
        exact ⟨mul_nonneg hd1 ih1, fun _ ↦ by nlinarith⟩
      · intro x hx
        obtain ⟨hd1, hd2⟩ := hd_step_Ioo x hx
        obtain ⟨ih1, ih2⟩ := ih_dIoo x hx
        have ih_le1 : deriv (F^[r]) x ≤ 1 := by
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · simp
          · exact (ih2 hr_pos).le
        rw [hchain x]
        exact ⟨mul_pos hd1 ih1, fun _ ↦ by nlinarith⟩
  obtain ⟨hFn_mono, _, _, hFn_dIcc, hFn_dIoo⟩ := hiter_props n le_rfl
  let ψ : ℝ → ℝ := fun x ↦ x - F^[n] x
  have hψ_cont : ContinuousOn ψ (Set.Icc yPlus v) :=
    (continuous_id.sub (h.continuous_F.iterate n)).continuousOn
  have hψ_u : ψ yPlus < 0 := sub_neg.mpr h.yPlus_lt_iterate_n
  have hψ_v : 0 < ψ v := sub_pos.mpr hFn_v
  obtain ⟨z, hz_mem, hz_eq0⟩ :=
    intermediate_value_Icc hyp_lt_v.le hψ_cont ⟨hψ_u.le, hψ_v.le⟩
  have hz_fix : F^[n] z = z := (sub_eq_zero.mp hz_eq0).symm
  have hz_Ioo : z ∈ Set.Ioo yPlus v :=
    ⟨lt_of_le_of_ne hz_mem.1 (by rintro rfl; linarith [h.yPlus_lt_iterate_n, hz_fix]),
     lt_of_le_of_ne hz_mem.2 (by rintro rfl; linarith [hFn_v, hz_fix])⟩
  have hz_uniq : ∀ z' ∈ Set.Icc yPlus v, F^[n] z' = z' → z' = z := by
    intro z' hz' hz'_fix
    by_contra hne
    have hcontra : ∀ a b' : ℝ, a ∈ Set.Icc yPlus v → b' ∈ Set.Icc yPlus v →
        a < b' → F^[n] a = a → F^[n] b' = b' → False := by
      intro a b' ha hb' hab hFa hFb
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (F^[n]) hab
        (h.continuous_F.iterate n).continuousOn
        (fun x _ ↦ (h.differentiable_F.iterate n x).differentiableWithinAt)
      have hξ_Ioo : ξ ∈ Set.Ioo yPlus v :=
        ⟨lt_of_le_of_lt ha.1 hξ.1, lt_of_lt_of_le hξ.2 hb'.2⟩
      rw [hFa, hFb, div_self (sub_ne_zero.mpr hab.ne')] at hslope
      linarith [(hFn_dIoo ξ hξ_Ioo).2 hn_ge1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra z' z hz' hz_mem hlt hz'_fix hz_fix
    · exact hcontra z z' hz_mem hz' hgt hz_fix hz'_fix
  obtain ⟨hz_dpos, hz_dlt1⟩ := hFn_dIoo z hz_Ioo
  have hlap_props : ∀ r ≤ n - 1,
      StrictMonoOn (F^[r]) (Set.Icc yPlus v) ∧
      F^[r] '' Set.Icc yPlus v = Set.Icc (F^[r] yPlus) (F^[r] v) ∧
      (rotationCellIndex k n r < 0 → Set.Icc (F^[r] yPlus) (F^[r] v) ⊆ Set.Iic yMinus) ∧
      (0 ≤ rotationCellIndex k n r → Set.Icc (F^[r] yPlus) (F^[r] v) ⊆ Set.Ici yPlus) ∧
      F^[r] v - (rotationCellIndex k n r : ℝ) / (n : ℝ) < 3 / (2 * (n : ℝ)) := by
    intro r hr
    obtain ⟨hmono_r, hIcc_r, _, _, _⟩ := hiter_props r (by omega)
    exact ⟨hmono_r, hIcc_r, fun hneg ↦ ((hlap_both r hr).1 hneg).1,
      fun hnonneg ↦ ((hlap_both r hr).2 hnonneg).1, hv_cell_upper r hr⟩
  have hz_orbit_bounds : ∀ j < n,
      F^[j] z ∈ Set.Ioo (b - 1) b ∧
      (rotationCellIndex k n j < 0 → F^[j] z < yMinus) ∧
      (0 ≤ rotationCellIndex k n j → yPlus < F^[j] z) := by
    intro j hj
    obtain ⟨_, _, hIoo_j, _, _⟩ := hiter_props j (by omega)
    have hzj_Ioo : F^[j] z ∈ Set.Ioo (F^[j] yPlus) (F^[j] v) :=
      hIoo_j ▸ Set.mem_image_of_mem _ hz_Ioo
    have hzj_gt_bm1 : b - 1 < F^[j] z := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hb_lt1 : b < 1 := h.b_mem_Ioo.2
        rw [Function.iterate_zero_apply]
        linarith [hz_Ioo.1, h.yPlus_pos]
      · obtain ⟨hu_lo, _⟩ := h.yPlus_iterate_cell_bounds hj_pos (by omega)
        have hsub_le := nat_mul_eps_le_sub_one hn_ge1 (by omega : j - 1 ≤ n - 1) h.eps_pos.le
        have hcell_pos : 0 < F^[j] yPlus - (rotationCellIndex k n j : ℝ) / (n : ℝ) := by
          linarith [h.c3_first, h.yPlus_pos]
        obtain ⟨hc_lo, _⟩ := rotationCellIndex_bounds h.k_pos h.k_lt_n j
        have hbm1_le : b - 1 ≤ (rotationCellIndex k n j : ℝ) / (n : ℝ) := by
          have : ((k : ℤ) - (n : ℤ) : ℝ) ≤ (rotationCellIndex k n j : ℝ) := by exact_mod_cast hc_lo
          have hdiv : ((k : ℤ) - (n : ℤ) : ℝ) / (n : ℝ) = b - 1 := by
            dsimp [b]; push_cast; field_simp
          rw [← hdiv]
          exact div_le_div_of_nonneg_right this hn_pos.le
        linarith [hzj_Ioo.1]
    have hzj_lt_b : F^[j] z < b := by
      have hper_j : F^[n] (F^[j] z) = F^[j] z := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz_fix]
      have hmem_Icc : F^[j] z ∈ Set.Icc (b - 1) b :=
        Dynamics.periodicPt_mem_Icc h.continuous_F h.mapsTo_Icc
          (fun _ hz' ↦ h.left_trapping hz') (fun _ hz' ↦ h.right_trapping hz') hn_ge1 hper_j
      have hF_lt_b : ∀ x ∈ Set.Icc (b - 1) b, F x < b := by
        intro x hx
        have hF_ym : F yMinus < b := by
          have : 0 < g yMinus := (h.g_mem_Ioo yMinus).1
          dsimp [F, b]; linarith [h.yMinus_neg]
        rcases le_or_gt x yMinus with hx1 | hx2
        · exact lt_of_le_of_lt
            (h.strictMonoOn_F_left.monotoneOn hx1 le_rfl hx1) hF_ym
        · rcases le_or_gt x yPlus with hx3 | hx4
          · have hym_lt_yp : yMinus < yPlus := h.yMinus_neg.trans h.yPlus_pos
            exact lt_of_le_of_lt
              (h.strictAntiOn_F_mid.antitoneOn ⟨le_rfl, hym_lt_yp.le⟩ ⟨hx2.le, hx3⟩ hx2.le) hF_ym
          · have hFb : F b < b := (h.right_trapping le_rfl).2
            exact lt_of_le_of_lt
              (h.strictMonoOn_F_right.monotoneOn hx4.le h.yPlus_lt.le hx.2) hFb
      have hprev_mem : F^[n - 1] (F^[j] z) ∈ Set.Icc (b - 1) b :=
        h.mapsTo_Icc.iterate (n - 1) hmem_Icc
      have hsucc_eq : F (F^[n - 1] (F^[j] z)) = F^[j] z := by
        rw [← Function.iterate_succ_apply' F (n - 1) (F^[j] z), Nat.succ_eq_add_one,
          Nat.sub_add_cancel hn_ge1, hper_j]
      exact hsucc_eq ▸ hF_lt_b _ hprev_mem
    exact ⟨⟨hzj_gt_bm1, hzj_lt_b⟩, fun hneg ↦ ((hlap_both j (by omega)).1 hneg).2 hzj_Ioo,
      fun hnonneg ↦ ((hlap_both j (by omega)).2 hnonneg).2 hzj_Ioo⟩
  have hz_drift := h.periodic_orbit_cell_drift hj1 hj2 hcj hyp_lt hv_gt hz_mem hz_fix
    hlap_props hz_orbit_bounds
  have hz_min_per : ∀ i : ℕ, 1 ≤ i → i < n → F^[i] z ≠ z := by
    intro i hi1 hi2 heq
    have hne0 := rotationCellIndex_ne_zero h.k_pos h.k_lt_n h.coprime_kn hi1 (by omega)
    have hd := hz_drift i (by omega)
    rw [heq] at hd
    have habs_eq : |(z - (rotationCellIndex k n i : ℝ) / (n : ℝ)) - z| =
        |(rotationCellIndex k n i : ℝ)| / (n : ℝ) := by
      have : (z - (rotationCellIndex k n i : ℝ) / (n : ℝ)) - z =
          -((rotationCellIndex k n i : ℝ) / (n : ℝ)) := by ring
      rw [this, abs_neg, abs_div, abs_of_pos hn_pos]
    rw [habs_eq, div_lt_div_iff₀ hn_pos (by positivity)] at hd
    have hge1 : (1 : ℝ) ≤ |(rotationCellIndex k n i : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne0
    nlinarith
  have hconv_Icc : ∀ x ∈ Set.Icc yPlus v,
      Tendsto (fun m : ℕ ↦ (F^[n])^[m] x) atTop (𝓝 z) := by
    intro x hx
    have hFn_cont : Continuous (F^[n]) := h.continuous_F.iterate n
    have hlim_fix : ∀ (u_seq : ℕ → ℝ) (L : ℝ),
        (∀ m : ℕ, u_seq m ∈ Set.Icc yPlus v) →
        Tendsto u_seq atTop (𝓝 L) →
        Tendsto (fun m : ℕ ↦ u_seq (m + 1)) atTop (𝓝 (F^[n] L)) →
        Tendsto u_seq atTop (𝓝 z) := by
      intro u_seq L hmem htend htend_succ
      have hL_mem : L ∈ Set.Icc yPlus v :=
        isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall hmem)
      have hL_fix : F^[n] L = L :=
        tendsto_nhds_unique htend_succ ((tendsto_add_atTop_iff_nat 1).mpr htend)
      rwa [hz_uniq L hL_mem hL_fix] at htend
    have hlt_z : ∀ y ∈ Set.Ico yPlus z, y < F^[n] y := by
      intro y hy
      by_contra hle
      obtain ⟨z', hz'_mem, hz'_eq0⟩ :=
        intermediate_value_Icc hy.1 (hψ_cont.mono (fun t ht ↦
          ⟨ht.1, le_trans ht.2 (le_trans hy.2.le hz_Ioo.2.le)⟩))
          ⟨hψ_u.le, sub_nonneg.mpr (not_lt.mp hle)⟩
      have hz'_eq :=
        hz_uniq z' ⟨hz'_mem.1, le_trans hz'_mem.2 (le_trans hy.2.le hz_Ioo.2.le)⟩
          (sub_eq_zero.mp hz'_eq0).symm
      linarith [hz'_mem.2, hy.2]
    have hgt_z : ∀ y ∈ Set.Ioc z v, F^[n] y < y := by
      intro y hy
      by_contra hle
      obtain ⟨z', hz'_mem, hz'_eq0⟩ :=
        intermediate_value_Icc hy.2 (hψ_cont.mono (fun t ht ↦
          ⟨le_trans hz_Ioo.1.le (le_trans hy.1.le ht.1), ht.2⟩))
          ⟨sub_nonpos.mpr (not_lt.mp hle), hψ_v.le⟩
      have hz'_eq := hz_uniq z'
        ⟨le_trans hz_Ioo.1.le (le_trans hy.1.le hz'_mem.1), hz'_mem.2⟩ (sub_eq_zero.mp hz'_eq0).symm
      linarith [hz'_mem.1, hy.1]
    rcases lt_trichotomy x z with hxz | rfl | hzx
    · have horb_step : ∀ m : ℕ,
          (F^[n])^[m] x ∈ Set.Ico yPlus z ∧ (F^[n])^[m] x < (F^[n])^[m + 1] x := by
        intro m
        induction m with
        | zero =>
          refine ⟨⟨hx.1, hxz⟩, ?_⟩
          rw [Function.iterate_zero_apply, Function.iterate_one]; exact hlt_z x ⟨hx.1, hxz⟩
        | succ m ihm =>
          obtain ⟨hm_mem, hm_lt⟩ := ihm
          have hm1_mem : (F^[n])^[m + 1] x ∈ Set.Ico yPlus z := by
            refine ⟨le_trans hm_mem.1 hm_lt.le, ?_⟩
            rw [Function.iterate_succ_apply', ← hz_fix]
            exact hFn_mono ⟨hm_mem.1, le_trans hm_mem.2.le hz_Ioo.2.le⟩ hz_mem hm_mem.2
          exact ⟨hm1_mem, by simpa only [Function.iterate_succ_apply'] using hlt_z _ hm1_mem⟩
      have hmono_seq : StrictMono (fun m : ℕ ↦ (F^[n])^[m] x) :=
        strictMono_nat_of_lt_succ fun m ↦ (horb_step m).2
      have hbdd : BddAbove (Set.range (fun m : ℕ ↦ (F^[n])^[m] x)) :=
        ⟨z, by rintro _ ⟨m, rfl⟩; exact (horb_step m).1.2.le⟩
      have htend := tendsto_atTop_ciSup hmono_seq.monotone hbdd
      exact hlim_fix _ _
        (fun m ↦ ⟨(horb_step m).1.1, le_trans (horb_step m).1.2.le hz_mem.2⟩) htend
        ((hFn_cont.continuousAt.tendsto.comp htend).congr fun m ↦
          (Function.iterate_succ_apply' (F^[n]) m x).symm)
    · simp only [Function.iterate_fixed hz_fix]; exact tendsto_const_nhds
    · have horb_step : ∀ m : ℕ,
          (F^[n])^[m] x ∈ Set.Ioc z v ∧ (F^[n])^[m + 1] x < (F^[n])^[m] x := by
        intro m
        induction m with
        | zero =>
          refine ⟨⟨hzx, hx.2⟩, ?_⟩
          rw [Function.iterate_zero_apply, Function.iterate_one]; exact hgt_z x ⟨hzx, hx.2⟩
        | succ m ihm =>
          obtain ⟨hm_mem, hm_lt⟩ := ihm
          have hm1_mem : (F^[n])^[m + 1] x ∈ Set.Ioc z v := by
            refine ⟨?_, le_trans hm_lt.le hm_mem.2⟩
            rw [Function.iterate_succ_apply', ← hz_fix]
            exact hFn_mono hz_mem ⟨le_trans hz_Ioo.1.le hm_mem.1.le, hm_mem.2⟩ hm_mem.1
          exact ⟨hm1_mem, by simpa only [Function.iterate_succ_apply'] using hgt_z _ hm1_mem⟩
      have hanti_seq : StrictAnti (fun m : ℕ ↦ (F^[n])^[m] x) :=
        strictAnti_nat_of_succ_lt fun m ↦ (horb_step m).2
      have hbdd : BddBelow (Set.range (fun m : ℕ ↦ (F^[n])^[m] x)) :=
        ⟨z, by rintro _ ⟨m, rfl⟩; exact (horb_step m).1.1.le⟩
      have htend := tendsto_atTop_ciInf hanti_seq.antitone hbdd
      exact hlim_fix _ _
        (fun m ↦ ⟨le_trans hz_mem.1 (horb_step m).1.1.le, (horb_step m).1.2⟩) htend
        ((hFn_cont.continuousAt.tendsto.comp htend).congr fun m ↦
          (Function.iterate_succ_apply' (F^[n]) m x).symm)
  have hconv_images : ∀ j < n, ∀ w ∈ Set.Icc (F^[j] yPlus) (F^[j] v),
      Tendsto (fun m : ℕ ↦ F^[m * n] w) atTop (𝓝 (F^[j] z)) := by
    intro j hj w hw
    have hw_img : w ∈ F^[j] '' Set.Icc yPlus v := by rwa [(hiter_props j (by omega)).2.1]
    obtain ⟨x, hx, rfl⟩ := hw_img
    have hcomm : ∀ m : ℕ, F^[m * n] (F^[j] x) = F^[j] ((F^[n])^[m] x) := fun m ↦ by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
        mul_comm m n, Function.iterate_mul]
    exact ((h.continuous_F.iterate j).continuousAt.tendsto.comp (hconv_Icc x hx)).congr
      fun m ↦ (hcomm m).symm
  have hyPlus_basin : yPlus ∈ ⋃ j < n, Set.Icc (F^[j] yPlus) (F^[j] v) := by
    refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
    simpa using left_mem_Icc.mpr hyp_lt_v.le
  have hyMinus_basin : yMinus ∈ ⋃ j < n, Set.Icc (F^[j] yPlus) (F^[j] v) := by
    refine Set.mem_iUnion.mpr ⟨jStar, Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
    rw [← hv_jStar]
    exact right_mem_Icc.mpr ((hiter_props jStar (by omega)).1.monotoneOn
      (left_mem_Icc.mpr hyp_lt_v.le) (right_mem_Icc.mpr hyp_lt_v.le) hyp_lt_v.le)
  exact ⟨v, z, hyp_lt, hv_gt, hz_Ioo, hlap_props,
    fun x hx ↦ ⟨(hFn_dIoo x hx).1, (hFn_dIoo x hx).2 hn_ge1⟩,
    fun x hx ↦ ⟨(hFn_dIcc x hx).1, (hFn_dIcc x hx).2 hn_ge1⟩,
    hz_fix, hz_uniq, hz_dpos, hz_dlt1 hn_ge1, hz_min_per, hz_orbit_bounds,
    hconv_images, hyPlus_basin, hyMinus_basin⟩

end IsRotationMimickingMap

end Papers.arxiv_2411_01495
