module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.MonotoneOscillation
public import Papers.arxiv_2403_09584.OscillatoryIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Oscillatory Bounds under Finite Zero Counts and Bounded Zero Intervals

1D oscillatory cancellation bounds for $C^2$ functions against `oscKernel k x` when the zeros of
$g$ and $g'$ are either finite (`ncard` bound) or covered by a bounded number of open intervals of
bounded total length (`InBoundedIntervals`). Supports Lemmas `normal`, `quasinormal`, `normal1`,
`quasinormal1`, `normal4`, `normal4quasi`, `normal5`, and `normal5quasi` of Tristram de Piro,
*Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`).

## Main declarations

* `Papers.«arxiv-2403.09584».norm_intervalIntegral_oscKernel_le_of_ncard_zeros`,
  `Papers.«arxiv-2403.09584».norm_integral_oscKernel_le_of_ncard_zeros`: oscillatory bounds under
  finite zero counts of $g$ and $g'$.
* `Papers.«arxiv-2403.09584».norm_intervalIntegral_oscKernel_le_of_inBoundedIntervals`,
  `Papers.«arxiv-2403.09584».norm_integral_oscKernel_le_of_inBoundedIntervals`: oscillatory bounds
  when zeros of $g$ and $g'$ lie in at most $S$ open intervals of total length $\le L$.
-/

open Filter MeasureTheory Set Topology

public section

namespace Papers.arxiv_2403_09584

private lemma monotone_or_antitone_of_deriv_ne_zero {g : ℝ → ℝ} {u v : ℝ}
    (hg_cont : ContinuousOn g (Icc u v))
    (hg_diff : ∀ x ∈ Ioo u v, DifferentiableAt ℝ g x)
    (hderiv_cont : ContinuousOn (deriv g) (Ioo u v))
    (hnonzero : ∀ x ∈ Ioo u v, deriv g x ≠ 0) :
    MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v) := by
  by_cases hpos : ∀ x ∈ Ioo u v, 0 < deriv g x
  · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Icc u v) hg_cont ?_ ?_)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_diff x hx).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hpos x hx).le
  by_cases hneg : ∀ x ∈ Ioo u v, deriv g x < 0
  · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Icc u v) hg_cont ?_ ?_)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_diff x hx).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hneg x hx).le
  push Not at hpos hneg
  obtain ⟨x₁, hx₁, hx₁_le⟩ := hpos
  obtain ⟨x₂, hx₂, hx₂_ge⟩ := hneg
  have hx₁_lt : deriv g x₁ < 0 := lt_of_le_of_ne hx₁_le (hnonzero x₁ hx₁)
  have hx₂_gt : 0 < deriv g x₂ := lt_of_le_of_ne hx₂_ge (hnonzero x₂ hx₂).symm
  exfalso
  rcases le_total x₁ x₂ with hx12 | hx21
  · have hsub : Icc x₁ x₂ ⊆ Ioo u v := fun x hx ↦ ⟨hx₁.1.trans_le hx.1, hx.2.trans_lt hx₂.2⟩
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hx12 (hderiv_cont.mono hsub)
      ⟨hx₁_lt.le, hx₂_gt.le⟩
    exact hnonzero x₀ (hsub hx₀_mem) hx₀_eq
  · have hsub : Icc x₂ x₁ ⊆ Ioo u v := fun x hx ↦ ⟨hx₂.1.trans_le hx.1, hx.2.trans_lt hx₁.2⟩
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hx21 (hderiv_cont.mono hsub)
      ⟨hx₁_lt.le, hx₂_gt.le⟩
    exact hnonzero x₀ (hsub hx₀_mem) hx₀_eq

private lemma list_sort_strict_getElem {l : List ℝ} (hpair : l.Pairwise (· ≤ ·))
    (hnodup : l.Nodup) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l[i] < l[j] :=
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpair i j (hij.trans hj) hj hij)
    fun heq ↦ (Nat.ne_of_lt hij) ((hnodup.getElem_inj_iff).mp heq)

private lemma intervalIntegrable_ofReal_mul_oscKernel_of_continuousOn {g : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hg : ContinuousOn g (Icc u v)) (k : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (g x : ℂ) * oscKernel k x) volume u v :=
  ((Complex.continuous_ofReal.comp_continuousOn hg).intervalIntegrable_of_Icc huv).mul_continuousOn
    (continuous_oscKernel k).continuousOn

private lemma norm_intervalIntegral_oscKernel_le_of_avoiding_finite
    {g : ℝ → ℝ} {a b k M : ℝ} {Z : Set ℝ} {N : ℕ}
    (hk : k ≠ 0) (hab : a ≤ b) (hM : 0 ≤ M)
    (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g x| ≤ M)
    (hZ_sub : Z ⊆ Ioo a b)
    (hZ_fin : Z.Finite)
    (hZ_card : Z.ncard ≤ N)
    (hderiv_zero : ∀ x ∈ Ioo a b, deriv g x = 0 → x ∈ Z) :
    ‖∫ x in a..b, (g x : ℂ) * oscKernel k x‖ ≤
      ((N + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) := by
  let s : Finset ℝ := hZ_fin.toFinset
  have hs_card : s.card ≤ N := by rwa [← Set.ncard_eq_toFinset_card Z hZ_fin]
  let l : List ℝ := s.sort (· ≤ ·)
  have hl_len : l.length = s.card := Finset.length_sort _
  have hl_pair : l.Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hl_nodup : l.Nodup := Finset.sort_nodup s (· ≤ ·)
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ Z := fun _ ↦ by
    rw [Finset.mem_sort, Set.Finite.mem_toFinset]
  let p : ℕ → ℝ := fun i ↦
    match i with
    | 0 => a
    | j + 1 => if h : j < l.length then l[j] else b
  have hp0 : p 0 = a := rfl
  have hp_last : p (l.length + 1) = b := by simp [p]
  have hp_mem : ∀ i ≤ l.length + 1, p i ∈ Icc a b := by
    intro i _
    cases i with
    | zero => exact ⟨le_rfl, hab⟩
    | succ j =>
      dsimp [p]; split_ifs with hj
      · exact Ioo_subset_Icc_self (hZ_sub ((hl_mem _).mp (List.getElem_mem hj)))
      · exact ⟨hab, le_rfl⟩
  have hp_mono : ∀ i ≤ l.length, p i ≤ p (i + 1) := by
    intro i hi
    cases i with
    | zero =>
      dsimp [p]; split_ifs with h0
      · exact (hZ_sub ((hl_mem _).mp (List.getElem_mem h0))).1.le
      · exact hab
    | succ j =>
      dsimp [p]; rw [dite_eq_left (Nat.lt_of_succ_le hi)]; split_ifs with hj1
      · exact (list_sort_strict_getElem hl_pair hl_nodup (Nat.lt_succ_self j) hj1).le
      · exact (hZ_sub ((hl_mem _).mp (List.getElem_mem (Nat.lt_of_succ_le hi)))).2.le
  have hp_avoid : ∀ i ≤ l.length, ∀ x ∈ Ioo (p i) (p (i + 1)), deriv g x ≠ 0 := by
    intro i hi x hx hdx
    have hx_ab : x ∈ Ioo a b :=
      ⟨(hp_mem i (by omega)).1.trans_lt hx.1, hx.2.trans_le (hp_mem (i + 1) (by omega)).2⟩
    obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp ((hl_mem x).mpr (hderiv_zero x hx_ab hdx))
    rcases lt_or_ge j i with hji | hij
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hi' : i' < l.length := by omega
      have hpi : p (i' + 1) = l[i'] := dite_eq_left hi'
      have hle : l[j] ≤ l[i'] := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hji) with rfl | hlt
        · exact le_rfl
        · exact (list_sort_strict_getElem hl_pair hl_nodup hlt hi').le
      linarith [hx.1, hpi, hxj]
    · have hi_lt : i < l.length := lt_of_le_of_lt hij hj
      have hpi1 : p (i + 1) = l[i] := dite_eq_left hi_lt
      have hle : l[i] ≤ l[j] := by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (list_sort_strict_getElem hl_pair hl_nodup hlt hj).le
      linarith [hx.2, hpi1, hxj]
  have hderiv_cont_ab : ContinuousOn (deriv g) (Ioo a b) :=
    ((hg.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).continuousOn
  have hpiece : ∀ i ≤ l.length,
      ‖∫ x in p i..p (i + 1), (g x : ℂ) * oscKernel k x‖ ≤ 4 * Real.pi * M / |k| := by
    intro i hi
    have hsub : Icc (p i) (p (i + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (hp_mem i (by omega)).1 (hp_mem (i + 1) (by omega)).2
    have hsub_oo : Ioo (p i) (p (i + 1)) ⊆ Ioo a b := fun x hx ↦
      ⟨(hp_mem i (by omega)).1.trans_lt hx.1, hx.2.trans_le (hp_mem (i + 1) (by omega)).2⟩
    have hdiff_on : ∀ x ∈ Ioo (p i) (p (i + 1)), ContDiffAt ℝ 2 g x := fun x hx ↦
      (hg x (Ioo_subset_Icc_self (hsub_oo hx))).contDiffAt
        (Icc_mem_nhds (hsub_oo hx).1 (hsub_oo hx).2)
    have hmono_piece := monotone_or_antitone_of_deriv_ne_zero (hg.continuousOn.mono hsub)
      (fun x hx ↦ (hdiff_on x hx).differentiableAt (by norm_num))
      (hderiv_cont_ab.mono hsub_oo)
      (hp_avoid i hi)
    exact norm_intervalIntegral_oscKernel_le_of_monotone hk (hp_mono i hi) hM hmono_piece
      fun x hx ↦ hbnd x (hsub hx)
  have hsum_eq : ∑ i ∈ Finset.range (l.length + 1),
      ∫ x in p i..p (i + 1), (g x : ℂ) * oscKernel k x =
      ∫ x in a..b, (g x : ℂ) * oscKernel k x := by
    rw [← hp0, ← hp_last]
    refine intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦ ?_
    have hi' : i ≤ l.length := Nat.lt_succ_iff.mp hi
    have hsub : Icc (p i) (p (i + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (hp_mem i (by omega)).1 (hp_mem (i + 1) (by omega)).2
    exact intervalIntegrable_ofReal_mul_oscKernel_of_continuousOn
      (hp_mono i hi') (hg.continuousOn.mono hsub) k
  rw [← hsum_eq]
  have hB_nonneg : 0 ≤ 4 * Real.pi * M / |k| := by positivity
  calc
    ‖∑ i ∈ Finset.range (l.length + 1), ∫ x in p i..p (i + 1), (g x : ℂ) * oscKernel k x‖ ≤
        ∑ i ∈ Finset.range (l.length + 1),
          ‖∫ x in p i..p (i + 1), (g x : ℂ) * oscKernel k x‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (l.length + 1), (4 * Real.pi * M / |k|) :=
        Finset.sum_le_sum fun i hi ↦ hpiece i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = ((l.length + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) := by simp
    _ ≤ ((N + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hB_nonneg

/-- Finite-interval oscillatory integral bound when $g$ and $g'$ have at most $N_1$ and $N_2$
zeros in $(a, b)$. -/
theorem norm_intervalIntegral_oscKernel_le_of_ncard_zeros
    {g : ℝ → ℝ} {a b k M : ℝ} {N₁ N₂ : ℕ}
    (hk : k ≠ 0) (hab : a ≤ b) (hM : 0 ≤ M)
    (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g x| ≤ M)
    (hfin₁ : {x ∈ Ioo a b | g x = 0}.Finite)
    (hcard₁ : {x ∈ Ioo a b | g x = 0}.ncard ≤ N₁)
    (hfin₂ : {x ∈ Ioo a b | deriv g x = 0}.Finite)
    (hcard₂ : {x ∈ Ioo a b | deriv g x = 0}.ncard ≤ N₂) :
    ‖∫ x in a..b, (g x : ℂ) * oscKernel k x‖ ≤
      ((N₁ + N₂ + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) := by
  exact norm_intervalIntegral_oscKernel_le_of_avoiding_finite hk hab hM hg hbnd
    (by rintro x (hx | hx) <;> exact hx.1) (hfin₁.union hfin₂)
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add hcard₁ hcard₂))
    (fun x hx hdx ↦ Or.inr ⟨hx, hdx⟩)

/-- Full-line oscillatory integral bound when $g$ and $g'$ have at most $N_1$ and $N_2$ zeros
on $\mathbb{R}$. -/
theorem norm_integral_oscKernel_le_of_ncard_zeros
    {g : ℝ → ℝ} {k M : ℝ} {N₁ N₂ : ℕ}
    (hk : k ≠ 0) (hM : 0 ≤ M)
    (hg : ContDiff ℝ 2 g)
    (hint : Integrable g)
    (hbnd : ∀ x : ℝ, |g x| ≤ M)
    (hfin₁ : {x : ℝ | g x = 0}.Finite)
    (hcard₁ : {x : ℝ | g x = 0}.ncard ≤ N₁)
    (hfin₂ : {x : ℝ | deriv g x = 0}.Finite)
    (hcard₂ : {x : ℝ | deriv g x = 0}.ncard ≤ N₂) :
    ‖∫ x : ℝ, (g x : ℂ) * oscKernel k x‖ ≤
      ((N₁ + N₂ + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) := by
  have htend :
      Tendsto (fun r : ℝ ↦ ‖∫ x in (-r)..r, (g x : ℂ) * oscKernel k x‖) atTop
        (𝓝 ‖∫ x : ℝ, (g x : ℂ) * oscKernel k x‖) :=
    (intervalIntegral_tendsto_integral (integrable_ofReal_mul_oscKernel hint k)
      tendsto_neg_atTop_atBot tendsto_id).norm
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hsub₁ : {x ∈ Ioo (-r) r | g x = 0} ⊆ {x : ℝ | g x = 0} := fun _ hx ↦ hx.2
  have hsub₂ : {x ∈ Ioo (-r) r | deriv g x = 0} ⊆ {x : ℝ | deriv g x = 0} := fun _ hx ↦ hx.2
  exact norm_intervalIntegral_oscKernel_le_of_ncard_zeros hk (by linarith) hM hg.contDiffOn
    (fun x _ ↦ hbnd x) (hfin₁.subset hsub₁)
    ((Set.ncard_le_ncard hsub₁ hfin₁).trans hcard₁)
    (hfin₂.subset hsub₂)
    ((Set.ncard_le_ncard hsub₂ hfin₂).trans hcard₂)

private lemma intervalIntegral_oscKernel_norm_le_mul_length {g : ℝ → ℝ} {u v k M : ℝ}
    (huv : u ≤ v) (hg : ContinuousOn g (Icc u v))
    (hbnd : ∀ x ∈ Icc u v, |g x| ≤ M) :
    ‖∫ x in u..v, (g x : ℂ) * oscKernel k x‖ ≤ M * (v - u) := by
  have hint_prod := intervalIntegrable_ofReal_mul_oscKernel_of_continuousOn huv hg k
  calc
    ‖∫ x in u..v, (g x : ℂ) * oscKernel k x‖ ≤
        ∫ x in u..v, ‖(g x : ℂ) * oscKernel k x‖ :=
      intervalIntegral.norm_integral_le_integral_norm huv
    _ ≤ ∫ _ in u..v, M := by
      refine intervalIntegral.integral_mono_on huv hint_prod.norm intervalIntegrable_const ?_
      intro x hx; simp [norm_oscKernel, hbnd x hx]
    _ = M * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Finite-interval oscillatory bound when the zeros of $g$ and $g'$ in $(a, b)$ lie in at most
$S$ open intervals of total length at most $L$. -/
theorem norm_intervalIntegral_oscKernel_le_of_inBoundedIntervals
    {g : ℝ → ℝ} {a b k M L : ℝ} {S : ℕ}
    (hk : k ≠ 0) (hab : a ≤ b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g x| ≤ M)
    (hintv : InBoundedIntervals S L
      ({x ∈ Ioo a b | g x = 0} ∪ {x ∈ Ioo a b | deriv g x = 0})) :
    ‖∫ x in a..b, (g x : ℂ) * oscKernel k x‖ ≤
      (((S + 1 : ℕ) : ℝ) * (4 * Real.pi / |k|) + L) * M := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  obtain ⟨n, u, v, hnS, huv, hlen_sum, hcov⟩ :
      ∃ (n : ℕ) (u v : Fin n → ℝ), n ≤ S ∧ (∀ i, u i ≤ v i) ∧
        (∑ i, (v i - u i)) ≤ L ∧
        ({x ∈ Ioo a b | g x = 0} ∪ {x ∈ Ioo a b | deriv g x = 0}) ⊆ ⋃ i, Ioo (u i) (v i) :=
    hintv
  let u' : Fin n → ℝ := fun i ↦ max a (min b (u i))
  let v' : Fin n → ℝ := fun i ↦ max a (min b (v i))
  have hu'_mem : ∀ i, u' i ∈ Icc a b := fun i ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hv'_mem : ∀ i, v' i ∈ Icc a b := fun i ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have huv' : ∀ i, u' i ≤ v' i := fun i ↦ max_le_max_left a (min_le_min_left b (huv i))
  have hmin_lip : ∀ {x y : ℝ}, x ≤ y → min b y - min b x ≤ y - x := by
    intro x y hxy
    rcases le_total y b with hyb | hby
    · rw [min_eq_right hyb, min_eq_right (hxy.trans hyb)]
    · rw [min_eq_left hby]
      rcases le_total x b with hxb | hbx
      · rw [min_eq_right hxb]; linarith
      · rw [min_eq_left hbx]; linarith
  have hmax_lip : ∀ {x y : ℝ}, x ≤ y → max a y - max a x ≤ y - x := by
    intro x y hxy
    rcases le_total x a with hxa | hax
    · rw [max_eq_left hxa]
      rcases le_total y a with hya | hay
      · rw [max_eq_left hya]; linarith
      · rw [max_eq_right hay]; linarith
    · rw [max_eq_right hax, max_eq_right (hax.trans hxy)]
  have hlen_sum' : ∑ i : Fin n, (v' i - u' i) ≤ L :=
    (Finset.sum_le_sum fun i _ ↦
      (hmax_lip (min_le_min_left b (huv i))).trans (hmin_lip (huv i))).trans hlen_sum
  have hcov' : ∀ x ∈ Ioo a b, deriv g x = 0 → ∃ i : Fin n, x ∈ Ioo (u' i) (v' i) := by
    intro x hx hdx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov (Or.inr ⟨hx, hdx⟩))
    exact ⟨i, max_lt hx.1 (min_lt_of_right_lt hxi.1), lt_max_of_lt_right (lt_min hx.2 hxi.2)⟩
  let P : Finset ℝ := insert a (insert b (Finset.univ.image u' ∪ Finset.univ.image v'))
  have haP : a ∈ P := Finset.mem_insert_self _ _
  have hbP : b ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hP_sub : ∀ x ∈ P, x ∈ Icc a b := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact hu'_mem i
    · exact hv'_mem i
  let l : List ℝ := P.sort (· ≤ ·)
  have hl_pair : l.Pairwise (· ≤ ·) := Finset.pairwise_sort P (· ≤ ·)
  have hl_nodup : l.Nodup := Finset.sort_nodup P (· ≤ ·)
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ P := fun _ ↦ Finset.mem_sort _
  have hl_pos : 0 < l.length := List.length_pos_of_mem ((hl_mem a).mpr haP)
  let m : ℕ := l.length - 1
  have hm_succ : m + 1 = l.length := Nat.sub_add_cancel hl_pos
  let p : ℕ → ℝ := fun j ↦ if h : j < l.length then l[j] else b
  have hp_get : ∀ (j : ℕ) (hj : j ≤ m), p j = l[j]'(hm_succ ▸ Nat.lt_succ_of_le hj) :=
    fun _ hj ↦ dite_eq_left (hm_succ ▸ Nat.lt_succ_of_le hj)
  have hp_mem : ∀ j ≤ m, p j ∈ Icc a b := fun j hj ↦ by
    rw [hp_get j hj]; exact hP_sub _ ((hl_mem _).mp (List.getElem_mem (by omega)))
  have hp_strict : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ m → p j₁ < p j₂ := by
    intro j₁ j₂ h12 h2m
    rw [hp_get j₁ (by omega), hp_get j₂ h2m]
    exact list_sort_strict_getElem hl_pair hl_nodup h12 (by omega)
  have hp_mono : ∀ j < m, p j ≤ p (j + 1) := fun j hj ↦
    (hp_strict j (j + 1) (by omega) (by omega)).le
  have hp_ex : ∀ x ∈ P, ∃ j ≤ m, p j = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hl_mem x).mpr hx)
    exact ⟨j, by omega, hp_get j (by omega)⟩
  have hp0 : p 0 = a := by
    obtain ⟨j₀, hj₀, hjp₀⟩ := hp_ex a haP
    rcases eq_or_lt_of_le (Nat.zero_le j₀) with rfl | hpos
    · exact hjp₀
    · exfalso; linarith [hjp₀ ▸ hp_strict 0 j₀ hpos hj₀, (hp_mem 0 (by omega)).1]
  have hpm : p m = b := by
    obtain ⟨jm, hjm, hjpm⟩ := hp_ex b hbP
    rcases lt_or_eq_of_le hjm with hlt | rfl
    · exfalso; linarith [hjpm ▸ hp_strict jm m hlt le_rfl, (hp_mem m le_rfl).2]
    · exact hjpm
  let isBad : ℕ → Prop := fun j ↦ ∃ i : Fin n, u' i ≤ p j ∧ p (j + 1) ≤ v' i
  classical
  let badSet : Finset ℕ := (Finset.range m).filter isBad
  let goodSet : Finset ℕ := (Finset.range m).filter (fun j ↦ ¬isBad j)
  have hbad_len : ∑ j ∈ badSet, (p (j + 1) - p j) ≤ L := by
    have hdisj : (badSet : Set ℕ).PairwiseDisjoint (fun j ↦ Ioo (p j) (p (j + 1))) := by
      intro j₁ hj₁ j₂ hj₂ hne
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hle : p (j₁ + 1) ≤ p j₂ := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with rfl | hlt
          · exact le_rfl
          · exact (hp_strict (j₁ + 1) j₂ hlt (by omega)).le
        linarith [hx₁.2, hx₂.1]
      · have hle : p (j₂ + 1) ≤ p j₁ := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h21) with rfl | hlt
          · exact le_rfl
          · exact (hp_strict (j₂ + 1) j₁ hlt (by omega)).le
        linarith [hx₂.2, hx₁.1]
    have hsub_U : (⋃ j ∈ badSet, Ioo (p j) (p (j + 1))) ⊆ ⋃ i : Fin n, Ioo (u' i) (v' i) := by
      intro x hx
      rw [mem_iUnion₂] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      rw [Finset.mem_filter] at hj
      obtain ⟨i, hui, hvi⟩ := hj.2
      exact mem_iUnion.mpr ⟨i, hui.trans_lt hxj.1, hxj.2.trans_le hvi⟩
    have hmeas : ∑ j ∈ badSet, volume (Ioo (p j) (p (j + 1))) ≤
        ∑ i : Fin n, volume (Ioo (u' i) (v' i)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
      exact (measure_mono hsub_U).trans (measure_iUnion_fintype_le _ _)
    have hmeas_real := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hmeas
    rw [ENNReal.toReal_sum (fun j _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun i _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
      at hmeas_real
    have h1 : ∑ j ∈ badSet, (p (j + 1) - p j) =
        ∑ j ∈ badSet, (volume (Ioo (p j) (p (j + 1)))).toReal :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp_mono j hj.1))]
    have h2 : ∑ i : Fin n, (volume (Ioo (u' i) (v' i))).toReal = ∑ i : Fin n, (v' i - u' i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (huv' i))]
    linarith
  have hbad_sum : ∑ j ∈ badSet, ‖∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ ≤ L * M := by
    calc
      ∑ j ∈ badSet, ‖∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ ≤
          ∑ j ∈ badSet, M * (p (j + 1) - p j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hj
        have hsub : Icc (p j) (p (j + 1)) ⊆ Icc a b :=
          Icc_subset_Icc (hp_mem j (by omega)).1 (hp_mem (j + 1) (by omega)).2
        exact intervalIntegral_oscKernel_norm_le_mul_length (hp_mono j hj.1)
          (hg.continuousOn.mono hsub) (fun x hx ↦ hbnd x (hsub hx))
      _ = M * ∑ j ∈ badSet, (p (j + 1) - p j) := by rw [← Finset.mul_sum]
      _ ≤ M * L := mul_le_mul_of_nonneg_left hbad_len hM
      _ = L * M := mul_comm M L
  let R_good : Finset ℕ := goodSet.filter (fun j ↦ j + 1 = m ∨ ¬(j + 1 ∈ goodSet))
  have hR_card : R_good.card ≤ S + 1 := by
    let R_mid : Finset ℕ := R_good.filter (fun j ↦ j + 1 < m)
    have hR_sub : R_good ⊆ insert (m - 1) R_mid := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_filter]
      have hj' := hj; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hj'
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj'.1.1) with hlt | heq
      · exact Or.inr ⟨hj, hlt⟩
      · exact Or.inl (by omega)
    have hmid_le : R_mid.card ≤ n := by
      have hex_i : ∀ j ∈ R_mid, ∃ i : Fin n, u' i = p (j + 1) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hj
        have hnot_good : ¬(j + 1 ∈ goodSet) := hj.1.2.resolve_left (by omega)
        have hbad1 : isBad (j + 1) := by
          by_contra hnb
          exact hnot_good (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.2, hnb⟩)
        obtain ⟨i, hui, hvi⟩ := hbad1
        refine ⟨i, le_antisymm hui ?_⟩
        by_contra hlt; push Not at hlt
        have huP : u' i ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        obtain ⟨j₁, hj₁, hjp₁⟩ := hp_ex (u' i) huP
        have hj₁_le : j₁ ≤ j := by
          by_contra hgt; push Not at hgt
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hlt'
          · linarith
          · linarith [hp_strict (j + 1) j₁ hlt' hj₁]
        have hle_j : u' i ≤ p j := by
          rw [← hjp₁]
          rcases eq_or_lt_of_le hj₁_le with rfl | hlt'
          · exact le_rfl
          · exact (hp_strict j₁ j hlt' (by omega)).le
        exact hj.1.1.2 ⟨i, hle_j, (hp_mono (j + 1) hj.2).trans hvi⟩
      choose f hf using fun j : R_mid ↦ hex_i j.1 j.2
      have hinj : Function.Injective f := by
        intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hfeq
        have hj₁' := Finset.mem_filter.mp hj₁
        have hj₂' := Finset.mem_filter.mp hj₂
        have hpeq : p (j₁ + 1) = p (j₂ + 1) := by rw [← hf ⟨j₁, hj₁⟩, ← hf ⟨j₂, hj₂⟩, hfeq]
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exfalso; linarith [hp_strict (j₁ + 1) (j₂ + 1) (by omega) hj₂'.2.le]
        · rfl
        · exfalso; linarith [hp_strict (j₂ + 1) (j₁ + 1) (by omega) hj₁'.2.le]
      simpa using Fintype.card_le_of_injective f hinj
    calc
      R_good.card ≤ (insert (m - 1) R_mid).card := Finset.card_le_card hR_sub
      _ ≤ R_mid.card + 1 := Finset.card_insert_le _ _
      _ ≤ n + 1 := Nat.add_le_add_right hmid_le 1
      _ ≤ S + 1 := Nat.add_le_add_right hnS 1
  have hgood_to_R : ∀ j ∈ goodSet, ∃ r ∈ R_good, j ≤ r ∧ ∀ t, j ≤ t → t ≤ r → t ∈ goodSet := by
    have hind : ∀ k : ℕ, ∀ j ∈ goodSet, m - 1 - j = k →
        ∃ r ∈ R_good, j ≤ r ∧ ∀ t, j ≤ t → t ≤ r → t ∈ goodSet := by
      intro k; induction k with
      | zero =>
        intro j hj hk0
        have hjm : j < m := (Finset.mem_filter.mp hj).1 |> Finset.mem_range.mp
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, Or.inl (by omega)⟩, le_rfl,
          fun t hjt htr ↦ (show t = j by omega) ▸ hj⟩
      | succ k ih =>
        intro j hj hkj
        by_cases hj1 : j + 1 = m ∨ ¬(j + 1 ∈ goodSet)
        · exact ⟨j, Finset.mem_filter.mpr ⟨hj, hj1⟩, le_rfl,
            fun t hjt htr ↦ (show t = j by omega) ▸ hj⟩
        · push Not at hj1
          have hjm1 : j + 1 < m := (Finset.mem_filter.mp hj1.2).1 |> Finset.mem_range.mp
          obtain ⟨r, hrR, hj1r, hall⟩ := ih (j + 1) hj1.2 (by omega)
          refine ⟨r, hrR, by omega, fun t hjt htr ↦ ?_⟩
          rcases eq_or_lt_of_le hjt with rfl | hlt
          · exact hj
          · exact hall t (Nat.succ_le_of_lt hlt) htr
    exact fun j hj ↦ hind (m - 1 - j) j hj rfl
  let rOf : ℕ → ℕ := fun j ↦ if hj : j ∈ goodSet then Nat.find (hgood_to_R j hj) else 0
  have hrOf_spec : ∀ j ∈ goodSet, rOf j ∈ R_good ∧ j ≤ rOf j ∧
      ∀ t, j ≤ t → t ≤ rOf j → t ∈ goodSet := fun j hj ↦ by
    dsimp [rOf]; rw [dite_eq_left hj]; exact Nat.find_spec (hgood_to_R j hj)
  have hrOf_min : ∀ j ∈ goodSet, ∀ r' ∈ R_good, j ≤ r' →
      (∀ t, j ≤ t → t ≤ r' → t ∈ goodSet) → rOf j ≤ r' := fun j hj r' hr' hjr' hall ↦ by
    dsimp [rOf]; rw [dite_eq_left hj]; exact Nat.find_min' (hgood_to_R j hj) ⟨hr', hjr', hall⟩
  let fiber : ℕ → Finset ℕ := fun r ↦ goodSet.filter (fun j ↦ rOf j = r)
  have hfiber_spec : ∀ r ∈ R_good, ∃ l_r : ℕ, l_r ≤ r ∧ fiber r = Finset.Icc l_r r := by
    intro r hr
    have hr_good : r ∈ goodSet := (Finset.mem_filter.mp hr).1
    have hrr : rOf r = r := by
      have h1 := (hrOf_spec r hr_good).2.1
      have h2 := hrOf_min r hr_good r hr le_rfl fun t ht1 ht2 ↦ (show t = r by omega) ▸ hr_good
      omega
    have hr_mem : r ∈ fiber r := Finset.mem_filter.mpr ⟨hr_good, hrr⟩
    let l_r : ℕ := (fiber r).min' ⟨r, hr_mem⟩
    have hlr_mem : l_r ∈ fiber r := Finset.min'_mem (fiber r) ⟨r, hr_mem⟩
    refine ⟨l_r, Finset.min'_le (fiber r) r hr_mem, ?_⟩
    ext t; simp only [fiber, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨ht_good, htr⟩
      exact ⟨Finset.min'_le (fiber r) t (Finset.mem_filter.mpr ⟨ht_good, htr⟩),
        htr ▸ (hrOf_spec t ht_good).2.1⟩
    · rintro ⟨hlt, htr⟩
      have hlr_good : l_r ∈ goodSet := (Finset.mem_filter.mp hlr_mem).1
      have hlr_r : rOf l_r = r := (Finset.mem_filter.mp hlr_mem).2
      have ht_good : t ∈ goodSet :=
        (hrOf_spec l_r hlr_good).2.2 t hlt (hlr_r.symm ▸ htr)
      refine ⟨ht_good, le_antisymm
        (hrOf_min t ht_good r hr htr fun s hst hsr ↦
          (hrOf_spec l_r hlr_good).2.2 s (hlt.trans hst) (hlr_r.symm ▸ hsr)) ?_⟩
      have h_le_lr : rOf l_r ≤ rOf t := by
        obtain ⟨hrt_R, htrt, hall_t⟩ := hrOf_spec t ht_good
        refine hrOf_min l_r hlr_good (rOf t) hrt_R (hlt.trans htrt) fun s hsl hst' ↦ ?_
        rcases le_or_gt s t with hst | hts
        · exact (hrOf_spec l_r hlr_good).2.2 s hsl (hlr_r.symm ▸ (hst.trans htr))
        · exact hall_t s hts.le hst'
      linarith
  have hderiv_cont_ab : ContinuousOn (deriv g) (Ioo a b) :=
    ((hg.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).continuousOn
  have hgood_sum :
      ‖∑ j ∈ goodSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ ≤
        ((S + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) := by
    have hfib_rew :
        ∑ j ∈ goodSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x =
        ∑ r ∈ R_good, ∑ j ∈ fiber r, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x := by
      simpa [fiber] using (Finset.sum_fiberwise_of_maps_to
        (f := fun j ↦ ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x)
        (g := rOf) (fun j hj ↦ (hrOf_spec j hj).1)).symm
    rw [hfib_rew]
    have hB_nonneg : 0 ≤ 4 * Real.pi * M / |k| := by positivity
    have hfiber_bnd : ∀ r ∈ R_good,
        ‖∑ j ∈ fiber r, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ ≤
          4 * Real.pi * M / |k| := by
      intro r hr
      obtain ⟨l_r, hlr_le, hfib_eq⟩ := hfiber_spec r hr
      have hr_m : r < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      have hfib_sum :
          ∑ j ∈ fiber r, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x =
          ∫ x in p l_r..p (r + 1), (g x : ℂ) * oscKernel k x := by
        rw [hfib_eq, show Finset.Icc l_r r = Finset.Ico l_r (r + 1) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
        refine intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_succ_of_le hlr_le) ?_
        intro j hj
        rw [Set.mem_Ico] at hj
        have hsub : Icc (p j) (p (j + 1)) ⊆ Icc a b :=
          Icc_subset_Icc (hp_mem j (by omega)).1 (hp_mem (j + 1) (by omega)).2
        exact intervalIntegrable_ofReal_mul_oscKernel_of_continuousOn
          (hp_mono j (by omega)) (hg.continuousOn.mono hsub) k
      rw [hfib_sum]
      have hlr_r1 : p l_r ≤ p (r + 1) := by
        rcases eq_or_lt_of_le (Nat.le_succ_of_le hlr_le) with heq | hlt
        · rw [heq]
        · exact (hp_strict l_r (r + 1) hlt (by omega)).le
      have hsub_run : Icc (p l_r) (p (r + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (hp_mem l_r (by omega)).1 (hp_mem (r + 1) (by omega)).2
      have hsub_oo : Ioo (p l_r) (p (r + 1)) ⊆ Ioo a b := fun x hx ↦
        ⟨(hp_mem l_r (by omega)).1.trans_lt hx.1, hx.2.trans_le (hp_mem (r + 1) (by omega)).2⟩
      have hrun_avoid : ∀ x ∈ Ioo (p l_r) (p (r + 1)), deriv g x ≠ 0 := by
        intro x hx hdx
        have hx_ab : x ∈ Ioo a b := hsub_oo hx
        obtain ⟨i, hxi⟩ := hcov' x hx_ab hdx
        have huP : u' i ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        have hvP : v' i ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        obtain ⟨j₁, hj₁, hjp₁⟩ := hp_ex (u' i) huP
        obtain ⟨j₂, hj₂, hjp₂⟩ := hp_ex (v' i) hvP
        have hj₁_lt_r1 : j₁ < r + 1 := by
          by_contra hge; push Not at hge
          have hle : p (r + 1) ≤ u' i := by
            rw [← hjp₁]
            rcases eq_or_lt_of_le hge with rfl | hlt'
            · exact le_rfl
            · exact (hp_strict (r + 1) j₁ hlt' hj₁).le
          linarith [hx.2, hxi.1]
        have hlr_lt_j₂ : l_r < j₂ := by
          by_contra hle; push Not at hle
          have hle' : v' i ≤ p l_r := by
            rw [← hjp₂]
            rcases eq_or_lt_of_le hle with rfl | hlt'
            · exact le_rfl
            · exact (hp_strict j₂ l_r hlt' (by omega)).le
          linarith [hx.1, hxi.2]
        have hj₁_lt_j₂ : j₁ < j₂ := by
          by_contra hle; push Not at hle
          have hle' : v' i ≤ u' i := by
            rw [← hjp₁, ← hjp₂]
            rcases eq_or_lt_of_le hle with rfl | hlt'
            · exact le_rfl
            · exact (hp_strict j₂ j₁ hlt' hj₁).le
          linarith [hxi.1, hxi.2]
        let j₀ : ℕ := max l_r j₁
        have hj₀_good : j₀ ∈ goodSet := (Finset.mem_filter.mp
          (hfib_eq.symm ▸ Finset.mem_Icc.mpr
            ⟨le_max_left _ _, max_le hlr_le (Nat.lt_succ_iff.mp hj₁_lt_r1)⟩)).1
        have hu_le_j₀ : u' i ≤ p j₀ := by
          rw [← hjp₁]
          rcases eq_or_lt_of_le (le_max_right l_r j₁ : j₁ ≤ j₀) with heq | hlt'
          · rw [heq]
          · exact (hp_strict j₁ j₀ hlt' (by omega)).le
        have hj₀1_le_v : p (j₀ + 1) ≤ v' i := by
          rw [← hjp₂]
          have hj₀1_le_j₂ : j₀ + 1 ≤ j₂ := by dsimp [j₀]; omega
          rcases eq_or_lt_of_le hj₀1_le_j₂ with heq | hlt'
          · rw [heq]
          · exact (hp_strict (j₀ + 1) j₂ hlt' hj₂).le
        exact (Finset.mem_filter.mp hj₀_good).2 ⟨i, hu_le_j₀, hj₀1_le_v⟩
      have hdiff_on : ∀ x ∈ Ioo (p l_r) (p (r + 1)), ContDiffAt ℝ 2 g x := fun x hx ↦
        (hg x (Ioo_subset_Icc_self (hsub_oo hx))).contDiffAt
          (Icc_mem_nhds (hsub_oo hx).1 (hsub_oo hx).2)
      have hmono_run := monotone_or_antitone_of_deriv_ne_zero (hg.continuousOn.mono hsub_run)
        (fun x hx ↦ (hdiff_on x hx).differentiableAt (by norm_num))
        (hderiv_cont_ab.mono hsub_oo)
        hrun_avoid
      exact norm_intervalIntegral_oscKernel_le_of_monotone hk hlr_r1 hM hmono_run
        fun x hx ↦ hbnd x (hsub_run hx)
    calc
      ‖∑ r ∈ R_good, ∑ j ∈ fiber r, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ ≤
          ∑ r ∈ R_good,
            ‖∑ j ∈ fiber r, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ R_good, (4 * Real.pi * M / |k|) := Finset.sum_le_sum hfiber_bnd
      _ = (R_good.card : ℝ) * (4 * Real.pi * M / |k|) := by simp
      _ ≤ ((S + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR_card) hB_nonneg
  have htotal_split : ∫ x in a..b, (g x : ℂ) * oscKernel k x =
      (∑ j ∈ goodSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x) +
      (∑ j ∈ badSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x) := by
    have hadj : ∑ j ∈ Finset.range m, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x =
        ∫ x in a..b, (g x : ℂ) * oscKernel k x := by
      rw [← hp0, ← hpm]
      refine intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_
      have hsub : Icc (p j) (p (j + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (hp_mem j (by omega)).1 (hp_mem (j + 1) (by omega)).2
      exact intervalIntegrable_ofReal_mul_oscKernel_of_continuousOn
        (hp_mono j hj) (hg.continuousOn.mono hsub) k
    rw [← hadj]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range m) isBad
      (f := fun j ↦ ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x)).symm
    exact hpart.trans (add_comm _ _)
  rw [htotal_split]
  calc
    ‖(∑ j ∈ goodSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x) +
        (∑ j ∈ badSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x)‖ ≤
        ‖∑ j ∈ goodSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ +
        ‖∑ j ∈ badSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ := norm_add_le _ _
    _ ≤ ‖∑ j ∈ goodSet, ∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ +
        ∑ j ∈ badSet, ‖∫ x in p j..p (j + 1), (g x : ℂ) * oscKernel k x‖ :=
      add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ ((S + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) + L * M :=
      add_le_add hgood_sum hbad_sum
    _ = (((S + 1 : ℕ) : ℝ) * (4 * Real.pi / |k|) + L) * M := by ring

/-- Full-line oscillatory bound when $g \in L^1(\mathbb{R})$ is $C^2$, $|g(x)| \le M$, and the
zeros of $g$ and $g'$ lie in at most $S$ open intervals of total length at most $L$. -/
theorem norm_integral_oscKernel_le_of_inBoundedIntervals
    {g : ℝ → ℝ} {k M L : ℝ} {S : ℕ}
    (hk : k ≠ 0) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg : ContDiff ℝ 2 g)
    (hint : Integrable g)
    (hbnd : ∀ x : ℝ, |g x| ≤ M)
    (hintv : InBoundedIntervals S L
      ({x : ℝ | g x = 0} ∪ {x : ℝ | deriv g x = 0})) :
    ‖∫ x : ℝ, (g x : ℂ) * oscKernel k x‖ ≤
      (((S + 1 : ℕ) : ℝ) * (4 * Real.pi / |k|) + L) * M := by
  have htend :
      Tendsto (fun r : ℝ ↦ ‖∫ x in (-r)..r, (g x : ℂ) * oscKernel k x‖) atTop
        (𝓝 ‖∫ x : ℝ, (g x : ℂ) * oscKernel k x‖) :=
    (intervalIntegral_tendsto_integral (integrable_ofReal_mul_oscKernel hint k)
      tendsto_neg_atTop_atBot tendsto_id).norm
  obtain ⟨n, u, v, hnS, huv, hlen_sum, hcov⟩ := hintv
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  refine norm_intervalIntegral_oscKernel_le_of_inBoundedIntervals hk (by linarith) hM hL
    hg.contDiffOn (fun x _ ↦ hbnd x) ⟨n, u, v, hnS, huv, hlen_sum, fun x hx ↦ ?_⟩
  rcases hx with ⟨_, hgx⟩ | ⟨_, hdx⟩
  · exact hcov (Or.inl hgx)
  · exact hcov (Or.inr hdx)

end Papers.arxiv_2403_09584
