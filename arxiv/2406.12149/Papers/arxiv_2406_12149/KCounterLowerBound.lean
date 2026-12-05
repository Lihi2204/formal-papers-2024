module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12149.RectangleLabeling
public import Papers.arxiv_2406_12149.SimplexCounting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for `k`-Counter Approximate Counting

Potential-function lower bounds on the width of deterministic read-once branching programs
(`PaperLib.Computability.ROBP`) and space complexity of deterministic single-pass token streaming
algorithms
(`CommunicationComplexity.Cslib.Streaming.Algorithm`) solving `k`-counter approximate counting:

1. **Layerwise potential function**: pointwise distance `kCounterPhiPt` from a simplex lattice
   point `x` to the largest upper-right corner among containing layer-`t` rectangles (clamped at
   the simplex boundary `t`), and layer total `kCounterPhi`.
2. **Potential growth and terminal upper bound**: `kCounterPhi_zero` (`Φ_0 = 0`), single-step
   potential increment `kCounterPhi_step_growth`
   (`Φ_{t+1} - Φ_t ≥ max 0 (binom (t + k - 1) (k - 1) - w)`), and terminal upper bound
   `kCounterPhi_final_le`.
3. **General `k`-counter lower bound**: the threshold index `kCounterThreshold k n w`, monotonicity
   of the lower-bound left-hand side (`kCounter_lb_lhs_mono`), and the main width-error tradeoff
   `kCounter_width_m_lower_bound`.
4. **Regime corollaries and streaming space lower bounds**: small-width error lower bound
   (`kCounter_smallWidth_error_lb`, `kCounter_smallWidth_error_lb_width`), standard
   `Ω(n / k)^{k - 1}` width lower bound (`kCounter_width_lower_bound_standard`,
   `intro_thm_robp_lb`), exponential-in-`k` lower bound `kCounter_width_two_pow_half`, the
   `Ω(k log (n / k))` space lower bounds (`kCounter_space_lower_bound`,
   `kCounter_streaming_space_lower_bound`, `intro_thm_main`), and the small-error regime
   (`kCounter_smallErr_width_lb`, `kCounter_smallErr_choose_le_width`,
   `kCounter_smallErr_width_lb_exists`).

## Main declarations

- `Papers.arxiv_2406_12149.kCounterPhiPt`,
`Papers.arxiv_2406_12149.kCounterPhiPt_eq_sup`,
  `Papers.arxiv_2406_12149.kCounterPhiPt_le_of_eq`,
`Papers.arxiv_2406_12149.le_kCounterPhiPt_of_mem`,
  `Papers.arxiv_2406_12149.kCounterPhiPt_eq_zero_of_sum_eq`,
  `Papers.arxiv_2406_12149.kCounterPhi`.
- `Papers.arxiv_2406_12149.kCounterPhi_zero`, `Papers.arxiv_2406_12149.kCounterPhi_step_growth`,
  `Papers.arxiv_2406_12149.kCounterPhi_final_le`.
- `Papers.arxiv_2406_12149.kCounterThreshold`,
`Papers.arxiv_2406_12149.kCounterThreshold_spec`,
  `Papers.arxiv_2406_12149.kCounter_lb_lhs_mono`,
`Papers.arxiv_2406_12149.kCounter_width_m_lower_bound`,
  `Papers.arxiv_2406_12149.kCounterThreshold_ringChoose_le`.
- `Papers.arxiv_2406_12149.kCounter_smallWidth_error_lb`,
  `Papers.arxiv_2406_12149.kCounter_smallWidth_error_lb_width`,
`Papers.arxiv_2406_12149.kCounter_width_lower_bound_standard`,
  `Papers.arxiv_2406_12149.intro_thm_robp_lb`,
`Papers.arxiv_2406_12149.kCounter_width_two_pow_half`,
  `Papers.arxiv_2406_12149.kCounter_space_lower_bound`,
`Papers.arxiv_2406_12149.kCounter_streaming_space_lower_bound`,
  `Papers.arxiv_2406_12149.intro_thm_main`.
- `Papers.arxiv_2406_12149.kCounter_smallErr_width_lb`,
  `Papers.arxiv_2406_12149.kCounter_smallErr_choose_le_width`,
  `Papers.arxiv_2406_12149.kCounter_smallErr_width_lb_exists`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.12149`):

- `\label{eq.k-counter-phi}`: `Papers.arxiv_2406_12149.kCounterPhiPt`,
`Papers.arxiv_2406_12149.kCounterPhiPt_le_of_eq`,
  `Papers.arxiv_2406_12149.le_kCounterPhiPt_of_mem`,
`Papers.arxiv_2406_12149.kCounterPhiPt_eq_zero_of_sum_eq`,
  `Papers.arxiv_2406_12149.kCounterPhi`.
- `\label{lem.k-counter.growth}`: `Papers.arxiv_2406_12149.kCounterPhi_zero`,
  `Papers.arxiv_2406_12149.kCounterPhi_step_growth`.
- `\label{lem.k-counter.final}`: `Papers.arxiv_2406_12149.kCounterPhi_final_le`.
- `\label{thm.k-counter-lb}`: `Papers.arxiv_2406_12149.kCounterThreshold`,
`Papers.arxiv_2406_12149.kCounterThreshold_spec`,
  `Papers.arxiv_2406_12149.kCounter_lb_lhs_mono`,
`Papers.arxiv_2406_12149.kCounter_width_m_lower_bound`,
  `Papers.arxiv_2406_12149.kCounterThreshold_ringChoose_le`.
- `\label{cor.k-counter-lb.small-w}`: `Papers.arxiv_2406_12149.kCounter_smallWidth_error_lb`,
  `Papers.arxiv_2406_12149.kCounter_smallWidth_error_lb_width`.
- `\label{cor.k-counter-lb.standard}`, `\label{intro.thm.robp-lb}`:
`Papers.arxiv_2406_12149.kCounter_width_lower_bound_standard`,
  `Papers.arxiv_2406_12149.intro_thm_robp_lb`.
- `\label{intro.thm.main}`: `Papers.arxiv_2406_12149.kCounter_width_two_pow_half`,
  `Papers.arxiv_2406_12149.kCounter_space_lower_bound`,
`Papers.arxiv_2406_12149.kCounter_streaming_space_lower_bound`,
  `Papers.arxiv_2406_12149.intro_thm_main`.
- `\label{cor.k-counter-lb.small-err}`: `Papers.arxiv_2406_12149.kCounter_smallErr_width_lb`,
  `Papers.arxiv_2406_12149.kCounter_smallErr_choose_le_width`,
  `Papers.arxiv_2406_12149.kCounter_smallErr_width_lb_exists`.


-/

public section

namespace Papers.arxiv_2406_12149

open PaperLib.Computability

universe w w'

/-! ### 1. Potential Function -/

section PotentialFunction

/-- Pointwise potential `φ_t(x)` of a lattice point `x : Fin (k - 1) → ℕ` at layer `t` of `P`,
defined for `t ≤ n` as the supremum of `min (∑ j, R.2 j) t - ∑ j, x j` over all rectangles
`R ∈ kCounterRectSet P ⟨t, _⟩` containing `x` (and `0` for `t > n`). -/
noncomputable def kCounterPhiPt {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : ℕ) (x : Fin (k - 1) → ℕ) : ℕ :=
  if ht : t ≤ n then
    (@Finset.filter ((Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)) (fun R ↦ rectMem R x)
      (Classical.decPred _) (kCounterRectSet P ⟨t, Nat.lt_succ_of_le ht⟩)).sup
      fun R ↦ min (∑ j : Fin (k - 1), R.2 j) t - ∑ j : Fin (k - 1), x j
  else 0

/-- Evaluation of `kCounterPhiPt P t x` as a `Finset.sup` over containing layer-`t` rectangles
when `t ≤ n`. -/
lemma kCounterPhiPt_eq_sup {k n t : ℕ} (ht : t ≤ n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) (x : Fin (k - 1) → ℕ) :
    kCounterPhiPt P t x =
      (@Finset.filter ((Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)) (fun R ↦ rectMem R x)
        (Classical.decPred _) (kCounterRectSet P ⟨t, Nat.lt_succ_of_le ht⟩)).sup
        fun R ↦ min (∑ j : Fin (k - 1), R.2 j) t - ∑ j : Fin (k - 1), x j := by
  rw [kCounterPhiPt]
  split_ifs
  rfl

/-- Any rectangle `R` in layer `t` containing `x` gives a lower bound on `kCounterPhiPt P t x`. -/
theorem le_kCounterPhiPt_of_mem {k n t : ℕ} (ht : t ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    {R : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)}
    (hR : R ∈ kCounterRectSet P ⟨t, Nat.lt_succ_of_le ht⟩)
    {x : Fin (k - 1) → ℕ} (hRx : rectMem R x) :
    min (∑ j : Fin (k - 1), R.2 j) t - ∑ j : Fin (k - 1), x j ≤ kCounterPhiPt P t x := by
  classical
  rw [kCounterPhiPt_eq_sup ht]
  refine Finset.le_sup (f := fun R : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ) ↦
    min (∑ j : Fin (k - 1), R.2 j) t - ∑ j : Fin (k - 1), x j) ?_
  exact Finset.mem_filter.mpr ⟨hR, hRx⟩

/-- Attainment of `kCounterPhiPt P t x` by a containing rectangle `R₀` in layer `t` when `1 ≤ k`,
`t ≤ n`, and `x ∈ simplexFinset (k - 1) t`. -/
theorem kCounterPhiPt_le_of_eq {k n t : ℕ} (hk : 1 ≤ k) (ht : t ≤ n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) {x : Fin (k - 1) → ℕ}
    (hx : x ∈ simplexFinset (k - 1) t) :
    ∃ R₀ ∈ kCounterRectSet P ⟨t, Nat.lt_succ_of_le ht⟩,
      rectMem R₀ x ∧
        kCounterPhiPt P t x = min (∑ j : Fin (k - 1), R₀.2 j) t - ∑ j : Fin (k - 1), x j := by
  classical
  let t' : Fin (n + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  let F : Finset ((Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)) :=
    (kCounterRectSet P t').filter (fun R ↦ rectMem R x)
  have hF : F.Nonempty := by
    obtain ⟨R, hR, hRx⟩ := exists_rect_mem_kCounterRectSet hk ht P (mem_simplexFinset.mp hx)
    exact ⟨R, Finset.mem_filter.mpr ⟨hR, hRx⟩⟩
  let g : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ) → ℕ :=
    fun R ↦ min (∑ j : Fin (k - 1), R.2 j) t - ∑ j : Fin (k - 1), x j
  obtain ⟨R₀, hR₀F, hR₀eq⟩ := Finset.exists_mem_eq_sup' hF g
  rcases Finset.mem_filter.mp hR₀F with ⟨hR₀, hR₀x⟩
  have hphi_eq : kCounterPhiPt P t x = F.sup' hF g := by
    rw [kCounterPhiPt_eq_sup ht, Finset.sup'_eq_sup]
  exact ⟨R₀, hR₀, hR₀x, hphi_eq.trans hR₀eq⟩

/-- On the boundary `∑ j, x j = t` (with `t ≤ n`), the pointwise potential vanishes. -/
theorem kCounterPhiPt_eq_zero_of_sum_eq {k n t : ℕ} (ht : t ≤ n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) {x : Fin (k - 1) → ℕ}
    (hx : ∑ j : Fin (k - 1), x j = t) :
    kCounterPhiPt P t x = 0 := by
  rw [kCounterPhiPt_eq_sup ht, hx]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun R _ ↦ ?_)
  exact (Nat.sub_eq_zero_of_le (min_le_right _ _)).le

/-- Total layer-`t` potential `Φ_t := ∑ x ∈ simplexFinset (k - 1) t, kCounterPhiPt P t x`. -/
noncomputable def kCounterPhi {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : ℕ) : ℕ :=
  ∑ x ∈ simplexFinset (k - 1) t, kCounterPhiPt P t x

end PotentialFunction

/-! ### 2. Potential Growth and Terminal Upper Bound -/

section PotentialBounds

/-- Initial potential `Φ_0` vanishes for every ROBP `P`. -/
theorem kCounterPhi_zero {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) :
    kCounterPhi P 0 = 0 := by
  rw [kCounterPhi, simplexFinset_zero]
  simp only [Finset.sum_singleton]
  exact kCounterPhiPt_eq_zero_of_sum_eq (Nat.zero_le n) P (by simp)

private lemma kCounterPhiPt_step_le {k n t : ℕ} (hk : 1 ≤ k) (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) {x : Fin (k - 1) → ℕ}
    (hx : x ∈ simplexFinset (k - 1) t) :
    kCounterPhiPt P t x ≤ kCounterPhiPt P (t + 1) x := by
  obtain ⟨R₀, hR₀, hR₀x, hphi⟩ := kCounterPhiPt_le_of_eq hk ht.le P hx
  obtain ⟨⟨R₁, hR₁, hsub⟩, _⟩ := prop_rect_k_counter_step hk ht P hR₀
  have hR₁x : rectMem R₁ x := rectMem_of_rectSub hsub hR₀x
  have hsum : ∑ j : Fin (k - 1), R₀.2 j ≤ ∑ j : Fin (k - 1), R₁.2 j :=
    Finset.sum_le_sum fun j _ ↦ (rectSub_iff.mp hsub j).2
  have hmin : min (∑ j : Fin (k - 1), R₀.2 j) t ≤ min (∑ j : Fin (k - 1), R₁.2 j) (t + 1) :=
    le_min ((min_le_left _ _).trans hsum) ((min_le_right _ _).trans (Nat.le_succ t))
  rw [hphi]
  exact (Nat.sub_le_sub_right hmin _).trans (le_kCounterPhiPt_of_mem ht hR₁ hR₁x)

private lemma kCounterPhiPt_step_add_one_le {k n t : ℕ} (hk : 1 ≤ k) (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) {x : Fin (k - 1) → ℕ}
    (hx : x ∈ simplexFinset (k - 1) t)
    (hx_not : x ∉ (kCounterRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩).image Prod.fst) :
    kCounterPhiPt P t x + 1 ≤ kCounterPhiPt P (t + 1) x := by
  obtain ⟨R₀, hR₀, hR₀x, hphi⟩ := kCounterPhiPt_le_of_eq hk ht.le P hx
  have hne_fst : R₀.1 ≠ x := fun heq ↦
    hx_not (Finset.mem_image.mpr ⟨R₀, hR₀, heq⟩)
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne_fst
  have hl_lt : R₀.1 l + 1 ≤ x l := by
    have hle := (rectMem_iff.mp hR₀x l).1
    omega
  let R_shift := rectShift R₀ (Pi.single l 1)
  have hRshift_x : rectMem R_shift x := by
    rw [rectMem_iff]
    intro j
    rw [rectShift_fst_apply, rectShift_snd_apply]
    by_cases hj : j = l
    · subst hj
      simp only [Pi.single_eq_same]
      exact ⟨hl_lt, (rectMem_iff.mp hR₀x j).2.trans (Nat.le_succ _)⟩
    · simp only [Pi.single_eq_of_ne hj, add_zero]
      exact rectMem_iff.mp hR₀x j
  obtain ⟨_, hstep_l⟩ := prop_rect_k_counter_step hk ht P hR₀
  obtain ⟨R₂, hR₂, hsub⟩ := hstep_l l
  have hR₂x : rectMem R₂ x := rectMem_of_rectSub hsub hRshift_x
  have hsum_shift : ∑ j : Fin (k - 1), R_shift.2 j = (∑ j : Fin (k - 1), R₀.2 j) + 1 := by
    simp only [R_shift, rectShift_snd_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
    simp
  have hsum : (∑ j : Fin (k - 1), R₀.2 j) + 1 ≤ ∑ j : Fin (k - 1), R₂.2 j := by
    rw [← hsum_shift]
    exact Finset.sum_le_sum fun j _ ↦ (rectSub_iff.mp hsub j).2
  have hmin : min (∑ j : Fin (k - 1), R₀.2 j) t + 1 ≤
      min (∑ j : Fin (k - 1), R₂.2 j) (t + 1) :=
    le_min ((Nat.add_le_add_right (min_le_left _ _) 1).trans hsum)
      (Nat.add_le_add_right (min_le_right _ _) 1)
  have hx_le_min : ∑ j : Fin (k - 1), x j ≤ min (∑ j : Fin (k - 1), R₀.2 j) t :=
    le_min (Finset.sum_le_sum fun j _ ↦ (rectMem_iff.mp hR₀x j).2) (mem_simplexFinset.mp hx)
  rw [hphi, ← Nat.sub_add_comm hx_le_min]
  exact (Nat.sub_le_sub_right hmin _).trans (le_kCounterPhiPt_of_mem ht hR₂ hR₂x)

/-- Single-step growth of the potential function `kCounterPhi`: for `1 ≤ k` and `t < n`,
`max 0 ((t + k - 1).choose (k - 1) - P.width) ≤ Φ_{t+1} - Φ_t` in `ℤ`. -/
theorem kCounterPhi_step_growth {k n t : ℕ} (hk : 1 ≤ k) (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) :
    max (0 : ℤ) (((t + k - 1).choose (k - 1) : ℤ) - (P.width : ℤ)) ≤
      (kCounterPhi P (t + 1) : ℤ) - (kCounterPhi P t : ℤ) := by
  classical
  let t' : Fin (n + 1) := ⟨t, Nat.lt_succ_of_lt ht⟩
  let S := simplexFinset (k - 1) t
  let C := (kCounterRectSet P t').image Prod.fst
  have hphi_succ : kCounterPhi P (t + 1) = ∑ x ∈ S, kCounterPhiPt P (t + 1) x := by
    rw [kCounterPhi]
    refine (Finset.sum_subset (simplexFinset_mono (Nat.le_succ t)) fun x hx hxS ↦ ?_).symm
    rw [mem_simplexFinset] at hx hxS
    have hx_eq : ∑ j : Fin (k - 1), x j = t + 1 := by omega
    exact kCounterPhiPt_eq_zero_of_sum_eq ht P hx_eq
  have hdiff_eq : (kCounterPhi P (t + 1) : ℤ) - (kCounterPhi P t : ℤ) =
      ∑ x ∈ S, ((kCounterPhiPt P (t + 1) x : ℤ) - (kCounterPhiPt P t x : ℤ)) := by
    rw [hphi_succ, kCounterPhi, Nat.cast_sum, Nat.cast_sum, Finset.sum_sub_distrib]
  have hterm_nonneg : ∀ x ∈ S,
      (0 : ℤ) ≤ (kCounterPhiPt P (t + 1) x : ℤ) - (kCounterPhiPt P t x : ℤ) := fun x hx ↦
    Int.sub_nonneg.mpr (Nat.cast_le.mpr (kCounterPhiPt_step_le hk ht P hx))
  rw [hdiff_eq]
  refine max_le (Finset.sum_nonneg hterm_nonneg) ?_
  have hsum_sdiff : ((S \ C).card : ℤ) ≤
      ∑ x ∈ S, ((kCounterPhiPt P (t + 1) x : ℤ) - (kCounterPhiPt P t x : ℤ)) := by
    have h1 : ((S \ C).card : ℤ) = ∑ _ ∈ S \ C, (1 : ℤ) := by simp
    have h2 : ∑ _ ∈ S \ C, (1 : ℤ) ≤
        ∑ x ∈ S \ C, ((kCounterPhiPt P (t + 1) x : ℤ) - (kCounterPhiPt P t x : ℤ)) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxC⟩
      have hstep := kCounterPhiPt_step_add_one_le hk ht P hxS hxC
      have hcast : (kCounterPhiPt P t x : ℤ) + 1 ≤ (kCounterPhiPt P (t + 1) x : ℤ) := by
        exact_mod_cast hstep
      linarith
    have h3 : ∑ x ∈ S \ C, ((kCounterPhiPt P (t + 1) x : ℤ) - (kCounterPhiPt P t x : ℤ)) ≤
        ∑ x ∈ S, ((kCounterPhiPt P (t + 1) x : ℤ) - (kCounterPhiPt P t x : ℤ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ ↦ hterm_nonneg x hx
    exact h1 ▸ h2.trans h3
  have hS_card : S.card = (t + k - 1).choose (k - 1) := by
    dsimp only [S]
    rw [simplexFinset_card, show t + (k - 1) = t + k - 1 by omega]
  have hC_card : C.card ≤ P.width :=
    (Finset.card_image_le).trans (kCounterRectSet_card_le P t')
  have hsdiff_card : (S.card : ℤ) - (C.card : ℤ) ≤ ((S \ C).card : ℤ) := by
    have hle := Finset.card_le_card_sdiff_add_card (s := S) (t := C)
    have hcast : (S.card : ℤ) ≤ ((S \ C).card : ℤ) + (C.card : ℤ) := by exact_mod_cast hle
    linarith
  have hbound : ((t + k - 1).choose (k - 1) : ℤ) - (P.width : ℤ) ≤ ((S \ C).card : ℤ) := by
    have hS' : (S.card : ℤ) = ((t + k - 1).choose (k - 1) : ℤ) := by exact_mod_cast hS_card
    have hC' : (C.card : ℤ) ≤ (P.width : ℤ) := by exact_mod_cast hC_card
    linarith
  exact hbound.trans hsum_sdiff

/-- Terminal upper bound on the potential function: when `2 ≤ k`, `0 ≤ Δ ≤ n / (2 (k - 1))`,
and `P` computes `k`-counter approximate counting with error `Δ`,
`Φ_n ≤ (n + k - 1).choose k - Ring.choose (n - 2 (k - 1) Δ + k - 1) k`. -/
theorem kCounterPhi_final_le {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hΔ0 : 0 ≤ Δ)
    (hΔn : Δ ≤ (n : ℝ) / (2 * ((k : ℝ) - 1)))
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P) :
    (kCounterPhi P n : ℝ) ≤
      ((n + k - 1).choose k : ℝ) -
        Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k := by
  have hk1 : 1 ≤ k := by omega
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  let M : ℕ := (k - 1) * Nat.floor (2 * Δ)
  have h2k1Δ : 2 * ((k : ℝ) - 1) * Δ ≤ (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hΔn (show 0 ≤ 2 * ((k : ℝ) - 1) by positivity)
    have h2k1_ne : 2 * ((k : ℝ) - 1) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ h2k1_ne] at hmul
    linarith
  have hM_real : (M : ℝ) ≤ 2 * ((k : ℝ) - 1) * Δ := by
    have hfl : (Nat.floor (2 * Δ) : ℝ) ≤ 2 * Δ := Nat.floor_le (by positivity)
    dsimp only [M]
    rw [Nat.cast_mul, hk1_cast]
    calc ((k : ℝ) - 1) * (Nat.floor (2 * Δ) : ℝ)
        ≤ ((k : ℝ) - 1) * (2 * Δ) := mul_le_mul_of_nonneg_left hfl hk1_pos.le
      _ = 2 * ((k : ℝ) - 1) * Δ := by ring
  have hMn : M ≤ n := by
    have hMn_real : (M : ℝ) ≤ (n : ℝ) := hM_real.trans h2k1Δ
    exact_mod_cast hMn_real
  have hphi_pt_le : ∀ x ∈ simplexFinset (k - 1) n,
      kCounterPhiPt P n x ≤ min M (n - ∑ j : Fin (k - 1), x j) := by
    classical
    intro x _
    rw [kCounterPhiPt_eq_sup le_rfl P x]
    refine Finset.sup_le fun R hR ↦ ?_
    rcases Finset.mem_filter.mp hR with ⟨hR_mem, hRx⟩
    have hsum_R : ∑ j : Fin (k - 1), R.2 j ≤ (∑ j : Fin (k - 1), x j) + M := by
      have hstep : ∑ j : Fin (k - 1), R.2 j ≤
          ∑ j : Fin (k - 1), (R.1 j + Nat.floor (2 * Δ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfl := prop_rect_k_counter_final_floor hP hR_mem j
        have h12 := (rectMem_iff.mp hRx j).1.trans (rectMem_iff.mp hRx j).2
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hstep
      have hsum_ax : ∑ j : Fin (k - 1), R.1 j ≤ ∑ j : Fin (k - 1), x j :=
        Finset.sum_le_sum fun j _ ↦ (rectMem_iff.mp hRx j).1
      exact hstep.trans (Nat.add_le_add_right hsum_ax M)
    refine le_min ?_ (Nat.sub_le_sub_right (min_le_right _ _) _)
    have h1 : min (∑ j : Fin (k - 1), R.2 j) n - ∑ j : Fin (k - 1), x j ≤
        ∑ j : Fin (k - 1), R.2 j - ∑ j : Fin (k - 1), x j :=
      Nat.sub_le_sub_right (min_le_left _ _) _
    exact h1.trans (by omega)
  have hphi_nat : kCounterPhi P n ≤
      (n + k - 1).choose k - (n - M + (k - 1)).choose k := by
    have hsum_le : kCounterPhi P n ≤
        ∑ x ∈ simplexFinset (k - 1) n, min M (n - ∑ j : Fin (k - 1), x j) :=
      Finset.sum_le_sum hphi_pt_le
    rw [sum_simplexFinset_min (k - 1) n M hMn, show (k - 1) + 1 = k by omega,
      show n + (k - 1) = n + k - 1 by omega] at hsum_le
    exact hsum_le
  have hchoose_le : (n - M + (k - 1)).choose k ≤ (n + k - 1).choose k :=
    Nat.choose_le_choose k (by omega)
  have hphi_real : (kCounterPhi P n : ℝ) ≤
      ((n + k - 1).choose k : ℝ) - ((n - M + (k - 1)).choose k : ℝ) := by
    have hcast : (kCounterPhi P n : ℝ) ≤
        (((n + k - 1).choose k - (n - M + (k - 1)).choose k : ℕ) : ℝ) := by
      exact_mod_cast hphi_nat
    rwa [Nat.cast_sub hchoose_le] at hcast
  have hring_le : Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k ≤
      ((n - M + (k - 1)).choose k : ℝ) := by
    rw [← Ring.choose_natCast]
    refine ringChoose_real_mono ?_ ?_
    · rw [hk1_cast]
      linarith
    · rw [Nat.cast_add, Nat.cast_sub hMn, hk1_cast]
      linarith
  linarith

end PotentialBounds

/-! ### 3. Main `k`-Counter Lower Bound -/

section MainLowerBound

/-- Threshold index `kCounterThreshold k n w`: the largest integer `m ≤ n - 1` such that
`(m + k - 1).choose (k - 1) ≤ w` (defaulting to `0` if empty). -/
def kCounterThreshold (k n w : ℕ) : ℕ :=
  let S := (Finset.range n).filter fun t ↦ (t + k - 1).choose (k - 1) ≤ w
  if hS : S.Nonempty then S.max' hS else 0

/-- Maximality specification of `kCounterThreshold k n w` when `1 ≤ n` and `1 ≤ w`. -/
theorem kCounterThreshold_spec (k : ℕ) {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) :
    let m := kCounterThreshold k n w
    m ≤ n - 1 ∧ (m + k - 1).choose (k - 1) ≤ w ∧
      ∀ t, m < t → t ≤ n - 1 → w < (t + k - 1).choose (k - 1) := by
  let S := (Finset.range n).filter fun t ↦ (t + k - 1).choose (k - 1) ≤ w
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, ?_⟩
    rw [zero_add, Nat.choose_self]
    exact hw
  have hS : S.Nonempty := ⟨0, h0_mem⟩
  have hm_eq : kCounterThreshold k n w = S.max' hS := by
    rw [kCounterThreshold]
    split_ifs with hne
    · rfl
    · exact absurd hS hne
  have hm_mem : kCounterThreshold k n w ∈ S := hm_eq ▸ Finset.max'_mem S hS
  rcases Finset.mem_filter.mp hm_mem with ⟨hm_rng, hm_ch⟩
  refine ⟨Nat.le_sub_one_of_lt (Finset.mem_range.mp hm_rng), hm_ch, fun t hmt htn ↦ ?_⟩
  by_contra hle
  push Not at hle
  have ht_mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  have htm : t ≤ kCounterThreshold k n w := hm_eq ▸ Finset.le_max' S t ht_mem
  omega

/-- Monotonicity of the `k`-counter lower-bound left-hand side
`(m + k).choose k + (n - m - 1) * w` in `w` when `1 ≤ k`, `1 ≤ n`, and `1 ≤ w₁ ≤ w₂`. -/
theorem kCounter_lb_lhs_mono {k n w₁ w₂ : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw₁ : 1 ≤ w₁) (hw₁₂ : w₁ ≤ w₂) :
    ((kCounterThreshold k n w₁ + k).choose k : ℝ) +
        ((n - kCounterThreshold k n w₁ - 1 : ℕ) : ℝ) * (w₁ : ℝ) ≤
      ((kCounterThreshold k n w₂ + k).choose k : ℝ) +
        ((n - kCounterThreshold k n w₂ - 1 : ℕ) : ℝ) * (w₂ : ℝ) := by
  obtain ⟨hm₁_le, hm₁_ch, hm₁_gt⟩ := kCounterThreshold_spec k hn hw₁
  obtain ⟨hm₂_le, hm₂_ch, hm₂_gt⟩ := kCounterThreshold_spec k hn (hw₁.trans hw₁₂)
  let m₁ := kCounterThreshold k n w₁
  let m₂ := kCounterThreshold k n w₂
  have hsum₁ := sum_range_max_zero_choose_sub_eq (m := m₁) (n := n) (d := k - 1) (w := w₁)
    (by omega) (by rwa [show m₁ + (k - 1) = m₁ + k - 1 by omega])
    (fun t ht ↦ by
      rw [show t + (k - 1) = t + k - 1 by omega]
      rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
      exact hm₁_gt t (by omega) (by omega))
  have hsum₂ := sum_range_max_zero_choose_sub_eq (m := m₂) (n := n) (d := k - 1) (w := w₂)
    (by omega) (by rwa [show m₂ + (k - 1) = m₂ + k - 1 by omega])
    (fun t ht ↦ by
      rw [show t + (k - 1) = t + k - 1 by omega]
      rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
      exact hm₂_gt t (by omega) (by omega))
  have hsum_le : ∑ t ∈ Finset.range n, max (0 : ℤ) (((t + (k - 1)).choose (k - 1) : ℤ) - w₂) ≤
      ∑ t ∈ Finset.range n, max (0 : ℤ) (((t + (k - 1)).choose (k - 1) : ℤ) - w₁) := by
    refine Finset.sum_le_sum fun t _ ↦ max_le_max_left 0 ?_
    have hw_int : (w₁ : ℤ) ≤ (w₂ : ℤ) := by exact_mod_cast hw₁₂
    linarith
  rw [show n + (k - 1) = n + k - 1 by omega, show (k - 1) + 1 = k by omega,
    show m₁ + (k - 1) + 1 = m₁ + k by omega] at hsum₁
  rw [show n + (k - 1) = n + k - 1 by omega, show (k - 1) + 1 = k by omega,
    show m₂ + (k - 1) + 1 = m₂ + k by omega] at hsum₂
  have hint_le : ((m₁ + k).choose k : ℤ) + ((n - m₁ - 1 : ℕ) : ℤ) * (w₁ : ℤ) ≤
      ((m₂ + k).choose k : ℤ) + ((n - m₂ - 1 : ℕ) : ℤ) * (w₂ : ℤ) := by
    linarith
  exact_mod_cast hint_le

/-- Main `k`-counter ROBP lower bound: if `2 ≤ k`, `1 ≤ n`, `1 ≤ w`,
`0 ≤ Δ ≤ n / (2 (k - 1))`, and `P` has width `P.width ≤ w` and solves
`ApproxCount_{k-counter}[n, Δ]`, then for `m := kCounterThreshold k n w`,
`Ring.choose (n - 2 (k - 1) Δ + k - 1) k ≤ (m + k).choose k + (n - m - 1) * w`. -/
theorem kCounter_width_m_lower_bound {k n w : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hw : 1 ≤ w) (hΔ0 : 0 ≤ Δ) (hΔn : Δ ≤ (n : ℝ) / (2 * ((k : ℝ) - 1)))
    {P : ROBP.{0, 0, w'} n (Fin k) (Fin k → ℝ)} (hPw : P.width ≤ w)
    (hP : ComputesApproxCountK k n Δ P) :
    let m := kCounterThreshold k n w
    m ≤ n - 1 ∧ (m + k - 1).choose (k - 1) ≤ w ∧
      (∀ t, m < t → t ≤ n - 1 → w < (t + k - 1).choose (k - 1)) ∧
      Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k ≤
        ((m + k).choose k : ℝ) + ((n - m - 1 : ℕ) : ℝ) * (w : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm_le, hm_ch, hm_gt⟩ := kCounterThreshold_spec k hn hw
  let m := kCounterThreshold k n w
  refine ⟨hm_le, hm_ch, hm_gt, ?_⟩
  have htele : (kCounterPhi P n : ℤ) =
      ∑ t ∈ Finset.range n, ((kCounterPhi P (t + 1) : ℤ) - (kCounterPhi P t : ℤ)) := by
    rw [Finset.sum_range_sub (fun t ↦ (kCounterPhi P t : ℤ)) n, kCounterPhi_zero P]
    simp
  have hsum_growth : ∑ t ∈ Finset.range n,
      max (0 : ℤ) (((t + (k - 1)).choose (k - 1) : ℤ) - (w : ℤ)) ≤ (kCounterPhi P n : ℤ) := by
    rw [htele]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htn : t < n := Finset.mem_range.mp ht
    have hstep := kCounterPhi_step_growth hk1 htn P
    have hw_int : (P.width : ℤ) ≤ (w : ℤ) := by exact_mod_cast hPw
    have hmono : max (0 : ℤ) (((t + k - 1).choose (k - 1) : ℤ) - (w : ℤ)) ≤
        max (0 : ℤ) (((t + k - 1).choose (k - 1) : ℤ) - (P.width : ℤ)) :=
      max_le_max_left 0 (by linarith)
    rw [show t + (k - 1) = t + k - 1 by omega]
    exact hmono.trans hstep
  have hphi_int_lb : ((n + k - 1).choose k : ℤ) - ((m + k).choose k : ℤ) -
      ((n - m - 1 : ℕ) : ℤ) * (w : ℤ) ≤ (kCounterPhi P n : ℤ) := by
    have hle := le_sum_range_max_zero_choose_sub (m := m) (n := n) (d := k - 1) (w := w) (by omega)
    rw [show n + (k - 1) = n + k - 1 by omega, show (k - 1) + 1 = k by omega,
      show m + (k - 1) + 1 = m + k by omega] at hle
    exact hle.trans hsum_growth
  have hphi_real_lb : ((n + k - 1).choose k : ℝ) - ((m + k).choose k : ℝ) -
      ((n - m - 1 : ℕ) : ℝ) * (w : ℝ) ≤ (kCounterPhi P n : ℝ) := by
    exact_mod_cast hphi_int_lb
  have hphi_ub := kCounterPhi_final_le hk hΔ0 hΔn hP
  linarith

/-- Direct inequality form of `kCounter_width_m_lower_bound` using `kCounterThreshold k n w`. -/
theorem kCounterThreshold_ringChoose_le {k n w : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hw : 1 ≤ w) (hΔ0 : 0 ≤ Δ) (hΔn : Δ ≤ (n : ℝ) / (2 * ((k : ℝ) - 1)))
    {P : ROBP.{0, 0, w'} n (Fin k) (Fin k → ℝ)} (hPw : P.width ≤ w)
    (hP : ComputesApproxCountK k n Δ P) :
    Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k ≤
      ((kCounterThreshold k n w + k).choose k : ℝ) +
        ((n - kCounterThreshold k n w - 1 : ℕ) : ℝ) * (w : ℝ) :=
  (kCounter_width_m_lower_bound hk hn hw hΔ0 hΔn hPw hP).2.2.2

end MainLowerBound

/-! ### 4. Small-Width, Standard, and Space Lower Bounds -/

section RegimeCorollaries

/-- Small-width error lower bound: for `2 ≤ k`, `1 ≤ n`, `1 ≤ w`,
`0 ≤ Δ ≤ n / (2 (k - 1))`, and any ROBP `P` of width at most `w` computing
`ApproxCount_{k-counter}[n, Δ]`,
`n / (2 (k - 1)) - (k! ^ (1 / k)) / (2 (k - 1)) * (n * w) ^ (1 / k) ≤ Δ`. -/
theorem kCounter_smallWidth_error_lb {k n w : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hw : 1 ≤ w) (hΔ0 : 0 ≤ Δ) (hΔn : Δ ≤ (n : ℝ) / (2 * ((k : ℝ) - 1)))
    {P : ROBP.{0, 0, w'} n (Fin k) (Fin k → ℝ)} (hPw : P.width ≤ w)
    (hP : ComputesApproxCountK k n Δ P) :
    (n : ℝ) / (2 * ((k : ℝ) - 1)) -
        (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
          ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ Δ := by
  obtain ⟨hm_le, hm_ch, _, hring⟩ := kCounter_width_m_lower_bound hk hn hw hΔ0 hΔn hPw hP
  let m := kCounterThreshold k n w
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hmul_ch : k * (m + k).choose k ≤ (m + k) * w := by
    have hid := Nat.add_one_mul_choose_eq (m + k - 1) (k - 1)
    rw [show m + k - 1 + 1 = m + k by omega, show (k - 1) + 1 = k by omega] at hid
    calc k * (m + k).choose k
        = (m + k).choose k * k := mul_comm _ _
      _ = (m + k) * (m + k - 1).choose (k - 1) := hid.symm
      _ ≤ (m + k) * w := Nat.mul_le_mul_left _ hm_ch
  have hrhs_le_nw : ((m + k).choose k : ℝ) + ((n - m - 1 : ℕ) : ℝ) * (w : ℝ) ≤
      ((n * w : ℕ) : ℝ) := by
    have hm_sub : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
      have hm_n1 : m + 1 ≤ n := by omega
      rw [show n - m - 1 = n - (m + 1) by omega, Nat.cast_sub hm_n1, Nat.cast_add, Nat.cast_one]
      ring
    have hch_real : (k : ℝ) * ((m + k).choose k : ℝ) ≤ ((m : ℝ) + (k : ℝ)) * (w : ℝ) := by
      exact_mod_cast hmul_ch
    have hlin : (k : ℝ) * (((m + k).choose k : ℝ) + ((n - m - 1 : ℕ) : ℝ) * (w : ℝ)) ≤
        (k : ℝ) * ((n * w : ℕ) : ℝ) := by
      have hkm : 0 ≤ ((k : ℝ) - 1) * (m : ℝ) * (w : ℝ) := by positivity
      rw [hm_sub, Nat.cast_mul]
      linarith
    exact le_of_mul_le_mul_left hlin hk_pos
  have hx_nonneg : 0 ≤ (n : ℝ) - 2 * ((k : ℝ) - 1) * Δ := by
    have hmul := mul_le_mul_of_nonneg_right hΔn (show 0 ≤ 2 * ((k : ℝ) - 1) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have hpow_le : ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ) ^ k ≤
      (k.factorial : ℝ) * ((n * w : ℕ) : ℝ) := by
    have h1 := pow_div_factorial_le_ringChoose hx_nonneg k
    have h2 : Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k ≤
        ((n * w : ℕ) : ℝ) := hring.trans hrhs_le_nw
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hfact_pos] at h1
    have hmul2 := mul_le_mul_of_nonneg_right h2 hfact_pos.le
    linarith [h1.trans hmul2]
  have hrpow_le : (((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ) ^ k) ^ (1 / (k : ℝ)) ≤
      ((k.factorial : ℝ) * ((n * w : ℕ) : ℝ)) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  have hlhs_eq : (((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ) ^ k) ^ (1 / (k : ℝ)) =
      (n : ℝ) - 2 * ((k : ℝ) - 1) * Δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nonneg, mul_one_div_cancel hk_pos.ne',
      Real.rpow_one]
  rw [hlhs_eq, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hrpow_le
  have h2k1_pos : (0 : ℝ) < 2 * ((k : ℝ) - 1) := by positivity
  rw [← mul_le_mul_iff_left₀ h2k1_pos]
  have hlhs_mul : 2 * ((k : ℝ) - 1) * ((n : ℝ) / (2 * ((k : ℝ) - 1)) -
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
        ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ))) =
      (n : ℝ) - (k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
    field_simp
  linarith

/-- Direct `P.width` specialization of `kCounter_smallWidth_error_lb`. -/
theorem kCounter_smallWidth_error_lb_width {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hΔ0 : 0 ≤ Δ) (hΔn : Δ ≤ (n : ℝ) / (2 * ((k : ℝ) - 1)))
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P) :
    (n : ℝ) / (2 * ((k : ℝ) - 1)) -
        (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
          ((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ Δ :=
  kCounter_smallWidth_error_lb hk hn P.one_le_width hΔ0 hΔn le_rfl hP

private lemma factorial_le_pow_pred {k : ℕ} (hk : 1 ≤ k) : k.factorial ≤ k ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    have hpow : k ^ (k - 1) ≤ (k + 1) ^ (k - 1) := Nat.pow_le_pow_left (Nat.le_succ k) _
    calc (k + 1) * k.factorial
        ≤ (k + 1) * k ^ (k - 1) := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1) * (k + 1) ^ (k - 1) := Nat.mul_le_mul_left _ hpow
      _ = (k + 1) ^ ((k - 1) + 1) := (pow_succ' _ _).symm
      _ = (k + 1) ^ k := by rw [Nat.sub_add_cancel hk]

/-- Standard `Ω(n / k)^{k - 1}` ROBP width lower bound: for `2 ≤ k`, `1 ≤ n`, and any ROBP `P`
solving `ApproxCount_{k-counter}[n, n / (3 (k - 1))]`,
`(n / (18 k)) ^ (k - 1) ≤ P.width`. -/
theorem kCounter_width_lower_bound_standard {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    (hP : ComputesApproxCountK k n ((n : ℝ) / (3 * ((k : ℝ) - 1))) P) :
    ((n : ℝ) / (18 * (k : ℝ))) ^ (k - 1) ≤ (P.width : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΔ0 : 0 ≤ (n : ℝ) / (3 * ((k : ℝ) - 1)) := by positivity
  have hΔn : (n : ℝ) / (3 * ((k : ℝ) - 1)) ≤ (n : ℝ) / (2 * ((k : ℝ) - 1)) :=
    div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
  have hlb := kCounter_smallWidth_error_lb_width hk hn hΔ0 hΔn hP
  have hmul_2k1 : (n : ℝ) / 3 ≤
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
    have h1 : (n : ℝ) / (2 * ((k : ℝ) - 1)) - (n : ℝ) / (3 * ((k : ℝ) - 1)) ≤
        (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
          ((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * ((k : ℝ) - 1) by positivity)
    have hL : ((n : ℝ) / (2 * ((k : ℝ) - 1)) - (n : ℝ) / (3 * ((k : ℝ) - 1))) *
        (2 * ((k : ℝ) - 1)) = (n : ℝ) / 3 := by
      field_simp
      ring
    have hR : ((k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
        ((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ))) * (2 * ((k : ℝ) - 1)) =
        (k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
      field_simp
    linarith
  have hpow_k : ((n : ℝ) / 3) ^ k ≤
      ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) hmul_2k1 k
  have hrhs_eq : ((k.factorial : ℝ) ^ (1 / (k : ℝ)) *
      ((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ))) ^ k =
      (k.factorial : ℝ) * ((n : ℝ) * (P.width : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((k.factorial : ℝ) ^ (1 / (k : ℝ))) k,
      ← Real.rpow_natCast (((n * P.width : ℕ) : ℝ) ^ (1 / (k : ℝ))) k,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one, Real.rpow_one, Nat.cast_mul]
  rw [hrhs_eq, div_pow] at hpow_k
  have hn_k : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hfact_3 : (k.factorial : ℝ) * (3 : ℝ) ^ k ≤ (18 * (k : ℝ)) ^ (k - 1) := by
    have hfact_nat : (k.factorial : ℝ) ≤ (k : ℝ) ^ (k - 1) := by
      exact_mod_cast factorial_le_pow_pred (by omega)
    have h3_le : (3 : ℝ) ≤ (6 : ℝ) ^ (k - 1) := by
      have h3_nat : 3 ≤ 6 ^ (k - 1) := by
        calc 3 ≤ 6 ^ 1 := by norm_num
          _ ≤ 6 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h3_nat
    have h3k : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc (k.factorial : ℝ) * (3 : ℝ) ^ k
        ≤ (k : ℝ) ^ (k - 1) * ((3 : ℝ) ^ (k - 1) * 3) := by
          rw [h3k]
          exact mul_le_mul_of_nonneg_right hfact_nat (by positivity)
      _ ≤ (k : ℝ) ^ (k - 1) * ((3 : ℝ) ^ (k - 1) * (6 : ℝ) ^ (k - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h3_le (by positivity)
      _ = (18 * (k : ℝ)) ^ (k - 1) := by
          rw [← mul_pow, ← mul_pow]
          ring_nf
  have hdiv_w : (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * (3 : ℝ) ^ k) ≤ (P.width : ℝ) := by
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) * (3 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hfact_pos]
    rw [hn_k, div_le_iff₀ (by positivity)] at hpow_k
    have hcancel : (n : ℝ) ^ (k - 1) * (n : ℝ) ≤
        ((k.factorial : ℝ) * (3 : ℝ) ^ k * (P.width : ℝ)) * (n : ℝ) := by
      linarith
    have hres := le_of_mul_le_mul_right hcancel hn_pos
    linarith
  calc ((n : ℝ) / (18 * (k : ℝ))) ^ (k - 1)
      = (n : ℝ) ^ (k - 1) / (18 * (k : ℝ)) ^ (k - 1) := div_pow _ _ _
    _ ≤ (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * (3 : ℝ) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfact_3
    _ ≤ (P.width : ℝ) := hdiv_w

/-- Existential `Ω(n / k)^{k - 1}` ROBP width lower bound for `k ≥ 2` and `n ≥ 3 k`. -/
theorem intro_thm_robp_lb :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 2 ≤ k → 3 * k ≤ n →
      ∀ P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ),
        ComputesApproxCountK k n ((n : ℝ) / (3 * ((k : ℝ) - 1))) P →
          (c * ((n : ℝ) / (k : ℝ))) ^ (k - 1) ≤ (P.width : ℝ) := by
  refine ⟨1 / 18, by norm_num, fun k n hk hn P hP ↦ ?_⟩
  have hstd := kCounter_width_lower_bound_standard hk (by omega : 1 ≤ n) hP
  rwa [show (1 / 18 : ℝ) * ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (18 * (k : ℝ)) by ring]

private lemma two_pow_le_two_mul_choose (r : ℕ) : 2 ^ r ≤ (2 * r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hid := Nat.add_one_mul_choose_eq (2 * r + 1) r
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega] at hid
    have hmul : (r + 1) * (2 * (r + 1)).choose (r + 1) =
        (r + 1) * (2 * (2 * r + 1).choose r) := by
      linarith
    have heq : (2 * (r + 1)).choose (r + 1) = 2 * (2 * r + 1).choose r :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) hmul
    have hmono : (2 * r).choose r ≤ (2 * r + 1).choose r := Nat.choose_le_choose r (by omega)
    calc 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      _ ≤ 2 * (2 * r).choose r := Nat.mul_le_mul_left 2 ih
      _ ≤ 2 * (2 * r + 1).choose r := Nat.mul_le_mul_left 2 hmono
      _ = (2 * (r + 1)).choose (r + 1) := heq.symm

private noncomputable def subsetFreqWord {k r : ℕ} (n : ℕ) (hr : 0 < r)
    (I : Finset (Fin k)) (hI : I.card = r) : Fin n → Fin k :=
  let hcard : Fintype.card I = r := by rw [Fintype.card_coe]; exact hI
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  fun i ↦ (e ⟨i.1 % r, Nat.mod_lt _ hr⟩).1

private lemma subsetFreqWord_freq_zero {k r : ℕ} (n : ℕ) (hr : 0 < r) (I : Finset (Fin k))
    (hI : I.card = r) {j : Fin k} (hj : j ∉ I) :
    letterFreq j (subsetFreqWord n hr I hI) = 0 := by
  rw [letterFreq_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ heq
  let hcard : Fintype.card I = r := by rw [Fintype.card_coe]; exact hI
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : subsetFreqWord n hr I hI i ∈ I := (e ⟨i.1 % r, Nat.mod_lt _ hr⟩).2
  exact hj (heq ▸ hmem)

private lemma subsetFreqWord_freq_ge {k r : ℕ} (n : ℕ) (hr : 0 < r) (I : Finset (Fin k))
    (hI : I.card = r) {j : Fin k} (hj : j ∈ I) :
    n / r ≤ letterFreq j (subsetFreqWord n hr I hI) := by
  let hcard : Fintype.card I = r := by rw [Fintype.card_coe]; exact hI
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin r := e.symm ⟨j, hj⟩
  let g : Fin (n / r) → Fin n := fun q ↦ ⟨r * q.1 + s.1, by
    have hmul := Nat.mul_div_le n r
    have h1 : r * q.1 + s.1 < r * (n / r) := by
      have hq1 : q.1 + 1 ≤ n / r := q.2
      nlinarith [s.2]
    omega⟩
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    have hv : r * q₁.1 + s.1 = r * q₂.1 + s.1 := congrArg Fin.val hq
    have hmul : r * q₁.1 = r * q₂.1 := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr hmul)
  have hg_mem : ∀ q : Fin (n / r), subsetFreqWord n hr I hI (g q) = j := by
    intro q
    dsimp only [subsetFreqWord, g]
    have hmod : (r * q.1 + s.1) % r = s.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
    have hfin : (⟨(r * q.1 + s.1) % r, Nat.mod_lt _ hr⟩ : Fin r) = s := Fin.ext hmod
    change (e ⟨(r * q.1 + s.1) % r, Nat.mod_lt _ hr⟩).1 = j
    rw [hfin]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
  rw [letterFreq_eq_card_filter]
  calc n / r = (Finset.univ : Finset (Fin (n / r))).card := by simp
    _ ≤ (Finset.univ.filter fun i : Fin n ↦ subsetFreqWord n hr I hI i = j).card :=
        Finset.card_le_card_of_injOn g
          (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_mem q⟩)
          (fun q₁ _ q₂ _ hq ↦ hg_inj hq)

/-- Exponential-in-`k` width lower bound: for `2 ≤ k`, `3 * k ≤ n`, and any ROBP `P` solving
`ApproxCount_{k-counter}[n, n / (3 (k - 1))]`, `2 ^ (k / 2) ≤ P.width`. -/
theorem kCounter_width_two_pow_half {k n : ℕ} (hk : 2 ≤ k) (hn : 3 * k ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    (hP : ComputesApproxCountK k n ((n : ℝ) / (3 * ((k : ℝ) - 1))) P) :
    2 ^ (k / 2) ≤ P.width := by
  classical
  let r : ℕ := k / 2
  have hr_pos : 0 < r := by omega
  have h2r_le : 2 * r ≤ k := by omega
  have hr_le_k1 : r ≤ k - 1 := by omega
  let F := (Finset.univ : Finset (Fin k)).powersetCard r
  have hdiv_gt : 2 * ((n : ℝ) / (3 * ((k : ℝ) - 1))) < ((n / r : ℕ) : ℝ) := by
    have hlt_n : n < r * (n / r) + r := by
      have hdm := Nat.div_add_mod n r
      have hmod := Nat.mod_lt n hr_pos
      omega
    have h6r : 6 * r ≤ n := by omega
    have h3r : 3 * r ≤ n - 3 := by omega
    have hnat : 2 * n < 3 * (k - 1) * (n / r) := by
      calc 2 * n < 3 * (r * (n / r)) := by omega
        _ ≤ 3 * ((k - 1) * (n / r)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hr_le_k1)
        _ = 3 * (k - 1) * (n / r) := by ring
    have hreal : 2 * (n : ℝ) < 3 * ((k : ℝ) - 1) * ((n / r : ℕ) : ℝ) := by
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hcast : (2 * n : ℝ) < ((3 * (k - 1) * (n / r) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [hk1_cast] at hcast
      exact hcast
    have hk1_pos : (0 : ℝ) < 3 * ((k : ℝ) - 1) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [mul_div_assoc', div_lt_iff₀ hk1_pos]
    linarith
  have heval_inj : ∀ I₁ (hI₁ : I₁ ∈ F) I₂ (hI₂ : I₂ ∈ F),
      P.eval (subsetFreqWord n hr_pos I₁ (Finset.mem_powersetCard.mp hI₁).2) =
        P.eval (subsetFreqWord n hr_pos I₂ (Finset.mem_powersetCard.mp hI₂).2) →
      I₁ = I₂ := by
    intro I₁ hI₁ I₂ hI₂ hev
    by_contra hne
    have hcard₁ : I₁.card = r := (Finset.mem_powersetCard.mp hI₁).2
    have hcard₂ : I₂.card = r := (Finset.mem_powersetCard.mp hI₂).2
    have hnot_sub : ¬ (I₁ ⊆ I₂) := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨j, hj₁, hj₂⟩ := Finset.not_subset.mp hnot_sub
    let x₁ := subsetFreqWord n hr_pos I₁ hcard₁
    let x₂ := subsetFreqWord n hr_pos I₂ hcard₂
    have hrun_eq : P.run x₁ j = P.run x₂ j := by
      rw [P.run_eq, P.run_eq, hev]
    have herr₁ := computesApproxCountK_iff.mp hP x₁ j
    have herr₂ := computesApproxCountK_iff.mp hP x₂ j
    rw [subsetFreqWord_freq_zero n hr_pos I₂ hcard₂ hj₂, Nat.cast_zero, sub_zero] at herr₂
    have hfreq₁ : ((n / r : ℕ) : ℝ) ≤ (letterFreq j x₁ : ℝ) := by
      exact_mod_cast subsetFreqWord_freq_ge n hr_pos I₁ hcard₁ hj₁
    rw [abs_le] at herr₁ herr₂
    linarith
  have hinj_sub : F.attach.card ≤ Fintype.card (P.V (Fin.last n)) := by
    refine Fintype.card_le_of_injective
      (fun I ↦ P.eval (subsetFreqWord n hr_pos I.1 (Finset.mem_powersetCard.mp I.2).2)) ?_
    rintro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ heq
    exact Subtype.ext (heval_inj I₁ hI₁ I₂ hI₂ heq)
  have hF_card : F.attach.card = k.choose r := by
    rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_fin]
  have hpow_choose : 2 ^ r ≤ k.choose r :=
    (two_pow_le_two_mul_choose r).trans (Nat.choose_le_choose r h2r_le)
  exact hpow_choose.trans (hF_card ▸ hinj_sub.trans P.card_last_le_width)

/-- ROBP space lower bound: for `2 ≤ k`, `3 * k ≤ n`, and any ROBP `P`
solving `ApproxCount_{k-counter}[n, n / (3 (k - 1))]`,
`(1 / 16) * k * log_2 (n / k) ≤ log_2 P.width`. -/
theorem kCounter_space_lower_bound {k n : ℕ} (hk : 2 ≤ k) (hn : 3 * k ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    (hP : ComputesApproxCountK k n ((n : ℝ) / (3 * ((k : ℝ) - 1))) P) :
    (1 / 16 : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 (P.width : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_ge3 : (3 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hn
  have ht_pos : 0 < (n : ℝ) / (k : ℝ) := by linarith
  by_cases hnt : n < 36 * k
  · have ht_lt : (n : ℝ) / (k : ℝ) < 36 := by
      rw [div_lt_iff₀ hk_pos]
      exact_mod_cast hnt
    have hlog_t : Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ 16 / 3 := by
      have hpow3 : ((n : ℝ) / (k : ℝ)) ^ 3 ≤ (2 : ℝ) ^ 16 := by
        calc ((n : ℝ) / (k : ℝ)) ^ 3 ≤ (36 : ℝ) ^ 3 :=
              pow_le_pow_left₀ ht_pos.le ht_lt.le 3
          _ ≤ (2 : ℝ) ^ 16 := by norm_num
      have hlog_pow := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (pow_pos ht_pos 3) hpow3
      rw [Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog_pow
      linarith
    have hw_pow := kCounter_width_two_pow_half hk hn hP
    have hw_cast : ((2 ^ (k / 2) : ℕ) : ℝ) ≤ (P.width : ℝ) := by exact_mod_cast hw_pow
    have hlog_w : ((k / 2 : ℕ) : ℝ) ≤ Real.logb 2 (P.width : ℝ) := by
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hw_cast
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      exact hlog
    have hk_third : (k : ℝ) / 3 ≤ ((k / 2 : ℕ) : ℝ) := by
      have hnat : k ≤ 3 * (k / 2) := by omega
      have hreal : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    calc (1 / 16 : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))
        ≤ (1 / 16 : ℝ) * (k : ℝ) * (16 / 3) :=
          mul_le_mul_of_nonneg_left hlog_t (by positivity)
      _ = (k : ℝ) / 3 := by ring
      _ ≤ ((k / 2 : ℕ) : ℝ) := hk_third
      _ ≤ Real.logb 2 (P.width : ℝ) := hlog_w
  · have h36 : 36 * k ≤ n := by omega
    have ht36 : (36 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast h36
    have ht18_ge2 : (2 : ℝ) ≤ (n : ℝ) / (18 * (k : ℝ)) := by
      have heq : (n : ℝ) / (18 * (k : ℝ)) = ((n : ℝ) / (k : ℝ)) / 18 := by ring
      linarith
    have hpow_le : (n : ℝ) / (k : ℝ) ≤ ((n : ℝ) / (18 * (k : ℝ))) ^ 8 := by
      have ht7 : (18 : ℝ) ^ 8 ≤ ((n : ℝ) / (k : ℝ)) ^ 7 := by
        calc (18 : ℝ) ^ 8 = 18 * (18 : ℝ) ^ 7 := by ring
          _ ≤ 128 * (18 : ℝ) ^ 7 := by norm_num
          _ = (36 : ℝ) ^ 7 := by norm_num
          _ ≤ ((n : ℝ) / (k : ℝ)) ^ 7 := pow_le_pow_left₀ (by norm_num) ht36 7
      have heq : ((n : ℝ) / (18 * (k : ℝ))) ^ 8 =
          (((n : ℝ) / (k : ℝ)) ^ 7 / (18 : ℝ) ^ 8) * ((n : ℝ) / (k : ℝ)) := by
        ring
      rw [heq]
      have hratio : 1 ≤ ((n : ℝ) / (k : ℝ)) ^ 7 / (18 : ℝ) ^ 8 := by
        rw [one_le_div (by positivity)]
        exact ht7
      exact le_mul_of_one_le_left ht_pos.le hratio
    have hlog_t : (1 / 8 : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤
        Real.logb 2 ((n : ℝ) / (18 * (k : ℝ))) := by
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht_pos hpow_le
      rw [Real.logb_pow] at hlog
      linarith
    have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / (18 * (k : ℝ))) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
    have hstd := kCounter_width_lower_bound_standard hk (by omega : 1 ≤ n) hP
    have hlog_w : ((k - 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) / (18 * (k : ℝ))) ≤
        Real.logb 2 (P.width : ℝ) := by
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (pow_pos (by linarith) _) hstd
      rwa [Real.logb_pow] at hlog
    have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have hnat : k ≤ 2 * (k - 1) := by omega
      have hreal : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    calc (1 / 16 : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))
        = ((k : ℝ) / 2) * ((1 / 8 : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))) := by ring
      _ ≤ ((k : ℝ) / 2) * Real.logb 2 ((n : ℝ) / (18 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_t (by positivity)
      _ ≤ ((k - 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) / (18 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hk_half hlog_nonneg
      _ ≤ Real.logb 2 (P.width : ℝ) := hlog_w

/-- Streaming space lower bound: any finite-state single-pass token
streaming algorithm `A` solving `ApproxCount_{k-counter}[n, n / (3 (k - 1))]` with `2 ≤ k` and
`3 * k ≤ n` uses at least `(1 / 16) * k * log_2 (n / k)` bits of space. -/
theorem kCounter_streaming_space_lower_bound {k n : ℕ} {S : Type w} [Fintype S]
    (A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)) (hk : 2 ≤ k) (hn : 3 * k ≤ n)
    (hA : StreamComputesApproxCountK k n ((n : ℝ) / (3 * ((k : ℝ) - 1))) A) :
    (1 / 16 : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤
      Real.logb 2 (Fintype.card S : ℝ) := by
  obtain ⟨hP, hPw⟩ := hA.toROBP
  have hlog_P := kCounter_space_lower_bound hk hn hP
  have hw_pos : (0 : ℝ) < ((streamingToROBP A n).width : ℝ) := by
    exact_mod_cast (streamingToROBP A n).one_le_width
  have hw_le : ((streamingToROBP A n).width : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hPw
  exact hlog_P.trans (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos hw_le)

/-- Streaming `SpaceLE` lower bound: any deterministic streaming
algorithm `A` solving `ApproxCount_{k-counter}[n, n / (3 (k - 1))]` with `2 ≤ k`, `3 * k ≤ n`,
and `A.SpaceLE n b` satisfies `(1 / 16) * k * log_2 (n / k) ≤ b`. -/
theorem kCounter_streaming_spaceLE_lower_bound {k n b : ℕ} {S : Type w}
    (A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)) (hk : 2 ≤ k) (hn : 3 * k ≤ n)
    (hA : StreamComputesApproxCountK k n ((n : ℝ) / (3 * ((k : ℝ) - 1))) A)
    (hS : A.SpaceLE n b) :
    (1 / 16 : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ (b : ℝ) := by
  obtain ⟨hP, hPw⟩ := hA.toROBPOfSpaceLE hS
  have hlog_P := kCounter_space_lower_bound hk hn hP
  have hw_pos : (0 : ℝ) < ((streamingToROBPOfSpaceLE A hS).width : ℝ) := by
    exact_mod_cast (streamingToROBPOfSpaceLE A hS).one_le_width
  have hw_le : ((streamingToROBPOfSpaceLE A hS).width : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast hPw
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos hw_le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog_le
  exact hlog_P.trans hlog_le

/-- Existential streaming space lower bound: there exists `c > 0` such
that for all `k ≥ 2`, `n ≥ 3 * k`, and any finite-state streaming algorithm solving
`ApproxCount_{k-counter}[n, n / (3 (k - 1))]`, `c * k * log_2 (n / k) ≤ log_2 |S|`. -/
theorem intro_thm_main :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 2 ≤ k → 3 * k ≤ n →
      ∀ (S : Type w) [Fintype S] (A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)),
        StreamComputesApproxCountK k n ((n : ℝ) / (3 * ((k : ℝ) - 1))) A →
          c * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 (Fintype.card S : ℝ) :=
  ⟨1 / 16, by norm_num, fun _ _ hk hn _ _ A hA ↦
    kCounter_streaming_space_lower_bound A hk hn hA⟩

end RegimeCorollaries

/-! ### 5. Small-Error Regime Corollary -/

section SmallErrorCorollary

/-- Small-error threshold bound: for `2 ≤ k`, `10 * k ≤ n`, `1 ≤ Δ ≤ n / (10 (k - 1))`, and any
ROBP `P` solving `ApproxCount_{k-counter}[n, Δ]`, the threshold `m := kCounterThreshold k n P.width`
satisfies `n - 2 (k - 1) Δ - 5 √(n Δ) ≤ m` and `(m + k - 1).choose (k - 1) ≤ P.width`. -/
theorem kCounter_smallErr_width_lb {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ (n : ℝ) / (10 * ((k : ℝ) - 1)))
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P) :
    let m := kCounterThreshold k n P.width
    (n : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 5 * Real.sqrt ((n : ℝ) * Δ) ≤ (m : ℝ) ∧
      (m + k - 1).choose (k - 1) ≤ P.width := by
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hΔ0 : 0 ≤ Δ := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hΔ_half : Δ ≤ (n : ℝ) / (2 * ((k : ℝ) - 1)) := by
    refine hΔn.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_)
    linarith
  obtain ⟨hm_le, hm_ch, hm_gt, hring⟩ :=
    kCounter_width_m_lower_bound hk hn1 P.one_le_width hΔ0 hΔ_half le_rfl hP
  let m := kCounterThreshold k n P.width
  refine ⟨?_, hm_ch⟩
  have hsmall_w := kCounter_smallWidth_error_lb_width hk hn1 hΔ0 hΔ_half hP
  have hchoose_w := smallErr_m_ge_k_of_small_w_bound hk hn P.one_le_width hΔn hsmall_w
  have hchoose_w_nat : (2 * k - 1).choose (k - 1) ≤ P.width := by exact_mod_cast hchoose_w
  have hm_ge_k : k ≤ m := by
    by_contra hm_lt
    have hm_lt' : m < k := by omega
    have hw_lt := hm_gt k hm_lt' (by omega)
    rw [show k + k - 1 = 2 * k - 1 by omega] at hw_lt
    omega
  have hnΔ_ge20 : 20 ≤ (n : ℝ) * Δ := by
    have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
    calc (20 : ℝ) = 20 * 1 := by ring
      _ ≤ (n : ℝ) * Δ := mul_le_mul hn20 hΔ1 (by norm_num) (by positivity)
  have hsqrt_ge4 : 4 ≤ Real.sqrt ((n : ℝ) * Δ) := by
    have h16 : Real.sqrt 16 ≤ Real.sqrt ((n : ℝ) * Δ) := Real.sqrt_le_sqrt (by linarith)
    have hsq16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  by_cases hclose : (n : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 10 ≤ (m : ℝ)
  · linarith
  · push Not at hclose
    have hm_lt_sub : (m : ℝ) < (n : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 10 := hclose
    have h2k1Δ_ge2 : 2 ≤ 2 * ((k : ℝ) - 1) * Δ := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2k1_ge2 : 2 ≤ 2 * ((k : ℝ) - 1) := by linarith
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * ((k : ℝ) - 1) * Δ := mul_le_mul h2k1_ge2 hΔ1 (by norm_num) (by positivity)
    have hm_succ_le : m + 1 ≤ n - 1 := by
      have hreal : (m : ℝ) < (n : ℝ) - 12 := by linarith
      have hnat : m + 12 ≤ n := by
        have h1 : (m : ℝ) + 12 < (n : ℝ) := by linarith
        exact_mod_cast h1.le
      omega
    have hw_lt_succ : P.width < (m + k).choose (k - 1) := by
      have hw' := hm_gt (m + 1) (Nat.lt_succ_self m) hm_succ_le
      rwa [show m + 1 + k - 1 = m + k by omega] at hw'
    have hw_le_succ : (P.width : ℝ) ≤ ((m + k).choose (k - 1) : ℝ) := by
      exact_mod_cast hw_lt_succ.le
    have hring_succ : Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k ≤
        ((m + k).choose k : ℝ) + ((n - m - 1 : ℕ) : ℝ) * ((m + k).choose (k - 1) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hw_le_succ (Nat.cast_nonneg (n - m - 1))
      linarith
    have hB_pos : (0 : ℝ) < ((m + k).choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hdiv_ub : Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k /
          ((m + k).choose k : ℝ) ≤
        1 + (k : ℝ) * ((n - m - 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := by
      have hid := Nat.choose_succ_right_eq (m + k) (k - 1)
      rw [show (k - 1) + 1 = k by omega, show m + k - (k - 1) = m + 1 by omega] at hid
      have hid_real : ((m + k).choose k : ℝ) * (k : ℝ) =
          ((m + k).choose (k - 1) : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast hid
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hratio : ((m + k).choose (k - 1) : ℝ) / ((m + k).choose k : ℝ) =
          (k : ℝ) / ((m : ℝ) + 1) := by
        rw [div_eq_div_iff hB_pos.ne' hm1_pos.ne']
        linarith
      rw [div_le_iff₀ hB_pos]
      calc Ring.choose ((n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1) k
          ≤ ((m + k).choose k : ℝ) + ((n - m - 1 : ℕ) : ℝ) * ((m + k).choose (k - 1) : ℝ) :=
            hring_succ
        _ = (1 + ((n - m - 1 : ℕ) : ℝ) *
              (((m + k).choose (k - 1) : ℝ) / ((m + k).choose k : ℝ))) *
              ((m + k).choose k : ℝ) := by
            field_simp
        _ = (1 + (k : ℝ) * ((n - m - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) *
              ((m + k).choose k : ℝ) := by
            rw [hratio]
            ring
    let A : ℝ := (n : ℝ) - 2 * ((k : ℝ) - 1) * Δ + (k : ℝ) - 1
    let t : ℝ := ((n : ℝ) - (m : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 1) / ((m : ℝ) + (k : ℝ))
    have hmk_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by positivity
    have ht_nonneg : 0 ≤ t := by
      apply div_nonneg _ hmk_pos.le
      linarith
    have hBA : ((m + k : ℕ) : ℝ) ≤ A := by
      rw [Nat.cast_add]
      dsimp only [A]
      linarith
    have hpow_div := pow_div_le_ringChoose_div_choose hk1 (by omega : k ≤ m + k) hBA
    have h1t_eq : 1 + t = A / ((m + k : ℕ) : ℝ) := by
      dsimp only [A, t]
      rw [Nat.cast_add]
      field_simp
      ring
    have hquad := one_add_quad_le_pow ht_nonneg k
    rw [h1t_eq] at hquad
    have hcomb : 1 + (k : ℝ) * t + ((k * (k - 1) : ℕ) : ℝ) / 2 * t ^ 2 ≤
        1 + (k : ℝ) * ((n - m - 1 : ℕ) : ℝ) / ((m : ℝ) + 1) :=
      hquad.trans (hpow_div.trans hdiv_ub)
    have hsub_nm1 : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
      have hm_n1 : m + 1 ≤ n := by omega
      rw [show n - m - 1 = n - (m + 1) by omega, Nat.cast_sub hm_n1, Nat.cast_add, Nat.cast_one]
      ring
    have hkk1_cast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one]
    rw [hsub_nm1, hkk1_cast] at hcomb
    have hquad_mul : ((n : ℝ) - (m : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 1) ^ 2 ≤
        2 * ((m : ℝ) + (k : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) +
          4 * ((m : ℝ) + (k : ℝ)) * Δ := by
      have hstep1 : (k : ℝ) * (((k : ℝ) - 1) / 2 * t ^ 2) ≤
          (k : ℝ) * (((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) - t) := by
        have hrewL : (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 2 =
            (k : ℝ) * (((k : ℝ) - 1) / 2 * t ^ 2) := by ring
        have hrewR : (k : ℝ) * ((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) =
            (k : ℝ) * (((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1)) := by ring
        linarith
      have hstep2 : ((k : ℝ) - 1) / 2 * t ^ 2 ≤
          ((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) - t :=
        le_of_mul_le_mul_left hstep1 hk_pos
      have hmul_mk : ((k : ℝ) - 1) / 2 * ((n : ℝ) - (m : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 1) ^ 2 =
          ((m : ℝ) + (k : ℝ)) ^ 2 * (((k : ℝ) - 1) / 2 * t ^ 2) := by
        dsimp only [t]
        field_simp
      have hid_rhs : ((m : ℝ) + (k : ℝ)) ^ 2 *
            (((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) - t) =
          ((k : ℝ) - 1) / 2 * (2 * ((m : ℝ) + (k : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) +
            4 * ((m : ℝ) + (k : ℝ)) * Δ) := by
        dsimp only [t]
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        field_simp
        ring
      have hmul_pos :=
        mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ ((m : ℝ) + (k : ℝ)) ^ 2 by positivity)
      rw [← hmul_mk, hid_rhs] at hmul_pos
      exact le_of_mul_le_mul_left hmul_pos (by positivity : (0 : ℝ) < ((k : ℝ) - 1) / 2)
    have hmk_le_n : (m : ℝ) + (k : ℝ) ≤ (n : ℝ) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2k1_ge_k : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
      have h2k1Δ_ge_k : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) * Δ :=
        h2k1_ge_k.trans (le_mul_of_one_le_right (by positivity) hΔ1)
      linarith
    have hmk_div_m1 : ((m : ℝ) + (k : ℝ)) / ((m : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have hkm_real : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_k
      linarith
    have hterm1 : 2 * ((m : ℝ) + (k : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) ≤
        4 * (n : ℝ) := by
      have h1 : 2 * ((m : ℝ) + (k : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) / ((m : ℝ) + 1) =
          2 * (((m : ℝ) + (k : ℝ)) / ((m : ℝ) + 1)) * ((n : ℝ) - (m : ℝ) - 1) := by ring
      rw [h1]
      have hnm1 : (n : ℝ) - (m : ℝ) - 1 ≤ (n : ℝ) := by linarith
      have hnm1_nn : 0 ≤ (n : ℝ) - (m : ℝ) - 1 := by
        have hm_n1 : m + 1 ≤ n := by omega
        have hreal : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm_n1
        linarith
      calc 2 * (((m : ℝ) + (k : ℝ)) / ((m : ℝ) + 1)) * ((n : ℝ) - (m : ℝ) - 1)
          ≤ 2 * 2 * (n : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmk_div_m1 (by norm_num))
              hnm1 hnm1_nn (by norm_num)
        _ = 4 * (n : ℝ) := by ring
    have hterm2 : 4 * ((m : ℝ) + (k : ℝ)) * Δ ≤ 4 * (n : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmk_le_n (by norm_num)) hΔ0
    have h4n_le : 4 * (n : ℝ) ≤ 4 * (n : ℝ) * Δ := by
      calc 4 * (n : ℝ) = 4 * (n : ℝ) * 1 := by ring
        _ ≤ 4 * (n : ℝ) * Δ := mul_le_mul_of_nonneg_left hΔ1 (by positivity)
    have hsq_le : ((n : ℝ) - (m : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 1) ^ 2 ≤ 8 * ((n : ℝ) * Δ) := by
      linarith
    have hdiff_nn : 0 ≤ (n : ℝ) - (m : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 1 := by linarith
    have hsqrt_le : (n : ℝ) - (m : ℝ) - 2 * ((k : ℝ) - 1) * Δ - 1 ≤
        Real.sqrt (8 * ((n : ℝ) * Δ)) := by
      rw [← Real.sqrt_sq hdiff_nn]
      exact Real.sqrt_le_sqrt hsq_le
    have h8_le_9 : Real.sqrt (8 * ((n : ℝ) * Δ)) ≤ 3 * Real.sqrt ((n : ℝ) * Δ) := by
      have hle : 8 * ((n : ℝ) * Δ) ≤ 3 ^ 2 * ((n : ℝ) * Δ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      calc Real.sqrt (8 * ((n : ℝ) * Δ))
          ≤ Real.sqrt (3 ^ 2 * ((n : ℝ) * Δ)) := Real.sqrt_le_sqrt hle
        _ = 3 * Real.sqrt ((n : ℝ) * Δ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have h1_le_sqrt : 1 ≤ Real.sqrt ((n : ℝ) * Δ) := by linarith
    linarith

/-- Floor binomial form of `kCounter_smallErr_width_lb` (note: if the quantity inside `⌊·⌋` is
negative, `Int.toNat` evaluates to `0` and `0.choose (k - 1) = 0 ≤ P.width` holds trivially). -/
theorem kCounter_smallErr_choose_le_width {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ (n : ℝ) / (10 * ((k : ℝ) - 1)))
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P) :
    (Int.toNat ⌊(n : ℝ) + (k : ℝ) - 1 - 2 * ((k : ℝ) - 1) * Δ -
        5 * Real.sqrt ((n : ℝ) * Δ)⌋).choose (k - 1) ≤ P.width := by
  obtain ⟨hm_le, hm_ch⟩ := kCounter_smallErr_width_lb hk hn hΔ1 hΔn hP
  let m := kCounterThreshold k n P.width
  have hreal : (n : ℝ) + (k : ℝ) - 1 - 2 * ((k : ℝ) - 1) * Δ - 5 * Real.sqrt ((n : ℝ) * Δ) ≤
      ((m + k - 1 : ℕ) : ℝ) := by
    have hk1 : 1 ≤ k := by omega
    rw [Nat.cast_sub (by omega : 1 ≤ m + k), Nat.cast_add, Nat.cast_one]
    linarith
  have hfl : ⌊(n : ℝ) + (k : ℝ) - 1 - 2 * ((k : ℝ) - 1) * Δ - 5 * Real.sqrt ((n : ℝ) * Δ)⌋ ≤
      ((m + k - 1 : ℕ) : ℤ) := by
    have hmono := Int.floor_mono hreal
    rwa [Int.floor_natCast] at hmono
  have htoNat : Int.toNat ⌊(n : ℝ) + (k : ℝ) - 1 - 2 * ((k : ℝ) - 1) * Δ -
      5 * Real.sqrt ((n : ℝ) * Δ)⌋ ≤ m + k - 1 := by
    have h := Int.toNat_le_toNat hfl
    simpa using h
  exact (Nat.choose_le_choose (k - 1) htoNat).trans hm_ch

/-- Existential small-error width lower bound: there exists
`C > 0` such that for all `k ≥ 2`, `n ≥ 10 * k`, `1 ≤ Δ ≤ n / (10 (k - 1))`, and any ROBP `P`
solving `ApproxCount_{k-counter}[n, Δ]`,
`(Int.toNat ⌊n + k - 1 - 2 (k - 1) Δ - C √(n Δ)⌋).choose (k - 1) ≤ P.width`. -/
theorem kCounter_smallErr_width_lb_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (Δ : ℝ) (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)),
      2 ≤ k → 10 * k ≤ n → 1 ≤ Δ → Δ ≤ (n : ℝ) / (10 * ((k : ℝ) - 1)) →
      ComputesApproxCountK k n Δ P →
        (Int.toNat ⌊(n : ℝ) + (k : ℝ) - 1 - 2 * ((k : ℝ) - 1) * Δ -
          C * Real.sqrt ((n : ℝ) * Δ)⌋).choose (k - 1) ≤ P.width :=
  ⟨5, by norm_num, fun _ _ _ _ hk hn hΔ1 hΔn hP ↦
    kCounter_smallErr_choose_le_width hk hn hΔ1 hΔn hP⟩

end SmallErrorCorollary

end Papers.arxiv_2406_12149
