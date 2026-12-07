module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan P Williams, Yang Liu, "Decision
   theory via model-free generalized fiducial inference", arXiv:2405.10458v1,
   https://arxiv.org/abs/2405.10458. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.OrderClosed

/-!
# Convex Endpoint Bounds, Interval Suprema, and Adjacent-Maximum Telescoping

Convex-loss interval extrema and adjacent-maximum telescoping identities used for the Dempster–Hill
reduction of the MFGF upper risk in Section 3.1 of
`manuscript_mfgf_risk.tex`.

## Main declarations

- `convexOn_bddAbove_Icc`: boundedness above of a convex function on `[u, v]`.
- `sSup_image_Icc_eq_max`, `sSup_image_Ioc_eq_max`, `sSup_image_Ico_eq_max`,
  `sSup_image_Ioo_eq_max`, `continuousWithinAt_of_convexOn_Icc`: supremum of a convex function over
  closed, half-open, and open intervals equals the maximum of its endpoint values (with automatic
  continuity at interior points of `[a, b]`).
- `sum_max_adj_eq_sum_sub_inf'`: for any convex function `f` and monotone tuple
  `x : Fin (n + 2) → ℝ`, the sum of adjacent endpoint maxima telescopes to the total sum minus the
  minimum value along the tuple.
- `paddedOrderStats`, `paddedOrderStats_def`, `monotone_paddedOrderStats`,
  `paddedOrderStats_mem_Icc`, `sum_paddedOrderStats`, `inf'_paddedOrderStats_eq`,
  `sum_max_adj_paddedOrderStats`, `max_endpoints_le_boundaryExcess`,
  `boundaryExcess_le_add_endpoints`, `empiricalMean_le_max_endpoints`: padded order statistics
  `(a, Y_(1), ..., Y_(n), b)`, exact Dempster–Hill convex-loss sum telescoping, nonnegativity and
  endpoint dominance of the boundary excess `M(ϑ)`, and the convex empirical-mean endpoint bound.

## Source correspondence

- `manuscript_mfgf_risk.tex` (`arXiv:2405.10458v1`):
  - Eq. (8) (`manuscript_mfgf_risk.tex:203-205`): `sSup_image_Ioc_eq_max`,
    `sSup_image_Ioo_eq_max`, `sSup_image_Icc_eq_max`, `continuousWithinAt_of_convexOn_Icc`.
  - Eq. (9) (`manuscript_mfgf_risk.tex:207-211`): `sum_max_adj_eq_sum_sub_inf'`,
    `sum_max_adj_paddedOrderStats`.
  - Eq. (10) (`manuscript_mfgf_risk.tex:243-248`) and Eq. (12)
    (`manuscript_mfgf_risk.tex:258-263`): `max_endpoints_le_boundaryExcess`,
    `boundaryExcess_le_add_endpoints`, `empiricalMean_le_max_endpoints`.
-/

public section

namespace Papers.arxiv_2405_10458

open Filter Finset Set
open scoped Topology

section ConvexIntervalSupremum

/-- On any subset `s` containing `u ≤ v`, a function convex on `s` is bounded above on `[u, v]`
by `max (f u) (f v)`. -/
theorem convexOn_bddAbove_Icc {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) :
    BddAbove (f '' Icc u v) := by
  refine ⟨max (f u) (f v), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hf.le_max_of_mem_Icc hu hv hz

/-- The supremum of a function convex on `s` over `[u, v]` (`u ≤ v`, `u ∈ s`, `v ∈ s`) equals
`max (f u) (f v)`. -/
theorem sSup_image_Icc_eq_max {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≤ v) :
    sSup (f '' Icc u v) = max (f u) (f v) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Nonempty.image f (nonempty_Icc.mpr huv)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hf.le_max_of_mem_Icc hu hv hz
  · have hbdd := convexOn_bddAbove_Icc hf hu hv
    exact max_le
      (le_csSup hbdd (mem_image_of_mem f (left_mem_Icc.mpr huv)))
      (le_csSup hbdd (mem_image_of_mem f (right_mem_Icc.mpr huv)))

/-- On a half-open interval `(u, v]` with `u < v` inside a convex domain `s`, if `f` is right-
continuous at `u` (which holds automatically in the interior of `[a, b]`), then
`sSup (f '' Ioc u v) = max (f u) (f v)`. -/
theorem sSup_image_Ioc_eq_max {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v)
    (hcont : ContinuousWithinAt f (Ici u) u) :
    sSup (f '' Ioc u v) = max (f u) (f v) := by
  have hne : (Ioc u v).Nonempty := nonempty_Ioc.mpr huv
  have hbdd : BddAbove (f '' Ioc u v) :=
    (convexOn_bddAbove_Icc hf hu hv).mono (image_mono Ioc_subset_Icc_self)
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hf.le_max_of_mem_Icc hu hv (Ioc_subset_Icc_self hz)
  · refine max_le ?_ (le_csSup hbdd (mem_image_of_mem f (right_mem_Ioc.mpr huv)))
    have htend : Tendsto f (𝓝[Ioc u v] u) (𝓝 (f u)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono u fun _ hx ↦ hx.1.le)
    have hmem : ∀ᶠ y in 𝓝[Ioc u v] u, f y ≤ sSup (f '' Ioc u v) :=
      eventually_mem_nhdsWithin.mono fun y hy ↦ le_csSup hbdd (mem_image_of_mem f hy)
    have hne_flt : (𝓝[Ioc u v] u).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc huv.ne]
      exact left_mem_Icc.mpr huv.le
    exact le_of_tendsto htend hmem

/-- On a half-open interval `[u, v)` with `u < v` inside a convex domain `s`, if `f` is left-
continuous at `v`, then `sSup (f '' Ico u v) = max (f u) (f v)`. -/
theorem sSup_image_Ico_eq_max {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v)
    (hcont : ContinuousWithinAt f (Iic v) v) :
    sSup (f '' Ico u v) = max (f u) (f v) := by
  have hne : (Ico u v).Nonempty := nonempty_Ico.mpr huv
  have hbdd : BddAbove (f '' Ico u v) :=
    (convexOn_bddAbove_Icc hf hu hv).mono (image_mono Ico_subset_Icc_self)
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hf.le_max_of_mem_Icc hu hv (Ico_subset_Icc_self hz)
  · refine max_le (le_csSup hbdd (mem_image_of_mem f (left_mem_Ico.mpr huv))) ?_
    have htend : Tendsto f (𝓝[Ico u v] v) (𝓝 (f v)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono v fun _ hx ↦ hx.2.le)
    have hmem : ∀ᶠ y in 𝓝[Ico u v] v, f y ≤ sSup (f '' Ico u v) :=
      eventually_mem_nhdsWithin.mono fun y hy ↦ le_csSup hbdd (mem_image_of_mem f hy)
    have hne_flt : (𝓝[Ico u v] v).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico huv.ne]
      exact right_mem_Icc.mpr huv.le
    exact le_of_tendsto htend hmem

/-- On an open interval `(u, v)` with `u < v` inside a convex domain `s`, if `f` is right-continuous
at `u` and left-continuous at `v`, then `sSup (f '' Ioo u v) = max (f u) (f v)`. -/
theorem sSup_image_Ioo_eq_max {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v)
    (hcont_u : ContinuousWithinAt f (Ici u) u) (hcont_v : ContinuousWithinAt f (Iic v) v) :
    sSup (f '' Ioo u v) = max (f u) (f v) := by
  have hne : (Ioo u v).Nonempty := nonempty_Ioo.mpr huv
  have hbdd : BddAbove (f '' Ioo u v) :=
    (convexOn_bddAbove_Icc hf hu hv).mono (image_mono Ioo_subset_Icc_self)
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hf.le_max_of_mem_Icc hu hv (Ioo_subset_Icc_self hz)
  · refine max_le ?_ ?_
    · have htend : Tendsto f (𝓝[Ioo u v] u) (𝓝 (f u)) :=
        hcont_u.tendsto.mono_left (nhdsWithin_mono u fun _ hx ↦ hx.1.le)
      have hmem : ∀ᶠ y in 𝓝[Ioo u v] u, f y ≤ sSup (f '' Ioo u v) :=
        eventually_mem_nhdsWithin.mono fun y hy ↦ le_csSup hbdd (mem_image_of_mem f hy)
      have hne_flt : (𝓝[Ioo u v] u).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo huv.ne]
        exact left_mem_Icc.mpr huv.le
      exact le_of_tendsto htend hmem
    · have htend : Tendsto f (𝓝[Ioo u v] v) (𝓝 (f v)) :=
        hcont_v.tendsto.mono_left (nhdsWithin_mono v fun _ hx ↦ hx.2.le)
      have hmem : ∀ᶠ y in 𝓝[Ioo u v] v, f y ≤ sSup (f '' Ioo u v) :=
        eventually_mem_nhdsWithin.mono fun y hy ↦ le_csSup hbdd (mem_image_of_mem f hy)
      have hne_flt : (𝓝[Ioo u v] v).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo huv.ne]
        exact right_mem_Icc.mpr huv.le
      exact le_of_tendsto htend hmem

/-- Interior points of `[a, b]` automatically inherit two-sided continuity from
`ConvexOn ℝ (Icc a b) f`. -/
theorem continuousWithinAt_of_convexOn_Icc {a b u : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hau : a < u) (hub : u < b) :
    ContinuousWithinAt f (Ici u) u ∧ ContinuousWithinAt f (Iic u) u := by
  have hcont : ContinuousOn f (Ioo a b) := by
    simpa [interior_Icc] using (hf.continuousOn_interior : ContinuousOn f (interior (Icc a b)))
  have hAt : ContinuousAt f u :=
    (hcont u ⟨hau, hub⟩).continuousAt (Ioo_mem_nhds hau hub)
  exact ⟨hAt.continuousWithinAt, hAt.continuousWithinAt⟩

end ConvexIntervalSupremum

section TelescopingAdjacentMax

/-- **Adjacent-maximum telescoping identity for convex functions.** For any `f : ℝ → ℝ` convex on
a set `s` and any monotone tuple `x : Fin (n + 2) → ℝ` taking values in `s`,
`∑ v : Fin (n + 1), max (f (x v.castSucc)) (f (x v.succ))` equals
`∑ j : Fin (n + 2), f (x j) - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f (x j))`. -/
theorem sum_max_adj_eq_sum_sub_inf' {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x : Fin (n + 2) → ℝ} (hx : Monotone x) (hxs : ∀ j, x j ∈ s) :
    ∑ v : Fin (n + 1), max (f (x v.castSucc)) (f (x v.succ)) =
      (∑ j : Fin (n + 2), f (x j)) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f (x j)) := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j : Fin (n + 2) ↦ f (x j))
    Finset.univ_nonempty
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f (x j)) = f (x j₀) := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ j₀)) ?_
    exact (Finset.le_inf'_iff _ _).mpr fun j _ ↦ hj₀ j (Finset.mem_univ j)
  rw [hinf]
  let S₁ : Finset (Fin (n + 1)) := Finset.univ.filter fun v ↦ (v : ℕ) < (j₀ : ℕ)
  let S₂ : Finset (Fin (n + 1)) := Finset.univ.filter fun v ↦ ¬ (v : ℕ) < (j₀ : ℕ)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
    (fun v ↦ (v : ℕ) < (j₀ : ℕ))
    (fun v ↦ max (f (x v.castSucc)) (f (x v.succ)))).symm
  have hS₁ : ∑ v ∈ S₁, max (f (x v.castSucc)) (f (x v.succ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ (j : ℕ) < (j₀ : ℕ)), f (x j) := by
    have hcongr : ∑ v ∈ S₁, max (f (x v.castSucc)) (f (x v.succ)) =
        ∑ v ∈ S₁, f (x v.castSucc) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_lt : (v : ℕ) < (j₀ : ℕ) := (Finset.mem_filter.mp hv).2
      have hv_succ_le : v.succ ≤ j₀ := by simpa [Fin.le_def] using hv_lt
      have hle_j₀ : f (x j₀) ≤ f (x v.castSucc) := hj₀ v.castSucc (Finset.mem_univ _)
      have hconv_le : f (x v.succ) ≤ max (f (x v.castSucc)) (f (x j₀)) :=
        hf.le_max_of_mem_Icc (hxs v.castSucc) (hxs j₀)
          ⟨hx (Fin.castSucc_le_succ v), hx hv_succ_le⟩
      rw [max_eq_left hle_j₀] at hconv_le
      exact max_eq_left hconv_le
    rw [hcongr]
    refine Finset.sum_bij (fun v _ ↦ v.castSucc) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, true_and] at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ h
      exact Fin.castSucc_injective _ h
    · intro j hj
      have hj_lt : (j : ℕ) < (j₀ : ℕ) := (Finset.mem_filter.mp hj).2
      have hj_bn : (j : ℕ) < n + 1 := Nat.lt_of_lt_of_le hj_lt (Nat.le_of_lt_succ j₀.isLt)
      refine ⟨⟨j.val, hj_bn⟩, ?_, Fin.ext rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj_lt
    · intro _ _; rfl
  have hS₂ : ∑ v ∈ S₂, max (f (x v.castSucc)) (f (x v.succ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ (j₀ : ℕ) < (j : ℕ)), f (x j) := by
    have hcongr : ∑ v ∈ S₂, max (f (x v.castSucc)) (f (x v.succ)) =
        ∑ v ∈ S₂, f (x v.succ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_ge : (j₀ : ℕ) ≤ (v : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hv).2
      have hj₀_le : j₀ ≤ v.castSucc := by simpa [Fin.le_def] using hv_ge
      have hle_j₀ : f (x j₀) ≤ f (x v.succ) := hj₀ v.succ (Finset.mem_univ _)
      have hconv_le : f (x v.castSucc) ≤ max (f (x j₀)) (f (x v.succ)) :=
        hf.le_max_of_mem_Icc (hxs j₀) (hxs v.succ)
          ⟨hx hj₀_le, hx (Fin.castSucc_le_succ v)⟩
      rw [max_eq_right hle_j₀] at hconv_le
      exact max_eq_right hconv_le
    rw [hcongr]
    refine Finset.sum_bij (fun v _ ↦ v.succ) ?_ ?_ ?_ ?_
    · intro v hv
      have hv_ge : (j₀ : ℕ) ≤ (v : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hv).2
      simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_succ, true_and]
      omega
    · intro v₁ _ v₂ _ h
      exact Fin.succ_injective _ h
    · intro j hj
      have hj_gt : (j₀ : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
      have hj_isLt : (j : ℕ) < n + 2 := j.isLt
      have hj_bn : (j : ℕ) - 1 < n + 1 := by omega
      refine ⟨⟨(j : ℕ) - 1, hj_bn⟩, ?_, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro _ _; rfl
  have hunion :
      Finset.univ.filter (fun j : Fin (n + 2) ↦ (j : ℕ) < (j₀ : ℕ)) ∪
        Finset.univ.filter (fun j : Fin (n + 2) ↦ (j₀ : ℕ) < (j : ℕ)) =
        Finset.univ.erase j₀ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨hj.elim ne_of_lt ne_of_gt, trivial⟩, fun ⟨hne, _⟩ ↦ lt_or_gt_of_ne hne⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (n + 2) ↦ (j : ℕ) < (j₀ : ℕ)))
      (Finset.univ.filter (fun j : Fin (n + 2) ↦ (j₀ : ℕ) < (j : ℕ))) := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    omega
  have hsum_erase : (∑ j ∈ Finset.univ.erase j₀, f (x j)) =
      (∑ j : Fin (n + 2), f (x j)) - f (x j₀) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f (x j)) (Finset.mem_univ j₀)]
    ring
  rw [hsplit]
  change (∑ v ∈ S₁, max (f (x v.castSucc)) (f (x v.succ))) +
      (∑ v ∈ S₂, max (f (x v.castSucc)) (f (x v.succ))) = _
  rw [hS₁, hS₂, ← Finset.sum_union hdisj, hunion, hsum_erase]

end TelescopingAdjacentMax

section PaddedOrderStatistics

/-- The `(n + 2)`-tuple `(a, y_(0), ..., y_(n-1), b)` obtained by sorting `y : Fin n → ℝ` into
ascending order and padding with endpoints `a` and `b`. -/
@[expose] noncomputable def paddedOrderStats {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons a (Fin.snoc (fun i : Fin n ↦ TauCeti.orderStatistic i y) b)

/-- Definitional unfolding of `paddedOrderStats`. -/
lemma paddedOrderStats_def {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) :
    paddedOrderStats a b y =
      Fin.cons a (Fin.snoc (fun i : Fin n ↦ TauCeti.orderStatistic i y) b) := rfl

/-- Boundary evaluation of `paddedOrderStats` at index `0`. -/
@[simp, grind =] lemma paddedOrderStats_zero {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) :
    paddedOrderStats a b y 0 = a := by
  simp [paddedOrderStats_def]

/-- Boundary evaluation of `paddedOrderStats` at index `Fin.last (n + 1)`. -/
@[simp, grind =] lemma paddedOrderStats_last {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) :
    paddedOrderStats a b y (Fin.last (n + 1)) = b := by
  rw [paddedOrderStats_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- Interior evaluation of `paddedOrderStats` at `i.castSucc.succ` equals the `i`-th order
statistic of `y`. -/
@[simp, grind =] lemma paddedOrderStats_succ_castSucc {n : ℕ} (a b : ℝ) (y : Fin n → ℝ)
    (i : Fin n) :
    paddedOrderStats a b y i.castSucc.succ = TauCeti.orderStatistic i y := by
  simp [paddedOrderStats_def]

/-- Whenever `a ≤ b` and every coordinate `y i ∈ [a, b]`, `paddedOrderStats a b y` is monotone. -/
theorem monotone_paddedOrderStats {n : ℕ} {a b : ℝ} (hab : a ≤ b) {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Icc a b) :
    Monotone (paddedOrderStats a b y) := by
  have hord_mem : ∀ i : Fin n, TauCeti.orderStatistic i y ∈ Icc a b := fun i ↦ by
    rw [TauCeti.orderStatistic_def]
    exact hy (Tuple.sort y i)
  have hord_mono : Monotone (fun i : Fin n ↦ TauCeti.orderStatistic i y) := fun i₁ i₂ hii ↦ by
    simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort y hii
  have hsnoc_mono : Monotone (Fin.snoc (fun i : Fin n ↦ TauCeti.orderStatistic i y) b) := by
    intro k₁ k₂ hk
    revert k₁ hk
    refine Fin.lastCases ?_ (fun k₂' k₁ hk ↦ ?_) k₂
    · refine Fin.lastCases (fun _ ↦ le_rfl) (fun k₁' _ ↦ ?_)
      simpa using (hord_mem k₁').2
    · revert hk
      refine Fin.lastCases (fun hk_false ↦ ?_) (fun k₁' hk'' ↦ ?_) k₁
      · exact False.elim (Fin.not_le.mpr (Fin.castSucc_lt_last k₂') hk_false)
      · have hle : k₁' ≤ k₂' := Fin.castSucc_le_castSucc_iff.mp hk''
        simpa using hord_mono hle
  intro j₁ j₂ hj
  revert j₂ hj
  refine Fin.cases ?_ (fun k₁ j₂ hj ↦ ?_) j₁
  · refine Fin.cases (fun _ ↦ le_rfl) (fun k _ ↦ ?_)
    simp only [paddedOrderStats_def, Fin.cons_zero, Fin.cons_succ]
    refine Fin.lastCases (by simp [hab]) (fun i ↦ ?_) k
    simpa using (hord_mem i).1
  · revert hj
    refine Fin.cases (fun h_abs ↦ False.elim (Fin.not_le.mpr (Fin.succ_pos k₁) h_abs))
      (fun k₂ hle' ↦ ?_) j₂
    simp only [paddedOrderStats_def, Fin.cons_succ]
    exact hsnoc_mono (Fin.succ_le_succ_iff.mp hle')

/-- Every entry of `paddedOrderStats a b y` lies in `[a, b]` when `a ≤ b` and
`∀ i, y i ∈ [a, b]`. -/
theorem paddedOrderStats_mem_Icc {n : ℕ} {a b : ℝ} (hab : a ≤ b) {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Icc a b) (j : Fin (n + 2)) :
    paddedOrderStats a b y j ∈ Icc a b := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [paddedOrderStats_zero]
    exact ⟨le_rfl, hab⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [Fin.succ_last, paddedOrderStats_last]
      exact ⟨hab, le_rfl⟩
    · simp only [paddedOrderStats_succ_castSucc, TauCeti.orderStatistic_def]
      exact hy (Tuple.sort y i)

/-- Sum of `f` over `paddedOrderStats a b y` equals `f a + ∑ i, f (y i) + f b`. -/
theorem sum_paddedOrderStats {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ j : Fin (n + 2), f (paddedOrderStats a b y j) =
      f a + (∑ i : Fin n, f (y i)) + f b := by
  rw [paddedOrderStats_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_castSucc, Fin.snoc_last,
    Fin.snoc_castSucc]
  have hperm : (∑ i : Fin n, f (TauCeti.orderStatistic i y)) = ∑ i : Fin n, f (y i) := by
    simp_rw [TauCeti.orderStatistic_def]
    exact Equiv.sum_comp (Tuple.sort y) (fun i ↦ f (y i))
  rw [hperm]
  ring

/-- The infimum of `f` over `paddedOrderStats a b y` equals the infimum of `f` over the raw
padded tuple `Fin.cons a (Fin.snoc y b)`. -/
theorem inf'_paddedOrderStats_eq {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) (f : ℝ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f (paddedOrderStats a b y j)) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) := by
  refine le_antisymm ?_ ?_
  · refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · exact Finset.inf'_le (fun j ↦ f (paddedOrderStats a b y j)) (Finset.mem_univ 0)
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · exact (Finset.inf'_le (fun j ↦ f (paddedOrderStats a b y j))
          (Finset.mem_univ (Fin.last (n + 1)))).trans_eq (by
            rw [← Fin.succ_last (n := n), Fin.cons_succ, Fin.snoc_last, Fin.succ_last,
              paddedOrderStats_last])
      · exact (Finset.inf'_le (fun j ↦ f (paddedOrderStats a b y j))
          (Finset.mem_univ ((Tuple.sort y).symm i).castSucc.succ)).trans_eq
          (by simp [paddedOrderStats_succ_castSucc, TauCeti.orderStatistic_def])
  · refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · exact Finset.inf'_le
        (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) (Finset.mem_univ 0)
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · exact (Finset.inf'_le
          (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j))
          (Finset.mem_univ (Fin.last (n + 1)))).trans_eq (by
            rw [← Fin.succ_last (n := n), Fin.cons_succ, Fin.snoc_last, Fin.succ_last,
              paddedOrderStats_last])
      · exact (Finset.inf'_le
          (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j))
          (Finset.mem_univ (Tuple.sort y i).castSucc.succ)).trans_eq
          (by simp [paddedOrderStats_succ_castSucc, TauCeti.orderStatistic_def])

/-- **Dempster–Hill convex-loss sum identity.** For any convex function `f` on `[a, b]` and any
sample `y : Fin n → ℝ` inside `[a, b]`, the sum of adjacent endpoint maxima over
`paddedOrderStats a b y` equals
`(∑ i, f (y i)) + (f a + f b - inf' (Fin.cons a (Fin.snoc y b)))`. -/
theorem sum_max_adj_paddedOrderStats {n : ℕ} {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc a b) :
    ∑ v : Fin (n + 1),
        max (f (paddedOrderStats a b y v.castSucc)) (f (paddedOrderStats a b y v.succ)) =
      (∑ i : Fin n, f (y i)) +
        (f a + f b -
          Finset.univ.inf' Finset.univ_nonempty
            (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j))) := by
  rw [sum_max_adj_eq_sum_sub_inf' hf (monotone_paddedOrderStats hab hy)
    (paddedOrderStats_mem_Icc hab hy), sum_paddedOrderStats, inf'_paddedOrderStats_eq]
  ring

/-- **Boundary-excess lower bound.** The excess term
`M_y := f a + f b - inf' (Fin.cons a (Fin.snoc y b))` always satisfies `max (f a) (f b) ≤ M_y`. -/
theorem max_endpoints_le_boundaryExcess {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) (f : ℝ → ℝ) :
    max (f a) (f b) ≤
      f a + f b -
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) := by
  have ha : Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) ≤ f a :=
    (Finset.inf'_le (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j))
      (Finset.mem_univ 0)).trans_eq (by simp)
  have hb : Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) ≤ f b :=
    (Finset.inf'_le (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j))
      (Finset.mem_univ (Fin.last (n + 1)))).trans_eq (by simp [← Fin.succ_last])
  have hmin : Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) ≤ min (f a) (f b) :=
    le_min ha hb
  linarith [min_add_max (f a) (f b)]

/-- **Boundary-excess upper bound.** When `f` is nonnegative on `[a, b]`, `a ≤ b`, and
`∀ i, y i ∈ [a, b]`, the boundary excess is at most `f a + f b`. -/
theorem boundaryExcess_le_add_endpoints {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ z ∈ Icc a b, 0 ≤ f z) (hab : a ≤ b) {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Icc a b) :
    f a + f b -
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) ≤
      f a + f b := by
  have hinf_nonneg :
      0 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ f ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) := by
    refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ hf_nonneg _ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Fin.cons_zero]
      exact ⟨le_rfl, hab⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [Fin.cons_succ, Fin.snoc_last]
        exact ⟨hab, le_rfl⟩
      · simp only [Fin.cons_succ, Fin.snoc_castSucc]
        exact hy i
  linarith

/-- **Convex empirical-mean endpoint bound.** For any function `f` convex on `[a, b]` and sample
`y : Fin n → ℝ` in `[a, b]` (`0 < n`), the sample mean `(n : ℝ)⁻¹ * ∑ i, f (y i)` never exceeds
`max (f a) (f b)`. -/
theorem empiricalMean_le_max_endpoints {n : ℕ} (hn : 0 < n) {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc a b) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, f (y i) ≤ max (f a) (f b) := by
  have hab : a ≤ b := (hy ⟨0, hn⟩).1.trans (hy ⟨0, hn⟩).2
  have hle : ∀ i : Fin n, f (y i) ≤ max (f a) (f b) := fun i ↦
    hf.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (hy i)
  have hsum : ∑ i : Fin n, f (y i) ≤ (n : ℝ) * max (f a) (f b) := by
    calc ∑ i : Fin n, f (y i) ≤ ∑ _i : Fin n, max (f a) (f b) :=
          Finset.sum_le_sum fun i _ ↦ hle i
      _ = (n : ℝ) * max (f a) (f b) := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, f (y i) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * max (f a) (f b)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = max (f a) (f b) := inv_mul_cancel_left₀ hn_pos.ne' _

end PaddedOrderStatistics

end Papers.arxiv_2405_10458
