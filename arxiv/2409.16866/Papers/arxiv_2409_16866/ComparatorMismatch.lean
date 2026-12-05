module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.DelayTimeline

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Virtual Gradient Descent, Delay State Mismatch, and Comparator Path-Length Bounds

This module establishes the virtual projected gradient-descent iterate equivalence for both the
one-point and two-point delayed-feedback algorithms, the delayed state mismatch and horizon-tail
reindexing bounds, and the out-of-order comparator path-length bounds for S. Wang, Z. Wang,
S. Hirche, and K. H. Johansson, *Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`).

## Main declarations

- `Papers.«arxiv-2409.16866».virtualProjSeq`,
  `Papers.«arxiv-2409.16866».virtualProjSeq_zero`,
  `Papers.«arxiv-2409.16866».virtualProjSeq_succ_of_lt`,
  `Papers.«arxiv-2409.16866».virtualProjSeq_mem`,
  `Papers.«arxiv-2409.16866».onePointIterate_eq_virtualProjSeq`,
  `Papers.«arxiv-2409.16866».twoPointIterate_eq_virtualProjSeq`,
  `Papers.«arxiv-2409.16866».norm_sub_virtualProjSeq_le`,
  `Papers.«arxiv-2409.16866».sum_Ico_cumArrivals_virtualToReal_le`,
  `Papers.«arxiv-2409.16866».sum_Ico_cumArrivals_virtualToReal_le_sqrt`,
  `Papers.«arxiv-2409.16866».sum_sub_virtualToReal_le`: virtual projected gradient-descent
  sequence equivalence, delayed state mismatch bound, and virtual-timeline reindexing bounds.
- `Papers.«arxiv-2409.16866».abs_virtualToReal_sub_le`,
  `Papers.«arxiv-2409.16866».sum_norm_virtualToReal_adj_le_max`,
  `Papers.«arxiv-2409.16866».sum_norm_virtualToReal_adj_le`,
  `Papers.«arxiv-2409.16866».sum_norm_virtualToReal_sub_index_le`: out-of-order comparator
  path-length bounds.

## Source correspondence

Corresponds to `3one-point.tex`, `3two-point.tex`, and `6appendix.tex` in `arXiv:2409.16866v3`:
- `3one-point.tex` (`\label{eq:delay state mismatch}`, `\label{eq:virtual mapping}`):
  virtual-timeline iterate representation, delay state mismatch bound, and `2 U \bar{d}`
  horizon-tail reindexing bound.
- `3two-point.tex`: virtual-timeline iterate representation and Cauchy–Schwarz delay-window
  bound (`3two-point.tex:265-274`) for the two-point algorithm.
- `6appendix.tex` (`\label{lemma:comparator}`, `\label{eq:rank displacement}`): statement and
  proof of Lemma 5 (`sum_norm_virtualToReal_adj_le`, `sum_norm_virtualToReal_adj_le_max`),
  rank-displacement bound (`abs_virtualToReal_sub_le`), and auxiliary index-alignment variant
  (`sum_norm_virtualToReal_sub_index_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open PaperLib

private lemma card_fin_filter_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val < m).card = m := by
  trans (Finset.range m).card
  · exact Finset.card_bij (fun x _ ↦ x.val)
      (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
  · exact Finset.card_range m

private lemma card_fin_filter_le {N m : ℕ} (hm : m < N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m).card = m + 1 := by
  have h : (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m) =
      Finset.univ.filter fun x : Fin N ↦ x.val < m + 1 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h, card_fin_filter_lt (Nat.succ_le_of_lt hm)]

/-! ### 1. Virtual Gradient-Descent Iterate Equivalence and State Mismatch -/

section VirtualGradientDescent

/-- Projected gradient-descent sequence along the first `m` slots of `virtualTimeline delays`. -/
def virtualProjSeq {d T : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (delays : Fin T → ℕ)
    (slotGrad : Fin T → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ((virtualTimeline delays).take m).foldl
    (fun cur s ↦ Optimization.convexProj C (cur - η • slotGrad s)) x₀

lemma virtualProjSeq_def {d T : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (delays : Fin T → ℕ)
    (slotGrad : Fin T → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    virtualProjSeq C η x₀ delays slotGrad m =
      ((virtualTimeline delays).take m).foldl
        (fun cur s ↦ Optimization.convexProj C (cur - η • slotGrad s)) x₀ := by
  rfl

/-- At virtual step `0`, `virtualProjSeq` equals the initial point `x₀`. -/
@[simp]
theorem virtualProjSeq_zero {d T : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (delays : Fin T → ℕ)
    (slotGrad : Fin T → EuclideanSpace ℝ (Fin d)) :
    virtualProjSeq C η x₀ delays slotGrad 0 = x₀ := by
  simp [virtualProjSeq_def]

/-- One-step unfolding of `virtualProjSeq` for `m < totalArrivals delays`. -/
theorem virtualProjSeq_succ_of_lt {d T : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (delays : Fin T → ℕ)
    (slotGrad : Fin T → EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : m < totalArrivals delays) :
    virtualProjSeq C η x₀ delays slotGrad (m + 1) =
      Optimization.convexProj C
        (virtualProjSeq C η x₀ delays slotGrad m -
          η • slotGrad (virtualToReal delays ⟨m, hm⟩)) := by
  have hm' : m < (virtualTimeline delays).length := by simpa [totalArrivals_def] using hm
  rw [virtualProjSeq_def, List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, ← virtualProjSeq_def, virtualToReal_def]

/-- Feasibility invariance of `virtualProjSeq` when `x₀ ∈ C` and `C` is nonempty, closed, and
convex. -/
theorem virtualProjSeq_mem {d T : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) (η : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ C) (delays : Fin T → ℕ)
    (slotGrad : Fin T → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    virtualProjSeq C η x₀ delays slotGrad m ∈ C := by
  rw [virtualProjSeq_def]
  induction ((virtualTimeline delays).take m) generalizing x₀ with
  | nil => simpa using hx₀
  | cons s l ih => rw [List.foldl_cons]; exact ih (Optimization.convexProj_mem hCne hCcl hC _)

private lemma take_cumArrivals_virtualTimeline {T : ℕ} (delays : Fin T → ℕ) (k : ℕ) :
    (virtualTimeline delays).take (cumArrivals delays k) =
      ((List.finRange T).take k).flatMap (sortedArrivals delays) := by
  have h1 : virtualTimeline delays =
      ((List.finRange T).take k).flatMap (sortedArrivals delays) ++
        ((List.finRange T).drop k).flatMap (sortedArrivals delays) := by
    rw [virtualTimeline_def, ← List.flatMap_append, List.take_append_drop]
  rw [h1, cumArrivals_def, List.take_left]

/-- At every real slot `k ≤ T`, the one-point trajectory `onePointIterate` equals `virtualProjSeq`
evaluated at `cumArrivals delays k`. -/
theorem onePointIterate_eq_virtualProjSeq {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) {k : ℕ} (hk : k ≤ T) :
    onePointIterate X r δ α η x₀ m delays J u ξ k =
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (fun s ↦ onePointGradEst α δ
          (fun i ↦ J s (onePointPlayed X r δ α η x₀ m delays J u ξ s) (ξ s i))
          (u s : EuclideanSpace ℝ (Fin d)))
        (cumArrivals delays k) := by
  rw [virtualProjSeq_def, take_cumArrivals_virtualTimeline delays k]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < T := Nat.lt_of_succ_le hk
    rw [onePointIterate_succ_of_lt X r δ α η x₀ m delays J u ξ hk', ih (Nat.le_of_lt hk'),
      List.take_add_one, List.getElem?_eq_getElem (by simp [hk']), Option.toList_some,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.foldl_append]
    simp [onePointPlayed_def]

/-- At every real slot `k ≤ T`, the two-point trajectory `twoPointIterate` equals `virtualProjSeq`
evaluated at `cumArrivals delays k`. -/
theorem twoPointIterate_eq_virtualProjSeq {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) {k : ℕ} (hk : k ≤ T) :
    twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ k =
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (fun s ↦ twoPointGradEst α δ
          (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i))
          (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i))
          (u s : EuclideanSpace ℝ (Fin d)))
        (cumArrivals delays k) := by
  rw [virtualProjSeq_def, take_cumArrivals_virtualTimeline delays k]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < T := Nat.lt_of_succ_le hk
    rw [twoPointIterate_succ_of_lt X r δ α η x₀ m delays J u ξ₁ ξ₂ hk', ih (Nat.le_of_lt hk'),
      List.take_add_one, List.getElem?_eq_getElem (by simp [hk']), Option.toList_some,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.foldl_append]
    simp [twoPointPlayedPlus_def, twoPointPlayedMinus_def]

/-- For `k ≤ m ≤ totalArrivals delays`, the Euclidean distance between `virtualProjSeq` at step
`k` and step `m` is bounded by the sum of `η * ‖slotGrad _‖` over `j ∈ Finset.Ico k m`. -/
theorem norm_sub_virtualProjSeq_le {d T : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {η : ℝ} (hη : 0 ≤ η) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ C)
    (delays : Fin T → ℕ) (slotGrad : Fin T → EuclideanSpace ℝ (Fin d))
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ totalArrivals delays) :
    ‖virtualProjSeq C η x₀ delays slotGrad k - virtualProjSeq C η x₀ delays slotGrad m‖ ≤
      ∑ j ∈ Finset.Ico k m,
        if hj : j < totalArrivals delays then
          η * ‖slotGrad (virtualToReal delays ⟨j, hj⟩)‖
        else 0 := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have hm_lt : m < totalArrivals delays := Nat.lt_of_succ_le hm
    have ih' := ih (Nat.le_of_lt hm_lt)
    rw [Finset.sum_Ico_succ_top hkm, dite_eq_left hm_lt, virtualProjSeq_succ_of_lt _ _ _ _ _ hm_lt]
    set xk := virtualProjSeq C η x₀ delays slotGrad k
    set xm := virtualProjSeq C η x₀ delays slotGrad m
    set gm := slotGrad (virtualToReal delays ⟨m, hm_lt⟩)
    have hxm_mem : xm ∈ C := virtualProjSeq_mem hCne hCcl hC η hx₀ delays slotGrad m
    have hproj_step : ‖xm - Optimization.convexProj C (xm - η • gm)‖ ≤ η * ‖gm‖ := by
      have hfix : Optimization.convexProj C xm = xm :=
        Optimization.convexProj_eq_self_of_mem hC hxm_mem
      have hlip := (Optimization.lipschitzWith_one_convexProj hCne hCcl hC).dist_le_mul
        xm (xm - η • gm)
      rw [dist_eq_norm, dist_eq_norm, hfix, show xm - (xm - η • gm) = η • gm by abel,
        norm_smul, Real.norm_of_nonneg hη] at hlip
      simpa using hlip
    calc ‖xk - Optimization.convexProj C (xm - η • gm)‖
        = ‖(xk - xm) + (xm - Optimization.convexProj C (xm - η • gm))‖ := by congr 1; abel
      _ ≤ ‖xk - xm‖ + ‖xm - Optimization.convexProj C (xm - η • gm)‖ := norm_add_le _ _
      _ ≤ (∑ j ∈ Finset.Ico k m, if hj : j < totalArrivals delays then
            η * ‖slotGrad (virtualToReal delays ⟨j, hj⟩)‖ else 0) + η * ‖gm‖ :=
          add_le_add ih' hproj_step

/-- Weighted delay-shift double-sum bound: for nonnegative weights `w` on the virtual timeline,
summing `w j` over `j ∈ [L_{\mu(\tau)}, \tau)` across all `τ` is at most
`2 * dBar * ∑ j, w j`. -/
theorem sum_Ico_cumArrivals_virtualToReal_le {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    {w : Fin (totalArrivals delays) → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (∑ τ : Fin (totalArrivals delays),
      ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
        if hj : j < totalArrivals delays then w ⟨j, hj⟩ else 0) ≤
      2 * (dBar : ℝ) * ∑ j : Fin (totalArrivals delays), w j := by
  let L := totalArrivals delays
  have hinner : ∀ τ : Fin L,
      (∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
        if hj : j < L then w ⟨j, hj⟩ else 0) =
      ∑ j : Fin L,
        (if cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val
          then (1 : ℝ) else 0) * w j := by
    intro τ
    have hfilt : (∑ j : Fin L,
        (if cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val
          then (1 : ℝ) else 0) * w j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦
          cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val), w j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hfilt]
    exact Finset.sum_bij
      (fun j hj ↦ (⟨j, lt_trans (Finset.mem_Ico.mp hj).2 τ.isLt⟩ : Fin L))
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hj⟩)
      (fun _ _ _ _ h ↦ Fin.mk.inj_iff.mp h)
      (fun j hj ↦ ⟨j.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
      (fun j hj ↦ dite_eq_left (lt_trans (Finset.mem_Ico.mp hj).2 τ.isLt))
  have hcnt : ∀ j : Fin L,
      ((Finset.univ.filter fun τ : Fin L ↦
        cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val).card : ℝ) ≤
        2 * (dBar : ℝ) := by
    intro j
    let F := Finset.univ.filter fun τ : Fin L ↦
      cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val
    have hsub : F.image (fun τ : Fin L ↦ τ.val) ⊆
        Finset.Ico (j.val + 1) (j.val + 1 + 2 * dBar) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
      have hcond := (Finset.mem_filter.mp hτ).2
      have hshift := virtualDelayShift_le_two_mul hd_le τ
      rw [virtualDelayShift_apply] at hshift
      rw [Finset.mem_Ico]; omega
    have hcard_nat : F.card ≤ 2 * dBar := by
      calc F.card
          = (F.image (fun τ : Fin L ↦ τ.val)).card :=
            (Finset.card_image_of_injOn fun _ _ _ _ h ↦ Fin.ext h).symm
        _ ≤ (Finset.Ico (j.val + 1) (j.val + 1 + 2 * dBar)).card := Finset.card_le_card hsub
        _ = (j.val + 1 + 2 * dBar) - (j.val + 1) := Nat.card_Ico _ _
        _ = 2 * dBar := by omega
    exact_mod_cast hcard_nat
  calc (∑ τ : Fin L,
        ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then w ⟨j, hj⟩ else 0)
      = ∑ τ : Fin L, ∑ j : Fin L,
          (if cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val
            then (1 : ℝ) else 0) * w j :=
        Finset.sum_congr rfl fun τ _ ↦ hinner τ
    _ = ∑ j : Fin L,
          ((Finset.univ.filter fun τ : Fin L ↦
            cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧
              j.val < τ.val).card : ℝ) * w j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, Finset.card_filter, Nat.cast_sum]
        congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_; split_ifs <;> simp
    _ ≤ ∑ j : Fin L, (2 * (dBar : ℝ)) * w j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcnt j) (hw j)
    _ = 2 * (dBar : ℝ) * ∑ j : Fin L, w j := by rw [← Finset.mul_sum]

private lemma sum_Ico_cumArrivals_virtualToReal_eq_sum_filter {T : ℕ} (delays : Fin T → ℕ)
    (g : Fin (totalArrivals delays) → ℝ) :
    (∑ τ : Fin (totalArrivals delays),
      ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
        if hj : j < totalArrivals delays then g ⟨j, hj⟩ else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (totalArrivals delays) ×
          Fin (totalArrivals delays) ↦
        cumArrivals delays (virtualToReal delays p.1).val ≤ p.2.val ∧ p.2.val < p.1.val),
        g p.2 := by
  let L := totalArrivals delays
  have hinner : ∀ τ : Fin L,
      (∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
        if hj : j < L then g ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦
        cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val), g j := by
    intro τ
    exact Finset.sum_bij
      (fun j hj ↦ (⟨j, lt_trans (Finset.mem_Ico.mp hj).2 τ.isLt⟩ : Fin L))
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hj⟩)
      (fun _ _ _ _ h ↦ Fin.mk.inj_iff.mp h)
      (fun j hj ↦ ⟨j.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
      (fun j hj ↦ dite_eq_left (lt_trans (Finset.mem_Ico.mp hj).2 τ.isLt))
  calc (∑ τ : Fin L,
        ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then g ⟨j, hj⟩ else 0)
      = ∑ τ : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦
          cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val), g j :=
        Finset.sum_congr rfl fun τ _ ↦ hinner τ
    _ = ∑ τ : Fin L, ∑ j : Fin L,
          if cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val
          then g j else 0 := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.sum_filter]
    _ = ∑ p : Fin L × Fin L,
          if cumArrivals delays (virtualToReal delays p.1).val ≤ p.2.val ∧ p.2.val < p.1.val
          then g p.2 else 0 := by
        symm
        exact Fintype.sum_prod_type _
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦
          cumArrivals delays (virtualToReal delays p.1).val ≤ p.2.val ∧ p.2.val < p.1.val),
          g p.2 := by
        rw [Finset.sum_filter]

/-- Cauchy–Schwarz bound on the delayed-window sum of nonnegative weights
(`3two-point.tex:265-274`):
`∑ τ, ∑ j ∈ [L_{μ(τ)}, τ), w j ≤ √(2 * dBar * cumulativeDelay delays * ∑ j, w j ^ 2)`. -/
theorem sum_Ico_cumArrivals_virtualToReal_le_sqrt {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    {w : Fin (totalArrivals delays) → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (∑ τ : Fin (totalArrivals delays),
      ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
        if hj : j < totalArrivals delays then w ⟨j, hj⟩ else 0) ≤
      Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
        ∑ j : Fin (totalArrivals delays), w j ^ 2) := by
  let L := totalArrivals delays
  let P : Finset (Fin L × Fin L) := Finset.univ.filter fun p : Fin L × Fin L ↦
    cumArrivals delays (virtualToReal delays p.1).val ≤ p.2.val ∧ p.2.val < p.1.val
  have hLHS_eq : (∑ τ : Fin L,
        ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then w ⟨j, hj⟩ else 0) =
      ∑ p ∈ P, (1 : ℝ) * w p.2 := by
    simp_rw [one_mul]
    exact sum_Ico_cumArrivals_virtualToReal_eq_sum_filter delays w
  have hP_card : (P.card : ℝ) = cumulativeDelay delays := by
    have hP_nat : P.card =
        ∑ τ : Fin L, (τ.val - cumArrivals delays (virtualToReal delays τ).val) := by
      have hfilt : P.card = ∑ τ : Fin L,
          (Finset.univ.filter fun j : Fin L ↦
            cumArrivals delays (virtualToReal delays τ).val ≤ j.val ∧ j.val < τ.val).card := by
        simp only [P, Finset.card_filter, Fintype.sum_prod_type]
      rw [hfilt]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Nat.card_Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val]
      exact Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, lt_trans (Finset.mem_Ico.mp hi).2 τ.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hi⟩, rfl⟩)
    rw [cumulativeDelay_def, hP_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hle := cumArrivals_virtualToReal_le delays τ
    rw [virtualDelayShift_apply]
    have hcast : ((τ.val - cumArrivals delays (virtualToReal delays τ).val : ℕ) : ℤ) =
        (τ.val : ℤ) - (cumArrivals delays (virtualToReal delays τ).val : ℤ) :=
      Int.ofNat_sub hle
    exact_mod_cast hcast
  have hW_sq : ∑ p ∈ P, w p.2 ^ 2 ≤ 2 * (dBar : ℝ) * ∑ j : Fin L, w j ^ 2 :=
    (sum_Ico_cumArrivals_virtualToReal_eq_sum_filter delays (fun j ↦ w j ^ 2)).symm.trans_le
      (sum_Ico_cumArrivals_virtualToReal_le hd_le
        (w := fun j ↦ w j ^ 2) fun j ↦ sq_nonneg (w j))
  have hLHS_nn : 0 ≤ ∑ τ : Fin L,
      ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
        if hj : j < L then w ⟨j, hj⟩ else 0 :=
    Finset.sum_nonneg fun τ _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact hw _
      · exact le_rfl
  have hsq : (∑ τ : Fin L,
      ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
        if hj : j < L then w ⟨j, hj⟩ else 0) ^ 2 ≤
      2 * (dBar : ℝ) * cumulativeDelay delays * ∑ j : Fin L, w j ^ 2 := by
    calc (∑ τ : Fin L,
          ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
            if hj : j < L then w ⟨j, hj⟩ else 0) ^ 2
        = (∑ p ∈ P, (1 : ℝ) * w p.2) ^ 2 := by rw [hLHS_eq]
      _ ≤ (∑ _p ∈ P, (1 : ℝ) ^ 2) * ∑ p ∈ P, w p.2 ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq P (fun _ ↦ (1 : ℝ)) (fun p ↦ w p.2)
      _ = cumulativeDelay delays * ∑ p ∈ P, w p.2 ^ 2 := by simp [hP_card]
      _ ≤ cumulativeDelay delays * (2 * (dBar : ℝ) * ∑ j : Fin L, w j ^ 2) :=
          mul_le_mul_of_nonneg_left hW_sq (hP_card ▸ Nat.cast_nonneg P.card)
      _ = 2 * (dBar : ℝ) * cumulativeDelay delays * ∑ j : Fin L, w j ^ 2 := by ring
  rw [← Real.sqrt_sq hLHS_nn]
  exact Real.sqrt_le_sqrt hsq

/-- Horizon-to-virtual difference sum bound: when `delays t ≤ dBar` and `|f t|, |g t| ≤ U`,
reindexing `∑ t, (f t - g t)` over the utilized virtual timeline incurs at most `2 * U * dBar`
from unreceived tail batches. -/
theorem sum_sub_virtualToReal_le {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) {U : ℝ} (hU : 0 ≤ U) {f g : Fin T → ℝ}
    (hf : ∀ t, |f t| ≤ U) (hg : ∀ t, |g t| ≤ U) :
    (∑ t : Fin T, (f t - g t)) ≤
      (∑ τ : Fin (totalArrivals delays),
        (f (virtualToReal delays τ) - g (virtualToReal delays τ))) +
        2 * U * (dBar : ℝ) := by
  classical
  let Im : Finset (Fin T) := Finset.univ.image (virtualToReal delays)
  have hsplit : (∑ t ∈ Im, (f t - g t)) + (∑ t ∈ Imᶜ, (f t - g t)) =
      ∑ t : Fin T, (f t - g t) :=
    Finset.sum_add_sum_compl Im (fun t ↦ f t - g t)
  have himg : ∑ t ∈ Im, (f t - g t) =
      ∑ τ : Fin (totalArrivals delays),
        (f (virtualToReal delays τ) - g (virtualToReal delays τ)) :=
    Finset.sum_image fun _ _ _ _ h ↦ virtualToReal_injective delays h
  have hcard_im : Im.card = totalArrivals delays := by
    rw [Finset.card_image_of_injective _ (virtualToReal_injective delays), Finset.card_fin]
  have hcard_compl : Imᶜ.card ≤ dBar := by
    have hrem := horizon_sub_totalArrivals_le hd_le
    rw [Finset.card_compl, Fintype.card_fin, hcard_im]
    omega
  have hcard_r : (Imᶜ.card : ℝ) ≤ (dBar : ℝ) := Nat.cast_le.mpr hcard_compl
  have htail : ∑ t ∈ Imᶜ, (f t - g t) ≤ 2 * U * (dBar : ℝ) := by
    calc ∑ t ∈ Imᶜ, (f t - g t)
        ≤ ∑ _t ∈ Imᶜ, (2 * U) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have h1 : f t - g t ≤ |f t - g t| := le_abs_self _
          have h2 : |f t - g t| ≤ |f t| + |g t| := abs_sub (f t) (g t)
          linarith [hf t, hg t]
      _ = (Imᶜ.card : ℝ) * (2 * U) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (dBar : ℝ) * (2 * U) := mul_le_mul_of_nonneg_right hcard_r (by linarith [hU])
      _ = 2 * U * (dBar : ℝ) := by ring
  linarith

end VirtualGradientDescent

/-! ### 2. Out-of-Order Comparator Path-Length Bounds -/

section ComparatorMismatchLemma

/-- Distance between virtual slot $\tau$ and its real generation slot $\mu(\tau)$ is at most
$\max(0, \bar{d} - 1)$. -/
theorem abs_virtualToReal_sub_le {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (τ : Fin (totalArrivals delays)) :
    |((virtualToReal delays τ).val : ℤ) - (τ.val : ℤ)| ≤ max 0 ((dBar : ℤ) - 1) := by
  set s₀ := virtualToReal delays τ
  have hupper_gen : ∀ B : ℕ, (∀ τ' : Fin (totalArrivals delays), τ'.val < τ.val →
      (virtualToReal delays τ').val < B) → s₀.val < B → τ.val + 1 ≤ B := by
    intro B hltB hs₀B
    have hsub : (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val ≤ τ.val).image
        (fun τ' ↦ (virtualToReal delays τ').val) ⊆ Finset.range B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨τ', hτ', rfl⟩
      rw [Finset.mem_range]
      rcases eq_or_lt_of_le (Finset.mem_filter.mp hτ').2 with heq | hlt
      · have hτeq : τ' = τ := Fin.ext heq; subst hτeq; exact hs₀B
      · exact hltB τ' hlt
    have hinj : Set.InjOn (fun τ' : Fin (totalArrivals delays) ↦ (virtualToReal delays τ').val)
        (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val ≤ τ.val) :=
      fun _ _ _ _ h ↦ virtualToReal_injective delays (Fin.ext h)
    calc τ.val + 1
        = ((Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val ≤ τ.val).image
            (fun τ' ↦ (virtualToReal delays τ').val)).card := by
            rw [Finset.card_image_of_injOn hinj, card_fin_filter_le τ.isLt]
      _ ≤ (Finset.range B).card := Finset.card_le_card hsub
      _ = B := Finset.card_range B
  cases dBar with
  | zero =>
    have hd0 : ∀ t : Fin T, delays t = 0 := fun t ↦ Nat.eq_zero_of_le_zero (hd_le t)
    have hcum : cumArrivals delays s₀.val = s₀.val := by
      rw [cumArrivals_eq_card_filter delays (le_of_lt s₀.isLt)]
      simp only [hd0, add_zero]; exact card_fin_filter_lt (le_of_lt s₀.isLt)
    have h1 : s₀.val ≤ τ.val := hcum ▸ cumArrivals_virtualToReal_le delays τ
    have h2 : τ.val + 1 ≤ s₀.val + 1 := hupper_gen (s₀.val + 1) (fun τ' hlt ↦ by
      have hvir := (virtualToReal_lt_iff delays τ' τ).mp hlt
      simp only [hd0, add_zero] at hvir
      change (virtualToReal delays τ').val < s₀.val ∨
        ((virtualToReal delays τ').val = s₀.val ∧ (virtualToReal delays τ').val < s₀.val) at hvir
      omega) (Nat.lt_succ_self _)
    simp only [Nat.cast_zero, zero_sub, max_eq_left (by omega : (-1 : ℤ) ≤ 0)]
    rw [abs_le]; omega
  | succ d =>
    have hupper : τ.val + 1 ≤ s₀.val + (d + 1) := hupper_gen (s₀.val + (d + 1)) (fun τ' hlt ↦ by
      have hvir := (virtualToReal_lt_iff delays τ' τ).mp hlt
      have hd2 : delays s₀ ≤ d + 1 := hd_le s₀
      change (virtualToReal delays τ').val + delays (virtualToReal delays τ') <
          s₀.val + delays s₀ ∨
        ((virtualToReal delays τ').val + delays (virtualToReal delays τ') =
          s₀.val + delays s₀ ∧ (virtualToReal delays τ').val < s₀.val) at hvir
      omega) (by omega)
    have hlower : s₀.val ≤ τ.val + d := by
      by_cases hs_small : s₀.val ≤ d
      · omega
      · push Not at hs_small
        let idxMap : {i // i ∈ Finset.range (s₀.val - d)} → Fin T :=
          fun i ↦ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩
        have hsub : (Finset.range (s₀.val - d)).attach.image idxMap ⊆
            (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val < τ.val).image
              (virtualToReal delays) := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
          have hi' : i.1 < s₀.val - d := Finset.mem_range.mp i.2
          have hdi : delays (idxMap i) ≤ d + 1 := hd_le (idxMap i)
          have hsT : (idxMap i).val + delays (idxMap i) < T := by
            change i.1 + delays (idxMap i) < T; omega
          obtain ⟨τ', hτ'⟩ := (range_virtualToReal_eq delays).ge
            (show idxMap i ∈ {x : Fin T | x.val + delays x < T} from hsT)
          refine Finset.mem_image.mpr ⟨τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ'⟩
          have hvir : τ' < τ := by
            rw [virtualToReal_lt_iff, hτ']
            change i.1 + delays (idxMap i) < s₀.val + delays s₀ ∨
              (i.1 + delays (idxMap i) = s₀.val + delays s₀ ∧ idxMap i < s₀)
            by_cases heq : i.1 + delays (idxMap i) = s₀.val + delays s₀
            · exact Or.inr ⟨heq, show i.1 < s₀.val by omega⟩
            · exact Or.inl (by omega)
          exact hvir
        have hinj : Set.InjOn idxMap (Finset.range (s₀.val - d)).attach :=
          fun _ _ _ _ h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)
        have hcard_le : s₀.val - d ≤ τ.val := by
          calc s₀.val - d
              = ((Finset.range (s₀.val - d)).attach.image idxMap).card := by
                rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_range]
            _ ≤ ((Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val < τ.val).image
                  (virtualToReal delays)).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val < τ.val).card :=
                Finset.card_image_le
            _ = τ.val := card_fin_filter_lt (le_of_lt τ.isLt)
        omega
    have hmax : max 0 (((d + 1 : ℕ) : ℤ) - 1) = (d : ℤ) := by push_cast; omega
    rw [hmax, abs_le]; omega

private lemma norm_sub_le_sum_Ico {d : ℕ} (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (a b : ℕ) :
    ‖xStar a - xStar b‖ ≤ ∑ k ∈ Finset.Ico (min a b) (max a b), ‖xStar (k + 1) - xStar k‖ := by
  have hordered : ∀ u v : ℕ, u ≤ v →
      ‖xStar u - xStar v‖ ≤ ∑ k ∈ Finset.Ico u v, ‖xStar (k + 1) - xStar k‖ := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ v huv ih =>
      rw [Finset.sum_Ico_succ_top huv]
      calc ‖xStar u - xStar (v + 1)‖
          = ‖(xStar u - xStar v) + (xStar v - xStar (v + 1))‖ := by congr 1; abel
        _ ≤ ‖xStar u - xStar v‖ + ‖xStar v - xStar (v + 1)‖ := norm_add_le _ _
        _ = ‖xStar u - xStar v‖ + ‖xStar (v + 1) - xStar v‖ := by rw [norm_sub_rev (xStar v)]
        _ ≤ (∑ k ∈ Finset.Ico u v, ‖xStar (k + 1) - xStar k‖) + ‖xStar (v + 1) - xStar v‖ :=
            add_le_add_left ih _
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]; exact hordered a b hab
  · rw [min_eq_right hba, max_eq_left hba, norm_sub_rev]; exact hordered b a hba

private lemma sum_norm_sub_le_sum_cuts {d T : ℕ} {ι : Type*} [Fintype ι]
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (a b : ι → ℕ)
    (ha : ∀ i, a i < T) (hb : ∀ i, b i < T) (C : ℕ)
    (hcnt : ∀ k ∈ Finset.range (T - 1),
      (Finset.univ.filter fun i : ι ↦ min (a i) (b i) ≤ k ∧ k < max (a i) (b i)).card ≤ C) :
    ∑ i : ι, ‖xStar (a i) - xStar (b i)‖ ≤ (C : ℝ) * comparatorPathLength T xStar := by
  rw [comparatorPathLength_apply]
  have hstep : ∀ i : ι, ‖xStar (a i) - xStar (b i)‖ ≤
      ∑ k ∈ Finset.range (T - 1),
        (if min (a i) (b i) ≤ k ∧ k < max (a i) (b i) then (1 : ℝ) else 0) *
          ‖xStar (k + 1) - xStar k‖ := by
    intro i
    have hai := ha i; have hbi := hb i
    calc ‖xStar (a i) - xStar (b i)‖
        ≤ ∑ k ∈ Finset.Ico (min (a i) (b i)) (max (a i) (b i)), ‖xStar (k + 1) - xStar k‖ :=
          norm_sub_le_sum_Ico xStar (a i) (b i)
      _ = ∑ k ∈ (Finset.range (T - 1)).filter
            (fun k ↦ min (a i) (b i) ≤ k ∧ k < max (a i) (b i)), ‖xStar (k + 1) - xStar k‖ := by
          congr 1; ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ k ∈ Finset.range (T - 1),
            (if min (a i) (b i) ≤ k ∧ k < max (a i) (b i) then (1 : ℝ) else 0) *
              ‖xStar (k + 1) - xStar k‖ := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  calc ∑ i : ι, ‖xStar (a i) - xStar (b i)‖
      ≤ ∑ i : ι, ∑ k ∈ Finset.range (T - 1),
          (if min (a i) (b i) ≤ k ∧ k < max (a i) (b i) then (1 : ℝ) else 0) *
            ‖xStar (k + 1) - xStar k‖ := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = ∑ k ∈ Finset.range (T - 1),
          ((Finset.univ.filter fun i : ι ↦
            min (a i) (b i) ≤ k ∧ k < max (a i) (b i)).card : ℝ) *
            ‖xStar (k + 1) - xStar k‖ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_mul, Finset.card_filter, Nat.cast_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
    _ ≤ ∑ k ∈ Finset.range (T - 1), (C : ℝ) * ‖xStar (k + 1) - xStar k‖ :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcnt k hk)) (norm_nonneg _)
    _ = (C : ℝ) * ∑ k ∈ Finset.range (T - 1), ‖xStar (k + 1) - xStar k‖ := by
        rw [← Finset.mul_sum]

private lemma bool_up_crossings_le_down_crossings_add_one (f : ℕ → Bool) (N : ℕ) :
    (Finset.univ.filter fun j : Fin N ↦ f j.val = false ∧ f (j.val + 1) = true).card ≤
      (Finset.univ.filter fun j : Fin N ↦ f j.val = true ∧ f (j.val + 1) = false).card + 1 := by
  have hinv : ∀ n : ℕ,
      (Finset.range n |>.filter fun j ↦ f j = false ∧ f (j + 1) = true).card +
          (if f 0 = true then 1 else 0) =
        (Finset.range n |>.filter fun j ↦ f j = true ∧ f (j + 1) = false).card +
          (if f n = true then 1 else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      cases hfn : f n <;> cases hfn1 : f (n + 1) <;>
        simp [hfn, hfn1] at ih ⊢ <;> omega
  have hbij : ∀ p : Bool → Bool → Prop, ∀ [DecidablePred fun j ↦ p (f j) (f (j + 1))],
      (Finset.univ.filter fun j : Fin N ↦ p (f j.val) (f (j.val + 1))).card =
        (Finset.range N |>.filter fun j ↦ p (f j) (f (j + 1))).card := by
    intro p _
    exact Finset.card_bij (fun (j : Fin N) _ ↦ j.val)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨hiN, hfi⟩
        exact ⟨⟨i, Finset.mem_range.mp hiN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩, rfl⟩)
  have h0 := hinv N
  rw [hbij (fun a b ↦ a = false ∧ b = true), hbij (fun a b ↦ a = true ∧ b = false)]
  split_ifs at h0 <;> omega

/-- Total comparator variation across consecutive virtual-timeline slots is bounded by
`max 1 (2 * dBar) * comparatorPathLength T xStar`. -/
theorem sum_norm_virtualToReal_adj_le_max {d T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ Finset.range (totalArrivals delays - 1),
      if hj : j + 1 < totalArrivals delays then
        ‖xStar (virtualToReal delays ⟨j, Nat.lt_of_succ_lt hj⟩).val -
          xStar (virtualToReal delays ⟨j + 1, hj⟩).val‖
      else 0) ≤
      (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar := by
  set L := totalArrivals delays
  have hsum_fin : (∑ j ∈ Finset.range (L - 1),
      if hj : j + 1 < L then
        ‖xStar (virtualToReal delays ⟨j, Nat.lt_of_succ_lt hj⟩).val -
          xStar (virtualToReal delays ⟨j + 1, hj⟩).val‖
      else 0) =
      ∑ j : Fin (L - 1),
        ‖xStar (virtualToReal delays ⟨j.val, by omega⟩).val -
          xStar (virtualToReal delays ⟨j.val + 1, by omega⟩).val‖ := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      if hj : j + 1 < L then
        ‖xStar (virtualToReal delays ⟨j, Nat.lt_of_succ_lt hj⟩).val -
          xStar (virtualToReal delays ⟨j + 1, hj⟩).val‖
      else 0) (L - 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left (by omega)]
  have hmax_cast : (max 1 (2 * dBar) : ℝ) = ((max 1 (2 * dBar) : ℕ) : ℝ) := by push_cast; rfl
  rw [hsum_fin, hmax_cast]
  refine sum_norm_sub_le_sum_cuts xStar
    (fun j : Fin (L - 1) ↦ (virtualToReal delays ⟨j.val, by omega⟩).val)
    (fun j : Fin (L - 1) ↦ (virtualToReal delays ⟨j.val + 1, by omega⟩).val)
    (fun _ ↦ (virtualToReal delays _).isLt) (fun _ ↦ (virtualToReal delays _).isLt)
    (max 1 (2 * dBar)) fun k _ ↦ ?_
  let f : ℕ → Bool := fun idx ↦
    if hidx : idx < L then decide (k < (virtualToReal delays ⟨idx, hidx⟩).val) else false
  let up := Finset.univ.filter fun j : Fin (L - 1) ↦ f j.val = false ∧ f (j.val + 1) = true
  let dn := Finset.univ.filter fun j : Fin (L - 1) ↦ f j.val = true ∧ f (j.val + 1) = false
  have hsub_cross : (Finset.univ.filter fun j : Fin (L - 1) ↦
      min (virtualToReal delays ⟨j.val, by omega⟩).val
        (virtualToReal delays ⟨j.val + 1, by omega⟩).val ≤ k ∧
      k < max (virtualToReal delays ⟨j.val, by omega⟩).val
        (virtualToReal delays ⟨j.val + 1, by omega⟩).val) ⊆ up ∪ dn := by
    intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_union, up, dn, Finset.mem_filter, Finset.mem_univ, true_and, f,
      dite_eq_left (show j.val < L by omega), dite_eq_left (show j.val + 1 < L by omega),
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    omega
  have hdisj_ud : Disjoint up dn :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by rw [h1.1] at h2; cases h2.1
  have hud_bound : up.card ≤ dn.card + 1 :=
    bool_up_crossings_le_down_crossings_add_one f (L - 1)
  have hdn_le : dn.card ≤ max 0 (dBar - 1) := by
    have hsub_dn : dn.image (fun j : Fin (L - 1) ↦
        (virtualToReal delays ⟨j.val, by omega⟩).val) ⊆ Finset.Ico (k + 1) (k + dBar) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hcond := (Finset.mem_filter.mp hj).2
      simp only [f, dite_eq_left (show j.val < L by omega),
        dite_eq_left (show j.val + 1 < L by omega), decide_eq_true_eq,
        decide_eq_false_iff_not, not_lt] at hcond
      have hvir := (virtualToReal_lt_iff delays ⟨j.val, by omega⟩
        ⟨j.val + 1, by omega⟩).mp (Nat.lt_succ_self _)
      have hd_lo := hd_le (virtualToReal delays ⟨j.val + 1, by omega⟩)
      rw [Finset.mem_Ico]
      rcases hvir with h1 | ⟨_, h2⟩
      · omega
      · omega
    have hinj_dn : Set.InjOn (fun j : Fin (L - 1) ↦
        (virtualToReal delays ⟨j.val, by omega⟩).val) dn := by
      intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj_iff.mp (virtualToReal_injective delays (Fin.ext h)))
    calc dn.card
        = (dn.image (fun j : Fin (L - 1) ↦ (virtualToReal delays ⟨j.val, by omega⟩).val)).card :=
          (Finset.card_image_of_injOn hinj_dn).symm
      _ ≤ (Finset.Ico (k + 1) (k + dBar)).card := Finset.card_le_card hsub_dn
      _ = (k + dBar) - (k + 1) := Nat.card_Ico _ _
      _ ≤ max 0 (dBar - 1) := by omega
  calc (Finset.univ.filter fun j : Fin (L - 1) ↦
        min (virtualToReal delays ⟨j.val, by omega⟩).val
          (virtualToReal delays ⟨j.val + 1, by omega⟩).val ≤ k ∧
        k < max (virtualToReal delays ⟨j.val, by omega⟩).val
          (virtualToReal delays ⟨j.val + 1, by omega⟩).val).card
      ≤ (up ∪ dn).card := Finset.card_le_card hsub_cross
    _ = up.card + dn.card := Finset.card_union_of_disjoint hdisj_ud
    _ ≤ 2 * max 0 (dBar - 1) + 1 := by omega
    _ ≤ max 1 (2 * dBar) := by omega

/-- When `1 ≤ dBar`, consecutive virtual-timeline comparator variation is at most
`2 * dBar * comparatorPathLength T xStar`. -/
theorem sum_norm_virtualToReal_adj_le {d T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hdBar : 1 ≤ dBar)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ Finset.range (totalArrivals delays - 1),
      if hj : j + 1 < totalArrivals delays then
        ‖xStar (virtualToReal delays ⟨j, Nat.lt_of_succ_lt hj⟩).val -
          xStar (virtualToReal delays ⟨j + 1, hj⟩).val‖
      else 0) ≤
      2 * (dBar : ℝ) * comparatorPathLength T xStar := by
  have h := sum_norm_virtualToReal_adj_le_max hd_le xStar
  have hmax : (max 1 (2 * dBar) : ℝ) = 2 * (dBar : ℝ) := by
    exact_mod_cast (max_eq_right (by omega : 1 ≤ 2 * dBar))
  rwa [hmax] at h

/-- Total comparator alignment error $\sum_{\tau=1}^{L_T} \|x_{\mu(\tau)}^\ast - x_\tau^\ast\|$
is bounded by $2\bar{d} \mathcal{P}_T$. -/
theorem sum_norm_virtualToReal_sub_index_le {d T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∑ τ : Fin (totalArrivals delays),
      ‖xStar (virtualToReal delays τ).val - xStar τ.val‖) ≤
      2 * (dBar : ℝ) * comparatorPathLength T xStar := by
  have hLT := totalArrivals_le_horizon delays
  simpa using sum_norm_sub_le_sum_cuts xStar
    (fun τ : Fin (totalArrivals delays) ↦ (virtualToReal delays τ).val)
    (fun τ : Fin (totalArrivals delays) ↦ τ.val)
    (fun τ ↦ (virtualToReal delays τ).isLt) (fun τ ↦ lt_of_lt_of_le τ.isLt hLT)
    (2 * dBar) fun k _ ↦ by
      let S₁ := Finset.univ.filter fun τ : Fin (totalArrivals delays) ↦
        (virtualToReal delays τ).val ≤ k ∧ k < τ.val
      let S₂ := Finset.univ.filter fun τ : Fin (totalArrivals delays) ↦
        τ.val ≤ k ∧ k < (virtualToReal delays τ).val
      have hsub : (Finset.univ.filter fun τ : Fin (totalArrivals delays) ↦
          min (virtualToReal delays τ).val τ.val ≤ k ∧
          k < max (virtualToReal delays τ).val τ.val) ⊆ S₁ ∪ S₂ := by
        intro τ hτ; have hcond := (Finset.mem_filter.mp hτ).2
        simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hS₁_le : S₁.card ≤ max 0 (dBar - 1) := by
        have hsub1 : S₁.image (fun τ : Fin (totalArrivals delays) ↦ τ.val) ⊆
            Finset.Ico (k + 1) (k + dBar) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
          have hcond := (Finset.mem_filter.mp hτ).2
          have habs := abs_virtualToReal_sub_le hd_le τ
          rw [abs_le] at habs; rw [Finset.mem_Ico]; omega
        calc S₁.card
            = (S₁.image (fun τ : Fin (totalArrivals delays) ↦ τ.val)).card :=
              (Finset.card_image_of_injOn fun _ _ _ _ h ↦ Fin.ext h).symm
          _ ≤ (Finset.Ico (k + 1) (k + dBar)).card := Finset.card_le_card hsub1
          _ = (k + dBar) - (k + 1) := Nat.card_Ico _ _
          _ ≤ max 0 (dBar - 1) := by omega
      have hS₂_le : S₂.card ≤ max 0 (dBar - 1) := by
        have hsub2 : S₂.image (fun τ : Fin (totalArrivals delays) ↦ (virtualToReal delays τ).val) ⊆
            Finset.Ico (k + 1) (k + dBar) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
          have hcond := (Finset.mem_filter.mp hτ).2
          have habs := abs_virtualToReal_sub_le hd_le τ
          rw [abs_le] at habs; rw [Finset.mem_Ico]; omega
        calc S₂.card
            = (S₂.image (fun τ : Fin (totalArrivals delays) ↦ (virtualToReal delays τ).val)).card :=
              (Finset.card_image_of_injOn
                fun _ _ _ _ h ↦ virtualToReal_injective delays (Fin.ext h)).symm
          _ ≤ (Finset.Ico (k + 1) (k + dBar)).card := Finset.card_le_card hsub2
          _ = (k + dBar) - (k + 1) := Nat.card_Ico _ _
          _ ≤ max 0 (dBar - 1) := by omega
      calc (Finset.univ.filter fun τ : Fin (totalArrivals delays) ↦
            min (virtualToReal delays τ).val τ.val ≤ k ∧
            k < max (virtualToReal delays τ).val τ.val).card
          ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
        _ = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
        _ ≤ 2 * max 0 (dBar - 1) := by omega
        _ ≤ 2 * dBar := by omega

end ComparatorMismatchLemma

end Papers.arxiv_2409_16866
