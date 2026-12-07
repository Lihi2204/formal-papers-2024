module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v2), https://arxiv.org/abs/2407.15504v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union

import Mathlib.Tactic

/-!
# Lower-Left Convex Envelope and Multi-Prompt Slope Partition

Constructive 2D lower-left convex boundary geometry and multi-prompt slope-partition breakpoint
merger for the dual linear program of prompt compression (`sections/rate_dist.tex` Section 3.2,
Figure 3, Algorithm 1 lines 2–9, and `sections/app-proofs.tex` Section A.2).

## Main declarations

- `Papers.arxiv_2407_15504.lowerLeftHull`: constructive Jarvis-march lower-left convex boundary
  of a finite nonempty point family `(r m, d m)` in the plane.
- `Papers.arxiv_2407_15504.lowerLeftHull_ne_nil`,
  `Papers.arxiv_2407_15504.lowerLeftHull_length_pos`,
  `Papers.arxiv_2407_15504.lowerLeftHull_head_min_rate`,
  `Papers.arxiv_2407_15504.lowerLeftHull_strictMono_rate`,
  `Papers.arxiv_2407_15504.lowerLeftHull_strictAnti_dist`,
  `Papers.arxiv_2407_15504.lowerLeftHull_length_le_card_image_rate`: nonemptiness, minimum-rate
  head, strictly increasing rates, strictly decreasing distortions, and distinct-rate cardinality
  bound along the lower-left hull.
- `Papers.arxiv_2407_15504.hullSlopes`, `Papers.arxiv_2407_15504.hullSlopes_pos`,
  `Papers.arxiv_2407_15504.hullSlopes_strictAnti`: positive, strictly decreasing segment slope
  magnitudes along the lower-left hull.
- `Papers.arxiv_2407_15504.hullLambdasEReal`,
  `Papers.arxiv_2407_15504.hullLambdasEReal_strictAnti`,
  `Papers.arxiv_2407_15504.lowerLeftHull_minimizes_on_interval`: extended-real slope partition
  and variational optimality of each hull vertex on its corresponding multiplier interval.
- `Papers.arxiv_2407_15504.mergedFinSlopes`,
  `Papers.arxiv_2407_15504.mergedLambdasEReal`,
  `Papers.arxiv_2407_15504.existsUnique_hull_interval_superset`,
  `Papers.arxiv_2407_15504.intervalMinimizer`,
  `Papers.arxiv_2407_15504.intervalMinimizer_minimizes`,
  `Papers.arxiv_2407_15504.intervalMinimizer_zero_min_rate`: multi-prompt slope-partition
  merger and per-interval minimizer assignment.

## Source correspondence

- `sections/rate_dist.tex` Section 3.2, Figure 3, Algorithm 1 lines 2–9, and
  `sections/app-proofs.tex` Section A.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_15504

section SinglePromptHull

private lemma fin_strictAnti_of_succ {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ k : ℕ, (hk : k + 1 < n) → f ⟨k + 1, hk⟩ < f ⟨k, by omega⟩) :
    ∀ a b : Fin n, a < b → f b < f a := by
  suffices key : ∀ (k : ℕ) (a b : Fin n), b.1 = a.1 + 1 + k → f b < f a by
    intro a b hab
    exact key (b.1 - a.1 - 1) a b (by omega)
  intro k
  induction k with
  | zero =>
    intro a b hab
    have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hab
    rw [hb]
    exact h a.1 (by omega)
  | succ k ih =>
    intro a b hab
    have hk : a.1 + 1 + k < n := by omega
    have h1 := h (a.1 + 1 + k) (by omega)
    have hb : b = ⟨a.1 + 1 + k + 1, by omega⟩ := Fin.ext hab
    have h2 := ih a ⟨a.1 + 1 + k, hk⟩ rfl
    rw [hb]
    exact lt_trans h1 h2

/-- Initial lower-left hull vertex minimizing rate `r`, breaking ties by minimizing `d`. -/
noncomputable def lowerLeftHullStart {M : Type*} [Fintype M] [Nonempty M]
    (r d : M → ℝ) : M :=
  let m₁ := (Finset.univ.exists_min_image r Finset.univ_nonempty).choose
  let minRateSet := Finset.univ.filter (fun m ↦ r m = r m₁)
  have hm₁ : m₁ ∈ minRateSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  (minRateSet.exists_min_image d ⟨m₁, hm₁⟩).choose

/-- Unfolding lemma for `lowerLeftHullStart`. -/
theorem lowerLeftHullStart_def {M : Type*} [Fintype M] [Nonempty M] (r d : M → ℝ) :
    lowerLeftHullStart r d =
      let m₁ := (Finset.univ.exists_min_image r Finset.univ_nonempty).choose
      let minRateSet := Finset.univ.filter (fun m ↦ r m = r m₁)
      have hm₁ : m₁ ∈ minRateSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      (minRateSet.exists_min_image d ⟨m₁, hm₁⟩).choose :=
  rfl

private lemma lowerLeftHullStart_spec {M : Type*} [Fintype M] [Nonempty M]
    (r d : M → ℝ) (m : M) :
    r (lowerLeftHullStart r d) ≤ r m ∧
      (r m = r (lowerLeftHullStart r d) → d (lowerLeftHullStart r d) ≤ d m) := by
  dsimp only [lowerLeftHullStart]
  set m₁ := (Finset.univ.exists_min_image r Finset.univ_nonempty).choose
  have hm₁_min : ∀ x ∈ (Finset.univ : Finset M), r m₁ ≤ r x :=
    (Finset.univ.exists_min_image r Finset.univ_nonempty).choose_spec.2
  set minRateSet := Finset.univ.filter (fun x ↦ r x = r m₁)
  have hm₁_mem : m₁ ∈ minRateSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  set m₀ := (minRateSet.exists_min_image d ⟨m₁, hm₁_mem⟩).choose
  have hm₀_mem : m₀ ∈ minRateSet :=
    (minRateSet.exists_min_image d ⟨m₁, hm₁_mem⟩).choose_spec.1
  have hm₀_min : ∀ x ∈ minRateSet, d m₀ ≤ d x :=
    (minRateSet.exists_min_image d ⟨m₁, hm₁_mem⟩).choose_spec.2
  have hrm₀ : r m₀ = r m₁ := (Finset.mem_filter.mp hm₀_mem).2
  refine ⟨?_, ?_⟩
  · rw [hrm₀]
    exact hm₁_min m (Finset.mem_univ m)
  · intro hm_eq
    have hm_mem : m ∈ minRateSet := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_eq.trans hrm₀⟩
    exact hm₀_min m hm_mem

/-- Recursive Jarvis-march step constructing the lower-left convex hull starting from `curr`. -/
noncomputable def lowerLeftHullStep {M : Type*} [Fintype M]
    (r d : M → ℝ) (curr : M) : List M :=
  let cand := Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)
  if hcand : cand.Nonempty then
    let slopes := cand.image (fun m ↦ (d curr - d m) / (r m - r curr))
    let maxSlope := slopes.max' (cand.image_nonempty.mpr hcand)
    let ties := cand.filter (fun m ↦ (d curr - d m) / (r m - r curr) = maxSlope)
    have hties : ties.Nonempty := by
      obtain ⟨m, hm, hsm⟩ := Finset.mem_image.mp (slopes.max'_mem (cand.image_nonempty.mpr hcand))
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hsm⟩⟩
    let next := (ties.exists_max_image r hties).choose
    curr :: lowerLeftHullStep r d next
  else
    [curr]
termination_by (Finset.univ.filter fun m ↦ r curr < r m).card
decreasing_by
  have hnext_mem := (ties.exists_max_image r hties).choose_spec.1
  have hnext_cand := (Finset.mem_filter.mp hnext_mem).1
  have hlt : r curr < r next := (Finset.mem_filter.mp hnext_cand).2.1
  refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨?_, ?_⟩)
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, lt_trans hlt hm.2⟩
  · intro hsub
    have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ next, hlt⟩)
    rw [Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2

/-- One-step unfolding equation for `lowerLeftHullStep`. -/
theorem lowerLeftHullStep_def {M : Type*} [Fintype M] (r d : M → ℝ) (curr : M) :
    lowerLeftHullStep r d curr =
      let cand := Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)
      if hcand : cand.Nonempty then
        let slopes := cand.image (fun m ↦ (d curr - d m) / (r m - r curr))
        let maxSlope := slopes.max' (cand.image_nonempty.mpr hcand)
        let ties := cand.filter (fun m ↦ (d curr - d m) / (r m - r curr) = maxSlope)
        have hties : ties.Nonempty := by
          obtain ⟨m, hm, hsm⟩ :=
            Finset.mem_image.mp (slopes.max'_mem (cand.image_nonempty.mpr hcand))
          exact ⟨m, Finset.mem_filter.mpr ⟨hm, hsm⟩⟩
        let next := (ties.exists_max_image r hties).choose
        curr :: lowerLeftHullStep r d next
      else
        [curr] := by
  conv_lhs => rw [lowerLeftHullStep]

private lemma lowerLeftHullStep_cand_spec {M : Type*} [Fintype M]
    (r d : M → ℝ) (curr : M)
    (hcand : (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty) :
    ∃ next : M,
      r curr < r next ∧
      d next < d curr ∧
      lowerLeftHullStep r d curr = curr :: lowerLeftHullStep r d next ∧
      (Finset.univ.filter fun m ↦ r next < r m).card <
        (Finset.univ.filter fun m ↦ r curr < r m).card ∧
      (∀ m : M, r curr < r m → d m < d curr →
        (d curr - d m) / (r m - r curr) ≤ (d curr - d next) / (r next - r curr)) ∧
      (∀ m : M, r curr < r m → d m < d curr →
        (d curr - d m) / (r m - r curr) = (d curr - d next) / (r next - r curr) →
        r m ≤ r next) := by
  set cand := Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)
  set slopes := cand.image (fun m ↦ (d curr - d m) / (r m - r curr))
  set maxSlope := slopes.max' (cand.image_nonempty.mpr hcand)
  set ties := cand.filter (fun m ↦ (d curr - d m) / (r m - r curr) = maxSlope)
  have hties : ties.Nonempty := by
    obtain ⟨m, hm, hsm⟩ := Finset.mem_image.mp (slopes.max'_mem (cand.image_nonempty.mpr hcand))
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hsm⟩⟩
  set next := (ties.exists_max_image r hties).choose
  have hnext_mem := (ties.exists_max_image r hties).choose_spec.1
  have hnext_max := (ties.exists_max_image r hties).choose_spec.2
  have hnext_cand := (Finset.mem_filter.mp hnext_mem).1
  have hnext_slope : (d curr - d next) / (r next - r curr) = maxSlope :=
    (Finset.mem_filter.mp hnext_mem).2
  have hlt_r : r curr < r next := (Finset.mem_filter.mp hnext_cand).2.1
  have hlt_d : d next < d curr := (Finset.mem_filter.mp hnext_cand).2.2
  refine ⟨next, hlt_r, hlt_d, ?_, ?_, ?_, ?_⟩
  · rw [lowerLeftHullStep_def]
    dsimp only
    rw [dite_eq_left hcand]
  · refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨?_, ?_⟩)
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_univ _, lt_trans hlt_r hm.2⟩
    · intro hsub
      have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ next, hlt_r⟩)
      rw [Finset.mem_filter] at hmem
      exact lt_irrefl _ hmem.2
  · intro m hrm hdm
    rw [hnext_slope]
    exact Finset.le_max' slopes _
      (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hrm, hdm⟩, rfl⟩)
  · intro m hrm hdm heq_slope
    have hm_ties : m ∈ ties :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ m, hrm, hdm⟩,
        heq_slope.trans hnext_slope⟩
    exact hnext_max m hm_ties

private lemma lowerLeftHullStep_not_cand_spec {M : Type*} [Fintype M]
    (r d : M → ℝ) (curr : M)
    (hcand : ¬ (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty) :
    lowerLeftHullStep r d curr = [curr] ∧
      ∀ m : M, r curr < r m → d curr ≤ d m := by
  refine ⟨?_, ?_⟩
  · rw [lowerLeftHullStep_def]
    dsimp only
    rw [dite_eq_right (fun h ↦ False.elim (hcand h))]
  · intro m hrm
    by_contra hdm
    push Not at hdm
    exact hcand ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hrm, hdm⟩⟩

private lemma lowerLeftHullStep_ne_nil {M : Type*} [Fintype M] (r d : M → ℝ) (curr : M) :
    lowerLeftHullStep r d curr ≠ [] := by
  rw [lowerLeftHullStep_def]
  dsimp only
  split_ifs <;> simp

private lemma lowerLeftHullStep_length_pos {M : Type*} [Fintype M] (r d : M → ℝ) (curr : M) :
    0 < (lowerLeftHullStep r d curr).length :=
  List.length_pos_of_ne_nil (lowerLeftHullStep_ne_nil r d curr)

private lemma lowerLeftHullStep_head {M : Type*} [Fintype M] (r d : M → ℝ) (curr : M) :
    (lowerLeftHullStep r d curr)[0]'(lowerLeftHullStep_length_pos r d curr) = curr := by
  have h : ∃ rest, lowerLeftHullStep r d curr = curr :: rest := by
    rw [lowerLeftHullStep_def]
    dsimp only
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩
  obtain ⟨rest, hrest⟩ := h
  simp [hrest]

private lemma lowerLeftHullStep_strictMono_rate {M : Type*} [Fintype M] (r d : M → ℝ) (curr : M) :
    ∀ a b : Fin (lowerLeftHullStep r d curr).length, a < b →
      r (lowerLeftHullStep r d curr)[a] < r (lowerLeftHullStep r d curr)[b] := by
  induction curr using
      (measure (fun x : M ↦ (Finset.univ.filter fun m ↦ r x < r m).card)).wf.induction with
  | h curr ih =>
    intro a b hab
    have hab' : a.1 < b.1 := hab
    by_cases hcand : (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty
    · obtain ⟨next, hlt_r, -, hcons, hwf, -, -⟩ := lowerLeftHullStep_cand_spec r d curr hcand
      have ih_next := ih next hwf
      have hlen : (lowerLeftHullStep r d curr).length = (lowerLeftHullStep r d next).length + 1 :=
        by simp [hcons]
      have hget0 : (lowerLeftHullStep r d curr)[0]'(by omega) = curr := by simp [hcons]
      have hgetS : ∀ (k : ℕ) (hk : k < (lowerLeftHullStep r d next).length),
          (lowerLeftHullStep r d curr)[k + 1]'(by omega) =
            (lowerLeftHullStep r d next)[k]'hk := by
        intro k hk
        simp [hcons]
      rcases a with ⟨a_val, ha⟩
      rcases b with ⟨b_val, hb⟩
      dsimp only at hab'
      rcases a_val with _ | a' <;> rcases b_val with _ | b'
      · omega
      · have hb' : b' < (lowerLeftHullStep r d next).length := by omega
        change r ((lowerLeftHullStep r d curr)[0]'ha) <
          r ((lowerLeftHullStep r d curr)[b' + 1]'hb)
        rw [hget0, hgetS b' hb']
        have hpos := lowerLeftHullStep_length_pos r d next
        have hhead : (lowerLeftHullStep r d next)[0]'hpos = next :=
          lowerLeftHullStep_head r d next
        rcases eq_or_lt_of_le (Nat.zero_le b') with rfl | hb_pos
        · rw [hhead]
          exact hlt_r
        · have hsub := ih_next ⟨0, hpos⟩ ⟨b', hb'⟩ (Fin.mk_lt_mk.mpr hb_pos)
          change r ((lowerLeftHullStep r d next)[0]'hpos) <
            r ((lowerLeftHullStep r d next)[b']'hb') at hsub
          rw [hhead] at hsub
          exact lt_trans hlt_r hsub
      · omega
      · have ha' : a' < (lowerLeftHullStep r d next).length := by omega
        have hb' : b' < (lowerLeftHullStep r d next).length := by omega
        change r ((lowerLeftHullStep r d curr)[a' + 1]'ha) <
          r ((lowerLeftHullStep r d curr)[b' + 1]'hb)
        rw [hgetS a' ha', hgetS b' hb']
        exact ih_next ⟨a', ha'⟩ ⟨b', hb'⟩ (Fin.mk_lt_mk.mpr (by omega))
    · obtain ⟨hsingle, -⟩ := lowerLeftHullStep_not_cand_spec r d curr hcand
      have hlen : (lowerLeftHullStep r d curr).length = 1 := by simp [hsingle]
      omega

private lemma lowerLeftHullStep_strictAnti_dist {M : Type*} [Fintype M] (r d : M → ℝ) (curr : M) :
    ∀ a b : Fin (lowerLeftHullStep r d curr).length, a < b →
      d (lowerLeftHullStep r d curr)[b] < d (lowerLeftHullStep r d curr)[a] := by
  induction curr using
      (measure (fun x : M ↦ (Finset.univ.filter fun m ↦ r x < r m).card)).wf.induction with
  | h curr ih =>
    intro a b hab
    have hab' : a.1 < b.1 := hab
    by_cases hcand : (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty
    · obtain ⟨next, -, hlt_d, hcons, hwf, -, -⟩ := lowerLeftHullStep_cand_spec r d curr hcand
      have ih_next := ih next hwf
      have hlen : (lowerLeftHullStep r d curr).length = (lowerLeftHullStep r d next).length + 1 :=
        by simp [hcons]
      have hget0 : (lowerLeftHullStep r d curr)[0]'(by omega) = curr := by simp [hcons]
      have hgetS : ∀ (k : ℕ) (hk : k < (lowerLeftHullStep r d next).length),
          (lowerLeftHullStep r d curr)[k + 1]'(by omega) =
            (lowerLeftHullStep r d next)[k]'hk := by
        intro k hk
        simp [hcons]
      rcases a with ⟨a_val, ha⟩
      rcases b with ⟨b_val, hb⟩
      dsimp only at hab'
      rcases a_val with _ | a' <;> rcases b_val with _ | b'
      · omega
      · have hb' : b' < (lowerLeftHullStep r d next).length := by omega
        change d ((lowerLeftHullStep r d curr)[b' + 1]'hb) <
          d ((lowerLeftHullStep r d curr)[0]'ha)
        rw [hget0, hgetS b' hb']
        have hpos := lowerLeftHullStep_length_pos r d next
        have hhead : (lowerLeftHullStep r d next)[0]'hpos = next :=
          lowerLeftHullStep_head r d next
        rcases eq_or_lt_of_le (Nat.zero_le b') with rfl | hb_pos
        · rw [hhead]
          exact hlt_d
        · have hsub := ih_next ⟨0, hpos⟩ ⟨b', hb'⟩ (Fin.mk_lt_mk.mpr hb_pos)
          change d ((lowerLeftHullStep r d next)[b']'hb') <
            d ((lowerLeftHullStep r d next)[0]'hpos) at hsub
          rw [hhead] at hsub
          exact lt_trans hsub hlt_d
      · omega
      · have ha' : a' < (lowerLeftHullStep r d next).length := by omega
        have hb' : b' < (lowerLeftHullStep r d next).length := by omega
        change d ((lowerLeftHullStep r d curr)[b' + 1]'hb) <
          d ((lowerLeftHullStep r d curr)[a' + 1]'ha)
        rw [hgetS a' ha', hgetS b' hb']
        exact ih_next ⟨a', ha'⟩ ⟨b', hb'⟩ (Fin.mk_lt_mk.mpr (by omega))
    · obtain ⟨hsingle, -⟩ := lowerLeftHullStep_not_cand_spec r d curr hcand
      have hlen : (lowerLeftHullStep r d curr).length = 1 := by simp [hsingle]
      omega

private lemma lowerLeftHullStep_eq_rate_le_dist {M : Type*} [Fintype M]
    (r d : M → ℝ) (curr : M)
    (hcurr : ∀ m : M, r m = r curr → d curr ≤ d m) :
    ∀ (q : ℕ) (hq : q < (lowerLeftHullStep r d curr).length) (m : M),
      r m = r ((lowerLeftHullStep r d curr)[q]'hq) →
      d ((lowerLeftHullStep r d curr)[q]'hq) ≤ d m := by
  induction curr using
      (measure (fun x : M ↦ (Finset.univ.filter fun m ↦ r x < r m).card)).wf.induction with
  | h curr ih =>
    intro q hq m hm
    by_cases hcand : (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty
    · obtain ⟨next, hlt_r, hlt_d, hcons, hwf, hmax, -⟩ :=
        lowerLeftHullStep_cand_spec r d curr hcand
      have hnext_min : ∀ x : M, r x = r next → d next ≤ d x := by
        intro x hx
        by_contra hdx
        push Not at hdx
        have hx_le := hmax x (hx ▸ hlt_r) (lt_trans hdx hlt_d)
        have hpos_r : 0 < r next - r curr := sub_pos.mpr hlt_r
        have hlt_slope :
            (d curr - d next) / (r next - r curr) < (d curr - d x) / (r x - r curr) := by
          rw [hx]
          exact div_lt_div_of_pos_right (sub_lt_sub_left hdx (d curr)) hpos_r
        linarith
      cases q with
      | zero =>
        have hget0 : (lowerLeftHullStep r d curr)[0]'hq = curr := by simp [hcons]
        rw [hget0] at hm ⊢
        exact hcurr m hm
      | succ q' =>
        have hq' : q' < (lowerLeftHullStep r d next).length := by
          simp only [hcons, List.length_cons] at hq
          omega
        have hgetS : (lowerLeftHullStep r d curr)[q' + 1]'hq =
            (lowerLeftHullStep r d next)[q']'hq' := by
          simp [hcons]
        rw [hgetS] at hm ⊢
        exact ih next hwf hnext_min q' hq' m hm
    · obtain ⟨hsingle, -⟩ := lowerLeftHullStep_not_cand_spec r d curr hcand
      cases q with
      | zero =>
        have hget0 : (lowerLeftHullStep r d curr)[0]'hq = curr := by simp [hsingle]
        rw [hget0] at hm ⊢
        exact hcurr m hm
      | succ q' =>
        simp only [hsingle, List.length_singleton] at hq
        omega

private lemma lowerLeftHullStep_last_no_cand {M : Type*} [Fintype M] (r d : M → ℝ) (curr : M) :
    ∀ m : M,
      r ((lowerLeftHullStep r d curr)[(lowerLeftHullStep r d curr).length - 1]'(
        Nat.sub_lt (lowerLeftHullStep_length_pos r d curr) Nat.zero_lt_one)) < r m →
      d ((lowerLeftHullStep r d curr)[(lowerLeftHullStep r d curr).length - 1]'(
        Nat.sub_lt (lowerLeftHullStep_length_pos r d curr) Nat.zero_lt_one)) ≤ d m := by
  induction curr using
      (measure (fun x : M ↦ (Finset.univ.filter fun m ↦ r x < r m).card)).wf.induction with
  | h curr ih =>
    intro m hm
    by_cases hcand : (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty
    · obtain ⟨next, -, -, hcons, hwf, -, -⟩ := lowerLeftHullStep_cand_spec r d curr hcand
      have hpos_next := lowerLeftHullStep_length_pos r d next
      have hidx_eq :
          (lowerLeftHullStep r d curr)[(lowerLeftHullStep r d curr).length - 1]'(
            Nat.sub_lt (lowerLeftHullStep_length_pos r d curr) Nat.zero_lt_one) =
          (lowerLeftHullStep r d next)[(lowerLeftHullStep r d next).length - 1]'(
            Nat.sub_lt hpos_next Nat.zero_lt_one) := by
        simp only [hcons, List.length_cons, Nat.add_sub_cancel]
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_next) with ⟨k, hk⟩
        simp [hk]
      rw [hidx_eq] at hm ⊢
      exact ih next hwf m hm
    · obtain ⟨hsingle, hno_cand⟩ := lowerLeftHullStep_not_cand_spec r d curr hcand
      have hidx_eq :
          (lowerLeftHullStep r d curr)[(lowerLeftHullStep r d curr).length - 1]'(
            Nat.sub_lt (lowerLeftHullStep_length_pos r d curr) Nat.zero_lt_one) = curr := by
        simp [hsingle]
      rw [hidx_eq] at hm ⊢
      exact hno_cand m hm

private lemma lowerLeftHullStep_segment_upper_bound {M : Type*} [Fintype M]
    (r d : M → ℝ) (curr : M) :
    ∀ (q : ℕ) (hq : q + 1 < (lowerLeftHullStep r d curr).length) (m : M),
      r ((lowerLeftHullStep r d curr)[q]'(by omega)) < r m →
      d ((lowerLeftHullStep r d curr)[q]'(by omega)) -
        ((d ((lowerLeftHullStep r d curr)[q]'(by omega)) -
            d ((lowerLeftHullStep r d curr)[q + 1]'hq)) /
          (r ((lowerLeftHullStep r d curr)[q + 1]'hq) -
            r ((lowerLeftHullStep r d curr)[q]'(by omega)))) *
        (r m - r ((lowerLeftHullStep r d curr)[q]'(by omega))) ≤ d m := by
  induction curr using
      (measure (fun x : M ↦ (Finset.univ.filter fun m ↦ r x < r m).card)).wf.induction with
  | h curr ih =>
    intro q hq m hm
    by_cases hcand : (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty
    · obtain ⟨next, hlt_r, hlt_d, hcons, hwf, hmax, -⟩ :=
        lowerLeftHullStep_cand_spec r d curr hcand
      cases q with
      | zero =>
        have hpos_next := lowerLeftHullStep_length_pos r d next
        have hhead : (lowerLeftHullStep r d next)[0]'hpos_next = next :=
          lowerLeftHullStep_head r d next
        have h0 : (lowerLeftHullStep r d curr)[0]'(by omega) = curr := by simp [hcons]
        have h1 : (lowerLeftHullStep r d curr)[1]'hq = next := by simp [hcons, hhead]
        rw [h0] at hm
        rw [h0, h1]
        by_cases hdm : d curr ≤ d m
        · have hs_pos : 0 < (d curr - d next) / (r next - r curr) :=
            div_pos (sub_pos.mpr hlt_d) (sub_pos.mpr hlt_r)
          have hprod : 0 ≤ ((d curr - d next) / (r next - r curr)) * (r m - r curr) :=
            mul_nonneg (le_of_lt hs_pos) (sub_nonneg.mpr (le_of_lt hm))
          linarith
        · push Not at hdm
          have hm_le := hmax m hm hdm
          have hmul : d curr - d m ≤ ((d curr - d next) / (r next - r curr)) * (r m - r curr) :=
            (div_le_iff₀ (sub_pos.mpr hm)).mp hm_le
          linarith
      | succ q' =>
        have hq' : q' + 1 < (lowerLeftHullStep r d next).length := by
          simp only [hcons, List.length_cons] at hq
          omega
        have hget1 : (lowerLeftHullStep r d curr)[q' + 1]'(by omega) =
            (lowerLeftHullStep r d next)[q']'(by omega) := by
          simp [hcons]
        have hget2 : (lowerLeftHullStep r d curr)[q' + 2]'hq =
            (lowerLeftHullStep r d next)[q' + 1]'hq' := by
          simp [hcons]
        rw [hget1] at hm
        rw [hget1, hget2]
        exact ih next hwf q' hq' m hm
    · obtain ⟨hsingle, -⟩ := lowerLeftHullStep_not_cand_spec r d curr hcand
      simp only [hsingle, List.length_singleton] at hq
      omega

private lemma lowerLeftHullStep_adjacent_slope_gt {M : Type*} [Fintype M]
    (r d : M → ℝ) (curr : M) :
    ∀ (q : ℕ) (hq : q + 2 < (lowerLeftHullStep r d curr).length),
      (d ((lowerLeftHullStep r d curr)[q + 1]'(by omega)) -
          d ((lowerLeftHullStep r d curr)[q + 2]'hq)) /
        (r ((lowerLeftHullStep r d curr)[q + 2]'hq) -
          r ((lowerLeftHullStep r d curr)[q + 1]'(by omega))) <
      (d ((lowerLeftHullStep r d curr)[q]'(by omega)) -
          d ((lowerLeftHullStep r d curr)[q + 1]'(by omega))) /
        (r ((lowerLeftHullStep r d curr)[q + 1]'(by omega)) -
          r ((lowerLeftHullStep r d curr)[q]'(by omega))) := by
  induction curr using
      (measure (fun x : M ↦ (Finset.univ.filter fun m ↦ r x < r m).card)).wf.induction with
  | h curr ih =>
    intro q hq
    by_cases hcand : (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty
    · obtain ⟨next, hlt_r, hlt_d, hcons, hwf, hmax, hties_max⟩ :=
        lowerLeftHullStep_cand_spec r d curr hcand
      cases q with
      | zero =>
        have hlen_next : 1 < (lowerLeftHullStep r d next).length := by
          simp only [hcons, List.length_cons] at hq
          omega
        have hhead : (lowerLeftHullStep r d next)[0]'(by omega) = next :=
          lowerLeftHullStep_head r d next
        set next2 := (lowerLeftHullStep r d next)[1]'hlen_next
        have h0 : (lowerLeftHullStep r d curr)[0]'(by omega) = curr := by simp [hcons]
        have h1 : (lowerLeftHullStep r d curr)[1]'(by omega) = next := by simp [hcons, hhead]
        have h2 : (lowerLeftHullStep r d curr)[2]'hq = next2 := by simp [hcons, next2]
        rw [h0, h1, h2]
        have hlt_r2 : r next < r next2 := by
          have hs := lowerLeftHullStep_strictMono_rate r d next ⟨0, by omega⟩ ⟨1, hlen_next⟩
            (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          change r ((lowerLeftHullStep r d next)[0]'(by omega)) <
            r ((lowerLeftHullStep r d next)[1]'hlen_next) at hs
          simpa [hhead, next2] using hs
        have hlt_d2 : d next2 < d next := by
          have hs := lowerLeftHullStep_strictAnti_dist r d next ⟨0, by omega⟩ ⟨1, hlen_next⟩
            (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          change d ((lowerLeftHullStep r d next)[1]'hlen_next) <
            d ((lowerLeftHullStep r d next)[0]'(by omega)) at hs
          simpa [hhead, next2] using hs
        have hnext2_le := hmax next2 (lt_trans hlt_r hlt_r2) (lt_trans hlt_d2 hlt_d)
        by_contra hle_slope
        push Not at hle_slope
        set s := (d curr - d next) / (r next - r curr)
        have hpos1 : 0 < r next - r curr := sub_pos.mpr hlt_r
        have hpos2 : 0 < r next2 - r next := sub_pos.mpr hlt_r2
        have hpos12 : 0 < r next2 - r curr := sub_pos.mpr (lt_trans hlt_r hlt_r2)
        have heq1 : d curr - d next = s * (r next - r curr) :=
          (div_mul_cancel₀ _ (ne_of_gt hpos1)).symm
        have hle2 : s * (r next2 - r next) ≤ d next - d next2 :=
          (le_div_iff₀ hpos2).mp hle_slope
        have hle12 : s ≤ (d curr - d next2) / (r next2 - r curr) := by
          rw [le_div_iff₀ hpos12]
          linarith
        have hr_le := hties_max next2 (lt_trans hlt_r hlt_r2) (lt_trans hlt_d2 hlt_d)
          (le_antisymm hnext2_le hle12)
        linarith
      | succ q' =>
        have hq' : q' + 2 < (lowerLeftHullStep r d next).length := by
          simp only [hcons, List.length_cons] at hq
          omega
        have hget0 : (lowerLeftHullStep r d curr)[q' + 1]'(by omega) =
            (lowerLeftHullStep r d next)[q']'(by omega) := by
          simp [hcons]
        have hget1 : (lowerLeftHullStep r d curr)[q' + 2]'(by omega) =
            (lowerLeftHullStep r d next)[q' + 1]'(by omega) := by
          simp [hcons]
        have hget2 : (lowerLeftHullStep r d curr)[q' + 3]'hq =
            (lowerLeftHullStep r d next)[q' + 2]'hq' := by
          simp [hcons]
        rw [hget0, hget1, hget2]
        exact ih next hwf q' hq'
    · obtain ⟨hsingle, -⟩ := lowerLeftHullStep_not_cand_spec r d curr hcand
      simp only [hsingle, List.length_singleton] at hq
      omega

variable {M : Type*} [Fintype M] [Nonempty M]

/-- Constructive lower-left convex hull of `{(r m, d m) | m ∈ M}` ordered by increasing rate. -/
noncomputable def lowerLeftHull (r d : M → ℝ) : List M :=
  lowerLeftHullStep r d (lowerLeftHullStart r d)

/-- Unfolding lemma for `lowerLeftHull`. -/
theorem lowerLeftHull_def (r d : M → ℝ) :
    lowerLeftHull r d = lowerLeftHullStep r d (lowerLeftHullStart r d) :=
  rfl

/-- The lower-left convex hull is nonempty. -/
theorem lowerLeftHull_ne_nil {r d : M → ℝ} : lowerLeftHull r d ≠ [] :=
  lowerLeftHullStep_ne_nil r d (lowerLeftHullStart r d)

/-- The lower-left convex hull has positive length. -/
theorem lowerLeftHull_length_pos {r d : M → ℝ} : 0 < (lowerLeftHull r d).length :=
  lowerLeftHullStep_length_pos r d (lowerLeftHullStart r d)

/-- The first vertex of `lowerLeftHull` achieves the minimum rate across all `m : M`. -/
theorem lowerLeftHull_head_min_rate {r d : M → ℝ} :
    ∀ m : M, r ((lowerLeftHull r d)[0]'lowerLeftHull_length_pos) ≤ r m := by
  intro m
  have hhead : (lowerLeftHull r d)[0]'lowerLeftHull_length_pos = lowerLeftHullStart r d :=
    lowerLeftHullStep_head r d (lowerLeftHullStart r d)
  rw [hhead]
  exact (lowerLeftHullStart_spec r d m).1

/-- Rates strictly increase along `lowerLeftHull`. -/
theorem lowerLeftHull_strictMono_rate {r d : M → ℝ} :
    ∀ (a b : Fin (lowerLeftHull r d).length), a < b →
      r (lowerLeftHull r d)[a] < r (lowerLeftHull r d)[b] :=
  lowerLeftHullStep_strictMono_rate r d (lowerLeftHullStart r d)

/-- Distortions strictly decrease along `lowerLeftHull`. -/
theorem lowerLeftHull_strictAnti_dist {r d : M → ℝ} :
    ∀ (a b : Fin (lowerLeftHull r d).length), a < b →
      d (lowerLeftHull r d)[b] < d (lowerLeftHull r d)[a] :=
  lowerLeftHullStep_strictAnti_dist r d (lowerLeftHullStart r d)

/-- Segment slope magnitudes `(d_p - d_{p+1}) / (r_{p+1} - r_p)` along `lowerLeftHull`. -/
noncomputable def hullSlopes (r d : M → ℝ) : List ℝ :=
  (List.finRange ((lowerLeftHull r d).length - 1)).map fun a ↦
    (d (lowerLeftHull r d)[a.1] - d (lowerLeftHull r d)[a.1 + 1]) /
      (r (lowerLeftHull r d)[a.1 + 1] - r (lowerLeftHull r d)[a.1])

/-- Unfolding lemma for `hullSlopes`. -/
theorem hullSlopes_def (r d : M → ℝ) :
    hullSlopes r d =
      (List.finRange ((lowerLeftHull r d).length - 1)).map fun a ↦
        (d (lowerLeftHull r d)[a.1] - d (lowerLeftHull r d)[a.1 + 1]) /
          (r (lowerLeftHull r d)[a.1 + 1] - r (lowerLeftHull r d)[a.1]) :=
  rfl

/-- There is one fewer segment slope than vertices on `lowerLeftHull`. -/
theorem hullSlopes_length {r d : M → ℝ} :
    (hullSlopes r d).length + 1 = (lowerLeftHull r d).length := by
  have hpos := lowerLeftHull_length_pos (r := r) (d := d)
  simp only [hullSlopes, List.length_map, List.length_finRange]
  omega

/-- Every segment slope magnitude on `lowerLeftHull` is strictly positive. -/
theorem hullSlopes_pos {r d : M → ℝ} :
    ∀ a : Fin (hullSlopes r d).length, 0 < (hullSlopes r d)[a] := by
  intro a
  have hlen := hullSlopes_length (r := r) (d := d)
  have hget : (hullSlopes r d)[a.1]'a.2 =
      (d (lowerLeftHull r d)[a.1] - d (lowerLeftHull r d)[a.1 + 1]) /
        (r (lowerLeftHull r d)[a.1 + 1] - r (lowerLeftHull r d)[a.1]) := by
    simp only [hullSlopes, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  change 0 < (hullSlopes r d)[a.1]'a.2
  rw [hget]
  have hr : r (lowerLeftHull r d)[a.1] < r (lowerLeftHull r d)[a.1 + 1] :=
    lowerLeftHull_strictMono_rate ⟨a.1, by omega⟩ ⟨a.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1))
  have hd : d (lowerLeftHull r d)[a.1 + 1] < d (lowerLeftHull r d)[a.1] :=
    lowerLeftHull_strictAnti_dist ⟨a.1, by omega⟩ ⟨a.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1))
  exact div_pos (sub_pos.mpr hd) (sub_pos.mpr hr)

/-- Segment slope magnitudes strictly decrease along `lowerLeftHull`. -/
theorem hullSlopes_strictAnti {r d : M → ℝ} :
    ∀ a b : Fin (hullSlopes r d).length, a < b → (hullSlopes r d)[b] < (hullSlopes r d)[a] := by
  refine fin_strictAnti_of_succ ?_
  intro k hk
  have hlen := hullSlopes_length (r := r) (d := d)
  have hget1 : (hullSlopes r d)[k + 1]'hk =
      (d (lowerLeftHull r d)[k + 1] - d (lowerLeftHull r d)[k + 2]) /
        (r (lowerLeftHull r d)[k + 2] - r (lowerLeftHull r d)[k + 1]) := by
    simp only [hullSlopes, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have hget0 : (hullSlopes r d)[k]'(by omega) =
      (d (lowerLeftHull r d)[k] - d (lowerLeftHull r d)[k + 1]) /
        (r (lowerLeftHull r d)[k + 1] - r (lowerLeftHull r d)[k]) := by
    simp only [hullSlopes, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  change (hullSlopes r d)[k + 1]'hk < (hullSlopes r d)[k]'(by omega)
  rw [hget1, hget0]
  have hlt_step : k + 2 < (lowerLeftHullStep r d (lowerLeftHullStart r d)).length := by
    change k + 2 < (lowerLeftHull r d).length
    omega
  exact lowerLeftHullStep_adjacent_slope_gt r d (lowerLeftHullStart r d) k hlt_step

/-- Extended-real slope breakpoint sequence `⊤ :: hullSlopes ++ [0]` for a single prompt. -/
noncomputable def hullLambdasEReal (r d : M → ℝ) : List EReal :=
  ⊤ :: (hullSlopes r d).map Real.toEReal ++ [0]

/-- Unfolding lemma for `hullLambdasEReal`. -/
theorem hullLambdasEReal_def (r d : M → ℝ) :
    hullLambdasEReal r d = ⊤ :: (hullSlopes r d).map Real.toEReal ++ [0] :=
  rfl

/-- `hullLambdasEReal` has one more entry than the number of vertices in `lowerLeftHull`. -/
theorem hullLambdasEReal_length {r d : M → ℝ} :
    (hullLambdasEReal r d).length = (lowerLeftHull r d).length + 1 := by
  have hlen := hullSlopes_length (r := r) (d := d)
  simp only [hullLambdasEReal, List.cons_append, List.length_cons, List.length_append,
    List.length_map, List.length_nil]
  omega

/-- The initial breakpoint in `hullLambdasEReal` is `⊤`. -/
theorem hullLambdasEReal_zero {r d : M → ℝ} :
    (hullLambdasEReal r d)[0]'(by simp [hullLambdasEReal_length]) = ⊤ := by
  simp [hullLambdasEReal]

/-- The final breakpoint in `hullLambdasEReal` is `0`. -/
theorem hullLambdasEReal_last {r d : M → ℝ} :
    (hullLambdasEReal r d)[(lowerLeftHull r d).length]'(by simp [hullLambdasEReal_length]) = 0 := by
  have hlen := hullSlopes_length (r := r) (d := d)
  have haux : ∀ (k : ℕ) (hk : k = (hullSlopes r d).length + 1),
      ((⊤ :: (hullSlopes r d).map Real.toEReal) ++ [0])[k]'(by simp [hk]) = 0 := by
    intro k hk
    subst hk
    rw [List.getElem_append_right (by simp)]
    simp
  exact haux (lowerLeftHull r d).length hlen.symm

private lemma hullLambdasEReal_getElem_zero {r d : M → ℝ}
    (h0 : 0 < (hullLambdasEReal r d).length) :
    (hullLambdasEReal r d)[0]'h0 = ⊤ :=
  hullLambdasEReal_zero

private lemma hullLambdasEReal_getElem_succ {r d : M → ℝ}
    (k : ℕ) (hk : k < (hullSlopes r d).length)
    (hk' : k + 1 < (hullLambdasEReal r d).length) :
    (hullLambdasEReal r d)[k + 1]'hk' = ((hullSlopes r d)[k] : EReal) := by
  simp [hullLambdasEReal_def, hk]

private lemma hullLambdasEReal_getElem_last {r d : M → ℝ}
    (k : ℕ) (hk : k = (hullSlopes r d).length + 1)
    (hk' : k < (hullLambdasEReal r d).length) :
    (hullLambdasEReal r d)[k]'hk' = 0 := by
  have hlen := hullSlopes_length (r := r) (d := d)
  have hk_eq : k = (lowerLeftHull r d).length := by omega
  subst hk_eq
  exact hullLambdasEReal_last

/-- Extended-real breakpoints in `hullLambdasEReal` strictly decrease. -/
theorem hullLambdasEReal_strictAnti {r d : M → ℝ} :
    ∀ u v : Fin (hullLambdasEReal r d).length, u < v →
      (hullLambdasEReal r d)[v] < (hullLambdasEReal r d)[u] := by
  intro u v huv
  have huv_nat : u.1 < v.1 := huv
  have hlen_l := hullLambdasEReal_length (r := r) (d := d)
  have hlen_s := hullSlopes_length (r := r) (d := d)
  rcases u with ⟨u_val, hu⟩
  rcases v with ⟨v_val, hv⟩
  dsimp only at huv_nat
  change (hullLambdasEReal r d)[v_val]'hv < (hullLambdasEReal r d)[u_val]'hu
  rcases u_val with _ | i
  · rw [hullLambdasEReal_getElem_zero hu]
    rcases v_val with _ | j
    · omega
    · rcases lt_trichotomy j (hullSlopes r d).length with hj | rfl | hj
      · rw [hullLambdasEReal_getElem_succ j hj hv]
        exact EReal.coe_lt_top _
      · rw [hullLambdasEReal_getElem_last _ rfl hv]
        exact EReal.zero_lt_top
      · omega
  · rcases v_val with _ | j
    · omega
    · have hi : i < (hullSlopes r d).length := by omega
      rw [hullLambdasEReal_getElem_succ i hi hu]
      rcases lt_trichotomy j (hullSlopes r d).length with hj | rfl | hj
      · rw [hullLambdasEReal_getElem_succ j hj hv, EReal.coe_lt_coe_iff]
        exact hullSlopes_strictAnti ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr (by omega))
      · rw [hullLambdasEReal_getElem_last _ rfl hv, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        exact hullSlopes_pos ⟨i, hi⟩
      · omega

private lemma hullLambdasEReal_real_bounds {r d : M → ℝ}
    (p : Fin (lowerLeftHull r d).length) {lam : ℝ}
    (hlo : (hullLambdasEReal r d)[p.1 + 1]'(by simp [hullLambdasEReal_length]) ≤ (lam : EReal))
    (hhi : (lam : EReal) ≤ (hullLambdasEReal r d)[p.1]'(by simp [hullLambdasEReal_length])) :
    (∀ (hp : p.1 + 1 < (lowerLeftHull r d).length),
      (hullSlopes r d)[p.1]'(by have := hullSlopes_length (r := r) (d := d); omega) ≤ lam) ∧
    (∀ (q : ℕ) (hq : q < p.1),
      lam ≤ (hullSlopes r d)[q]'(by have := hullSlopes_length (r := r) (d := d); omega)) := by
  have hlen_s := hullSlopes_length (r := r) (d := d)
  have hlen_l := hullLambdasEReal_length (r := r) (d := d)
  refine ⟨?_, ?_⟩
  · intro hp
    have hps : p.1 < (hullSlopes r d).length := by omega
    rw [hullLambdasEReal_getElem_succ p.1 hps] at hlo
    exact EReal.coe_le_coe_iff.mp hlo
  · intro q hq
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : p.1 ≠ 0) with ⟨p', hp'⟩
    have hp's : p' < (hullSlopes r d).length := by omega
    have hqs : q < (hullSlopes r d).length := by omega
    have hlam_le_p' : lam ≤ (hullSlopes r d)[p']'hp's := by
      have hhi' : (lam : EReal) ≤ (hullLambdasEReal r d)[p' + 1]'(by omega) := by
        simpa [hp'] using hhi
      rw [hullLambdasEReal_getElem_succ p' hp's] at hhi'
      exact EReal.coe_le_coe_iff.mp hhi'
    rcases eq_or_lt_of_le (by omega : q ≤ p') with rfl | hqp'
    · exact hlam_le_p'
    · exact le_trans hlam_le_p'
        (le_of_lt (hullSlopes_strictAnti ⟨q, hqs⟩ ⟨p', hp's⟩ (Fin.mk_lt_mk.mpr hqp')))

private lemma hull_vertex_minimizes_among_hull {r d : M → ℝ}
    (p : Fin (lowerLeftHull r d).length) {lam : ℝ}
    (hlo : ∀ (hp : p.1 + 1 < (lowerLeftHull r d).length),
      (hullSlopes r d)[p.1]'(by have := hullSlopes_length (r := r) (d := d); omega) ≤ lam)
    (hhi : ∀ (q : ℕ) (hq : q < p.1),
      lam ≤ (hullSlopes r d)[q]'(by have := hullSlopes_length (r := r) (d := d); omega)) :
    ∀ q : Fin (lowerLeftHull r d).length,
      d (lowerLeftHull r d)[p] + lam * r (lowerLeftHull r d)[p] ≤
        d (lowerLeftHull r d)[q] + lam * r (lowerLeftHull r d)[q] := by
  have hlen_s := hullSlopes_length (r := r) (d := d)
  have hstep_le : ∀ (k : ℕ) (hk : k + 1 < (lowerLeftHull r d).length),
      lam ≤ (hullSlopes r d)[k]'(by omega) →
      d (lowerLeftHull r d)[k + 1] + lam * r (lowerLeftHull r d)[k + 1] ≤
        d (lowerLeftHull r d)[k] + lam * r (lowerLeftHull r d)[k] := by
    intro k hk hle
    have hr : 0 < r (lowerLeftHull r d)[k + 1] - r (lowerLeftHull r d)[k] :=
      sub_pos.mpr (lowerLeftHull_strictMono_rate ⟨k, by omega⟩ ⟨k + 1, hk⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have hslope : (hullSlopes r d)[k]'(by omega) =
        (d (lowerLeftHull r d)[k] - d (lowerLeftHull r d)[k + 1]) /
          (r (lowerLeftHull r d)[k + 1] - r (lowerLeftHull r d)[k]) := by
      simp [hullSlopes]
    rw [hslope, le_div_iff₀ hr] at hle
    linarith
  have hstep_ge : ∀ (k : ℕ) (hk : k + 1 < (lowerLeftHull r d).length),
      (hullSlopes r d)[k]'(by omega) ≤ lam →
      d (lowerLeftHull r d)[k] + lam * r (lowerLeftHull r d)[k] ≤
        d (lowerLeftHull r d)[k + 1] + lam * r (lowerLeftHull r d)[k + 1] := by
    intro k hk hle
    have hr : 0 < r (lowerLeftHull r d)[k + 1] - r (lowerLeftHull r d)[k] :=
      sub_pos.mpr (lowerLeftHull_strictMono_rate ⟨k, by omega⟩ ⟨k + 1, hk⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have hslope : (hullSlopes r d)[k]'(by omega) =
        (d (lowerLeftHull r d)[k] - d (lowerLeftHull r d)[k + 1]) /
          (r (lowerLeftHull r d)[k + 1] - r (lowerLeftHull r d)[k]) := by
      simp [hullSlopes]
    rw [hslope, div_le_iff₀ hr] at hle
    linarith
  intro q
  rcases lt_trichotomy q.1 p.1 with hqp | hqp | hpq
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, p.1 = q.1 + k := ⟨p.1 - q.1, by omega⟩
    have hchain : ∀ (m : ℕ) (hm : q.1 + m ≤ p.1),
        d ((lowerLeftHull r d)[q.1 + m]'(by omega)) +
            lam * r ((lowerLeftHull r d)[q.1 + m]'(by omega)) ≤
          d (lowerLeftHull r d)[q] + lam * r (lowerLeftHull r d)[q] := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hstep_le (q.1 + m) (by omega) (hhi (q.1 + m) (by omega))
        have h2 := ih (by omega)
        exact le_trans h1 h2
    have hres := hchain k (by omega)
    have hget : (lowerLeftHull r d)[q.1 + k]'(by omega) = (lowerLeftHull r d)[p] := by
      congr 1
      exact hk.symm
    rwa [hget] at hres
  · have hqp' : q = p := Fin.ext hqp
    subst hqp'
    exact le_rfl
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, q.1 = p.1 + k := ⟨q.1 - p.1, by omega⟩
    have hchain : ∀ (m : ℕ) (hm : p.1 + m ≤ q.1),
        d (lowerLeftHull r d)[p] + lam * r (lowerLeftHull r d)[p] ≤
          d ((lowerLeftHull r d)[p.1 + m]'(by omega)) +
            lam * r ((lowerLeftHull r d)[p.1 + m]'(by omega)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hps : p.1 < (hullSlopes r d).length := by omega
        have hle_slope : (hullSlopes r d)[p.1 + m]'(by omega) ≤ lam := by
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
          · simpa using hlo (by omega)
          · exact le_trans (le_of_lt (hullSlopes_strictAnti ⟨p.1, hps⟩ ⟨p.1 + m, by omega⟩
              (Fin.mk_lt_mk.mpr (by omega)))) (hlo (by omega))
        have h1 := hstep_ge (p.1 + m) (by omega) hle_slope
        have h2 := ih (by omega)
        exact le_trans h2 h1
    have hres := hchain k (by omega)
    have hget : (lowerLeftHull r d)[p.1 + k]'(by omega) = (lowerLeftHull r d)[q] := by
      congr 1
      exact hk.symm
    rwa [hget] at hres

private lemma exists_hull_vertex_le_obj {r d : M → ℝ} {lam : ℝ} (h0 : 0 ≤ lam) (m : M) :
    ∃ q : Fin (lowerLeftHull r d).length,
      d (lowerLeftHull r d)[q] + lam * r (lowerLeftHull r d)[q] ≤ d m + lam * r m := by
  have hlen_pos := lowerLeftHull_length_pos (r := r) (d := d)
  set idxSet := Finset.univ.filter (fun q : Fin (lowerLeftHull r d).length ↦
    r (lowerLeftHull r d)[q] ≤ r m)
  have h0_mem : (⟨0, hlen_pos⟩ : Fin (lowerLeftHull r d).length) ∈ idxSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lowerLeftHull_head_min_rate m⟩
  set q := idxSet.max' ⟨_, h0_mem⟩
  have hq_mem : q ∈ idxSet := idxSet.max'_mem ⟨_, h0_mem⟩
  have hq_le : r (lowerLeftHull r d)[q] ≤ r m := (Finset.mem_filter.mp hq_mem).2
  rcases eq_or_lt_of_le hq_le with hrm_eq | hrm_lt
  · refine ⟨q, ?_⟩
    have hd_le : d (lowerLeftHull r d)[q] ≤ d m :=
      lowerLeftHullStep_eq_rate_le_dist r d (lowerLeftHullStart r d)
        (fun x hx ↦ (lowerLeftHullStart_spec r d x).2 hx) q.1 q.2 m hrm_eq.symm
    rw [hrm_eq]
    linarith
  · by_cases hlast : q.1 + 1 < (lowerLeftHull r d).length
    · have hlt_next : r m < r (lowerLeftHull r d)[q.1 + 1] := by
        by_contra hle_next
        push Not at hle_next
        have hnext_mem : (⟨q.1 + 1, hlast⟩ : Fin (lowerLeftHull r d).length) ∈ idxSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_next⟩
        have hle_q := idxSet.le_max' ⟨q.1 + 1, hlast⟩ hnext_mem
        simp only [Fin.le_def] at hle_q
        omega
      have hseg := lowerLeftHullStep_segment_upper_bound r d (lowerLeftHullStart r d) q.1 hlast m
        hrm_lt
      set s := (d (lowerLeftHull r d)[q.1] - d (lowerLeftHull r d)[q.1 + 1]) /
        (r (lowerLeftHull r d)[q.1 + 1] - r (lowerLeftHull r d)[q.1])
      change d (lowerLeftHull r d)[q.1] - s * (r m - r (lowerLeftHull r d)[q.1]) ≤ d m at hseg
      by_cases hslam : s ≤ lam
      · refine ⟨q, ?_⟩
        have hprod : 0 ≤ (lam - s) * (r m - r (lowerLeftHull r d)[q.1]) :=
          mul_nonneg (sub_nonneg.mpr hslam) (sub_nonneg.mpr (le_of_lt hrm_lt))
        change d (lowerLeftHull r d)[q.1] + lam * r (lowerLeftHull r d)[q.1] ≤ d m + lam * r m
        linarith
      · push Not at hslam
        refine ⟨⟨q.1 + 1, hlast⟩, ?_⟩
        have hr_next : 0 < r (lowerLeftHull r d)[q.1 + 1] - r (lowerLeftHull r d)[q.1] :=
          sub_pos.mpr (lowerLeftHull_strictMono_rate q ⟨q.1 + 1, hlast⟩
            (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.1)))
        have hs_mul : s * (r (lowerLeftHull r d)[q.1 + 1] - r (lowerLeftHull r d)[q.1]) =
            d (lowerLeftHull r d)[q.1] - d (lowerLeftHull r d)[q.1 + 1] :=
          div_mul_cancel₀ _ (ne_of_gt hr_next)
        have hprod : (lam - s) * (r (lowerLeftHull r d)[q.1 + 1] - r (lowerLeftHull r d)[q.1]) ≤
            (lam - s) * (r m - r (lowerLeftHull r d)[q.1]) := by
          have hneg : lam - s ≤ 0 := sub_nonpos.mpr (le_of_lt hslam)
          have hsub : r m - r (lowerLeftHull r d)[q.1] ≤
              r (lowerLeftHull r d)[q.1 + 1] - r (lowerLeftHull r d)[q.1] :=
            sub_le_sub_right (le_of_lt hlt_next) _
          nlinarith
        change d (lowerLeftHull r d)[q.1 + 1] + lam * r (lowerLeftHull r d)[q.1 + 1] ≤
          d m + lam * r m
        linarith
    · have hq_last : q.1 = (lowerLeftHull r d).length - 1 := by omega
      refine ⟨q, ?_⟩
      have hd_le : d (lowerLeftHull r d)[q] ≤ d m := by
        have hlast_no := lowerLeftHullStep_last_no_cand r d (lowerLeftHullStart r d) m
        have hq_eq : (lowerLeftHull r d)[q.1]'q.2 =
            (lowerLeftHullStep r d (lowerLeftHullStart r d))[
              (lowerLeftHullStep r d (lowerLeftHullStart r d)).length - 1]'(
              Nat.sub_lt (lowerLeftHullStep_length_pos r d (lowerLeftHullStart r d))
                Nat.zero_lt_one) := by
          simp only [lowerLeftHull_def]
          congr 1
        change r ((lowerLeftHull r d)[q.1]'q.2) < r m at hrm_lt
        change d ((lowerLeftHull r d)[q.1]'q.2) ≤ d m
        rw [hq_eq] at hrm_lt ⊢
        exact hlast_no hrm_lt
      have hlam_r : lam * r (lowerLeftHull r d)[q] ≤ lam * r m :=
        mul_le_mul_of_nonneg_left (le_of_lt hrm_lt) h0
      linarith

/-- Fundamental Variational Theorem: for `lam ≥ 0` in
    `[hullLambdasEReal[p+1], hullLambdasEReal[p]]`, the `p`-th vertex of `lowerLeftHull` minimizes
    `d m + lam * r m` over all `m : M`. -/
theorem lowerLeftHull_minimizes_on_interval {r d : M → ℝ}
    (p : Fin (lowerLeftHull r d).length) {lam : ℝ} (h0 : 0 ≤ lam)
    (hlo : (hullLambdasEReal r d)[p.1 + 1]'(by simp [hullLambdasEReal_length]) ≤
      (lam : EReal))
    (hhi : (lam : EReal) ≤
      (hullLambdasEReal r d)[p.1]'(by simp [hullLambdasEReal_length])) :
    ∀ m : M, d (lowerLeftHull r d)[p] + lam * r (lowerLeftHull r d)[p] ≤ d m + lam * r m := by
  intro m
  have hbounds := hullLambdasEReal_real_bounds p hlo hhi
  obtain ⟨q, hq⟩ := exists_hull_vertex_le_obj h0 m
  exact le_trans (hull_vertex_minimizes_among_hull p hbounds.1 hbounds.2 q) hq

/-- Because rates strictly increase along `lowerLeftHull`, the number of vertices on the
lower-left convex hull is at most the number of distinct rate values `(Finset.univ.image r).card`.
-/
theorem lowerLeftHull_length_le_card_image_rate {r d : M → ℝ} :
    (lowerLeftHull r d).length ≤ (Finset.univ.image r).card := by
  classical
  have hinj : Function.Injective (fun a : Fin (lowerLeftHull r d).length ↦
      (⟨r (lowerLeftHull r d)[a],
        Finset.mem_image_of_mem r (Finset.mem_univ _)⟩ : Finset.univ.image r)) := by
    intro a b hab
    have hr : r (lowerLeftHull r d)[a] = r (lowerLeftHull r d)[b] := congrArg Subtype.val hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hr (ne_of_lt (lowerLeftHull_strictMono_rate a b hlt))
    · rfl
    · exact absurd hr (ne_of_gt (lowerLeftHull_strictMono_rate b a hgt))
  simpa using Fintype.card_le_of_injective _ hinj

end SinglePromptHull

section MultiPromptMerger

variable {ι : Type*} [Fintype ι]
variable {M : ι → Type*} [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]

/-- Strictly descending list of all finite slope breakpoints across prompts, ending with `0`. -/
noncomputable def mergedFinSlopes (r d : ∀ i, M i → ℝ) : List ℝ :=
  (insert (0 : ℝ)
    (Finset.univ.biUnion fun i ↦ (hullSlopes (r i) (d i)).toFinset)).sort (· ≥ ·)

/-- Unfolding lemma for `mergedFinSlopes`. -/
theorem mergedFinSlopes_def (r d : ∀ i, M i → ℝ) :
    mergedFinSlopes r d =
      (insert (0 : ℝ)
        (Finset.univ.biUnion fun i ↦ (hullSlopes (r i) (d i)).toFinset)).sort (· ≥ ·) :=
  rfl

/-- `mergedFinSlopes` is always nonempty (since `0` is inserted). -/
theorem mergedFinSlopes_ne_nil {r d : ∀ i, M i → ℝ} : mergedFinSlopes r d ≠ [] := by
  rw [mergedFinSlopes_def, ← List.length_pos_iff_ne_nil, Finset.length_sort]
  exact Finset.card_pos.mpr (Finset.insert_nonempty 0 _)

/-- Entries of `mergedFinSlopes` strictly decrease. -/
theorem mergedFinSlopes_strictAnti {r d : ∀ i, M i → ℝ} :
    ∀ a b : Fin (mergedFinSlopes r d).length, a < b →
      (mergedFinSlopes r d)[b] < (mergedFinSlopes r d)[a] := by
  intro a b hab
  set s : Finset ℝ :=
    insert (0 : ℝ) (Finset.univ.biUnion fun i ↦ (hullSlopes (r i) (d i)).toFinset)
  have hp : List.Pairwise (· ≥ ·) (s.sort (· ≥ ·)) := Finset.pairwise_sort s (· ≥ ·)
  have hn : (s.sort (· ≥ ·)).Nodup := Finset.sort_nodup s (· ≥ ·)
  have hge : (mergedFinSlopes r d)[b.1]'b.2 ≤ (mergedFinSlopes r d)[a.1]'a.2 :=
    List.pairwise_iff_getElem.mp hp a.1 b.1 a.2 b.2 hab
  have hne : (mergedFinSlopes r d)[b.1]'b.2 ≠ (mergedFinSlopes r d)[a.1]'a.2 := by
    intro heq
    have hinj : (s.sort (· ≥ ·))[b.1]'b.2 = (s.sort (· ≥ ·))[a.1]'a.2 ↔ b.1 = a.1 :=
      hn.getElem_inj_iff
    exact Nat.ne_of_lt hab (hinj.mp heq).symm
  exact lt_of_le_of_ne hge hne

/-- Every entry of `mergedFinSlopes` is nonnegative. -/
theorem mergedFinSlopes_nonneg {r d : ∀ i, M i → ℝ} :
    ∀ a : Fin (mergedFinSlopes r d).length, 0 ≤ (mergedFinSlopes r d)[a] := by
  intro a
  have hmem : (mergedFinSlopes r d)[a] ∈
      (insert (0 : ℝ)
        (Finset.univ.biUnion fun i ↦ (hullSlopes (r i) (d i)).toFinset)).sort (· ≥ ·) :=
    List.getElem_mem a.2
  rw [Finset.mem_sort, Finset.mem_insert] at hmem
  rcases hmem with hzero | hmem
  · exact le_of_eq hzero.symm
  · rw [Finset.mem_biUnion] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    rw [List.mem_toFinset, List.mem_iff_getElem] at hi
    obtain ⟨k, hk, heq⟩ := hi
    rw [← heq]
    exact le_of_lt (hullSlopes_pos ⟨k, hk⟩)

/-- The final entry of `mergedFinSlopes` is `0`. -/
theorem mergedFinSlopes_last {r d : ∀ i, M i → ℝ} :
    (mergedFinSlopes r d)[(mergedFinSlopes r d).length - 1]'(
      Nat.sub_lt (List.length_pos_of_ne_nil mergedFinSlopes_ne_nil) Nat.zero_lt_one) = 0 := by
  have hpos := List.length_pos_of_ne_nil (mergedFinSlopes_ne_nil (r := r) (d := d))
  set lastIdx : Fin (mergedFinSlopes r d).length :=
    ⟨(mergedFinSlopes r d).length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  have hmem0 : (0 : ℝ) ∈ mergedFinSlopes r d := by
    rw [mergedFinSlopes_def, Finset.mem_sort]
    exact Finset.mem_insert_self 0 _
  obtain ⟨idx0, hidx0, heq0⟩ := List.mem_iff_getElem.mp hmem0
  have hnonneg : 0 ≤ (mergedFinSlopes r d)[lastIdx] := mergedFinSlopes_nonneg lastIdx
  have hle : idx0 ≤ lastIdx.1 := Nat.le_pred_of_lt hidx0
  rcases eq_or_lt_of_le hle with heq_idx | hlt_idx
  · change (mergedFinSlopes r d)[lastIdx.1]'lastIdx.2 = 0
    have h_eq : (mergedFinSlopes r d)[lastIdx.1]'lastIdx.2 =
        (mergedFinSlopes r d)[idx0]'hidx0 := by
      congr 1
      exact heq_idx.symm
    rw [h_eq, heq0]
  · exfalso
    have hlt_val := mergedFinSlopes_strictAnti ⟨idx0, hidx0⟩ lastIdx (Fin.mk_lt_mk.mpr hlt_idx)
    change (mergedFinSlopes r d)[lastIdx] < (mergedFinSlopes r d)[idx0] at hlt_val
    linarith

/-- Extended-real merged breakpoint partition `⊤ :: mergedFinSlopes`. -/
noncomputable def mergedLambdasEReal (r d : ∀ i, M i → ℝ) : List EReal :=
  ⊤ :: (mergedFinSlopes r d).map Real.toEReal

/-- Unfolding lemma for `mergedLambdasEReal`. -/
theorem mergedLambdasEReal_def (r d : ∀ i, M i → ℝ) :
    mergedLambdasEReal r d = ⊤ :: (mergedFinSlopes r d).map Real.toEReal :=
  rfl

/-- Length of `mergedLambdasEReal` is `(mergedFinSlopes r d).length + 1`. -/
theorem mergedLambdasEReal_length {r d : ∀ i, M i → ℝ} :
    (mergedLambdasEReal r d).length = (mergedFinSlopes r d).length + 1 := by
  simp [mergedLambdasEReal]

/-- Entries of `mergedLambdasEReal` strictly decrease. -/
theorem mergedLambdasEReal_strictAnti {r d : ∀ i, M i → ℝ} :
    ∀ u v : Fin (mergedLambdasEReal r d).length, u < v →
      (mergedLambdasEReal r d)[v] < (mergedLambdasEReal r d)[u] := by
  intro u v huv
  have huv_nat : u.1 < v.1 := huv
  have hlen := mergedLambdasEReal_length (r := r) (d := d)
  rcases u with ⟨u_val, hu⟩
  rcases v with ⟨v_val, hv⟩
  dsimp only at huv_nat
  change (mergedLambdasEReal r d)[v_val]'hv < (mergedLambdasEReal r d)[u_val]'hu
  rcases u_val with _ | i
  · rcases v_val with _ | j
    · omega
    · simp [mergedLambdasEReal, EReal.coe_lt_top]
  · rcases v_val with _ | j
    · omega
    · have hi : i < (mergedFinSlopes r d).length := by omega
      have hj : j < (mergedFinSlopes r d).length := by omega
      simp only [mergedLambdasEReal, List.getElem_cons_succ, List.getElem_map,
        EReal.coe_lt_coe_iff]
      exact mergedFinSlopes_strictAnti ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr (by omega))

/-- Every extended-real breakpoint of prompt `i` belongs to `mergedLambdasEReal`. -/
theorem mem_mergedLambdasEReal_of_mem_hullLambdasEReal {r d : ∀ i, M i → ℝ}
    (i : ι) {x : EReal} (hx : x ∈ hullLambdasEReal (r i) (d i)) :
    x ∈ mergedLambdasEReal r d := by
  rw [hullLambdasEReal_def, List.cons_append, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [mergedLambdasEReal]
  · rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rw [List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have hs_merged : s ∈ mergedFinSlopes r d := by
        rw [mergedFinSlopes_def, Finset.mem_sort]
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hs⟩)
      exact List.mem_cons_of_mem ⊤ (List.mem_map_of_mem hs_merged)
    · have h0_merged : (0 : ℝ) ∈ mergedFinSlopes r d := by
        rw [mergedFinSlopes_def, Finset.mem_sort]
        exact Finset.mem_insert_self 0 _
      rw [← EReal.coe_zero]
      exact List.mem_cons_of_mem ⊤ (List.mem_map_of_mem h0_merged)

/-- Each merged slope interval is contained in a unique single-prompt hull slope interval. -/
theorem existsUnique_hull_interval_superset {r d : ∀ i, M i → ℝ}
    (i : ι) (j : Fin (mergedFinSlopes r d).length) :
    ∃! p : Fin (lowerLeftHull (r i) (d i)).length,
      (hullLambdasEReal (r i) (d i))[p.1 + 1]'(by simp [hullLambdasEReal_length]) ≤
        (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length]) ∧
      (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length]) ≤
        (hullLambdasEReal (r i) (d i))[p.1]'(by simp [hullLambdasEReal_length]) := by
  have hlen_H : (hullLambdasEReal (r i) (d i)).length = (lowerLeftHull (r i) (d i)).length + 1 :=
    hullLambdasEReal_length
  have hlen_M : (mergedLambdasEReal r d).length = (mergedFinSlopes r d).length + 1 :=
    mergedLambdasEReal_length
  have hpos_H := lowerLeftHull_length_pos (r := r i) (d := d i)
  have hpos_M := List.length_pos_of_ne_nil (mergedFinSlopes_ne_nil (r := r) (d := d))
  set hi := (mergedLambdasEReal r d)[j.1]'(by omega)
  set lo := (mergedLambdasEReal r d)[j.1 + 1]'(by omega)
  have hlo_lt_hi : lo < hi :=
    mergedLambdasEReal_strictAnti ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
  have hM_last : (mergedLambdasEReal r d)[(mergedFinSlopes r d).length]'(by omega) = 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_M) with ⟨m, hm⟩
    have hm_len : m < (mergedFinSlopes r d).length := by omega
    have h1 : (mergedLambdasEReal r d)[(mergedFinSlopes r d).length]'(by omega) =
        ((mergedFinSlopes r d)[m]'hm_len : EReal) := by
      simp [mergedLambdasEReal_def, hm]
    have hlast := mergedFinSlopes_last (r := r) (d := d)
    have hm_eq : (mergedFinSlopes r d)[m]'hm_len = 0 := by
      have heq_idx : (mergedFinSlopes r d)[m]'hm_len =
          (mergedFinSlopes r d)[(mergedFinSlopes r d).length - 1]'(
            Nat.sub_lt hpos_M Nat.zero_lt_one) := by
        congr 1
        omega
      exact heq_idx.trans hlast
    rw [h1, hm_eq, EReal.coe_zero]
  have h0_le_lo : (0 : EReal) ≤ lo := by
    rw [← hM_last]
    rcases eq_or_lt_of_le (by omega : j.1 + 1 ≤ (mergedFinSlopes r d).length) with heq | hlt
    · exact le_of_eq (by congr 1; omega)
    · exact le_of_lt (mergedLambdasEReal_strictAnti ⟨j.1 + 1, by omega⟩
        ⟨(mergedFinSlopes r d).length, by omega⟩ (Fin.mk_lt_mk.mpr hlt))
  set S_idx := Finset.univ.filter (fun q : Fin (hullLambdasEReal (r i) (d i)).length ↦
    hi ≤ (hullLambdasEReal (r i) (d i))[q])
  have h0_S : (⟨0, by omega⟩ : Fin (hullLambdasEReal (r i) (d i)).length) ∈ S_idx := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change hi ≤ (hullLambdasEReal (r i) (d i))[0]'(by omega)
    rw [hullLambdasEReal_getElem_zero]
    exact le_top
  set p₀ := S_idx.max' ⟨_, h0_S⟩
  have hp₀_mem : p₀ ∈ S_idx := S_idx.max'_mem ⟨_, h0_S⟩
  have hhi_le_p₀ : hi ≤ (hullLambdasEReal (r i) (d i))[p₀] :=
    (Finset.mem_filter.mp hp₀_mem).2
  have hp₀_lt_len : p₀.1 < (lowerLeftHull (r i) (d i)).length := by
    by_contra hge
    push Not at hge
    have hp₀_eq : p₀.1 = (lowerLeftHull (r i) (d i)).length := by omega
    have hp₀_val : (hullLambdasEReal (r i) (d i))[p₀] = 0 :=
      hullLambdasEReal_getElem_last p₀.1 (by rw [hp₀_eq, ← hullSlopes_length]) p₀.2
    rw [hp₀_val] at hhi_le_p₀
    exact not_le_of_gt hlo_lt_hi (le_trans hhi_le_p₀ h0_le_lo)
  set p : Fin (lowerLeftHull (r i) (d i)).length := ⟨p₀.1, hp₀_lt_len⟩
  have hp1_not_S : (⟨p.1 + 1, by omega⟩ : Fin (hullLambdasEReal (r i) (d i)).length) ∉ S_idx := by
    intro hmem
    have hle := S_idx.le_max' ⟨p.1 + 1, by omega⟩ hmem
    simp only [Fin.le_def, p] at hle
    omega
  have hp1_lt_hi : (hullLambdasEReal (r i) (d i))[p.1 + 1]'(by omega) < hi := by
    by_contra hle
    push Not at hle
    exact hp1_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  have hp1_mem_M : (hullLambdasEReal (r i) (d i))[p.1 + 1]'(by omega) ∈ mergedLambdasEReal r d :=
    mem_mergedLambdasEReal_of_mem_hullLambdasEReal i (List.getElem_mem _)
  obtain ⟨u, hu, heq_u⟩ := List.mem_iff_getElem.mp hp1_mem_M
  have hp1_le_lo : (hullLambdasEReal (r i) (d i))[p.1 + 1]'(by omega) ≤ lo := by
    rw [← heq_u]
    have hj_lt_u : j.1 < u := by
      by_contra hle_u
      push Not at hle_u
      have hhi_le_u : hi ≤ (mergedLambdasEReal r d)[u]'hu := by
        rcases eq_or_lt_of_le hle_u with heq_ju | hlt_ju
        · change (mergedLambdasEReal r d)[j.1]'(by omega) ≤ (mergedLambdasEReal r d)[u]'hu
          exact le_of_eq (by congr 1; exact heq_ju.symm)
        · exact le_of_lt (mergedLambdasEReal_strictAnti ⟨u, hu⟩ ⟨j.1, by omega⟩
            (Fin.mk_lt_mk.mpr hlt_ju))
      rw [heq_u] at hhi_le_u
      exact not_le_of_gt hp1_lt_hi hhi_le_u
    have hj1_le_u : j.1 + 1 ≤ u := hj_lt_u
    rcases eq_or_lt_of_le hj1_le_u with heq_ju | hlt_ju
    · exact le_of_eq (by congr 1; exact heq_ju.symm)
    · exact le_of_lt (mergedLambdasEReal_strictAnti ⟨j.1 + 1, by omega⟩ ⟨u, hu⟩
        (Fin.mk_lt_mk.mpr hlt_ju))
  refine ⟨p, ⟨hp1_le_lo, hhi_le_p₀⟩, ?_⟩
  intro q ⟨hq_lo, hq_hi⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hqp | hpq
  · have hle_H : (hullLambdasEReal (r i) (d i))[p.1]'(by omega) ≤
        (hullLambdasEReal (r i) (d i))[q.1 + 1]'(by omega) := by
      rcases eq_or_lt_of_le (by omega : q.1 + 1 ≤ p.1) with heq | hlt
      · exact le_of_eq (by congr 1; omega)
      · exact le_of_lt (hullLambdasEReal_strictAnti ⟨q.1 + 1, by omega⟩ ⟨p.1, by omega⟩
          (Fin.mk_lt_mk.mpr hlt))
    exact not_le_of_gt hlo_lt_hi (le_trans hhi_le_p₀ (le_trans hle_H hq_lo))
  · have hle_H : (hullLambdasEReal (r i) (d i))[q.1]'(by omega) ≤
        (hullLambdasEReal (r i) (d i))[p.1 + 1]'(by omega) := by
      rcases eq_or_lt_of_le (by omega : p.1 + 1 ≤ q.1) with heq | hlt
      · exact le_of_eq (by congr 1; omega)
      · exact le_of_lt (hullLambdasEReal_strictAnti ⟨p.1 + 1, by omega⟩ ⟨q.1, by omega⟩
          (Fin.mk_lt_mk.mpr hlt))
    exact not_le_of_gt hlo_lt_hi (le_trans hq_hi (le_trans hle_H hp1_le_lo))

/-- Optimal vertex of prompt `i` assigned to merged slope interval `j`. -/
noncomputable def intervalMinimizer (r d : ∀ i, M i → ℝ) (i : ι)
    (j : Fin (mergedFinSlopes r d).length) : M i :=
  (lowerLeftHull (r i) (d i))[(existsUnique_hull_interval_superset i j).exists.choose]

/-- Unfolding lemma for `intervalMinimizer`. -/
theorem intervalMinimizer_def (r d : ∀ i, M i → ℝ) (i : ι)
    (j : Fin (mergedFinSlopes r d).length) :
    intervalMinimizer r d i j =
      (lowerLeftHull (r i) (d i))[(existsUnique_hull_interval_superset i j).exists.choose] :=
  rfl

/-- `intervalMinimizer r d i j` minimizes `d i m + lam * r i m` over `m : M i` for all `lam ≥ 0`
    lying in the `j`-th merged interval `[mergedLambdasEReal[j+1], mergedLambdasEReal[j]]`. -/
theorem intervalMinimizer_minimizes
    {r d : ∀ i, M i → ℝ} (j : Fin (mergedFinSlopes r d).length)
    {lam : ℝ} (h0 : 0 ≤ lam)
    (hlo : (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length]) ≤
      (lam : EReal))
    (hhi : (lam : EReal) ≤
      (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length]))
    (i : ι) (m : M i) :
    d i (intervalMinimizer r d i j) + lam * r i (intervalMinimizer r d i j) ≤
      d i m + lam * r i m := by
  have hspec := (existsUnique_hull_interval_superset (r := r) (d := d) i j).exists.choose_spec
  rw [intervalMinimizer_def]
  exact lowerLeftHull_minimizes_on_interval _ h0
    (le_trans hspec.1 hlo) (le_trans hhi hspec.2) m

/-- On the top interval `[mergedLambdasEReal[1], ⊤]`, `intervalMinimizer` minimizes rate `r i`. -/
theorem intervalMinimizer_zero_min_rate {r d : ∀ i, M i → ℝ} (i : ι) (m : M i) :
    r i (intervalMinimizer r d i ⟨0, List.length_pos_of_ne_nil (mergedFinSlopes_ne_nil)⟩) ≤
      r i m := by
  set j0 : Fin (mergedFinSlopes r d).length :=
    ⟨0, List.length_pos_of_ne_nil (mergedFinSlopes_ne_nil)⟩
  set p := (existsUnique_hull_interval_superset (r := r) (d := d) i j0).exists.choose
  have hhi := (existsUnique_hull_interval_superset (r := r) (d := d) i j0).exists.choose_spec.2
  have htop_le :
      ⊤ ≤ (hullLambdasEReal (r i) (d i))[p.1]'(by simp [hullLambdasEReal_length]) := by
    have hM0 : (mergedLambdasEReal r d)[j0.1]'(by simp [mergedLambdasEReal_length]) = ⊤ := by
      simp [mergedLambdasEReal, j0]
    exact hM0 ▸ hhi
  have hp0 : p.1 = 0 := by
    by_contra hp_ne
    have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero hp_ne
    have hlt := hullLambdasEReal_strictAnti (r := r i) (d := d i)
      ⟨0, by simp [hullLambdasEReal_length]⟩ ⟨p.1, by simp [hullLambdasEReal_length]⟩
      (Fin.mk_lt_mk.mpr hp_pos)
    change (hullLambdasEReal (r i) (d i))[p.1]'(by simp [hullLambdasEReal_length]) <
      (hullLambdasEReal (r i) (d i))[0]'(by simp [hullLambdasEReal_length]) at hlt
    rw [hullLambdasEReal_zero] at hlt
    exact not_le_of_gt hlt htop_le
  have hp_eq : (lowerLeftHull (r i) (d i))[p.1]'p.2 =
      (lowerLeftHull (r i) (d i))[0]'lowerLeftHull_length_pos := by
    congr 1
  rw [intervalMinimizer_def]
  change r i ((lowerLeftHull (r i) (d i))[p.1]'p.2) ≤ r i m
  rw [hp_eq]
  exact lowerLeftHull_head_min_rate m

end MultiPromptMerger

end Papers.arxiv_2407_15504
