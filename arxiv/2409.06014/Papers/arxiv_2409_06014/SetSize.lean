module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Robust Max Selection: Output Size Bounds (Section 2.2)

This module formalizes Section 2.2 ("Algorithmic constraint") of Trung Dang and Zhiyi Huang,
*"Robust Max Selection"* (`arXiv:2409.06014`).

## Main definitions

* `cyclicHardGraph n k`: a single comparison graph on `Fin n` whose top `min n (2 * k + 1)`
  vertices form a cyclic tournament (breaking antipodal ties cleanly when `n < 2 * k + 1` is
  even) above a transitive tail.
* `cyclicHardInstance n k hkn r hr`: for each `r < min n (2 * k + 1)`, a valid `Instance n k`
  on `cyclicHardGraph n k` whose uncorrupted maximum is `r`.
* `rankSelectAlg n k`: an explicit deterministic algorithm outputting `min n (2 * k + 1)`
  elements with smallest global rank `r_i`.

## Main results

* `output_size_lower_bound` (`lem:setsizelb`, `main.tex:208-212`): for any `k < n`, there exists
  a comparison graph on which any correct algorithm must output at least `min n (2 * k + 1)`
  elements.
* `topMinRanks_mem_max` and `rankSelectAlg_correct` (`lem:setsizeub`, `main.tex:227-229`):
  taking any `min n (2 * k + 1)` elements with smallest global ranks `r_i` (with arbitrary
  tie-breaking) always contains the uncorrupted maximum.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib

/-- The cyclic hard comparison graph on `Fin n` for `k` corrupted elements (`lem:setsizelb`).
Among the top `m = min n (2 * k + 1)` vertices, `u < v` has `u` larger than `v` iff
`2 * (v - u) ≤ m - 1`; every top vertex is larger than every lower vertex, and lower vertices
are ordered by decreasing index. -/
def cyclicHardGraph (n k : ℕ) : CompGraph n := fun p ↦
  let m := min n (2 * k + 1)
  if p.snd.val < m then decide (m - 1 < 2 * (p.snd.val - p.fst.val))
  else false

theorem cyclicHardGraph_apply_top {n k : ℕ} (p : Pair n)
    (hp : p.snd.val < min n (2 * k + 1)) :
    cyclicHardGraph n k p = decide (min n (2 * k + 1) - 1 < 2 * (p.snd.val - p.fst.val)) := by
  simp [cyclicHardGraph, hp]

theorem cyclicHardGraph_apply_bot {n k : ℕ} (p : Pair n)
    (hp : min n (2 * k + 1) ≤ p.snd.val) :
    cyclicHardGraph n k p = false := by
  simp [cyclicHardGraph, not_lt.mpr hp]

/-- Cyclic position of `x` relative to root `r` on the top `m = min n (2 * k + 1)` vertices,
extended by `x.val` on the lower tail. -/
private def cyclicPos (n k : ℕ) (r x : Fin n) : ℕ :=
  let m := min n (2 * k + 1)
  if x.val < m then (x.val + m - r.val) % m else x.val

/-- Number of uncorrupted vertices taken from the top `m`-block: `k + 1` when `2k + 1 ≤ n`,
and `n - k` when `n < 2k + 1`. -/
private def topUncorruptedCount (n k : ℕ) : ℕ :=
  min n (2 * k + 1) - k

private theorem topUncorruptedCount_pos {n k : ℕ} (hkn : k < n) :
    0 < topUncorruptedCount n k := by
  unfold topUncorruptedCount
  omega

private theorem two_mul_topUncorruptedCount_sub_one_le {n k : ℕ} :
    2 * (topUncorruptedCount n k - 1) ≤ min n (2 * k + 1) - 1 := by
  unfold topUncorruptedCount
  omega

private theorem cyclicPos_lt_top_gt {n k : ℕ} {r x y : Fin n}
    (hr : r.val < min n (2 * k + 1)) (hx : x.val < min n (2 * k + 1))
    (hy : y.val < min n (2 * k + 1))
    (hxpos : cyclicPos n k r x < topUncorruptedCount n k)
    (hypos : cyclicPos n k r y < topUncorruptedCount n k)
    (hxy : cyclicPos n k r x < cyclicPos n k r y) :
    (cyclicHardGraph n k).gt x y := by
  set m := min n (2 * k + 1)
  set a := (x.val + m - r.val) % m
  set b := (y.val + m - r.val) % m
  have ha_eq : cyclicPos n k r x = a := by simp [cyclicPos, m, hx, a]
  have hb_eq : cyclicPos n k r y = b := by simp [cyclicPos, m, hy, b]
  rw [ha_eq, hb_eq] at hxy
  rw [ha_eq] at hxpos
  rw [hb_eq] at hypos
  have hba_le : 2 * (b - a) ≤ m - 1 := by
    have h1 := two_mul_topUncorruptedCount_sub_one_le (n := n) (k := k)
    omega
  have hmod_sub : ∀ s : ℕ, m ≤ s → s < 2 * m → s % m = s - m := by
    intro s h1 h2
    have hlt2 : s - m < m := by omega
    have heq2 : s = (s - m) + m := by omega
    calc s % m = ((s - m) + m) % m := congrArg (· % m) heq2
      _ = s - m := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  have hx_mod : x.val = (r.val + a) % m := by
    have hxm : x.val < m := hx
    have hrm : r.val < m := hr
    have hadd : (r.val + (x.val + m - r.val)) % m = x.val % m := by
      have : r.val + (x.val + m - r.val) = x.val + m := by omega
      rw [this, Nat.add_mod_right]
    calc x.val = x.val % m := (Nat.mod_eq_of_lt hxm).symm
      _ = (r.val + (x.val + m - r.val)) % m := hadd.symm
      _ = (r.val + a) % m := (Nat.add_mod_mod r.val (x.val + m - r.val) m).symm
  have hy_mod : y.val = (r.val + b) % m := by
    have hym : y.val < m := hy
    have hrm : r.val < m := hr
    have hadd : (r.val + (y.val + m - r.val)) % m = y.val % m := by
      have : r.val + (y.val + m - r.val) = y.val + m := by omega
      rw [this, Nat.add_mod_right]
    calc y.val = y.val % m := (Nat.mod_eq_of_lt hym).symm
      _ = (r.val + (y.val + m - r.val)) % m := hadd.symm
      _ = (r.val + b) % m := (Nat.add_mod_mod r.val (y.val + m - r.val) m).symm
  have ha_lt : a < m := Nat.mod_lt _ (by omega)
  have hb_lt : b < m := Nat.mod_lt _ (by omega)
  have hne : x ≠ y := by
    intro heq
    subst heq
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [CompGraph.gt_of_lt_iff _ hlt]
    simp only [cyclicHardGraph, m, hy, ↓reduceIte, decide_eq_false_iff_not, not_lt]
    have hdiff : y.val - x.val = b - a := by
      have h1 : x.val < y.val := hlt
      by_cases hrx : r.val + a < m <;> by_cases hry : r.val + b < m
      · rw [Nat.mod_eq_of_lt hrx] at hx_mod
        rw [Nat.mod_eq_of_lt hry] at hy_mod
        omega
      · rw [Nat.mod_eq_of_lt hrx] at hx_mod
        rw [hmod_sub (r.val + b) (by omega) (by omega)] at hy_mod
        omega
      · omega
      · rw [hmod_sub (r.val + a) (by omega) (by omega)] at hx_mod
        rw [hmod_sub (r.val + b) (by omega) (by omega)] at hy_mod
        omega
    omega
  · rw [CompGraph.gt_of_gt_iff _ hgt]
    simp only [cyclicHardGraph, m, hx, ↓reduceIte, decide_eq_true_eq]
    have hdiff : x.val - y.val = m - (b - a) := by
      have h1 : y.val < x.val := hgt
      by_cases hrx : r.val + a < m <;> by_cases hry : r.val + b < m
      · rw [Nat.mod_eq_of_lt hrx] at hx_mod
        rw [Nat.mod_eq_of_lt hry] at hy_mod
        omega
      · rw [Nat.mod_eq_of_lt hrx] at hx_mod
        rw [hmod_sub (r.val + b) (by omega) (by omega)] at hy_mod
        omega
      · omega
      · rw [hmod_sub (r.val + a) (by omega) (by omega)] at hx_mod
        rw [hmod_sub (r.val + b) (by omega) (by omega)] at hy_mod
        omega
    omega

/-- For each `r < min n (2 * k + 1)`, the valid `Instance n k` on `cyclicHardGraph n k`
whose uncorrupted maximum is `r`. -/
def cyclicHardInstance (n k : ℕ) (hkn : k < n) (r : Fin n)
    (hr : r.val < min n (2 * k + 1)) : Instance n k where
  graph := cyclicHardGraph n k
  corrupted := Finset.univ.filter fun x : Fin n ↦
    x.val < min n (2 * k + 1) ∧ topUncorruptedCount n k ≤ cyclicPos n k r x
  card_corrupted := by
    set m := min n (2 * k + 1)
    set t := topUncorruptedCount n k
    have htm : t + k = m := by
      simp only [t, m, topUncorruptedCount]
      omega
    trans (Finset.range k).card
    swap
    · exact Finset.card_range k
    symm
    refine Finset.card_bij
      (fun j _ ↦ (⟨(r.val + (t + j)) % m,
        lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (min_le_left _ _)⟩ : Fin n)) ?_ ?_ ?_
    · intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hlt_m : (r.val + (t + j)) % m < m := Nat.mod_lt _ (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_m, ?_⟩
      have hcp : cyclicPos n k r ⟨(r.val + (t + j)) % m,
          lt_of_lt_of_le hlt_m (min_le_left _ _)⟩ =
          ((r.val + (t + j)) % m + m - r.val) % m := by
        dsimp only [cyclicPos, m]
        exact ite_eq_left_iff.mpr fun h ↦ (h hlt_m).elim
      rw [hcp]
      have h1 : (r.val + (t + j)) % m + (m - r.val) =
          (r.val + (t + j)) % m + m - r.val := by omega
      rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : r.val + (t + j) + (m - r.val) = (t + j) + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro a ha b hb hab
      have hval : (r.val + (t + a)) % m = (r.val + (t + b)) % m := congrArg Fin.val hab
      have ha' : a < k := Finset.mem_range.mp ha
      have hb' : b < k := Finset.mem_range.mp hb
      have hmod : (t + a) % m = (t + b) % m := by
        have hsub1 : ((r.val + (t + a)) % m + m - r.val) % m = (t + a) % m := by
          have hlt : (r.val + (t + a)) % m < m := Nat.mod_lt _ (by omega)
          have h1 : (r.val + (t + a)) % m + (m - r.val) =
              (r.val + (t + a)) % m + m - r.val := by omega
          rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : r.val + (t + a) + (m - r.val) = (t + a) + m := by omega
          rw [h2, Nat.add_mod_right]
        have hsub2 : ((r.val + (t + b)) % m + m - r.val) % m = (t + b) % m := by
          have hlt : (r.val + (t + b)) % m < m := Nat.mod_lt _ (by omega)
          have h1 : (r.val + (t + b)) % m + (m - r.val) =
              (r.val + (t + b)) % m + m - r.val := by omega
          rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : r.val + (t + b) + (m - r.val) = (t + b) + m := by omega
          rw [h2, Nat.add_mod_right]
        rw [← hsub1, hval, hsub2]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · intro x hx
      obtain ⟨_, hxm, hpos⟩ := Finset.mem_filter.mp hx
      have hlt_m : (x.val + m - r.val) % m < m := Nat.mod_lt _ (by omega)
      have hpos' : t ≤ (x.val + m - r.val) % m := by
        simpa [cyclicPos, m, hxm] using hpos
      refine ⟨(x.val + m - r.val) % m - t, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      dsimp only
      have hadd : t + ((x.val + m - r.val) % m - t) = (x.val + m - r.val) % m := by omega
      rw [hadd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : r.val + (x.val + m - r.val) = x.val + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hxm]
  uncorrupted_trans := by
    set m := min n (2 * k + 1)
    set t := topUncorruptedCount n k
    have hgt_iff : ∀ u v : Fin n,
        (u.val < m → cyclicPos n k r u < t) →
        (v.val < m → cyclicPos n k r v < t) →
        ((cyclicHardGraph n k).gt u v ↔ cyclicPos n k r u < cyclicPos n k r v) := by
      intro u v hu hv
      have hpos_top_lt : ∀ a : Fin n, a.val < m → cyclicPos n k r a < m := by
        intro a ha
        simp only [cyclicPos, m, ha, ↓reduceIte]
        exact Nat.mod_lt _ (by omega)
      have hpos_bot : ∀ a : Fin n, ¬ a.val < m → cyclicPos n k r a = a.val := by
        intro a ha
        simp [cyclicPos, m, ha]
      by_cases hum : u.val < m <;> by_cases hvm : v.val < m
      · constructor
        · intro hgt
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
          · have huv : u = v := by
              have hmod : (u.val + m - r.val) % m = (v.val + m - r.val) % m := by
                simpa [cyclicPos, m, hum, hvm] using heq.symm
              have h1 : u.val = (r.val + (u.val + m - r.val) % m) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : r.val + (u.val + m - r.val) = u.val + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hum]
              have h2 : v.val = (r.val + (v.val + m - r.val) % m) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : r.val + (v.val + m - r.val) = v.val + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hvm]
              exact Fin.ext (by rw [h1, h2, hmod])
            subst huv
            exact (cyclicHardGraph n k).gt_irrefl u hgt
          · exact (cyclicHardGraph n k).gt_asymm hgt
              (cyclicPos_lt_top_gt hr hvm hum (hv hvm) (hu hum) hlt)
        · exact cyclicPos_lt_top_gt hr hum hvm (hu hum) (hv hvm)
      · have huv : u < v := by
          change u.val < v.val
          omega
        have hgt : (cyclicHardGraph n k).gt u v := by
          rw [CompGraph.gt_of_lt_iff _ huv]
          simp [cyclicHardGraph, m, hvm]
        have hpos : cyclicPos n k r u < cyclicPos n k r v := by
          rw [hpos_bot v hvm]
          exact lt_of_lt_of_le (hpos_top_lt u hum) (not_lt.mp hvm)
        exact ⟨fun _ ↦ hpos, fun _ ↦ hgt⟩
      · have hvu : v < u := by
          change v.val < u.val
          omega
        have hgt : (cyclicHardGraph n k).gt v u := by
          rw [CompGraph.gt_of_lt_iff _ hvu]
          simp [cyclicHardGraph, m, hum]
        have hpos : cyclicPos n k r v < cyclicPos n k r u := by
          rw [hpos_bot u hum]
          exact lt_of_lt_of_le (hpos_top_lt v hvm) (not_lt.mp hum)
        exact ⟨fun h ↦ ((cyclicHardGraph n k).gt_asymm h hgt).elim, fun h ↦ by omega⟩
      · rw [hpos_bot u hum, hpos_bot v hvm]
        by_cases huv : u < v
        · rw [CompGraph.gt_of_lt_iff _ huv]
          simp [cyclicHardGraph, m, hvm, show u.val < v.val from huv]
        · by_cases hvu : v < u
          · rw [CompGraph.gt_of_gt_iff _ hvu]
            simp [cyclicHardGraph, m, hum, show ¬ u.val < v.val by omega]
          · have heq : u = v := le_antisymm (not_lt.mp hvu) (not_lt.mp huv)
            subst heq
            simp [CompGraph.gt_irrefl]
    intro u hu v hv w hw huv hvw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hu hv hw
    rw [hgt_iff u v hu hv] at huv
    rw [hgt_iff v w hv hw] at hvw
    rw [hgt_iff u w hu hw]
    exact lt_trans huv hvw

theorem cyclicHardInstance_graph (n k : ℕ) (hkn : k < n) (r : Fin n)
    (hr : r.val < min n (2 * k + 1)) :
    (cyclicHardInstance n k hkn r hr).graph = cyclicHardGraph n k := by rfl

theorem cyclicHardInstance_max (n k : ℕ) (hkn : k < n) (r : Fin n)
    (hr : r.val < min n (2 * k + 1)) :
    (cyclicHardInstance n k hkn r hr).max hkn = r := by
  symm
  refine Instance.eq_max_of_gt_uncorrupted _ hkn ?_ ?_
  · simp only [cyclicHardInstance, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le]
    intro _
    have hpos : cyclicPos n k r r = 0 := by
      simp only [cyclicPos, hr, ↓reduceIte]
      have : r.val + min n (2 * k + 1) - r.val = min n (2 * k + 1) := by omega
      rw [this, Nat.mod_self]
    rw [hpos]
    exact topUncorruptedCount_pos hkn
  · intro u hu hur
    simp only [cyclicHardInstance, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_le] at hu
    set m := min n (2 * k + 1)
    by_cases hum : u.val < m
    · have hrpos : cyclicPos n k r r = 0 := by
        simp only [cyclicPos, m, hr, ↓reduceIte]
        have : r.val + m - r.val = m := by omega
        rw [this, Nat.mod_self]
      have hupos_eq : cyclicPos n k r u = (u.val + m - r.val) % m := by
        dsimp only [cyclicPos, m]
        exact ite_eq_left_iff.mpr fun h ↦ (h hum).elim
      have hupos_pos : 0 < cyclicPos n k r u := by
        rw [hupos_eq]
        by_contra h0
        have hmod0 : (u.val + m - r.val) % m = 0 := by omega
        have heq : u.val = r.val := by
          have h1 : (r.val + (u.val + m - r.val)) % m = u.val % m := by
            have : r.val + (u.val + m - r.val) = u.val + m := by omega
            rw [this, Nat.add_mod_right]
          rw [Nat.add_mod, hmod0, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr,
            Nat.mod_eq_of_lt hum] at h1
          exact h1.symm
        exact hur (Fin.ext heq)
      exact cyclicPos_lt_top_gt hr hr hum (by rw [hrpos]; exact topUncorruptedCount_pos hkn)
        (hu hum) (by rw [hrpos]; exact hupos_pos)
    · have hru : r < u := by
        change r.val < u.val
        omega
      rw [cyclicHardInstance_graph, CompGraph.gt_of_lt_iff _ hru]
      simp [cyclicHardGraph, m, hum]

/-- **Lemma 1** (`lem:setsizelb`, `main.tex:208-212`): for any `k < n`, there exists a
comparison graph `G` such that any function `f : CompGraph n → Finset (Fin n)` (and in
particular any deterministic comparison-query algorithm) guaranteed to include the uncorrupted
maximum on every valid `Instance n k` must output at least `min n (2 * k + 1)` elements on `G`. -/
theorem output_size_lower_bound_fn {n k : ℕ} (hkn : k < n) :
    ∃ G : CompGraph n, ∀ f : CompGraph n → Finset (Fin n),
      (∀ I : Instance n k, I.max hkn ∈ f I.graph) →
      min n (2 * k + 1) ≤ (f G).card := by
  refine ⟨cyclicHardGraph n k, fun f hf ↦ ?_⟩
  set m := min n (2 * k + 1)
  have hsub : (Finset.univ.filter fun r : Fin n ↦ r.val < m) ⊆ f (cyclicHardGraph n k) := by
    intro r hr
    have hrm : r.val < m := (Finset.mem_filter.mp hr).2
    have hmem := hf (cyclicHardInstance n k hkn r hrm)
    rw [cyclicHardInstance_graph, cyclicHardInstance_max] at hmem
    exact hmem
  have hcard : (Finset.univ.filter fun r : Fin n ↦ r.val < m).card = m := by
    have heq : (Finset.univ.filter fun r : Fin n ↦ r.val < m) =
        (Finset.range m).attach.map
          ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (min_le_left _ _)⟩,
           fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and]
      constructor
      · intro hrm
        exact ⟨⟨r.val, Finset.mem_range.mpr hrm⟩, Fin.ext rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩
        exact Finset.mem_range.mp hv
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **Lemma 1** (`lem:setsizelb`, `main.tex:208-212`) specialized to deterministic decision-tree
algorithms `DetAlg n`. -/
theorem output_size_lower_bound {n k : ℕ} (hkn : k < n) :
    ∃ G : CompGraph n, ∀ t : DetAlg n, t.Correct k hkn →
      min n (2 * k + 1) ≤ (t.eval G).card := by
  obtain ⟨G, hG⟩ := output_size_lower_bound_fn hkn
  exact ⟨G, fun t ht ↦ hG t.eval ht⟩

/-- **Lemma 2** (`lem:setsizeub`, `main.tex:227-229`): for any valid `Instance n k` (`k < n`),
any set `S` of `min n (2 * k + 1)` elements with the smallest global ranks `r_i` (with
arbitrary tie-breaking) contains the uncorrupted maximum. -/
theorem topMinRanks_mem_max {n k : ℕ} (hkn : k < n) (I : Instance n k) (S : Finset (Fin n))
    (hcard : S.card = min n (2 * k + 1))
    (hmin : ∀ a ∈ S, ∀ b ∉ S, I.graph.rank a ≤ I.graph.rank b) :
    I.max hkn ∈ S := by
  by_contra hnot
  have hsub : insert (I.max hkn) S ⊆ Finset.univ.filter fun u ↦ I.graph.rank u ≤ k := by
    intro u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ u, ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact I.rank_max_le hkn
    · exact le_trans (hmin u huS (I.max hkn) hnot) (I.rank_max_le hkn)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, hcard] at hle
  have hub := I.card_filter_rank_le_le
  omega

/-- Deterministic selection of the `s` elements of `Fin n` with smallest global rank `r_i`
(breaking ties by index). -/
def topMinRanksFinset {n : ℕ} (G : CompGraph n) (s : ℕ) : Finset (Fin n) :=
  (((List.finRange n).mergeSort
    (fun a b ↦ decide (G.rank a ≤ G.rank b))).take s).toFinset

theorem card_topMinRanksFinset {n : ℕ} (G : CompGraph n) {s : ℕ} (hs : s ≤ n) :
    (topMinRanksFinset G s).card = s := by
  set L := (List.finRange n).mergeSort (fun a b ↦ decide (G.rank a ≤ G.rank b))
  have hperm : L.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnodup_take : (L.take s).Nodup := hnodup.take
  rw [topMinRanksFinset, List.toFinset_card_of_nodup hnodup_take, List.length_take, hlen]
  exact min_eq_left hs

theorem topMinRanksFinset_le_of_notMem {n : ℕ} (G : CompGraph n) (s : ℕ)
    {a b : Fin n} (ha : a ∈ topMinRanksFinset G s) (hb : b ∉ topMinRanksFinset G s) :
    G.rank a ≤ G.rank b := by
  set cmp : Fin n → Fin n → Bool := fun x y ↦ decide (G.rank x ≤ G.rank y)
  set L := (List.finRange n).mergeSort cmp
  have htrans : ∀ x y z : Fin n, cmp x y = true → cmp y z = true → cmp x z = true := by
    intro x y z hxy hyz
    simp only [cmp, decide_eq_true_eq] at hxy hyz ⊢
    exact le_trans hxy hyz
  have htotal : ∀ x y : Fin n, (cmp x y || cmp y x) = true := by
    intro x y
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw : L.Pairwise (fun x y ↦ cmp x y = true) :=
    List.pairwise_mergeSort htrans htotal (List.finRange n)
  have hperm : L.Perm (List.finRange n) := List.mergeSort_perm _ _
  have ha_take : a ∈ L.take s := List.mem_toFinset.mp ha
  have hb_not_take : b ∉ L.take s := fun h ↦ hb (List.mem_toFinset.mpr h)
  have hb_mem : b ∈ L := hperm.mem_iff.mpr (List.mem_finRange b)
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem ha_take
  rw [List.length_take] at hia_lt
  have hia_L : ia < L.length := lt_of_lt_of_le hia_lt (min_le_right _ _)
  have hia_s : ia < s := lt_of_lt_of_le hia_lt (min_le_left _ _)
  rw [List.getElem_take] at hia_eq
  obtain ⟨ib, hib_L, hib_eq⟩ := List.getElem_of_mem hb_mem
  have hib_ge : s ≤ ib := by
    by_contra hlt
    push Not at hlt
    apply hb_not_take
    rw [← hib_eq]
    have hlt_take : ib < (L.take s).length := by
      rw [List.length_take]
      exact lt_min hlt hib_L
    have heq : (L.take s)[ib] = L[ib] := List.getElem_take
    rw [← heq]
    exact List.getElem_mem hlt_take
  have hlt_idx : ia < ib := lt_of_lt_of_le hia_s hib_ge
  have hrel := List.pairwise_iff_getElem.mp hpw ia ib hia_L hib_L hlt_idx
  rw [hia_eq, hib_eq] at hrel
  simpa [cmp] using hrel

/-- Explicit deterministic algorithm realizing Lemma 2 (`lem:setsizeub`): queries all
pairwise comparisons and outputs `min n (2 * k + 1)` elements of smallest global rank. -/
noncomputable def rankSelectAlg (n k : ℕ) : DetAlg n :=
  DecisionTree.queryAll
    (fun G ↦ topMinRanksFinset G (min n (2 * k + 1)))
    (Finset.univ : Finset (Pair n)).toList
    (fun _ ↦ false)

theorem rankSelectAlg_eval (n k : ℕ) (G : CompGraph n) :
    (rankSelectAlg n k).eval G = topMinRanksFinset G (min n (2 * k + 1)) := by
  rw [rankSelectAlg, DecisionTree.eval_queryAll]
  congr 1
  funext p
  simp

theorem rankSelectAlg_outputsSize (n k : ℕ) :
    (rankSelectAlg n k).OutputsSize (min n (2 * k + 1)) := by
  intro G
  rw [rankSelectAlg_eval]
  exact card_topMinRanksFinset G (min_le_left _ _)

theorem rankSelectAlg_correct {n k : ℕ} (hkn : k < n) :
    (rankSelectAlg n k).Correct k hkn := by
  intro I
  rw [rankSelectAlg_eval]
  exact topMinRanks_mem_max hkn I _
    (card_topMinRanksFinset I.graph (min_le_left _ _))
    (fun a ha b hb ↦ topMinRanksFinset_le_of_notMem I.graph _ ha hb)

/-- Concrete non-vacuity witness for Lemma 1 and Lemma 2 on `(n = 6, k = 2)`. -/
theorem setSize_nonvacuity_witness :
    ∃ (I : Instance 6 2) (hkn : 2 < 6),
      I.max hkn ∈ (rankSelectAlg 6 2).eval I.graph ∧
      ((rankSelectAlg 6 2).eval I.graph).card = 5 := by
  refine ⟨cyclicHardInstance 6 2 (by omega) ⟨0, by omega⟩ (by decide), by omega, ?_, ?_⟩
  · exact rankSelectAlg_correct (n := 6) (k := 2) (by omega) _
  · exact rankSelectAlg_outputsSize 6 2 _

end Papers.arxiv_2409_06014

end
