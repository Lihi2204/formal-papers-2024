module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2411_12659.Supersaturation

import Papers.arxiv_2411_12659.InducedPaths

/-!
# Bipartite Subpath Truncation and Induced Cycle Gluing

This module formalizes the combinatorial path-truncation and cycle-gluing steps in Section 5.3 of
Ding, Gao, Liu, Luan, and Sun, *"Induced even cycles in locally sparse graphs"*
(`arXiv:2411.12659v1`), in Lean with standard axioms:

1. **Bipartite parity subpath truncation**: in a graph `H'` on `α ⊕ β` with no edges inside `α` or
   inside `β`, every `Γ`-induced `(2 * k + 2)`-edge path in `H'` (`pathGraph (2 * k + 3)`) contains
   a contiguous `Γ`-induced `(2 * k)`-edge subpath in `H'` (`pathGraph (2 * k + 1)`) whose two
   endpoints both lie in the `β`-part
   (`Papers.arxiv_2411_12659.exists_hostInduced_even_subpath_inr`).
2. **Internal vertex disjointness from non-adjacency**: for `3 ≤ s`, if two induced `s`-paths in
   `G` have no `G`-edge connecting their internal vertex sets, then their internal vertex sets are
   disjoint (`Papers.arxiv_2411_12659.internal_ne_of_no_adj`), since each internal vertex has an
   adjacent internal neighbor along its own path.
3. **Gluing two induced `s`-paths and a bridge path into an induced `2 * ℓ`-cycle**: for
   `3 ≤ s ≤ ℓ` (including the degenerate length-zero bridge case `s = ℓ`), two induced `s`-paths
   from a common start vertex `x` to the two endpoints of an induced `(2 * (ℓ - s))`-path `p` that
   avoid chords and cross-edges assemble into an induced `2 * ℓ`-cycle
   (`Papers.arxiv_2411_12659.gluedCycleEmbedding`,
   `Papers.arxiv_2411_12659.hasInducedCycle_of_glued_paths`,
   `Papers.arxiv_2411_12659.mem_inducedCycleFinsets_of_glued_paths`).

## Main declarations

* `Papers.arxiv_2411_12659.exists_hostInduced_even_subpath_inr`
* `Papers.arxiv_2411_12659.internal_ne_of_no_adj`
* `Papers.arxiv_2411_12659.gluedCycleEmbedding`,
  `Papers.arxiv_2411_12659.map_gluedCycleEmbedding`,
  `Papers.arxiv_2411_12659.hasInducedCycle_of_glued_paths`,
  `Papers.arxiv_2411_12659.mem_inducedCycleFinsets_of_glued_paths`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 5.3):
* Section 5.3, bipartite subpath parity truncation (line 524):
  `Papers.arxiv_2411_12659.exists_hostInduced_even_subpath_inr`
*  (lines 586–602, internal disjointness on line 593 and cycle assembly on
  lines 586–594): `Papers.arxiv_2411_12659.internal_ne_of_no_adj`,
  `Papers.arxiv_2411_12659.gluedCycleEmbedding`,
  `Papers.arxiv_2411_12659.map_gluedCycleEmbedding`,
  `Papers.arxiv_2411_12659.hasInducedCycle_of_glued_paths`,
  `Papers.arxiv_2411_12659.mem_inducedCycleFinsets_of_glued_paths`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

/-! ### 1. Bipartite Parity Subpath Truncation -/

section BipartiteSubpath

private lemma isRight_eq_not_of_bipartite_adj {α β : Type*} {H' : SimpleGraph (α ⊕ β)}
    (hA : ∀ a₁ a₂ : α, ¬ H'.Adj (Sum.inl a₁) (Sum.inl a₂))
    (hB : ∀ b₁ b₂ : β, ¬ H'.Adj (Sum.inr b₁) (Sum.inr b₂))
    {u v : α ⊕ β} (hadj : H'.Adj u v) :
    Sum.isRight v = !Sum.isRight u := by
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · exact False.elim (hA a₁ a₂ hadj)
  · rfl
  · rfl
  · exact False.elim (hB b₁ b₂ hadj)

/-- If `H'` on `α ⊕ β` has no edges within `Sum.inl` or within `Sum.inr`, then every `Γ`-induced
copy of `pathGraph (2 * k + 3)` in `H'` contains a contiguous `Γ`-induced copy of
`pathGraph (2 * k + 1)` in `H'` whose first and last vertices both lie in `Sum.inr`. -/
theorem exists_hostInduced_even_subpath_inr {α β : Type*} {H' Γ : SimpleGraph (α ⊕ β)}
    (hA : ∀ a₁ a₂ : α, ¬ H'.Adj (Sum.inl a₁) (Sum.inl a₂))
    (hB : ∀ b₁ b₂ : β, ¬ H'.Adj (Sum.inr b₁) (Sum.inr b₂))
    (k : ℕ) (hcopy : HasHostInducedCopy (pathGraph (2 * k + 3)) H' Γ) :
    ∃ (z : pathGraph (2 * k + 1) ↪g Γ) (b₀ b_last : β),
      (∀ ⦃i j : Fin (2 * k + 1)⦄, (pathGraph (2 * k + 1)).Adj i j → H'.Adj (z i) (z j)) ∧
      z ⟨0, by omega⟩ = Sum.inr b₀ ∧
      z ⟨2 * k, by omega⟩ = Sum.inr b_last := by
  obtain ⟨q, hqH'⟩ := hasHostInducedCopy_iff.mp hcopy
  have hparity : ∀ (t : ℕ) (ht : t < 2 * k + 3),
      Sum.isRight (q ⟨t, ht⟩) =
        if t % 2 = 0 then Sum.isRight (q 0) else !Sum.isRight (q 0) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hadj_path : (pathGraph (2 * k + 3)).Adj ⟨t, by omega⟩ ⟨t + 1, ht⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      have hstep := isRight_eq_not_of_bipartite_adj hA hB (hqH' hadj_path)
      rw [hstep, ih (by omega)]
      by_cases heven : t % 2 = 0
      · have hodd : (t + 1) % 2 ≠ 0 := by omega
        simp [heven, hodd]
      · have heven' : (t + 1) % 2 = 0 := by omega
        simp [heven, heven']
  rcases hq0 : q 0 with a₀ | b₀
  · have h1_right : Sum.isRight (q ⟨1, by omega⟩) = true := by
      have h := hparity 1 (by omega)
      rw [hq0] at h
      simpa using h
    have hlast_right : Sum.isRight (q ⟨2 * k + 1, by omega⟩) = true := by
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      have h := hparity (2 * k + 1) (by omega)
      rw [hq0] at h
      simpa [hodd] using h
    rcases hq1 : q ⟨1, by omega⟩ with a₁ | b₁
    · rw [hq1] at h1_right; cases h1_right
    · rcases hql : q ⟨2 * k + 1, by omega⟩ with a_last | b_last
      · rw [hql] at hlast_right; cases hlast_right
      · let sub := pathSubintervalEmbedding (a := 1) (k := 2 * k) (s := 2 * k + 2) (by omega)
        refine ⟨q.comp sub, b₁, b_last, fun {i j} hadj ↦ hqH' (sub.map_rel_iff.mpr hadj), ?_, ?_⟩
        · change q (sub ⟨0, by omega⟩) = Sum.inr b₁
          rw [pathSubintervalEmbedding_apply]
          exact hq1
        · change q (sub ⟨2 * k, by omega⟩) = Sum.inr b_last
          rw [pathSubintervalEmbedding_apply]
          exact (congrArg q (Fin.ext (by dsimp; omega))).trans hql
  · have hlast_right : Sum.isRight (q ⟨2 * k, by omega⟩) = true := by
      have heven : (2 * k) % 2 = 0 := by omega
      have h := hparity (2 * k) (by omega)
      rw [hq0] at h
      simpa [heven] using h
    rcases hql : q ⟨2 * k, by omega⟩ with a_last | b_last
    · rw [hql] at hlast_right; cases hlast_right
    · let sub := pathSubintervalEmbedding (a := 0) (k := 2 * k) (s := 2 * k + 2) (by omega)
      refine ⟨q.comp sub, b₀, b_last, fun {i j} hadj ↦ hqH' (sub.map_rel_iff.mpr hadj), ?_, ?_⟩
      · change q (sub ⟨0, by omega⟩) = Sum.inr b₀
        rw [pathSubintervalEmbedding_apply]
        exact hq0
      · change q (sub ⟨2 * k, by omega⟩) = Sum.inr b_last
        rw [pathSubintervalEmbedding_apply]
        exact (congrArg q (Fin.ext (by dsimp; omega))).trans hql

end BipartiteSubpath

/-! ### 2. Internal Vertex Disjointness from Non-Adjacency -/

section InternalDisjointness

/-- For `3 ≤ s`, if two induced `s`-paths `f₁, f₂ : pathGraph (s + 1) ↪g G` have no edge of `G`
joining an internal vertex of `f₁` to an internal vertex of `f₂`, then their internal vertices are
pairwise distinct. -/
theorem internal_ne_of_no_adj {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 3 ≤ s)
    (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hno_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {i j : Fin (s + 1)} (hi0 : 0 < i.1) (his : i.1 < s) (hj0 : 0 < j.1) (hjs : j.1 < s) :
    f₁ i ≠ f₂ j := by
  intro heq
  by_cases hi1 : i.1 = 1
  · let i' : Fin (s + 1) := ⟨2, by omega⟩
    have hadj : (pathGraph (s + 1)).Adj i' i :=
      pathGraph_adj.mpr (Or.inr (by dsimp [i']; omega))
    have hadjG : G.Adj (f₁ i') (f₂ j) := heq ▸ f₁.map_rel_iff.mpr hadj
    exact hno_adj i' j (by dsimp [i']; omega) (by dsimp [i']; omega) hj0 hjs hadjG
  · let i' : Fin (s + 1) := ⟨i.1 - 1, by omega⟩
    have hadj : (pathGraph (s + 1)).Adj i' i :=
      pathGraph_adj.mpr (Or.inl (by dsimp [i']; omega))
    have hadjG : G.Adj (f₁ i') (f₂ j) := heq ▸ f₁.map_rel_iff.mpr hadj
    exact hno_adj i' j (by dsimp [i']; omega) (by dsimp [i']; omega) hj0 hjs hadjG

end InternalDisjointness

/-! ### 3. Gluing Two Induced `s`-Paths and a Bridge Path into an Induced `2 * ℓ`-Cycle -/

section CycleGluing

private lemma cycleGraph_adj_iff_of_le {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : u.1 ≤ v.1) :
    (cycleGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ (u.1 = 0 ∧ v.1 + 1 = n) := by
  have huv_fin : u ≤ v := huv
  rcases eq_or_lt_of_le huv with heq | hlt
  · have hsame : u = v := Fin.ext heq
    subst hsame
    exact iff_of_false ((cycleGraph n).loopless.irrefl u) (by omega)
  · rw [cycleGraph_adj']
    have hlt_fin : u < v := hlt
    rw [Fin.coe_sub_iff_lt.mpr hlt_fin, Fin.sub_val_of_le huv_fin]
    have hv_lt := v.2
    omega

private def gluedCycleFun {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ} (hsℓ : s ≤ ℓ)
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (r : Fin (2 * ℓ)) : V :=
  if hr₁ : r.1 < s then
    f₁ ⟨r.1, by omega⟩
  else if hr₂ : r.1 ≤ 2 * ℓ - s then
    p ⟨r.1 - s, by omega⟩
  else
    f₂ ⟨2 * ℓ - r.1, by omega⟩

private lemma gluedCycleFun_of_le_left {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ} (hsℓ : s ≤ ℓ)
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩) {r : Fin (2 * ℓ)} (hr : r.1 ≤ s) :
    gluedCycleFun hsℓ p f₁ f₂ r = f₁ ⟨r.1, by omega⟩ := by
  dsimp only [gluedCycleFun]
  rcases eq_or_lt_of_le hr with heq | hlt
  · have hnot1 : ¬ r.1 < s := by omega
    have hle2 : r.1 ≤ 2 * ℓ - s := by omega
    simp only [hnot1, hle2, ↓reduceDIte]
    have h0 : (⟨r.1 - s, by omega⟩ : Fin (2 * (ℓ - s) + 1)) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hs' : (⟨r.1, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ := Fin.ext heq
    rw [h0, hs', hf₁s]
  · simp only [hlt, ↓reduceDIte]

private lemma gluedCycleFun_of_le_of_le {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ} (hsℓ : s ≤ ℓ)
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    {r : Fin (2 * ℓ)} (hrs : s ≤ r.1) (hr2 : r.1 ≤ 2 * ℓ - s) :
    gluedCycleFun hsℓ p f₁ f₂ r = p ⟨r.1 - s, by omega⟩ := by
  dsimp only [gluedCycleFun]
  have hnot1 : ¬ r.1 < s := by omega
  simp only [hnot1, hr2, ↓reduceDIte]

private lemma gluedCycleFun_of_ge_right {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ} (hsℓ : s ≤ ℓ)
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    {r : Fin (2 * ℓ)} (hr : 2 * ℓ - s ≤ r.1) :
    gluedCycleFun hsℓ p f₁ f₂ r = f₂ ⟨2 * ℓ - r.1, by omega⟩ := by
  dsimp only [gluedCycleFun]
  have hnot1 : ¬ r.1 < s := by omega
  simp only [hnot1, ↓reduceDIte]
  rcases eq_or_lt_of_le hr with heq | hgt
  · have hle2 : r.1 ≤ 2 * ℓ - s := by omega
    simp only [hle2, ↓reduceDIte]
    have hp_end : (⟨r.1 - s, by omega⟩ : Fin (2 * (ℓ - s) + 1)) = ⟨2 * (ℓ - s), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hf₂_end : (⟨2 * ℓ - r.1, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hp_end, hf₂_end, hf₂s]
  · have hnot2 : ¬ r.1 ≤ 2 * ℓ - s := by omega
    simp only [hnot2, ↓reduceDIte]

private lemma gluedCycleFun_eq_imp_of_le {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {u v : Fin (2 * ℓ)} (huv : u.1 ≤ v.1)
    (heq : gluedCycleFun hsℓ p f₁ f₂ u = gluedCycleFun hsℓ p f₁ f₂ v) :
    u = v := by
  by_cases hv_le_s : v.1 ≤ s
  · rw [gluedCycleFun_of_le_left hsℓ p f₁ f₂ hf₁s (huv.trans hv_le_s),
      gluedCycleFun_of_le_left hsℓ p f₁ f₂ hf₁s hv_le_s] at heq
    exact Fin.ext (Fin.mk.inj (f₁.injective heq))
  · by_cases hu_ge_right : 2 * ℓ - s ≤ u.1
    · rw [gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s hu_ge_right,
        gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s (hu_ge_right.trans huv)] at heq
      have hsub := Fin.mk.inj (f₂.injective heq)
      exact Fin.ext (by omega)
    · by_cases hmid : s ≤ u.1 ∧ v.1 ≤ 2 * ℓ - s
      · rw [gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ hmid.1 (huv.trans hmid.2),
          gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ (hmid.1.trans huv) hmid.2] at heq
        have hsub := Fin.mk.inj (p.injective heq)
        exact Fin.ext (by omega)
      · exfalso
        by_cases hu_lt_s : u.1 < s
        · rw [gluedCycleFun_of_le_left hsℓ p f₁ f₂ hf₁s hu_lt_s.le] at heq
          by_cases hv_le_right : v.1 ≤ 2 * ℓ - s
          · rw [gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ (by omega) hv_le_right] at heq
            rcases Nat.eq_zero_or_pos u.1 with hu0 | hu_pos
            · have hu_eq : (⟨u.1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext hu0
              rw [hu_eq, hf₁0] at heq
              exact (hx_p ⟨v.1 - s, by omega⟩).1 heq.symm
            · exact (hf₁_p ⟨u.1, by omega⟩ hu_pos hu_lt_s ⟨v.1 - s, by omega⟩
                (by dsimp; omega)).1 heq
          · rw [gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s (by omega)] at heq
            rcases Nat.eq_zero_or_pos u.1 with hu0 | hu_pos
            · have hu_eq : (⟨u.1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext hu0
              rw [hu_eq, hf₁0, ← hf₂0] at heq
              have hinj := Fin.mk.inj (f₂.injective heq)
              omega
            · exact internal_ne_of_no_adj hs f₁ f₂ hno_int_adj hu_pos hu_lt_s
                (by dsimp; omega) (by dsimp; omega) heq
        · have hu_mid : s ≤ u.1 ∧ u.1 < 2 * ℓ - s := ⟨by omega, by omega⟩
          have hv_gt : 2 * ℓ - s < v.1 := by omega
          rw [gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ hu_mid.1 hu_mid.2.le,
            gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s hv_gt.le] at heq
          exact (hf₂_p ⟨2 * ℓ - v.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            ⟨u.1 - s, by omega⟩ (by dsimp; omega)).1 heq.symm

private lemma gluedCycleFun_adj_iff_of_le {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {u v : Fin (2 * ℓ)} (huv : u.1 ≤ v.1) :
    G.Adj (gluedCycleFun hsℓ p f₁ f₂ u) (gluedCycleFun hsℓ p f₁ f₂ v) ↔
      (cycleGraph (2 * ℓ)).Adj u v := by
  rw [cycleGraph_adj_iff_of_le (by omega) huv]
  by_cases hv_le_s : v.1 ≤ s
  · rw [gluedCycleFun_of_le_left hsℓ p f₁ f₂ hf₁s (huv.trans hv_le_s),
      gluedCycleFun_of_le_left hsℓ p f₁ f₂ hf₁s hv_le_s, f₁.map_rel_iff, pathGraph_adj]
    dsimp only
    omega
  · by_cases hu_ge_right : 2 * ℓ - s ≤ u.1
    · rw [gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s hu_ge_right,
        gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s (hu_ge_right.trans huv),
        f₂.map_rel_iff, pathGraph_adj]
      dsimp only
      omega
    · by_cases hmid : s ≤ u.1 ∧ v.1 ≤ 2 * ℓ - s
      · rw [gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ hmid.1 (huv.trans hmid.2),
          gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ (hmid.1.trans huv) hmid.2,
          p.map_rel_iff, pathGraph_adj]
        dsimp only
        omega
      · by_cases hu_lt_s : u.1 < s
        · rw [gluedCycleFun_of_le_left hsℓ p f₁ f₂ hf₁s hu_lt_s.le]
          by_cases hv_le_right : v.1 ≤ 2 * ℓ - s
          · rw [gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ (by omega) hv_le_right]
            have hrhs : ¬ (u.1 + 1 = v.1 ∨ u.1 = 0 ∧ v.1 + 1 = 2 * ℓ) := by omega
            suffices hnad : ¬ G.Adj (f₁ ⟨u.1, by omega⟩) (p ⟨v.1 - s, by omega⟩) by
              exact iff_of_false hnad hrhs
            rcases Nat.eq_zero_or_pos u.1 with hu0 | hu_pos
            · have hu_eq : (⟨u.1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext hu0
              rw [hu_eq, hf₁0]
              exact (hx_p ⟨v.1 - s, by omega⟩).2
            · exact (hf₁_p ⟨u.1, by omega⟩ hu_pos hu_lt_s ⟨v.1 - s, by omega⟩
                (by dsimp; omega)).2
          · rw [gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s (by omega)]
            rcases Nat.eq_zero_or_pos u.1 with hu0 | hu_pos
            · have hu_eq : (⟨u.1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext hu0
              rw [hu_eq, hf₁0, ← hf₂0, f₂.map_rel_iff, pathGraph_adj]
              dsimp only
              omega
            · have hrhs : ¬ (u.1 + 1 = v.1 ∨ u.1 = 0 ∧ v.1 + 1 = 2 * ℓ) := by omega
              exact iff_of_false
                (hno_int_adj ⟨u.1, by omega⟩ ⟨2 * ℓ - v.1, by omega⟩ hu_pos hu_lt_s
                  (by dsimp; omega) (by dsimp; omega))
                hrhs
        · have hu_mid : s ≤ u.1 ∧ u.1 < 2 * ℓ - s := ⟨by omega, by omega⟩
          have hv_gt : 2 * ℓ - s < v.1 := by omega
          rw [gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ hu_mid.1 hu_mid.2.le,
            gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s hv_gt.le, G.adj_comm]
          have hrhs : ¬ (u.1 + 1 = v.1 ∨ u.1 = 0 ∧ v.1 + 1 = 2 * ℓ) := by omega
          exact iff_of_false
            ((hf₂_p ⟨2 * ℓ - v.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              ⟨u.1 - s, by omega⟩ (by dsimp; omega)).2)
            hrhs

/-- Explicit induced cycle embedding `cycleGraph (2 * ℓ) ↪g G` (`3 ≤ s ≤ ℓ`) obtained by gluing
an induced `s`-path `f₁` from `x` to `p 0`, an induced `(2 * (ℓ - s))`-path `p` from `p 0` to
`p (2 * (ℓ - s))`, and the reversal of an induced `s`-path `f₂` from `x` to `p (2 * (ℓ - s))`,
provided `x` avoids and has no edges to `p`, the internal vertices of `f₁` (resp. `f₂`) avoid and
have no edges to `p \ {p 0}` (resp. `p \ {p (2 * (ℓ - s))}`), and no edge of `G` joins an internal
vertex of `f₁` to an internal vertex of `f₂`. -/
def gluedCycleEmbedding {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ} (hs : 3 ≤ s) (hsℓ : s ≤ ℓ)
    {x : V} (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j)) :
    cycleGraph (2 * ℓ) ↪g G where
  toFun := gluedCycleFun hsℓ p f₁ f₂
  inj' u v heq := by
    rcases le_total u.1 v.1 with huv | hvu
    · exact gluedCycleFun_eq_imp_of_le hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p
        hno_int_adj huv heq
    · exact (gluedCycleFun_eq_imp_of_le hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p
        hno_int_adj hvu heq.symm).symm
  map_rel_iff' {u v} := by
    rcases le_total u.1 v.1 with huv | hvu
    · exact gluedCycleFun_adj_iff_of_le hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p
        hno_int_adj huv
    · rw [G.adj_comm, (cycleGraph (2 * ℓ)).adj_comm]
      exact gluedCycleFun_adj_iff_of_le hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p
        hno_int_adj hvu

/-- Pointwise evaluation formula for `Papers.arxiv_2411_12659.gluedCycleEmbedding`. -/
theorem gluedCycleEmbedding_apply {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    (r : Fin (2 * ℓ)) :
    gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj r =
      if hr₁ : r.1 < s then
        f₁ ⟨r.1, by omega⟩
      else if hr₂ : r.1 ≤ 2 * ℓ - s then
        p ⟨r.1 - s, by omega⟩
      else
        f₂ ⟨2 * ℓ - r.1, by omega⟩ :=
  (rfl)

/-- Evaluation of `Papers.arxiv_2411_12659.gluedCycleEmbedding` on the strict prefix `r.1 < s`. -/
theorem gluedCycleEmbedding_apply_of_lt {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {r : Fin (2 * ℓ)} (hr : r.1 < s) :
    gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj r =
      f₁ ⟨r.1, by omega⟩ := by
  rw [gluedCycleEmbedding_apply]
  simp only [hr, ↓reduceDIte]

/-- Evaluation of `Papers.arxiv_2411_12659.gluedCycleEmbedding` on the closed prefix `r.1 ≤ s`. -/
theorem gluedCycleEmbedding_apply_of_le_left {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {r : Fin (2 * ℓ)} (hr : r.1 ≤ s) :
    gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj r =
      f₁ ⟨r.1, by omega⟩ :=
  gluedCycleFun_of_le_left hsℓ p f₁ f₂ hf₁s hr

/-- Evaluation of `Papers.arxiv_2411_12659.gluedCycleEmbedding` on the bridge interval
`s ≤ r.1 ≤ 2 * ℓ - s`. -/
theorem gluedCycleEmbedding_apply_of_le_of_le {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {r : Fin (2 * ℓ)} (hrs : s ≤ r.1) (hr2 : r.1 ≤ 2 * ℓ - s) :
    gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj r =
      p ⟨r.1 - s, by omega⟩ :=
  gluedCycleFun_of_le_of_le hsℓ p f₁ f₂ hrs hr2

/-- Evaluation of `Papers.arxiv_2411_12659.gluedCycleEmbedding` on the strict suffix
`2 * ℓ - s < r.1`. -/
theorem gluedCycleEmbedding_apply_of_gt {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {r : Fin (2 * ℓ)} (hr : 2 * ℓ - s < r.1) :
    gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj r =
      f₂ ⟨2 * ℓ - r.1, by omega⟩ := by
  have hnot1 : ¬ r.1 < s := by omega
  have hnot2 : ¬ r.1 ≤ 2 * ℓ - s := by omega
  rw [gluedCycleEmbedding_apply]
  simp only [hnot1, hnot2, ↓reduceDIte]

/-- Evaluation of `Papers.arxiv_2411_12659.gluedCycleEmbedding` on the closed suffix
`2 * ℓ - s ≤ r.1`. -/
theorem gluedCycleEmbedding_apply_of_ge_right {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j))
    {r : Fin (2 * ℓ)} (hr : 2 * ℓ - s ≤ r.1) :
    gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj r =
      f₂ ⟨2 * ℓ - r.1, by omega⟩ :=
  gluedCycleFun_of_ge_right hsℓ p f₁ f₂ hf₂s hr

/-- The vertex finset of `gluedCycleEmbedding` equals the union of the vertex finsets of `f₁`,
`f₂`, and `p`. -/
@[simp, grind =]
theorem map_gluedCycleEmbedding {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j)) :
    Finset.univ.map
        (gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p
          hno_int_adj).toEmbedding =
      Finset.univ.map f₁.toEmbedding ∪ Finset.univ.map f₂.toEmbedding ∪
        Finset.univ.map p.toEmbedding := by
  let g := gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj
  ext v
  simp only [mem_union, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr₁ : r.1 < s
    · left; left
      exact ⟨⟨r.1, by omega⟩, (gluedCycleEmbedding_apply_of_lt hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0
        hf₂s hx_p hf₁_p hf₂_p hno_int_adj hr₁).symm⟩
    · by_cases hr₂ : r.1 ≤ 2 * ℓ - s
      · right
        exact ⟨⟨r.1 - s, by omega⟩, (gluedCycleEmbedding_apply_of_le_of_le hs hsℓ p f₁ f₂ hf₁0
          hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj (by omega) hr₂).symm⟩
      · left; right
        exact ⟨⟨2 * ℓ - r.1, by omega⟩, (gluedCycleEmbedding_apply_of_gt hs hsℓ p f₁ f₂ hf₁0 hf₁s
          hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj (by omega)).symm⟩
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩)
    · refine ⟨⟨i.1, by omega⟩, ?_⟩
      exact gluedCycleEmbedding_apply_of_le_left hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p
        hf₂_p hno_int_adj (by dsimp; omega)
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [gluedCycleEmbedding_apply_of_lt hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p
          hf₂_p hno_int_adj (by dsimp; omega), hf₁0, ← hf₂0, ← hj_eq]
      · refine ⟨⟨2 * ℓ - j.1, by omega⟩, ?_⟩
        rw [gluedCycleEmbedding_apply_of_ge_right hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p
          hf₂_p hno_int_adj (by dsimp; omega)]
        exact congrArg f₂ (Fin.ext (by dsimp; omega))
    · refine ⟨⟨s + k.1, by omega⟩, ?_⟩
      rw [gluedCycleEmbedding_apply_of_le_of_le hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p
        hf₂_p hno_int_adj (by dsimp; omega) (by dsimp; omega)]
      exact congrArg p (Fin.ext (by dsimp; omega))

/-- Gluing two induced `s`-paths `f₁, f₂` (`3 ≤ s ≤ ℓ`) from a common start vertex `x` to the
endpoints of an induced `(2 * (ℓ - s))`-path `p` without forbidden cross-edges yields an induced
`2 * ℓ`-cycle in `G`. -/
theorem hasInducedCycle_of_glued_paths {V : Type*} {G : SimpleGraph V} {s ℓ : ℕ}
    (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j)) :
    G.HasInducedCycle (2 * ℓ) :=
  (G.hasInducedCycle_iff (2 * ℓ)).mpr
    ⟨gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj⟩

/-- On a finite graph `G`, the union of the vertex sets of two induced `s`-paths `f₁, f₂`
(`3 ≤ s ≤ ℓ`) from `x` to the endpoints of an induced `(2 * (ℓ - s))`-path `p` with no forbidden
cross-edges belongs to `inducedCycleFinsets G (2 * ℓ)`. -/
theorem mem_inducedCycleFinsets_of_glued_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s ℓ : ℕ} (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    (p : pathGraph (2 * (ℓ - s) + 1) ↪g G) (f₁ f₂ : pathGraph (s + 1) ↪g G)
    (hf₁0 : f₁ ⟨0, by omega⟩ = x) (hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩)
    (hf₂0 : f₂ ⟨0, by omega⟩ = x) (hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩)
    (hx_p : ∀ k : Fin (2 * (ℓ - s) + 1), p k ≠ x ∧ ¬ G.Adj x (p k))
    (hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k))
    (hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k))
    (hno_int_adj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s →
      ¬ G.Adj (f₁ i) (f₂ j)) :
    Finset.univ.map f₁.toEmbedding ∪ Finset.univ.map f₂.toEmbedding ∪
        Finset.univ.map p.toEmbedding ∈
      inducedCycleFinsets G (2 * ℓ) := by
  let g := gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj
  rw [← map_gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj,
    mem_inducedCycleFinsets]
  let S : Finset V := Finset.univ.map g.toEmbedding
  have hcard : #S = 2 * ℓ := by simp [S]
  let iso : cycleGraph (2 * ℓ) ≃g G.induce (S : Set V) :=
    { toEquiv := Equiv.ofBijective
        (fun r ↦ ⟨g r, mem_map_of_mem g.toEmbedding (mem_univ r)⟩)
        ⟨fun _ _ h ↦ g.injective (Subtype.mk.inj h),
          fun ⟨_, hy⟩ ↦ by obtain ⟨r, _, rfl⟩ := mem_map.mp hy; exact ⟨r, rfl⟩⟩
      map_rel_iff' := g.map_rel_iff }
  exact ⟨hcard, ⟨iso⟩⟩

end CycleGluing

end Papers.arxiv_2411_12659
