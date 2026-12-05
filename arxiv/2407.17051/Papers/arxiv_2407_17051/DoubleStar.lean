module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Hui Lei,
   Anders Yeo, Yacong Zhou, "Number of Subgraphs and Their Converses in Tournaments and New
   Digraph Polynomials", arXiv:2407.17051, https://arxiv.org/abs/2407.17051v1, DOI:
   https://doi.org/10.1002/jgt.23257. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17051.BridgeMirror
public import Papers.arxiv_2407_17051.TreeAndCycle

import Papers.arxiv_2407_17051.Polynomial

/-!
# Converse Invariance for Double Stars (Section 4, Theorem `\ref{doublestar}`)

This module formalizes the characterization of converse-invariant orientations of non-path trees of
diameter `3` (double stars), proving Theorem `\ref{doublestar}` of Ai–Gutin–Lei–Yeo–Zhou
(`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`, lines 329–386 of `main.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17051`:

- `isConverseInvariant_iff_of_diam_eq_three_not_isPath`

## Source correspondence

- `main.tex` (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`):
  - Section 4, Theorem `\ref{doublestar}` (lines 329–386):
    `isConverseInvariant_iff_of_diam_eq_three_not_isPath`.

## Formalization Notes

- **Proof repair in Theorem `\ref{doublestar}`, Case 3 (`main.tex`, lines 382–385)**: the source
  reverses the arc `(v_1, v_{d^-(u) + 1})` (`0 ↔ b` in 0-indexing) in the transitive tournament
  `T` on `n` vertices and claims `f_{T'}(D) = f_T(D) - a`, where `a` counts copies of `D` in `T`
  sending `u ↦ v_{b + 1}`. That subtraction holds when `b ≥ 2`, whereas for `b = 1` swapping
  `v_1` and `v_2` maps each of the `a` copies sending `u ↦ v_2` into a compensating copy sending
  `u ↦ v_1` and the unique in-leaf `x ↦ v_2`, yielding `f_{T'}(D) = f_T(D)` (`ism(D, T') =
  ism(D, T)`). The formalized proof uses `0 ↔ b` when `2 ≤ b` and `0 ↔ c` (`c = d^+(v) ≥ 2`)
  when `b = 1` (noting `x → u → v` plus `d^-(v) - 1 ≥ c - 1` leaves forces `(f v).val ≥ c + 1`
  in `D.Copy T`, so `Equiv.swap 0 c ∘ f` injects the remaining copies into `D.Copy T_c` while
  `ism(-D, T_c) < ism(-D, T)`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17051

open Finset Function Digraph

/-! ### Section 1: Arithmetic, Rank-Order Equivalence, and Tournament Helpers -/

section Helpers

private lemma two_mul_lt_two_pow {d : ℕ} (hd : 3 ≤ d) : 2 * d < 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hd with hk | hk
    · rw [← hk]; decide
    · have := ih (by omega); rw [pow_succ']; omega

private lemma four_mul_sub_two_le_two_pow {a : ℕ} (ha : 4 ≤ a) : 4 * a - 2 ≤ 2 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le ha with hk | hk
    · rw [← hk]; decide
    · have := ih (by omega); rw [pow_succ']; omega

private lemma four_mul_le_two_pow_add_four {a : ℕ} (ha : 3 ≤ a) : 4 * a ≤ 2 ^ a + 4 := by
  induction a with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le ha with hk | hk
    · rw [← hk]; decide
    · have := ih (by omega); rw [pow_succ']; omega

private lemma two_mul_le_two_pow_sub_one {a : ℕ} (ha : 4 ≤ a) : 2 * a ≤ 2 ^ (a - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 4 := ⟨a - 4, by omega⟩
  have hbase : ∀ m : ℕ, 2 * (m + 4) ≤ 2 ^ (m + 3) := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']; omega
  simpa [show k + 4 - 1 = k + 3 by omega] using hbase k

private lemma pow_two_sub_two_mul_strictMono {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) :
    (2 : ℤ) ^ x - 2 * x < (2 : ℤ) ^ y - 2 * y := by
  induction y with
  | zero => omega
  | succ k ih =>
    have hpow : (2 : ℤ) ^ k ≥ 4 := by
      have hk : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hk4 : 4 ≤ 2 ^ k := by simpa using hk
      exact_mod_cast hk4
    have hstep : (2 : ℤ) ^ k - 2 * k < (2 : ℤ) ^ (k + 1) - 2 * (k + 1) := by
      rw [pow_succ']; linarith
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxy) with rfl | hlt
    · exact hstep
    · exact (ih hlt).trans hstep

private lemma nat_card_lt_of_inj_of_notMem {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Injective f) {b : β} (hb : b ∉ Set.range f) :
    Nat.card α < Nat.card β := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hlt : (Finset.univ.image f).card < (Finset.univ : Finset β).card := by
    refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq ↦ hb ?_)
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ b)
    exact ⟨a, ha⟩
  rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Finset.card_univ] at hlt

private lemma card_filter_out_eq {V : Type*} [Fintype V] (D : Digraph V) (c : V)
    [DecidablePred fun w ↦ D.Adj c w] : #{w : V | D.Adj c w} = D.outDegree c := by
  rw [outDegree_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp

private lemma card_filter_in_eq {V : Type*} [Fintype V] (D : Digraph V) (c : V)
    [DecidablePred fun w ↦ D.Adj w c] : #{w : V | D.Adj w c} = D.inDegree c := by
  rw [inDegree_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp

private lemma card_compl_adj_eq {V : Type*} [Fintype V] (P : V → Prop)
    [DecidablePred P] (v : V) (hnot : ¬ P v) [DecidablePred (fun w ↦ w ≠ v ∧ ¬ P w)] :
    Fintype.card {w : V // w ≠ v ∧ ¬ P w} = Fintype.card V - 1 - Fintype.card {w : V // P w} := by
  classical
  have hsum : Fintype.card V = ∑ w : V,
      ((if w = v then 1 else 0) + (if P w then 1 else 0) +
        (if w ≠ v ∧ ¬ P w then 1 else 0)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : w = v
    · subst h1; simp [hnot]
    · by_cases h2 : P w <;> simp [h1, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  have hcv : #{w : V | w = v} = 1 := by
    rw [show Finset.univ.filter (fun w : V ↦ w = v) = {v} by ext; simp, Finset.card_singleton]
  rw [hcv, ← Fintype.card_subtype, ← Fintype.card_subtype] at hsum; omega

private lemma exists_equiv_fin_of_rank {V : Type*} [Fintype V]
    (rank : V → ℕ) {n : ℕ} (hcard : Fintype.card V = n) :
    ∃ f : V ≃ Fin n,
      (∀ x y : V, rank x < rank y → (f x).val < (f y).val) ∧
      (∀ u : V, (∀ w : V, rank w = rank u → w = u) →
        (f u).val = @Finset.card V (Finset.univ.filter (fun w ↦ rank w < rank u))) := by
  classical
  let e₀ := Fintype.equivFin V; let m := Fintype.card V
  let score : V → ℕ := fun w ↦ rank w * m + (e₀ w).val
  have hscore_inj : Function.Injective score := fun x y hxy ↦ by
    have hx := (e₀ x).isLt; have hy := (e₀ y).isLt
    have hr : rank x = rank y := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : score x < score y := by dsimp [score]; nlinarith
        omega
      · have : score y < score x := by dsimp [score]; nlinarith
        omega
    have he : (e₀ x).val = (e₀ y).val := by dsimp [score] at hxy; rw [hr] at hxy; omega
    exact e₀.injective (Fin.ext he)
  have hr_lt : ∀ x y : V, rank x < rank y → score x < score y := fun x y hxy ↦ by
    have hx := (e₀ x).isLt; change rank x * m + (e₀ x).val < rank y * m + (e₀ y).val; nlinarith
  let toFun : V → Fin n := fun u ↦
    ⟨#{w : V | score w < score u}, by
      rw [← hcard, ← Finset.card_univ]
      refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq ↦ ?_)
      have hm : u ∈ Finset.univ.filter (fun w ↦ score w < score u) := by
        rw [heq]; exact Finset.mem_univ u
      simp at hm⟩
  have hlt_map : ∀ x y : V, score x < score y → (toFun x).val < (toFun y).val := fun x y hxy ↦ by
    refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega
    · have hm := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩))
      omega
  have hinj : Function.Injective toFun := fun x y heq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (hscore_inj.ne hne) with h | h
    · exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt (hlt_map x y h))
    · exact absurd (congrArg Fin.val heq) (Nat.ne_of_gt (hlt_map y x h))
  let f : V ≃ Fin n := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by rw [hcard, Fintype.card_fin]⟩)
  refine ⟨f, fun x y hxy ↦ hlt_map x y (hr_lt x y hxy), fun u huniq ↦ ?_⟩
  change #{w : V | score w < score u} = #{w : V | rank w < rank u}
  congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hs ↦ ?_, hr_lt w u⟩; by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
  · have hwu := huniq w heq.symm; subst hwu; omega
  · exact absurd (hr_lt u w hgt) (by omega)

private def linTour (m : ℕ) : Digraph (Fin m) :=
  ofLinearOrder (inferInstance : LinearOrder (Fin m))

private lemma linTour_adj {m : ℕ} (i j : Fin m) : (linTour m).Adj i j ↔ i.val < j.val := by
  rw [linTour, ofLinearOrder_adj]; exact Fin.lt_def

private lemma linTour_isTournament (m : ℕ) : (linTour m).IsTournament :=
  isTournament_ofLinearOrder _

private lemma linTour_inDegree {m : ℕ} (i : Fin m) : (linTour m).inDegree i = i.val := by
  classical
  rw [inDegree_eq_card_filter]
  have e : {j : Fin m // (linTour m).Adj j i} ≃ Fin i.val :=
    ⟨fun j ↦ ⟨j.1.val, (linTour_adj j.1 i).mp j.2⟩,
     fun k ↦ ⟨⟨k.val, lt_trans k.isLt i.isLt⟩, by rw [linTour_adj]; exact k.isLt⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc := Fintype.card_congr e; rw [Fintype.card_subtype, Fintype.card_fin] at hc; exact hc

private lemma linTour_ismCount_eq {V : Type*} (D : Digraph V) (m : ℕ) :
    D.ismCount (linTour m) = D.reverse.ismCount (linTour m) := by
  have α : (linTour m).AntiAut :=
    { toEquiv := Fin.revPerm
      map_rel_iff' := fun {i j} ↦ by
        simp only [reverse_adj, linTour_adj, Fin.revPerm_apply, Fin.val_rev]
        have hi := i.isLt; have hj := j.isLt; omega }
  rw [α.ismCount_eq_right D, ← ismCount_reverse D.reverse (linTour m), reverse_reverse]

private def revTour (m k : ℕ) (hkm : k < m) : Digraph (Fin m) :=
  (linTour m).reverseArc ⟨0, by omega⟩ ⟨k, hkm⟩

private lemma revTour_isTournament {m k : ℕ} (hkm : k < m) : (revTour m k hkm).IsTournament :=
  (linTour_isTournament m).reverseArc _ _

private lemma revTour_adj {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (x y : Fin m) :
    (revTour m k hkm).Adj x y ↔
      (x.val = k ∧ y.val = 0) ∨ (¬ (x.val = 0 ∧ y.val = k) ∧ x.val < y.val) := by
  rw [revTour, reverseArc_adj, linTour_adj, linTour_adj]
  simp only [Fin.ext_iff]; constructor
  · rintro (⟨⟨hx, hy⟩ | ⟨hx, hy⟩, hlt⟩ | ⟨hnot, hlt⟩)
    · exfalso; omega
    · exact .inl ⟨hx, hy⟩
    · exact .inr ⟨fun ⟨h1, h2⟩ ↦ hnot (.inl ⟨h1, h2⟩), hlt⟩
  · rintro (⟨hx, hy⟩ | ⟨hnot, hlt⟩)
    · exact .inl ⟨.inr ⟨hx, hy⟩, by omega⟩
    · refine .inr ⟨?_, hlt⟩; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact hnot ⟨h1, h2⟩; omega]

private lemma revTour_outDegree {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (x : Fin m) :
    (revTour m k hkm).outDegree x =
      if x.val = 0 then m - 2 else if x.val = k then m - k else m - 1 - x.val := by
  classical
  have h0k : (linTour m).Adj ⟨0, by omega⟩ ⟨k, hkm⟩ := by rw [linTour_adj]; exact hk0
  have hn : ¬ (linTour m).Adj ⟨k, hkm⟩ ⟨0, by omega⟩ :=
    (linTour_isTournament m).isOriented.not_adj_symm h0k
  have hout : ∀ i : Fin m, (linTour m).outDegree i = m - 1 - i.val := fun i ↦ by
    rw [outDegree_eq_card_filter]
    have e : {j : Fin m // (linTour m).Adj i j} ≃ Fin (m - 1 - i.val) :=
      ⟨fun j ↦ ⟨j.1.val - (i.val + 1), by
          have := (linTour_adj i j.1).mp j.2; have := j.1.isLt; omega⟩,
       fun k ↦ ⟨⟨i.val + 1 + k.val, by have := k.isLt; omega⟩, by rw [linTour_adj]; dsimp; omega⟩,
       fun j ↦ by have := (linTour_adj i j.1).mp j.2; ext; dsimp; omega,
       fun k ↦ by ext; dsimp; omega⟩
    have hc := Fintype.card_congr e; rw [Fintype.card_subtype, Fintype.card_fin] at hc; exact hc
  by_cases hx0 : x = ⟨0, by omega⟩
  · subst hx0; rw [revTour, outDegree_reverseArc_left h0k hn, hout]
    simp only [↓reduceIte, Nat.sub_zero]; omega
  · by_cases hxk : x = ⟨k, hkm⟩
    · subst hxk; rw [revTour, outDegree_reverseArc_right h0k hn, hout]
      simp only [show k ≠ 0 by omega, ↓reduceIte]; omega
    · rw [revTour, outDegree_reverseArc_of_ne hx0 hxk, hout]
      have hx0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      have hxk' : x.val ≠ k := fun h ↦ hxk (Fin.ext h)
      simp [hx0', hxk']

private lemma revTour_inDegree {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (x : Fin m) :
    (revTour m k hkm).inDegree x =
      if x.val = 0 then 1 else if x.val = k then k - 1 else x.val := by
  have h0k : (linTour m).Adj ⟨0, by omega⟩ ⟨k, hkm⟩ := by rw [linTour_adj]; exact hk0
  have hn : ¬ (linTour m).Adj ⟨k, hkm⟩ ⟨0, by omega⟩ :=
    (linTour_isTournament m).isOriented.not_adj_symm h0k
  by_cases hx0 : x = ⟨0, by omega⟩
  · subst hx0; rw [revTour, inDegree_reverseArc_left h0k hn, linTour_inDegree]; simp
  · by_cases hxk : x = ⟨k, hkm⟩
    · subst hxk; rw [revTour, inDegree_reverseArc_right h0k hn, linTour_inDegree]
      simp [show k ≠ 0 by omega]
    · rw [revTour, inDegree_reverseArc_of_ne hx0 hxk, linTour_inDegree]
      have hx0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      have hxk' : x.val ≠ k := fun h ↦ hxk (Fin.ext h)
      simp [hx0', hxk']

private lemma card_fin_lt {n k : ℕ} (hk : k ≤ n) : Fintype.card {y : Fin n // y.val < k} = k := by
  have e : {y : Fin n // y.val < k} ≃ Fin k :=
    ⟨fun y ↦ ⟨y.1.val, y.2⟩, fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, i.isLt⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_fin_gt {n k : ℕ} (hk : k < n) :
    Fintype.card {y : Fin n // k < y.val} = n - 1 - k := by
  have e : {y : Fin n // k < y.val} ≃ Fin (n - 1 - k) :=
    ⟨fun y ↦ ⟨y.1.val - (k + 1), by have := y.1.isLt; have := y.2; omega⟩,
     fun i ↦ ⟨⟨k + 1 + i.val, by have := i.isLt; omega⟩, by dsimp; omega⟩,
     fun y ↦ by have := y.2; ext; dsimp; omega, fun i ↦ by ext; dsimp; omega⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

end Helpers

/-! ### Section 2: Double-Star Structure and Case Analysis -/

section DoubleStar

variable {V : Type*}

private def IsDoubleStar [Fintype V] (D : Digraph V) (u v : V) : Prop :=
  D.IsOriented ∧ D.Adj u v ∧ 2 ≤ D.totalDegree u ∧ 2 ≤ D.totalDegree v ∧
    ∀ w : V, w ≠ u → w ≠ v →
      D.totalDegree w = 1 ∧
        ((D.Adj u w ∨ D.Adj w u) ↔ ¬ (D.Adj v w ∨ D.Adj w v)) ∧
        ((D.Adj u w ∨ D.Adj w u) ∨ (D.Adj v w ∨ D.Adj w v))

private lemma IsDoubleStar.reverse_swap [Fintype V] {D : Digraph V} {u v : V}
    (h : IsDoubleStar D u v) : IsDoubleStar D.reverse v u := by
  refine ⟨isOriented_reverse_iff.mpr h.1, h.2.1, ?_, ?_, fun w hwv hwu ↦ ?_⟩
  · rw [totalDegree_reverse]; exact h.2.2.2.1
  · rw [totalDegree_reverse]; exact h.2.2.1
  · obtain ⟨_, hiff, hor⟩ := h.2.2.2.2 w hwu hwv
    rw [totalDegree_reverse]; simp only [reverse_adj]; tauto

private lemma doubleStar_leaf_info [Fintype V] {D : Digraph V} {u v : V}
    (hds : IsDoubleStar D u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    D.outDegree w + D.inDegree w = 1 ∧
      (D.Adj u w → D.inDegree w = 1 ∧ D.outDegree w = 0 ∧
        ¬ D.Adj w u ∧ ¬ D.Adj v w ∧ ¬ D.Adj w v) ∧
      (D.Adj w u → D.outDegree w = 1 ∧ D.inDegree w = 0 ∧
        ¬ D.Adj u w ∧ ¬ D.Adj v w ∧ ¬ D.Adj w v) ∧
      (D.Adj v w → D.inDegree w = 1 ∧ D.outDegree w = 0 ∧
        ¬ D.Adj u w ∧ ¬ D.Adj w u ∧ ¬ D.Adj w v) ∧
      (D.Adj w v → D.outDegree w = 1 ∧ D.inDegree w = 0 ∧
        ¬ D.Adj u w ∧ ¬ D.Adj w u ∧ ¬ D.Adj v w) := by
  have hD := hds.1; obtain ⟨htot, hiff, _⟩ := hds.2.2.2.2 w hwu hwv
  have hsum : D.outDegree w + D.inDegree w = 1 := by rw [← totalDegree_def]; exact htot
  refine ⟨hsum, ?_, ?_, ?_, ?_⟩
  · intro h; have hin := inDegree_pos_of_adj h; have hn := hiff.mp (.inl h)
    exact ⟨by omega, by omega, hD.not_adj_symm h, fun h1 ↦ hn (.inl h1), fun h1 ↦ hn (.inr h1)⟩
  · intro h; have hout := outDegree_pos_of_adj h; have hn := hiff.mp (.inr h)
    exact ⟨by omega, by omega, hD.not_adj_symm h, fun h1 ↦ hn (.inl h1), fun h1 ↦ hn (.inr h1)⟩
  · intro h; have hin := inDegree_pos_of_adj h; have hn := fun hu ↦ hiff.mp hu (.inl h)
    exact ⟨by omega, by omega, fun h1 ↦ hn (.inl h1), fun h1 ↦ hn (.inr h1), hD.not_adj_symm h⟩
  · intro h; have hout := outDegree_pos_of_adj h; have hn := fun hu ↦ hiff.mp hu (.inr h)
    exact ⟨by omega, by omega, fun h1 ↦ hn (.inl h1), fun h1 ↦ hn (.inr h1), hD.not_adj_symm h⟩

private lemma doubleStar_adj_cases [Fintype V] {D : Digraph V} {u v : V}
    (hds : IsDoubleStar D u v) {p q : V} (hpq : D.Adj p q) :
    (p = u ∧ q = v) ∨ (p = u ∧ q ≠ v ∧ D.Adj u q) ∨ (q = u ∧ p ≠ v ∧ D.Adj p u) ∨
      (p = v ∧ q ≠ u ∧ D.Adj v q) ∨ (q = v ∧ p ≠ u ∧ D.Adj p v) := by
  have hD := hds.1; have huvD := hds.2.1
  by_cases hpu : p = u
  · subst hpu; by_cases hqv : q = v
    · exact .inl ⟨rfl, hqv⟩
    · exact .inr (.inl ⟨rfl, hqv, hpq⟩)
  · by_cases hpv : p = v
    · subst hpv
      exact .inr (.inr (.inr (.inl ⟨rfl, fun h ↦ hD.not_adj_symm huvD (h ▸ hpq), hpq⟩)))
    · obtain ⟨_, h1, _, h3, _⟩ := doubleStar_leaf_info hds hpu hpv
      have huniq_out : ∀ {a b : V}, D.Adj p a → D.Adj p b → a = b := fun {a b} ha hb ↦ by
        by_contra hne
        have hle2 : 2 ≤ (D.outNeighborSet p).ncard := by
          have hsub : ({a, b} : Set V) ⊆ D.outNeighborSet p := fun z hz ↦ by
            rcases hz with rfl | rfl <;> assumption
          rw [← Set.ncard_pair hne]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [← outDegree_def] at hle2; omega
      rcases (hds.2.2.2.2 p hpu hpv).2.2 with (hup | hpu_adj) | (hvp | hpv_adj)
      · exact absurd (outDegree_pos_of_adj hpq) (by have := (h1 hup).2.1; omega)
      · have hqu := huniq_out hpq hpu_adj; subst hqu; exact .inr (.inr (.inl ⟨rfl, hpv, hpq⟩))
      · exact absurd (outDegree_pos_of_adj hpq) (by have := (h3 hvp).2.1; omega)
      · have hqv := huniq_out hpq hpv_adj; subst hqv
        exact .inr (.inr (.inr (.inr ⟨rfl, hpu, hpq⟩)))

private lemma doubleStar_degree_cards [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {u v : V} (hds : IsDoubleStar D u v) :
    Fintype.card {w : V // w ≠ v ∧ D.Adj u w} = D.outDegree u - 1 ∧
      Fintype.card {w : V // D.Adj w u} = D.inDegree u ∧
      Fintype.card {w : V // D.Adj v w} = D.outDegree v ∧
      Fintype.card {w : V // w ≠ u ∧ D.Adj w v} = D.inDegree v - 1 ∧
      Fintype.card V = D.outDegree u + D.inDegree u + D.outDegree v + D.inDegree v := by
  have hD := hds.1; have huvD := hds.2.1
  have h1 : Fintype.card {w : V // w ≠ v ∧ D.Adj u w} = D.outDegree u - 1 := by
    rw [Fintype.card_subtype]
    have hins : Finset.univ.filter (fun w ↦ D.Adj u w) =
        insert v (Finset.univ.filter (fun w ↦ w ≠ v ∧ D.Adj u w)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ if hwv : w = v then .inl hwv else .inr ⟨hwv, h⟩,
        fun h ↦ h.elim (· ▸ huvD) And.right⟩
    have hcard := congrArg Finset.card hins
    rw [card_filter_out_eq, Finset.card_insert_of_notMem (by simp)] at hcard; omega
  have h2 : Fintype.card {w : V // D.Adj w u} = D.inDegree u := by
    rw [Fintype.card_subtype, card_filter_in_eq]
  have h3 : Fintype.card {w : V // D.Adj v w} = D.outDegree v := by
    rw [Fintype.card_subtype, card_filter_out_eq]
  have h4 : Fintype.card {w : V // w ≠ u ∧ D.Adj w v} = D.inDegree v - 1 := by
    rw [Fintype.card_subtype]
    have hins : Finset.univ.filter (fun w ↦ D.Adj w v) =
        insert u (Finset.univ.filter (fun w ↦ w ≠ u ∧ D.Adj w v)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ if hwu : w = u then .inl hwu else .inr ⟨hwu, h⟩,
        fun h ↦ h.elim (· ▸ huvD) And.right⟩
    have hcard := congrArg Finset.card hins
    rw [card_filter_in_eq, Finset.card_insert_of_notMem (by simp)] at hcard; omega
  have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huvD
  have hnot_vu : ¬ D.Adj v u := hD.not_adj_symm huvD
  have hout_u : 1 ≤ D.outDegree u := outDegree_pos_of_adj huvD
  have hin_v : 1 ≤ D.inDegree v := inDegree_pos_of_adj huvD
  have hsum : Fintype.card V = ∑ w : V, ((if w = u then 1 else 0) + (if w = v then 1 else 0) +
      (if w ≠ v ∧ D.Adj u w then 1 else 0) + (if D.Adj w u then 1 else 0) +
      (if D.Adj v w then 1 else 0) + (if w ≠ u ∧ D.Adj w v then 1 else 0)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwu : w = u
    · subst hwu; simp [huv_ne, hD.isLoopless.not_adj_self, hnot_vu]
    · by_cases hwv : w = v
      · subst hwv; simp [hwu, hD.isLoopless.not_adj_self, hnot_vu]
      · obtain ⟨_, ha1, ha2, ha3, ha4⟩ := doubleStar_leaf_info hds hwu hwv
        rcases (hds.2.2.2.2 w hwu hwv).2.2 with (huw | hwu_a) | (hvw | hwv_a)
        · have hl := ha1 huw; simp [hwu, hwv, huw, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2]
        · have hl := ha2 hwu_a; simp [hwu, hwv, hwu_a, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2]
        · have hl := ha3 hvw; simp [hwu, hwv, hvw, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2]
        · have hl := ha4 hwv_a; simp [hwu, hwv, hwv_a, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2]
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  have hcu : #{w : V | w = u} = 1 := by
    rw [show Finset.univ.filter (fun w : V ↦ w = u) = {u} by ext; simp, Finset.card_singleton]
  have hcv : #{w : V | w = v} = 1 := by
    rw [show Finset.univ.filter (fun w : V ↦ w = v) = {v} by ext; simp, Finset.card_singleton]
  rw [hcu, hcv, ← Fintype.card_subtype, h1, ← Fintype.card_subtype, h2,
    ← Fintype.card_subtype, h3, ← Fintype.card_subtype, h4] at hsum
  exact ⟨h1, h2, h3, h4, by omega⟩

private lemma doubleStar_source_sink_eq [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) :
    (if D.inDegree u = 0 then 2 ^ D.outDegree u else 0) +
        2 * (D.inDegree u + (D.inDegree v - 1)) =
      (if D.outDegree v = 0 then 2 ^ D.inDegree v else 0) +
        2 * ((D.outDegree u - 1) + D.outDegree v) := by
  classical
  have hD := hds.1; have huvD := hds.2.1
  obtain ⟨h1, h2, h3, h4, _⟩ := doubleStar_degree_cards hds
  have hnot_vu : ¬ D.Adj v u := hD.not_adj_symm huvD
  have hout_u : 0 < D.outDegree u := outDegree_pos_of_adj huvD
  have hin_v : 0 < D.inDegree v := inDegree_pos_of_adj huvD
  have hterm_in : ∀ w : V,
      (if D.inDegree w = 0 then 2 ^ D.outDegree w else 0) =
        (if w = u ∧ D.inDegree u = 0 then 2 ^ D.outDegree u else 0) +
        (if D.Adj w u then 2 else 0) + (if w ≠ u ∧ D.Adj w v then 2 else 0) := fun w ↦ by
    by_cases hwu : w = u
    · subst hwu; by_cases h0 : D.inDegree w = 0 <;> simp [h0, hD.isLoopless.not_adj_self]
    · by_cases hwv : w = v
      · subst hwv; simp [hwu, show D.inDegree w ≠ 0 by omega, hnot_vu, hD.isLoopless.not_adj_self]
      · obtain ⟨_, ha1, ha2, ha3, ha4⟩ := doubleStar_leaf_info hds hwu hwv
        rcases (hds.2.2.2.2 w hwu hwv).2.2 with (huw | hwu_a) | (hvw | hwv_a)
        · have hl := ha1 huw; simp [hwu, hl.1, hl.2.2.1, hl.2.2.2.2]
        · have hl := ha2 hwu_a; simp [hwu, hwu_a, hl.1, hl.2.1, hl.2.2.2.2]
        · have hl := ha3 hvw; simp [hwu, hl.1, hl.2.2.2.1, hl.2.2.2.2]
        · have hl := ha4 hwv_a; simp [hwu, hwv_a, hl.1, hl.2.1, hl.2.2.2.1]
  have hterm_out : ∀ w : V,
      (if D.outDegree w = 0 then 2 ^ D.inDegree w else 0) =
        (if w = v ∧ D.outDegree v = 0 then 2 ^ D.inDegree v else 0) +
        (if w ≠ v ∧ D.Adj u w then 2 else 0) + (if D.Adj v w then 2 else 0) := fun w ↦ by
    by_cases hwv : w = v
    · subst hwv; by_cases h0 : D.outDegree w = 0 <;> simp [h0, hD.isLoopless.not_adj_self]
    · by_cases hwu : w = u
      · subst hwu; simp [hwv, show D.outDegree w ≠ 0 by omega, hnot_vu, hD.isLoopless.not_adj_self]
      · obtain ⟨_, ha1, ha2, ha3, ha4⟩ := doubleStar_leaf_info hds hwu hwv
        rcases (hds.2.2.2.2 w hwu hwv).2.2 with (huw | hwu_a) | (hvw | hwv_a)
        · have hl := ha1 huw; simp [hwv, huw, hl.1, hl.2.1, hl.2.2.2.1]
        · have hl := ha2 hwu_a; simp [hwv, hl.1, hl.2.2.1, hl.2.2.2.1]
        · have hl := ha3 hvw; simp [hwv, hvw, hl.1, hl.2.1, hl.2.2.1]
        · have hl := ha4 hwv_a; simp [hwv, hl.1, hl.2.2.1, hl.2.2.2.2]
  have hbal := isConverseInvariant_sum_two_pow_outDegree_eq_inDegree hci
  simp_rw [Finset.sum_filter, hterm_in, hterm_out, Finset.sum_add_distrib, Finset.sum_ite] at hbal
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul] at hbal
  have hc_u : #{w : V | w = u ∧ D.inDegree u = 0} = if D.inDegree u = 0 then 1 else 0 := by
    by_cases h0 : D.inDegree u = 0
    · simp [h0, show Finset.univ.filter (fun w : V ↦ w = u) = {u} by ext; simp]
    · simp [h0]
  have hc_v : #{w : V | w = v ∧ D.outDegree v = 0} = if D.outDegree v = 0 then 1 else 0 := by
    by_cases h0 : D.outDegree v = 0
    · simp [h0, show Finset.univ.filter (fun w : V ↦ w = v) = {v} by ext; simp]
    · simp [h0]
  rw [hc_u, hc_v, ← Fintype.card_subtype, h2, ← Fintype.card_subtype, h4,
    ← Fintype.card_subtype, h1, ← Fintype.card_subtype, h3] at hbal
  by_cases hiu : D.inDegree u = 0 <;> by_cases hov : D.outDegree v = 0 <;>
    simp only [hiu, hov, ↓reduceIte, one_mul, zero_mul] at hbal ⊢ <;> omega

private lemma doubleStar_antiAut [Fintype V] {D : Digraph V} {u v : V}
    (hds : IsDoubleStar D u v) (hout : D.outDegree u = D.inDegree v)
    (hin : D.inDegree u = D.outDegree v) : Nonempty D.AntiAut := by
  classical
  have hD := hds.1; have huvD := hds.2.1
  obtain ⟨h1, h2, h3, h4, _⟩ := doubleStar_degree_cards hds
  let e1 : {w : V // w ≠ v ∧ D.Adj u w} ≃ {w : V // w ≠ u ∧ D.Adj w v} :=
    Fintype.equivOfCardEq (by rw [h1, h4, hout])
  let e2 : {w : V // D.Adj w u} ≃ {w : V // D.Adj v w} :=
    Fintype.equivOfCardEq (by rw [h2, h3, hin])
  have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huvD
  have hnot_vu : ¬ D.Adj v u := hD.not_adj_symm huvD
  let f : V → V := fun w ↦
    if hw : w = u then v else if hwv : w = v then u
    else if h1 : w ≠ v ∧ D.Adj u w then (e1 ⟨w, h1⟩).1
    else if h2 : D.Adj w u then (e2 ⟨w, h2⟩).1
    else if h3 : D.Adj v w then (e2.symm ⟨w, h3⟩).1
    else (e1.symm ⟨w, hw, ((hds.2.2.2.2 w hw hwv).2.2.resolve_left
      (by rintro (ha | hb); exacts [h1 ⟨hwv, ha⟩, h2 hb])).resolve_left h3⟩).1
  have hfu : f u = v := by simp [f]
  have hfv : f v = u := by simp [f, huv_ne.symm]
  have hf_uo : ∀ {w : V} (hw : w ≠ v ∧ D.Adj u w), f w = (e1 ⟨w, hw⟩).1 := fun {w} hw ↦ by
    simp [f, (hD.isLoopless.ne_of_adj hw.2).symm, hw.1, hw.2]
  have hf_ui : ∀ {w : V} (hw : D.Adj w u), f w = (e2 ⟨w, hw⟩).1 := fun {w} hw ↦ by
    have hwv : w ≠ v := fun h ↦ hnot_vu (h ▸ hw)
    simp [f, hD.isLoopless.ne_of_adj hw, hwv, hD.not_adj_symm hw, hw]
  have hf_vo : ∀ {w : V} (hw : D.Adj v w), f w = (e2.symm ⟨w, hw⟩).1 := fun {w} hw ↦ by
    have hwu : w ≠ u := fun h ↦ hnot_vu (h ▸ hw)
    have hwv : w ≠ v := (hD.isLoopless.ne_of_adj hw).symm
    have hli := (doubleStar_leaf_info hds hwu hwv).2.2.2.1 hw
    simp [f, hwu, hwv, hli.2.2.1, hli.2.2.2.1, hw]
  have hf_vi : ∀ {w : V} (hw : w ≠ u ∧ D.Adj w v), f w = (e1.symm ⟨w, hw⟩).1 := fun {w} hw ↦ by
    have hwv : w ≠ v := hD.isLoopless.ne_of_adj hw.2
    have hli := (doubleStar_leaf_info hds hw.1 hwv).2.2.2.2 hw.2
    simp [f, hw.1, hwv, hli.2.2.1, hli.2.2.2.1, hli.2.2.2.2]
  have hf_invol : Function.Involutive f := by
    intro w; by_cases hwu : w = u
    · subst hwu; rw [hfu, hfv]
    · by_cases hwv : w = v
      · subst hwv; rw [hfv, hfu]
      · rcases (hds.2.2.2.2 w hwu hwv).2.2 with (huw | hwu_a) | (hvw | hwv_a)
        · rw [hf_uo ⟨hwv, huw⟩, hf_vi (e1 ⟨w, ⟨hwv, huw⟩⟩).2]; simp
        · rw [hf_ui hwu_a, hf_vo (e2 ⟨w, hwu_a⟩).2]; simp
        · rw [hf_vo hvw, hf_ui (e2.symm ⟨w, hvw⟩).2]; simp
        · rw [hf_vi ⟨hwu, hwv_a⟩, hf_uo (e1.symm ⟨w, ⟨hwu, hwv_a⟩⟩).2]; simp
  have hmap : ∀ {x y : V}, D.Adj x y → D.Adj (f y) (f x) := by
    intro x y hxy
    rcases doubleStar_adj_cases hds hxy with
      ⟨rfl, rfl⟩ | ⟨rfl, hy, hux⟩ | ⟨rfl, hx, hxu⟩ | ⟨rfl, hy, hvy⟩ | ⟨rfl, hx, hxv⟩
    · rw [hfu, hfv]; exact huvD
    · rw [hfu, hf_uo ⟨hy, hux⟩]; exact (e1 ⟨y, ⟨hy, hux⟩⟩).2.2
    · rw [hfu, hf_ui hxu]; exact (e2 ⟨x, hxu⟩).2
    · rw [hfv, hf_vo hvy]; exact (e2.symm ⟨y, hvy⟩).2
    · rw [hfv, hf_vi ⟨hx, hxv⟩]; exact (e1.symm ⟨x, ⟨hx, hxv⟩⟩).2.2
  refine ⟨⟨hf_invol.toPerm f, fun {x y} ↦ ?_⟩⟩
  change D.Adj (f y) (f x) ↔ D.Adj x y
  exact ⟨fun h ↦ by have h' := hmap h; rwa [hf_invol x, hf_invol y] at h', hmap⟩

private lemma revTour_half_uniq_center {n : ℕ} (hn3 : 3 ≤ n) (hk_lt : n - 1 < 2 * n)
    (x : Fin (2 * n)) (hxout : n - 1 ≤ (revTour (2 * n) (n - 1) hk_lt).outDegree x)
    (hxin : n - 1 ≤ (revTour (2 * n) (n - 1) hk_lt).inDegree x) : x = ⟨n, by omega⟩ := by
  have h0k : 0 < n - 1 := by omega
  rw [revTour_outDegree h0k hk_lt x] at hxout; rw [revTour_inDegree h0k hk_lt x] at hxin
  by_cases hx0 : x.val = 0
  · simp [hx0] at hxin; omega
  · by_cases hxk : x.val = n - 1
    · rw [hxk] at hxin; simp only [show n - 1 ≠ 0 by omega, ↓reduceIte] at hxin; omega
    · simp [hx0, hxk] at hxout hxin; exact Fin.ext (by dsimp; omega)

private lemma revTour_half_adj_center {n : ℕ} (hn3 : 3 ≤ n) (hk_lt : n - 1 < 2 * n)
    (y : Fin (2 * n)) :
    ((revTour (2 * n) (n - 1) hk_lt).Adj ⟨n, by omega⟩ y ↔ n < y.val) ∧
      ((revTour (2 * n) (n - 1) hk_lt).Adj y ⟨n, by omega⟩ ↔ y.val < n) := by
  constructor <;>
  · rw [revTour_adj (by omega) hk_lt]; dsimp
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by omega) And.right,
      fun h ↦ .inr ⟨fun ⟨_, _⟩ ↦ by omega, h⟩⟩

private lemma doubleStar_case1_a2_arc [Fintype V] {D : Digraph V} {u v u₁ : V}
    (hds : IsDoubleStar D u v) (hin_u : D.inDegree u = 0) (hout_u : D.outDegree u = 2)
    (hu₁ : u₁ ≠ v ∧ D.Adj u u₁) {p q : V} (hpq : D.Adj p q) :
    (p = u ∧ q = u₁) ∨ (p = u ∧ q = v) ∨ (p = v ∧ D.Adj v q) ∨ (q = v ∧ D.Adj p v) := by
  classical
  have h1' : Fintype.card {x : V // x ≠ v ∧ D.Adj u x} = 1 := by
    rw [(doubleStar_degree_cards hds).1, hout_u]
  have hsub : Subsingleton {x : V // x ≠ v ∧ D.Adj u x} :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [h1'])
  rcases doubleStar_adj_cases hds hpq with
    ⟨rfl, rfl⟩ | ⟨rfl, hqv, huq⟩ | ⟨rfl, _, hpu⟩ | ⟨rfl, _, hvq⟩ | ⟨rfl, _, hpv⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inl ⟨rfl, congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨_, hqv, huq⟩ ⟨u₁, hu₁⟩)⟩
  · exact absurd (inDegree_pos_of_adj hpu) (by omega)
  · exact .inr (.inr (.inl ⟨rfl, hvq⟩))
  · exact .inr (.inr (.inr ⟨rfl, hpv⟩))

private lemma doubleStar_case1_a2_two_mul_le [Fintype V] {D : Digraph V} {u v u₁ : V}
    (hds : IsDoubleStar D u v) (hin_u : D.inDegree u = 0) (hout_u : D.outDegree u = 2)
    (hcd : D.outDegree v = D.inDegree v) {n : ℕ} (hn_eq : n = D.outDegree v + 1)
    (hn3 : 3 ≤ n) (hk_lt : n - 1 < 2 * n) (hu₁ : u₁ ≠ v ∧ D.Adj u u₁) :
    2 * D.ismCount (revTour (2 * n) (n - 1) hk_lt) ≤
      (D.eraseArc u u₁).ismCount (revTour (2 * n) (n - 1) hk_lt) := by
  classical
  have hD := hds.1; have huvD := hds.2.1; have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huvD
  have hu₁_ne_u : u₁ ≠ u := (hD.isLoopless.ne_of_adj hu₁.2).symm
  have hl := (doubleStar_leaf_info hds hu₁_ne_u hu₁.1).2.1 hu₁.2
  let T := revTour (2 * n) (n - 1) hk_lt; have hT : T.IsTournament := revTour_isTournament hk_lt
  let xn : Fin (2 * n) := ⟨n, by omega⟩
  have hVout_card : Fintype.card {w : V // D.Adj v w} = n - 1 := by
    rw [(doubleStar_degree_cards hds).2.2.1]; omega
  have hcard_gt : Fintype.card {y : Fin (2 * n) // n < y.val} = n - 1 := by
    rw [card_fin_gt (by omega : n < 2 * n)]; omega
  have hf_v : ∀ f : D.Copy T, f v = xn := fun f ↦
    revTour_half_uniq_center hn3 hk_lt (f v)
      (by have h := f.outDegree_le v; dsimp only [T] at h; omega)
      (by have h := f.inDegree_le v; dsimp only [T] at h; omega)
  have hf_u1_lt : ∀ f : D.Copy T, (f u₁).val < n := fun f ↦ by
    have hbij : Function.Bijective (fun w : {w : V // D.Adj v w} ↦
        (⟨f w.1, (revTour_half_adj_center hn3 hk_lt (f w.1)).1.mp (by
          have ha := f.map_adj w.2; rw [hf_v f] at ha; exact ha)⟩ :
          {y : Fin (2 * n) // n < y.val})) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ hab ↦ Subtype.ext (f.injective (congrArg Subtype.val hab)),
          by rw [hVout_card, hcard_gt]⟩
    by_contra hge; rcases (by omega : n < (f u₁).val ∨ (f u₁).val = n) with hgt | heq
    · obtain ⟨w, hw⟩ := hbij.2 ⟨f u₁, hgt⟩
      exact hl.2.2.2.1 ((f.injective (congrArg Subtype.val hw)) ▸ w.2)
    · exact hu₁.1 (f.injective ((Fin.ext heq).trans (hf_v f).symm))
  let Ψ : D.Copy T ⊕ D.Copy T → (D.eraseArc u u₁).Copy T := Sum.elim
    (fun f ↦ f.comp (Copy.ofLE (D.eraseArc_le u u₁)))
    (fun f ↦
      { toHom := ⟨fun w ↦ Equiv.swap (f u) (f u₁) (f w), fun {p q} hpq ↦ by
          rw [eraseArc_adj] at hpq
          have hqu : q ≠ u := fun h ↦ absurd (inDegree_pos_of_adj (h ▸ hpq.1)) (by omega)
          have hpu1 : p ≠ u₁ := fun h ↦ by
            subst h; have := hl.2.1; exact absurd (outDegree_pos_of_adj hpq.1) (by omega)
          have hqu1 : q ≠ u₁ := fun h ↦ by
            rcases doubleStar_case1_a2_arc hds hin_u hout_u hu₁ hpq.1 with
              ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨_, hvq⟩ | ⟨hq, _⟩
            · exact hpq.2 ⟨hp, hq⟩
            · exact hu₁.1 (hq ▸ h.symm)
            · exact hl.2.2.2.1 (h ▸ hvq)
            · exact hu₁.1 (hq ▸ h.symm)
          by_cases hpu : p = u
          · subst hpu
            have hqv : q = v := by
              rcases doubleStar_case1_a2_arc hds hin_u hout_u hu₁ hpq.1 with
                ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨huv, _⟩ | ⟨hqv, _⟩ <;>
              first | exact absurd hq hqu1 | exact hq | exact absurd huv huv_ne | exact hqv
            subst hqv; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
              (f.injective.ne huv_ne.symm) (f.injective.ne hu₁.1.symm), hf_v f]
            exact (revTour_half_adj_center hn3 hk_lt (f u₁)).2.mpr (hf_u1_lt f)
          · rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hpu) (f.injective.ne hpu1),
              Equiv.swap_apply_of_ne_of_ne (f.injective.ne hqu) (f.injective.ne hqu1)]
            exact f.map_adj hpq.1⟩
        injective' := (Equiv.swap (f u) (f u₁)).injective.comp f.injective })
  have hcross : ∀ f g : D.Copy T, Ψ (.inl f) ≠ Ψ (.inr g) := fun f g heq ↦ by
    have h1 : T.Adj (Ψ (.inl f) u) (Ψ (.inl f) u₁) := f.map_adj hu₁.2
    have h2 : T.Adj (Ψ (.inr g) u₁) (Ψ (.inr g) u) := by
      change T.Adj (Equiv.swap (g u) (g u₁) (g u₁)) (Equiv.swap (g u) (g u₁) (g u))
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact g.map_adj hu₁.2
    exact absurd h2 (hT.isOriented.not_adj_symm (heq ▸ h1))
  have hΨ_inj : Function.Injective Ψ := fun a b hab ↦ by
    rcases a with f₁ | f₁ <;> rcases b with f₂ | f₂
    · congr 1; exact Copy.ext fun w ↦ DFunLike.congr_fun hab w
    · exact absurd hab (hcross f₁ f₂)
    · exact absurd hab.symm (hcross f₂ f₁)
    · congr 1
      have hu_eq : f₁ u₁ = f₂ u₁ := by
        simpa [Ψ, Equiv.swap_apply_left] using DFunLike.congr_fun hab u
      have hu1_eq : f₁ u = f₂ u := by
        simpa [Ψ, Equiv.swap_apply_right] using DFunLike.congr_fun hab u₁
      refine Copy.ext fun w ↦ ?_
      have h := DFunLike.congr_fun hab w
      change Equiv.swap (f₁ u) (f₁ u₁) (f₁ w) = Equiv.swap (f₂ u) (f₂ u₁) (f₂ w) at h
      rw [hu1_eq, hu_eq] at h; exact (Equiv.swap (f₂ u) (f₂ u₁)).injective h
  have : Finite (D.Copy T) := finite_copy _ _
  have : Finite ((D.eraseArc u u₁).Copy T) := finite_copy _ _
  rw [ismCount_def, ismCount_def, two_mul, ← Nat.card_sum]
  exact Nat.card_le_card_of_injective Ψ hΨ_inj

private lemma doubleStar_case1_a2_erase_le_rev [Fintype V] {D : Digraph V} {u v u₁ : V}
    (hds : IsDoubleStar D u v) (hin_u : D.inDegree u = 0) (hout_u : D.outDegree u = 2)
    (hcd : D.outDegree v = D.inDegree v) {n : ℕ} (hn_eq : n = D.outDegree v + 1)
    (hn3 : 3 ≤ n) (hk_lt : n - 1 < 2 * n) (hcardV_eq : Fintype.card V = 2 * n)
    (hu₁ : u₁ ≠ v ∧ D.Adj u u₁) :
    (D.eraseArc u u₁).ismCount (revTour (2 * n) (n - 1) hk_lt) ≤
      D.reverse.ismCount (revTour (2 * n) (n - 1) hk_lt) := by
  classical
  have hD := hds.1; have huvD := hds.2.1; have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huvD
  have hu₁_ne_u : u₁ ≠ u := (hD.isLoopless.ne_of_adj hu₁.2).symm
  have h0k : 0 < n - 1 := by omega
  let T := revTour (2 * n) (n - 1) hk_lt; let xn : Fin (2 * n) := ⟨n, by omega⟩
  have hcard_gt : Fintype.card {y : Fin (2 * n) // n < y.val} = n - 1 := by
    rw [card_fin_gt (by omega : n < 2 * n)]; omega
  let Vout := {w : V // D.Adj v w}; let Lin := {w : V // w ≠ v ∧ ¬ D.Adj v w}
  let Iin := {w : V // D.Adj w v}; let Lout := {w : V // w ≠ v ∧ ¬ D.Adj w v}
  have hVout_card : Fintype.card Vout = n - 1 := by
    dsimp [Vout]; rw [(doubleStar_degree_cards hds).2.2.1]; omega
  have hIin_card : Fintype.card Iin = n - 1 := by
    dsimp [Iin]; rw [Fintype.card_subtype, card_filter_in_eq, ← hcd]; omega
  have hLin_card : Fintype.card Lin = n := by
    rw [card_compl_adj_eq (D.Adj v) v (hD.isLoopless.not_adj_self v), hcardV_eq]
    change 2 * n - 1 - Fintype.card Vout = n; rw [hVout_card]; omega
  have hLout_card : Fintype.card Lout = n := by
    rw [card_compl_adj_eq (fun w ↦ D.Adj w v) v (hD.isLoopless.not_adj_self v), hcardV_eq]
    change 2 * n - 1 - Fintype.card Iin = n; rw [hIin_card]; omega
  let eOut : Iin ≃ Vout := Fintype.equivOfCardEq (by rw [hIin_card, hVout_card])
  let eIn : Lout ≃ Lin := Fintype.equivOfCardEq (by rw [hLout_card, hLin_card])
  let σEqv : V ≃ V :=
    { toFun := fun w ↦ if hw : w = v then v else
        if hi : D.Adj w v then (eOut ⟨w, hi⟩).1 else (eIn ⟨w, hw, hi⟩).1
      invFun := fun w ↦ if hw : w = v then v else
        if ho : D.Adj v w then (eOut.symm ⟨w, ho⟩).1 else (eIn.symm ⟨w, hw, ho⟩).1
      left_inv := fun w ↦ by
        by_cases hw : w = v <;> [subst hw; by_cases hi : D.Adj w v]
        · simp
        · simp [hw, hi, (hD.isLoopless.ne_of_adj (eOut ⟨w, hi⟩).2).symm, (eOut ⟨w, hi⟩).2]
        · have h2 := (eIn ⟨w, hw, hi⟩).2; simp [hw, hi, h2.1, h2.2]
      right_inv := fun w ↦ by
        by_cases hw : w = v <;> [subst hw; by_cases ho : D.Adj v w]
        · simp
        · simp [hw, ho, hD.isLoopless.ne_of_adj (eOut.symm ⟨w, ho⟩).2, (eOut.symm ⟨w, ho⟩).2]
        · have h2 := (eIn.symm ⟨w, hw, ho⟩).2; simp [hw, ho, h2.1, h2.2] }
  have hσ_v : σEqv v = v := by simp [σEqv]
  have hσ_Iin : ∀ {w : V} (hw : D.Adj w v), σEqv w = (eOut ⟨w, hw⟩).1 := fun {w} hw ↦ by
    simp [σEqv, hD.isLoopless.ne_of_adj hw, hw]
  have hσ_Lout : ∀ {w : V} (hw1 : w ≠ v) (hw2 : ¬ D.Adj w v), σEqv w = (eIn ⟨w, hw1, hw2⟩).1 :=
    fun hw1 hw2 ↦ by simp [σEqv, hw1, hw2]
  have her_v : ∀ h : (D.eraseArc u u₁).Copy T, h v = xn := fun h ↦ by
    have hout : (D.eraseArc u u₁).outDegree v = n - 1 := by
      rw [outDegree_def, show (D.eraseArc u u₁).outNeighborSet v = D.outNeighborSet v from by
        ext w; simp [eraseArc_adj, huv_ne.symm], ← outDegree_def]; omega
    have hin : (D.eraseArc u u₁).inDegree v = n - 1 := by
      rw [inDegree_def, show (D.eraseArc u u₁).inNeighborSet v = D.inNeighborSet v from by
        ext w; simp [eraseArc_adj, hu₁.1.symm], ← inDegree_def]; omega
    exact revTour_half_uniq_center hn3 hk_lt (h v)
      (by have h0 := h.outDegree_le v; dsimp only [T] at h0; omega)
      (by have h0 := h.inDegree_le v; dsimp only [T] at h0; omega)
  have her_out : ∀ {w : V}, D.Adj v w → (D.eraseArc u u₁).Adj v w := fun hw ↦ by
    rw [eraseArc_adj]; exact ⟨hw, fun ⟨h1, _⟩ ↦ huv_ne h1.symm⟩
  have her_Lin_lt : ∀ (h : (D.eraseArc u u₁).Copy T) {z : V},
      z ≠ v → ¬ D.Adj v z → (h z).val < n := fun h z hzv hnz ↦ by
    have hbij : Function.Bijective (fun w : Vout ↦
        (⟨h w.1, (revTour_half_adj_center hn3 hk_lt (h w.1)).1.mp (by
          have ha := h.map_adj (her_out w.2); rw [her_v h] at ha; exact ha)⟩ :
          {y : Fin (2 * n) // n < y.val})) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ hab ↦ Subtype.ext (h.injective (congrArg Subtype.val hab)),
          by rw [hVout_card, hcard_gt]⟩
    by_contra hge
    rcases (by omega : n < (h z).val ∨ (h z).val = n) with hgt | heq
    · obtain ⟨w, hw⟩ := hbij.2 ⟨h z, hgt⟩; exact hnz ((h.injective (congrArg Subtype.val hw)) ▸ w.2)
    · exact hzv (h.injective ((Fin.ext heq).trans (her_v h).symm))
  let Φ : (D.eraseArc u u₁).Copy T → D.reverse.Copy T := fun h ↦
    { toHom := ⟨fun w ↦ h (σEqv w), fun {p q} hpq ↦ by
        rw [reverse_adj] at hpq
        rcases doubleStar_case1_a2_arc hds hin_u hout_u hu₁ hpq with
          ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hvq⟩ | ⟨hp, hpv⟩
        · rw [hp, hq]
          have hnot1 := ((doubleStar_leaf_info hds hu₁_ne_u hu₁.1).2.1 hu₁.2).2.2.2.2
          have h1 := (eIn ⟨u₁, hu₁.1, hnot1⟩).2
          have hlt1 : (h (σEqv u₁)).val < n := by
            rw [hσ_Lout hu₁.1 hnot1]; exact her_Lin_lt h h1.1 h1.2
          have hgt2 : n < (h (σEqv u)).val := by
            rw [hσ_Iin huvD]; refine (revTour_half_adj_center hn3 hk_lt _).1.mp ?_
            have ha := h.map_adj (her_out (eOut ⟨u, huvD⟩).2); rwa [her_v h] at ha
          rw [revTour_adj h0k hk_lt]; exact .inr ⟨fun ⟨_, hb⟩ ↦ by omega, by omega⟩
        · rw [hp, hq, hσ_v, hσ_Iin huvD]; exact h.map_adj (her_out (eOut ⟨u, huvD⟩).2)
        · rw [hq, hσ_v]; have hpv' : p ≠ v := (hD.isLoopless.ne_of_adj hvq).symm
          have hnpv : ¬ D.Adj p v := hD.not_adj_symm hvq; rw [hσ_Lout hpv' hnpv, her_v h]
          exact (revTour_half_adj_center hn3 hk_lt _).2.mpr
            (her_Lin_lt h (eIn ⟨p, hpv', hnpv⟩).2.1 (eIn ⟨p, hpv', hnpv⟩).2.2)
        · rw [hp, hσ_v, hσ_Iin hpv]; exact h.map_adj (her_out (eOut ⟨q, hpv⟩).2)⟩
      injective' := h.injective.comp σEqv.injective }
  have : Finite (D.reverse.Copy T) := finite_copy _ _
  rw [ismCount_def, ismCount_def]
  exact Nat.card_le_card_of_injective Φ fun h₁ h₂ heq ↦
    Copy.ext fun w ↦ by simpa [Φ] using DFunLike.congr_fun heq (σEqv.symm w)

private lemma doubleStar_case1_a2_rev_pos [Fintype V] {D : Digraph V} {u v u₁ : V}
    (hds : IsDoubleStar D u v) (hin_u : D.inDegree u = 0) (hout_u : D.outDegree u = 2)
    (hcd : D.outDegree v = D.inDegree v) {n : ℕ} (hn_eq : n = D.outDegree v + 1)
    (hn3 : 3 ≤ n) (hk_lt : n - 1 < 2 * n) (hcardV_eq : Fintype.card V = 2 * n)
    (hu₁ : u₁ ≠ v ∧ D.Adj u u₁) :
    0 < D.reverse.ismCount (revTour (2 * n) (n - 1) hk_lt) := by
  classical
  have hD := hds.1; have huvD := hds.2.1
  have hu₁_ne_u : u₁ ≠ u := (hD.isLoopless.ne_of_adj hu₁.2).symm
  have h0k : 0 < n - 1 := by omega
  have hIin_card : Fintype.card {w : V // D.Adj w v} = n - 1 := by
    rw [Fintype.card_subtype, card_filter_in_eq, ← hcd]; omega
  have hLout_card : Fintype.card {w : V // w ≠ v ∧ ¬ D.Adj w v} = n := by
    rw [card_compl_adj_eq (fun w ↦ D.Adj w v) v (hD.isLoopless.not_adj_self v),
      hcardV_eq, hIin_card]; omega
  let rank : V → ℕ := fun w ↦ if w = v then 1 else if D.Adj w v then 2 else 0
  obtain ⟨g0Eqv, hg0_lt, hg0_u⟩ := exists_equiv_fin_of_rank rank hcardV_eq
  have hrv : rank v = 1 := by simp [rank]
  have hg0_v : (g0Eqv v).val = n := by
    rw [hg0_u v (fun w hw ↦ by rw [hrv] at hw; dsimp [rank] at hw; split_ifs at hw <;> omega)]
    have hf : Finset.univ.filter (fun w ↦ rank w < rank v) =
        Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ D.Adj w v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrv]
      dsimp [rank]; split_ifs <;> simp_all
    rw [hf, ← Fintype.card_subtype]; exact hLout_card
  have hg0_gt : ∀ {w : V}, D.Adj w v → n < (g0Eqv w).val := fun {w} hw ↦ by
    have := hg0_lt v w (by dsimp [rank]; simp [hD.isLoopless.ne_of_adj hw, hw])
    rwa [hg0_v] at this
  have hg0_lt_v : ∀ {w : V}, w ≠ v → ¬ D.Adj w v → (g0Eqv w).val < n := fun {w} hw1 hw2 ↦ by
    have := hg0_lt w v (by dsimp [rank]; simp [hw1, hw2]); rwa [hg0_v] at this
  let g0 : D.reverse.Copy (revTour (2 * n) (n - 1) hk_lt) :=
    { toHom := ⟨g0Eqv, fun {p q} hpq ↦ by
        rw [reverse_adj] at hpq; rw [revTour_adj h0k hk_lt]
        rcases doubleStar_case1_a2_arc hds hin_u hout_u hu₁ hpq with
          ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hvq⟩ | ⟨hp, hpv⟩
        · rw [hp, hq]
          have hnot1 := ((doubleStar_leaf_info hds hu₁_ne_u hu₁.1).2.1 hu₁.2).2.2.2.2
          have h1 := hg0_lt_v hu₁.1 hnot1; have h2 := hg0_gt huvD
          exact .inr ⟨fun ⟨_, hb⟩ ↦ by omega, by omega⟩
        · rw [hp, hq, hg0_v]; have h2 := hg0_gt huvD; exact .inr ⟨fun ⟨h1, _⟩ ↦ by omega, h2⟩
        · rw [hq, hg0_v]; have h1 := hg0_lt_v (hD.isLoopless.ne_of_adj hvq).symm
            (hD.not_adj_symm hvq); exact .inr ⟨fun ⟨_, hb⟩ ↦ by omega, h1⟩
        · rw [hp, hg0_v]; have h2 := hg0_gt hpv; exact .inr ⟨fun ⟨h1, _⟩ ↦ by omega, h2⟩⟩
      injective' := g0Eqv.injective }
  rw [ismCount_def, Nat.card_pos_iff]; exact ⟨⟨g0⟩, finite_copy _ _⟩

private lemma doubleStar_case1_a2 [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) (hin_u : D.inDegree u = 0)
    (hout_u : D.outDegree u = 2) (hmax : 3 ≤ max (D.totalDegree u) (D.totalDegree v)) :
    False := by
  classical
  have huvD := hds.2.1; have hss := doubleStar_source_sink_eq hci hds
  have htu : D.totalDegree u = 2 := by rw [totalDegree_def, hout_u, hin_u]
  have htv_sum := totalDegree_def D v; have hdv : 3 ≤ D.totalDegree v := by omega
  have hout_v_ne : D.outDegree v ≠ 0 := fun h0 ↦ by
    simp only [hin_u, ↓reduceIte, hout_u, h0, add_zero] at hss
    have := two_mul_lt_two_pow (by omega : 3 ≤ D.inDegree v); omega
  simp only [hin_u, ↓reduceIte, hout_u, hout_v_ne, zero_add] at hss
  have hcd : D.outDegree v = D.inDegree v := by have := inDegree_pos_of_adj huvD; omega
  set n := D.outDegree v + 1; have hn3 : 3 ≤ n := by omega
  have hn_eq : n = D.outDegree v + 1 := rfl
  have hk_lt : n - 1 < 2 * n := by omega
  obtain ⟨hc1, _, _, _, hcardV⟩ := doubleStar_degree_cards hds
  have hcardV_eq : Fintype.card V = 2 * n := by rw [hcardV, hout_u, hin_u, ← hcd]; omega
  have h1' : Fintype.card {w : V // w ≠ v ∧ D.Adj u w} = 1 := by rw [hc1, hout_u]
  obtain ⟨⟨u₁, hu₁⟩⟩ := Fintype.card_pos_iff.mp (by rw [h1']; decide : 0 < Fintype.card _)
  have hle1 := doubleStar_case1_a2_two_mul_le hds hin_u hout_u hcd hn_eq hn3 hk_lt hu₁
  have hle2 := doubleStar_case1_a2_erase_le_rev hds hin_u hout_u hcd hn_eq hn3 hk_lt hcardV_eq hu₁
  have hpos := doubleStar_case1_a2_rev_pos hds hin_u hout_u hcd hn_eq hn3 hk_lt hcardV_eq hu₁
  have heq := hci.ismCount_eq (revTour_isTournament hk_lt); omega

private lemma doubleStar_case1_poly [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) (hin_u : D.inDegree u = 0)
    (hout_v : 0 < D.outDegree v) (hout_u : 3 ≤ D.outDegree u)
    (hc : 2 ≤ D.inDegree v ∨ (D.inDegree v = 1 ∧ D.outDegree u ≤ D.outDegree v)) : False := by
  classical
  have hss := doubleStar_source_sink_eq hci hds
  have hout_v_ne : D.outDegree v ≠ 0 := by omega
  simp only [hin_u, ↓reduceIte, hout_v_ne, zero_add] at hss
  have htu : D.totalDegree u = D.outDegree u := by rw [totalDegree_def, hin_u, add_zero]
  have htv : D.totalDegree v = D.outDegree v + D.inDegree v := totalDegree_def D v
  have hgap : D.totalDegree u + 2 ≤ D.totalDegree v := by
    rcases hc with hd2 | ⟨hd1, hle⟩
    · have h4 := four_mul_le_two_pow_add_four hout_u; omega
    · have hne3 : D.outDegree u ≠ 3 := fun h3 ↦ by rw [h3, hd1] at hss; omega
      have ha4 : 4 ≤ D.outDegree u := by omega
      have h2 := two_mul_le_two_pow_sub_one ha4
      have hpow_eq : 2 ^ D.outDegree u = 2 * 2 ^ (D.outDegree u - 1) := by
        rw [← pow_succ', show D.outDegree u - 1 + 1 = D.outDegree u by omega]
      rw [hd1] at hss; omega
  have hmax_eq : maxTotalDegree D = D.totalDegree v := by
    refine le_antisymm ?_ (totalDegree_le_maxTotalDegree D v)
    rw [maxTotalDegree_le_iff]; intro w
    by_cases hwu : w = u <;> [subst hwu; by_cases hwv : w = v] <;>
      first | omega | (subst hwv; exact le_rfl) | (have h1 := (hds.2.2.2.2 w hwu hwv).1; omega)
  have hpos : 0 < maxTotalDegree D := by rw [hmax_eq]; omega
  have hfilter_max : Finset.univ.filter (fun w ↦ D.totalDegree w = maxTotalDegree D) = {v} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hmax_eq.symm⟩
    by_contra hwv; by_cases hwu : w = u
    · subst hwu; omega
    · have h1 := (hds.2.2.2.2 w hwu hwv).1; omega
  have hfilter_sub :
      Finset.univ.filter (fun w ↦ D.totalDegree w = maxTotalDegree D - 1) = ∅ := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hw; by_cases hwv : w = v <;> [subst hwv; by_cases hwu : w = u] <;>
      first | omega | (subst hwu; omega) | (have h1 := (hds.2.2.2.2 w hwu hwv).1; omega)
  rcases Nat.even_or_odd (maxTotalDegree D) with hev | hodd
  · have hsum := isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_even hci hpos hev
    rw [maxOddTotalDegree_eq_sub_one_of_even hev, hfilter_max, hfilter_sub, Finset.sum_singleton,
      Finset.sum_empty, add_zero, (coeff_maxOddTotalDegree_even_summand_eq _ _).2] at hsum
    have hdiff : (D.outDegree v : ℤ) - D.inDegree v = 0 := by
      rcases mul_eq_zero.mp hsum with hneg | hdiff
      · exact absurd hneg (pow_ne_zero _ (by norm_num))
      · exact hdiff
    have hveq : D.outDegree v = D.inDegree v := by omega
    rw [hveq] at hss; have hlt := two_mul_lt_two_pow hout_u; omega
  · have hsum := isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_odd hci hodd
    rw [maxOddTotalDegree_eq_maxTotalDegree_of_odd hodd, hfilter_max, Finset.sum_singleton] at hsum
    rcases (-1 : ℤ) ^ D.inDegree v with _ | _ <;> simp_all

private lemma doubleStar_case1_figTwo [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) (hin_u : D.inDegree u = 0)
    (hout_u : 3 ≤ D.outDegree u) (hin_v : D.inDegree v = 1)
    (hout_v_lt : D.outDegree v < D.outDegree u) :
    Nonempty (D.Iso (bridgeMirror (orientedStar 2 2) none)) := by
  classical
  have hD := hds.1; have huvD := hds.2.1; have hss := doubleStar_source_sink_eq hci hds
  have hout_v_pos : 0 < D.outDegree v := by
    have hlt := two_mul_lt_two_pow hout_u
    by_contra h0; have h0' : D.outDegree v = 0 := by omega
    simp only [hin_u, ↓reduceIte, h0', hin_v] at hss
    have hle : 2 ^ D.outDegree u ≤ 2 ^ D.inDegree v + 2 * (D.outDegree u - 1) := by omega
    rw [hin_v] at hle; omega
  have hout_v_ne : D.outDegree v ≠ 0 := by omega
  simp only [hin_u, ↓reduceIte, hout_v_ne, hin_v, zero_add] at hss
  have ha3 : D.outDegree u = 3 := by
    by_contra hne; have h4 := four_mul_sub_two_le_two_pow (by omega : 4 ≤ D.outDegree u); omega
  have hc2 : D.outDegree v = 2 := by rw [ha3] at hss; omega
  obtain ⟨hc1, _, hc3, _, hcardV⟩ := doubleStar_degree_cards hds
  let eU : Fin 2 ≃ {w : V // w ≠ v ∧ D.Adj u w} := Fintype.equivOfCardEq (by simp [hc1, ha3])
  let eV : Fin 2 ≃ {w : V // D.Adj v w} := Fintype.equivOfCardEq (by simp [hc3, hc2])
  have hnot_vu : ¬ D.Adj v u := hD.not_adj_symm huvD
  have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huvD
  let toFun : Option (Fin 2) ⊕ Option (Fin 2) → V := fun
    | .inl none => u | .inl (some j) => (eU j).1
    | .inr none => v | .inr (some j) => (eV j).1
  have hdisj_UV : ∀ (i j : Fin 2), (eU i).1 ≠ (eV j).1 := fun i j hab ↦ by
    have h1 := (eU i).2; have hwu : (eU i).1 ≠ u := (hD.isLoopless.ne_of_adj h1.2).symm
    exact (doubleStar_leaf_info hds hwu h1.1).2.1 h1.2 |>.2.2.2.1 (hab ▸ (eV j).2)
  have hinj : Function.Injective toFun := fun a b hab ↦ by
    rcases a with (_ | i) | (_ | i) <;> rcases b with (_ | j) | (_ | j)
    · rfl
    · change u = (eU j).1 at hab; have h1 := (eU j).2.2; rw [← hab] at h1
      exact (hD.isLoopless.not_adj_self u h1).elim
    · change u = v at hab; exact (huv_ne hab).elim
    · change u = (eV j).1 at hab; have h1 := (eV j).2; rw [← hab] at h1
      exact (hnot_vu h1).elim
    · change (eU i).1 = u at hab; have h1 := (eU i).2.2; rw [hab] at h1
      exact (hD.isLoopless.not_adj_self u h1).elim
    · change (eU i).1 = (eU j).1 at hab
      exact congrArg (Sum.inl ∘ some) (eU.injective (Subtype.ext hab))
    · change (eU i).1 = v at hab; exact ((eU i).2.1 hab).elim
    · change (eU i).1 = (eV j).1 at hab; exact (hdisj_UV i j hab).elim
    · change v = u at hab; exact (huv_ne hab.symm).elim
    · change v = (eU j).1 at hab; exact ((eU j).2.1 hab.symm).elim
    · rfl
    · change v = (eV j).1 at hab; have h1 := (eV j).2; rw [← hab] at h1
      exact (hD.isLoopless.not_adj_self v h1).elim
    · change (eV i).1 = u at hab; have h1 := (eV i).2; rw [hab] at h1
      exact (hnot_vu h1).elim
    · change (eV i).1 = (eU j).1 at hab; exact (hdisj_UV j i hab.symm).elim
    · change (eV i).1 = v at hab; have h1 := (eV i).2; rw [hab] at h1
      exact (hD.isLoopless.not_adj_self v h1).elim
    · change (eV i).1 = (eV j).1 at hab
      exact congrArg (Sum.inr ∘ some) (eV.injective (Subtype.ext hab))
  have hcard_eq : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = Fintype.card V := by
    rw [hcardV, ha3, hin_u, hc2, hin_v]; decide
  let eqv : Option (Fin 2) ⊕ Option (Fin 2) ≃ V :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard_eq⟩)
  have hfwd : ∀ {x y : Option (Fin 2) ⊕ Option (Fin 2)},
      (bridgeMirror (orientedStar 2 2) none).Adj x y → D.Adj (eqv x) (eqv y) := by
    intro x y hxy
    rcases x with (_ | i) | (_ | i) <;> rcases y with (_ | j) | (_ | j)
    all_goals simp only [bridgeMirror_adj_inl_inl, bridgeMirror_adj_inl_inr,
      bridgeMirror_adj_inr_inl, bridgeMirror_adj_inr_inr, orientedStar_adj_none_none,
      orientedStar_adj_none_some, orientedStar_adj_some_none, orientedStar_adj_some_some,
      reduceCtorEq, false_and, and_false] at hxy
    all_goals first
      | exact (eU j).2.2 | exact huvD | exact (eV j).2
      | exact absurd hxy (by have := i.isLt; omega)
  have hcard_in_v : Fintype.card {z : V // D.Adj z v} = 1 := by
    rw [Fintype.card_subtype, card_filter_in_eq, hin_v]
  have hsub_in_v : Subsingleton {z : V // D.Adj z v} :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard_in_v])
  have harc_D : D.arcCount = 5 := by
    rw [← sum_outDegree_eq_arcCount]
    have hsum : ∀ w : V, D.outDegree w = (if w = u then 3 else 0) + (if w = v then 2 else 0) :=
      fun w ↦ by
      by_cases hwu : w = u <;> [subst hwu; by_cases hwv : w = v]
      · simp [huv_ne, ha3]
      · subst hwv; simp [hwu, hc2]
      · simp only [hwu, ↓reduceIte, hwv, add_zero]
        rcases (hds.2.2.2.2 w hwu hwv).2.2 with (huw | hwu_a) | (hvw | hwv_a)
        · exact ((doubleStar_leaf_info hds hwu hwv).2.1 huw).2.1
        · exact absurd (inDegree_pos_of_adj hwu_a) (by omega)
        · exact ((doubleStar_leaf_info hds hwu hwv).2.2.2.1 hvw).2.1
        · have hv_in_uniq : ∀ z : V, D.Adj z v → z = u := fun z hzv ↦
            congrArg Subtype.val (@Subsingleton.elim _ hsub_in_v ⟨z, hzv⟩ ⟨u, huvD⟩)
          exact (hwu (hv_in_uniq w hwv_a)).elim
    simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have harc_M : (bridgeMirror (orientedStar 2 2) none).arcCount = 5 := by
    rw [bridgeMirror_def, arcCount_insertArc_of_not_adj (sum_adj_inl_inr _ _ none none),
      arcCount_sum]
    have h2 : (orientedStar 2 2).arcCount = 2 := by rw [arcCount_eq_card_filter]; decide
    omega
  let S_M := Finset.univ.filter (fun p : (Option (Fin 2) ⊕ Option (Fin 2)) × _ ↦
    (bridgeMirror (orientedStar 2 2) none).Adj p.1 p.2)
  let S_D := Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2)
  have hS_sub : S_M.image (Prod.map eqv eqv) ⊆ S_D := by
    rintro ⟨a, b⟩ hab; obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp hab
    have hpr := Prod.ext_iff.mp heq; simp only [Prod.map_fst, Prod.map_snd] at hpr
    rw [← hpr.1, ← hpr.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd (Finset.mem_filter.mp hxy).2⟩
  have hS_card : S_D.card ≤ (S_M.image (Prod.map eqv eqv)).card := by
    rw [Finset.card_image_of_injective _ (eqv.injective.prodMap eqv.injective)]
    have hSM : S_M.card = (bridgeMirror (orientedStar 2 2) none).arcCount := by
      convert (bridgeMirror (orientedStar 2 2) none).arcCount_eq_card_filter.symm
    have hSD : S_D.card = D.arcCount := by convert D.arcCount_eq_card_filter.symm
    omega
  have hS_eq := Finset.eq_of_subset_of_card_le hS_sub hS_card
  refine ⟨⟨eqv.symm, fun {a b} ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := eqv.surjective a; obtain ⟨y, rfl⟩ := eqv.surjective b
  simp only [Equiv.symm_apply_apply]; refine ⟨hfwd, fun hadj ↦ ?_⟩
  obtain ⟨⟨x', y'⟩, hx'y', heqp⟩ := Finset.mem_image.mp
    (hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩ :
      (eqv x, eqv y) ∈ S_M.image (Prod.map eqv eqv))
  have hpr := Prod.ext_iff.mp heqp; simp only [Prod.map_fst, Prod.map_snd] at hpr
  rw [← eqv.injective hpr.1, ← eqv.injective hpr.2]; exact (Finset.mem_filter.mp hx'y').2

private lemma doubleStar_case1_left [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) (hmax : 3 ≤ max (D.totalDegree u) (D.totalDegree v))
    (hin_u : D.inDegree u = 0) (hout_v : 0 < D.outDegree v) :
    Nonempty (D.Iso (bridgeMirror (orientedStar 2 2) none)) := by
  have htu : D.totalDegree u = D.outDegree u := by rw [totalDegree_def, hin_u, add_zero]
  have ha2 : 2 ≤ D.outDegree u := by have := hds.2.2.1; omega
  rcases eq_or_lt_of_le ha2 with ha_eq2 | ha_ge3
  · exact (doubleStar_case1_a2 hci hds hin_u ha_eq2.symm hmax).elim
  · have hin_v_pos : 1 ≤ D.inDegree v := inDegree_pos_of_adj hds.2.1
    by_cases hc : 2 ≤ D.inDegree v ∨ (D.inDegree v = 1 ∧ D.outDegree u ≤ D.outDegree v)
    · exact (doubleStar_case1_poly hci hds hin_u hout_v ha_ge3 hc).elim
    · exact doubleStar_case1_figTwo hci hds hin_u ha_ge3 (by omega) (by omega)

private def revCopyToLin [Fintype V] {D : Digraph V} {u v : V}
    (hds : IsDoubleStar D u v) {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (hk_le : k ≤ D.outDegree v) (g : D.reverse.Copy (revTour n k hkn)) :
    D.reverse.Copy (linTour n) :=
  let hk0 : 0 < k := by omega
  have hgv : k < (g v).val := by
    have hle := g.inDegree_le v; rw [inDegree_reverse, revTour_inDegree hk0 hkn] at hle
    by_contra hnot; by_cases h0 : (g v).val = 0
    · rw [h0] at hle; simp at hle; omega
    · by_cases hkv : (g v).val = k
      · rw [hkv] at hle; simp only [show k ≠ 0 by omega, ↓reduceIte] at hle; omega
      · simp only [h0, hkv, ↓reduceIte] at hle; omega
  have hgu : k < (g u).val := by
    have hadj := g.map_adj (show D.reverse.Adj v u from hds.2.1)
    rw [revTour_adj hk0 hkn] at hadj; rcases hadj with ⟨_, _⟩ | ⟨_, hlt⟩ <;> omega
  { toHom := ⟨g, fun {p q} hpq ↦ by
      have hgpq := g.map_adj hpq; rw [revTour_adj hk0 hkn] at hgpq; rw [reverse_adj] at hpq
      rcases doubleStar_adj_cases hds hpq with
        ⟨rfl, rfl⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
      rcases hgpq with ⟨_, _⟩ | ⟨_, hlt'⟩ <;> first | omega | (rw [linTour_adj]; exact hlt')⟩
    injective' := g.injective }

private lemma revCopyToLin_injective [Fintype V] {D : Digraph V} {u v : V}
    (hds : IsDoubleStar D u v) {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) (hk_le : k ≤ D.outDegree v) :
    Function.Injective (revCopyToLin hds hk2 hkn hk_le) := fun _ _ h ↦
  Copy.ext fun x ↦ DFunLike.congr_fun h x

private lemma doubleStar_case3_ge_two [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) (hb2 : 2 ≤ D.inDegree u)
    (hbc : D.inDegree u < D.outDegree v) : False := by
  classical
  have hD := hds.1; have huvD := hds.2.1; have hss := doubleStar_source_sink_eq hci hds
  have hout_u : 1 ≤ D.outDegree u := outDegree_pos_of_adj huvD
  have hin_v : 1 ≤ D.inDegree v := inDegree_pos_of_adj huvD
  rw [show (if D.inDegree u = 0 then 2 ^ D.outDegree u else 0) = 0 from
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    show (if D.outDegree v = 0 then 2 ^ D.inDegree v else 0) = 0 from
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add, zero_add] at hss
  have hbal_deg : D.inDegree u + D.inDegree v = D.outDegree u + D.outDegree v := by omega
  have hd2 : 2 ≤ D.inDegree v := by omega
  have hcardV := (doubleStar_degree_cards hds).2.2.2.2
  set n := Fintype.card V; set b := D.inDegree u
  have hbn : b < n := by omega
  have hb0 : 0 < b := by omega
  let T := revTour n b hbn; have hT : T.IsTournament := revTour_isTournament hbn
  have hrev_loc : ∀ g : D.reverse.Copy (linTour n), b < (g v).val ∧ b < (g u).val := fun g ↦ by
    have hgv : D.outDegree v ≤ (g v).val := by
      have hle := g.inDegree_le v; rw [inDegree_reverse, linTour_inDegree] at hle; exact hle
    have hgu : (g v).val < (g u).val := (linTour_adj _ _).mp (g.map_adj huvD)
    exact ⟨by omega, by omega⟩
  have : Finite (D.reverse.Copy (linTour n)) := finite_copy _ _
  have : Finite (D.reverse.Copy T) := finite_copy _ _
  have hrev_le : D.reverse.ismCount T ≤ D.reverse.ismCount (linTour n) := by
    rw [ismCount_def, ismCount_def]
    exact Nat.card_le_card_of_injective _ (revCopyToLin_injective hds hb2 hbn (by omega))
  have hrev_ge : D.reverse.ismCount (linTour n) ≤ D.reverse.ismCount T := by
    rw [ismCount_def, ismCount_def]
    refine Nat.card_le_card_of_injective (fun g : D.reverse.Copy (linTour n) ↦
      { toHom := ⟨g, fun {p q} hpq ↦ by
          have hlt := hrev_loc g; have hgpq := (linTour_adj _ _).mp (g.map_adj hpq)
          rw [reverse_adj] at hpq; rw [revTour_adj hb0 hbn]; refine .inr ⟨fun ⟨_, _⟩ ↦ ?_, hgpq⟩
          rcases doubleStar_adj_cases hds hpq with
            ⟨rfl, rfl⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega⟩
        injective' := g.injective }) (fun _ _ h ↦ Copy.ext fun x ↦ DFunLike.congr_fun h x)
  let rank : V → ℕ := fun w ↦
    if D.Adj w u then 0 else if w = u then 1 else if (w ≠ u ∧ D.Adj w v) then 2
    else if w = v then 3 else 4
  have hnot_vu : ¬ D.Adj v u := hD.not_adj_symm huvD
  have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huvD
  have hr_u : rank u = 1 := by simp [rank, hD.isLoopless.not_adj_self]
  have hr_v : rank v = 3 := by simp [rank, hnot_vu, huv_ne.symm, hD.isLoopless.not_adj_self]
  obtain ⟨f0Eqv, hf0_lt, hf0_u⟩ := exists_equiv_fin_of_rank rank rfl
  have hrank_arc : ∀ {p q : V}, D.Adj p q → rank p < rank q := fun {p q} hpq ↦ by
    rcases doubleStar_adj_cases hds hpq with
      ⟨hp, hq⟩ | ⟨hp, hqv, huq⟩ | ⟨hq, _, hpu⟩ | ⟨hp, _, hvq⟩ | ⟨hq, hpu, hpv⟩
    · rw [hp, hq, hr_u, hr_v]; decide
    · rw [hp]; have hqu : q ≠ u := (hD.isLoopless.ne_of_adj huq).symm
      have hl := (doubleStar_leaf_info hds hqu hqv).2.1 huq
      rw [hr_u]; dsimp [rank]; simp [hl.2.2.1, hqu, hl.2.2.2.2, hqv]
    · rw [hq, hr_u]; dsimp [rank]; simp [hpu]
    · rw [hp]; have hqu : q ≠ u := fun h ↦ hnot_vu (h ▸ hvq)
      have hqv : q ≠ v := (hD.isLoopless.ne_of_adj hvq).symm
      have hl := (doubleStar_leaf_info hds hqu hqv).2.2.2.1 hvq
      rw [hr_v]; dsimp [rank]; simp [hl.2.2.2.1, hqu, hl.2.2.2.2, hqv]
    · rw [hq]; have hpv' : p ≠ v := hD.isLoopless.ne_of_adj hpv
      have hl := (doubleStar_leaf_info hds hpu hpv').2.2.2.2 hpv
      rw [hr_v]; dsimp [rank]; simp [hl.2.2.2.1, hpu, hpv]
  have hf0_u_val : (f0Eqv u).val = b := by
    rw [hf0_u u (fun w hw ↦ by
      rw [hr_u] at hw; dsimp [rank] at hw; split_ifs at hw <;> omega)]
    have hf : Finset.univ.filter (fun w ↦ rank w < rank u) =
        Finset.univ.filter (fun w ↦ D.Adj w u) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr_u]
      dsimp [rank]; split_ifs <;> simp_all
    rw [hf, card_filter_in_eq]
  let x0 := f0Eqv.symm ⟨0, by omega⟩
  have hx0_val : (f0Eqv x0).val = 0 := by simp [x0]
  have hx0_adj : D.Adj x0 u := by
    by_contra hnot
    have hgt : rank u < rank x0 := by
      rw [hr_u]; by_cases hx0u : x0 = u
      · rw [hx0u] at hx0_val; omega
      · dsimp [rank]; split_ifs <;> omega
    have := hf0_lt u x0 hgt; omega
  let f0 : D.Copy (linTour n) :=
    { toHom := ⟨f0Eqv, fun hpq ↦ by rw [linTour_adj]; exact hf0_lt _ _ (hrank_arc hpq)⟩
      injective' := f0Eqv.injective }
  have : Finite (D.Copy T) := finite_copy _ _
  have : Finite (D.Copy (linTour n)) := finite_copy _ _
  have hf_strict : D.ismCount T < D.ismCount (linTour n) := by
    rw [ismCount_def, ismCount_def]
    refine nat_card_lt_of_inj_of_notMem (fun f : D.Copy T ↦
      { toHom := ⟨f, fun {p q} hpq ↦ by
          have hf := f.map_adj hpq; rw [revTour_adj hb0 hbn] at hf
          rcases hf with ⟨hpb, hq0⟩ | ⟨_, hlt⟩
          · exfalso; rcases doubleStar_adj_cases hds hpq with
              ⟨hpu, hqv⟩ | ⟨hpu, _, _⟩ | ⟨hqu, _, _⟩ | ⟨hpv, _, _⟩ | ⟨hqv, _, _⟩
            · rw [hqv] at hq0; have hle := f.inDegree_le v
              rw [revTour_inDegree hb0 hbn, hq0] at hle; simp at hle; omega
            · rw [hpu] at hpb; have hle := f.inDegree_le u
              rw [revTour_inDegree hb0 hbn, hpb] at hle; simp [show b ≠ 0 by omega] at hle; omega
            · rw [hqu] at hq0; have hle := f.inDegree_le u
              rw [revTour_inDegree hb0 hbn, hq0] at hle; simp at hle; omega
            · rw [hpv] at hpb; have hu_lt : (f u).val < b := by
                have huv := f.map_adj huvD; rw [revTour_adj hb0 hbn] at huv
                rcases huv with ⟨_, h2⟩ | ⟨_, hlt⟩ <;> [omega; (rw [hpb] at hlt; exact hlt)]
              have hle := f.inDegree_le u; rw [revTour_inDegree hb0 hbn] at hle
              by_cases hu0 : (f u).val = 0
              · rw [hu0] at hle; simp at hle; omega
              · simp [hu0, show (f u).val ≠ b by omega] at hle; omega
            · rw [hqv] at hq0; have hle := f.inDegree_le v
              rw [revTour_inDegree hb0 hbn, hq0] at hle; simp at hle; omega
          · rw [linTour_adj]; exact hlt⟩
        injective' := f.injective })
      (fun f₁ f₂ h ↦ Copy.ext fun x ↦ DFunLike.congr_fun h x) (b := f0) (by
        rintro ⟨f, hf⟩
        have h1 : f x0 = f0 x0 := congrArg (fun g : D.Copy (linTour n) ↦ g x0) hf
        have h2 : f u = f0 u := congrArg (fun g : D.Copy (linTour n) ↦ g u) hf
        have hadj := f.map_adj hx0_adj; rw [h1, h2, revTour_adj hb0 hbn] at hadj
        change (f0Eqv x0).val = b ∧ (f0Eqv u).val = 0 ∨
          ¬ ((f0Eqv x0).val = 0 ∧ (f0Eqv u).val = b) ∧ (f0Eqv x0).val < (f0Eqv u).val at hadj
        omega)
  have heq1 := hci.ismCount_eq hT; have heq2 := linTour_ismCount_eq D n; omega

private lemma doubleStar_case3_one_rev_lt [Fintype V] {D : Digraph V} {u v : V}
    (hds : IsDoubleStar D u v) (hc2 : 2 ≤ D.outDegree v)
    (hcn : D.outDegree v < Fintype.card V) :
    D.reverse.ismCount (revTour (Fintype.card V) (D.outDegree v) hcn) <
      D.reverse.ismCount (linTour (Fintype.card V)) := by
  classical
  have hD := hds.1; have huvD := hds.2.1; have hnot_vu : ¬ D.Adj v u := hD.not_adj_symm huvD
  have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huvD
  set n := Fintype.card V; set c := D.outDegree v; have hc0 : 0 < c := by omega
  let rankR : V → ℕ := fun w ↦
    if D.Adj v w then 0 else if w = v then 1 else if w = u then 3 else if D.Adj w u then 4 else 2
  have hrR_v : rankR v = 1 := by simp [rankR, hD.isLoopless.not_adj_self]
  have hrR_u : rankR u = 3 := by simp [rankR, hnot_vu, huv_ne]
  obtain ⟨g0Eqv, hg0_lt, hg0_v⟩ := exists_equiv_fin_of_rank rankR rfl
  have hrankR_arc : ∀ {p q : V}, D.reverse.Adj p q → rankR p < rankR q := fun {p q} hpq ↦ by
    rw [reverse_adj] at hpq
    rcases doubleStar_adj_cases hds hpq with
      ⟨hq, hp⟩ | ⟨hq, hpv, huq⟩ | ⟨hp, _, hqu⟩ | ⟨hq, _, hvp⟩ | ⟨hp, hqu, hqv⟩
    · rw [hp, hq, hrR_v, hrR_u]; decide
    · rw [hq]; have hpu : p ≠ u := (hD.isLoopless.ne_of_adj huq).symm
      have hl := (doubleStar_leaf_info hds hpu hpv).2.1 huq
      rw [hrR_u]; dsimp [rankR]; simp [hl.2.2.2.1, hpv, hpu, hl.2.2.1]
    · rw [hp]; have hqu' : q ≠ u := hD.isLoopless.ne_of_adj hqu
      have hqv' : q ≠ v := fun h ↦ hnot_vu (h ▸ hqu)
      have hl := (doubleStar_leaf_info hds hqu' hqv').2.2.1 hqu
      rw [hrR_u]; dsimp [rankR]; simp [hl.2.2.2.1, hqv', hqu', hqu]
    · rw [hq, hrR_v]; dsimp [rankR]; simp [hvp]
    · rw [hp]; have hqv' : q ≠ v := hD.isLoopless.ne_of_adj hqv
      have hl := (doubleStar_leaf_info hds hqu hqv').2.2.2.2 hqv
      rw [hrR_v]; dsimp [rankR]; simp [hl.2.2.2.2, hqv', hqu, hl.2.2.2.1]
  have hg0_v_val : (g0Eqv v).val = c := by
    rw [hg0_v v (fun w hw ↦ by rw [hrR_v] at hw; dsimp [rankR] at hw; split_ifs at hw <;> omega)]
    have hf : Finset.univ.filter (fun w ↦ rankR w < rankR v) =
        Finset.univ.filter (fun w ↦ D.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrR_v]
      dsimp [rankR]; split_ifs <;> simp_all
    rw [hf, card_filter_out_eq]
  let y0 := g0Eqv.symm ⟨0, by omega⟩; have hy0_val : (g0Eqv y0).val = 0 := by simp [y0]
  have hy0_adj : D.reverse.Adj y0 v := by
    change D.Adj v y0; by_contra hnot
    have hgt : rankR v < rankR y0 := by
      rw [hrR_v]; by_cases hy0v : y0 = v <;>
        [ (rw [hy0v] at hy0_val; omega); (dsimp [rankR]; split_ifs <;> omega) ]
    have := hg0_lt v y0 hgt; omega
  let g0 : D.reverse.Copy (linTour n) :=
    { toHom := ⟨g0Eqv, fun hpq ↦ by rw [linTour_adj]; exact hg0_lt _ _ (hrankR_arc hpq)⟩
      injective' := g0Eqv.injective }
  have : Finite (D.reverse.Copy (revTour n c hcn)) := finite_copy _ _
  have : Finite (D.reverse.Copy (linTour n)) := finite_copy _ _
  rw [ismCount_def, ismCount_def]
  refine nat_card_lt_of_inj_of_notMem (revCopyToLin hds hc2 hcn le_rfl)
    (revCopyToLin_injective hds hc2 hcn le_rfl) (b := g0) (by
      rintro ⟨g, hg⟩
      have h1 : g y0 = g0 y0 := congrArg (fun k : D.reverse.Copy (linTour n) ↦ k y0) hg
      have h2 : g v = g0 v := congrArg (fun k : D.reverse.Copy (linTour n) ↦ k v) hg
      have hadj := g.map_adj hy0_adj; rw [h1, h2, revTour_adj hc0 hcn] at hadj
      change (g0Eqv y0).val = c ∧ (g0Eqv v).val = 0 ∨
        ¬ ((g0Eqv y0).val = 0 ∧ (g0Eqv v).val = c) ∧ (g0Eqv y0).val < (g0Eqv v).val at hadj
      omega)

private lemma doubleStar_case3_one_fv_ge [Fintype V] {D : Digraph V} {u v x₀ : V}
    (hds : IsDoubleStar D u v) (hx₀ : D.Adj x₀ u) (hnot_x0_v : ¬ D.Adj x₀ v)
    (hcd : D.outDegree v ≤ D.inDegree v) (f : D.Copy (linTour (Fintype.card V))) :
    D.outDegree v + 1 ≤ (f v).val := by
  classical
  have hD := hds.1; have huvD := hds.2.1; have hx₀_ne_u : x₀ ≠ u := hD.isLoopless.ne_of_adj hx₀
  have hin_v : 1 ≤ D.inDegree v := inDegree_pos_of_adj huvD
  let S : Finset V := insert x₀ (insert u (Finset.univ.filter (fun w ↦ w ≠ u ∧ D.Adj w v)))
  have hS_sub : S.image f ⊆
      Finset.univ.filter (fun y : Fin (Fintype.card V) ↦ y.val < (f v).val) := by
    intro y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | rfl | ⟨_, hwv⟩
    · have := (linTour_adj _ _).mp (f.map_adj hx₀)
      have := (linTour_adj _ _).mp (f.map_adj huvD); omega
    · exact (linTour_adj _ _).mp (f.map_adj huvD)
    · exact (linTour_adj _ _).mp (f.map_adj hwv)
  have hcard_lt_fv : #{y : Fin (Fintype.card V) | y.val < (f v).val} = (f v).val := by
    rw [← Fintype.card_subtype]; exact card_fin_lt (f v).isLt.le
  have hS_card : S.card = D.inDegree v + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hx₀_ne_u, hnot_x0_v]),
      Finset.card_insert_of_notMem (by simp)]
    have h4 := (doubleStar_degree_cards hds).2.2.2.1; rw [← Fintype.card_subtype, h4]; omega
  have hle := Finset.card_le_card hS_sub
  rw [Finset.card_image_of_injective _ f.injective, hS_card, hcard_lt_fv] at hle; omega

private lemma doubleStar_case3_one_fwd_le [Fintype V] {D : Digraph V} {u v x₀ : V}
    (hds : IsDoubleStar D u v) (hc2 : 2 ≤ D.outDegree v)
    (hcd : D.outDegree v ≤ D.inDegree v) (hcn : D.outDegree v < Fintype.card V)
    (hx₀ : D.Adj x₀ u) (hx₀_uniq : ∀ w : V, D.Adj w u → w = x₀) :
    D.ismCount (linTour (Fintype.card V)) ≤
      D.ismCount (revTour (Fintype.card V) (D.outDegree v) hcn) := by
  classical
  have hD := hds.1; have hx₀_ne_u : x₀ ≠ u := hD.isLoopless.ne_of_adj hx₀
  have hx₀_ne_v : x₀ ≠ v := fun h ↦ hD.not_adj_symm hds.2.1 (h ▸ hx₀)
  have hnot_x0_v : ¬ D.Adj x₀ v :=
    (doubleStar_leaf_info hds hx₀_ne_u hx₀_ne_v).2.2.1 hx₀ |>.2.2.2.2
  set n := Fintype.card V; set c := D.outDegree v; have hc0 : 0 < c := by omega
  have hfv_ge : ∀ f : D.Copy (linTour n), c + 1 ≤ (f v).val := fun f ↦
    doubleStar_case3_one_fv_ge hds hx₀ hnot_x0_v hcd f
  let T := revTour n c hcn
  let cFin : Fin n := ⟨c, hcn⟩; let zeroFin : Fin n := ⟨0, by omega⟩
  let Φ : D.Copy (linTour n) → D.Copy T := fun f ↦
    if hf0c : (f x₀).val = 0 ∧ (f u).val = c then
      { toHom := ⟨fun w ↦ Equiv.swap zeroFin cFin (f w), fun {p q} hpq ↦ by
          have hfpq := (linTour_adj _ _).mp (f.map_adj hpq); have hfv := hfv_ge f
          have hfu : f u = cFin := Fin.ext hf0c.2; have hfx0 : f x₀ = zeroFin := Fin.ext hf0c.1
          have hsw_v : Equiv.swap zeroFin cFin (f v) = f v := Equiv.swap_apply_of_ne_of_ne
            (Fin.ext_iff.ne.mpr (by omega)) (Fin.ext_iff.ne.mpr (by omega))
          have hsw_gt : ∀ {z : V}, c < (f z).val → Equiv.swap zeroFin cFin (f z) = f z :=
            fun {z} hz ↦ Equiv.swap_apply_of_ne_of_ne (Fin.ext_iff.ne.mpr (by omega))
              (Fin.ext_iff.ne.mpr (by omega))
          rcases doubleStar_adj_cases hds hpq with
            ⟨rfl, rfl⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, hpu⟩ | ⟨rfl, _, _⟩ | ⟨rfl, hpu, hpv⟩
          · rw [hfu, Equiv.swap_apply_right, hsw_v, revTour_adj hc0 hcn]
            exact .inr ⟨fun ⟨_, h⟩ ↦ by omega, by omega⟩
          · have hfq : c < (f q).val := by rw [← hf0c.2]; exact hfpq
            rw [hfu, Equiv.swap_apply_right, hsw_gt hfq, revTour_adj hc0 hcn]
            exact .inr ⟨fun ⟨_, h⟩ ↦ by omega, by omega⟩
          · obtain rfl : p = x₀ := hx₀_uniq p hpu
            rw [hfx0, hfu, Equiv.swap_apply_left, Equiv.swap_apply_right, revTour_adj hc0 hcn]
            exact .inl ⟨rfl, rfl⟩
          · rw [hsw_v, hsw_gt (by omega), revTour_adj hc0 hcn]
            exact .inr ⟨fun ⟨h, _⟩ ↦ by omega, hfpq⟩
          · have hsw_p : Equiv.swap zeroFin cFin (f p) = f p := Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ (fun h' : p = x₀ ↦ hnot_x0_v (h' ▸ hpv)) (f.injective (h.trans hfx0.symm)))
              (fun h ↦ hpu (f.injective (h.trans hfu.symm)))
            rw [hsw_p, hsw_v, revTour_adj hc0 hcn]; exact .inr ⟨fun ⟨_, h⟩ ↦ by omega, hfpq⟩⟩
        injective' := fun _ _ hab ↦ f.injective ((Equiv.swap zeroFin cFin).injective hab) }
    else
      { toHom := ⟨f, fun {p q} hpq ↦ by
          have hfpq := (linTour_adj _ _).mp (f.map_adj hpq); have hfv := hfv_ge f
          have hfu_pos : 0 < (f u).val := by have := (linTour_adj _ _).mp (f.map_adj hx₀); omega
          rw [revTour_adj hc0 hcn]; refine .inr ⟨fun ⟨hp0, hqc⟩ ↦ hf0c ?_, hfpq⟩
          rcases doubleStar_adj_cases hds hpq with
            ⟨rfl, rfl⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, hpu⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
          first | omega | exact ⟨(hx₀_uniq p hpu) ▸ hp0, hqc⟩⟩
        injective' := f.injective }
  have hΦ_inj : Function.Injective Φ := by
    have hsw : ∀ {f : D.Copy (linTour n)} (h : (f x₀).val = 0 ∧ (f u).val = c),
        Φ f x₀ = cFin ∧ Φ f u = zeroFin := fun {f} h ↦ by
      have hfx : f x₀ = zeroFin := Fin.ext h.1; have hfu : f u = cFin := Fin.ext h.2
      dsimp only [Φ]; rw [dite_eq_left h]
      exact ⟨by change Equiv.swap zeroFin cFin (f x₀) = cFin; rw [hfx, Equiv.swap_apply_left],
        by change Equiv.swap zeroFin cFin (f u) = zeroFin; rw [hfu, Equiv.swap_apply_right]⟩
    have hnsw : ∀ {f : D.Copy (linTour n)} (h : ¬ ((f x₀).val = 0 ∧ (f u).val = c)),
        Φ f x₀ = f x₀ ∧ Φ f u = f u := fun {f} h ↦ by
      dsimp only [Φ]; rw [dite_eq_right h]; exact ⟨rfl, rfl⟩
    have hdiff : ∀ f₁ f₂ : D.Copy (linTour n),
        (f₁ x₀).val = 0 ∧ (f₁ u).val = c → ¬ ((f₂ x₀).val = 0 ∧ (f₂ u).val = c) →
        Φ f₁ ≠ Φ f₂ := fun f₁ f₂ h1 h2 heq ↦ by
      obtain ⟨hx1, hu1⟩ := hsw h1; obtain ⟨hx2, hu2⟩ := hnsw h2
      have hlt := (linTour_adj _ _).mp (f₂.map_adj hx₀)
      have h_x := congrArg Fin.val (hx2.symm.trans (heq ▸ hx1))
      have h_u := congrArg Fin.val (hu2.symm.trans (heq ▸ hu1))
      dsimp [cFin, zeroFin] at h_x h_u; omega
    intro f₁ f₂ heq
    by_cases h1 : (f₁ x₀).val = 0 ∧ (f₁ u).val = c <;>
      by_cases h2 : (f₂ x₀).val = 0 ∧ (f₂ u).val = c
    · refine Copy.ext fun w ↦ ?_; have h := DFunLike.congr_fun heq w
      dsimp only [Φ] at h; rw [dite_eq_left h1, dite_eq_left h2] at h
      exact (Equiv.swap zeroFin cFin).injective h
    · exact absurd heq (hdiff f₁ f₂ h1 h2)
    · exact absurd heq.symm (hdiff f₂ f₁ h2 h1)
    · refine Copy.ext fun w ↦ ?_; have h := DFunLike.congr_fun heq w
      dsimp only [Φ] at h; rw [dite_eq_right h1, dite_eq_right h2] at h; exact h
  have : Finite (D.Copy T) := finite_copy _ _
  rw [ismCount_def, ismCount_def]; exact Nat.card_le_card_of_injective Φ hΦ_inj

private lemma doubleStar_case3_one [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) (hb1 : D.inDegree u = 1)
    (hc2 : 2 ≤ D.outDegree v) : False := by
  classical
  have huvD := hds.2.1; have hss := doubleStar_source_sink_eq hci hds
  have hout_u := outDegree_pos_of_adj huvD; have hin_v := inDegree_pos_of_adj huvD
  simp only [show D.inDegree u ≠ 0 by omega, show D.outDegree v ≠ 0 by omega,
    ↓reduceIte, zero_add] at hss
  have hcd : D.outDegree v ≤ D.inDegree v := by omega
  have hcardV := (doubleStar_degree_cards hds).2.2.2.2
  have hcn : D.outDegree v < Fintype.card V := by omega
  have hrev_strict := doubleStar_case3_one_rev_lt hds hc2 hcn
  have hcard_in_u : Fintype.card {w : V // D.Adj w u} = 1 := by
    rw [Fintype.card_subtype, card_filter_in_eq, hb1]
  obtain ⟨⟨x₀, hx₀⟩⟩ := Fintype.card_pos_iff.mp (by rw [hcard_in_u]; decide : 0 < Fintype.card _)
  have hsub_x0 : Subsingleton {w : V // D.Adj w u} :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard_in_u])
  have hx₀_uniq : ∀ w : V, D.Adj w u → w = x₀ := fun w hwu ↦
    congrArg Subtype.val (@Subsingleton.elim _ hsub_x0 ⟨w, hwu⟩ ⟨x₀, hx₀⟩)
  have hfwd_le := doubleStar_case3_one_fwd_le hds hc2 hcd hcn hx₀ hx₀_uniq
  have heq1 := hci.ismCount_eq (revTour_isTournament hcn)
  have heq2 := linTour_ismCount_eq D (Fintype.card V); omega

private lemma doubleStar_case3_left [Fintype V] {D : Digraph V} (hci : D.IsConverseInvariant)
    {u v : V} (hds : IsDoubleStar D u v) (hin_u : 0 < D.inDegree u)
    (hout_v : 0 < D.outDegree v) : Nonempty D.AntiAut := by
  have hss := doubleStar_source_sink_eq hci hds
  simp only [show D.inDegree u ≠ 0 by omega, show D.outDegree v ≠ 0 by omega,
    ↓reduceIte, zero_add] at hss
  have hout_u := outDegree_pos_of_adj hds.2.1; have hin_v := inDegree_pos_of_adj hds.2.1
  have hbal : D.inDegree u + D.inDegree v = D.outDegree u + D.outDegree v := by omega
  rcases lt_trichotomy (D.inDegree u) (D.outDegree v) with hlt | heq | hgt
  · by_cases hb2 : 2 ≤ D.inDegree u
    · exact (doubleStar_case3_ge_two hci hds hb2 hlt).elim
    · exact (doubleStar_case3_one hci hds (by omega) (by omega)).elim
  · exact doubleStar_antiAut hds (by omega) heq
  · have hci_rev := hci.reverse; have hds_rev := hds.reverse_swap
    have := inDegree_reverse D v; have := outDegree_reverse D u
    by_cases hc2 : 2 ≤ D.reverse.inDegree v
    · exact (doubleStar_case3_ge_two hci_rev hds_rev hc2 (by omega)).elim
    · exact (doubleStar_case3_one hci_rev hds_rev (by omega) (by omega)).elim

/-- An orientation `D` of a finite tree of diameter `3` that is not a path is converse invariant if
and only if `D` admits an anti-automorphism (`D ≅ -D`) or `D` is isomorphic to
`(orientedStar 2 0).bridgeMirror none` or `(orientedStar 2 2).bridgeMirror none` (equivalently
`figTwoDigraph` or `figTwoConverseDigraph`). -/
theorem isConverseInvariant_iff_of_diam_eq_three_not_isPath [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hT : D.toSimpleGraphInclusive.IsTree)
    (hdiam : D.toSimpleGraphInclusive.diam = 3)
    (hnpath : ¬ Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    D.IsConverseInvariant ↔
      Nonempty D.AntiAut ∨ Nonempty (D.Iso (bridgeMirror (orientedStar 2 0) none)) ∨
        Nonempty (D.Iso (bridgeMirror (orientedStar 2 2) none)) := by
  classical
  constructor
  · intro hci
    let G := D.toSimpleGraphInclusive
    have hDO : D.IsOrientationOf G := isOrientationOf_iff.mpr ⟨hD, rfl⟩
    obtain ⟨u, v, huv, hdu, hdv, hleaf⟩ :=
      isTree_exists_doubleStar_decomposition_of_diam_eq_three hT hdiam
    have hmax_G := isTree_three_le_max_degree_of_diam_eq_three_not_isPath hT hnpath
      (fun w hwu hwv ↦ (hleaf w hwu hwv).1)
    have hleaf_D : ∀ w : V, w ≠ u → w ≠ v →
        D.totalDegree w = 1 ∧
          ((D.Adj u w ∨ D.Adj w u) ↔ ¬ (D.Adj v w ∨ D.Adj w v)) ∧
          ((D.Adj u w ∨ D.Adj w u) ∨ (D.Adj v w ∨ D.Adj w v)) := by
      intro w hwu hwv; obtain ⟨hdeg, hiff, hor⟩ := hleaf w hwu hwv
      have htot : D.totalDegree w = 1 := by
        rw [totalDegree_def, hDO.outDegree_add_inDegree w, hdeg]
      have hwu_iff : G.Adj w u ↔ D.Adj u w ∨ D.Adj w u := by
        simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hwu, or_comm]
      have hwv_iff : G.Adj w v ↔ D.Adj v w ∨ D.Adj w v := by
        simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hwv, or_comm]
      rw [hwu_iff, hwv_iff] at hiff hor; exact ⟨htot, hiff, hor⟩
    have hdu_D : 2 ≤ D.totalDegree u := by
      rw [totalDegree_def, hDO.outDegree_add_inDegree]; exact hdu
    have hdv_D : 2 ≤ D.totalDegree v := by
      rw [totalDegree_def, hDO.outDegree_add_inDegree]; exact hdv
    have hmax_D : 3 ≤ max (D.totalDegree u) (D.totalDegree v) := by
      rw [totalDegree_def, totalDegree_def, hDO.outDegree_add_inDegree,
        hDO.outDegree_add_inDegree]
      exact hmax_G
    suffices hcore : ∀ (E : Digraph V), E.IsConverseInvariant → IsDoubleStar E u v →
        3 ≤ max (E.totalDegree u) (E.totalDegree v) →
        Nonempty E.AntiAut ∨ Nonempty (E.Iso (bridgeMirror (orientedStar 2 0) none)) ∨
          Nonempty (E.Iso (bridgeMirror (orientedStar 2 2) none)) by
      rcases hDO.adj_or_adj_of_adj huv with huvD | hvuD
      · exact hcore D hci ⟨hD, huvD, hdu_D, hdv_D, hleaf_D⟩ hmax_D
      · have hrev_ds : IsDoubleStar D.reverse u v := by
          refine ⟨isOriented_reverse_iff.mpr hD, hvuD, ?_, ?_, fun w hwu hwv ↦ ?_⟩
          · rw [totalDegree_reverse]; exact hdu_D
          · rw [totalDegree_reverse]; exact hdv_D
          · obtain ⟨_, hi, ho⟩ := hleaf_D w hwu hwv
            rw [totalDegree_reverse]; simp only [reverse_adj]; tauto
        have hmax_rev : 3 ≤ max (D.reverse.totalDegree u) (D.reverse.totalDegree v) := by
          simpa [totalDegree_reverse] using hmax_D
        rcases hcore D.reverse hci.reverse hrev_ds hmax_rev with h1 | h2 | h3
        · obtain ⟨α⟩ := h1; exact .inl ⟨α.symm⟩
        · obtain ⟨φ⟩ := h2; rw [← figTwoDigraph_def] at φ
          exact .inr (.inr ⟨φ.reverse.trans
            (figTwoConverseDigraph_def ▸ figTwoDigraphReverseIso)⟩)
        · obtain ⟨ψ⟩ := h3; rw [← figTwoConverseDigraph_def] at ψ
          exact .inr (.inl ⟨ψ.reverse.trans
            (figTwoDigraph_def ▸ figTwoDigraphReverseIso.reverse.symm)⟩)
    intro E hciE hdsE hmaxE
    by_cases hiu : E.inDegree u = 0 <;> by_cases hov : E.outDegree v = 0
    · have hss := doubleStar_source_sink_eq hciE hdsE; simp only [hiu, hov, ↓reduceIte] at hss
      have hout_u : 2 ≤ E.outDegree u := by
        have := hdsE.2.2.1; rw [totalDegree_def, hiu] at this; omega
      have hin_v : 2 ≤ E.inDegree v := by
        have := hdsE.2.2.2.1; rw [totalDegree_def, hov] at this; omega
      have heqz : (2 : ℤ) ^ E.outDegree u - 2 * E.outDegree u =
          (2 : ℤ) ^ E.inDegree v - 2 * E.inDegree v := by
        have ho1 : 1 ≤ E.outDegree u := by omega
        have hi1 : 1 ≤ E.inDegree v := by omega
        zify [ho1, hi1] at hss; linarith
      have ha_eq : E.outDegree u = E.inDegree v := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd heqz (ne_of_lt (pow_two_sub_two_mul_strictMono hout_u hlt))
        · exact absurd heqz.symm (ne_of_lt (pow_two_sub_two_mul_strictMono hin_v hgt))
      exact .inl (doubleStar_antiAut hdsE ha_eq (by omega))
    · exact .inr (.inr (doubleStar_case1_left hciE hdsE hmaxE hiu (Nat.pos_of_ne_zero hov)))
    · have hmax_rev : 3 ≤ max (E.reverse.totalDegree v) (E.reverse.totalDegree u) := by
        simpa [totalDegree_reverse, max_comm] using hmaxE
      have ⟨φ⟩ := doubleStar_case1_left hciE.reverse hdsE.reverse_swap hmax_rev
        (by simpa [inDegree_reverse] using hov)
        (by simpa [outDegree_reverse] using Nat.pos_of_ne_zero hiu)
      rw [← figTwoConverseDigraph_def] at φ
      exact .inr (.inl ⟨φ.reverse.trans
        (figTwoDigraph_def ▸ figTwoDigraphReverseIso.reverse.symm)⟩)
    · exact .inl (doubleStar_case3_left hciE hdsE (Nat.pos_of_ne_zero hiu)
        (Nat.pos_of_ne_zero hov))
  · rintro (hanti | h1 | h2)
    · exact isConverseInvariant_of_nonempty_antiAut hD hanti
    · obtain ⟨φ⟩ := h1; rw [← figTwoDigraph_def] at φ
      exact φ.isConverseInvariant_iff.mpr isConverseInvariant_figTwoDigraph
    · obtain ⟨ψ⟩ := h2; rw [← figTwoConverseDigraph_def] at ψ
      exact ψ.isConverseInvariant_iff.mpr
        (figTwoDigraphReverseIso.isConverseInvariant_iff.mp
          isConverseInvariant_figTwoDigraph.reverse)

end DoubleStar

end Papers.arxiv_2407_17051
