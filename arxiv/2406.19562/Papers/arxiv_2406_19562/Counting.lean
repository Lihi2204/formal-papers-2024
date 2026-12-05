module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19562.Poset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Counting Distinct Size-`k` Pinnacle Sets

This module formalizes Section 5.3 ("Counting distinct $k$-size pinnacle sets") of Bozeman, Cheng,
Harris, Lasinis, and Walker, *The Pinnacle Sets of a Graph* (`arXiv:2406.19562`), under standard
Lean axioms:

1. **Nested interval summation (`thm:count pinnacle sets`)**: `nestedIntervalSum`,
   `boundedPinnacleCandidates`, `pinnK_eq_nestedIntervalSum_of_isLeast`, and
   `pinnK_eq_nestedIntervalSum_card_of_isLeast`, showing that whenever `PinnaclePoset G k` has a
   minimum element `B = {b_0, ..., b_{k-1}}`, `pinnK G k` equals the `(k - 1)`-fold nested sum
   `∑_{i_{k-2}=b_{k-2}}^{b_{k-1}-1} ⋯ ∑_{i_0=b_0}^{i_1-1} 1`.
2. **Counting pinnacle sets of cycles and paths**: `pinnK_cycleGraph`, `pinn_cycleGraph`,
   `pinnK_pathGraph`, and `pinn_pathGraph`, evaluating the Catalan-triangle formulas
   `pinnK C_n k = choose (n - 2) (k - 1) - choose (n - 2) (k - 2)` and
   `pinn C_n = choose (n - 2) (⌊n / 2⌋ - 1)` for `3 ≤ n`, together with the shifted path formulas
   for `2 ≤ n`.
3. **Concrete checks**: verification on `fig11Graph` (`k = 2`, count `5`) and Catalan-triangle
   entries for `C_7`, `C_8`, `P_6`, and `P_7`.

## Main declarations

- `Papers.arxiv_2406_19562.nestedIntervalSum`, `Papers.arxiv_2406_19562.posetNthExt`,
  `Papers.arxiv_2406_19562.boundedPinnacleCandidates`,
  `Papers.arxiv_2406_19562.boundedPinnacleCandidates_card`,
  `Papers.arxiv_2406_19562.pinnK_eq_nestedIntervalSum_of_isLeast`,
  `Papers.arxiv_2406_19562.pinnK_eq_nestedIntervalSum_card_of_isLeast`
- `Papers.arxiv_2406_19562.bCycle`, `Papers.arxiv_2406_19562.bPath`,
  `Papers.arxiv_2406_19562.nestedIntervalSum_bPath_eq_bCycle`,
  `Papers.arxiv_2406_19562.nestedIntervalSum_bCycle_eq`,
  `Papers.arxiv_2406_19562.nestedIntervalSum_bPath_eq`,
  `Papers.arxiv_2406_19562.pinnK_cycleGraph`, `Papers.arxiv_2406_19562.pinn_cycleGraph`,
  `Papers.arxiv_2406_19562.pinnK_pathGraph`, `Papers.arxiv_2406_19562.pinn_pathGraph`

## Source correspondence

Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`):
- Section 5.3, Theorem `thm:count pinnacle sets` (lines 2006–2015): `nestedIntervalSum`,
  `pinnK_eq_nestedIntervalSum_of_isLeast`, `pinnK_eq_nestedIntervalSum_card_of_isLeast`.
- Section 5.3, Corollaries `cor:count pinnacles of cycle graph`, `couting all pinnacle sets of Cn`,
  `cor:count pinnacles of path graph`, `couting all pinnacle sets of Pn` (lines 2017–2071):
  `pinnK_cycleGraph`, `pinn_cycleGraph`, `pinnK_pathGraph`, `pinn_pathGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

open scoped Nat

/-! ### 1. Nested Interval Sums and `pinnK` under a Unique Minimum Pinnacle Set -/

section NestedIntervalSum

/-- Nested `r`-fold summation `∑_{i_{r-1} = b (r - 1)}^{u - 1} ⋯ ∑_{i_0 = b 0}^{i_1 - 1} 1`,
counting sorted `r`-tuples bounded coordinatewise below by `b` and strictly above by `u`. -/
def nestedIntervalSum (b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, u => ∑ x ∈ Finset.Ico (b m) u, nestedIntervalSum b m x

theorem nestedIntervalSum_def (b : ℕ → ℕ) (r u : ℕ) :
    nestedIntervalSum b r u = match r with
      | 0 => 1
      | m + 1 => ∑ x ∈ Finset.Ico (b m) u, nestedIntervalSum b m x := by cases r <;> rfl

@[simp] theorem nestedIntervalSum_zero (b : ℕ → ℕ) (u : ℕ) : nestedIntervalSum b 0 u = 1 := rfl

@[simp] theorem nestedIntervalSum_succ (b : ℕ → ℕ) (m u : ℕ) :
    nestedIntervalSum b (m + 1) u = ∑ x ∈ Finset.Ico (b m) u, nestedIntervalSum b m x := rfl

theorem nestedIntervalSum_congr {b₁ b₂ : ℕ → ℕ} :
    ∀ {r : ℕ}, (∀ j < r, b₁ j = b₂ j) → ∀ u : ℕ,
      nestedIntervalSum b₁ r u = nestedIntervalSum b₂ r u
  | 0, _, _ => rfl
  | m + 1, h, u => by
    simp only [nestedIntervalSum_succ, h m (Nat.lt_succ_self m)]
    exact Finset.sum_congr rfl fun x _ ↦
      nestedIntervalSum_congr (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) x

/-- Totalized `ℕ → ℕ` extension of the sorted enumeration `B.nth : Fin k → ℕ` of a
`PinnaclePoset G k` element (returning `0` for indices `j ≥ k`). -/
noncomputable def posetNthExt {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (B : PinnaclePoset G k) (j : ℕ) : ℕ :=
  if hj : j < k then B.nth ⟨j, hj⟩ else 0

theorem posetNthExt_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (B : PinnaclePoset G k) (j : ℕ) :
    posetNthExt B j = if hj : j < k then B.nth ⟨j, hj⟩ else 0 := rfl

@[simp] theorem posetNthExt_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (B : PinnaclePoset G k) {j : ℕ} (hj : j < k) : posetNthExt B j = B.nth ⟨j, hj⟩ :=
  dite_eq_left hj

/-- Finite subsets `T ⊆ Finset.range u` of cardinality `r` whose sorted elements satisfy
`b j ≤ t_j` for every `j : Fin r`. -/
noncomputable def boundedPinnacleCandidates (b : ℕ → ℕ) (r u : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range u).powerset.filter fun T ↦
    ∃ h : T.card = r, ∀ j : Fin r, b j.1 ≤ T.orderEmbOfFin h j

@[simp] theorem mem_boundedPinnacleCandidates_iff {b : ℕ → ℕ} {r u : ℕ} {T : Finset ℕ} :
    T ∈ boundedPinnacleCandidates b r u ↔
      T ⊆ Finset.range u ∧ ∃ h : T.card = r, ∀ j : Fin r, b j.1 ≤ T.orderEmbOfFin h j := by
  classical
  simp [boundedPinnacleCandidates]

private lemma orderEmbOfFin_eq_of_eq {S₁ S₂ : Finset ℕ} {r : ℕ} (h : S₁ = S₂)
    (h₁ : S₁.card = r) (h₂ : S₂.card = r) : S₁.orderEmbOfFin h₁ = S₂.orderEmbOfFin h₂ := by
  subst h; rfl

private lemma card_insert_of_subset_range {T : Finset ℕ} {r x : ℕ}
    (hsub : T ⊆ Finset.range x) (hT : T.card = r) : (insert x T).card = r + 1 := by
  rw [Finset.card_insert_of_notMem (fun hx ↦ (Finset.mem_range.mp (hsub hx)).ne rfl), hT]

private lemma insert_max_orderEmbOfFin {T : Finset ℕ} {r x : ℕ}
    (hsub : T ⊆ Finset.range x) (hT : T.card = r) :
    let hS := card_insert_of_subset_range hsub hT
    (insert x T).orderEmbOfFin hS ⟨r, Nat.lt_succ_self r⟩ = x ∧
      ∀ j : Fin r, (insert x T).orderEmbOfFin hS j.castSucc = T.orderEmbOfFin hT j := by
  intro hS
  let f : Fin (r + 1) → ℕ := fun i ↦ if hi : i.1 < r then T.orderEmbOfFin hT ⟨i.1, hi⟩ else x
  have heq : f = (insert x T).orderEmbOfFin hS := Finset.orderEmbOfFin_unique hS
    (fun i ↦ by dsimp only [f]; split_ifs with hi
                · exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem T hT ⟨i.1, hi⟩)
                · exact Finset.mem_insert_self x T)
    (fun a b hab ↦ by
      dsimp only [f]; split_ifs with ha hb hb
      · exact (T.orderEmbOfFin hT).strictMono (Fin.mk_lt_mk.mpr hab)
      · exact Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem T hT ⟨a.1, ha⟩))
      · have : a.1 < b.1 := hab; omega
      · have : a.1 < b.1 := hab; omega)
  refine ⟨by rw [← heq]; dsimp only [f]; rw [dite_eq_right (Nat.lt_irrefl r)], fun j ↦ ?_⟩
  rw [← heq]; dsimp only [f]; rw [dite_eq_left (by simp [j.isLt])]; rfl

/-- The cardinality of `boundedPinnacleCandidates b r u` equals `nestedIntervalSum b r u`. -/
theorem boundedPinnacleCandidates_card (b : ℕ → ℕ) (r u : ℕ) :
    (boundedPinnacleCandidates b r u).card = nestedIntervalSum b r u := by
  induction r generalizing u with
  | zero =>
    have heq : boundedPinnacleCandidates b 0 u = {∅} := by
      ext T; simp only [mem_boundedPinnacleCandidates_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, hc, _⟩ ↦ Finset.card_eq_zero.mp hc,
        by rintro rfl; exact ⟨Finset.empty_subset _, rfl, fun j ↦ Fin.elim0 j⟩⟩
    rw [heq, Finset.card_singleton, nestedIntervalSum_zero]
  | succ r ih =>
    classical
    rw [nestedIntervalSum_succ, ← Finset.sum_congr rfl fun x _ ↦ ih x, ← Finset.card_sigma]
    refine Finset.card_bij' (fun T hT ↦
        have hne := Finset.card_pos.mp
          (by rw [(mem_boundedPinnacleCandidates_iff.mp hT).2.choose]; exact Nat.succ_pos r)
        ⟨T.max' hne, T.erase (T.max' hne)⟩) (fun p _ ↦ insert p.1 p.2) ?_ ?_ ?_ ?_
    · intro T hT; rcases mem_boundedPinnacleCandidates_iff.mp hT with ⟨hT_sub, hT_card, hT_bound⟩
      have hne : T.Nonempty := Finset.card_pos.mp (hT_card.symm ▸ Nat.succ_pos r)
      let x := T.max' hne; let T' := T.erase x; have hx_mem : x ∈ T := T.max'_mem hne
      have hT'_sub : T' ⊆ Finset.range x := fun y hy ↦ Finset.mem_range.mpr
        (lt_of_le_of_ne (T.le_max' y (Finset.mem_erase.mp hy).2) (Finset.mem_erase.mp hy).1)
      have hT'_card : T'.card = r := by rw [Finset.card_erase_of_mem hx_mem, hT_card]; simp
      have hord := insert_max_orderEmbOfFin hT'_sub hT'_card
      have hemb := orderEmbOfFin_eq_of_eq (Finset.insert_erase hx_mem)
        (card_insert_of_subset_range hT'_sub hT'_card) hT_card
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr
          ⟨by change b r ≤ x; rw [← hord.1, hemb]; exact hT_bound ⟨r, Nat.lt_succ_self r⟩,
            Finset.mem_range.mp (hT_sub hx_mem)⟩,
        mem_boundedPinnacleCandidates_iff.mpr ⟨hT'_sub, hT'_card,
          fun j ↦ by rw [← hord.2 j, hemb]; exact hT_bound j.castSucc⟩⟩
    · intro p hp; rcases Finset.mem_sigma.mp hp with ⟨hx_Ico, hT'_mem⟩
      rcases Finset.mem_Ico.mp hx_Ico with ⟨hbr, hxu⟩
      rcases mem_boundedPinnacleCandidates_iff.mp hT'_mem with ⟨hT'_sub, hT'_card, hT'_bound⟩
      have hsub : insert p.1 p.2 ⊆ Finset.range u := fun y hy ↦ (Finset.mem_insert.mp hy).elim
        (fun h ↦ Finset.mem_range.mpr (h ▸ hxu))
        (fun hy' ↦ Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hT'_sub hy')) hxu))
      have hord := insert_max_orderEmbOfFin hT'_sub hT'_card
      refine mem_boundedPinnacleCandidates_iff.mpr
        ⟨hsub, card_insert_of_subset_range hT'_sub hT'_card, fun j ↦ ?_⟩
      by_cases hj : j.1 < r
      · rw [show j = (⟨j.1, hj⟩ : Fin r).castSucc from Fin.ext rfl, hord.2 ⟨j.1, hj⟩]
        exact hT'_bound ⟨j.1, hj⟩
      · rw [show j = ⟨r, Nat.lt_succ_self r⟩ from Fin.ext (by dsimp; have := j.isLt; omega),
          hord.1]; exact hbr
    · intro T hT; exact Finset.insert_erase (T.max'_mem (Finset.card_pos.mp
        ((mem_boundedPinnacleCandidates_iff.mp hT).2.choose.symm ▸ Nat.succ_pos r)))
    · intro p hp
      have hT'_sub := (mem_boundedPinnacleCandidates_iff.mp (Finset.mem_sigma.mp hp).2).1
      have hmax : (insert p.1 p.2).max' (Finset.insert_nonempty _ _) = p.1 :=
        le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ (Finset.mem_insert.mp hy).elim
          (fun h ↦ h ▸ le_rfl) (fun hy' ↦ le_of_lt (Finset.mem_range.mp (hT'_sub hy'))))
          (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      refine Sigma.ext hmax (heq_of_eq ?_)
      change (insert p.1 p.2).erase ((insert p.1 p.2).max' _) = p.2
      rw [hmax, Finset.erase_insert (fun hx ↦ (Finset.mem_range.mp (hT'_sub hx)).ne rfl)]

/-- If `PinnaclePoset G k` (`1 ≤ k`) has a minimum element `B`, then the number of size-`k`
pinnacle sets of `G` equals the nested interval sum bounded below by `B` and above by
`Fintype.card V`. -/
theorem pinnK_eq_nestedIntervalSum_card_of_isLeast {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (B : PinnaclePoset G k)
    (hleast : IsLeast (Set.univ : Set (PinnaclePoset G k)) B) :
    pinnK G k = nestedIntervalSum (posetNthExt B) (k - 1) (Fintype.card V) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pinnK_def, ← boundedPinnacleCandidates_card]
  have hcard_le : m + 1 ≤ Fintype.card V := B.k_le_card_of_inhabited
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hB0 : 1 ≤ B.nth 0 := (Finset.mem_Icc.mp (B.nth_mem_Icc 0)).1
  have hBlast : B.nth ⟨m, Nat.lt_succ_self m⟩ = Fintype.card V := B.nth_last_eq_card hk
  refine Finset.card_bij' (fun Q _ ↦ Q.erase (Fintype.card V))
    (fun T _ ↦ insert (Fintype.card V) T) ?_ ?_ ?_ ?_
  · intro Q hQ; let QP : PinnaclePoset G (m + 1) := ⟨Q, hQ⟩
    have hmax_mem : Fintype.card V ∈ Q := card_mem_of_isPinnacleSet QP.isPinnacleSet
    let T := Q.erase (Fintype.card V)
    have hT_sub : T ⊆ Finset.range (Fintype.card V) := fun y hy ↦ Finset.mem_range.mpr
      (lt_of_le_of_ne (Finset.mem_Icc.mp (QP.subset_Icc (Finset.mem_erase.mp hy).2)).2
        (Finset.mem_erase.mp hy).1)
    have hT_card : T.card = m := by rw [Finset.card_erase_of_mem hmax_mem, QP.card_eq]; simp
    have hord := insert_max_orderEmbOfFin hT_sub hT_card
    have hemb := orderEmbOfFin_eq_of_eq (Finset.insert_erase hmax_mem)
      (card_insert_of_subset_range hT_sub hT_card) QP.card_eq
    refine mem_boundedPinnacleCandidates_iff.mpr ⟨hT_sub, hT_card, fun j ↦ ?_⟩
    rw [posetNthExt_of_lt B (Nat.lt_succ_of_lt j.isLt), ← hord.2 j, hemb]
    exact hleast.2 (Set.mem_univ QP) j.castSucc
  · intro T hT; rcases mem_boundedPinnacleCandidates_iff.mp hT with ⟨hT_sub, hT_card, hT_bound⟩
    have hord := insert_max_orderEmbOfFin hT_sub hT_card; let Q := insert (Fintype.card V) T
    have hQ_card : Q.card = m + 1 := card_insert_of_subset_range hT_sub hT_card
    have hQ_sub : Q ⊆ Finset.Icc 1 (Fintype.card V) := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have hy_lt := Finset.mem_range.mp (hT_sub hyT)
        rcases Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ T hT_card).symm ▸ hyT) with
          ⟨j, _, rfl⟩
        have hbj : B.nth j.castSucc ≤ T.orderEmbOfFin hT_card j := by
          have h1 := hT_bound j; rwa [posetNthExt_of_lt B (Nat.lt_succ_of_lt j.isLt)] at h1
        have h0_le := B.nth_strictMono.monotone (Fin.zero_le j.castSucc)
        exact Finset.mem_Icc.mpr ⟨by omega, le_of_lt hy_lt⟩
    have hQ_pinn : IsPinnacleSet G Q := bigthm2 B.isPinnacleSet hQ_sub B.card_eq hQ_card fun i ↦ by
      change B.nth i ≤ Q.orderEmbOfFin hQ_card i
      by_cases hi : i.1 < m
      · rw [show i = (⟨i.1, hi⟩ : Fin m).castSucc from Fin.ext rfl, hord.2 ⟨i.1, hi⟩]
        have hbi := hT_bound ⟨i.1, hi⟩; rwa [posetNthExt_of_lt B (Nat.lt_succ_of_lt hi)] at hbi
      · rw [show i = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by dsimp; have := i.isLt; omega),
          hord.1, hBlast]
    exact mem_pinnacleSetsOfCard_iff.mpr ⟨hQ_pinn, hQ_card⟩
  · intro Q hQ; exact Finset.insert_erase
      (card_mem_of_isPinnacleSet (⟨Q, hQ⟩ : PinnaclePoset G _).isPinnacleSet)
  · intro T hT; exact Finset.erase_insert
      fun hx ↦ (Finset.mem_range.mp ((mem_boundedPinnacleCandidates_iff.mp hT).1 hx)).ne rfl

/-- If `B` is the minimum element of `PinnaclePoset G k` (`1 ≤ k`), then `pinnK G k` equals the
`(k - 1)`-fold nested interval sum over `B` bounded above by `B.nth ⟨k - 1, _⟩`. -/
theorem pinnK_eq_nestedIntervalSum_of_isLeast {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (B : PinnaclePoset G k)
    (hleast : IsLeast (Set.univ : Set (PinnaclePoset G k)) B) :
    pinnK G k =
      nestedIntervalSum (posetNthExt B) (k - 1) (B.nth ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := by
  rw [pinnK_eq_nestedIntervalSum_card_of_isLeast hk B hleast, B.nth_last_eq_card hk]

/-- When `PinnaclePoset G 1` has a minimum element, `pinnK G 1 = 1`. -/
theorem pinnK_one_of_isLeast {V : Type*} [Fintype V] {G : SimpleGraph V}
    (B : PinnaclePoset G 1) (hleast : IsLeast (Set.univ : Set (PinnaclePoset G 1)) B) :
    pinnK G 1 = 1 := by
  rw [pinnK_eq_nestedIntervalSum_card_of_isLeast le_rfl B hleast, Nat.sub_self,
    nestedIntervalSum_zero]

/-- Concrete verification of `pinnK_eq_nestedIntervalSum_card_of_isLeast` on `fig11Graph` (`k = 2`),
whose minimum size-`2` pinnacle set `{3, 8}` yields `8 - 3 = 5` size-`2` pinnacle sets. -/
theorem pinnK_fig11Graph_two : pinnK fig11Graph 2 = 5 := by
  let B : PinnaclePoset fig11Graph 2 :=
    PinnaclePoset.ofIsPinnacleSet ⟨lamFig11, pinnacleSet_lamFig11⟩ (by decide)
  rw [pinnK_eq_nestedIntervalSum_card_of_isLeast (by decide) B isLeast_fig11_3_8,
    show (2 - 1 : ℕ) = 1 from rfl, nestedIntervalSum_succ]
  simp only [nestedIntervalSum_zero]
  have hB0 : posetNthExt B 0 = 3 := by
    rw [posetNthExt_of_lt B (by decide : 0 < 2), PinnaclePoset.nth_def]
    have hval : B.val = {3, 8} := rfl
    have he0' : B.val.orderEmbOfFin B.card_eq ⟨0, by decide⟩ ∈ ({3, 8} : Finset ℕ) :=
      hval ▸ Finset.orderEmbOfFin_mem B.val B.card_eq ⟨0, by decide⟩
    have he1' : B.val.orderEmbOfFin B.card_eq ⟨1, by decide⟩ ∈ ({3, 8} : Finset ℕ) :=
      hval ▸ Finset.orderEmbOfFin_mem B.val B.card_eq ⟨1, by decide⟩
    have hlt' : B.val.orderEmbOfFin B.card_eq ⟨0, by decide⟩ <
        B.val.orderEmbOfFin B.card_eq ⟨1, by decide⟩ :=
      (B.val.orderEmbOfFin B.card_eq).strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he0' he1'; omega
  rw [hB0, Fintype.card_fin]; decide

end NestedIntervalSum

/-! ### 2. Cycle and Path Pinnacle Counts -/

section CycleAndPathCounts

/-- Lower-bound sequence `j ↦ 2 * j + 3` for cycle-graph pinnacle sets. -/
def bCycle (j : ℕ) : ℕ := 2 * j + 3

theorem bCycle_def (j : ℕ) : bCycle j = 2 * j + 3 := rfl

/-- Lower-bound sequence `j ↦ 2 * j + 2` for path-graph pinnacle sets. -/
def bPath (j : ℕ) : ℕ := 2 * j + 2

theorem bPath_def (j : ℕ) : bPath j = 2 * j + 2 := rfl

/-- Shifting the upper bound by `1` identifies path nested interval sums with cycle nested
interval sums. -/
theorem nestedIntervalSum_bPath_eq_bCycle (m u : ℕ) :
    nestedIntervalSum bPath m u = nestedIntervalSum bCycle m (u + 1) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    simp only [nestedIntervalSum_succ]
    refine Finset.sum_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Ico.mp hx).1; rw [bCycle_def]; rw [bPath_def] at this; omega,
         Nat.succ_lt_succ (Finset.mem_Ico.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun y hy ↦ ⟨y - 1, Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Ico.mp hy).1; rw [bPath_def]; rw [bCycle_def] at this; omega,
         by have := Finset.mem_Ico.mp hy; rw [bCycle_def] at this; omega⟩,
        by have := (Finset.mem_Ico.mp hy).1; rw [bCycle_def] at this; omega⟩)
      (fun x _ ↦ ih x)

private lemma choose_pred_le_choose {a b : ℕ} (hb : 1 ≤ b) (hba : 2 * b ≤ a + 1) :
    a.choose (b - 1) ≤ a.choose b := by
  have hmul := Nat.choose_succ_right_eq a (b - 1); rw [Nat.sub_add_cancel hb] at hmul
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (by omega : b ≤ a - (b - 1))).trans_eq hmul.symm) (by omega)

/-- Closed form for the cycle nested interval sum: for `2 ≤ n`, `1 ≤ k`, and `2 * k ≤ n + 1`,
`nestedIntervalSum bCycle (k - 1) n = (n - 2).choose (k - 1) - (n - 2).choose (k - 2)`
(with the subtracted term `0` when `k = 1`). -/
theorem nestedIntervalSum_bCycle_eq :
    ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → 2 * k ≤ n + 1 →
      nestedIntervalSum bCycle (k - 1) n =
        (n - 2).choose (k - 1) - (if 2 ≤ k then (n - 2).choose (k - 2) else 0)
  | 0, _, hn, _, _ => by omega
  | 1, _, hn, _, _ => by omega
  | 2, k, _, hk, hkn => by have hk1 : k = 1 := (by omega); subst hk1; simp
  | m + 3, k, _, hk, hkn => by
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have hk2 : 2 ≤ k := (by omega); have hk_split : k - 1 = (k - 2) + 1 := (by omega)
      by_cases htop : 2 * k = m + 4
      · have hIco : Finset.Ico (bCycle (k - 2)) (m + 3) = ∅ := by
          rw [Finset.Ico_eq_empty_iff, bCycle_def]; omega
        rw [hk_split, nestedIntervalSum_succ, hIco, Finset.sum_empty, ite_eq_left hk2,
          show m + 3 - 2 = m + 1 from by omega, show k - 2 + 1 = k - 1 from by omega,
          Nat.choose_symm_of_eq_add (by omega : m + 1 = (k - 1) + (k - 2)), Nat.sub_self]
      · have ih_self : ∀ {k' : ℕ}, 1 ≤ k' → 2 * k' ≤ m + 3 →
            nestedIntervalSum bCycle (k' - 1) (m + 2) =
              m.choose (k' - 1) - (if 2 ≤ k' then m.choose (k' - 2) else 0) :=
          fun hk' hkn' ↦ nestedIntervalSum_bCycle_eq (by omega) hk' hkn'
        have hb_le : bCycle (k - 2) ≤ m + 2 := by rw [bCycle_def]; omega
        rw [hk_split, nestedIntervalSum_succ, Finset.sum_Ico_succ_top hb_le]
        have h1 := ih_self (by omega : 1 ≤ k - 1) (by omega : 2 * (k - 1) ≤ m + 3)
        have h2 := ih_self hk (by omega : 2 * k ≤ m + 3)
        rw [show (k - 1) - 1 = k - 2 from rfl] at h1
        have h2' : ∑ x ∈ Finset.Ico (bCycle (k - 2)) (m + 2), nestedIntervalSum bCycle (k - 2) x =
            m.choose (k - 1) - m.choose (k - 2) := by
          rw [← nestedIntervalSum_succ, ← hk_split, h2, ite_eq_left hk2]
        rw [h2', h1, ite_eq_left hk2]
        have hguard1 : (if 2 ≤ k - 1 then m.choose (k - 1 - 2) else 0) ≤ m.choose (k - 2) := by
          split_ifs with h3
          · exact choose_pred_le_choose (b := k - 2) (by omega) (by omega)
          · exact Nat.zero_le _
        have hguard2 : m.choose (k - 2) ≤ m.choose (k - 1) :=
          choose_pred_le_choose (b := k - 1) (by omega) (by omega)
        have hpas1 : (m + 1).choose (k - 1) = m.choose (k - 2) + m.choose (k - 1) := by
          rw [show k - 1 = (k - 2) + 1 from by omega, Nat.choose_succ_succ]
        have hpas2 : (m + 1).choose (k - 2) =
            (if 2 ≤ k - 1 then m.choose (k - 1 - 2) else 0) + m.choose (k - 2) := by
          split_ifs with h3
          · rw [show k - 2 = (k - 1 - 2) + 1 from by omega, Nat.choose_succ_succ]
          · have hk_eq : k = 2 := (by omega); subst hk_eq; simp
        rw [show m + 3 - 2 = m + 1 from by omega, show k - 2 + 1 = k - 1 from by omega,
          hpas1, hpas2]; omega

/-- Closed form for the path nested interval sum: for `1 ≤ n`, `1 ≤ k`, and `2 * k ≤ n + 2`,
`nestedIntervalSum bPath (k - 1) n = (n - 1).choose (k - 1) - (n - 1).choose (k - 2)`
(with the subtracted term `0` when `k = 1`). -/
theorem nestedIntervalSum_bPath_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n + 2) :
    nestedIntervalSum bPath (k - 1) n =
      (n - 1).choose (k - 1) - (if 2 ≤ k then (n - 1).choose (k - 2) else 0) := by
  rw [nestedIntervalSum_bPath_eq_bCycle, nestedIntervalSum_bCycle_eq (by omega) hk (by omega),
    show n + 1 - 2 = n - 1 from by omega]

private lemma bottomCyclePoset_nth_eq {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    {j : ℕ} (hj : j < k - 1) : posetNthExt (bottomCyclePoset hn hk hkn) j = bCycle j := by
  rw [posetNthExt_of_lt _ (by omega : j < k), PinnaclePoset.nth_def]
  let f : Fin k → ℕ := fun i ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + 1 else n
  have heq := (Finset.orderEmbOfFin_unique (bottomCyclePoset hn hk hkn).card_eq
    (fun i ↦ by rw [bottomCyclePoset_val, bottomCyclePinnacleSet_def]
                exact Finset.mem_image_of_mem f (Finset.mem_univ i))
    (fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> omega)).symm
  rw [congrFun heq ⟨j, by omega⟩]; dsimp only [f]
  rw [ite_eq_left (by dsimp; omega : (⟨j, by omega⟩ : Fin k).1 + 1 < k), bCycle_def]; omega

private lemma bottomPathPoset_nth_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n + 1)
    {j : ℕ} (hj : j < k - 1) : posetNthExt (bottomPathPoset hn hk hkn) j = bPath j := by
  rw [posetNthExt_of_lt _ (by omega : j < k), PinnaclePoset.nth_def]
  let f : Fin k → ℕ := fun i ↦ if i.1 + 1 < k then 2 * (i.1 + 1) else n
  have heq := (Finset.orderEmbOfFin_unique (bottomPathPoset hn hk hkn).card_eq
    (fun i ↦ by rw [bottomPathPoset_val, bottomPathPinnacleSet_def]
                exact Finset.mem_image_of_mem f (Finset.mem_univ i))
    (fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> omega)).symm
  rw [congrFun heq ⟨j, by omega⟩]; dsimp only [f]
  rw [ite_eq_left (by dsimp; omega : (⟨j, by omega⟩ : Fin k).1 + 1 < k), bPath_def]; omega

/-- For `3 ≤ n` and `1 ≤ k ≤ ⌊n / 2⌋`,
`pinnK C_n k = choose (n - 2) (k - 1) - choose (n - 2) (k - 2)` (with the subtracted term `0`
when `k = 1`). -/
theorem pinnK_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n / 2) :
    pinnK (SimpleGraph.cycleGraph n) k =
      (n - 2).choose (k - 1) - (if 2 ≤ k then (n - 2).choose (k - 2) else 0) := by
  have h2k : 2 * k ≤ n := (by omega)
  rw [pinnK_eq_nestedIntervalSum_card_of_isLeast hk (bottomCyclePoset hn hk h2k)
    (isLeast_bottomCyclePinnacleSet_general hn hk h2k), Fintype.card_fin,
    nestedIntervalSum_congr (fun j hj ↦ bottomCyclePoset_nth_eq hn hk h2k hj)]
  exact nestedIntervalSum_bCycle_eq (by omega) hk (by omega)

/-- Version of `pinnK_cycleGraph` without the conditional when `2 ≤ k`. -/
theorem pinnK_cycleGraph_of_two_le {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n / 2) :
    pinnK (SimpleGraph.cycleGraph n) k = (n - 2).choose (k - 1) - (n - 2).choose (k - 2) := by
  rw [pinnK_cycleGraph hn (by omega) hkn, ite_eq_left hk]

/-- For `2 ≤ n` and `1 ≤ k ≤ ⌈n / 2⌉`,
`pinnK P_n k = choose (n - 1) (k - 1) - choose (n - 1) (k - 2)` (with the subtracted term `0`
when `k = 1`). -/
theorem pinnK_pathGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ (n + 1) / 2) :
    pinnK (SimpleGraph.pathGraph n) k =
      (n - 1).choose (k - 1) - (if 2 ≤ k then (n - 1).choose (k - 2) else 0) := by
  have h2k : 2 * k ≤ n + 1 := (by omega)
  rw [pinnK_eq_nestedIntervalSum_card_of_isLeast hk (bottomPathPoset hn hk h2k)
    (isLeast_bottomPathPinnacleSet_general hn hk h2k), Fintype.card_fin,
    nestedIntervalSum_congr (fun j hj ↦ bottomPathPoset_nth_eq hn hk h2k hj)]
  exact nestedIntervalSum_bPath_eq (by omega) hk (by omega)

/-- Version of `pinnK_pathGraph` without the conditional when `2 ≤ k`. -/
theorem pinnK_pathGraph_of_two_le {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ (n + 1) / 2) :
    pinnK (SimpleGraph.pathGraph n) k = (n - 1).choose (k - 1) - (n - 1).choose (k - 2) := by
  rw [pinnK_pathGraph hn (by omega) hkn, ite_eq_left hk]

private lemma pinn_eq_choose_of_pinnK {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : 2 * (M - 1) ≤ N + 1)
    (hbound : ∀ S : Finset ℕ, IsPinnacleSet G S → S.card ≤ M)
    (hpinnK : ∀ k, 1 ≤ k → k ≤ M →
      pinnK G k = N.choose (k - 1) - (if 2 ≤ k then N.choose (k - 2) else 0)) :
    pinn G = N.choose (M - 1) := by
  have hpart : pinnacleSets G = (Finset.Icc 1 M).biUnion (pinnacleSetsOfCard G) := by
    ext S; simp only [mem_pinnacleSets_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_pinnacleSetsOfCard_iff]
    exact ⟨fun hS ↦ ⟨S.card, ⟨Finset.card_pos.mpr ⟨Fintype.card V, card_mem_of_isPinnacleSet hS⟩,
      hbound S hS⟩, hS, rfl⟩, fun ⟨_, _, hS, _⟩ ↦ hS⟩
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (pinnacleSetsOfCard G) := by
    intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro S ha hb; rw [mem_pinnacleSetsOfCard_iff] at ha hb; exact hab (ha.2.symm.trans hb.2)
  have hsum : pinn G = ∑ k ∈ Finset.Icc 1 M, pinnK G k := by
    rw [pinn_def, hpart, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun k _ ↦ (pinnK_def _ _).symm
  let f : ℕ → ℤ := fun j ↦ if j = 0 then 0 else (N.choose (j - 1) : ℤ)
  have hz : (pinn G : ℤ) = (N.choose (M - 1) : ℤ) := by
    rw [hsum, Nat.cast_sum]
    have hshift : ∑ k ∈ Finset.Icc 1 M, (pinnK G k : ℤ) = ∑ j ∈ Finset.range M, (f (j + 1) - f j) :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          Nat.add_sub_cancel j 1⟩)
        (fun k hk ↦ by
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩; rw [hpinnK k hk1 hkM]
          have hguard : (if 2 ≤ k then N.choose (k - 2) else 0) ≤ N.choose (k - 1) := by
            split_ifs with h2
            · exact choose_pred_le_choose (b := k - 1) (by omega) (by omega)
            · exact Nat.zero_le _
          rw [Nat.cast_sub hguard]; dsimp only [f]; rw [ite_eq_right (by omega : k - 1 + 1 ≠ 0)]
          simp only [Nat.add_sub_cancel]
          by_cases hk2 : 2 ≤ k
          · rw [ite_eq_left hk2, ite_eq_right (by omega : k - 1 ≠ 0)]; rfl
          · have hk_eq : k = 1 := (by omega); subst hk_eq; simp)
    rw [hshift, Finset.sum_range_sub f M]; dsimp only [f]
    rw [ite_eq_right (by omega : M ≠ 0), ite_eq_left rfl, sub_zero]
  exact Int.ofNat.inj hz

/-- For `3 ≤ n`, the total number of distinct pinnacle sets of `C_n` is
`choose (n - 2) (⌊n / 2⌋ - 1)`. -/
theorem pinn_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    pinn (SimpleGraph.cycleGraph n) = (n - 2).choose (n / 2 - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact pinn_eq_choose_of_pinnK (SimpleGraph.cycleGraph n)
    (Nat.succ_le_of_lt (Nat.div_pos (by omega) (by norm_num)))
    (by have := Nat.div_mul_le_self n 2; omega)
    (fun S hS ↦ card_le_half_of_isPinnacleSet_cycleGraph (by omega) hS)
    (fun k hk1 hkn ↦ pinnK_cycleGraph hn hk1 hkn)

/-- For `2 ≤ n`, the total number of distinct pinnacle sets of `P_n` is
`choose (n - 1) (⌈n / 2⌉ - 1)`. -/
theorem pinn_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    pinn (SimpleGraph.pathGraph n) = (n - 1).choose ((n + 1) / 2 - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact pinn_eq_choose_of_pinnK (SimpleGraph.pathGraph n)
    (Nat.succ_le_of_lt (Nat.div_pos (by omega) (by norm_num)))
    (by have := Nat.div_mul_le_self (n + 1) 2; omega)
    (fun _ hS ↦ card_le_ceil_half_of_isPinnacleSet_pathGraph hS)
    (fun k hk1 hkn ↦ pinnK_pathGraph hn hk1 hkn)

/-- Small-parameter verification against the Catalan-triangle tables for `C_7`, `C_8`, `P_6`, and
`P_7`. -/
theorem cycle_path_counting_table_checks :
    pinnK (SimpleGraph.cycleGraph 7) 3 = 5 ∧ pinnK (SimpleGraph.cycleGraph 8) 3 = 9 ∧
      pinnK (SimpleGraph.cycleGraph 8) 4 = 5 ∧ pinn (SimpleGraph.cycleGraph 7) = 10 ∧
      pinn (SimpleGraph.cycleGraph 8) = 20 ∧ pinnK (SimpleGraph.pathGraph 6) 3 = 5 ∧
      pinnK (SimpleGraph.pathGraph 7) 3 = 9 ∧ pinnK (SimpleGraph.pathGraph 7) 4 = 5 ∧
      pinn (SimpleGraph.pathGraph 6) = 10 ∧ pinn (SimpleGraph.pathGraph 7) = 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [pinnK_cycleGraph_of_two_le (by decide) (by decide) (by decide)]; decide)
    | (rw [pinn_cycleGraph (by decide)]; decide)
    | (rw [pinnK_pathGraph_of_two_le (by decide) (by decide) (by decide)]; decide)
    | (rw [pinn_pathGraph (by decide)]; decide)

end CycleAndPathCounts

end Papers.arxiv_2406_19562
