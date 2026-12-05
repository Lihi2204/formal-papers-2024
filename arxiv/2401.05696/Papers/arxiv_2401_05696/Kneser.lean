module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Position Polynomial and Unimodality of Kneser Graphs `K(n, 2)`

Formalization of Section 4, Theorem 4.2 (`thm:kneser`) of `arXiv:2401.05696` (*General Position
Polynomials* by Vesna Iršič, Sandi Klavžar, Gregor Rus, and James Tuite) under standard Lean
axioms: diameter-`2` metric characterization of `K(n, 2)`, explicit formula
`generalPositionPoly_kneserGraph_two` via cliques/stars/triangles/mixed `4`-set subsets,
`generalPositionNum_kneserGraph_two`, and unimodality `isUnimodal_kneserGraph_two` (`2 ≤ n ≤ 16`
on exact coefficients and `n ≥ 17` via integer square comparison on `a_k - a_{k+1}`).

## Main declarations

- `Papers.arxiv_2401_05696.reachable_kneserGraph_two`
- `Papers.arxiv_2401_05696.dist_kneserGraph_two_eq_two`
- `Papers.arxiv_2401_05696.isGeneralPositionSet_kneserGraph_two_of_le_four`
- `Papers.arxiv_2401_05696.isGeneralPositionSet_kneserGraph_two_iff`
- `Papers.arxiv_2401_05696.generalPositionPoly_kneserGraph_two_coeff`
- `Papers.arxiv_2401_05696.generalPositionPoly_kneserGraph_two`
- `Papers.arxiv_2401_05696.generalPositionNum_kneserGraph_two`
- `Papers.arxiv_2401_05696.isUnimodal_kneserGraph_two`

## Source correspondence

- `main.tex`, Section 4 (`sec:unimodality`, lines 452–491):
  Theorem 4.2 (`thm:kneser`, `isUnimodal_kneserGraph_two`) and polynomial formula (lines 467–469,
  `generalPositionPoly_kneserGraph_two`).

## Formalization Notes

Note on `main.tex` lines 460–467 (Theorem 4.2 and lines 467–469
hold verbatim for all `n ≥ 2`):
- Lines 460–462 write `gp(K(n, 2)) = 6` for `n ≤ 6`, omitting `n = 2` (`1`) and `n = 3` (`3`);
  the true formula is `1` (`n = 2`), `3` (`n = 3`), `6` (`4 ≤ n ≤ 6`), and `n - 1` (`n ≥ 7`).
- Line 464 writes `\binom{6}{2}\binom{n}{4} = 12\binom{n}{4}` in prose; line 467 gives
  `15\binom{n}{4} x^4`.
- Line 466 writes the upper sum index as `n - 1`, whereas `gp(K(n, 2)) = 6 > n - 1` across
  `4 ≤ n ≤ 6` (degree `6`) and `gp(K(3, 2)) = 3 > n - 1 = 2` (degree `3`), with the
  `x^3, x^4, x^5, x^6` terms appearing explicitly in line 467.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

private abbrev K2 (V : Type*) := {u : Finset V // u.card = 2}

section KneserMetric

private lemma card_union_le_three_of_not_disjoint {V : Type*} [DecidableEq V]
    {s t : K2 V} (hnd : ¬ Disjoint s.1 t.1) : (s.1 ∪ t.1).card ≤ 3 := by
  have h1 := Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
  have h := Finset.card_union_add_card_inter s.1 t.1
  rw [s.2, t.2] at h; omega

private lemma exists_disjoint_k2 {V : Type*} [Fintype V]
    (hV : 5 ≤ Fintype.card V) (s t : K2 V) (hnd : ¬ Disjoint s.1 t.1) :
    ∃ w : K2 V, Disjoint s.1 w.1 ∧ Disjoint w.1 t.1 := by
  classical
  have hu := card_union_le_three_of_not_disjoint hnd
  have hcomp : 2 ≤ (Finset.univ \ (s.1 ∪ t.1)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
  obtain ⟨w₀, hw₀sub, hw₀card⟩ := Finset.exists_subset_card_eq hcomp
  refine ⟨⟨w₀, hw₀card⟩, Finset.disjoint_right.mpr fun x hx hxs ↦ ?_,
    Finset.disjoint_left.mpr fun x hx hxt ↦ ?_⟩ <;>
    exact (Finset.mem_sdiff.mp (hw₀sub hx)).2 (by simp [*])

/-- For `5 ≤ Nat.card V`, any two vertices of `kneserGraph V 2` are reachable. -/
theorem reachable_kneserGraph_two {V : Type*} [Finite V] (hV : 5 ≤ Nat.card V)
    (s t : {u : Finset V // u.card = 2}) : (SimpleGraph.kneserGraph V 2).Reachable s t := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hV' : 5 ≤ Fintype.card V := Nat.card_eq_fintype_card (α := V) ▸ hV
  by_cases hst : s = t
  · subst hst; exact Reachable.refl s
  · by_cases hdj : Disjoint s.1 t.1
    · exact Adj.reachable ((kneserGraph_adj_iff_disjoint (by omega) s t).mpr hdj)
    · obtain ⟨w, hsw, hwt⟩ := exists_disjoint_k2 hV' s t hdj
      exact ((kneserGraph_adj_iff_disjoint (by omega) s w).mpr hsw).reachable.trans
        ((kneserGraph_adj_iff_disjoint (by omega) w t).mpr hwt).reachable

/-- For `5 ≤ Nat.card V`, every two distinct non-adjacent vertices of `kneserGraph V 2` have
distance `2`. -/
theorem dist_kneserGraph_two_eq_two {V : Type*} [Finite V] (hV : 5 ≤ Nat.card V)
    {s t : {u : Finset V // u.card = 2}} (hst : s ≠ t) (hnd : ¬ Disjoint s.1 t.1) :
    (SimpleGraph.kneserGraph V 2).dist s t = 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨w, hsw, hwt⟩ := exists_disjoint_k2 (Nat.card_eq_fintype_card (α := V) ▸ hV) s t hnd
  have h1 := (kneserGraph_adj_iff_disjoint (by omega) s w).mpr hsw
  have h2 := (kneserGraph_adj_iff_disjoint (by omega) w t).mpr hwt
  have hle : (kneserGraph V 2).dist s t ≤ 2 := dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
  have hne0 : (kneserGraph V 2).dist s t ≠ 0 := fun h0 ↦
    hst ((Reachable.dist_eq_zero_iff (reachable_kneserGraph_two hV s t)).mp h0)
  have hne1 : (kneserGraph V 2).dist s t ≠ 1 := fun h1' ↦ by
    rw [dist_eq_one_iff_adj, kneserGraph_adj_iff_disjoint (by omega)] at h1'; exact hnd h1'
  omega

private lemma dist_kneserGraph_two_le_two {V : Type*} [Finite V] (hV : 5 ≤ Nat.card V)
    (s t : K2 V) : (SimpleGraph.kneserGraph V 2).dist s t ≤ 2 := by
  classical
  by_cases hst : s = t
  · subst hst; simp
  · by_cases hdj : Disjoint s.1 t.1
    · rw [dist_eq_one_iff_adj.mpr ((kneserGraph_adj_iff_disjoint (by omega) s t).mpr hdj)]; omega
    · rw [dist_kneserGraph_two_eq_two hV hst hdj]

private lemma adj_kneserGraph_two_card_four_unique {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 4) {s w : K2 V} (hsw : (kneserGraph V 2).Adj s w) :
    w.1 = Finset.univ \ s.1 := by
  rw [kneserGraph_adj_iff_disjoint (by omega)] at hsw
  exact Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hsw hx⟩)
    (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV, s.2, w.2])

private lemma walk_kneserGraph_two_card_four {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 4) {s t : K2 V} (p : (kneserGraph V 2).Walk s t) :
    t.1 = s.1 ∨ t.1 = Finset.univ \ s.1 := by
  induction p with
  | nil => left; rfl
  | @cons a b _ hab _ ih =>
    have hb := adj_kneserGraph_two_card_four_unique hV hab
    rcases ih with h | h
    · right; rw [h, hb]
    · left; rw [h, hb]; ext x; simp

/-- For `Nat.card V ≤ 4`, every subset of vertices of `kneserGraph V 2` is a general position
set. -/
theorem isGeneralPositionSet_kneserGraph_two_of_le_four {V : Type*} [Finite V]
    (hV : Nat.card V ≤ 4) (S : Set {u : Finset V // u.card = 2}) :
    IsGeneralPositionSet (SimpleGraph.kneserGraph V 2) S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hV
  rcases lt_or_eq_of_le hV with hlt | heq
  · rw [kneserGraph_eq_bot_of_card_lt_two_mul (by omega), isGeneralPositionSet_iff_dist]
    rintro u v _ _ _ _ huv _ _ ⟨hr, _⟩; exact absurd (SimpleGraph.reachable_bot.mp hr) huv
  · rw [isGeneralPositionSet_iff_dist]
    rintro u v w _ _ _ huv huw hvw ⟨⟨p⟩, hd⟩
    have huv_adj : (kneserGraph V 2).Adj u v := by
      rcases walk_kneserGraph_two_card_four heq p with h | h
      · exact absurd (Subtype.ext h.symm) huv
      · rw [kneserGraph_adj_iff_disjoint (by omega), h]; exact disjoint_sdiff_self_right
    have hduv := dist_eq_one_iff_adj.mpr huv_adj
    have hruv : (kneserGraph V 2).Reachable u v := ⟨p⟩
    have hruw : (kneserGraph V 2).Reachable u w := by
      by_contra hnr
      rw [dist_eq_zero_of_not_reachable hnr, zero_add] at hd
      have hvw_r : (kneserGraph V 2).Reachable w v := by
        by_contra hnr2; rw [dist_eq_zero_of_not_reachable hnr2] at hd; omega
      exact hnr (hruv.trans hvw_r.symm)
    have h1 := hruw.pos_dist_of_ne huw
    have h2 := (hruv.symm.trans hruw).symm.pos_dist_of_ne hvw.symm
    omega

/-- A vertex set `S` in `kneserGraph V 2` is in general position if and only if it induces no
`P_3`. -/
theorem isGeneralPositionSet_kneserGraph_two_iff {V : Type*} [Finite V]
    {S : Set {u : Finset V // u.card = 2}} :
    IsGeneralPositionSet (SimpleGraph.kneserGraph V 2) S ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
        (SimpleGraph.kneserGraph V 2).Adj u w →
          (SimpleGraph.kneserGraph V 2).Adj w v →
          u ≠ v → (SimpleGraph.kneserGraph V 2).Adj u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases h5 : 5 ≤ Nat.card V
  · rw [isGeneralPositionSet_iff_dist]
    refine ⟨fun hgp u hu v hv w hw huw hwv huv ↦ ?_,
      fun hp3 u v w hu hv hw huv huw hvw ⟨_, hd⟩ ↦ ?_⟩
    · by_contra hnad
      have h1 := dist_eq_one_iff_adj.mpr huw; have h2 := dist_eq_one_iff_adj.mpr hwv
      have hnd : ¬ Disjoint u.1 v.1 := by rwa [← kneserGraph_adj_iff_disjoint (by omega)]
      have h3 := dist_kneserGraph_two_eq_two h5 huv hnd
      exact hgp hu hv hw huv huw.ne hwv.ne.symm ⟨reachable_kneserGraph_two h5 u v, by omega⟩
    · have hle := dist_kneserGraph_two_le_two h5 u v
      have h1 := (reachable_kneserGraph_two h5 u w).pos_dist_of_ne huw
      have h2 := (reachable_kneserGraph_two h5 w v).pos_dist_of_ne hvw.symm
      have h1' := dist_eq_one_iff_adj.mpr (hp3 u hu v hv w hw
        (dist_eq_one_iff_adj.mp (by omega)) (dist_eq_one_iff_adj.mp (by omega)) huv)
      omega
  · have h4 : Nat.card V ≤ 4 := by omega
    refine ⟨fun _ u _ v _ w _ huw hwv huv ↦ ?_,
      fun _ ↦ isGeneralPositionSet_kneserGraph_two_of_le_four h4 S⟩
    have h4' : Fintype.card V ≤ 4 := Nat.card_eq_fintype_card (α := V) ▸ h4
    rcases lt_or_eq_of_le h4' with hlt | heq
    · rw [kneserGraph_eq_bot_of_card_lt_two_mul (by omega)] at huw; exact absurd huw (by simp)
    · have h1 := adj_kneserGraph_two_card_four_unique heq huw
      have h2 := adj_kneserGraph_two_card_four_unique heq hwv
      exact absurd (Subtype.ext (show u.1 = v.1 by rw [h2, h1]; ext x; simp)) huv

end KneserMetric

section KneserCounting

private lemma exists_other_mem_of_card_two {V : Type*} [DecidableEq V] {s : Finset V}
    (hs : s.card = 2) {a : V} (ha : a ∈ s) : ∃ b : V, b ≠ a ∧ s = {a, b} := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha, hs])
  exact ⟨b, fun h ↦ (Finset.mem_erase.mp (hb ▸ Finset.mem_singleton_self b)).1 h,
    (Finset.insert_erase ha).symm.trans (by rw [hb])⟩

private lemma mem_eq_of_two_mem_card_two {V : Type*} [DecidableEq V] {s : Finset V}
    (hs : s.card = 2) {a b : V} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) : s = {a, b} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hs, Finset.card_pair hab])).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private lemma mem_or_mem_of_not_disjoint_pair {V : Type*} [DecidableEq V] {s : Finset V}
    {a b : V} (hnd : ¬ Disjoint s {a, b}) : a ∈ s ∨ b ∈ s := by
  obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
  rcases hx2 with rfl | rfl <;> [left; right] <;> exact hx1

private lemma subset_union_of_not_disjoint_disjoint {V : Type*} [DecidableEq V]
    {a b c : K2 V} (hab : Disjoint a.1 b.1) (hca : ¬ Disjoint c.1 a.1)
    (hcb : ¬ Disjoint c.1 b.1) : c.1 ⊆ a.1 ∪ b.1 := by
  obtain ⟨x, hxc, hxa⟩ := Finset.not_disjoint_iff.mp hca
  obtain ⟨y, hyc, hyb⟩ := Finset.not_disjoint_iff.mp hcb
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hab hxa (h ▸ hyb)
  rw [mem_eq_of_two_mem_card_two c.2 hxy hxc hyc]
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzy
  · exact Finset.mem_union_left _ hxa
  · rw [Finset.mem_singleton.mp hzy]; exact Finset.mem_union_right _ hyb

private def IsP3Free {V : Type*} (S : Finset (K2 V)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
    Disjoint u.1 w.1 → Disjoint w.1 v.1 → u ≠ v → Disjoint u.1 v.1

private def IsK2Clique {V : Type*} (S : Finset (K2 V)) : Prop :=
  (S : Set (K2 V)).Pairwise (fun u v ↦ Disjoint u.1 v.1)

private def IsK2Star {V : Type*} (S : Finset (K2 V)) : Prop :=
  ∃ c : V, ∀ u ∈ S, c ∈ u.1

private def IsK2Triangle {V : Type*} (S : Finset (K2 V)) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1) ∧ ¬ IsK2Star S

private def IsK2MixedFour {V : Type*} (S : Finset (K2 V)) : Prop :=
  IsP3Free S ∧ (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ Disjoint u.1 v.1) ∧
    (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ Disjoint u.1 v.1)

private lemma isK2Star_not_disjoint {V : Type*} {S : Finset (K2 V)} (hS : IsK2Star S) :
    ∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1 := by
  obtain ⟨c, hc⟩ := hS; exact fun u hu v hv ↦ Finset.not_disjoint_iff.mpr ⟨c, hc u hu, hc v hv⟩

private lemma isP3Free_iff_cases {V : Type*} {S : Finset (K2 V)} :
    IsP3Free S ↔ IsK2Clique S ∨ IsK2Star S ∨ IsK2Triangle S ∨ IsK2MixedFour S := by
  refine ⟨fun hP3 ↦ ?_, fun h ↦ ?_⟩
  · by_cases hcl : IsK2Clique S; · exact Or.inl hcl
    have hne : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ Disjoint u.1 v.1 := by
      simpa [IsK2Clique, Set.Pairwise] using hcl
    by_cases hed : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ Disjoint u.1 v.1
    · exact Or.inr (Or.inr (Or.inr ⟨hP3, hed, hne⟩))
    · push Not at hed
      have hnd : ∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1 := fun u hu v hv ↦ by
        by_cases huv : u = v
        · exact huv ▸ fun hd ↦ by simpa [Disjoint.eq_bot_of_self hd] using u.2
        · exact hed u hu v hv huv
      by_cases hst : IsK2Star S
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr (Or.inl ⟨hnd, hst⟩))
  · rcases h with h | h | h | h
    · exact fun _ hu _ hv _ _ _ _ huv ↦ h hu hv huv
    · exact fun u hu _ _ w hw huw ↦ absurd huw (isK2Star_not_disjoint h u hu w hw)
    · exact fun u hu _ _ w hw huw ↦ absurd huw (h.1 u hu w hw)
    · exact h.1

private lemma disjoint_classes {V : Type*} {S : Finset (K2 V)} (h2 : 2 ≤ S.card) :
    (IsK2Clique S → ¬ IsK2Star S ∧ ¬ IsK2Triangle S ∧ ¬ IsK2MixedFour S) ∧
    (IsK2Star S → ¬ IsK2Triangle S ∧ ¬ IsK2MixedFour S) ∧
    (IsK2Triangle S → ¬ IsK2MixedFour S) := by
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  refine ⟨fun hcl ↦ ⟨fun hst ↦ isK2Star_not_disjoint hst u₀ hu₀ v₀ hv₀ (hcl hu₀ hv₀ huv₀),
      fun htr ↦ htr.1 u₀ hu₀ v₀ hv₀ (hcl hu₀ hv₀ huv₀),
      fun hmx ↦ by obtain ⟨a, ha, b, hb, hab, hnd⟩ := hmx.2.2; exact hnd (hcl ha hb hab)⟩,
    fun hst ↦ ⟨fun htr ↦ htr.2 hst, fun hmx ↦ by
      obtain ⟨a, ha, b, hb, _, hdj⟩ := hmx.2.1; exact isK2Star_not_disjoint hst a ha b hb hdj⟩,
    fun htr hmx ↦ by obtain ⟨a, ha, b, hb, _, hdj⟩ := hmx.2.1; exact htr.1 a ha b hb hdj⟩

private def pairsFinset {V : Type*} (A : Finset V) : Finset (K2 V) :=
  (A.powersetCard 2).subtype (fun s ↦ s.card = 2)

private lemma mem_pairsFinset {V : Type*} {A : Finset V} {u : K2 V} :
    u ∈ pairsFinset A ↔ u.1 ⊆ A := by
  simp only [pairsFinset, Finset.mem_subtype, Finset.mem_powersetCard]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, u.2⟩⟩

private lemma card_pairsFinset {V : Type*} (A : Finset V) :
    (pairsFinset A).card = A.card.choose 2 := by
  rw [pairsFinset, Finset.card_subtype,
    Finset.filter_true_of_mem (fun s hs ↦ (Finset.mem_powersetCard.mp hs).2),
    Finset.card_powersetCard]

private lemma factorial_two_mul_div (k : ℕ) :
    Nat.factorial (2 * k) / (2 ^ k * Nat.factorial k) = Nat.doubleFactorial (2 * k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Nat.factorial_eq_mul_doubleFactorial (2 * m + 1), ← heq,
      Nat.doubleFactorial_two_mul (m + 1), Nat.mul_div_right _ (by positivity)]
    rfl

private lemma card_biUnion_clique {V : Type*} [DecidableEq V] {S : Finset (K2 V)}
    (hS : IsK2Clique S) : (S.biUnion Subtype.val).card = 2 * S.card := by
  rw [Finset.card_biUnion (fun u hu v hv huv ↦ hS hu hv huv),
    Finset.sum_congr rfl fun u _ ↦ u.2, Finset.sum_const, smul_eq_mul, mul_comm]

private noncomputable def pairingsFinset {V : Type*} [DecidableEq V] (A : Finset V) :
    Finset (Finset (K2 V)) :=
  @Finset.filter _ (fun S ↦ IsK2Clique S ∧ S.biUnion Subtype.val = A) (Classical.decPred _)
    (pairsFinset A).powerset

private lemma mem_pairingsFinset {V : Type*} [DecidableEq V] {A : Finset V}
    {S : Finset (K2 V)} :
    S ∈ pairingsFinset A ↔ IsK2Clique S ∧ S.biUnion Subtype.val = A := by
  rw [pairingsFinset, @Finset.mem_filter _ _ (Classical.decPred _) _ _, Finset.mem_powerset,
    and_iff_right_iff_imp]
  rintro ⟨_, hbi⟩ u hu
  exact mem_pairsFinset.mpr (hbi ▸ Finset.subset_biUnion_of_mem Subtype.val hu)

private lemma card_pairingsFinset {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) (A : Finset V), A.card = 2 * k →
      (pairingsFinset A).card = Nat.doubleFactorial (2 * k - 1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA; obtain rfl : A = ∅ := Finset.card_eq_zero.mp hA
    have heq : pairingsFinset (∅ : Finset V) = {∅} := by
      ext S; simp only [mem_pairingsFinset, Finset.mem_singleton]
      refine ⟨fun ⟨_, hbi⟩ ↦ Finset.eq_empty_of_forall_notMem fun s hs ↦ ?_,
        fun h ↦ by subst h; simp [IsK2Clique]⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [s.2]; omega)
      exact Finset.notMem_empty x (hbi ▸ Finset.mem_biUnion.mpr ⟨s, hs, hx⟩)
    rw [heq]; simp
  | succ m ih =>
    intro A hA
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a : V := Classical.choose hAne
    have ha : a ∈ A := Classical.choose_spec hAne
    let mkp (b : {b : V // b ∈ A.erase a}) : K2 V :=
      ⟨{a, b.1}, Finset.card_pair (Finset.ne_of_mem_erase b.2).symm⟩
    have hno_a {b : V} {T : Finset (K2 V)} (hT : T ∈ pairingsFinset ((A.erase a).erase b))
        {u : K2 V} (hau : a ∈ u.1) (huT : u ∈ T) : False := by
      have haB := (mem_pairingsFinset.mp hT).2 ▸ Finset.mem_biUnion.mpr ⟨u, huT, hau⟩
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp haB).2).1 rfl
    have hdecomp : pairingsFinset A = (A.erase a).attach.biUnion (fun b ↦
        (pairingsFinset ((A.erase a).erase b.1)).image (insert (mkp b))) := by
      ext S
      simp only [mem_pairingsFinset, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨hcl, hbi⟩
        obtain ⟨p, hpS, hap⟩ := Finset.mem_biUnion.mp (hbi.symm ▸ ha)
        obtain ⟨b, hba, hpeq⟩ := exists_other_mem_of_card_two p.2 hap
        have hb : b ∈ A.erase a := Finset.mem_erase.mpr
          ⟨hba, hbi ▸ Finset.mem_biUnion.mpr ⟨p, hpS, by rw [hpeq]; simp⟩⟩
        refine ⟨b, hb, S.erase p, ⟨fun u hu v hv huv ↦
            hcl (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) huv, ?_⟩,
          by rw [show mkp ⟨b, hb⟩ = p from Subtype.ext hpeq.symm, Finset.insert_erase hpS]⟩
        ext x; simp only [Finset.mem_biUnion, Finset.mem_erase]
        refine ⟨fun ⟨u, ⟨hup, huS⟩, hxu⟩ ↦ ?_, fun ⟨hxb, hxa, hxA⟩ ↦ ?_⟩
        · have hxp := Finset.disjoint_left.mp (hcl huS hpS hup) hxu
          rw [hpeq] at hxp; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxp
          exact ⟨hxp.2, hxp.1, hbi ▸ Finset.mem_biUnion.mpr ⟨u, huS, hxu⟩⟩
        · obtain ⟨u, huS, hxu⟩ := Finset.mem_biUnion.mp (hbi.symm ▸ hxA)
          refine ⟨u, ⟨fun hup ↦ ?_, huS⟩, hxu⟩
          rw [hup, hpeq] at hxu
          rcases Finset.mem_insert.mp hxu with rfl | h2
          · exact hxa rfl
          · exact hxb (Finset.mem_singleton.mp h2)
      · rintro ⟨b, hb, S', ⟨hS'cl, hS'bi⟩, rfl⟩
        have hdj_mkp {u : K2 V} (hu : u ∈ S') : Disjoint (mkp ⟨b, hb⟩).1 u.1 :=
          Finset.disjoint_left.mpr fun z hzm hzu ↦ by
            have hzB := hS'bi ▸ Finset.mem_biUnion.mpr ⟨u, hu, hzu⟩
            rcases Finset.mem_insert.mp hzm with rfl | hzm
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzB).2).1 rfl
            · exact (Finset.mem_erase.mp hzB).1 (Finset.mem_singleton.mp hzm)
        refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv <;>
            first | exact absurd rfl huv | exact hdj_mkp hv |
              exact (hdj_mkp hu).symm | exact hS'cl hu hv huv
        · obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
          rw [Finset.biUnion_insert, hS'bi]
          ext z; simp only [mkp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase]
          by_cases hza : z = a <;> by_cases hzb : z = b <;> simp_all
    have hdisj : Set.PairwiseDisjoint ((A.erase a).attach : Set {b // b ∈ A.erase a})
        (fun b ↦ (pairingsFinset ((A.erase a).erase b.1)).image (insert (mkp b))) := by
      intro b₁ _ b₂ _ hbne
      refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
      obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨S₂, hS₂m, hS₂eq⟩ := Finset.mem_image.mp hS₂
      rcases Finset.mem_insert.mp
          (hS₂eq.symm ▸ Finset.mem_insert_self (mkp b₁) S₁) with heq | hm
      · have hb1in : b₁.1 ∈ (mkp b₂).1 := by rw [← heq]; simp [mkp]
        simp only [mkp, Finset.mem_insert, Finset.mem_singleton] at hb1in
        exact hbne (Subtype.ext (hb1in.resolve_left (Finset.ne_of_mem_erase b₁.2)))
      · exact hno_a hS₂m (by simp [mkp]) hm
    have hinj (b : {b // b ∈ A.erase a}) : Set.InjOn (insert (mkp b))
        (pairingsFinset ((A.erase a).erase b.1) : Set (Finset (K2 V))) := by
      intro S₁ h₁ S₂ h₂ heq
      have h1 : mkp b ∉ S₁ := fun hm ↦ hno_a h₁ (by simp [mkp]) hm
      have h2 : mkp b ∉ S₂ := fun hm ↦ hno_a h₂ (by simp [mkp]) hm
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun T : Finset (K2 V) ↦ T.erase (mkp b)) heq
    have hterm : ∀ b ∈ (A.erase a).attach,
        ((pairingsFinset ((A.erase a).erase b.1)).image (insert (mkp b))).card =
          Nat.doubleFactorial (2 * m - 1) := fun b _ ↦ by
      rw [Finset.card_image_of_injOn (hinj b)]
      exact ih ((A.erase a).erase b.1)
        (by rw [Finset.card_erase_of_mem b.2, Finset.card_erase_of_mem ha, hA]; omega)
    rw [hdecomp, Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm,
      Finset.sum_const, Finset.card_attach, Finset.card_erase_of_mem ha, hA, smul_eq_mul]
    cases m with
    | zero => simp
    | succ m' =>
      rw [show 2 * (m' + 1 + 1) - 1 = 2 * (m' + 1) - 1 + 2 by omega, Nat.doubleFactorial_add_two]

private lemma card_clique_kneser {V : Type*} [Finite V] (k : ℕ) :
    Nat.card {S : Finset (K2 V) // IsK2Clique S ∧ S.card = k} =
      (Nat.card V).choose (2 * k) * Nat.doubleFactorial (2 * k - 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have e : {S : Finset (K2 V) // IsK2Clique S ∧ S.card = k} ≃
      Σ A : (Finset.univ : Finset V).powersetCard (2 * k),
        {S : Finset (K2 V) // S ∈ pairingsFinset A.1} :=
    { toFun := fun S ↦
        ⟨⟨S.1.biUnion Subtype.val, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [card_biUnion_clique S.2.1, S.2.2]⟩⟩,
          ⟨S.1, mem_pairingsFinset.mpr ⟨S.2.1, rfl⟩⟩⟩
      invFun := fun ⟨A, S⟩ ↦
        ⟨S.1, (mem_pairingsFinset.mp S.2).1, by
          have h := card_biUnion_clique (mem_pairingsFinset.mp S.2).1
          rw [(mem_pairingsFinset.mp S.2).2, (Finset.mem_powersetCard.mp A.2).2] at h; omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨A, hA⟩, ⟨S, hS⟩⟩ ↦ by
        obtain ⟨_, hbi⟩ := mem_pairingsFinset.mp hS; cases hbi; rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Nat.card_eq_fintype_card]
  have hterm : ∀ A : (Finset.univ : Finset V).powersetCard (2 * k),
      Nat.card {S : Finset (K2 V) // S ∈ pairingsFinset A.1} =
        Nat.doubleFactorial (2 * k - 1) := fun A ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact card_pairingsFinset k A.1 (Finset.mem_powersetCard.mp A.2).2
  simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe,
    Finset.card_powersetCard]

private lemma star_center_unique {V : Type*} {S : Finset (K2 V)} (h2 : 2 ≤ S.card)
    {c₁ c₂ : V} (hc₁ : ∀ u ∈ S, c₁ ∈ u.1) (hc₂ : ∀ u ∈ S, c₂ ∈ u.1) : c₁ = c₂ := by
  classical
  by_contra hne
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact huv (Subtype.ext ((mem_eq_of_two_mem_card_two u.2 hne (hc₁ u hu) (hc₂ u hu)).trans
    (mem_eq_of_two_mem_card_two v.2 hne (hc₁ v hv) (hc₂ v hv)).symm))

private def starEmbed {V : Type*} [DecidableEq V] (c : V) :
    {y : V // y ≠ c} ↪ K2 V where
  toFun y := ⟨{c, y.1}, Finset.card_pair y.2.symm⟩
  inj' y₁ y₂ h := by
    have h1 : y₁.1 ∈ ({c, y₂.1} : Finset V) := by
      simpa using congrArg (fun u : K2 V ↦ y₁.1 ∈ u.1) h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact Subtype.ext (h1.resolve_left y₁.2)

private lemma starEmbed_apply_val {V : Type*} [DecidableEq V] (c : V) (y : {y : V // y ≠ c}) :
    (starEmbed c y).1 = {c, y.1} := rfl

private def starSet {V : Type*} [DecidableEq V] (c : V) (T : Finset V) : Finset (K2 V) :=
  (T.subtype (· ≠ c)).map (starEmbed c)

private lemma card_star_in {V : Type*} [Finite V] (A : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    Nat.card {S : Finset (K2 V) // IsK2Star S ∧ (∀ u ∈ S, u.1 ⊆ A) ∧ S.card = k} =
      A.card * (A.card - 1).choose k := by
  classical
  have hstar_card (c : V) (T : Finset V) (hcT : c ∉ T) : (starSet c T).card = T.card := by
    rw [starSet, Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem]
    exact fun x hx h ↦ hcT (h ▸ hx)
  have hstar_bi (c : V) (T : Finset V) (hcT : c ∉ T) :
      ((starSet c T).biUnion Subtype.val).erase c = T := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_biUnion, starSet, Finset.mem_map, Finset.mem_subtype]
    constructor
    · rintro ⟨hxc, u, ⟨⟨y, hyc⟩, hyT, rfl⟩, hxu⟩
      rw [starEmbed_apply_val] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
      exact (hxu.resolve_left hxc) ▸ hyT
    · intro hxT; have hxc : x ≠ c := fun h ↦ hcT (h ▸ hxT)
      exact ⟨hxc, starEmbed c ⟨x, hxc⟩, ⟨⟨x, hxc⟩, hxT, rfl⟩, by rw [starEmbed_apply_val]; simp⟩
  have hstar_left (c : V) {S : Finset (K2 V)} (hcS : ∀ u ∈ S, c ∈ u.1) :
      starSet c ((S.biUnion Subtype.val).erase c) = S := by
    ext u
    simp only [starSet, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨y, hyc⟩, ⟨_, v, hvS, hyv⟩, rfl⟩
      have hveq : v = starEmbed c ⟨y, hyc⟩ :=
        Subtype.ext (mem_eq_of_two_mem_card_two v.2 hyc.symm (hcS v hvS) hyv)
      exact hveq ▸ hvS
    · intro huS; obtain ⟨y, hyc, hueq⟩ := exists_other_mem_of_card_two u.2 (hcS u huS)
      exact ⟨⟨y, hyc⟩, ⟨hyc, u, huS, by rw [hueq]; simp⟩, Subtype.ext hueq.symm⟩
  have e : {S : Finset (K2 V) // IsK2Star S ∧ (∀ u ∈ S, u.1 ⊆ A) ∧ S.card = k} ≃
      Σ c : A, (A.erase c.1).powersetCard k :=
    { toFun := fun S ↦
        let c := Classical.choose S.2.1
        have hcS := Classical.choose_spec S.2.1
        have hcA : c ∈ A := by
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.1.card)
          exact S.2.2.1 u₀ hu₀ (hcS u₀ hu₀)
        ⟨⟨c, hcA⟩, ⟨(S.1.biUnion Subtype.val).erase c, Finset.mem_powersetCard.mpr
          ⟨fun x hx ↦ by
            obtain ⟨hxc, hxbi⟩ := Finset.mem_erase.mp hx
            obtain ⟨u, huS, hxu⟩ := Finset.mem_biUnion.mp hxbi
            exact Finset.mem_erase.mpr ⟨hxc, S.2.2.1 u huS hxu⟩, by
            have := hstar_card c ((S.1.biUnion Subtype.val).erase c) (Finset.notMem_erase _ _)
            rw [hstar_left c hcS, S.2.2.2] at this; exact this.symm⟩⟩⟩
      invFun := fun ⟨c, T⟩ ↦
        have hT := Finset.mem_powersetCard.mp T.2
        have hcT : c.1 ∉ T.1 := fun hm ↦ (Finset.mem_erase.mp (hT.1 hm)).1 rfl
        ⟨starSet c.1 T.1,
          ⟨c.1, fun u hu ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hu; rw [starEmbed_apply_val]; simp⟩,
          fun u hu z hz ↦ by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
            rcases Finset.mem_insert.mp hz with rfl | hzy
            · exact c.2
            · exact (Finset.mem_singleton.mp hzy) ▸
                Finset.mem_of_mem_erase (hT.1 (Finset.mem_subtype.mp hy)),
          (hstar_card c.1 T.1 hcT).trans hT.2⟩
      left_inv := fun S ↦ Subtype.ext (hstar_left _ (Classical.choose_spec S.2.1))
      right_inv := fun ⟨c, T⟩ ↦ by
        have hT := Finset.mem_powersetCard.mp T.2
        have hcT : c.1 ∉ T.1 := fun hm ↦ (Finset.mem_erase.mp (hT.1 hm)).1 rfl
        have hScard : (starSet c.1 T.1).card = k := (hstar_card c.1 T.1 hcT).trans hT.2
        have hc1 : ∀ u ∈ starSet c.1 T.1, c.1 ∈ u.1 := fun u hu ↦ by
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hu; rw [starEmbed_apply_val]; simp
        have hst : IsK2Star (starSet c.1 T.1) := ⟨c.1, hc1⟩
        have hc_eq : Classical.choose hst = c.1 :=
          star_center_unique (by omega) (Classical.choose_spec hst) hc1
        have hmk : ∀ (c' : A) (h : c' = c) (T' : (A.erase c'.1).powersetCard k),
            T'.1 = T.1 → (⟨c', T'⟩ : Σ x : A, (A.erase x.1).powersetCard k) = ⟨c, T⟩ := by
          rintro c' rfl T' hT'; exact congrArg (Sigma.mk c') (Subtype.ext hT')
        exact hmk _ (Subtype.ext hc_eq) _
          (by dsimp only; rw [hc_eq]; exact hstar_bi c.1 T.1 hcT) }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hterm : ∀ c : A,
      Nat.card ((A.erase c.1).powersetCard k) = (A.card - 1).choose k := fun c ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem c.2]
  simp only [hterm, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe]

private lemma isK2Triangle_structure {V : Type*} [DecidableEq V] {S : Finset (K2 V)}
    (h2 : 2 ≤ S.card) (hTr : IsK2Triangle S) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      S.biUnion Subtype.val = {a, b, c} ∧ S = pairsFinset {a, b, c} := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨a, ha₁, ha₂⟩ := Finset.not_disjoint_iff.mp (hTr.1 u₁ hu₁ u₂ hu₂)
  obtain ⟨b, hba, hu₁_eq⟩ := exists_other_mem_of_card_two u₁.2 ha₁
  obtain ⟨c, hca, hu₂_eq⟩ := exists_other_mem_of_card_two u₂.2 ha₂
  have hbc : b ≠ c := fun heq ↦ hu₁₂ (Subtype.ext (hu₁_eq.trans (heq ▸ hu₂_eq.symm)))
  have hnotstar : ¬ (∀ u ∈ S, a ∈ u.1) := fun h ↦ hTr.2 ⟨a, h⟩
  push Not at hnotstar
  obtain ⟨u₃, hu₃, hau₃⟩ := hnotstar
  have hbu₃ : b ∈ u₃.1 :=
    (mem_or_mem_of_not_disjoint_pair (hu₁_eq ▸ hTr.1 u₃ hu₃ u₁ hu₁)).resolve_left hau₃
  have hcu₃ : c ∈ u₃.1 :=
    (mem_or_mem_of_not_disjoint_pair (hu₂_eq ▸ hTr.1 u₃ hu₃ u₂ hu₂)).resolve_left hau₃
  have hu₃_eq : u₃.1 = {b, c} := mem_eq_of_two_mem_card_two u₃.2 hbc hbu₃ hcu₃
  have hsub : ∀ u ∈ S, u.1 ⊆ ({a, b, c} : Finset V) := by
    intro u hu; by_contra hnsub
    obtain ⟨x, hxu, hxabc⟩ := Finset.not_subset.mp hnsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxabc
    obtain ⟨y, _, hu_eq⟩ := exists_other_mem_of_card_two u.2 hxu
    have hy12 (v : K2 V) (hv : v ∈ S) {p q : V} (hv_eq : v.1 = {p, q})
        (hxp : x ≠ p) (hxq : x ≠ q) : y = p ∨ y = q := by
      have hnd := hTr.1 u hu v hv; rw [hu_eq, hv_eq] at hnd
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl
      · rcases hz2 with rfl | rfl <;> contradiction
      · exact hz2
    have hya := hy12 u₁ hu₁ hu₁_eq hxabc.1 hxabc.2.1
    have hyc := hy12 u₂ hu₂ hu₂_eq hxabc.1 hxabc.2.2
    rcases hy12 u₃ hu₃ hu₃_eq hxabc.2.1 hxabc.2.2 with rfl | rfl
    · rcases hyc with h | h <;> [exact hba h; exact hbc h]
    · rcases hya with h | h <;> [exact hca h; exact hbc.symm h]
  refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_, ?_⟩
  · refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr hsub) (fun x hx ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨u₁, hu₁, by rw [hu₁_eq]; simp⟩
    · exact Finset.mem_biUnion.mpr ⟨u₁, hu₁, by rw [hu₁_eq]; simp⟩
    · exact Finset.mem_biUnion.mpr ⟨u₂, hu₂, by rw [hu₂_eq]; simp⟩
  · ext u; rw [mem_pairsFinset]
    refine ⟨fun hu ↦ hsub u hu, fun hu ↦ ?_⟩
    by_cases hau : a ∈ u.1
    · obtain ⟨x, hxa, hueq⟩ := exists_other_mem_of_card_two u.2 hau
      have hx3 : x ∈ ({a, b, c} : Finset V) := hu (by rw [hueq]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
      rcases hx3 with rfl | rfl | rfl
      · exact absurd rfl hxa
      · exact (Subtype.ext (hueq.trans hu₁_eq.symm)) ▸ hu₁
      · exact (Subtype.ext (hueq.trans hu₂_eq.symm)) ▸ hu₂
    · have hbc_sub : u.1 ⊆ {b, c} := fun z hz ↦ by
        have hz3 := hu hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
        rcases hz3 with rfl | rfl | rfl <;> [exact absurd hz hau; left; right] <;> rfl
      exact (Subtype.ext ((Finset.eq_of_subset_of_card_le hbc_sub
        (by rw [u.2, Finset.card_pair hbc])).trans hu₃_eq.symm)) ▸ hu₃

private lemma card_triangle_in {V : Type*} (A : Finset V) (k : ℕ) (hk : 2 ≤ k) :
    Nat.card {S : Finset (K2 V) // IsK2Triangle S ∧ (∀ u ∈ S, u.1 ⊆ A) ∧ S.card = k} =
      if k = 3 then A.card.choose 3 else 0 := by
  classical
  by_cases hk3 : k = 3
  · subst hk3; simp only [↓reduceIte]
    have htri (T : Finset V) (hT3 : T.card = 3) : IsK2Triangle (pairsFinset T) ∧
        (pairsFinset T).card = 3 ∧ (pairsFinset T).biUnion Subtype.val = T := by
      refine ⟨⟨fun u hu v hv hdj ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩,
          by rw [card_pairsFinset, hT3]; decide, ?_⟩
      · have h4 : (u.1 ∪ v.1).card = 4 := by rw [Finset.card_union_of_disjoint hdj, u.2, v.2]
        have hle := Finset.card_le_card
          (Finset.union_subset (mem_pairsFinset.mp hu) (mem_pairsFinset.mp hv))
        omega
      · have her : 2 ≤ (T.erase x).card := by
          by_cases hxT : x ∈ T
          · rw [Finset.card_erase_of_mem hxT, hT3]
          · rw [Finset.erase_eq_of_notMem hxT, hT3]; omega
        obtain ⟨u₀, hu₀sub, hu₀card⟩ := Finset.exists_subset_card_eq her
        have huS : ⟨u₀, hu₀card⟩ ∈ pairsFinset T :=
          mem_pairsFinset.mpr (hu₀sub.trans (Finset.erase_subset _ _))
        exact (Finset.mem_erase.mp (hu₀sub (hx _ huS))).1 rfl
      · refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun _ hu ↦ mem_pairsFinset.mp hu)
          fun z hzT ↦ ?_
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hzT, hT3]; omega)
        obtain ⟨hyz, hyT⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_biUnion.mpr ⟨⟨{z, y}, Finset.card_pair hyz.symm⟩,
          mem_pairsFinset.mpr fun w hw ↦ ?_, by simp⟩
        rcases Finset.mem_insert.mp hw with rfl | hwy
        · exact hzT
        · exact (Finset.mem_singleton.mp hwy) ▸ hyT
    have e : {S : Finset (K2 V) // IsK2Triangle S ∧ (∀ u ∈ S, u.1 ⊆ A) ∧ S.card = 3} ≃
        A.powersetCard 3 :=
      { toFun := fun S ↦
          ⟨S.1.biUnion Subtype.val, Finset.mem_powersetCard.mpr
            ⟨Finset.biUnion_subset.mpr S.2.2.1, by
              obtain ⟨a, b, c, hab, hac, hbc, hbi, _⟩ := isK2Triangle_structure (by omega) S.2.1
              rw [hbi, Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]⟩⟩
        invFun := fun T ↦
          have hT := Finset.mem_powersetCard.mp T.2; have h := htri T.1 hT.2
          ⟨pairsFinset T.1, h.1, fun u hu ↦ (mem_pairsFinset.mp hu).trans hT.1, h.2.1⟩
        left_inv := fun S ↦ Subtype.ext (by
          dsimp only; obtain ⟨a, b, c, _, _, _, hbi, hSeq⟩ :=
            isK2Triangle_structure (by omega) S.2.1
          rw [hbi, hSeq])
        right_inv := fun T ↦ Subtype.ext (htri T.1 (Finset.mem_powersetCard.mp T.2).2).2.2 }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  · simp only [hk3, ↓reduceIte]
    exact @Nat.card_of_isEmpty _ ⟨fun S ↦ by
      obtain ⟨a, b, c, hab, hac, hbc, _, hSeq⟩ := isK2Triangle_structure (by omega) S.2.1
      have h3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
      have hc : S.1.card = 3 := by rw [hSeq, card_pairsFinset, h3]; decide
      exact hk3 (S.2.2.2.symm.trans hc)⟩

private lemma isK2MixedFour_biUnion_card {V : Type*} [DecidableEq V] {S : Finset (K2 V)}
    (hS : IsK2MixedFour S) : (S.biUnion Subtype.val).card = 4 := by
  obtain ⟨hP3, ⟨a, ha, b, hb, hab, hdj⟩, ⟨u₀, hu₀, v₀, hv₀, huv₀, hnd₀⟩⟩ := hS
  have hsub : ∀ c ∈ S, c.1 ⊆ a.1 ∪ b.1 := by
    intro c hc
    by_cases hca : ¬ Disjoint c.1 a.1
    · by_cases hcb : ¬ Disjoint c.1 b.1
      · exact subset_union_of_not_disjoint_disjoint hdj hca hcb
      · push Not at hcb
        by_cases heq : c = a
        · rw [heq]; exact Finset.subset_union_left
        · exact absurd (hP3 c hc a ha b hb hcb hdj.symm heq) hca
    · push Not at hca
      by_cases heqb : c = b
      · rw [heqb]; exact Finset.subset_union_right
      · have hcb : Disjoint c.1 b.1 := hP3 c hc b hb a ha hca hdj heqb
        have hca_ne : c ≠ a := fun h ↦ by simpa [Disjoint.eq_bot_of_self (h ▸ hca)] using a.2
        have htri : ({a, b, c} : Finset (K2 V)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h ↦ heqb h.symm)]
          simp [hab, hca_ne.symm]
        have hmemS : ∀ w ∈ ({a, b, c} : Finset (K2 V)), w ∈ S := fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hdisj_all :
            ∀ x ∈ S, ∀ y ∈ ({a, b, c} : Finset (K2 V)), x ≠ y → Disjoint x.1 y.1 := by
          intro x hx y hy hxy
          have hex : ∃ z ∈ ({a, b, c} : Finset (K2 V)), z ≠ x ∧ Disjoint x.1 z.1 := by
            by_contra hno; push Not at hno
            by_cases hxa : x = a; · exact hno b (by simp) (hxa ▸ hab).symm (hxa ▸ hdj)
            by_cases hxb : x = b; · exact hno a (by simp) (hxb ▸ hab.symm).symm (hxb ▸ hdj.symm)
            by_cases hxc : x = c; · exact hno a (by simp) (Ne.symm hxa) (hxc ▸ hca)
            obtain ⟨p, hpx, hpa⟩ := Finset.not_disjoint_iff.mp (hno a (by simp) (Ne.symm hxa))
            obtain ⟨q, hqx, hqb⟩ := Finset.not_disjoint_iff.mp (hno b (by simp) (Ne.symm hxb))
            obtain ⟨r, hrx, hrc⟩ := Finset.not_disjoint_iff.mp (hno c (by simp) (Ne.symm hxc))
            have hpq : p ≠ q := fun h ↦ Finset.disjoint_left.mp hdj hpa (h ▸ hqb)
            have hpr : p ≠ r := fun h ↦ Finset.disjoint_right.mp hca hpa (h ▸ hrc)
            have hqr : q ≠ r := fun h ↦ Finset.disjoint_right.mp hcb hqb (h ▸ hrc)
            have hle := Finset.card_le_card
              (Finset.insert_subset hpx (Finset.insert_subset hqx
                (Finset.singleton_subset_iff.mpr hrx)))
            rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
              Finset.card_pair hqr, x.2] at hle
            omega
          obtain ⟨z, hz3, hzx, hxz_dj⟩ := hex
          by_cases hyz : y = z
          · exact hyz ▸ hxz_dj
          · have hzy_dj : Disjoint z.1 y.1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 hy
              rcases hz3 with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                first | exact absurd rfl hyz | exact hdj | exact hdj.symm |
                  exact hca | exact hca.symm | exact hcb | exact hcb.symm
            exact hP3 x hx y (hmemS y hy) z (hmemS z hz3) hxz_dj hzy_dj hxy
        obtain ⟨z, hz3, hzn⟩ : ∃ z ∈ ({a, b, c} : Finset (K2 V)), z ≠ u₀ ∧ z ≠ v₀ := by
          by_contra hno; push Not at hno
          have hsub3 : ({a, b, c} : Finset (K2 V)) ⊆ {u₀, v₀} := fun z hz ↦ by
            by_cases hzu : z = u₀
            · exact hzu ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hno z hz hzu))
          have hle := (Finset.card_le_card hsub3).trans Finset.card_le_two; omega
        exact absurd (hP3 u₀ hu₀ v₀ hv₀ z (hmemS z hz3)
          (hdisj_all u₀ hu₀ z hz3 hzn.1.symm)
          (hdisj_all v₀ hv₀ z hz3 hzn.2.symm).symm huv₀) hnd₀
  have hbi : S.biUnion Subtype.val = a.1 ∪ b.1 :=
    Finset.Subset.antisymm (Finset.biUnion_subset.mpr hsub)
      (Finset.union_subset (Finset.subset_biUnion_of_mem Subtype.val ha)
        (Finset.subset_biUnion_of_mem Subtype.val hb))
  rw [hbi, Finset.card_union_of_disjoint hdj, a.2, b.2]

private noncomputable def mixedFourFiber {V : Type*} (A : Finset V) (k : ℕ) :
    Finset (Finset (K2 V)) :=
  @Finset.filter _ (fun S ↦ ¬ (∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1)) (Classical.decPred _)
    ((pairsFinset A).powersetCard k)

private lemma mem_mixedFourFiber {V : Type*} {A : Finset V} {k : ℕ}
    {S : Finset (K2 V)} :
    S ∈ mixedFourFiber A k ↔
      (∀ u ∈ S, u.1 ⊆ A) ∧ S.card = k ∧ ¬ (∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1) := by
  rw [mixedFourFiber, @Finset.mem_filter _ _ (Classical.decPred _) _ _, Finset.mem_powersetCard]
  refine ⟨fun ⟨⟨hsub, hcard⟩, hnd⟩ ↦ ⟨fun u hu ↦ mem_pairsFinset.mp (hsub hu), hcard, hnd⟩,
    fun ⟨hsub, hcard, hnd⟩ ↦ ⟨⟨fun u hu ↦ mem_pairsFinset.mpr (hsub u hu), hcard⟩, hnd⟩⟩

private lemma card_mixedFourFiber {V : Type*} [Finite V] (A : Finset V)
    (hA4 : A.card = 4) {k : ℕ} (hk : 3 ≤ k) :
    (mixedFourFiber A k).card =
      if k = 3 then 12 else if k = 4 then 15 else
        if k = 5 then 6 else if k = 6 then 1 else 0 := by
  classical
  let c4 : ℕ :=
    if k = 3 then 12 else if k = 4 then 15 else if k = 5 then 6 else if k = 6 then 1 else 0
  have hsplit := ((pairsFinset A).powersetCard k).card_filter_add_card_filter_not
    (fun S ↦ ¬ (∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1))
  have hfib : ((pairsFinset A).powersetCard k |>.filter
      (fun S ↦ ¬ (∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1))).card = (mixedFourFiber A k).card := by
    congr 1; ext S; simp only [Finset.mem_filter, mixedFourFiber]
  have hnot : ((pairsFinset A).powersetCard k |>.filter
      (fun S ↦ ¬ ¬ (∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1))).card =
      A.card * (A.card - 1).choose k + (if k = 3 then A.card.choose 3 else 0) := by
    have e_st : ↥((pairsFinset A).powersetCard k |>.filter
          (fun S ↦ ¬ ¬ (∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint u.1 v.1))) ≃
        ({S : Finset (K2 V) // IsK2Star S ∧ (∀ u ∈ S, u.1 ⊆ A) ∧ S.card = k} ⊕
         {S : Finset (K2 V) // IsK2Triangle S ∧ (∀ u ∈ S, u.1 ⊆ A) ∧ S.card = k}) :=
      { toFun := fun ⟨S, hS⟩ ↦
          have hSf := Finset.mem_filter.mp hS
          have hS1' := Finset.mem_powersetCard.mp hSf.1
          have hsub : ∀ u ∈ S, u.1 ⊆ A := fun u hu ↦ mem_pairsFinset.mp (hS1'.1 hu)
          if hst : IsK2Star S then Sum.inl ⟨S, hst, hsub, hS1'.2⟩
          else Sum.inr ⟨S, ⟨not_not.mp hSf.2, hst⟩, hsub, hS1'.2⟩
        invFun := fun x ↦ match x with
          | Sum.inl ⟨S, hst, hsub, hcard⟩ => ⟨S, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨fun u hu ↦ mem_pairsFinset.mpr (hsub u hu), hcard⟩,
              not_not_intro (isK2Star_not_disjoint hst)⟩⟩
          | Sum.inr ⟨S, htr, hsub, hcard⟩ => ⟨S, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨fun u hu ↦ mem_pairsFinset.mpr (hsub u hu), hcard⟩,
              not_not_intro htr.1⟩⟩
        left_inv := fun ⟨S, _⟩ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨S, _, _, _⟩ | ⟨S, htr, _, _⟩ <;> dsimp only <;>
            split_ifs <;> first | rfl | exact absurd ‹IsK2Star S› htr.2 }
    have hnc := Nat.card_congr e_st
    rw [Nat.card_sum, card_star_in A (by omega), card_triangle_in A k (by omega),
      Nat.card_eq_fintype_card, Fintype.card_coe] at hnc
    exact hnc
  rw [hfib, hnot, Finset.card_powersetCard, card_pairsFinset, hA4] at hsplit
  have hnum : (4 * (4 - 1).choose k + if k = 3 then (4 : ℕ).choose 3 else 0) + c4 =
      ((4 : ℕ).choose 2).choose k := by
    dsimp only [c4]
    by_cases hk6 : k ≤ 6
    · interval_cases k <;> decide
    · have h0 : ((4 : ℕ).choose 2).choose k = 0 :=
        Nat.choose_eq_zero_of_lt (by rw [show (4 : ℕ).choose 2 = 6 by decide]; omega)
      have h0' : (3 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
        show k ≠ 6 by omega, ↓reduceIte, add_zero, h0', mul_zero, h0]
  omega

private lemma card_mixedFour_kneser {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k) :
    Nat.card {S : Finset (K2 V) // IsK2MixedFour S ∧ S.card = k} =
      (if k = 3 then 12 else if k = 4 then 15 else if k = 5 then 6 else if k = 6 then 1 else 0) *
        (Nat.card V).choose 4 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have e : {S : Finset (K2 V) // IsK2MixedFour S ∧ S.card = k} ≃
      Σ A : (Finset.univ : Finset V).powersetCard 4,
        {S : Finset (K2 V) // S ∈ mixedFourFiber A.1 k} :=
    { toFun := fun S ↦
        ⟨⟨S.1.biUnion Subtype.val, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, isK2MixedFour_biUnion_card S.2.1⟩⟩,
          ⟨S.1, mem_mixedFourFiber.mpr ⟨fun u hu ↦ Finset.subset_biUnion_of_mem Subtype.val hu,
            S.2.2, fun h ↦ by obtain ⟨u, hu, v, hv, _, hdj⟩ := S.2.1.2.1; exact h u hu v hv hdj⟩⟩⟩
      invFun := fun ⟨A, S⟩ ↦
        have hA4 : A.1.card = 4 := (Finset.mem_powersetCard.mp A.2).2
        have hSf := mem_mixedFourFiber.mp S.2
        have hsubA : ∀ u ∈ S.1, u.1 ⊆ A.1 := hSf.1
        have hP3 : IsP3Free S.1 := fun u hu v hv w hw huw hwv huv ↦ by
          have huw_eq : u.1 ∪ w.1 = A.1 := Finset.eq_of_subset_of_card_le
            (Finset.union_subset (hsubA u hu) (hsubA w hw))
            (by rw [Finset.card_union_of_disjoint huw, u.2, w.2, hA4])
          have hvu : v.1 ⊆ u.1 := fun x hx ↦
            (Finset.mem_union.mp (huw_eq.symm ▸ hsubA v hv hx)).resolve_right
              (Finset.disjoint_left.mp hwv.symm hx)
          exact absurd
            (Subtype.ext (Finset.eq_of_subset_of_card_le hvu (by rw [u.2, v.2])).symm) huv
        have hex_dj : ∃ u ∈ S.1, ∃ v ∈ S.1, u ≠ v ∧ Disjoint u.1 v.1 := by
          have hnd := hSf.2.2; push Not at hnd; obtain ⟨u, hu, v, hv, hdj⟩ := hnd
          exact ⟨u, hu, v, hv, fun heq ↦ by
            subst heq; have hc := u.2; rw [Disjoint.eq_bot_of_self hdj] at hc; simp at hc, hdj⟩
        have hex_nd : ∃ a ∈ S.1, ∃ b ∈ S.1, a ≠ b ∧ ¬ Disjoint a.1 b.1 := by
          by_contra h; push Not at h
          have h2 := card_biUnion_clique (fun a ha b hb hab ↦ h a ha b hb hab)
          have hle := Finset.card_le_card (Finset.biUnion_subset.mpr hsubA); omega
        ⟨S.1, ⟨hP3, hex_dj, hex_nd⟩, hSf.2.1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨A, S⟩ ↦ by
        dsimp only
        have hA4 : A.1.card = 4 := (Finset.mem_powersetCard.mp A.2).2
        have hSf := mem_mixedFourFiber.mp S.2; have hsubA := hSf.1
        have hnd := hSf.2.2; push Not at hnd; obtain ⟨u, hu, v, hv, hdj⟩ := hnd
        have huv_eq : u.1 ∪ v.1 = A.1 := Finset.eq_of_subset_of_card_le
          (Finset.union_subset (hsubA u hu) (hsubA v hv))
          (by rw [Finset.card_union_of_disjoint hdj, u.2, v.2, hA4])
        have hbi : S.1.biUnion Subtype.val = A.1 := Finset.Subset.antisymm
          (Finset.biUnion_subset.mpr hsubA) fun x hx ↦ by
            rcases Finset.mem_union.mp (huv_eq.symm ▸ hx) with hxu | hxv
            · exact Finset.mem_biUnion.mpr ⟨u, hu, hxu⟩
            · exact Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩
        have hmk : ∀ (A₁ : (Finset.univ : Finset V).powersetCard 4) (h : A₁ = A)
            (S₁ : {T // T ∈ mixedFourFiber A₁.1 k}), S₁.1 = S.1 →
              (⟨A₁, S₁⟩ : Σ B : (Finset.univ : Finset V).powersetCard 4,
                {T // T ∈ mixedFourFiber B.1 k}) = ⟨A, S⟩ := by
          rintro A₁ rfl S₁ hS; exact congrArg (Sigma.mk A₁) (Subtype.ext hS)
        exact hmk _ (Subtype.ext hbi) _ rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Nat.card_eq_fintype_card]
  have hterm : ∀ A : (Finset.univ : Finset V).powersetCard 4,
      Nat.card {S : Finset (K2 V) // S ∈ mixedFourFiber A.1 k} =
        if k = 3 then 12 else if k = 4 then 15 else if k = 5 then 6 else if k = 6 then 1 else 0 :=
    fun A ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact card_mixedFourFiber A.1 (Finset.mem_powersetCard.mp A.2).2 hk
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, smul_eq_mul]
  rw [mul_comm]

private lemma card_generalPositionSet_kneser {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k) :
    Nat.card {S : Finset (K2 V) //
        IsGeneralPositionSet (SimpleGraph.kneserGraph V 2) (S : Set (K2 V)) ∧ S.card = k} =
      (Nat.card V).choose (2 * k) * Nat.doubleFactorial (2 * k - 1) +
        Nat.card V * (Nat.card V - 1).choose k +
        (if k = 3 then (Nat.card V).choose 3 else 0) +
        (if k = 3 then 12 else if k = 4 then 15 else
          if k = 5 then 6 else if k = 6 then 1 else 0) * (Nat.card V).choose 4 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hgp (S : Finset (K2 V)) :
      IsGeneralPositionSet (SimpleGraph.kneserGraph V 2) (S : Set (K2 V)) ↔ IsP3Free S := by
    rw [isGeneralPositionSet_kneserGraph_two_iff]
    simp only [Finset.mem_coe, kneserGraph_adj_iff_disjoint (by omega : 1 ≤ 2), IsP3Free]
  have e : {S : Finset (K2 V) //
        IsGeneralPositionSet (SimpleGraph.kneserGraph V 2) (S : Set (K2 V)) ∧ S.card = k} ≃
      ({S : Finset (K2 V) // IsK2Clique S ∧ S.card = k} ⊕
       {S : Finset (K2 V) // IsK2Star S ∧ (∀ u ∈ S, u.1 ⊆ Finset.univ) ∧ S.card = k}) ⊕
      ({S : Finset (K2 V) // IsK2Triangle S ∧ (∀ u ∈ S, u.1 ⊆ Finset.univ) ∧ S.card = k} ⊕
       {S : Finset (K2 V) // IsK2MixedFour S ∧ S.card = k}) :=
    { toFun := fun S ↦
        have hP3 : IsP3Free S.1 := (hgp S.1).mp S.2.1
        if hcl : IsK2Clique S.1 then Sum.inl (Sum.inl ⟨S.1, hcl, S.2.2⟩)
        else if hst : IsK2Star S.1 then
          Sum.inl (Sum.inr ⟨S.1, hst, fun _ _ ↦ Finset.subset_univ _, S.2.2⟩)
        else if htr : IsK2Triangle S.1 then
          Sum.inr (Sum.inl ⟨S.1, htr, fun _ _ ↦ Finset.subset_univ _, S.2.2⟩)
        else Sum.inr (Sum.inr ⟨S.1, by
          rcases isP3Free_iff_cases.mp hP3 with h | h | h | h <;> first | contradiction | exact h,
          S.2.2⟩)
      invFun := fun x ↦ match x with
        | Sum.inl (Sum.inl S) =>
          ⟨S.1, (hgp S.1).mpr (isP3Free_iff_cases.mpr (Or.inl S.2.1)), S.2.2⟩
        | Sum.inl (Sum.inr S) =>
          ⟨S.1, (hgp S.1).mpr (isP3Free_iff_cases.mpr (Or.inr (Or.inl S.2.1))), S.2.2.2⟩
        | Sum.inr (Sum.inl S) =>
          ⟨S.1, (hgp S.1).mpr (isP3Free_iff_cases.mpr (Or.inr (Or.inr (Or.inl S.2.1)))), S.2.2.2⟩
        | Sum.inr (Sum.inr S) =>
          ⟨S.1, (hgp S.1).mpr (isP3Free_iff_cases.mpr (Or.inr (Or.inr (Or.inr S.2.1)))), S.2.2⟩
      left_inv := fun _ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with (⟨S, h, hc⟩ | ⟨S, h, _, hc⟩) | (⟨S, h, _, hc⟩ | ⟨S, h, hc⟩) <;>
          have hd := disjoint_classes (by omega : 2 ≤ S.card) <;> dsimp only <;>
          split_ifs <;> first | rfl | exact absurd h (hd.1 ‹_›).1 |
            exact absurd h (hd.1 ‹_›).2.1 | exact absurd h (hd.1 ‹_›).2.2 |
            exact absurd h (hd.2.1 ‹_›).1 | exact absurd h (hd.2.1 ‹_›).2 |
            exact absurd h (hd.2.2 ‹_›) }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum, card_clique_kneser k,
    card_star_in Finset.univ (by omega), card_triangle_in Finset.univ k (by omega),
    card_mixedFour_kneser hk, Finset.card_univ, ← Nat.card_eq_fintype_card]
  ring

end KneserCounting

section KneserPoly

private def kneserCoeff (n k : ℕ) : ℕ :=
  if k = 0 then 1
  else if k = 1 then n.choose 2
  else
    n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1) +
      n * (n - 1).choose k +
      (if k = 3 then n.choose 3 else 0) +
      (if k = 3 then 12 else if k = 4 then 15 else if k = 5 then 6 else
        if k = 6 then 1 else 0) * n.choose 4

private lemma two_mul_choose_two_int (m : ℕ) :
    (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two, Nat.add_sub_cancel] at h
    have hz := congrArg (Nat.cast (R := ℤ)) h.symm
    push_cast at hz ⊢; rw [hz]; ring

private lemma choose_two_choose_two (n : ℕ) :
    (n.choose 2).choose 2 = 3 * n.choose 4 + n * (n - 1).choose 2 := by
  by_cases hn : n < 4
  · interval_cases n <;> decide
  · push Not at hn
    have h4 := Nat.descFactorial_eq_factorial_mul_choose n 4
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one] at h4
    have h4z : (24 : ℤ) * (n.choose 4 : ℤ) =
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
      have hz := congrArg (Nat.cast (R := ℤ)) h4.symm
      rw [show Nat.factorial 4 = 24 by decide] at hz
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)] at hz
      push_cast at hz; linear_combination hz
    have h1 := two_mul_choose_two_int (n.choose 2)
    have h2 := two_mul_choose_two_int n
    have h3 := two_mul_choose_two_int (n - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h3
    have hmul : (24 : ℤ) * ((n.choose 2).choose 2 : ℤ) =
        (24 : ℤ) * (3 * (n.choose 4 : ℤ) + (n : ℤ) * ((n - 1).choose 2 : ℤ)) := by
      calc (24 : ℤ) * ((n.choose 2).choose 2 : ℤ)
          = 3 * (2 * (n.choose 2 : ℤ)) * (2 * (n.choose 2 : ℤ) - 2) := by
            linear_combination 12 * h1
        _ = 3 * ((n : ℤ) * ((n : ℤ) - 1)) * ((n : ℤ) * ((n : ℤ) - 1) - 2) := by rw [h2]
        _ = 3 * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)) +
              12 * (n : ℤ) * (2 * ((n - 1).choose 2 : ℤ)) := by rw [h3]; ring
        _ = (24 : ℤ) * (3 * (n.choose 4 : ℤ) + (n : ℤ) * ((n - 1).choose 2 : ℤ)) := by
            rw [← h4z]; ring
    exact_mod_cast (by push_cast; linarith :
      ((n.choose 2).choose 2 : ℤ) = ((3 * n.choose 4 + n * (n - 1).choose 2 : ℕ) : ℤ))

/-- Explicit coefficient formula for `generalPositionPoly (kneserGraph (Fin n) 2)`. -/
theorem generalPositionPoly_kneserGraph_two_coeff (n k : ℕ) :
    (generalPositionPoly (SimpleGraph.kneserGraph (Fin n) 2)).coeff k =
      if k = 0 then 1
      else if k = 1 then ((n.choose 2 : ℕ) : ℤ)
      else
        ((n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1) +
          n * (n - 1).choose k +
          (if k = 3 then n.choose 3 else 0) +
          (if k = 3 then 12 else if k = 4 then 15 else if k = 5 then 6 else
            if k = 6 then 1 else 0) * n.choose 4 : ℕ) : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp only [one_ne_zero, ↓reduceIte, generalPositionPoly_coeff_one, Nat.card_eq_fintype_card,
        card_finset_card_eq, Fintype.card_fin]
    · simp only [hk0, hk1, ↓reduceIte]
      rcases eq_or_ne k 2 with rfl | hk2
      · rw [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide, show (2 * 2 : ℕ) = 4 by decide]
        simp only [generalPositionPoly_coeff_two, Nat.card_eq_fintype_card, card_finset_card_eq,
          Fintype.card_fin, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_mul]
        rw [mul_comm (n.choose 4) 3]
        exact_mod_cast choose_two_choose_two n
      · rw [generalPositionPoly_coeff, card_generalPositionSet_kneser (by omega),
          Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma coeff_eq_kneserCoeff (n k : ℕ) :
    (generalPositionPoly (SimpleGraph.kneserGraph (Fin n) 2)).coeff k =
      (kneserCoeff n k : ℤ) := by
  rw [generalPositionPoly_kneserGraph_two_coeff, kneserCoeff]; split_ifs <;> norm_cast

/-- Explicit polynomial formula for `generalPositionPoly (SimpleGraph.kneserGraph (Fin n) 2)`. -/
theorem generalPositionPoly_kneserGraph_two (n : ℕ) :
    generalPositionPoly (SimpleGraph.kneserGraph (Fin n) 2) =
      1 + (n.choose 2 : ℤ) • Polynomial.X +
        ((n.choose 3 + 12 * n.choose 4 : ℕ) : ℤ) • Polynomial.X ^ 3 +
        (15 * n.choose 4 : ℤ) • Polynomial.X ^ 4 +
        (6 * n.choose 4 : ℤ) • Polynomial.X ^ 5 +
        (n.choose 4 : ℤ) • Polynomial.X ^ 6 +
        ∑ j ∈ Finset.Ico 2 n,
          ((n.choose (2 * j) * (Nat.factorial (2 * j) / (2 ^ j * Nat.factorial j)) +
            n * (n - 1).choose j : ℕ) : ℤ) • Polynomial.X ^ j := by
  ext k
  rw [generalPositionPoly_kneserGraph_two_coeff]
  have hsum :
      (∑ j ∈ Finset.Ico 2 n,
          ((n.choose (2 * j) * (Nat.factorial (2 * j) / (2 ^ j * Nat.factorial j)) +
            n * (n - 1).choose j : ℕ) : ℤ) • Polynomial.X ^ j).coeff k =
        if 2 ≤ k then
          ((n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1) +
            n * (n - 1).choose k : ℕ) : ℤ)
        else 0 := by
    rw [Polynomial.finsetSum_coeff]
    simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul,
      mul_ite, mul_one,
      mul_zero, eq_comm (a := k), Finset.sum_ite_eq', Finset.mem_Ico, factorial_two_mul_div]
    split_ifs with hmem hk2
    · rfl
    · omega
    · have hnk : n ≤ k := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * k),
        Nat.choose_eq_zero_of_lt (by omega : n - 1 < k)]
      simp
    · rfl
  simp only [Polynomial.coeff_add, hsum, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul]
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp <;> ring

/-- The general position number `gp(K(n, 2))` for `n ≥ 2`. -/
theorem generalPositionNum_kneserGraph_two {n : ℕ} (hn : 2 ≤ n) :
    generalPositionNum (SimpleGraph.kneserGraph (Fin n) 2) =
      if n = 2 then 1 else if n = 3 then 3 else if n ≤ 6 then 6 else n - 1 := by
  rw [← natDegree_generalPositionPoly]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_eq_kneserCoeff, Nat.cast_eq_zero, kneserCoeff]
    have hk2 : 2 ≤ k := by split_ifs at hk <;> omega
    have h0 : n.choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by split_ifs at hk <;> omega)
    have h1 : (n - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by split_ifs at hk <;> omega)
    have h3 : (if k = 3 then n.choose 3 else 0) = 0 := by
      split_ifs with hk3
      · subst hk3; rw [Nat.choose_eq_zero_of_lt]; split_ifs at hk <;> omega
      · rfl
    have h4 : (if k = 3 then 12 else if k = 4 then 15 else if k = 5 then 6 else
        if k = 6 then 1 else 0) * n.choose 4 = 0 := by
      rcases le_or_gt n 3 with hn3 | hn4
      · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
      · have hk6 : 6 < k := by split_ifs at hk <;> omega
        simp [show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega]
    simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte, h0, h1, h3, h4,
      zero_mul, mul_zero, add_zero]
  · rw [coeff_eq_kneserCoeff, Nat.cast_ne_zero]
    split_ifs with h2 h3 h6
    · subst h2; decide
    · subst h3; decide
    · have h4pos : 0 < n.choose 4 := Nat.choose_pos (by omega)
      simp only [kneserCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]; omega
    · have hpos : 0 < n * (n - 1).choose (n - 1) := by rw [Nat.choose_self]; omega
      simp only [kneserCoeff, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, ↓reduceIte]; omega

end KneserPoly

section KneserUnimodality

private lemma choose_le_succ_of_lt_half {n i : ℕ} (hi : i < n / 2) :
    n.choose i ≤ n.choose (i + 1) := by
  have h1 : n.choose i * (i + 1) ≤ n.choose i * (n - i) := Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.choose_succ_right_eq] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

private lemma choose_succ_le_of_half_le {n i : ℕ} (hi : n / 2 ≤ i) :
    n.choose (i + 1) ≤ n.choose i := by
  rcases lt_or_ge n (i + 1) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
  · have h1 : n.choose (i + 1) * (i + 1) ≤ n.choose i * (i + 1) := by
      rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

private lemma choose_le_of_le_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (choose_le_succ_of_lt_half (by omega))

private lemma choose_le_of_le_of_add_le {n a b : ℕ} (hab : a ≤ b) (hadd : a + b ≤ n) :
    n.choose a ≤ n.choose b := by
  rcases le_or_gt b (n / 2) with hb | hb
  · exact choose_le_of_le_of_le_half hab hb
  · rw [← Nat.choose_symm (by omega : b ≤ n)]
    exact choose_le_of_le_of_le_half (by omega) (by omega)

private lemma choose_add_two_mul (n m : ℕ) :
    n.choose (m + 2) * ((m + 2) * (m + 1)) = n.choose m * ((n - m) * (n - (m + 1))) := by
  have h1 := Nat.choose_succ_right_eq n (m + 1)
  have h2 := Nat.choose_succ_right_eq n m
  nlinarith

private lemma choose_two_mul_le_succ {n k c1 c2 : ℕ} (h : c1 ≤ (n - 2 * k) * (n - (2 * k + 1)))
    (h2 : c2 = (2 * k + 2) * (2 * k + 1)) :
    c1 * n.choose (2 * k) ≤ n.choose (2 * k + 2) * c2 := by
  rw [h2, choose_add_two_mul n (2 * k), mul_comm c1]
  exact Nat.mul_le_mul_left (n.choose (2 * k)) h

private def kneserModeLe16 (n : ℕ) : ℕ :=
  if n = 2 then 0 else if n = 3 then 1 else if n ≤ 8 then 3
  else if n ≤ 11 then 4 else if n ≤ 13 then 5 else 6

private def fastChoose (n k : ℕ) : ℕ :=
  if n < k then 0 else n.descFactorial (min k (n - k)) / (min k (n - k)).factorial

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  rw [fastChoose]; split_ifs with hlt
  · exact (Nat.choose_eq_zero_of_lt hlt).symm
  · have hm : n.choose (min k (n - k)) = n.choose k := by
      rcases le_total k (n - k) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, Nat.choose_symm (by omega)]
    rw [← hm, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.mul_div_right _ (Nat.factorial_pos _)]

private def fastKneserCoeff (n k : ℕ) : ℕ :=
  if k = 0 then 1
  else if k = 1 then fastChoose n 2
  else
    fastChoose n (2 * k) * Nat.doubleFactorial (2 * k - 1) + n * fastChoose (n - 1) k +
      (if k = 3 then fastChoose n 3 else 0) +
      (if k = 3 then 12 else if k = 4 then 15 else if k = 5 then 6 else
        if k = 6 then 1 else 0) * fastChoose n 4

private lemma fastKneserCoeff_eq (n k : ℕ) : fastKneserCoeff n k = kneserCoeff n k := by
  simp only [fastKneserCoeff, kneserCoeff, fastChoose_eq]

private def checkModeRow (n m : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    (if i < m then decide (fastKneserCoeff n i ≤ fastKneserCoeff n (i + 1))
     else decide (fastKneserCoeff n (i + 1) ≤ fastKneserCoeff n i)) && checkModeRow n m i

private lemma checkModeRow_spec {n m b i : ℕ} (h : checkModeRow n m b = true) (hi : i < b) :
    (i < m → kneserCoeff n i ≤ kneserCoeff n (i + 1)) ∧
    (m ≤ i → kneserCoeff n (i + 1) ≤ kneserCoeff n i) := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [checkModeRow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 hlt
    · simp only [← fastKneserCoeff_eq]
      exact ⟨fun hm ↦ by simpa only [hm, ↓reduceIte, decide_eq_true_eq] using h.1,
        fun hm ↦ by simpa only [show ¬ i < m by omega, ↓reduceIte, decide_eq_true_eq] using h.1⟩

private def checkSmallTable : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if 2 ≤ n + 1 then checkModeRow (n + 1) (kneserModeLe16 (n + 1)) 8 else true) &&
      checkSmallTable n

private lemma checkSmallTable_spec {N n : ℕ} (h : checkSmallTable N = true)
    (hn2 : 2 ≤ n) (hnN : n ≤ N) : checkModeRow n (kneserModeLe16 n) 8 = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [checkSmallTable, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hnN) with hlt | rfl
    · exact ih h.2 (by omega)
    · simpa [hn2] using h.1

private lemma kneserCoeff_small_table : checkSmallTable 16 = true := by decide

private lemma kneserCoeff_eq_f {n k : ℕ} (hk : 7 ≤ k) :
    kneserCoeff n k =
      n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1) + n * (n - 1).choose k := by
  simp [kneserCoeff, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 3 by omega,
    show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega]

private lemma isUnimodal_kneserGraph_two_le_16 {n : ℕ} (hn2 : 2 ≤ n) (hn16 : n ≤ 16) :
    IsUnimodal (generalPositionPoly (SimpleGraph.kneserGraph (Fin n) 2)) := by
  rw [isUnimodal_iff]
  have hm6 : kneserModeLe16 n ≤ 6 := by simp only [kneserModeLe16]; split_ifs <;> omega
  have hrow := checkSmallTable_spec kneserCoeff_small_table hn2 hn16
  refine ⟨kneserModeLe16 n, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [coeff_eq_kneserCoeff]
    exact_mod_cast (checkModeRow_spec hrow (by omega : i < 8)).1 hi
  · simp only [coeff_eq_kneserCoeff]
    rcases le_or_gt i 7 with hi7 | hi7
    · exact_mod_cast (checkModeRow_spec hrow (by omega : i < 8)).2 hi
    · rw [kneserCoeff_eq_f (by omega : 7 ≤ i), kneserCoeff_eq_f (by omega : 7 ≤ i + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < 2 * (i + 1)), zero_mul, zero_add]
      exact_mod_cast le_trans
        (Nat.mul_le_mul_left n (choose_succ_le_of_half_le (by omega))) (Nat.le_add_left _ _)

private lemma kneserCoeff_le_succ_le_six {n k : ℕ} (hn : 17 ≤ n) (hk : k ≤ 6) :
    kneserCoeff n k ≤ kneserCoeff n (k + 1) := by
  have hstar : n * (n - 1).choose k ≤ n * (n - 1).choose (k + 1) :=
    Nat.mul_le_mul_left n (choose_le_succ_of_lt_half (by omega))
  have hdf : Nat.doubleFactorial 3 = 3 ∧ Nat.doubleFactorial 5 = 15 ∧
      Nat.doubleFactorial 7 = 105 ∧ Nat.doubleFactorial 9 = 945 ∧
      Nat.doubleFactorial 11 = 10395 ∧ Nat.doubleFactorial 13 = 135135 := by decide
  interval_cases k <;> simp only [Nat.reduceAdd] at hstar
  · simp only [kneserCoeff, ↓reduceIte]; exact Nat.choose_pos (by omega : 2 ≤ n)
  · have h2n := two_mul_choose_two_int n
    have h2c := two_mul_choose_two_int (n.choose 2)
    have h2 : n.choose 2 ≤ (n.choose 2).choose 2 := by
      have : (3 : ℤ) ≤ n.choose 2 := by nlinarith
      exact_mod_cast (by nlinarith : (n.choose 2 : ℤ) ≤ ((n.choose 2).choose 2 : ℤ))
    simp only [kneserCoeff, one_ne_zero, ↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff,
      Nat.reduceMul, hdf.1, add_zero, zero_mul]
    rw [mul_comm (n.choose 4) 3, ← choose_two_choose_two n]; exact h2
  · simp only [kneserCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceMul,
      Nat.reduceSub, hdf.1, hdf.2.1, Nat.reduceAdd, add_zero, zero_mul]; omega
  · have h36 := choose_le_of_le_of_add_le (n := n) (a := 3) (b := 6) (by omega) (by omega)
    have h68 := choose_le_of_le_of_add_le (n := n) (a := 6) (b := 8) (by omega) (by omega)
    simp only [kneserCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceMul,
      Nat.reduceSub, hdf.2.1, hdf.2.2.1, Nat.reduceAdd, add_zero]; omega
  · have h48 := choose_le_of_le_of_add_le (n := n) (a := 4) (b := 8) (by omega) (by omega)
    have h90 := choose_two_mul_le_succ (n := n) (k := 4) (c1 := 72) (c2 := 90)
      (Nat.le_trans (by decide : 72 ≤ 9 * 8) (Nat.mul_le_mul (by omega) (by omega))) rfl
    simp only [kneserCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceMul,
      Nat.reduceSub, hdf.2.2.1, hdf.2.2.2.1, Nat.reduceAdd, add_zero] at h90 ⊢; omega
  · have h410 := choose_le_of_le_of_add_le (n := n) (a := 4) (b := 10) (by omega) (by omega)
    have h132 := choose_two_mul_le_succ (n := n) (k := 5) (c1 := 42) (c2 := 132)
      (Nat.le_trans (by decide : 42 ≤ 7 * 6) (Nat.mul_le_mul (by omega) (by omega))) rfl
    simp only [kneserCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceMul,
      Nat.reduceSub, hdf.2.2.2.1, hdf.2.2.2.2.1, Nat.reduceAdd, add_zero, one_mul] at h132 ⊢
    omega
  · have h412 := choose_le_of_le_of_add_le (n := n) (a := 4) (b := 12) (by omega) (by omega)
    have h182 := choose_two_mul_le_succ (n := n) (k := 6) (c1 := 20) (c2 := 182)
      (Nat.le_trans (by decide : 20 ≤ 5 * 4) (Nat.mul_le_mul (by omega) (by omega))) rfl
    simp only [kneserCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceMul,
      Nat.reduceSub, hdf.2.2.2.2.1, hdf.2.2.2.2.2, Nat.reduceAdd, add_zero, one_mul] at h182 ⊢
    omega

private lemma star_diff_int {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ((n * (n - 1).choose k : ℕ) : ℤ) - ((n * (n - 1).choose (k + 1) : ℕ) : ℤ) =
      (n.choose (k + 1) : ℤ) * (2 * (k : ℤ) + 2 - n) := by
  have h1 : n * (n - 1).choose k = (k + 1) * n.choose (k + 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h; linarith
  have h2 : n * (n - 1).choose (k + 1) = (n - (k + 1)) * n.choose (k + 1) := by
    have ha := Nat.add_one_mul_choose_eq (n - 1) (k + 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at ha
    have hb := Nat.choose_succ_right_eq n (k + 1); linarith
  have h1z : ((n * (n - 1).choose k : ℕ) : ℤ) = ((k : ℤ) + 1) * (n.choose (k + 1) : ℤ) := by
    exact_mod_cast h1
  have h2z : ((n * (n - 1).choose (k + 1) : ℕ) : ℤ) =
      ((n : ℤ) - (k : ℤ) - 1) * (n.choose (k + 1) : ℤ) := by
    have hz := congrArg (Nat.cast (R := ℤ)) h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k + 1 ≤ n)] at hz
    push_cast at hz ⊢; rw [hz]; ring
  rw [h1z, h2z]; ring

private lemma two_pow_mul_factorial_mul_df (k : ℕ) :
    2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * k - 1) = Nat.factorial (2 * k) := by
  cases k with
  | zero => simp
  | succ m =>
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Nat.factorial_eq_mul_doubleFactorial (2 * m + 1), ← heq,
      Nat.doubleFactorial_two_mul (m + 1), show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

private lemma descFactorial_split_Ico {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.descFactorial (2 * k) =
      (k + 1).factorial * n.choose (k + 1) * ∏ j ∈ Finset.Ico 1 k, (n - 2 * k + j) := by
  have hsplit : n.descFactorial (2 * k) =
      n.descFactorial (k + 1) * (n - (k + 1)).descFactorial (k - 1) := by
    rw [show 2 * k = (k + 1) + (k - 1) by omega, Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Finset.prod_range_add]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ by rw [Nat.sub_sub]
  have h2 : (n - (k + 1)).descFactorial (k - 1) = ∏ j ∈ Finset.Ico 1 k, (n - 2 * k + j) := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_reflect,
      Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; omega
  rw [hsplit, Nat.descFactorial_eq_factorial_mul_choose n (k + 1), h2]

private lemma two_pow_mul_clique_mul_fac (n m : ℕ) :
    Nat.factorial m * (2 ^ m * (n.choose (2 * m) * Nat.doubleFactorial (2 * m - 1))) =
      n.descFactorial (2 * m) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← two_pow_mul_factorial_mul_df m]; ring

private lemma cast_sub_two_mul {n k : ℕ} (hkn : 2 * k ≤ n) :
    ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * k := by
  rw [Nat.cast_sub hkn]; push_cast; ring

private lemma clique_diff_int {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (2 : ℤ) ^ (k + 1) * ((n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1) : ℕ) : ℤ) -
      (2 : ℤ) ^ (k + 1) *
        ((n.choose (2 * (k + 1)) * Nat.doubleFactorial (2 * (k + 1) - 1) : ℕ) : ℤ) =
      (n.choose (k + 1) : ℤ) *
        (((n : ℤ) + 2 - ((n : ℤ) - 2 * k) ^ 2) *
          ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j)) := by
  let P : ℕ := ∏ j ∈ Finset.Ico 1 k, (n - 2 * k + j)
  have hPz : (P : ℤ) = ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j) := by
    dsimp only [P]; rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_add, cast_sub_two_mul hkn]
  have ht1 : 2 ^ k * (n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1)) =
      (k + 1) * n.choose (k + 1) * P := by
    have heq : Nat.factorial k * (2 ^ k * (n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1))) =
        Nat.factorial k * ((k + 1) * n.choose (k + 1) * P) := by
      rw [two_pow_mul_clique_mul_fac n k, descFactorial_split_Ico hk hkn, Nat.factorial_succ]
      ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) heq
  have ht1z : (2 : ℤ) ^ (k + 1) * ((n.choose (2 * k) * Nat.doubleFactorial (2 * k - 1) : ℕ) : ℤ) =
      (n.choose (k + 1) : ℤ) * (P : ℤ) * (2 * (k : ℤ) + 2) := by
    have hz := congrArg (fun m : ℕ ↦ ((2 * m : ℕ) : ℤ)) ht1
    push_cast at hz ⊢; rw [pow_succ']; linear_combination hz
  have ht2z : (2 : ℤ) ^ (k + 1) *
      ((n.choose (2 * (k + 1)) * Nat.doubleFactorial (2 * (k + 1) - 1) : ℕ) : ℤ) =
      (n.choose (k + 1) : ℤ) * (P : ℤ) * (((n : ℤ) - 2 * k) * ((n : ℤ) - 2 * k - 1)) := by
    by_cases h2k2 : 2 * k + 2 ≤ n
    · have ht2 : 2 ^ (k + 1) *
          (n.choose (2 * (k + 1)) * Nat.doubleFactorial (2 * (k + 1) - 1)) =
          n.choose (k + 1) * P * ((n - 2 * k) * (n - 2 * k - 1)) := by
        have hrel : n.descFactorial (2 * (k + 1)) =
            n.descFactorial (2 * k) * ((n - 2 * k) * (n - 2 * k - 1)) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.descFactorial_succ,
            Nat.descFactorial_succ, show n - (2 * k + 1) = n - 2 * k - 1 by omega]; ring
        have heq : Nat.factorial (k + 1) *
            (2 ^ (k + 1) * (n.choose (2 * (k + 1)) * Nat.doubleFactorial (2 * (k + 1) - 1))) =
            Nat.factorial (k + 1) *
              (n.choose (k + 1) * P * ((n - 2 * k) * (n - 2 * k - 1))) := by
          rw [two_pow_mul_clique_mul_fac n (k + 1), hrel, descFactorial_split_Ico hk hkn]; ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k + 1)) heq
      have hz := congrArg (Nat.cast (R := ℤ)) ht2
      have s1 := cast_sub_two_mul hkn
      have s2 : ((n - 2 * k - 1 : ℕ) : ℤ) = (n : ℤ) - 2 * k - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - 2 * k), s1]; push_cast; ring
      push_cast at hz; rw [s1, s2] at hz; exact hz
    · have h0 : n.choose (2 * (k + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rcases (by omega : n = 2 * k ∨ n = 2 * k + 1) with rfl | rfl <;> simp [h0]
  rw [ht1z, ht2z, ← hPz]; ring

private lemma f_diff_int {n k : ℕ} (hk : 7 ≤ k) (hkn : 2 * k ≤ n) :
    (2 : ℤ) ^ (k + 1) * ((kneserCoeff n k : ℤ) - (kneserCoeff n (k + 1) : ℤ)) =
      (n.choose (k + 1) : ℤ) *
        ((2 : ℤ) ^ (k + 1) * (2 * (k : ℤ) + 2 - n) +
          ((n : ℤ) + 2 - ((n : ℤ) - 2 * k) ^ 2) *
            ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j)) := by
  rw [kneserCoeff_eq_f hk, kneserCoeff_eq_f (by omega : 7 ≤ k + 1)]
  have hs := star_diff_int (by omega : 1 ≤ k) hkn
  have hc := clique_diff_int (by omega : 1 ≤ k) hkn
  push_cast at hs hc ⊢; linear_combination hc + (2 : ℤ) ^ (k + 1) * hs

private lemma kneserCoeff_le_succ_of_inc {n k : ℕ} (hk : 7 ≤ k)
    (hinc : 2 * k + 2 < n ∧ n + 2 ≤ (n - 2 * k) ^ 2) :
    kneserCoeff n k ≤ kneserCoeff n (k + 1) := by
  have hkn : 2 * k ≤ n := by omega
  have hA : (2 : ℤ) ^ (k + 1) * (2 * (k : ℤ) + 2 - n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have hsq : (n : ℤ) + 2 - ((n : ℤ) - 2 * k) ^ 2 ≤ 0 := by
    have hle := Int.ofNat_le.mpr hinc.2; push_cast at hle; rw [cast_sub_two_mul hkn] at hle
    linarith
  have hP : 0 ≤ ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j) :=
    Finset.prod_nonneg fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega
  have hnonpos :
      (2 : ℤ) ^ (k + 1) * ((kneserCoeff n k : ℤ) - (kneserCoeff n (k + 1) : ℤ)) ≤ 0 := by
    rw [f_diff_int hk hkn]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (add_nonpos hA (mul_nonpos_of_nonpos_of_nonneg hsq hP))
  have hdiff := nonpos_of_mul_nonpos_right hnonpos (by positivity)
  omega

private lemma kneserCoeff_succ_le_of_not_inc {n k : ℕ} (hn : 17 ≤ n) (hk : 7 ≤ k)
    (hnot : ¬ (2 * k + 2 < n ∧ n + 2 ≤ (n - 2 * k) ^ 2)) :
    kneserCoeff n (k + 1) ≤ kneserCoeff n k := by
  rcases lt_or_ge n (2 * k) with hlt | hkn
  · have h0 : n.choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt hlt
    have h1 : n.choose (2 * (k + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [kneserCoeff_eq_f hk, kneserCoeff_eq_f (by omega : 7 ≤ k + 1), h0, h1,
      zero_mul, zero_add, zero_mul, zero_add]
    exact Nat.mul_le_mul_left n (choose_succ_le_of_half_le (by omega))
  · have hP : 0 ≤ ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j) :=
      Finset.prod_nonneg fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega
    have hfac : 0 ≤ (2 : ℤ) ^ (k + 1) * (2 * (k : ℤ) + 2 - n) +
        ((n : ℤ) + 2 - ((n : ℤ) - 2 * k) ^ 2) *
          ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j) := by
      rcases le_or_gt n (2 * k + 2) with hle | hgt
      · have hA : 0 ≤ (2 : ℤ) ^ (k + 1) * (2 * (k : ℤ) + 2 - n) :=
          mul_nonneg (by positivity) (by omega)
        have hsq : 0 ≤ (n : ℤ) + 2 - ((n : ℤ) - 2 * k) ^ 2 := by
          have : (0 : ℤ) ≤ n - 2 * k := by omega
          have : (n : ℤ) - 2 * k ≤ 2 := by omega
          nlinarith
        exact add_nonneg hA (mul_nonneg hsq hP)
      · have hsq_nat : (n - 2 * k) ^ 2 ≤ n + 1 := by
          have : ¬ (n + 2 ≤ (n - 2 * k) ^ 2) := fun h ↦ hnot ⟨hgt, h⟩; omega
        have hsq1 : 1 ≤ (n : ℤ) + 2 - ((n : ℤ) - 2 * k) ^ 2 := by
          have hle := Int.ofNat_le.mpr hsq_nat; push_cast at hle
          rw [cast_sub_two_mul hkn] at hle; linarith
        have hPsplit : ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j) =
            ((n : ℤ) - 2 * k + 1) * ∏ j ∈ Finset.Ico 2 k, ((n : ℤ) - 2 * k + j) := by
          rw [← Finset.insert_Ico_succ_left_eq_Ico (by omega : 1 < k),
            Finset.prod_insert (by simp)]
          simp [Order.succ_eq_add_one]
        have hP4 : (4 : ℤ) ^ (k - 2) ≤ ∏ j ∈ Finset.Ico 2 k, ((n : ℤ) - 2 * k + j) := by
          rw [show (4 : ℤ) ^ (k - 2) = ∏ _j ∈ Finset.Ico 2 k, (4 : ℤ) from by
            rw [Finset.prod_const, Nat.card_Ico]]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦ by
            rw [Finset.mem_Ico] at hj; omega
        have h24 : (2 : ℤ) ^ (k + 1) ≤ (4 : ℤ) ^ (k - 2) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hAB : (2 : ℤ) ^ (k + 1) * ((n : ℤ) - 2 * k - 2) ≤
            ((n : ℤ) + 2 - ((n : ℤ) - 2 * k) ^ 2) *
              ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j) := by
          have h1 : (2 : ℤ) ^ (k + 1) * ((n : ℤ) - 2 * k - 2) ≤
              (4 : ℤ) ^ (k - 2) * ((n : ℤ) - 2 * k + 1) :=
            mul_le_mul h24 (by omega) (by omega) (by positivity)
          have h2 : (4 : ℤ) ^ (k - 2) * ((n : ℤ) - 2 * k + 1) ≤
              ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - 2 * k + j) := by
            rw [hPsplit, mul_comm ((n : ℤ) - 2 * k + 1)]
            exact mul_le_mul_of_nonneg_right hP4 (by omega)
          exact h1.trans (h2.trans (le_mul_of_one_le_left hP hsq1))
        linarith
    have hnonneg :
        0 ≤ (2 : ℤ) ^ (k + 1) * ((kneserCoeff n k : ℤ) - (kneserCoeff n (k + 1) : ℤ)) := by
      rw [f_diff_int hk hkn]; exact mul_nonneg (Nat.cast_nonneg _) hfac
    have hdiff := nonneg_of_mul_nonneg_right hnonneg (by positivity)
    omega

private lemma isUnimodal_kneserGraph_two_ge_17 {n : ℕ} (hn : 17 ≤ n) :
    IsUnimodal (generalPositionPoly (SimpleGraph.kneserGraph (Fin n) 2)) := by
  classical
  have hex : ∃ k : ℕ, 7 ≤ k ∧ ¬ (2 * k + 2 < n ∧ n + 2 ≤ (n - 2 * k) ^ 2) :=
    ⟨max 7 n, le_max_left 7 n, fun h ↦ by omega⟩
  have hm_spec := Nat.find_spec hex
  rw [isUnimodal_iff]
  refine ⟨Nat.find hex, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [coeff_eq_kneserCoeff]
    by_cases hi6 : i ≤ 6
    · exact_mod_cast kneserCoeff_le_succ_le_six hn hi6
    · have hmin := Nat.find_min hex hi; push Not at hmin
      exact_mod_cast kneserCoeff_le_succ_of_inc (by omega) (hmin (by omega))
  · simp only [coeff_eq_kneserCoeff]
    have hnot : ¬ (2 * i + 2 < n ∧ n + 2 ≤ (n - 2 * i) ^ 2) := fun ⟨h1, h2⟩ ↦
      hm_spec.2 ⟨by omega, h2.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_left (by omega) n) 2)⟩
    exact_mod_cast kneserCoeff_succ_le_of_not_inc hn (by omega) hnot

/-- For every `n ≥ 2`, the general position polynomial of the Kneser graph
`SimpleGraph.kneserGraph (Fin n) 2` is unimodal. -/
theorem isUnimodal_kneserGraph_two {n : ℕ} (hn : 2 ≤ n) :
    IsUnimodal (generalPositionPoly (SimpleGraph.kneserGraph (Fin n) 2)) := by
  by_cases h16 : n ≤ 16
  · exact isUnimodal_kneserGraph_two_le_16 hn h16
  · exact isUnimodal_kneserGraph_two_ge_17 (by omega)

end KneserUnimodality

end Papers.arxiv_2401_05696
