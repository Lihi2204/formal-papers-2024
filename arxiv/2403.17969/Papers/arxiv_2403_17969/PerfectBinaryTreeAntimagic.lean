module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arafat Islam, Md. Imtiaz Habib, "Antimagic
   Labeling of Graphs Using Prime Numbers", arXiv:2403.17969 (v1),
   https://arxiv.org/abs/2403.17969. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17969.PerfectBinaryTreeCoords

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FinitePrimeCert
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime Antimagic Theorem for Perfect Binary Trees, Theory-1, and Table 1

Formalizes the main proof for perfect binary trees `SimpleGraph.perfectBinaryTree l` (`§5.2` of
`arXiv:2403.17969v1`):

1. **Theory-1 (`template.tex:377–426`)**: counterexamples to the literal statement (both
   edge-disjoint and single-shared-edge) showing an upper-edge bound `P₃ ≤ Q₃` is required, plus
   the sharp repaired inequalities (`theory1_repaired_of_le`, `theory1_shared_edge_repaired`).
2. **All-level theorem**: `pbtPrimeLabeling l` is consecutive-prime antimagic for every `1 ≤ l`,
   so `perfectBinaryTree l` is consecutive-prime antimagic and prime antimagic for all `l`
   (vacuously at `l = 0`, which has empty edge set and root weight `0`:
   `not_nonempty_edgeSet_perfectBinaryTree_zero`, `inducedWeight_perfectBinaryTree_zero`).
3. **Levels `0–4` and Table 1 (`template.tex:284–360, 573–597`)**: exact induced weights for
   `l = 0..4`, the `fig_3_perfect2.png` non-prime `1` discrepancy (`1 + 3 + 11 = 15 ≠ 16`), and
   refutation of the Table 1 `l = 0` (`2`) and `l = 12` (`267970`) root entries.

## Source correspondence & errata

- `template.tex:377–426` (Theory-1): `theory1_literal_disjoint_counterexample`,
  `theory1_literal_shared_edge_counterexample`, `theory1_repaired_of_le`,
  `theory1_shared_edge_repaired`.
- `template.tex:284–374` (`l = 0..4`): `pbt_level1_weights`, `pbt_level2_weights`,
  `fig3_left_internal_typo_ne`, `pbt_level3_weights`, `pbt_level4_weights`.
- `template.tex:573, 585` (Table 1): `pbt_table1_level0_root_ne`, `pbt_table1_level12_root_ne`.
-/

public section

namespace Papers.arxiv_2403_17969

open SimpleGraph

/-! ### 1. Exact First 30 Primes (`< 114`) -/

section SmallPrimes

private def smallPrimes30 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private lemma smallPrimes30_len : smallPrimes30.length = 30 := rfl

private lemma smallPrimes30_pairwise : smallPrimes30.Pairwise (· < ·) := by decide

private def isNotSmallPrime (n : ℕ) : Bool :=
  Nat.blt n 2 ||
    (Nat.blt 2 n && Nat.beq (n % 2) 0) ||
    (Nat.blt 3 n && Nat.beq (n % 3) 0) ||
    (Nat.blt 5 n && Nat.beq (n % 5) 0) ||
    (Nat.blt 7 n && Nat.beq (n % 7) 0)

private lemma not_prime_of_isNotSmallPrime {n : ℕ} (h : isNotSmallPrime n = true) :
    ¬ Nat.Prime n := by
  intro hp
  have hdvd : ∀ k, 2 ≤ k → Nat.blt k n = true → Nat.beq (n % k) 0 = true → False := by
    intro k hk2 hlt hmod
    have hkl : k < n := Nat.blt_eq.mp hlt
    have hkd : k ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hmod)
    rcases hp.eq_one_or_self_of_dvd k hkd with hk1 | hkn <;> omega
  unfold isNotSmallPrime at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((h2 | ⟨h2l, h2m⟩) | ⟨h3l, h3m⟩) | ⟨h5l, h5m⟩) | ⟨h7l, h7m⟩)
  · have := Nat.blt_eq.mp h2; have := hp.two_le; omega
  · exact hdvd 2 (by omega) h2l h2m
  · exact hdvd 3 (by omega) h3l h3m
  · exact hdvd 5 (by omega) h5l h5m
  · exact hdvd 7 (by omega) h7l h7m

private lemma smallPrimes30_primes :
    smallPrimes30.all (fun p ↦ Nat.Prime p && Nat.blt p 114) = true := by decide

private lemma smallPrimes30_complete :
    (List.range 114).all (fun n ↦ smallPrimes30.elem n || isNotSmallPrime n) = true := rfl

private lemma nthPrime_eq_smallPrimes30 {i : ℕ} (hi : i < 30) :
    nthPrime i = smallPrimes30[i]'(by rw [smallPrimes30_len]; exact hi) := by
  set p := smallPrimes30[i]'(by rw [smallPrimes30_len]; exact hi)
  have hmem_p : p ∈ smallPrimes30 := List.getElem_mem _
  have hall := List.all_eq_true.mp smallPrimes30_primes p hmem_p
  rw [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at hall
  obtain ⟨hp, hp114⟩ := hall
  have hcnt : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range p).filter Nat.Prime =
        Finset.image (fun j : Fin i ↦ smallPrimes30[j.1]'(by rw [smallPrimes30_len]; omega))
          Finset.univ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hqp, hq⟩
        have hq114 : q < 114 := lt_trans hqp hp114
        have hmem_r := List.all_eq_true.mp smallPrimes30_complete q (List.mem_range.mpr hq114)
        have hq_mem : q ∈ smallPrimes30 := by
          rcases (Bool.or_eq_true _ _).mp hmem_r with hel | hnp
          · simpa using hel
          · exact absurd hq (not_prime_of_isNotSmallPrime hnp)
        obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq_mem
        rw [smallPrimes30_len] at hj
        have hji : j < i := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hij
          · omega
          · have hlt := List.pairwise_iff_getElem.mp smallPrimes30_pairwise i j
              (by rw [smallPrimes30_len]; exact hi) (by rw [smallPrimes30_len]; exact hj) hij
            omega
        exact ⟨⟨j, hji⟩, hjq⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        have hmem_j : smallPrimes30[j]'(by rw [smallPrimes30_len]; omega) ∈ smallPrimes30 :=
          List.getElem_mem _
        have hjp := (Bool.and_eq_true _ _).mp
          (List.all_eq_true.mp smallPrimes30_primes _ hmem_j)
        have hlt := List.pairwise_iff_getElem.mp smallPrimes30_pairwise j i
          (by rw [smallPrimes30_len]; omega) (by rw [smallPrimes30_len]; exact hi) hj
        exact ⟨hlt, decide_eq_true_eq.mp hjp.1⟩
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      dsimp only at hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := List.pairwise_iff_getElem.mp smallPrimes30_pairwise a.1 b.1
          (by rw [smallPrimes30_len]; omega) (by rw [smallPrimes30_len]; omega) hlt
        omega
      · have := List.pairwise_iff_getElem.mp smallPrimes30_pairwise b.1 a.1
          (by rw [smallPrimes30_len]; omega) (by rw [smallPrimes30_len]; omega) hlt
        omega
  rw [nthPrime_def, ← hcnt, Nat.nth_count hp]

private lemma nthPrime_eq {i p : ℕ} (hi : i < 30)
    (hp : smallPrimes30[i]'(by rw [smallPrimes30_len]; exact hi) = p) : nthPrime i = p :=
  (nthPrime_eq_smallPrimes30 hi).trans hp

end SmallPrimes

/-! ### 2. Theory-1 Counterexamples and Sharp Repairs (`template.tex:377–426`) -/

section TheoryOne

private noncomputable def bt3ListLabeling (L : List ℕ) : (perfectBinaryTree 3).EdgeLabeling ℕ :=
  fun e ↦ L.getD (pbtEdgeFinEquiv 3 e).1 0

private lemma list_getD_eq_getElem {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 = L[i] := by
  simp [List.getElem?_eq_getElem hi]

private lemma isPrimeEdgeLabeling_bt3ListLabeling {L : List ℕ} (hL : L.length = 14)
    (hp : L.all (fun p ↦ Nat.Prime p) = true) (hnd : L.Nodup) :
    IsPrimeEdgeLabeling (perfectBinaryTree 3) (bt3ListLabeling L) := by
  have hnc : (perfectBinaryTree 3).edgeSet.ncard = 14 := by rw [eq2_edge_count]; norm_num
  rw [isPrimeEdgeLabeling_iff]
  refine ⟨fun e ↦ ?_, fun e₁ e₂ heq ↦ ?_⟩
  · have hi : (pbtEdgeFinEquiv 3 e).1 < L.length := by rw [hL, ← hnc]; exact (pbtEdgeFinEquiv 3 e).2
    dsimp only [bt3ListLabeling]
    rw [list_getD_eq_getElem hi]
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hp _ (List.getElem_mem hi))
  · have hi₁ : (pbtEdgeFinEquiv 3 e₁).1 < L.length := by
      rw [hL, ← hnc]; exact (pbtEdgeFinEquiv 3 e₁).2
    have hi₂ : (pbtEdgeFinEquiv 3 e₂).1 < L.length := by
      rw [hL, ← hnc]; exact (pbtEdgeFinEquiv 3 e₂).2
    dsimp only [bt3ListLabeling] at heq
    rw [list_getD_eq_getElem hi₁, list_getD_eq_getElem hi₂] at heq
    exact (pbtEdgeFinEquiv 3).injective (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))

private lemma bt3ListLabeling_parent {L : List ℕ} {v : PerfectBinaryTreeVertex 3}
    (hv : v ≠ .root) :
    bt3ListLabeling L ⟨s(v, v.parent), (perfectBinaryTree 3).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv)⟩ = L.getD (pbtEdgeIdx v) 0 := by
  simp only [bt3ListLabeling, pbtEdgeFinEquiv_apply_parent hv]

private lemma bt3ListLabeling_child {L : List ℕ} {v w : PerfectBinaryTreeVertex 3}
    (hw : w ≠ .root) (hp : w.parent = v) (hadj : (perfectBinaryTree 3).Adj v w) :
    bt3ListLabeling L ⟨s(v, w), (perfectBinaryTree 3).mem_edgeSet.mpr hadj⟩ =
      L.getD (pbtEdgeIdx w) 0 := by
  have heq : (⟨s(v, w), (perfectBinaryTree 3).mem_edgeSet.mpr hadj⟩ :
      (perfectBinaryTree 3).edgeSet) = ⟨s(w, w.parent), (perfectBinaryTree 3).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root hw)⟩ := by
    subst hp; exact Subtype.ext Sym2.eq_swap
  rw [heq, bt3ListLabeling_parent hw]

private lemma bt3ListLabeling_internal_weight (L : List ℕ)
    {v : PerfectBinaryTreeVertex 3} (hv0 : 0 < v.depth) (hv3 : v.depth < 3) :
    (perfectBinaryTree 3).inducedWeight (bt3ListLabeling L) v =
      L.getD (pbtEdgeIdx (leftChild v hv3)) 0 + L.getD (pbtEdgeIdx (rightChild v hv3)) 0 +
        L.getD (pbtEdgeIdx v) 0 := by
  have hvne : v ≠ .root := fun h ↦ by rw [h, PerfectBinaryTreeVertex.depth_root] at hv0; omega
  rw [inducedWeight_perfectBinaryTree_internal hv0 hv3,
    bt3ListLabeling_child (leftChild_ne_root v hv3) (parent_leftChild v hv3)
      (adj_leftChild v hv3),
    bt3ListLabeling_child (rightChild_ne_root v hv3) (parent_rightChild v hv3)
      (adj_rightChild v hv3),
    bt3ListLabeling_parent hvne]

/-- Disjoint-node counterexample on a level-3 perfect binary tree showing that `P₁ + P₂ < Q₁ + Q₂`
alone does not prevent equal three-edge vertex weights without an upper-edge bound `P₃ ≤ Q₃`:
there exist a prime edge labeling `f` and distinct internal vertices `u ≠ v` with disjoint
incident edge sets, sorted prime labels `(3, 5, 29)` at `u` and `(7, 11, 19)` at `v` satisfying
`3 + 5 < 7 + 11`, yet equal induced weights `37 = 37`. -/
theorem theory1_literal_disjoint_counterexample :
    ∃ (f : (perfectBinaryTree 3).EdgeLabeling ℕ) (u v : PerfectBinaryTreeVertex 3),
      IsPrimeEdgeLabeling (perfectBinaryTree 3) f ∧
        0 < u.depth ∧ u.depth < 3 ∧ 0 < v.depth ∧ v.depth < 3 ∧ u ≠ v ∧
        Disjoint ((perfectBinaryTree 3).incidenceSet u)
          ((perfectBinaryTree 3).incidenceSet v) ∧
        (∃ a b c : (perfectBinaryTree 3).edgeSet,
          a.1 ∈ (perfectBinaryTree 3).incidenceSet u ∧
          b.1 ∈ (perfectBinaryTree 3).incidenceSet u ∧
          c.1 ∈ (perfectBinaryTree 3).incidenceSet u ∧
          f a = 3 ∧ f b = 5 ∧ f c = 29) ∧
        (∃ d e g : (perfectBinaryTree 3).edgeSet,
          d.1 ∈ (perfectBinaryTree 3).incidenceSet v ∧
          e.1 ∈ (perfectBinaryTree 3).incidenceSet v ∧
          g.1 ∈ (perfectBinaryTree 3).incidenceSet v ∧
          f d = 7 ∧ f e = 11 ∧ f g = 19) ∧
        (perfectBinaryTree 3).inducedWeight f u =
          (perfectBinaryTree 3).inducedWeight f v ∧
        (perfectBinaryTree 3).inducedWeight f u = 37 := by
  let L : List ℕ := [3, 5, 2, 13, 17, 23, 7, 11, 29, 31, 37, 19, 41, 43]
  let f := bt3ListLabeling L
  let u : PerfectBinaryTreeVertex 3 := .left (.left .root)
  let v : PerfectBinaryTreeVertex 3 := .right (.right .root)
  have hf : IsPrimeEdgeLabeling (perfectBinaryTree 3) f :=
    isPrimeEdgeLabeling_bt3ListLabeling rfl (by decide) (by decide)
  have hu0 : 0 < u.depth := by simp [u]
  have hu3 : u.depth < 3 := by simp [u]
  have hv0 : 0 < v.depth := by simp [v]
  have hv3 : v.depth < 3 := by simp [v]
  have huv : u ≠ v := by simp [u, v]
  have hdisj : Disjoint ((perfectBinaryTree 3).incidenceSet u)
      ((perfectBinaryTree 3).incidenceSet v) := by
    rw [Set.disjoint_left]
    rintro e heu hev
    induction e using Sym2.ind with | _ x y =>
      have hex : (perfectBinaryTree 3).Adj x y := heu.1
      rcases Sym2.mem_iff.mp heu.2 with rfl | rfl <;> rcases Sym2.mem_iff.mp hev.2 with hvx | hvy
      · exact huv hvx.symm
      · rw [← hvy] at hex; exact absurd hex (by simp [u, v])
      · rw [← hvx] at hex; exact absurd hex.symm (by simp [u, v])
      · exact huv hvy.symm
  let uL := leftChild u hu3
  let uR := rightChild u hu3
  let vL := leftChild v hv3
  let vR := rightChild v hv3
  have huL_idx : pbtEdgeIdx uL = 0 := by simp [uL, u, pbtEdgeIdx_def]
  have huR_idx : pbtEdgeIdx uR = 1 := by simp [uR, u, pbtEdgeIdx_def]
  have hu_idx : pbtEdgeIdx u = 8 := by simp [u, pbtEdgeIdx_def]
  have hvL_idx : pbtEdgeIdx vL = 6 := by simp [vL, v, pbtEdgeIdx_def]
  have hvR_idx : pbtEdgeIdx vR = 7 := by simp [vR, v, pbtEdgeIdx_def]
  have hv_idx : pbtEdgeIdx v = 11 := by simp [v, pbtEdgeIdx_def]
  have hwu : (perfectBinaryTree 3).inducedWeight f u = 37 := by
    rw [bt3ListLabeling_internal_weight L hu0 hu3, huL_idx, huR_idx, hu_idx]; decide
  have hwv : (perfectBinaryTree 3).inducedWeight f v = 37 := by
    rw [bt3ListLabeling_internal_weight L hv0 hv3, hvL_idx, hvR_idx, hv_idx]; decide
  refine ⟨f, u, v, hf, hu0, hu3, hv0, hv3, huv, hdisj, ?_, ?_, hwu.trans hwv.symm, hwu⟩
  · refine ⟨⟨s(u, uL), (perfectBinaryTree 3).mem_edgeSet.mpr (adj_leftChild u hu3)⟩,
      ⟨s(u, uR), (perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild u hu3)⟩,
      ⟨s(u, u.parent), (perfectBinaryTree 3).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root (by simp))⟩, ?_⟩
    refine ⟨⟨(perfectBinaryTree 3).mem_edgeSet.mpr (adj_leftChild u hu3), Sym2.mem_mk_left _ _⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild u hu3), Sym2.mem_mk_left _ _⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root (by simp)), Sym2.mem_mk_left _ _⟩,
      ?_, ?_, ?_⟩
    · dsimp only [f, uL]; rw [bt3ListLabeling_child (leftChild_ne_root u hu3)
        (parent_leftChild u hu3) (adj_leftChild u hu3), huL_idx]; rfl
    · dsimp only [f, uR]; rw [bt3ListLabeling_child (rightChild_ne_root u hu3)
        (parent_rightChild u hu3) (adj_rightChild u hu3), huR_idx]; rfl
    · dsimp only [f]; rw [bt3ListLabeling_parent (by simp), hu_idx]; rfl
  · refine ⟨⟨s(v, vL), (perfectBinaryTree 3).mem_edgeSet.mpr (adj_leftChild v hv3)⟩,
      ⟨s(v, vR), (perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild v hv3)⟩,
      ⟨s(v, v.parent), (perfectBinaryTree 3).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root (by simp))⟩, ?_⟩
    refine ⟨⟨(perfectBinaryTree 3).mem_edgeSet.mpr (adj_leftChild v hv3), Sym2.mem_mk_left _ _⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild v hv3), Sym2.mem_mk_left _ _⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root (by simp)), Sym2.mem_mk_left _ _⟩,
      ?_, ?_, ?_⟩
    · dsimp only [f, vL]; rw [bt3ListLabeling_child (leftChild_ne_root v hv3)
        (parent_leftChild v hv3) (adj_leftChild v hv3), hvL_idx]; rfl
    · dsimp only [f, vR]; rw [bt3ListLabeling_child (rightChild_ne_root v hv3)
        (parent_rightChild v hv3) (adj_rightChild v hv3), hvR_idx]; rfl
    · dsimp only [f]; rw [bt3ListLabeling_parent (by simp), hv_idx]; rfl

/-- Shared-edge counterexample on a level-3 perfect binary tree showing that `P₁ + P₂ < Q₁ + Q₂`
alone does not prevent equal three-edge vertex weights without `P₃ ≤ Q₃`: `u = .left (.left .root)`
and `v = .left .root` share the single edge `s(u, v)` with label `11`, have sorted incident prime
labels `(3, 11, 17)` and `(7, 11, 13)` satisfying `3 + 11 < 7 + 11`, yet equal induced weights
`31 = 31`. -/
theorem theory1_literal_shared_edge_counterexample :
    ∃ (f : (perfectBinaryTree 3).EdgeLabeling ℕ) (u v : PerfectBinaryTreeVertex 3),
      IsPrimeEdgeLabeling (perfectBinaryTree 3) f ∧
        0 < u.depth ∧ u.depth < 3 ∧ 0 < v.depth ∧ v.depth < 3 ∧ u ≠ v ∧
        (perfectBinaryTree 3).Adj u v ∧
        (perfectBinaryTree 3).incidenceSet u ∩ (perfectBinaryTree 3).incidenceSet v = {s(u, v)} ∧
        (∃ hadj : (perfectBinaryTree 3).Adj u v,
          f ⟨s(u, v), (perfectBinaryTree 3).mem_edgeSet.mpr hadj⟩ = 11) ∧
        (∃ a b : (perfectBinaryTree 3).edgeSet,
          a.1 ∈ (perfectBinaryTree 3).incidenceSet u ∧
          b.1 ∈ (perfectBinaryTree 3).incidenceSet u ∧
          f a = 3 ∧ f b = 17) ∧
        (∃ c d : (perfectBinaryTree 3).edgeSet,
          c.1 ∈ (perfectBinaryTree 3).incidenceSet v ∧
          d.1 ∈ (perfectBinaryTree 3).incidenceSet v ∧
          f c = 7 ∧ f d = 13) ∧
        (perfectBinaryTree 3).inducedWeight f u =
          (perfectBinaryTree 3).inducedWeight f v ∧
        (perfectBinaryTree 3).inducedWeight f u = 31 := by
  let L : List ℕ := [3, 17, 2, 5, 19, 23, 29, 31, 11, 7, 37, 41, 13, 43]
  let f := bt3ListLabeling L
  let u : PerfectBinaryTreeVertex 3 := .left (.left .root)
  let v : PerfectBinaryTreeVertex 3 := .left .root
  have hf : IsPrimeEdgeLabeling (perfectBinaryTree 3) f :=
    isPrimeEdgeLabeling_bt3ListLabeling rfl (by decide) (by decide)
  have hu0 : 0 < u.depth := by simp [u]
  have hu3 : u.depth < 3 := by simp [u]
  have hv0 : 0 < v.depth := by simp [v]
  have hv3 : v.depth < 3 := by simp [v]
  have huv : u ≠ v := by simp [u, v]
  have hadj : (perfectBinaryTree 3).Adj u v := by simp [u, v]
  have hinter : (perfectBinaryTree 3).incidenceSet u ∩
      (perfectBinaryTree 3).incidenceSet v = {s(u, v)} := by
    ext e
    induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with hvx | hvy
        · exact absurd hvx.symm huv
        · rw [hvy]
        · rw [hvx, Sym2.eq_swap]
        · exact absurd hvy.symm huv
      · intro h; rw [h]; exact ⟨⟨hadj, Sym2.mem_mk_left _ _⟩, ⟨hadj, Sym2.mem_mk_right _ _⟩⟩
  let uL := leftChild u hu3
  let uR := rightChild u hu3
  let vR := rightChild v hv3
  have huL_idx : pbtEdgeIdx uL = 0 := by simp [uL, u, pbtEdgeIdx_def]
  have huR_idx : pbtEdgeIdx uR = 1 := by simp [uR, u, pbtEdgeIdx_def]
  have hu_idx : pbtEdgeIdx u = 8 := by simp [u, pbtEdgeIdx_def]
  have hvR_idx : pbtEdgeIdx vR = 9 := by simp [vR, v, pbtEdgeIdx_def]
  have hv_idx : pbtEdgeIdx v = 12 := by simp [v, pbtEdgeIdx_def]
  have hup : u.parent = v := by
    dsimp only [u, v]; rw [PerfectBinaryTreeVertex.parent_left_of_ne_root (by simp)]; simp
  have hshared : ∃ hadj' : (perfectBinaryTree 3).Adj u v,
      f ⟨s(u, v), (perfectBinaryTree 3).mem_edgeSet.mpr hadj'⟩ = 11 := by
    refine ⟨hadj, ?_⟩
    have heq : (⟨s(u, v), (perfectBinaryTree 3).mem_edgeSet.mpr hadj⟩ :
        (perfectBinaryTree 3).edgeSet) = ⟨s(u, u.parent), (perfectBinaryTree 3).mem_edgeSet.mpr
          (PerfectBinaryTreeVertex.adj_parent_of_ne_root (by simp))⟩ :=
      Subtype.ext (congrArg (Sym2.mk u) hup.symm)
    rw [heq]; dsimp only [f]; rw [bt3ListLabeling_parent (by simp), hu_idx]; rfl
  have hwu : (perfectBinaryTree 3).inducedWeight f u = 31 := by
    rw [bt3ListLabeling_internal_weight L hu0 hu3, huL_idx, huR_idx, hu_idx]; decide
  have hwv : (perfectBinaryTree 3).inducedWeight f v = 31 := by
    have hvL : leftChild v hv3 = u := by simp [v, u]
    rw [bt3ListLabeling_internal_weight L hv0 hv3, hvL, hu_idx, hvR_idx, hv_idx]; decide
  refine ⟨f, u, v, hf, hu0, hu3, hv0, hv3, huv, hadj, hinter, hshared, ?_, ?_,
    hwu.trans hwv.symm, hwu⟩
  · refine ⟨⟨s(u, uL), (perfectBinaryTree 3).mem_edgeSet.mpr (adj_leftChild u hu3)⟩,
      ⟨s(u, uR), (perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild u hu3)⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr (adj_leftChild u hu3), Sym2.mem_mk_left _ _⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild u hu3), Sym2.mem_mk_left _ _⟩, ?_, ?_⟩
    · dsimp only [f, uL]; rw [bt3ListLabeling_child (leftChild_ne_root u hu3)
        (parent_leftChild u hu3) (adj_leftChild u hu3), huL_idx]; rfl
    · dsimp only [f, uR]; rw [bt3ListLabeling_child (rightChild_ne_root u hu3)
        (parent_rightChild u hu3) (adj_rightChild u hu3), huR_idx]; rfl
  · refine ⟨⟨s(v, vR), (perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild v hv3)⟩,
      ⟨s(v, v.parent), (perfectBinaryTree 3).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root (by simp))⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr (adj_rightChild v hv3), Sym2.mem_mk_left _ _⟩,
      ⟨(perfectBinaryTree 3).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root (by simp)), Sym2.mem_mk_left _ _⟩,
      ?_, ?_⟩
    · dsimp only [f, vR]; rw [bt3ListLabeling_child (rightChild_ne_root v hv3)
        (parent_rightChild v hv3) (adj_rightChild v hv3), hvR_idx]; rfl
    · dsimp only [f]; rw [bt3ListLabeling_parent (by simp), hv_idx]; rfl

/-- Sharp three-edge sum inequality: when `P₁ + P₂ < Q₁ + Q₂` and `P₃ ≤ Q₃`, the three-edge sums
satisfy `P₁ + P₂ + P₃ < Q₁ + Q₂ + Q₃`. -/
theorem theory1_repaired_of_le {P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ}
    (h12 : P₁ + P₂ < Q₁ + Q₂) (h3 : P₃ ≤ Q₃) :
    P₁ + P₂ + P₃ < Q₁ + Q₂ + Q₃ := by omega

/-- Shared-edge three-edge sum inequality: if `P₁ < P₂ < Z < Q₁ < Q₂` and `Z ≤ Q₃` (in
particular `Q₃ = Z` when `Z` is the shared edge), then `P₁ + P₂ + Z < Q₁ + Q₂ + Q₃`. -/
theorem theory1_shared_edge_repaired {P₁ P₂ Z Q₁ Q₂ Q₃ : ℕ}
    (hP : P₁ < P₂) (hPZ : P₂ < Z) (hZQ₁ : Z < Q₁) (hQ : Q₁ < Q₂) (hZQ₃ : Z ≤ Q₃) :
    P₁ + P₂ + Z < Q₁ + Q₂ + Q₃ := by omega

end TheoryOne

/-! ### 3. Consecutive-Prime Antimagic Theorem for All Perfect Binary Trees (`l ≥ 1`) -/

section MainTheorem

/-- Left-child edge indices respect strict `pbtEdgeIdx` ordering. -/
theorem pbtEdgeIdx_leftChild_lt_leftChild {l : ℕ} {u v : PerfectBinaryTreeVertex l}
    (hu : u.depth < l) (hv : v.depth < l) (huv : pbtEdgeIdx u < pbtEdgeIdx v) :
    pbtEdgeIdx (leftChild u hu) < pbtEdgeIdx (leftChild v hv) := by
  rw [pbtEdgeIdx_lt_iff] at huv ⊢
  rcases huv with hlt | ⟨heq, hx⟩
  · exact Or.inl (by simp; omega)
  · exact Or.inr ⟨by simp [heq], by simp; omega⟩

/-- Right-child edge indices respect strict `pbtEdgeIdx` ordering. -/
theorem pbtEdgeIdx_rightChild_lt_rightChild {l : ℕ} {u v : PerfectBinaryTreeVertex l}
    (hu : u.depth < l) (hv : v.depth < l) (huv : pbtEdgeIdx u < pbtEdgeIdx v) :
    pbtEdgeIdx (rightChild u hu) < pbtEdgeIdx (rightChild v hv) := by
  rw [pbtEdgeIdx_lt_iff] at huv ⊢
  rcases huv with hlt | ⟨heq, hx⟩
  · exact Or.inl (by simp; omega)
  · exact Or.inr ⟨by simp [heq], by simp; omega⟩

/-- On internal vertices (`0 < depth < l`), induced weights under `pbtPrimeLabeling l` are
strictly monotone with respect to `pbtEdgeIdx`. -/
theorem inducedWeight_pbtPrimeLabeling_strictMono_internal {l : ℕ}
    {u v : PerfectBinaryTreeVertex l} (hu0 : 0 < u.depth) (hul : u.depth < l)
    (hv0 : 0 < v.depth) (hvl : v.depth < l) (huv : pbtEdgeIdx u < pbtEdgeIdx v) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) u <
      (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v := by
  rw [inducedWeight_pbtPrimeLabeling_internal hu0 hul,
    inducedWeight_pbtPrimeLabeling_internal hv0 hvl]
  have h1 := nthPrime_strictMono (pbtEdgeIdx_leftChild_lt_leftChild hul hvl huv)
  have h2 := nthPrime_strictMono (pbtEdgeIdx_rightChild_lt_rightChild hul hvl huv)
  have h3 := nthPrime_strictMono huv
  omega

/-- Every leaf has strictly smaller induced weight than every internal vertex under
`pbtPrimeLabeling l`. -/
theorem inducedWeight_pbtPrimeLabeling_leaf_lt_internal {l : ℕ}
    {u v : PerfectBinaryTreeVertex l} (hu : u.depth = l) (hv0 : 0 < v.depth) (hvl : v.depth < l) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) u <
      (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v := by
  have hl : 1 ≤ l := by omega
  rw [inducedWeight_pbtPrimeLabeling_leaf hl hu, inducedWeight_pbtPrimeLabeling_internal hv0 hvl]
  have hlt : horizIdx u < pbtEdgeIdx v :=
    lt_of_lt_of_le (lt_of_lt_of_eq (horizIdx_lt u) (by rw [hu]))
      (two_pow_le_pbtEdgeIdx_of_depth_lt hvl)
  have hp := nthPrime_strictMono hlt
  have hpos1 : 0 < nthPrime (pbtEdgeIdx (leftChild v hvl)) :=
    lt_of_lt_of_le (by omega) (two_le_nthPrime _)
  omega

/-- Every leaf has strictly smaller induced weight than the root under `pbtPrimeLabeling l`
(`1 ≤ l`). -/
theorem inducedWeight_pbtPrimeLabeling_leaf_lt_root {l : ℕ} (hl : 1 ≤ l)
    {u : PerfectBinaryTreeVertex l} (hu : u.depth = l) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) u <
      (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) .root := by
  rw [inducedWeight_pbtPrimeLabeling_leaf hl hu, inducedWeight_pbtPrimeLabeling_root hl]
  rcases Nat.eq_or_lt_of_le hl with rfl | hl2
  · have hux : horizIdx u < 2 := by simpa [hu] using horizIdx_lt u
    have hle : nthPrime (horizIdx u) ≤ nthPrime 1 := nthPrime_le_nthPrime_iff.mpr (by omega)
    rw [nthPrime_one] at hle
    norm_num; omega
  · have hpow : 4 ≤ 2 ^ l := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ l)
    have hlt : horizIdx u < 2 ^ (l + 1) - 4 := by
      have := lt_of_lt_of_eq (horizIdx_lt u) (by rw [hu])
      rw [pow_succ']; omega
    have hp := nthPrime_strictMono hlt
    have hpos : 0 < nthPrime (2 ^ (l + 1) - 3) := lt_of_lt_of_le (by omega) (two_le_nthPrime _)
    omega

/-- No internal vertex (`0 < v.depth < l`) has induced weight equal to the root under
`pbtPrimeLabeling l`. -/
theorem inducedWeight_pbtPrimeLabeling_internal_ne_root {l : ℕ}
    {v : PerfectBinaryTreeVertex l} (hv0 : 0 < v.depth) (hvl : v.depth < l) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v ≠
      (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) .root := by
  have hl : 2 ≤ l := by omega
  rcases Nat.eq_or_lt_of_le hl with rfl | hl3
  · have hvd : v.depth = 1 := by omega
    rw [inducedWeight_pbtPrimeLabeling_secondToLast (by omega) hvd,
      inducedWeight_pbtPrimeLabeling_root (by omega)]
    have h4 : nthPrime 4 = 11 := nthPrime_four
    have h5 : nthPrime 5 = 13 := nthPrime_eq (by decide) rfl
    have hvx : horizIdx v < 2 := by simpa [hvd] using horizIdx_lt v
    norm_num; rw [h5]
    interval_cases hx : horizIdx v
    · rw [nthPrime_zero, nthPrime_one, h4]; omega
    · rw [nthPrime_two, nthPrime_three, h5]; omega
  · have hpow8 : 8 ≤ 2 ^ l := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hl3
    have hpow16 : 16 ≤ 2 ^ (l + 1) := by rw [pow_succ']; omega
    have heven_root : Even ((perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) .root) := by
      rw [inducedWeight_pbtPrimeLabeling_root (by omega)]
      exact even_nthPrime_add_nthPrime (by omega) (by omega)
    rcases Nat.eq_zero_or_pos (pbtEdgeIdx (leftChild v hvl)) with h0 | hpos
    · have h0' := h0
      rw [pbtEdgeIdx_def, depth_leftChild, horizIdx_leftChild] at h0'
      have hx0 : horizIdx v = 0 := by omega
      have hsub0 : 2 ^ (l + 1) - 2 ^ (v.depth + 1 + 1) = 0 := by omega
      have hle_pow : 2 ^ (l + 1) ≤ 2 ^ (v.depth + 1 + 1) := Nat.sub_eq_zero_iff_le.mp hsub0
      have hle_exp : l + 1 ≤ v.depth + 1 + 1 :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle_pow
      have hvd : v.depth = l - 1 := by omega
      rw [inducedWeight_pbtPrimeLabeling_secondToLast (by omega) hvd,
        inducedWeight_pbtPrimeLabeling_root (by omega), hx0]
      simp only [mul_zero, zero_add, add_zero, nthPrime_zero, nthPrime_one]
      have hlt1 : 5 < nthPrime (2 ^ (l + 1) - 3) := five_lt_nthPrime (by omega)
      have hlt2 : nthPrime (2 ^ l) < nthPrime (2 ^ (l + 1) - 4) := by
        apply nthPrime_strictMono; rw [pow_succ']; omega
      omega
    · have hodd_v : Odd ((perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v) := by
        rw [inducedWeight_pbtPrimeLabeling_internal hv0 hvl]
        have h1 := pbtEdgeIdx_leftChild_lt_rightChild v hvl
        have h2 := pbtEdgeIdx_rightChild_lt_self v hvl
        exact odd_nthPrime_add_add hpos (by omega) (by omega)
      exact fun heq ↦ (Nat.not_odd_iff_even.mpr (heq ▸ heven_root)) hodd_v

/-- For every `l ≥ 1`, `pbtPrimeLabeling l` is a consecutive-prime antimagic labeling of
`SimpleGraph.perfectBinaryTree l`. -/
theorem isConsecutivePrimeAntimagicLabeling_pbtPrimeLabeling {l : ℕ} (hl : 1 ≤ l) :
    IsConsecutivePrimeAntimagicLabeling (perfectBinaryTree l) (pbtPrimeLabeling l) := by
  rw [isConsecutivePrimeAntimagicLabeling_iff]
  refine ⟨isConsecutivePrimeEdgeLabeling_pbtPrimeLabeling l, fun u v heq ↦ ?_⟩
  by_contra hne
  rcases Nat.eq_zero_or_pos u.depth with hu0 | hu0 <;>
    rcases Nat.eq_zero_or_pos v.depth with hv0 | hv0
  · exact hne (ext_depth_horizIdx (hu0.trans hv0.symm)
      (by rw [PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hu0,
        PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hv0]))
  · rw [PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hu0] at heq
    rcases lt_or_eq_of_le v.depth_le with hvl | hvl
    · exact inducedWeight_pbtPrimeLabeling_internal_ne_root hv0 hvl heq.symm
    · exact absurd heq (ne_of_gt (inducedWeight_pbtPrimeLabeling_leaf_lt_root hl hvl))
  · rw [PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hv0] at heq
    rcases lt_or_eq_of_le u.depth_le with hul | hul
    · exact inducedWeight_pbtPrimeLabeling_internal_ne_root hu0 hul heq
    · exact absurd heq (ne_of_lt (inducedWeight_pbtPrimeLabeling_leaf_lt_root hl hul))
  · rcases lt_or_eq_of_le u.depth_le with hul | hul <;>
      rcases lt_or_eq_of_le v.depth_le with hvl | hvl
    · rcases lt_trichotomy (pbtEdgeIdx u) (pbtEdgeIdx v) with hlt | heqi | hgt
      · exact absurd heq (ne_of_lt
          (inducedWeight_pbtPrimeLabeling_strictMono_internal hu0 hul hv0 hvl hlt))
      · exact hne (pbtEdgeIdx_inj heqi)
      · exact absurd heq (ne_of_gt
          (inducedWeight_pbtPrimeLabeling_strictMono_internal hv0 hvl hu0 hul hgt))
    · exact absurd heq (ne_of_gt (inducedWeight_pbtPrimeLabeling_leaf_lt_internal hvl hu0 hul))
    · exact absurd heq (ne_of_lt (inducedWeight_pbtPrimeLabeling_leaf_lt_internal hul hv0 hvl))
    · have hx : horizIdx u ≠ horizIdx v :=
        fun hhx ↦ hne (ext_depth_horizIdx (hul.trans hvl.symm) hhx)
      rw [inducedWeight_pbtPrimeLabeling_leaf hl hul,
        inducedWeight_pbtPrimeLabeling_leaf hl hvl] at heq
      exact hx (nthPrime_injective heq)

/-- Every perfect binary tree `perfectBinaryTree l` with `l ≥ 1` is consecutive-prime antimagic. -/
theorem isConsecutivePrimeAntimagic_perfectBinaryTree {l : ℕ} (hl : 1 ≤ l) :
    IsConsecutivePrimeAntimagic (perfectBinaryTree l) :=
  isConsecutivePrimeAntimagic_iff.mpr
    ⟨pbtPrimeLabeling l, isConsecutivePrimeAntimagicLabeling_pbtPrimeLabeling hl⟩

/-- Every perfect binary tree `perfectBinaryTree l` with `l ≥ 1` is prime antimagic. -/
theorem isPrimeAntimagic_perfectBinaryTree {l : ℕ} (hl : 1 ≤ l) :
    IsPrimeAntimagic (perfectBinaryTree l) :=
  (isConsecutivePrimeAntimagic_perfectBinaryTree hl).isPrimeAntimagic

/-- At `l = 0`, `perfectBinaryTree 0` has an empty edge set, so no nonempty edge assignment
exists. -/
theorem perfectBinaryTree_zero_edgeSet_empty : (perfectBinaryTree 0).edgeSet = ∅ := by
  ext e; induction e using Sym2.ind with | _ u v => simp

/-- `perfectBinaryTree 0` has no edges. -/
theorem not_nonempty_edgeSet_perfectBinaryTree_zero :
    ¬ (perfectBinaryTree 0).edgeSet.Nonempty := by
  rw [perfectBinaryTree_zero_edgeSet_empty]; simp

/-- Under every edge labeling, the sole vertex `.root` of `perfectBinaryTree 0` has induced weight
`0`. -/
theorem inducedWeight_perfectBinaryTree_zero (f : (perfectBinaryTree 0).EdgeLabeling ℕ) :
    (perfectBinaryTree 0).inducedWeight f .root = 0 :=
  SimpleGraph.inducedWeight_eq_zero_of_forall_not_adj f (by simp)

/-- Under the vacuous universal quantifier of `IsConsecutivePrimeAntimagic`, `perfectBinaryTree 0`
is vacuously consecutive-prime antimagic (`|V| = 1`, `|E| = 0`). -/
theorem isConsecutivePrimeAntimagic_perfectBinaryTree_zero :
    IsConsecutivePrimeAntimagic (perfectBinaryTree 0) :=
  isConsecutivePrimeAntimagic_of_subsingleton (perfectBinaryTree 0)

/-- `perfectBinaryTree 0` is vacuously prime antimagic (`|V| = 1`, `|E| = 0`). -/
theorem isPrimeAntimagic_perfectBinaryTree_zero :
    IsPrimeAntimagic (perfectBinaryTree 0) :=
  isPrimeAntimagic_of_subsingleton (perfectBinaryTree 0)

end MainTheorem

/-! ### 4. Levels `0..4` and Table 1 Exact Checks (`template.tex:284–360, 573–597`) -/

section LevelsAndTableOne

/-- Under every edge labeling of `perfectBinaryTree 0`, the root has induced weight `0 ≠ 2`. -/
theorem pbt_table1_level0_root_ne (f : (perfectBinaryTree 0).EdgeLabeling ℕ) :
    (perfectBinaryTree 0).inducedWeight f .root ≠ 2 := by
  rw [inducedWeight_perfectBinaryTree_zero]; decide

/-- Exact induced vertex weights and counts for `perfectBinaryTree 1` under `pbtPrimeLabeling 1`. -/
theorem pbt_level1_weights :
    (perfectBinaryTree 1).inducedWeight (pbtPrimeLabeling 1) .root = 5 ∧
      (perfectBinaryTree 1).inducedWeight (pbtPrimeLabeling 1) (.left .root) = 2 ∧
      (perfectBinaryTree 1).inducedWeight (pbtPrimeLabeling 1) (.right .root) = 3 ∧
      Fintype.card (PerfectBinaryTreeVertex 1) = 3 ∧
      (perfectBinaryTree 1).edgeSet.ncard = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [inducedWeight_pbtPrimeLabeling_root le_rfl]; norm_num
  · rw [inducedWeight_pbtPrimeLabeling_leaf le_rfl (by simp), horizIdx_left, horizIdx_root,
      nthPrime_zero]
  · rw [inducedWeight_pbtPrimeLabeling_leaf le_rfl (by simp), horizIdx_right, horizIdx_root,
      PerfectBinaryTreeVertex.depth_root, pow_zero, add_zero, nthPrime_one]
  · rw [card_perfectBinaryTreeVertex]; decide
  · rw [eq2_edge_count]; decide

/-- Exact induced vertex weights and counts for `perfectBinaryTree 2` under `pbtPrimeLabeling 2`. -/
theorem pbt_level2_weights :
    (perfectBinaryTree 2).inducedWeight (pbtPrimeLabeling 2) (.left .root) = 16 ∧
      (perfectBinaryTree 2).inducedWeight (pbtPrimeLabeling 2) (.right .root) = 25 ∧
      (perfectBinaryTree 2).inducedWeight (pbtPrimeLabeling 2) .root = 24 ∧
      Fintype.card (PerfectBinaryTreeVertex 2) = 7 ∧
      (perfectBinaryTree 2).edgeSet.ncard = 6 := by
  have h4 : nthPrime 4 = 11 := nthPrime_four
  have h5 : nthPrime 5 = 13 := nthPrime_eq (by decide) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_zero, nthPrime_one, h4]
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_two, nthPrime_three, h5]
  · rw [inducedWeight_pbtPrimeLabeling_root (by decide)]; norm_num; rw [h5]
  · rw [card_perfectBinaryTreeVertex]; decide
  · rw [eq2_edge_count]; decide

/-- Replacing the leftmost leaf edge prime `2` with non-prime `1` gives `1 + 3 + 11 = 15 ≠ 16`. -/
theorem fig3_left_internal_typo_ne : 1 + 3 + 11 ≠ 16 := by decide

/-- Exact induced vertex weights and counts for `perfectBinaryTree 3` under `pbtPrimeLabeling 3`. -/
theorem pbt_level3_weights :
    (perfectBinaryTree 3).inducedWeight (pbtPrimeLabeling 3) (.left (.left .root)) = 28 ∧
      (perfectBinaryTree 3).inducedWeight (pbtPrimeLabeling 3) (.left (.right .root)) = 41 ∧
      (perfectBinaryTree 3).inducedWeight (pbtPrimeLabeling 3) (.right (.left .root)) = 55 ∧
      (perfectBinaryTree 3).inducedWeight (pbtPrimeLabeling 3) (.left .root) = 93 ∧
      (perfectBinaryTree 3).inducedWeight (pbtPrimeLabeling 3) (.right .root) = 111 ∧
      (perfectBinaryTree 3).inducedWeight (pbtPrimeLabeling 3) .root = 84 ∧
      Fintype.card (PerfectBinaryTreeVertex 3) = 15 ∧
      (perfectBinaryTree 3).edgeSet.ncard = 14 := by
  have hp5 : nthPrime 5 = 13 := nthPrime_eq (by decide) rfl
  have hp8 : nthPrime 8 = 23 := nthPrime_eq (by decide) rfl
  have hp9 : nthPrime 9 = 29 := nthPrime_eq (by decide) rfl
  have hp10 : nthPrime 10 = 31 := nthPrime_eq (by decide) rfl
  have hp11 : nthPrime 11 = 37 := nthPrime_eq (by decide) rfl
  have hp12 : nthPrime 12 = 41 := nthPrime_eq (by decide) rfl
  have hp13 : nthPrime 13 = 43 := nthPrime_eq (by decide) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_zero, nthPrime_one, hp8]
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_two, nthPrime_three, hp9]
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_four, hp5, hp10]
  · rw [inducedWeight_pbtPrimeLabeling_internalLevel (by decide) (by simp) (by simp)]
    simp [Finset.sum_range_succ, hp8, hp9, hp12]
  · rw [inducedWeight_pbtPrimeLabeling_internalLevel (by decide) (by simp) (by simp)]
    simp [Finset.sum_range_succ, hp10, hp11, hp13]
  · rw [inducedWeight_pbtPrimeLabeling_root (by decide)]; norm_num; rw [hp12, hp13]
  · rw [card_perfectBinaryTreeVertex]; decide
  · rw [eq2_edge_count]; decide

/-- Exact induced vertex weights and counts for `perfectBinaryTree 4` under `pbtPrimeLabeling 4`. -/
theorem pbt_level4_weights :
    (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4)
        (.left (.left (.left .root))) = 64 ∧
      (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4)
        (.left (.left (.right .root))) = 73 ∧
      (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4)
        (.left (.right (.left .root))) = 91 ∧
      (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4) (.left (.left .root)) = 217 ∧
      (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4) (.left (.right .root)) = 239 ∧
      (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4) (.right (.left .root)) = 255 ∧
      (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4) (.left .root) = 307 ∧
      (perfectBinaryTree 4).inducedWeight (pbtPrimeLabeling 4) .root = 222 ∧
      Fintype.card (PerfectBinaryTreeVertex 4) = 31 ∧
      (perfectBinaryTree 4).edgeSet.ncard = 30 := by
  have hp5 : nthPrime 5 = 13 := nthPrime_eq (by decide) rfl
  have hp16 : nthPrime 16 = 59 := nthPrime_eq (by decide) rfl
  have hp17 : nthPrime 17 = 61 := nthPrime_eq (by decide) rfl
  have hp18 : nthPrime 18 = 67 := nthPrime_eq (by decide) rfl
  have hp19 : nthPrime 19 = 71 := nthPrime_eq (by decide) rfl
  have hp20 : nthPrime 20 = 73 := nthPrime_eq (by decide) rfl
  have hp21 : nthPrime 21 = 79 := nthPrime_eq (by decide) rfl
  have hp24 : nthPrime 24 = 97 := nthPrime_eq (by decide) rfl
  have hp25 : nthPrime 25 = 101 := nthPrime_eq (by decide) rfl
  have hp26 : nthPrime 26 = 103 := nthPrime_eq (by decide) rfl
  have hp28 : nthPrime 28 = 109 := nthPrime_eq (by decide) rfl
  have hp29 : nthPrime 29 = 113 := nthPrime_eq (by decide) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_zero, nthPrime_one, hp16]
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_two, nthPrime_three, hp17]
  · rw [inducedWeight_pbtPrimeLabeling_secondToLast (by decide) (by simp)]
    simp [nthPrime_four, hp5, hp18]
  · rw [inducedWeight_pbtPrimeLabeling_internalLevel (by decide) (by simp) (by simp)]
    simp [Finset.sum_range_succ, hp16, hp17, hp24]
  · rw [inducedWeight_pbtPrimeLabeling_internalLevel (by decide) (by simp) (by simp)]
    simp [Finset.sum_range_succ, hp18, hp19, hp25]
  · rw [inducedWeight_pbtPrimeLabeling_internalLevel (by decide) (by simp) (by simp)]
    simp [Finset.sum_range_succ, hp20, hp21, hp26]
  · rw [inducedWeight_pbtPrimeLabeling_internalLevel (by decide) (by simp) (by simp)]
    simp [Finset.sum_range_succ, hp24, hp25, hp28]
  · rw [inducedWeight_pbtPrimeLabeling_root (by decide)]; norm_num; rw [hp28, hp29]
  · rw [card_perfectBinaryTreeVertex]; decide
  · rw [eq2_edge_count]; decide

/-- For `perfectBinaryTree 12`, the root weight under `pbtPrimeLabeling 12` satisfies
`p_{8188} + p_{8189} < 2 * 8190 * (10 + 3) = 212940 < 267970` via the certified finite
Rosser–Schoenfeld bound, refuting `267970`. -/
theorem pbt_table1_level12_root_ne :
    (perfectBinaryTree 12).inducedWeight (pbtPrimeLabeling 12) .root ≠ 267970 := by
  have hroot : (perfectBinaryTree 12).inducedWeight (pbtPrimeLabeling 12) .root =
      nthPrime 8188 + nthPrime 8189 := by
    rw [inducedWeight_pbtPrimeLabeling_root (by decide)]; norm_num
  have hlt_p : nthPrime 8188 < nthPrime 8189 := nthPrime_strictMono (by decide)
  have hrs := Nat.ExplicitPrimeAbundancy.rosserSchoenfeld_le_20000
    (n := 8190) (by decide) (by decide)
  have hexp : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow10 : (8190 : ℝ) < Real.exp 10 := by
    have h1 : (8190 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
    have h2 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp (by norm_num) (by decide)
    have h3 : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    exact lt_trans h1 (h3 ▸ h2)
  have hlog1 : Real.log 8190 < 10 := by
    calc Real.log 8190 < Real.log (Real.exp 10) := Real.log_lt_log (by norm_num) hpow10
      _ = 10 := Real.log_exp 10
  have hpow3 : (10 : ℝ) < Real.exp 3 := by
    have h1 : (10 : ℝ) < (27 / 10 : ℝ) ^ 3 := by norm_num
    have h2 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ hexp (by norm_num) (by decide)
    have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    exact lt_trans h1 (h3 ▸ h2)
  have hlog_pos : 0 < Real.log 8190 := Real.log_pos (by norm_num)
  have hlog2 : Real.log (Real.log 8190) < 3 := by
    calc Real.log (Real.log 8190) < Real.log (Real.exp 3) :=
        Real.log_lt_log hlog_pos (lt_trans hlog1 hpow3)
      _ = 3 := Real.log_exp 3
  have hreal_bound : ((nthPrime 8189 : ℕ) : ℝ) ≤ 106470 := by
    rw [nthPrime_def]
    have hsub : (8190 - 1 : ℕ) = 8189 := rfl
    rw [← hsub]
    calc ((Nat.nth Nat.Prime (8190 - 1) : ℕ) : ℝ)
        ≤ (8190 : ℝ) * (Real.log 8190 + Real.log (Real.log 8190)) := hrs
      _ ≤ (8190 : ℝ) * (10 + 3) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ = 106470 := by norm_num
  have hnat_bound : nthPrime 8189 ≤ 106470 := by exact_mod_cast hreal_bound
  omega

end LevelsAndTableOne

end Papers.arxiv_2403_17969
