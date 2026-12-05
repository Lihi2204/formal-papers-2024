/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Tian, Sandi Klavžar, "General position
   sets, colinear sets, and Sierpiński product graphs", arXiv:2404.05481,
   https://arxiv.org/abs/2404.05481, DOI: https://doi.org/10.1007/s00026-024-00732-z. Original
   paper copyright (c) 2024 Jing Tian, Sandi Klavžar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Papers.arxiv_2404_05481.SierpinskiGeneralPosition

/-!
# Sierpiński General Position Numbers of Complete Graphs

This module formalizes all results of Section 5 of Jing Tian and Sandi Klavžar, *General position
sets, colinear sets, and Sierpiński product graphs* (`main.tex`,
`arXiv:2404.05481`; *Ann. Combin.* 29 (2025), 837–852), building on the canonical degree-count
invariant `SimpleGraph.degreeCount` ($v_k(G)$) from
`PaperLib.Combinatorics.TopologicalIndex.VertexFunction`. For complete graphs $K_m$ and $K_n$
with $m, n \ge 2$, we establish the exact Sierpiński general position number
$\mathrm{gp}_{\mathrm{S}}(K_m, K_n) = m(n - 1)$, the degree-count and max lower bounds for
$\mathrm{gp}(K_m \otimes_f K_n)$ and $\underline{\mathrm{gp}}_{\mathrm{S}}(K_m, K_n)$, the exact
formula $\underline{\mathrm{gp}}_{\mathrm{S}}(K_m, K_n) = m(n - m + 1)$ for $n \ge 2m - 2$, and the
counterexample $\underline{\mathrm{gp}}_{\mathrm{S}}(K_6, K_9) = 25 > 24 = 6(9 - 6 + 1)$ showing
that the threshold $n \ge 2m - 2$ cannot be omitted in general.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_05481`:

- **Sierpiński general position number of complete graphs**:
  `sierpinskiGpNum_completeGraph`.
- **General bounds for $K_m \otimes_f K_n$**:
  `generalPositionNumber_sierpinskiProduct_top_ge_degreeCount`,
  `lowerSierpinskiGpNum_top_ge_mul_of_le`, `generalPositionNumber_sierpinskiProduct_top_ge_max`,
  `lowerSierpinskiGpNum_top_ge_max_of_ge`.
- **Lower Sierpiński general position number of complete graphs**:
  `lowerSierpinskiGpNum_completeGraph`.
- **Sharpness threshold counterexample $\underline{\mathrm{gp}}_{\mathrm{S}}(K_6, K_9) = 25$**:
  `generalPositionNumber_sierpinskiProduct_top_fin_six_nine_injective`,
  `generalPositionNumber_sierpinskiProduct_top_fin_six_nine_not_injective`,
  `lowerSierpinskiGpNum_top_fin_six_nine`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sec:preliminaries}`, line 88): $v_k(G)$ is modeled via canonical
  `SimpleGraph.degreeCount` (`PaperLib.Combinatorics.TopologicalIndex.VertexFunction`).
- Section 5 (`\label{sec:complete graphs}`, lines 649–1014):
  - Theorem 5.1 (`\label{thm:gps}`, lines 657–670): `sierpinskiGpNum_completeGraph`.
  - Lemma 5.2 (`\label{lem:n-1-vertex}`, lines 675–706):
    `generalPositionNumber_sierpinskiProduct_top_ge_degreeCount`,
    `lowerSierpinskiGpNum_top_ge_mul_of_le`,
    `generalPositionNumber_sierpinskiProduct_top_ge_max`,
    `lowerSierpinskiGpNum_top_ge_max_of_ge`.
  - Theorem 5.3 (`\label{thm:gpsl}`, lines 710–734): `lowerSierpinskiGpNum_completeGraph`.
  - Proposition 5.4 (`\label{prop:K6K9}`, lines 738–1014):
    `generalPositionNumber_sierpinskiProduct_top_fin_six_nine_injective`,
    `generalPositionNumber_sierpinskiProduct_top_fin_six_nine_not_injective`,
    `lowerSierpinskiGpNum_top_fin_six_nine`.

## Formalization Notes

- In `main.tex` (`arXiv:2404.05481`), the upper-bound proof of
  Theorem 5.1 (`\label{thm:gps}`, line 669) assumes that whenever a general position set $S$ of
  $K_m \otimes_{f'} K_n$ contains an entire fiber $V(iK_n)$ and an external vertex
  $(i', x_j) \in S$ ($i \neq i'$), choosing any $q \in [n]$ with $x_q \neq f'(i')$ yields a
  shortest path of length $2$ through $(i, x_q)$, $(i, f'(i'))$, and $(i', x_j)$. Two discrepancies
  arise: first, when $f'(i) \neq x_j$, the path via $(i, f'(i'))$ and $(i', f'(i))$ to $(i', x_j)$
  has length $3$ rather than $2$, and for $n \ge 3$ one must choose $x_q \notin \{f'(i'), x_j\}$
  (rather than merely $x_q \neq f'(i')$) to exclude a length-$2$ shortcut through a third fiber
  $k \notin \{i, i'\}$ satisfying $f'(k) = x_q = x_j$; second, when $n = 2$, a general position
  set of size $m$ can contain a full fiber $V(iK_2)$ together with an external vertex (for
  example, in $K_3 \otimes_{f'} K_2$ with $f'(1) = f'(2) = x_1$, $f'(3) = x_2$, and
  $S = \{(1, x_1), (1, x_2), (2, x_2)\}$), so the $n = 2$ case requires using $|S| \ge m + 1$
  directly via fiber counting. The theorem statement itself holds as stated
  (`sierpinskiGpNum_completeGraph`).
- In `main.tex` (`arXiv:2404.05481`), the proof of Theorem 5.3
  (`\label{thm:gpsl}`, line 725) asserts that $(1, x_j) \in V(1K_n) \cap R$ implies
  $V(jK_n) \cap R = \emptyset$ for all $j \in [m]$ by taking $(1, x_{j'}) \in R$ with $j' \neq j$
  and $j' \in [m]$ and forming the four-vertex shortest path $(1, x_{j'}), (1, x_j), (j, x_1),
  (j, x_p)$. Here $j = 1$ must be excluded (only $j \in [m] \setminus \{1\}$ is excluded and used
  in line 727), $j'$ need only belong to $[n] \setminus \{j\}$ rather than $[m]$, and when $p = 1$
  the shortest path is the length-$2$ path $(1, x_{j'}), (1, x_j), (j, x_1)$ rather than the
  four-vertex sequence repeating $(j, x_1)$. With $j \neq 1$ and $j' \in [n] \setminus \{j\}$, the
  counting argument yields `lowerSierpinskiGpNum_completeGraph` as stated.
-/

@[expose] public section

namespace Papers.arxiv_2404_05481

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Shared Metric and Structure Helpers for `K_m ⊗_f K_n` -/

section CompleteProductHelpers

private lemma connected_top_fin {k : ℕ} (hk : 1 ≤ k) : (⊤ : SimpleGraph (Fin k)).Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact connected_top

private lemma connected_sierpinskiProduct_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Fin m → Fin n) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).Connected :=
  (connected_top_fin hm).sierpinskiProduct (connected_top_fin hn) f

private lemma degree_sierpinskiProduct_top {m n : ℕ} (f : Fin m → Fin n)
    (i : Fin m) (y : Fin n) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).degree (i, y) =
      (n - 1) + ((Finset.univ.erase i).filter fun i' ↦ f i' = y).card := by
  rw [degree_sierpinskiProduct, complete_graph_degree, Fintype.card_fin,
    (neighborFinset_eq_erase_univ _ i).mpr fun j hij ↦ hij]

private lemma degree_sierpinskiProduct_top_eq_iff {m n : ℕ} (f : Fin m → Fin n)
    (i : Fin m) (y : Fin n) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).degree (i, y) =
        n - 1 ↔ ∀ i' : Fin m, i' ≠ i → f i' ≠ y := by
  rw [degree_sierpinskiProduct_top, Nat.add_eq_left, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; simp

private lemma filter_degree_eq_sdiff_image {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    (Finset.univ.filter fun y : Fin n ↦
        ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).degree
          (i, y) = n - 1) =
      Finset.univ \ (Finset.univ.erase i).image f := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_erase, not_exists, not_and]
  simpa [and_comm] using degree_sierpinskiProduct_top_eq_iff f i y

private lemma exists_of_walk_length_le_two_sierpinskiProduct_top {m n : ℕ}
    {f : Fin m → Fin n} {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {y₁ y₂ : Fin n}
    {p : ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).Walk
      (i₁, y₁) (i₂, y₂)} (hlen : p.length ≤ 2) :
    y₁ = f i₂ ∨ y₂ = f i₁ ∨
      ∃ k : Fin m, k ≠ i₁ ∧ k ≠ i₂ ∧ f i₁ = f i₂ ∧ y₁ = f k ∧ y₂ = f k := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ h₁ q =>
    cases q with
    | nil =>
      rw [sierpinskiProduct_adj_of_ne _ _ _ hne] at h₁; exact Or.inl h₁.2.1
    | @cons _ _ _ h₂ r =>
      cases r with
      | nil =>
        rcases z with ⟨k, u⟩
        by_cases hk1 : k = i₁
        · subst hk1; rw [sierpinskiProduct_adj_of_ne _ _ _ hne] at h₂; exact Or.inr (Or.inl h₂.2.2)
        · by_cases hk2 : k = i₂
          · subst hk2; rw [sierpinskiProduct_adj_of_ne _ _ _ hne] at h₁; exact Or.inl h₁.2.1
          · rw [sierpinskiProduct_adj_of_ne _ _ _ (Ne.symm hk1)] at h₁
            rw [sierpinskiProduct_adj_of_ne _ _ _ hk2] at h₂
            exact Or.inr (Or.inr ⟨k, hk1, hk2, h₁.2.2.symm.trans h₂.2.1, h₁.2.1, h₂.2.2⟩)
      | cons _ _ => simp only [Walk.length_cons] at hlen; omega

private def walk_three_sierpinskiProduct_top {m n : ℕ} (f : Fin m → Fin n)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {y₁ y₂ : Fin n} (hy₁ : y₁ ≠ f i₂) (hy₂ : y₂ ≠ f i₁) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).Walk
      (i₁, y₁) (i₂, y₂) :=
  Walk.cons ((sierpinskiProduct_adj_same _ _ f i₁ y₁ (f i₂)).mpr hy₁)
    (Walk.cons ((sierpinskiProduct_adj_connect _ _ f i₁ i₂).mpr hne)
      (Walk.cons ((sierpinskiProduct_adj_same _ _ f i₂ (f i₁) y₂).mpr hy₂.symm) Walk.nil))

private lemma dist_sierpinskiProduct_top_eq_three {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Fin m → Fin n) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {y₁ y₂ : Fin n}
    (hy₁ : y₁ ≠ f i₂) (hy₂ : y₂ ≠ f i₁)
    (hobs : y₁ ≠ y₂ ∨ f i₁ ≠ f i₂ ∨ ∀ k : Fin m, k ≠ i₁ → k ≠ i₂ → y₁ ≠ f k) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).dist
      (i₁, y₁) (i₂, y₂) = 3 := by
  let Z := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f
  have hZ : Z.Connected := connected_sierpinskiProduct_top hm hn f
  refine le_antisymm ?_ ?_
  · have hw := dist_le (walk_three_sierpinskiProduct_top f hne hy₁ hy₂)
    dsimp only [walk_three_sierpinskiProduct_top] at hw
    simpa only [Walk.length_cons, Walk.length_nil] using hw
  · by_contra hlt; rw [not_le] at hlt
    obtain ⟨p, hp⟩ := (hZ (i₁, y₁) (i₂, y₂)).exists_walk_length_eq_dist
    have hle2 : p.length ≤ 2 := by dsimp only [Z] at hp; omega
    rcases exists_of_walk_length_le_two_sierpinskiProduct_top hne hle2 with
      h | h | ⟨k, hk1, hk2, hf, hy1k, hy2k⟩
    · exact hy₁ h
    · exact hy₂ h
    · exact hobs.elim (fun h ↦ h (hy1k.trans hy2k.symm))
        fun h ↦ h.elim (fun h' ↦ h' hf) fun hfk ↦ hfk k hk1 hk2 hy1k

private lemma isGeodesicBetween_sierpinskiProduct_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Fin m → Fin n) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {y₁ y₂ : Fin n}
    (hy₁ : y₁ ≠ f i₂)
    (hobs : y₂ = f i₁ ∨ y₁ ≠ y₂ ∨ f i₁ ≠ f i₂ ∨ ∀ k : Fin m, k ≠ i₁ → k ≠ i₂ → y₁ ≠ f k) :
    IsGeodesicBetween ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f)
      (i₁, y₁) (i₁, f i₂) (i₂, y₂) := by
  let Z := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f
  have hZ : Z.Connected := connected_sierpinskiProduct_top hm hn f
  have hadj₁ : Z.Adj (i₁, y₁) (i₁, f i₂) := (sierpinskiProduct_adj_same _ _ f i₁ y₁ (f i₂)).mpr hy₁
  have hadj_c : Z.Adj (i₁, f i₂) (i₂, f i₁) := (sierpinskiProduct_adj_connect _ _ f i₁ i₂).mpr hne
  have hd₁ : Z.dist (i₁, y₁) (i₁, f i₂) = 1 := dist_eq_one_iff_adj.mpr hadj₁
  rw [isGeodesicBetween_iff_dist]
  refine ⟨fun h ↦ hy₁ (Prod.mk.inj h).2, fun h ↦ hne (Prod.mk.inj h).1,
    fun h ↦ hne (Prod.mk.inj h).1, hZ _ _, hZ _ _, ?_⟩
  rcases eq_or_ne y₂ (f i₁) with rfl | hy₂
  · have hd₂ : Z.dist (i₁, f i₂) (i₂, f i₁) = 1 := dist_eq_one_iff_adj.mpr hadj_c
    have hnot : ¬ Z.Adj (i₁, y₁) (i₂, f i₁) := fun h ↦
      hy₁ ((sierpinskiProduct_adj_of_ne _ _ _ hne _ _).mp h).2.1
    have hd_tot : Z.dist (i₁, y₁) (i₂, f i₁) = 2 := by
      have hgt := (hZ (i₁, y₁) (i₂, f i₁)).one_lt_dist_of_ne_of_not_adj
        (fun h ↦ hne (Prod.mk.inj h).1) hnot
      have hle := dist_le (Walk.cons hadj₁ hadj_c.toWalk)
      simp only [Walk.length_cons, Adj.toWalk, Walk.length_nil] at hle; omega
    dsimp only [Z] at hd₁ hd₂ hd_tot; omega
  · have hobs' : y₁ ≠ y₂ ∨ f i₁ ≠ f i₂ ∨ ∀ k : Fin m, k ≠ i₁ → k ≠ i₂ → y₁ ≠ f k :=
      hobs.resolve_left hy₂
    have hd_tot := dist_sierpinskiProduct_top_eq_three hm hn f hne hy₁ hy₂ hobs'
    have hnot : ¬ Z.Adj (i₁, f i₂) (i₂, y₂) := fun h ↦
      hy₂ ((sierpinskiProduct_adj_of_ne _ _ _ hne _ _).mp h).2.2
    have hadj₂ : Z.Adj (i₂, f i₁) (i₂, y₂) :=
      (sierpinskiProduct_adj_same _ _ f i₂ (f i₁) y₂).mpr hy₂.symm
    have hd₂ : Z.dist (i₁, f i₂) (i₂, y₂) = 2 := by
      have hgt := (hZ (i₁, f i₂) (i₂, y₂)).one_lt_dist_of_ne_of_not_adj
        (fun h ↦ hne (Prod.mk.inj h).1) hnot
      have hle := dist_le (Walk.cons hadj_c hadj₂.toWalk)
      simp only [Walk.length_cons, Adj.toWalk, Walk.length_nil] at hle; omega
    dsimp only [Z] at hd₁ hd₂; omega

private lemma isGeneralPositionSet_of_dist_one_or_three {α : Type*} {G : SimpleGraph α}
    {S : Set α}
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Reachable x y ∧ (G.dist x y = 1 ∨ G.dist x y = 3)) :
    G.IsGeneralPositionSet S := by
  rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
  intro x y z hx hy hz hbet
  obtain ⟨hxy, hyz, hxz, -, -, hd⟩ := isGeodesicBetween_iff_dist.mp hbet
  rcases (hdist x hx y hy hxy).2 with h1 | h1 <;>
    rcases (hdist y hy z hz hyz).2 with h2 | h2 <;>
    rcases (hdist x hx z hz hxz).2 with h3 | h3 <;> omega

private lemma isGeneralPositionSet_sierpinskiProduct_top_of_cross_dist {m n : ℕ}
    {f : Fin m → Fin n} {S : Set (Fin m × Fin n)}
    (hcross : ∀ p ∈ S, ∀ q ∈ S, p.1 ≠ q.1 →
      ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).Reachable p q ∧
        ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).dist p q = 3) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).IsGeneralPositionSet
      S := by
  refine isGeneralPositionSet_of_dist_one_or_three fun p hp q hq hpq ↦ ?_
  by_cases hf : p.1 = q.1
  · have hadj : ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).Adj
        p q := Or.inl ⟨hf, fun h ↦ hpq (Prod.ext hf h)⟩
    exact ⟨hadj.reachable, Or.inl (dist_eq_one_iff_adj.mpr hadj)⟩
  · exact ⟨(hcross p hp q hq hf).1, Or.inr (hcross p hp q hq hf).2⟩

private lemma card_eq_sum_top_fiber {m n : ℕ} (X : Finset (Fin m × Fin n)) :
    X.card = ∑ i : Fin m, (Finset.univ.filter fun y : Fin n ↦ (i, y) ∈ X).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := X) (t := Finset.univ)
    (fun p _ ↦ Finset.mem_univ p.1)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.card_bij (fun p _ ↦ p.2)
    (fun p hp ↦ by
      obtain ⟨hpX, hpi⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, by simpa [← hpi] using hpX⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq)
    (fun y hy ↦ ⟨(i, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩, rfl⟩)

private lemma card_top_fiber_eq_single {m n : ℕ} {X : Finset (Fin m × Fin n)} (i : Fin m)
    (hempty : ∀ i' : Fin m, i' ≠ i → (Finset.univ.filter fun y : Fin n ↦ (i', y) ∈ X) = ∅) :
    X.card = (Finset.univ.filter fun y : Fin n ↦ (i, y) ∈ X).card := by
  rw [card_eq_sum_top_fiber X, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hzero : ∑ i' ∈ Finset.univ.erase i,
      (Finset.univ.filter fun y : Fin n ↦ (i', y) ∈ X).card = 0 :=
    Finset.sum_eq_zero fun i' hi' ↦ by
      rw [hempty i' (Finset.mem_erase.mp hi').1, Finset.card_empty]
  omega

private lemma filter_fiber_empty_of_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f : Fin m → Fin n} (hf : Function.Injective f) {X : Finset (Fin m × Fin n)}
    (hX : ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n))
      f).IsGeneralPositionSet (X : Set (Fin m × Fin n)))
    {i₀ j : Fin m} (hne : j ≠ i₀)
    (hcard : 2 ≤ (Finset.univ.filter fun y : Fin n ↦ (i₀, y) ∈ X).card)
    (hmem : (i₀, f j) ∈ X) :
    Finset.univ.filter (fun y : Fin n ↦ (j, y) ∈ X) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro y _ hy
  have h1lt : 1 < (Finset.univ.filter fun y' : Fin n ↦ (i₀, y') ∈ X).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  have hnot := isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX
  rcases ne_or_eq u (f j) with huf | rfl
  · exact hnot (Finset.mem_filter.mp hu).2 hmem hy
      (isGeodesicBetween_sierpinskiProduct_top (by omega) (by omega) f hne.symm huf
        (Or.inr (Or.inr (Or.inl (hf.ne hne.symm)))))
  · exact hnot (Finset.mem_filter.mp hv).2 hmem hy
      (isGeodesicBetween_sierpinskiProduct_top (by omega) (by omega) f hne.symm huv.symm
        (Or.inr (Or.inr (Or.inl (hf.ne hne.symm)))))

private lemma exists_le_mul_add_of_injective {m n : ℕ} (hm : 2 ≤ m) (hle : m ≤ n)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct
        (⊤ : SimpleGraph (Fin n)) f).generalPositionNumber ≤
        m * (n - m + 1) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m - 1 ∧
        ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct
            (⊤ : SimpleGraph (Fin n)) f).generalPositionNumber ≤
          (m - k) * (n - m + 1 + k) := by
  let Z := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f
  obtain ⟨X, hX, hX_card⟩ := Z.exists_finset_isGeneralPositionSet_card_eq
  let slice : Fin m → Finset (Fin n) := fun i ↦ Finset.univ.filter fun y ↦ (i, y) ∈ X
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun i ↦ (slice i).card) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_cases hle_base : (slice i₀).card ≤ n - m + 1
  · left
    calc Z.generalPositionNumber = X.card := hX_card.symm
      _ = ∑ i : Fin m, (slice i).card := card_eq_sum_top_fiber X
      _ ≤ ∑ _i : Fin m, (n - m + 1) :=
        Finset.sum_le_sum fun i _ ↦ (hi₀_max i (Finset.mem_univ i)).trans hle_base
      _ = m * (n - m + 1) := by simp [Finset.sum_const, smul_eq_mul]
  · right
    rw [not_le] at hle_base
    let k := (slice i₀).card - (n - m + 1)
    have hslice_le_n : (slice i₀).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hk1 : 1 ≤ k := by omega
    have hkm : k ≤ m - 1 := by omega
    have hslice_eq : (slice i₀).card = n - m + 1 + k := by omega
    let E : Finset (Fin m) := (Finset.univ.erase i₀).filter fun j ↦ f j ∈ slice i₀
    let A : Finset (Fin n) := (Finset.univ.erase i₀).image f
    have hA_card : A.card = m - 1 := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]
    have hdiff_le : (slice i₀ \ A).card ≤ n - m + 1 := by
      refine (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)).trans
        ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hA_card]; omega
    have hinter_eq : slice i₀ ∩ A = E.image f := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, A, E]
      refine ⟨fun ⟨hy, j, ⟨hji, _⟩, hjy⟩ ↦ ⟨j, ⟨⟨hji, trivial⟩, hjy.symm ▸ hy⟩, hjy⟩,
        fun ⟨j, ⟨⟨hji, _⟩, hy⟩, hjy⟩ ↦ ⟨hjy ▸ hy, j, ⟨hji, trivial⟩, hjy⟩⟩
    have hE_card : k ≤ E.card := by
      have hpart := Finset.card_inter_add_card_sdiff (slice i₀) A
      rw [hinter_eq, Finset.card_image_of_injective _ hf] at hpart; omega
    have h2le : 2 ≤ (slice i₀).card := by omega
    have hE_zero : ∑ j ∈ E, (slice j).card = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_erase] at hj
      have hemp : slice j = ∅ := filter_fiber_empty_of_injective hm (by omega) hf hX hj.1.1 h2le
        (Finset.mem_filter.mp hj.2).2
      rw [hemp, Finset.card_empty]
    have hsub_card : (Finset.univ \ E).card = m - E.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin]
    refine ⟨k, hk1, hkm, ?_⟩
    calc Z.generalPositionNumber = X.card := hX_card.symm
      _ = ∑ i : Fin m, (slice i).card := card_eq_sum_top_fiber X
      _ = ∑ i ∈ Finset.univ \ E, (slice i).card := by
        rw [← Finset.sum_sdiff (Finset.subset_univ E), hE_zero, add_zero]
      _ ≤ ∑ _i ∈ Finset.univ \ E, (slice i₀).card :=
        Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
      _ = (m - E.card) * (n - m + 1 + k) := by
        simp [Finset.sum_const, smul_eq_mul, hsub_card, hslice_eq]
      _ ≤ (m - k) * (n - m + 1 + k) := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hE_card m)

end CompleteProductHelpers

/-! ### 2. Sierpiński General Position Number of Complete Graphs -/

section CompleteSierpinskiGpNum

private lemma sierpinskiGpNum_completeGraph_upper_fin_two {m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → Fin 2) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct
      (⊤ : SimpleGraph (Fin 2)) f).generalPositionNumber ≤ m := by
  let Z := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin 2)) f
  obtain ⟨X, hX, hX_card⟩ := Z.exists_finset_isGeneralPositionSet_card_eq
  dsimp only [Z] at hX_card; rw [← hX_card]
  by_contra hlt; rw [not_le] at hlt
  let slice : Fin m → Finset (Fin 2) := fun i ↦ Finset.univ.filter fun y ↦ (i, y) ∈ X
  have hex_i : ∃ i : Fin m, 2 ≤ (slice i).card := by
    by_contra! hle1
    have hsum : X.card ≤ ∑ _i : Fin m, 1 := by
      rw [card_eq_sum_top_fiber X]
      exact Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hle1 i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨i, hi_card⟩ := hex_i
  have hi_univ : slice i = Finset.univ := Finset.eq_univ_of_card (slice i)
    (le_antisymm ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)) hi_card)
  have hi_mem : ∀ y : Fin 2, (i, y) ∈ X := fun y ↦ by
    have hy : y ∈ slice i := hi_univ ▸ Finset.mem_univ y
    exact (Finset.mem_filter.mp hy).2
  let c : Fin 2 := f i
  let d : Fin 2 := ⟨1 - c.val, by omega⟩
  have hdc : d ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp only [d] at this; omega
  have hnot := isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX
  by_cases hconst : ∀ b : Fin m, f b = c
  · have hother : ∀ i' : Fin m, i' ≠ i → slice i' = ∅ := fun i' hii' ↦ by
      rw [Finset.filter_eq_empty_iff]; intro y _ hy
      have hgeo := isGeodesicBetween_sierpinskiProduct_top (y₂ := y) (by omega)
        (by decide : 1 ≤ 2) f hii'.symm (by rw [hconst i']; exact hdc)
        (Or.inr (Or.inr (Or.inr fun k _ _ ↦ by rw [hconst k]; exact hdc)))
      exact hnot (hi_mem d) (hi_mem c) hy (by simpa [Z, hconst i'] using hgeo)
    have hsum : X.card = (slice i).card := card_top_fiber_eq_single i hother
    have hicard : (slice i).card = 2 := by rw [hi_univ, Finset.card_univ, Fintype.card_fin]
    omega
  · push Not at hconst
    have hfd : ∀ z : Fin 2, z ≠ c → z = d := fun z hzc ↦ by
      ext; have := z.isLt; have := c.isLt
      have : z.val ≠ c.val := fun h ↦ hzc (Fin.ext h)
      dsimp only [d]; omega
    let A : Finset (Fin m) := Finset.univ.filter fun x ↦ f x = c
    let B : Finset (Fin m) := Finset.univ.filter fun x ↦ f x = d
    obtain ⟨b₀, hb₀⟩ := hconst
    have hb₀_B : b₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hfd (f b₀) hb₀⟩
    have hi_A : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hB_empty : ∀ b ∈ B, slice b = ∅ := fun b hb ↦ by
      have hfb : f b = d := (Finset.mem_filter.mp hb).2
      have hib : i ≠ b := fun h ↦ hdc (hfb.symm.trans (h ▸ rfl))
      rw [Finset.filter_eq_empty_iff]; intro y _ hy
      rcases eq_or_ne y c with hyc | hyc
      · exact hnot (hi_mem c) (hfb ▸ hi_mem d) hy
          (isGeodesicBetween_sierpinskiProduct_top (by omega) (by decide : 1 ≤ 2) f hib
            (hfb ▸ hdc.symm) (Or.inl hyc))
      · exact hnot (hi_mem c) (hfb ▸ hi_mem d) hy
          (isGeodesicBetween_sierpinskiProduct_top (by omega) (by decide : 1 ≤ 2) f hib
            (hfb ▸ hdc.symm) (Or.inr (Or.inl hyc.symm)))
    have hA_le1 : ∀ i' ∈ A.erase i, (slice i').card ≤ 1 := fun i' hi' ↦ by
      rw [Finset.mem_erase, Finset.mem_filter] at hi'
      have hfi' : f i' = c := hi'.2.2
      have hic : (i', c) ∉ X := fun hmem ↦ by
        have hgeo := isGeodesicBetween_sierpinskiProduct_top (by omega) (by decide : 1 ≤ 2) f
          hi'.1.symm (hfi'.symm ▸ hdc) (Or.inl rfl)
        rw [hfi'] at hgeo
        exact hnot (hi_mem d) (hi_mem c) hmem hgeo
      have hsub : slice i' ⊆ {d} := fun y hy ↦ by
        rw [Finset.mem_singleton]; by_contra hyd
        have hyc : y = c := by by_contra hyc'; exact hyd (hfd y hyc')
        exact hic (hyc ▸ (Finset.mem_filter.mp hy).2)
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton d)
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      exact (eq_or_ne (f x) c).imp_right (hfd (f x))
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hxA hxB ↦
      hdc ((Finset.mem_filter.mp hxB).2.symm.trans (Finset.mem_filter.mp hxA).2)
    have hsum_AB : X.card = ∑ x ∈ A, (slice x).card + ∑ x ∈ B, (slice x).card := by
      rw [card_eq_sum_top_fiber X]
      change ∑ x : Fin m, (slice x).card = ∑ x ∈ A, (slice x).card + ∑ x ∈ B, (slice x).card
      rw [← Finset.sum_union hdisj, hunion]
    have hB_zero : ∑ x ∈ B, (slice x).card = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [hB_empty b hb, Finset.card_empty]
    have hA_bound : ∑ x ∈ A, (slice x).card ≤ A.card + 1 := by
      rw [← Finset.add_sum_erase _ _ hi_A]
      have hsum_er : ∑ x ∈ A.erase i, (slice x).card ≤ (A.erase i).card :=
        (Finset.sum_le_sum hA_le1).trans_eq (by simp [Finset.sum_const, smul_eq_mul])
      have hicard : (slice i).card = 2 := by rw [hi_univ, Finset.card_univ, Fintype.card_fin]
      have her : (A.erase i).card + 1 = A.card := Finset.card_erase_add_one hi_A
      omega
    have hcard_AB : A.card + B.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀_B⟩
    omega

private lemma sierpinskiGpNum_completeGraph_upper_ge_three {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (f : Fin m → Fin n) :
    ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct
      (⊤ : SimpleGraph (Fin n)) f).generalPositionNumber ≤ m * (n - 1) := by
  let Z := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f
  obtain ⟨X, hX, hX_card⟩ := Z.exists_finset_isGeneralPositionSet_card_eq
  dsimp only [Z] at hX_card; rw [← hX_card]
  by_contra hlt; rw [not_le] at hlt
  let slice : Fin m → Finset (Fin n) := fun i ↦ Finset.univ.filter fun y ↦ (i, y) ∈ X
  have hex_i : ∃ i : Fin m, n ≤ (slice i).card := by
    by_contra! hle
    have hsum : X.card ≤ ∑ _i : Fin m, (n - 1) := by
      rw [card_eq_sum_top_fiber X]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hni := hle i; dsimp only [slice] at hni; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum; omega
  obtain ⟨i, hi_card⟩ := hex_i
  have hi_univ : slice i = Finset.univ := Finset.eq_univ_of_card (slice i)
    (le_antisymm (Finset.card_le_univ _) ((Fintype.card_fin n).symm ▸ hi_card))
  have hi_mem : ∀ y : Fin n, (i, y) ∈ X := fun y ↦ by
    have hy : y ∈ slice i := hi_univ ▸ Finset.mem_univ y
    exact (Finset.mem_filter.mp hy).2
  have hex_ext : ∃ i' : Fin m, i' ≠ i ∧ (slice i').Nonempty := by
    by_contra! hall
    have hsum : X.card = (slice i).card := card_top_fiber_eq_single i hall
    have hicard : (slice i).card = n := by rw [hi_univ, Finset.card_univ, Fintype.card_fin]
    have h2mul : 2 * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right _ hm
    omega
  obtain ⟨i', hii', xj, hxj⟩ := hex_ext
  have hpair_lt : ({f i', xj} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hle2 : ({f i', xj} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX
    (hi_mem q) (hi_mem (f i')) (Finset.mem_filter.mp hxj).2
    (isGeodesicBetween_sierpinskiProduct_top (by omega) (by omega) f hii'.symm hq.1
      (Or.inr (Or.inl hq.2)))

/-- For `m, n ≥ 2`, the Sierpiński general position number of `K_m` and `K_n` equals
`m * (n - 1)`. -/
theorem sierpinskiGpNum_completeGraph (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    sierpinskiGpNum (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n)) = m * (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    by_cases hn2 : n = 2
    · subst hn2; simpa using sierpinskiGpNum_completeGraph_upper_fin_two hm f
    · exact sierpinskiGpNum_completeGraph_upper_ge_three hm (by omega) f
  · let y₀ : Fin n := ⟨0, by omega⟩
    let f₀ : Fin m → Fin n := fun _ ↦ y₀
    let Z₀ := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f₀
    let X₀ : Finset (Fin m × Fin n) := Finset.univ.filter fun p ↦ p.2 ≠ y₀
    have hX₀_gp : Z₀.IsGeneralPositionSet (X₀ : Set (Fin m × Fin n)) := by
      refine isGeneralPositionSet_sierpinskiProduct_top_of_cross_dist fun p hp q hq hpq ↦ ?_
      have hp' : p.2 ≠ y₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' : q.2 ≠ y₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      refine ⟨connected_sierpinskiProduct_top (by omega) (by omega) f₀ p q, ?_⟩
      exact dist_sierpinskiProduct_top_eq_three (by omega) (by omega) f₀ hpq hp' hq'
        (Or.inr (Or.inr fun _ _ _ ↦ hp'))
    have hX₀_card : X₀.card = m * (n - 1) := by
      rw [card_eq_sum_top_fiber X₀]
      have hslice : ∀ i : Fin m,
          (Finset.univ.filter fun y : Fin n ↦ (i, y) ∈ X₀) = Finset.univ.erase y₀ := by
        intro i; ext y; simp [X₀, and_comm]
      simp only [hslice, Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ,
        Fintype.card_fin, Finset.sum_const, smul_eq_mul]
    calc m * (n - 1) = X₀.card := hX₀_card.symm
      _ ≤ Z₀.generalPositionNumber := hX₀_gp.card_le_generalPositionNumber
      _ ≤ sierpinskiGpNum (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n)) :=
        generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum _ _ f₀

end CompleteSierpinskiGpNum

/-! ### 3. Lower Bounds for `K_m ⊗_f K_n` -/

section LowerBounds

/-- When `m ≤ n` (`m, n ≥ 2`),
`(n - m + 1) * m ≤ Z.degreeCount (n - 1) ≤ Z.generalPositionNumber` for `Z = K_m ⊗_f K_n`. -/
theorem generalPositionNumber_sierpinskiProduct_top_ge_degreeCount {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hle : m ≤ n) (f : Fin m → Fin n) :
    (n - m + 1) * m ≤
        ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).degreeCount
          (n - 1) ∧
      ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f).degreeCount
          (n - 1) ≤
        ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct
          (⊤ : SimpleGraph (Fin n)) f).generalPositionNumber := by
  let Z := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f
  let S : Finset (Fin m × Fin n) := Finset.univ.filter fun p ↦ Z.degree p = n - 1
  have hS_card : S.card = Z.degreeCount (n - 1) := (Z.degreeCount_def (n - 1)).symm
  constructor
  · rw [← hS_card, card_eq_sum_top_fiber S]
    have hslice_ge : ∀ i : Fin m,
        n - m + 1 ≤ (Finset.univ.filter fun y : Fin n ↦ (i, y) ∈ S).card := fun i ↦ by
      have hfeq : (Finset.univ.filter fun y : Fin n ↦ (i, y) ∈ S) =
          Finset.univ \ (Finset.univ.erase i).image f := by
        simpa [S] using filter_degree_eq_sdiff_image f i
      rw [hfeq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      have him_le : ((Finset.univ.erase i).image f).card ≤ m - 1 :=
        Finset.card_image_le.trans (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
      omega
    calc (n - m + 1) * m = ∑ _i : Fin m, (n - m + 1) := by
          simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i : Fin m, (Finset.univ.filter fun y : Fin n ↦ (i, y) ∈ S).card :=
        Finset.sum_le_sum fun i _ ↦ hslice_ge i
  · have hS_gp : Z.IsGeneralPositionSet (S : Set (Fin m × Fin n)) := by
      refine isGeneralPositionSet_sierpinskiProduct_top_of_cross_dist fun p hp q hq hpq ↦ ?_
      have hp_deg := (degree_sierpinskiProduct_top_eq_iff f p.1 p.2).mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq_deg := (degree_sierpinskiProduct_top_eq_iff f q.1 q.2).mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      refine ⟨connected_sierpinskiProduct_top (by omega) (by omega) f p q, ?_⟩
      exact dist_sierpinskiProduct_top_eq_three (by omega) (by omega) f hpq
        (fun h ↦ hp_deg q.1 hpq.symm h.symm) (fun h ↦ hq_deg p.1 hpq h.symm)
        (Or.inr (Or.inr fun k hkp _ hpk ↦ hp_deg k hkp hpk.symm))
    exact hS_card ▸ hS_gp.card_le_generalPositionNumber

/-- Corollary of `generalPositionNumber_sierpinskiProduct_top_ge_degreeCount`: when `2 ≤ m ≤ n`,
`(n - m + 1) * m ≤ lowerSierpinskiGpNum K_m K_n`. -/
theorem lowerSierpinskiGpNum_top_ge_mul_of_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hle : m ≤ n) :
    (n - m + 1) * m ≤
      lowerSierpinskiGpNum (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact le_csInf (Set.range_nonempty _) fun _ ⟨f, hf⟩ ↦
    hf ▸ (generalPositionNumber_sierpinskiProduct_top_ge_degreeCount hm hn hle f).1.trans
      (generalPositionNumber_sierpinskiProduct_top_ge_degreeCount hm hn hle f).2

/-- When `n ≤ m` (`m, n ≥ 2`),
`max (2 * (n - 1)) m ≤ (K_m ⊗_f K_n).generalPositionNumber`. -/
theorem generalPositionNumber_sierpinskiProduct_top_ge_max {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hle : n ≤ m) (f : Fin m → Fin n) :
    max (2 * (n - 1)) m ≤
      ((⊤ : SimpleGraph (Fin m)).sierpinskiProduct
        (⊤ : SimpleGraph (Fin n)) f).generalPositionNumber := by
  let Z := (⊤ : SimpleGraph (Fin m)).sierpinskiProduct (⊤ : SimpleGraph (Fin n)) f
  have hconn : Z.Connected := connected_sierpinskiProduct_top (by omega) (by omega) f
  refine max_le ?_ ?_
  · by_cases hconst : ∀ i₁ i₂ : Fin m, f i₁ = f i₂
    · let i₁ : Fin m := ⟨0, lt_of_lt_of_le (by omega : 0 < n) hle⟩; let i₂ : Fin m := ⟨1, hm⟩
      have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i₁, i₂] at this; omega
      let c : Fin n := f i₁
      let S : Finset (Fin m × Fin n) := ({i₁, i₂} : Finset (Fin m)) ×ˢ Finset.univ.erase c
      have hS_gp : Z.IsGeneralPositionSet (S : Set (Fin m × Fin n)) := by
        refine isGeneralPositionSet_sierpinskiProduct_top_of_cross_dist fun p hp q hq hpq ↦ ?_
        have hpc : p.2 ≠ c :=
          Finset.ne_of_mem_erase (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
        have hqc : q.2 ≠ c :=
          Finset.ne_of_mem_erase (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
        refine ⟨hconn p q, ?_⟩
        exact dist_sierpinskiProduct_top_eq_three (by omega) (by omega) f hpq
          (by rw [hconst q.1 i₁]; exact hpc) (by rw [hconst p.1 i₁]; exact hqc)
          (Or.inr (Or.inr fun k _ _ ↦ by rw [hconst k i₁]; exact hpc))
      have hS_card : S.card = 2 * (n - 1) := by
        rw [Finset.card_product, Finset.card_pair hi₁₂,
          Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
      exact hS_card ▸ hS_gp.card_le_generalPositionNumber
    · push Not at hconst
      obtain ⟨i₁, i₂, hf₁₂⟩ := hconst
      have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hf₁₂ (congrArg f h)
      let S₁ : Finset (Fin m × Fin n) := ({i₁} : Finset (Fin m)) ×ˢ Finset.univ.erase (f i₂)
      let S₂ : Finset (Fin m × Fin n) := ({i₂} : Finset (Fin m)) ×ˢ Finset.univ.erase (f i₁)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hi₁₂
        ((Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1).symm.trans
          (Finset.mem_singleton.mp (Finset.mem_product.mp hp₂).1))
      have hS_gp : Z.IsGeneralPositionSet ((S₁ ∪ S₂ : Finset (Fin m × Fin n)) : Set _) := by
        refine isGeneralPositionSet_sierpinskiProduct_top_of_cross_dist fun p hp q hq hpq ↦ ?_
        rw [Finset.mem_coe, Finset.mem_union] at hp hq
        refine ⟨hconn p q, ?_⟩
        rcases hp with hp₁ | hp₂ <;> rcases hq with hq₁ | hq₂
        · exact (hpq ((Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1).trans
            (Finset.mem_singleton.mp (Finset.mem_product.mp hq₁).1).symm)).elim
        · have hpi := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1
          have hqi := Finset.mem_singleton.mp (Finset.mem_product.mp hq₂).1
          exact dist_sierpinskiProduct_top_eq_three (by omega) (by omega) f hpq
            (hqi ▸ Finset.ne_of_mem_erase (Finset.mem_product.mp hp₁).2)
            (hpi ▸ Finset.ne_of_mem_erase (Finset.mem_product.mp hq₂).2)
            (Or.inr (Or.inl (hpi ▸ hqi ▸ hf₁₂)))
        · have hpi := Finset.mem_singleton.mp (Finset.mem_product.mp hp₂).1
          have hqi := Finset.mem_singleton.mp (Finset.mem_product.mp hq₁).1
          exact dist_sierpinskiProduct_top_eq_three (by omega) (by omega) f hpq
            (hqi ▸ Finset.ne_of_mem_erase (Finset.mem_product.mp hp₂).2)
            (hpi ▸ Finset.ne_of_mem_erase (Finset.mem_product.mp hq₁).2)
            (Or.inr (Or.inl (hpi ▸ hqi ▸ hf₁₂.symm)))
        · exact (hpq ((Finset.mem_singleton.mp (Finset.mem_product.mp hp₂).1).trans
            (Finset.mem_singleton.mp (Finset.mem_product.mp hq₂).1).symm)).elim
      have hS_card : (S₁ ∪ S₂).card = 2 * (n - 1) := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
          Finset.card_singleton, Finset.card_singleton,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      exact hS_card ▸ hS_gp.card_le_generalPositionNumber
  · let S : Finset (Fin m × Fin n) := Finset.univ.image fun j : Fin m ↦ (j, f j)
    have hS_gp : Z.IsGeneralPositionSet (S : Set (Fin m × Fin n)) := by
      refine isGeneralPositionSet_of_dist_one_or_three fun p hp q hq hpq ↦ ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      have hjj' : j ≠ j' := fun h ↦ hpq (congrArg (fun k ↦ (k, f k)) h)
      refine ⟨hconn _ _, ?_⟩
      by_cases hfeq : f j = f j'
      · exact Or.inl (dist_eq_one_iff_adj.mpr
          ((sierpinskiProduct_adj_of_ne _ _ _ hjj' _ _).mpr ⟨hjj', hfeq, hfeq.symm⟩))
      · exact Or.inr (dist_sierpinskiProduct_top_eq_three (by omega) (by omega) f hjj' hfeq
          (Ne.symm hfeq) (Or.inr (Or.inl hfeq)))
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hle_gp : S.card ≤ Z.generalPositionNumber := hS_gp.card_le_generalPositionNumber
    rwa [hS_card] at hle_gp

/-- Corollary of `generalPositionNumber_sierpinskiProduct_top_ge_max`: when `2 ≤ n ≤ m`,
`max (2 * (n - 1)) m ≤ lowerSierpinskiGpNum K_m K_n`. -/
theorem lowerSierpinskiGpNum_top_ge_max_of_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hle : n ≤ m) :
    max (2 * (n - 1)) m ≤
      lowerSierpinskiGpNum (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact le_csInf (Set.range_nonempty _) fun _ ⟨f, hf⟩ ↦
    hf ▸ generalPositionNumber_sierpinskiProduct_top_ge_max hm hn hle f

end LowerBounds

/-! ### 4. Lower Sierpiński General Position Number of Complete Graphs -/

section CompleteLowerSierpinskiGpNum

/-- For `m ≥ 2` and `n ≥ 2 * m - 2`,
`lowerSierpinskiGpNum K_m K_n = m * (n - m + 1)`. -/
theorem lowerSierpinskiGpNum_completeGraph (m n : ℕ) (hm : 2 ≤ m) (hn : 2 * m - 2 ≤ n) :
    lowerSierpinskiGpNum (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n)) =
      m * (n - m + 1) := by
  have hle : m ≤ n := by omega
  refine le_antisymm ?_ ?_
  · let f₀ : Fin m → Fin n := fun i ↦ ⟨i.val, by omega⟩
    have hf₀ : Function.Injective f₀ := fun a b h ↦
      Fin.ext (by simpa [f₀] using congrArg Fin.val h)
    refine (lowerSierpinskiGpNum_le_generalPositionNumber_sierpinskiProduct _ _ f₀).trans ?_
    rcases exists_le_mul_add_of_injective hm hle hf₀ with hbase | ⟨k, hk1, hkm, hbound⟩
    · exact hbase
    · refine hbound.trans ?_
      calc (m - k) * (n - m + 1 + k)
          = (m - k) * (n - m + 1) + (m - k) * k := Nat.mul_add _ _ _
        _ ≤ (m - k) * (n - m + 1) + (n - m + 1) * k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) _
        _ = (m - k + k) * (n - m + 1) := by rw [Nat.mul_comm (n - m + 1) k, ← Nat.add_mul]
        _ = m * (n - m + 1) := by rw [Nat.sub_add_cancel (by omega)]
  · rw [Nat.mul_comm]; exact lowerSierpinskiGpNum_top_ge_mul_of_le hm (by omega) hle

end CompleteLowerSierpinskiGpNum

/-! ### 5. Sharpness Counterexample for `K_6` and `K_9` -/

section CounterexampleK6K9

private lemma generalPositionNumber_sierpinskiProduct_top_fin_six_nine_castAdd :
    ((⊤ : SimpleGraph (Fin 6)).sierpinskiProduct (⊤ : SimpleGraph (Fin 9))
      (Fin.castAdd 3)).generalPositionNumber = 25 := by
  let f₀ : Fin 6 → Fin 9 := Fin.castAdd 3
  have hf₀ : Function.Injective f₀ := Fin.castAdd_injective 6 3
  let Z₀ := (⊤ : SimpleGraph (Fin 6)).sierpinskiProduct (⊤ : SimpleGraph (Fin 9)) f₀
  refine le_antisymm ?_ ?_
  · rcases exists_le_mul_add_of_injective (by decide : 2 ≤ 6) (by decide : 6 ≤ 9) hf₀ with
      hbase | ⟨k, hk1, hkm, hbound⟩
    · exact hbase.trans (by decide)
    · refine hbound.trans ?_
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> decide
  · let B : Finset (Fin 6 × Fin 9) :=
      Finset.univ.filter fun p ↦ p.1.val < 5 ∧ (p.2.val = p.1.val ∨ 5 ≤ p.2.val)
    have hB_card : B.card = 25 := by decide
    have hB_gp : Z₀.IsGeneralPositionSet (B : Set (Fin 6 × Fin 9)) := by
      refine isGeneralPositionSet_sierpinskiProduct_top_of_cross_dist fun p hp q hq hpq ↦ ?_
      have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      refine ⟨connected_sierpinskiProduct_top (by decide) (by decide) f₀ p q, ?_⟩
      have hpq_val : p.1.val ≠ q.1.val := fun h ↦ hpq (Fin.ext h)
      have hpf : p.2 ≠ f₀ q.1 := fun h ↦ by have hv : p.2.val = q.1.val := congrArg Fin.val h; omega
      have hqf : q.2 ≠ f₀ p.1 := fun h ↦ by have hv : q.2.val = p.1.val := congrArg Fin.val h; omega
      exact dist_sierpinskiProduct_top_eq_three (by decide) (by decide) f₀ hpq hpf hqf
        (Or.inr (Or.inl (hf₀.ne hpq)))
    exact hB_card ▸ hB_gp.card_le_generalPositionNumber

/-- For every injective linking map `f : Fin 6 → Fin 9`,
`(K_6 ⊗_f K_9).generalPositionNumber = 25`. -/
theorem generalPositionNumber_sierpinskiProduct_top_fin_six_nine_injective {f : Fin 6 → Fin 9}
    (hf : Function.Injective f) :
    ((⊤ : SimpleGraph (Fin 6)).sierpinskiProduct
      (⊤ : SimpleGraph (Fin 9)) f).generalPositionNumber = 25 := by
  have hcard_compl : Fintype.card ↑(Set.range f)ᶜ = 3 := by
    have hsum := Fintype.card_subtype_compl (fun y : Fin 9 ↦ y ∈ Set.range f)
    have hrg : Fintype.card {y : Fin 9 // y ∈ Set.range f} = 6 := by
      rw [← Fintype.card_congr (Equiv.ofInjective f hf), Fintype.card_fin]
    rw [Fintype.card_fin] at hsum
    change Fintype.card {y : Fin 9 // ¬ y ∈ Set.range f} = 3; omega
  let eSum : Fin 9 ≃ Fin 6 ⊕ Fin 3 :=
    (Equiv.Set.sumCompl (Set.range f)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective f hf).symm (Fintype.equivFinOfCardEq hcard_compl))
  let eFSE : Fin 6 ⊕ Fin 3 ≃ Fin 9 := @finSumFinEquiv 6 3
  let eH : Fin 9 ≃ Fin 9 := eSum.trans eFSE
  have heH : ∀ v : Fin 6,
      Fin.castAdd 3 ((Iso.refl : (⊤ : SimpleGraph (Fin 6)) ≃g _) v) =
        (Iso.completeGraph eH) (f v) := fun i ↦ by
    have hmem : f i ∈ Set.range f := ⟨i, rfl⟩
    have hsc := Equiv.Set.sumCompl_symm_apply_of_mem hmem
    have heSum_i : eSum (f i) = Sum.inl i := by simp [eSum, hsc]
    change Fin.castAdd 3 i = eFSE (eSum (f i)); rw [heSum_i]; rfl
  have eProd := Iso.sierpinskiProduct (Iso.refl : (⊤ : SimpleGraph (Fin 6)) ≃g _)
    (Iso.completeGraph eH) f (Fin.castAdd 3) heH
  exact eProd.generalPositionNumber_eq.trans
    generalPositionNumber_sierpinskiProduct_top_fin_six_nine_castAdd

/-- For every non-injective linking map `f : Fin 6 → Fin 9`,
`28 ≤ (K_6 ⊗_f K_9).generalPositionNumber`. -/
theorem generalPositionNumber_sierpinskiProduct_top_fin_six_nine_not_injective {f : Fin 6 → Fin 9}
    (hf : ¬ Function.Injective f) :
    28 ≤ ((⊤ : SimpleGraph (Fin 6)).sierpinskiProduct
      (⊤ : SimpleGraph (Fin 9)) f).generalPositionNumber := by
  let Z := (⊤ : SimpleGraph (Fin 6)).sierpinskiProduct (⊤ : SimpleGraph (Fin 9)) f
  refine le_trans ?_
    (generalPositionNumber_sierpinskiProduct_top_ge_degreeCount
      (by decide) (by decide) (by decide) f).2
  have hex : ∃ i₁ i₂ : Fin 6, i₁ ≠ i₂ ∧ f i₁ = f i₂ := by
    by_contra! hall
    exact hf fun a b hab ↦ by_contra fun hne ↦ hall a b hne hab
  obtain ⟨i₁, i₂, hi₁₂, hf₁₂⟩ := hex
  let S : Finset (Fin 6 × Fin 9) := Finset.univ.filter fun p ↦ Z.degree p = 8
  have hS_card : S.card = Z.degreeCount 8 := (Z.degreeCount_def 8).symm
  let slice : Fin 6 → Finset (Fin 9) := fun i ↦ Finset.univ.filter fun y ↦ (i, y) ∈ S
  have hslice_eq : ∀ i : Fin 6, slice i = Finset.univ \ (Finset.univ.erase i).image f := fun i ↦ by
    simpa [slice, S] using filter_degree_eq_sdiff_image f i
  have hslice_ge4 : ∀ i : Fin 6, 4 ≤ (slice i).card := fun i ↦ by
    rw [hslice_eq i, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have him : ((Finset.univ.erase i).image f).card ≤ 5 :=
      Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
    omega
  let T : Finset (Fin 6) := Finset.univ \ {i₁, i₂}
  have hslice_ge5 : ∀ i ∈ T, 5 ≤ (slice i).card := fun i hi ↦ by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have him_eq : (Finset.univ.erase i).image f = ((Finset.univ.erase i).erase i₂).image f := by
      ext y; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨j, hji, hy⟩ ↦ ?_, fun ⟨j, ⟨_, hji⟩, hy⟩ ↦ ⟨j, hji, hy⟩⟩
      by_cases hji2 : j = i₂
      · exact ⟨i₁, ⟨hi₁₂, Ne.symm hi.2.1⟩, hf₁₂.trans (hji2 ▸ hy)⟩
      · exact ⟨j, ⟨hji2, hji⟩, hy⟩
    rw [hslice_eq i, him_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have him : (((Finset.univ.erase i).erase i₂).image f).card ≤ 4 :=
      Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hi.2.2, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
    omega
  have hT_card : T.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hi₁₂]
  have hsplit : ∑ i : Fin 6, (slice i).card =
      ∑ i ∈ ({i₁, i₂} : Finset (Fin 6)), (slice i).card + ∑ i ∈ T, (slice i).card := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ({i₁, i₂} : Finset (Fin 6))), add_comm]
  have hpair_ge : 8 ≤ ∑ i ∈ ({i₁, i₂} : Finset (Fin 6)), (slice i).card := by
    rw [Finset.sum_pair hi₁₂]
    have h1 := hslice_ge4 i₁; have h2 := hslice_ge4 i₂; omega
  have hT_ge : 20 ≤ ∑ i ∈ T, (slice i).card :=
    (by simp [Finset.sum_const, hT_card] : 20 = ∑ _i ∈ T, 5).trans_le (Finset.sum_le_sum hslice_ge5)
  rw [← hS_card, card_eq_sum_top_fiber S, hsplit]; omega

/-- The lower Sierpiński general position number of `K_6` and `K_9` equals `25`, showing that the
assumption `2 * m - 2 ≤ n` cannot be dropped in `lowerSierpinskiGpNum_completeGraph`. -/
theorem lowerSierpinskiGpNum_top_fin_six_nine :
    lowerSierpinskiGpNum (⊤ : SimpleGraph (Fin 6)) (⊤ : SimpleGraph (Fin 9)) = 25 := by
  refine le_antisymm ?_ ?_
  · exact (lowerSierpinskiGpNum_le_generalPositionNumber_sierpinskiProduct _ _
      (Fin.castAdd 3)).trans_eq
      (generalPositionNumber_sierpinskiProduct_top_fin_six_nine_injective
        (Fin.castAdd_injective 6 3))
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨f, hf⟩ ↦ ?_
    subst hf; dsimp only
    by_cases hfinj : Function.Injective f
    · rw [generalPositionNumber_sierpinskiProduct_top_fin_six_nine_injective hfinj]
    · exact (by decide : 25 ≤ 28).trans
        (generalPositionNumber_sierpinskiProduct_top_fin_six_nine_not_injective hfinj)

end CounterexampleK6K9

end Papers.arxiv_2404_05481
