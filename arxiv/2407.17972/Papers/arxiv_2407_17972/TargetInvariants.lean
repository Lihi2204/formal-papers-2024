/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_17972.TargetSubgraphs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Degree Invariants, Bridges, Surface Disjointness, and Non-Isomorphism of Target Graphs

Establishes degree formulas, degree-one bridge witnesses, degree parity, surface disjointness
among Enami's and the strong-embedding target families, and pairwise non-isomorphism of target
graphs (`arXiv:2407.17972`).

## Main declarations

* `Papers.«arxiv-2407.17972».kleinSporadic`.
* `Papers.«arxiv-2407.17972».exists_isBridge_of_degree_eq_one`,
  `Papers.«arxiv-2407.17972».exists_isBridge_kleinA1`,
  `Papers.«arxiv-2407.17972».exists_isBridge_kleinA2`,
  `Papers.«arxiv-2407.17972».exists_isBridge_kleinA4`.
* `Papers.«arxiv-2407.17972».completeTripartiteGraph_degree_inl`,
  `Papers.«arxiv-2407.17972».completeTripartiteGraph_degree_inr_inl`,
  `Papers.«arxiv-2407.17972».completeTripartiteGraph_degree_inr_inr`.
* `Papers.«arxiv-2407.17972».Subgraph.IsEnamiTorus.not_isEnamiProjective`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiTorus.not_isEnamiKleinBottle`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiProjective.not_isEnamiKleinBottle`,
  `Papers.«arxiv-2407.17972».Subgraph.IsStrongTorus.not_isStrongProjective`,
  `Papers.«arxiv-2407.17972».Subgraph.IsStrongTorus.not_isStrongKleinBottle`,
  `Papers.«arxiv-2407.17972».Subgraph.IsStrongProjective.not_isStrongKleinBottle`.
* `Papers.«arxiv-2407.17972».kleinSporadic_pairwise_nonIso`,
  `Papers.«arxiv-2407.17972».isEmpty_iso_kleinSporadic_completeBipartiteGraph`,
  `Papers.«arxiv-2407.17972».isEmpty_iso_kleinSporadic_completeTripartiteGraph`.

## Source correspondence

* `Strong_Graph_Embeddings.tex`: `\label{theorem:main}`,
  `\label{theorem:enami}`, `\label{cor:bridge}`, `\label{lemma:notStrong}`, Section 3.4.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17972

open SimpleGraph

/-- Decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjInv (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-! ### 1. Degree-One and Bridge Properties of $K_2$, $K_{2,1}$, $A_1$, $A_2$, $A_4$ -/

theorem exists_degree_one_completeGraph_fin2 :
    ∃ v : Fin 2, (completeGraph (Fin 2)).degree v = 1 := ⟨0, by decide⟩

theorem exists_degree_one_completeBipartiteGraph_two_one :
    ∃ v : Fin 2 ⊕ Fin 1, ((completeBipartiteGraph (Fin 2) (Fin 1)).neighborSet v).ncard = 1 := by
  refine ⟨.inl 0, ?_⟩
  have h : (completeBipartiteGraph (Fin 2) (Fin 1)).neighborSet (.inl 0) = {.inr 0} := by
    ext x; rcases x with _ | b <;> [simp; (fin_cases b; simp)]
  rw [h, Set.ncard_singleton]

theorem exists_degree_one_kleinA1 : ∃ v : Fin 4, kleinA1.degree v = 1 := ⟨0, by decide⟩
theorem exists_degree_one_kleinA2 : ∃ v : Fin 6, kleinA2.degree v = 1 := ⟨0, by decide⟩
theorem exists_degree_one_kleinA4 : ∃ v : Fin 5, kleinA4.degree v = 1 := ⟨4, by decide⟩

/-- Every vertex of degree `1` in a finite simple graph is incident to a bridge. -/
theorem exists_isBridge_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 1) :
    ∃ e ∈ G.edgeSet, G.IsBridge e := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv
  have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp (hw ▸ Finset.mem_singleton_self w)
  refine ⟨s(v, w), hadj, ?_⟩; rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
  cases p with
  | nil => exact hadj.ne rfl
  | @cons _ u _ hvu _ =>
    rw [deleteEdges_adj] at hvu
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu.1
    rw [hw, Finset.mem_singleton] at hu_mem; subst hu_mem; exact hvu.2 rfl

theorem exists_isBridge_kleinA1 : ∃ e ∈ kleinA1.edgeSet, kleinA1.IsBridge e :=
  exists_isBridge_of_degree_eq_one (v := 0) (by decide)
theorem exists_isBridge_kleinA2 : ∃ e ∈ kleinA2.edgeSet, kleinA2.IsBridge e :=
  exists_isBridge_of_degree_eq_one (v := 0) (by decide)
theorem exists_isBridge_kleinA4 : ∃ e ∈ kleinA4.edgeSet, kleinA4.IsBridge e :=
  exists_isBridge_of_degree_eq_one (v := 4) (by decide)

/-! ### 2. Degrees and Degree Parity of Target Graphs -/

private lemma card_neighborSet_eq_of_bij {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {f : W → V}
    (hf : Function.Injective f) (hmem : ∀ w, G.Adj v (f w))
    (hsurj : ∀ u, G.Adj v u → ∃ w, f w = u) : G.degree v = Fintype.card W := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_of_bijective (α := W) (β := G.neighborSet v) (f := fun w ↦ ⟨f w, hmem w⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦ ?_⟩).symm
  obtain ⟨w, rfl⟩ := hsurj u hu; exact ⟨w, rfl⟩

/-- Every vertex in part `1` of `completeTripartiteGraph n₁ n₂ n₃` has degree `n₂ + n₃`. -/
@[simp] theorem completeTripartiteGraph_degree_inl {n₁ n₂ n₃ : ℕ} (a : Fin n₁) :
    (completeTripartiteGraph n₁ n₂ n₃).degree (.inl a) = n₂ + n₃ := by
  simpa using card_neighborSet_eq_of_bij (G := completeTripartiteGraph n₁ n₂ n₃) (v := .inl a)
    (f := Sum.inr) Sum.inr_injective (fun _ ↦ by simp)
    (fun | .inr b, _ => ⟨b, rfl⟩ | .inl _, hu => False.elim (by simp at hu))

/-- Every vertex in part `2` of `completeTripartiteGraph n₁ n₂ n₃` has degree `n₁ + n₃`. -/
@[simp] theorem completeTripartiteGraph_degree_inr_inl {n₁ n₂ n₃ : ℕ} (b : Fin n₂) :
    (completeTripartiteGraph n₁ n₂ n₃).degree (.inr (.inl b)) = n₁ + n₃ := by
  have hinj : Function.Injective (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) :
      Fin n₁ ⊕ Fin n₃ → Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃) :=
    fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl
  have hmem : ∀ w : Fin n₁ ⊕ Fin n₃, (completeTripartiteGraph n₁ n₂ n₃).Adj
      (.inr (.inl b)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) w) := by
    intro w; rcases w with _ | _ <;> simp
  have hsurj : ∀ u, (completeTripartiteGraph n₁ n₂ n₃).Adj (.inr (.inl b)) u →
      ∃ w : Fin n₁ ⊕ Fin n₃, Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) w = u := by
    rintro (a | b' | c) hu
    · exact ⟨.inl a, rfl⟩
    · exact False.elim (completeTripartiteGraph_adj_inr_inl_inr_inl b b' hu)
    · exact ⟨.inr c, rfl⟩
  simpa using card_neighborSet_eq_of_bij (G := completeTripartiteGraph n₁ n₂ n₃)
    (v := .inr (.inl b)) hinj hmem hsurj

/-- Every vertex in part `3` of `completeTripartiteGraph n₁ n₂ n₃` has degree `n₁ + n₂`. -/
@[simp] theorem completeTripartiteGraph_degree_inr_inr {n₁ n₂ n₃ : ℕ} (c : Fin n₃) :
    (completeTripartiteGraph n₁ n₂ n₃).degree (.inr (.inr c)) = n₁ + n₂ := by
  have hinj : Function.Injective (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) :
      Fin n₁ ⊕ Fin n₂ → Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃) :=
    fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl
  have hmem : ∀ w : Fin n₁ ⊕ Fin n₂, (completeTripartiteGraph n₁ n₂ n₃).Adj
      (.inr (.inr c)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) w) := by
    intro w; rcases w with _ | _ <;> simp
  have hsurj : ∀ u, (completeTripartiteGraph n₁ n₂ n₃).Adj (.inr (.inr c)) u →
      ∃ w : Fin n₁ ⊕ Fin n₂, Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) w = u := by
    rintro (a | b | c') hu
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr b, rfl⟩
    · exact False.elim (completeTripartiteGraph_adj_inr_inr_inr_inr c c' hu)
  simpa using card_neighborSet_eq_of_bij (G := completeTripartiteGraph n₁ n₂ n₃)
    (v := .inr (.inr c)) hinj hmem hsurj

/-- Every vertex of $K_{2,2,2}$ has even degree (`4`). -/
theorem completeTripartiteGraph_222_even_degree (v : Fin 2 ⊕ Fin 2 ⊕ Fin 2) :
    Even ((completeTripartiteGraph 2 2 2).degree v) := by
  rcases v with _ | _ | _ <;> exact ⟨2, by simp⟩
/-- Every vertex of $K_{2, 2m}$ has even degree. -/
theorem completeBipartiteGraph_two_even_even_degree (m : ℕ) (v : Fin 2 ⊕ Fin (2 * m)) :
    Even ((completeBipartiteGraph (Fin 2) (Fin (2 * m))).degree v) := by
  rcases v with _ | _ <;> simp
/-- Every vertex of $K_{1, 1, 2m-1}$ (`1 ≤ m`) has even degree. -/
theorem completeTripartiteGraph_11_odd_even_degree {m : ℕ} (hm : 1 ≤ m)
    (v : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m - 1)) :
    Even ((completeTripartiteGraph 1 1 (2 * m - 1)).degree v) := by
  rcases v with _ | _ | _
  · simp [show 1 + (2 * m - 1) = 2 * m by omega]
  · simp [show 1 + (2 * m - 1) = 2 * m by omega]
  · simp
/-- $K_2$ has an odd-degree vertex. -/
theorem completeGraph_fin2_exists_odd_degree :
    ∃ v : Fin 2, Odd ((completeGraph (Fin 2)).degree v) := ⟨0, ⟨0, by decide⟩⟩
/-- $K_4$ has an odd-degree vertex. -/
theorem completeGraph_fin4_exists_odd_degree :
    ∃ v : Fin 4, Odd ((completeGraph (Fin 4)).degree v) := ⟨0, ⟨1, by decide⟩⟩
/-- $K_{2, 2m-1}$ (`1 ≤ m`) has an odd-degree vertex. -/
theorem completeBipartiteGraph_two_odd_exists_odd_degree {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : Fin 2 ⊕ Fin (2 * m - 1),
      Odd ((completeBipartiteGraph (Fin 2) (Fin (2 * m - 1))).degree v) :=
  ⟨.inl 0, m - 1, by simp; omega⟩
/-- $K_{1, 1, 2m}$ has an odd-degree vertex. -/
theorem completeTripartiteGraph_11_even_exists_odd_degree (m : ℕ) :
    ∃ v : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m),
      Odd ((completeTripartiteGraph 1 1 (2 * m)).degree v) :=
  ⟨.inl 0, m, by simp; omega⟩
/-- Graph `kleinA1` has an odd-degree vertex. -/
theorem kleinA1_exists_odd_degree : ∃ v : Fin 4, Odd (kleinA1.degree v) := ⟨0, ⟨0, by decide⟩⟩
/-- Graph `kleinA2` has an odd-degree vertex. -/
theorem kleinA2_exists_odd_degree : ∃ v : Fin 6, Odd (kleinA2.degree v) := ⟨0, ⟨0, by decide⟩⟩
/-- Graph `kleinA3` has an odd-degree vertex. -/
theorem kleinA3_exists_odd_degree : ∃ v : Fin 8, Odd (kleinA3.degree v) := ⟨0, ⟨1, by decide⟩⟩
/-- Graph `kleinA4` has an odd-degree vertex. -/
theorem kleinA4_exists_odd_degree : ∃ v : Fin 5, Odd (kleinA4.degree v) := ⟨4, ⟨0, by decide⟩⟩
/-- Graph `kleinA5` has an odd-degree vertex. -/
theorem kleinA5_exists_odd_degree : ∃ v : Fin 7, Odd (kleinA5.degree v) := ⟨0, ⟨1, by decide⟩⟩
/-- Graph `kleinA6` has an odd-degree vertex. -/
theorem kleinA6_exists_odd_degree : ∃ v : Fin 6, Odd (kleinA6.degree v) := ⟨0, ⟨1, by decide⟩⟩

/-! ### 3. Surface Disjointness and Pairwise Non-Isomorphism -/

/-- Indexed family packaging Enami's six sporadic Klein-bottle graphs `kleinA1`–`kleinA6`. -/
def kleinSporadic : Fin 6 → Σ n, SimpleGraph (Fin n)
  | 0 => ⟨4, kleinA1⟩ | 1 => ⟨6, kleinA2⟩ | 2 => ⟨8, kleinA3⟩
  | 3 => ⟨5, kleinA4⟩ | 4 => ⟨7, kleinA5⟩ | 5 => ⟨6, kleinA6⟩

/-- Decidable adjacency on `(kleinSporadic i).2`. -/
instance instDecidableRelKleinSporadicAdj (i : Fin 6) : DecidableRel (kleinSporadic i).2.Adj :=
  match i with
  | 0 => inferInstanceAs (DecidableRel kleinA1.Adj)
  | 1 => inferInstanceAs (DecidableRel kleinA2.Adj)
  | 2 => inferInstanceAs (DecidableRel kleinA3.Adj)
  | 3 => inferInstanceAs (DecidableRel kleinA4.Adj)
  | 4 => inferInstanceAs (DecidableRel kleinA5.Adj)
  | 5 => inferInstanceAs (DecidableRel kleinA6.Adj)

private lemma isEmpty_iso_of_even_of_exists_odd
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hEven : ∀ v, Even (G.degree v)) (hOdd : ∃ w, Odd (H.degree w)) : IsEmpty (G ≃g H) := by
  refine ⟨fun e ↦ ?_⟩; obtain ⟨w, hw⟩ := hOdd
  exact (Nat.not_odd_iff_even.mpr (by rw [← e.apply_symm_apply w, e.degree_eq]; exact hEven _)) hw

private lemma isEmpty_iso_of_invariants
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Fintype.card V ≠ Fintype.card W ∨ G.minDegree ≠ H.minDegree) : IsEmpty (G ≃g H) :=
  ⟨fun e ↦ h.elim (fun hc ↦ hc e.card_eq) (fun hm ↦ hm e.minDegree_eq)⟩

private lemma completeBipartiteGraph_two_minDegree {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).minDegree = min 2 n := by
  refine le_antisymm (le_min
    (by simpa using (completeBipartiteGraph (Fin 2) (Fin n)).minDegree_le_degree (.inr ⟨0, hn⟩))
    (by simpa using (completeBipartiteGraph (Fin 2) (Fin n)).minDegree_le_degree (.inl 0)))
    ((completeBipartiteGraph (Fin 2) (Fin n)).le_minDegree_of_forall_le_degree _
      fun v ↦ by rcases v with _ | _ <;> simp)

private lemma completeTripartiteGraph_11_minDegree {n : ℕ} (hn : 1 ≤ n) :
    (completeTripartiteGraph 1 1 n).minDegree = 2 := by
  refine le_antisymm
    (by simpa using (completeTripartiteGraph 1 1 n).minDegree_le_degree (.inr (.inr ⟨0, hn⟩)))
    ((completeTripartiteGraph 1 1 n).le_minDegree_of_forall_le_degree _ fun v ↦ ?_)
  rcases v with _ | _ | _
  · simp; omega
  · simp; omega
  · simp

private lemma completeTripartiteGraph_222_minDegree :
    (completeTripartiteGraph 2 2 2).minDegree = 4 :=
  le_antisymm (by simpa using (completeTripartiteGraph 2 2 2).minDegree_le_degree (.inl 0))
    ((completeTripartiteGraph 2 2 2).le_minDegree_of_forall_le_degree _
      fun v ↦ by rcases v with _ | _ | _ <;> simp)

private lemma kleinSporadic_minDegree (i : Fin 6) :
    (kleinSporadic i).2.minDegree = if i ∈ ({0, 1, 3} : Finset (Fin 6)) then 1 else 3 := by
  fin_cases i <;> decide

private lemma even_degree_of_isEnamiTorus {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (ht : Subgraph.IsEnamiTorus H) : ∃ (U : Type) (_ : Fintype U) (T : SimpleGraph U)
      (_ : DecidableRel T.Adj), Nonempty (H.coe ≃g T) ∧ ∀ u, Even (T.degree u) := by
  rw [Subgraph.isEnamiTorus_iff] at ht; rcases ht with h | ⟨m, _, h⟩ | ⟨m, hm, h⟩
  · exact ⟨_, _, _, _, h, completeTripartiteGraph_222_even_degree⟩
  · exact ⟨_, _, _, _, h, completeBipartiteGraph_two_even_even_degree m⟩
  · exact ⟨_, _, _, _, h, completeTripartiteGraph_11_odd_even_degree hm⟩

private lemma klein_invariants_of_isEnamiKleinBottle {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hk : Subgraph.IsEnamiKleinBottle H) : ∃ (W : Type) (_ : Fintype W)
      (K : SimpleGraph W) (_ : DecidableRel K.Adj), Nonempty (H.coe ≃g K) ∧
      (∃ w, Odd (K.degree w)) ∧ Fintype.card W ≠ 2 ∧ (Fintype.card W = 4 → K.minDegree ≠ 3) := by
  rw [Subgraph.isEnamiKleinBottle_iff] at hk
  rcases hk with ⟨m, hm, h⟩ | ⟨m, _, h⟩ | h1 | h2 | h3 | h4 | h5 | h6
  · exact ⟨_, _, _, _, h, completeBipartiteGraph_two_odd_exists_odd_degree hm, by simp; omega⟩
  · exact ⟨_, _, _, _, h, completeTripartiteGraph_11_even_exists_odd_degree m, by simp; omega,
      fun _ ↦ by rw [completeTripartiteGraph_11_minDegree (by omega : 1 ≤ 2 * m)]; decide⟩
  · exact ⟨_, _, _, _, h1, kleinA1_exists_odd_degree, by decide, fun _ ↦ by
      simpa [kleinSporadic] using (kleinSporadic_minDegree 0).symm ▸ by decide⟩
  · exact ⟨_, _, _, _, h2, kleinA2_exists_odd_degree, by decide⟩
  · exact ⟨_, _, _, _, h3, kleinA3_exists_odd_degree, by decide⟩
  · exact ⟨_, _, _, _, h4, kleinA4_exists_odd_degree, by decide⟩
  · exact ⟨_, _, _, _, h5, kleinA5_exists_odd_degree, by decide⟩
  · exact ⟨_, _, _, _, h6, kleinA6_exists_odd_degree, by decide⟩

/-- No subgraph in Enami's torus family belongs to Enami's projective-plane family. -/
theorem Subgraph.IsEnamiTorus.not_isEnamiProjective {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (ht : Subgraph.IsEnamiTorus H) : ¬ Subgraph.IsEnamiProjective H := by
  intro hp; obtain ⟨U, _, T, _, ⟨eT⟩, hEven⟩ := even_degree_of_isEnamiTorus ht
  rw [Subgraph.isEnamiProjective_iff] at hp; rcases hp with h2 | h4
  · obtain ⟨eP⟩ := h2; exact (isEmpty_iso_of_even_of_exists_odd hEven
      completeGraph_fin2_exists_odd_degree).false (eP.comp eT.symm)
  · obtain ⟨eP⟩ := h4; exact (isEmpty_iso_of_even_of_exists_odd hEven
      completeGraph_fin4_exists_odd_degree).false (eP.comp eT.symm)

/-- No subgraph in Enami's torus family belongs to Enami's Klein-bottle family. -/
theorem Subgraph.IsEnamiTorus.not_isEnamiKleinBottle {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (ht : Subgraph.IsEnamiTorus H) : ¬ Subgraph.IsEnamiKleinBottle H := by
  intro hk; obtain ⟨U, _, T, _, ⟨eT⟩, hEven⟩ := even_degree_of_isEnamiTorus ht
  obtain ⟨W, _, K, _, ⟨eK⟩, hOdd, _⟩ := klein_invariants_of_isEnamiKleinBottle hk
  exact (isEmpty_iso_of_even_of_exists_odd hEven hOdd).false (eK.comp eT.symm)

/-- No subgraph in Enami's projective-plane family belongs to Enami's Klein-bottle family. -/
theorem Subgraph.IsEnamiProjective.not_isEnamiKleinBottle {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hp : Subgraph.IsEnamiProjective H) : ¬ Subgraph.IsEnamiKleinBottle H := by
  intro hk; obtain ⟨W, _, K, _, ⟨eK⟩, _, h2, h4⟩ := klein_invariants_of_isEnamiKleinBottle hk
  rw [Subgraph.isEnamiProjective_iff] at hp; rcases hp with hP2 | hP4
  · obtain ⟨eP⟩ := hP2; exact h2 (eK.comp eP.symm).card_eq.symm
  · obtain ⟨eP⟩ := hP4
    exact h4 (eK.comp eP.symm).card_eq.symm ((eK.comp eP.symm).minDegree_eq.symm.trans (by decide))

/-- No strong torus target subgraph is a strong projective-plane target subgraph. -/
theorem Subgraph.IsStrongTorus.not_isStrongProjective {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (ht : Subgraph.IsStrongTorus H) : ¬ Subgraph.IsStrongProjective H :=
  fun hp ↦ ht.isEnamiTorus.not_isEnamiProjective hp.isEnamiProjective

/-- No strong torus target subgraph is a strong Klein-bottle target subgraph. -/
theorem Subgraph.IsStrongTorus.not_isStrongKleinBottle {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (ht : Subgraph.IsStrongTorus H) : ¬ Subgraph.IsStrongKleinBottle H :=
  fun hk ↦ ht.isEnamiTorus.not_isEnamiKleinBottle hk.isEnamiKleinBottle

/-- No strong projective-plane target subgraph is a strong Klein-bottle target subgraph. -/
theorem Subgraph.IsStrongProjective.not_isStrongKleinBottle {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hp : Subgraph.IsStrongProjective H) : ¬ Subgraph.IsStrongKleinBottle H :=
  fun hk ↦ hp.isEnamiProjective.not_isEnamiKleinBottle hk.isEnamiKleinBottle

/-- `completeGraph (Fin m)` and `completeGraph (Fin n)` are non-isomorphic when `m ≠ n`. -/
theorem isEmpty_iso_completeGraph_fin {m n : ℕ} (h : m ≠ n) :
    IsEmpty (completeGraph (Fin m) ≃g completeGraph (Fin n)) :=
  isEmpty_iso_of_invariants (Or.inl (by simpa using h))

/-- `completeBipartiteGraph (Fin m) (Fin n₁)` and `completeBipartiteGraph (Fin m) (Fin n₂)` are
non-isomorphic when `n₁ ≠ n₂`. -/
theorem isEmpty_iso_completeBipartiteGraph_fin {m n₁ n₂ : ℕ} (h : n₁ ≠ n₂) : IsEmpty
    (completeBipartiteGraph (Fin m) (Fin n₁) ≃g completeBipartiteGraph (Fin m) (Fin n₂)) :=
  isEmpty_iso_of_invariants (Or.inl (by simp; omega))

/-- `completeTripartiteGraph 1 1 n₁` and `completeTripartiteGraph 1 1 n₂` are non-isomorphic when
`n₁ ≠ n₂`. -/
theorem isEmpty_iso_completeTripartiteGraph_11 {n₁ n₂ : ℕ} (h : n₁ ≠ n₂) :
    IsEmpty (completeTripartiteGraph 1 1 n₁ ≃g completeTripartiteGraph 1 1 n₂) :=
  isEmpty_iso_of_invariants (Or.inl (by simp; omega))

/-- $K_{2,2,2}$ is not isomorphic to $K_{2,n}$ for any `n`. -/
theorem isEmpty_iso_completeTripartiteGraph_222_completeBipartiteGraph (n : ℕ) :
    IsEmpty (completeTripartiteGraph 2 2 2 ≃g completeBipartiteGraph (Fin 2) (Fin n)) := by
  by_cases hn : 1 ≤ n
  · exact isEmpty_iso_of_invariants (Or.inr (by
      rw [completeTripartiteGraph_222_minDegree, completeBipartiteGraph_two_minDegree hn]; omega))
  · exact isEmpty_iso_of_invariants (Or.inl (by simp; omega))

/-- $K_{2,2,2}$ is not isomorphic to $K_{1,1,n}$ for any `n`. -/
theorem isEmpty_iso_completeTripartiteGraph_222_11 (n : ℕ) :
    IsEmpty (completeTripartiteGraph 2 2 2 ≃g completeTripartiteGraph 1 1 n) := by
  by_cases hn : 1 ≤ n
  · exact isEmpty_iso_of_invariants (Or.inr (by
      rw [completeTripartiteGraph_222_minDegree, completeTripartiteGraph_11_minDegree hn]; decide))
  · exact isEmpty_iso_of_invariants (Or.inl (by simp; omega))

/-- $K_{2,2m}$ is not isomorphic to $K_{1,1,2k-1}$ for any `m` and `k ≥ 1`. -/
theorem isEmpty_iso_completeBipartiteGraph_two_even_11_odd (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsEmpty (completeBipartiteGraph (Fin 2) (Fin (2 * m)) ≃g
      completeTripartiteGraph 1 1 (2 * k - 1)) :=
  isEmpty_iso_of_invariants (Or.inl (by simp; omega))

/-- $K_{2,2m-1}$ (`m ≥ 1`) is not isomorphic to $K_{1,1,2k}$ for any `k`. -/
theorem isEmpty_iso_completeBipartiteGraph_two_odd_11_even {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    IsEmpty (completeBipartiteGraph (Fin 2) (Fin (2 * m - 1)) ≃g
      completeTripartiteGraph 1 1 (2 * k)) :=
  isEmpty_iso_of_invariants (Or.inl (by simp; omega))

/-- Enami's six sporadic Klein-bottle graphs `kleinA1`–`kleinA6` are pairwise non-isomorphic. -/
theorem kleinSporadic_pairwise_nonIso {i j : Fin 6} (h : i ≠ j) :
    IsEmpty ((kleinSporadic i).2 ≃g (kleinSporadic j).2) := by
  fin_cases i <;> fin_cases j <;> dsimp [kleinSporadic] at *
  all_goals first
    | exact absurd rfl h
    | exact isEmpty_iso_of_invariants (Or.inl (by decide))
    | exact isEmpty_iso_of_invariants (Or.inr (by decide))

/-- None of `kleinA1`–`kleinA6` is isomorphic to $K_{2, 2m-1}$. -/
theorem isEmpty_iso_kleinSporadic_completeBipartiteGraph (i : Fin 6) (m : ℕ) :
    IsEmpty ((kleinSporadic i).2 ≃g completeBipartiteGraph (Fin 2) (Fin (2 * m - 1))) := by
  by_cases hm : 2 ≤ m
  · exact isEmpty_iso_of_invariants (Or.inr (by
      rw [kleinSporadic_minDegree i, completeBipartiteGraph_two_minDegree (by omega),
        min_eq_left (by omega)]; split_ifs <;> decide))
  · fin_cases i <;> dsimp [kleinSporadic] <;>
      exact isEmpty_iso_of_invariants (Or.inl (by simp; omega))

/-- None of `kleinA1`–`kleinA6` is isomorphic to $K_{1, 1, 2m}$. -/
theorem isEmpty_iso_kleinSporadic_completeTripartiteGraph (i : Fin 6) (m : ℕ) :
    IsEmpty ((kleinSporadic i).2 ≃g completeTripartiteGraph 1 1 (2 * m)) := by
  by_cases hm : 1 ≤ m
  · exact isEmpty_iso_of_invariants (Or.inr (by
      rw [kleinSporadic_minDegree i, completeTripartiteGraph_11_minDegree (by omega)]
      split_ifs <;> decide))
  · fin_cases i <;> dsimp [kleinSporadic] <;>
      exact isEmpty_iso_of_invariants (Or.inl (by simp; omega))

end Papers.arxiv_2407_17972
