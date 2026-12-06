module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Melent'ev, "Search for shortest paths
   based on a projective description of unweighted graphs", arXiv:2410.18772,
   https://arxiv.org/abs/2410.18772, DOI: https://doi.org/10.1134/S1995080225610161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import Papers.arxiv_2410_18772.Complexity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Universal Query Lower Bounds, Exponential All-Paths Enumeration, and Non-Vacuity

This module complements `Papers.arxiv_2410_18772.Complexity` with model-independent lower
bounds and joint non-vacuity witnesses for `arXiv:2410.18772`:

* **Universal adjacency-matrix decision-tree lower bounds (`Cslib.DecisionTree`)**:
  - `sssp_dist_decisionTree_depth_lower_bound`: every deterministic decision tree computing SSSP
    distances from vertex `0` on connected simple undirected (hence mixed) graphs on `Fin n`
    (`n ≥ 5`) has depth at least `⌊(n-3)/2⌋ * ⌈(n-3)/2⌉ = Ω(n^2)`.
  - `sssp_singlePred_decisionTree_depth_lower_bound`: the same `Ω(n^2)` query lower bound holds
    even when outputting only a single shortest-path predecessor per vertex.
  - `refute_any_linear_matrix_sssp_algorithm`: formal disproof of the Section 4 claim that
    $T_1 = O(n)$ is achievable by any deterministic adjacency-matrix algorithm (`paper.md:208,214`).
* **Exponential all-paths enumeration (`diamondChain_shortestPaths_exponential`)**:
  on the `(3k + 1)`-vertex `k`-diamond chain, there are at least `2^k` distinct shortest paths
  between a single pair `(0, 3k)`, clarifying single-path sampling (§4 $T_2$) vs. all-paths
  enumeration (§3.2).
* **Standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`)**:
  unconditional proof that all standing hypotheses of the paper are jointly inhabited by
  concrete non-degenerate graphs (`demoGraph`, `completeBipartite k`, and `advBaseAdj n`).
-/

public section

namespace Papers.arxiv_2410_18772

private theorem walk_length_cons' {V : Type*} {G : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (e : G.AdjHom v w) :
    (p.cons e).length = p.length + 1 := by
  rw [← TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.arrows_cons, List.length_append,
    TauCeti.ArrowWalk.length_arrows, List.length_singleton]

private theorem walk_potential_le_length' {V : Type*} {G : Digraph V} (L : V → ℕ) {u : V}
    (h0 : L u = 0) (hstep : ∀ ⦃a b : V⦄, G.Adj a b → L b ≤ L a + 1) :
    ∀ {b : V} (p : TauCeti.ArrowWalk G.AdjHom u b), L b ≤ p.length
  | _, .nil _ => by rw [h0]; exact Nat.zero_le _
  | _, .cons q e => by
    have ih := walk_potential_le_length' L h0 hstep q
    have hs := hstep e.down
    rw [walk_length_cons']
    omega

private def walkReverseSymm {V : Type*} {G : Digraph V}
    (hsymm : ∀ a b : V, G.Adj a b → G.Adj b a) :
    {a b : V} → TauCeti.ArrowWalk G.AdjHom a b → TauCeti.ArrowWalk G.AdjHom b a
  | _, _, .nil _ => TauCeti.ArrowWalk.nil _
  | _, _, .cons p e =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨hsymm _ _ e.down⟩).comp (walkReverseSymm hsymm p)

section InformationTheoreticLowerBound

/-- Digraph on `Fin n` determined by an adjacency-matrix query oracle `x : Fin n × Fin n → Bool`.
-/
abbrev digraphOfAdjBool (n : ℕ) (x : Fin n × Fin n → Bool) : Digraph (Fin n) :=
  Digraph.mk' fun i j : Fin n ↦ x (i, j)

/-- A Boolean adjacency-matrix oracle represents a connected simple undirected (hence strongly
connected simple mixed) graph on `Fin n`. -/
def IsConnectedSimpleUndirectedOracle (n : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  let G := digraphOfAdjBool n x
  IsSimpleMixedGraph G ∧ (∀ i j : Fin n, G.Adj i j ↔ G.Adj j i) ∧ IsStronglyConnected G

/-- A `Cslib.DecisionTree` correctly computes SSSP distances from vertex `0` on all connected
simple undirected graphs on `Fin n`. -/
def ComputesSSSPDistOnConnected (n : ℕ) (hn : 0 < n)
    (t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → ℕ∞)) : Prop :=
  ∀ x : Fin n × Fin n → Bool, IsConnectedSimpleUndirectedOracle n x →
    t.eval x = fun v ↦ edist (digraphOfAdjBool n x) ⟨0, hn⟩ v

/-- A `Cslib.DecisionTree` correctly computes a valid single-predecessor shortest-path table
from vertex `0` on all connected simple undirected graphs on `Fin n`. -/
def ComputesSinglePredOnConnected (n : ℕ) (hn : 0 < n)
    (t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → Option (Fin n))) : Prop :=
  ∀ x : Fin n × Fin n → Bool, IsConnectedSimpleUndirectedOracle n x →
    IsSinglePredSelector (refinedPredRow (digraphOfAdjBool n x) ⟨0, hn⟩) ⟨0, hn⟩ (t.eval x)

/-- Directed half-relation for the baseline adversary graph on `Fin n`:
`(0, 1)`, `(1, 2)`, `(0, a)` for `a ∈ [3, 3 + (n-3)/2)`, and `(2, b)` for `b ∈ [3 + (n-3)/2, n)`.
-/
private def advHalf (n i j : ℕ) : Prop :=
  (i = 0 ∧ j = 1) ∨
  (i = 1 ∧ j = 2) ∨
  (i = 0 ∧ 3 ≤ j ∧ j < 3 + (n - 3) / 2) ∨
  (i = 2 ∧ 3 + (n - 3) / 2 ≤ j)

private local instance instDecidableAdvHalf (n i j : ℕ) : Decidable (advHalf n i j) := by
  unfold advHalf
  infer_instance

/-- Baseline connected simple undirected adversary graph on `Fin n` (`n ≥ 5`):
source `0` connects to `1` and to `A = [3, 3 + a)`; `1` connects to `2`; `2` connects to
`B = [3 + a, n)` where `a = (n - 3) / 2`. All vertices in `B` lie at distance `3` from `0`. -/
def advBaseAdj (n : ℕ) (p : Fin n × Fin n) : Bool :=
  decide (advHalf n p.1.val p.2.val ∨ advHalf n p.2.val p.1.val)

/-- Perturbed adversary graph obtained by inserting a single undirected edge `{u, w}` between
`u ∈ A` and `w ∈ B`. -/
private def advPerturbAdj (n : ℕ) (u w : Fin n) (p : Fin n × Fin n) : Bool :=
  advBaseAdj n p || (p.1 == u && p.2 == w) || (p.1 == w && p.2 == u)

private theorem advBaseAdj_adj_iff (n : ℕ) (i j : Fin n) :
    (digraphOfAdjBool n (advBaseAdj n)).Adj i j ↔
      advHalf n i.val j.val ∨ advHalf n j.val i.val :=
  decide_eq_true_iff

private theorem advPerturbAdj_adj_iff (n : ℕ) (u w i j : Fin n) :
    (digraphOfAdjBool n (advPerturbAdj n u w)).Adj i j ↔
      (digraphOfAdjBool n (advBaseAdj n)).Adj i j ∨ (i = u ∧ j = w) ∨ (i = w ∧ j = u) := by
  change advPerturbAdj n u w (i, j) = true ↔ advBaseAdj n (i, j) = true ∨ _
  simp only [advPerturbAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

/-- The baseline adversary graph `advBaseAdj n` is a connected simple undirected graph for all
`n ≥ 5`. -/
theorem advBaseAdj_oracle {n : ℕ} (hn : 5 ≤ n) :
    IsConnectedSimpleUndirectedOracle n (advBaseAdj n) := by
  set G := digraphOfAdjBool n (advBaseAdj n)
  have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    (advBaseAdj_adj_iff n _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have h12 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
    (advBaseAdj_adj_iff n _ _).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hsymm : ∀ i j : Fin n, G.Adj i j ↔ G.Adj j i := by
    intro i j
    rw [advBaseAdj_adj_iff, advBaseAdj_adj_iff]
    exact or_comm
  have hsimp : IsSimpleMixedGraph G := by
    refine isSimpleMixedGraph_iff.mpr fun v hv ↦ ?_
    rw [advBaseAdj_adj_iff] at hv
    rcases hv with h | h <;> rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  have hreach0 : ∀ v : Fin n, Nonempty (TauCeti.ArrowWalk G.AdjHom ⟨0, by omega⟩ v) := by
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    intro v
    by_cases hv0 : v.val = 0
    · have hv : v = v0 := Fin.ext hv0
      rw [hv]; exact ⟨TauCeti.ArrowWalk.nil _⟩
    · by_cases hv1 : v.val = 1
      · have hv : v = v1 := Fin.ext hv1
        rw [hv]; exact ⟨(TauCeti.ArrowWalk.nil _).cons ⟨h01⟩⟩
      · by_cases hv2 : v.val = 2
        · have hv : v = v2 := Fin.ext hv2
          rw [hv]; exact ⟨((TauCeti.ArrowWalk.nil _).cons ⟨h01⟩).cons ⟨h12⟩⟩
        · by_cases hvA : v.val < 3 + (n - 3) / 2
          · have h0v : G.Adj ⟨0, by omega⟩ v :=
              (advBaseAdj_adj_iff n _ _).mpr
                (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hvA⟩))))
            exact ⟨(TauCeti.ArrowWalk.nil _).cons ⟨h0v⟩⟩
          · have h2v : G.Adj ⟨2, by omega⟩ v :=
              (advBaseAdj_adj_iff n _ _).mpr (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))
            exact ⟨(((TauCeti.ArrowWalk.nil _).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h2v⟩⟩
  have hsc : IsStronglyConnected G := by
    refine isStronglyConnected_iff.mpr fun u v ↦ ?_
    obtain ⟨pu⟩ := hreach0 u
    obtain ⟨pv⟩ := hreach0 v
    exact ⟨(walkReverseSymm (fun a b h ↦ (hsymm a b).mp h) pu).comp pv⟩
  exact ⟨hsimp, hsymm, hsc⟩

private theorem advBaseAdj_edist_B {n : ℕ} (hn : 5 ≤ n) {w : Fin n}
    (hw : 3 + (n - 3) / 2 ≤ w.val) :
    edist (digraphOfAdjBool n (advBaseAdj n)) ⟨0, by omega⟩ w = (3 : ℕ) := by
  set G := digraphOfAdjBool n (advBaseAdj n)
  have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    (advBaseAdj_adj_iff n _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have h12 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
    (advBaseAdj_adj_iff n _ _).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h2w : G.Adj ⟨2, by omega⟩ w :=
    (advBaseAdj_adj_iff n _ _).mpr (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, hw⟩))))
  have hle3 : edist G ⟨0, by omega⟩ w ≤ (3 : ℕ) :=
    edist_le_length ((((TauCeti.ArrowWalk.nil _).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h2w⟩)
  let L : Fin n → ℕ := fun v ↦
    if v.val = 0 then 0
    else if v.val = 1 then 1
    else if v.val = 2 then 2
    else if v.val < 3 + (n - 3) / 2 then 1
    else 3
  have hL_step : ∀ ⦃a b : Fin n⦄, G.Adj a b → L b ≤ L a + 1 := by
    intro a b hab
    rw [advBaseAdj_adj_iff] at hab
    dsimp only [L]
    rcases hab with h | h <;> rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
      split_ifs <;> omega
  have hLw : L w = 3 := by
    dsimp only [L]
    split_ifs <;> omega
  have hge3 : (3 : ℕ∞) ≤ edist G ⟨0, by omega⟩ w := by
    rw [edist_eq_iInf]
    refine le_iInf fun p ↦ ?_
    have hpot := walk_potential_le_length' L (by simp [L]) hL_step p
    rw [hLw] at hpot
    exact_mod_cast hpot
  exact le_antisymm hle3 hge3

private theorem advPerturbAdj_oracle_and_edist {n : ℕ} (hn : 5 ≤ n) {u w : Fin n}
    (hu : 3 ≤ u.val ∧ u.val < 3 + (n - 3) / 2) (hw : 3 + (n - 3) / 2 ≤ w.val) :
    IsConnectedSimpleUndirectedOracle n (advPerturbAdj n u w) ∧
      edist (digraphOfAdjBool n (advPerturbAdj n u w)) ⟨0, by omega⟩ w = (2 : ℕ) := by
  set G₀ := digraphOfAdjBool n (advBaseAdj n)
  set G₁ := digraphOfAdjBool n (advPerturbAdj n u w)
  have hle : G₀ ≤ G₁ := fun a b hab ↦ (advPerturbAdj_adj_iff n u w a b).mpr (Or.inl hab)
  obtain ⟨hsimp₀, hsymm₀, hsc₀⟩ := advBaseAdj_oracle hn
  have hsimp₁ : IsSimpleMixedGraph G₁ := by
    refine isSimpleMixedGraph_iff.mpr fun v hv ↦ ?_
    rw [advPerturbAdj_adj_iff] at hv
    rcases hv with h0 | ⟨rfl, hvw⟩ | ⟨rfl, hwu⟩
    · exact hsimp₀.loopless v h0
    · have := congrArg Fin.val hvw; omega
    · have := congrArg Fin.val hwu; omega
  have hsymm₁ : ∀ i j : Fin n, G₁.Adj i j ↔ G₁.Adj j i := by
    intro i j
    rw [advPerturbAdj_adj_iff, advPerturbAdj_adj_iff, hsymm₀ i j]
    tauto
  have hsc₁ : IsStronglyConnected G₁ := by
    refine isStronglyConnected_iff.mpr fun a b ↦ ?_
    have hne : edist G₀ a b ≠ ⊤ :=
      edist_ne_top_iff_nonempty.mpr (isStronglyConnected_iff.mp hsc₀ a b)
    exact edist_ne_top_iff_nonempty.mp (ne_top_of_le_ne_top hne (edist_anti hle a b))
  have h0u : G₁.Adj ⟨0, by omega⟩ u :=
    hle ((advBaseAdj_adj_iff n _ _).mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hu.1, hu.2⟩)))))
  have huw : G₁.Adj u w := (advPerturbAdj_adj_iff n u w u w).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hle2 : edist G₁ ⟨0, by omega⟩ w ≤ (2 : ℕ) :=
    edist_le_length (((TauCeti.ArrowWalk.nil _).cons ⟨h0u⟩).cons ⟨huw⟩)
  have hne0 : edist G₁ ⟨0, by omega⟩ w ≠ 0 := by
    intro h0
    have := congrArg Fin.val (edist_eq_zero_iff.mp h0)
    dsimp at this; omega
  have hne1 : edist G₁ ⟨0, by omega⟩ w ≠ 1 := by
    intro h1
    have hadj := (edist_eq_one_iff_adj hsimp₁).mp h1
    rw [advPerturbAdj_adj_iff, advBaseAdj_adj_iff] at hadj
    rcases hadj with (h | h) | ⟨h0, _⟩ | ⟨h0, _⟩
    · rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> dsimp at * <;> omega
    · rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> dsimp at * <;> omega
    · have := congrArg Fin.val h0; dsimp at this; omega
    · have := congrArg Fin.val h0; dsimp at this; omega
  have hed2 : edist G₁ ⟨0, by omega⟩ w = (2 : ℕ) := by
    cases hd : edist G₁ ⟨0, by omega⟩ w with
    | top =>
      rw [hd] at hle2
      exact False.elim (ENat.natCast_ne_top 2 (top_unique hle2))
    | coe d =>
      rw [hd] at hle2 hne0 hne1
      have hdle : d ≤ 2 := by exact_mod_cast hle2
      have hd0 : d ≠ 0 := fun h ↦ hne0 (by exact_mod_cast h)
      have hd1 : d ≠ 1 := fun h ↦ hne1 (by exact_mod_cast h)
      exact_mod_cast (show d = 2 by omega)
  exact ⟨⟨hsimp₁, hsymm₁, hsc₁⟩, hed2⟩

private theorem exists_unqueried_AB_pair {n : ℕ} (hn : 5 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S.card < ((n - 3) / 2) * (n - 3 - (n - 3) / 2)) :
    ∃ u w : Fin n, 3 ≤ u.val ∧ u.val < 3 + (n - 3) / 2 ∧ 3 + (n - 3) / 2 ≤ w.val ∧
      (u, w) ∉ S ∧ (w, u) ∉ S := by
  let a := (n - 3) / 2
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ 3 ≤ i.val ∧ i.val < 3 + a
  let B : Finset (Fin n) := Finset.univ.filter fun j ↦ 3 + a ≤ j.val
  have hcardA : A.card = a := by
    have heq : A = (Finset.range a).attach.image fun k ↦ ⟨3 + k.1, by
        have := Finset.mem_range.mp k.2; omega⟩ := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨i.val - 3, Finset.mem_range.mpr (by omega)⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        have := Finset.mem_range.mp hk
        dsimp only
        exact ⟨by omega, by omega⟩
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro ⟨x, _⟩ ⟨y, _⟩ hxy
      have hval : 3 + x = 3 + y := congrArg Fin.val hxy
      exact Subtype.ext (Nat.add_left_cancel hval)
  have hcardB : B.card = n - 3 - a := by
    have heq : B = (Finset.range (n - 3 - a)).attach.image fun k ↦ ⟨3 + a + k.1, by
        have := Finset.mem_range.mp k.2; omega⟩ := by
      ext j
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro h1
        exact ⟨⟨j.val - (3 + a), Finset.mem_range.mpr (by omega)⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        dsimp only
        omega
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro ⟨x, _⟩ ⟨y, _⟩ hxy
      have hval : 3 + a + x = 3 + a + y := congrArg Fin.val hxy
      exact Subtype.ext (Nat.add_left_cancel hval)
  let canon : Fin n × Fin n → Fin n × Fin n :=
    fun p ↦ if p.1.val ≤ p.2.val then p else (p.2, p.1)
  have hcard_lt : (S.image canon).card < (A ×ˢ B).card := by
    rw [Finset.card_product, hcardA, hcardB]
    exact (Finset.card_image_le).trans_lt hS
  obtain ⟨⟨u, w⟩, huw_mem, huw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [Finset.mem_product] at huw_mem
  have huA : 3 ≤ u.val ∧ u.val < 3 + a := (Finset.mem_filter.mp huw_mem.1).2
  have hwB : 3 + a ≤ w.val := (Finset.mem_filter.mp huw_mem.2).2
  refine ⟨u, w, huA.1, huA.2, hwB, ?_, ?_⟩
  · intro hmem
    apply huw_not
    refine Finset.mem_image.mpr ⟨(u, w), hmem, ?_⟩
    have hle : u.val ≤ w.val := by omega
    dsimp only [canon]
    simp only [hle, ↓reduceIte]
  · intro hmem
    apply huw_not
    refine Finset.mem_image.mpr ⟨(w, u), hmem, ?_⟩
    have hgt : ¬ w.val ≤ u.val := by omega
    dsimp only [canon]
    simp only [hgt, ↓reduceIte]

/-- **Universal Information-Theoretic Lower Bound (SSSP distances, `Cslib.DecisionTree`)**:
every deterministic decision tree computing SSSP distances from `0` on connected simple
undirected (hence mixed) graphs on `Fin n` (`n ≥ 5`) has depth at least `⌊(n-3)/2⌋ * ⌈(n-3)/2⌉`
(`Ω(n^2)`). -/
theorem sssp_dist_decisionTree_depth_lower_bound {n : ℕ} (hn : 5 ≤ n)
    (t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → ℕ∞))
    (ht : ComputesSSSPDistOnConnected n (by omega) t) :
    ((n - 3) / 2) * (n - 3 - (n - 3) / 2) ≤ t.depth := by
  by_contra hlt
  push Not at hlt
  have hcard : (t.queries (advBaseAdj n)).card < ((n - 3) / 2) * (n - 3 - (n - 3) / 2) :=
    (t.card_queries_le_depth (advBaseAdj n)).trans_lt hlt
  obtain ⟨u, w, hu1, hu2, hw, huw_not, hwu_not⟩ := exists_unqueried_AB_pair hn _ hcard
  have hagree : ∀ p ∈ t.queries (advBaseAdj n),
      advPerturbAdj n u w p = advBaseAdj n p := by
    intro p hp
    unfold advPerturbAdj
    have h1 : ¬ (p.1 = u ∧ p.2 = w) := fun ⟨h1, h2⟩ ↦ huw_not (by rwa [← h1, ← h2])
    have h2 : ¬ (p.1 = w ∧ p.2 = u) := fun ⟨h1, h2⟩ ↦ hwu_not (by rwa [← h1, ← h2])
    cases hb : advBaseAdj n p
    · simp only [Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      tauto
    · simp
  have heval := t.eval_eq_of_forall_mem_queries hagree
  obtain ⟨horacle1, hed1⟩ := advPerturbAdj_oracle_and_edist hn ⟨hu1, hu2⟩ hw
  have h0 := ht (advBaseAdj n) (advBaseAdj_oracle hn)
  have h1 := ht (advPerturbAdj n u w) horacle1
  have hdw := congrFun (h1.symm.trans (heval.trans h0)) w
  rw [hed1, advBaseAdj_edist_B hn hw] at hdw
  exact absurd hdw (by decide)

/-- **Universal Information-Theoretic Lower Bound (single-predecessor SSSP table,
`Cslib.DecisionTree`)**: even outputting just ONE shortest-path predecessor per vertex requires
depth at least `⌊(n-3)/2⌋ * ⌈(n-3)/2⌉ = Ω(n^2)` on connected simple undirected/mixed graphs. -/
theorem sssp_singlePred_decisionTree_depth_lower_bound {n : ℕ} (hn : 5 ≤ n)
    (t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → Option (Fin n)))
    (ht : ComputesSinglePredOnConnected n (by omega) t) :
    ((n - 3) / 2) * (n - 3 - (n - 3) / 2) ≤ t.depth := by
  by_contra hlt
  push Not at hlt
  have hcard : (t.queries (advBaseAdj n)).card < ((n - 3) / 2) * (n - 3 - (n - 3) / 2) :=
    (t.card_queries_le_depth (advBaseAdj n)).trans_lt hlt
  obtain ⟨u, w, hu1, hu2, hw, huw_not, hwu_not⟩ := exists_unqueried_AB_pair hn _ hcard
  have hagree : ∀ p ∈ t.queries (advBaseAdj n),
      advPerturbAdj n u w p = advBaseAdj n p := by
    intro p hp
    unfold advPerturbAdj
    have h1 : ¬ (p.1 = u ∧ p.2 = w) := fun ⟨h1, h2⟩ ↦ huw_not (by rwa [← h1, ← h2])
    have h2 : ¬ (p.1 = w ∧ p.2 = u) := fun ⟨h1, h2⟩ ↦ hwu_not (by rwa [← h1, ← h2])
    cases hb : advBaseAdj n p
    · simp only [Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      tauto
    · simp
  have heval := t.eval_eq_of_forall_mem_queries hagree
  obtain ⟨horacle1, hed1⟩ := advPerturbAdj_oracle_and_edist hn ⟨hu1, hu2⟩ hw
  have hpred0 := ht (advBaseAdj n) (advBaseAdj_oracle hn)
  have hpred1 := ht (advPerturbAdj n u w) horacle1
  rw [heval] at hpred1
  have hsteps0 := (extractShortestPath_correct (digraphOfAdjBool n (advBaseAdj n)) hpred0
    (by rw [advBaseAdj_edist_B hn hw]; exact ENat.natCast_ne_top 3)).2
  have hsteps1 := (extractShortestPath_correct (digraphOfAdjBool n (advPerturbAdj n u w)) hpred1
    (by rw [hed1]; exact ENat.natCast_ne_top 2)).2
  have hdist0 : dist (digraphOfAdjBool n (advBaseAdj n)) ⟨0, by omega⟩ w = 3 := by
    rw [dist_eq_toNat_edist, advBaseAdj_edist_B hn hw]; rfl
  have hdist1 : dist (digraphOfAdjBool n (advPerturbAdj n u w)) ⟨0, by omega⟩ w = 2 := by
    rw [dist_eq_toNat_edist, hed1]; rfl
  rw [hdist0] at hsteps0
  rw [hdist1] at hsteps1
  omega

/-- **Case-2 Universal Refutation (§4, `paper.md:208,212,214`)**:
NO deterministic algorithm reading adjacency-matrix entries can compute SSSP distances or a
single-predecessor shortest-path table in `O(n)` worst-case queries on connected simple mixed
(or undirected) graphs. -/
theorem refute_any_linear_matrix_sssp_algorithm :
    (¬ ∃ C : ℕ, ∀ (n : ℕ) (hn : 5 ≤ n),
      ∃ t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → ℕ∞),
        ComputesSSSPDistOnConnected n (by omega) t ∧ t.depth ≤ C * n) ∧
    (¬ ∃ C : ℕ, ∀ (n : ℕ) (hn : 5 ≤ n),
      ∃ t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → Option (Fin n)),
        ComputesSinglePredOnConnected n (by omega) t ∧ t.depth ≤ C * n) := by
  have hquad : ∀ C : ℕ, ∃ n : ℕ, 5 ≤ n ∧ C * n < ((n - 3) / 2) * (n - 3 - (n - 3) / 2) := by
    intro C
    refine ⟨4 * C + 7, by omega, ?_⟩
    have hdiv : (4 * C + 7 - 3) / 2 = 2 * C + 2 := by omega
    rw [hdiv]
    have hsub : 4 * C + 7 - 3 - (2 * C + 2) = 2 * C + 2 := by omega
    rw [hsub]
    nlinarith
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn, hlt⟩ := hquad C
    obtain ⟨t, ht, hdepth⟩ := hC n hn
    have hlb := sssp_dist_decisionTree_depth_lower_bound hn t ht
    omega
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn, hlt⟩ := hquad C
    obtain ⟨t, ht, hdepth⟩ := hC n hn
    have hlb := sssp_singlePred_decisionTree_depth_lower_bound hn t ht
    omega

/-- Non-vacuity and matching $O(n^2)$ upper bound for `ComputesSSSPDistOnConnected`:
there exists a `Cslib.DecisionTree` of depth at most $n^2$ computing SSSP distances from `0` on
all connected simple undirected graphs on `Fin n`. -/
theorem exists_sssp_dist_decisionTree {n : ℕ} (hn : 0 < n) :
    ∃ t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → ℕ∞),
      ComputesSSSPDistOnConnected n hn t ∧ t.depth ≤ n * n := by
  obtain ⟨t, ht, hdepth⟩ := Cslib.DecisionTree.exists_computes
    (fun x : Fin n × Fin n → Bool ↦ fun v : Fin n ↦ edist (digraphOfAdjBool n x) ⟨0, hn⟩ v)
  refine ⟨t, fun x _ ↦ congrFun (Cslib.DecisionTree.computes_iff.mp ht) x, ?_⟩
  simpa [Fintype.card_prod, Fintype.card_fin] using hdepth

/-- Non-vacuity and matching $O(n^2)$ upper bound for `ComputesSinglePredOnConnected`:
there exists a `Cslib.DecisionTree` of depth at most $n^2$ computing a valid single-predecessor
shortest-path table from `0` on all connected simple undirected graphs on `Fin n`. -/
theorem exists_sssp_singlePred_decisionTree {n : ℕ} (hn : 0 < n) :
    ∃ t : Cslib.DecisionTree (Fin n × Fin n) (Fin n → Option (Fin n)),
      ComputesSinglePredOnConnected n hn t ∧ t.depth ≤ n * n := by
  let f : (Fin n × Fin n → Bool) → Fin n → Option (Fin n) := fun x ↦
    (exists_isSinglePredSelector (digraphOfAdjBool n x) ⟨0, hn⟩).choose
  obtain ⟨t, ht, hdepth⟩ := Cslib.DecisionTree.exists_computes f
  refine ⟨t, fun x _ ↦ ?_, ?_⟩
  · rw [congrFun (Cslib.DecisionTree.computes_iff.mp ht) x]
    exact (exists_isSinglePredSelector (digraphOfAdjBool n x) ⟨0, hn⟩).choose_spec
  · simpa [Fintype.card_prod, Fintype.card_fin] using hdepth

end InformationTheoreticLowerBound

section ExponentialAllPathsAndNonVacuity

/-- Undirected `k`-diamond chain on `3 * k + 1` vertices: each block `i < k` connects `3i` to
both `3i + 1` and `3i + 2`, and connects both to `3i + 3`. -/
def diamondChain (k : ℕ) : Digraph (Fin (3 * k + 1)) where
  Adj (a b : Fin (3 * k + 1)) :=
    (a.val % 3 = 0 ∧ (b.val = a.val + 1 ∨ b.val = a.val + 2 ∨
      b.val + 1 = a.val ∨ b.val + 2 = a.val)) ∨
    (a.val % 3 = 1 ∧ (b.val = a.val + 2 ∨ b.val + 1 = a.val)) ∨
    (a.val % 3 = 2 ∧ (b.val = a.val + 1 ∨ b.val + 2 = a.val))

/-- `diamondChain k` is symmetric (undirected). -/
theorem diamondChain_symm (k : ℕ) (a b : Fin (3 * k + 1)) :
    (diamondChain k).Adj a b ↔ (diamondChain k).Adj b a := by
  suffices ∀ x y : Fin (3 * k + 1), (diamondChain k).Adj x y → (diamondChain k).Adj y x from
    ⟨this a b, this b a⟩
  intro x y h
  dsimp only [diamondChain] at h ⊢
  rcases h with ⟨h0, h1 | h2 | h3 | h4⟩ | ⟨h0, h1 | h2⟩ | ⟨h0, h1 | h2⟩
  · right; left; exact ⟨by omega, Or.inr (by omega)⟩
  · right; right; exact ⟨by omega, Or.inr (by omega)⟩
  · right; right; exact ⟨by omega, Or.inl (by omega)⟩
  · right; left; exact ⟨by omega, Or.inl (by omega)⟩
  · left; exact ⟨by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩
  · left; exact ⟨by omega, Or.inl (by omega)⟩
  · left; exact ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
  · left; exact ⟨by omega, Or.inr (Or.inl (by omega))⟩

/-- `diamondChain k` is strongly connected for all `k : ℕ`. -/
theorem diamondChain_stronglyConnected (k : ℕ) :
    IsStronglyConnected (diamondChain k) := by
  have hreach0 : ∀ (m : ℕ) (hm : m < 3 * k + 1),
      Nonempty (TauCeti.ArrowWalk (diamondChain k).AdjHom ⟨0, by omega⟩ ⟨m, hm⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨TauCeti.ArrowWalk.nil _⟩
      · by_cases hm2 : m % 3 = 2
        · obtain ⟨p⟩ := ih (m - 2) (by omega) (by omega)
          have hadj : (diamondChain k).Adj ⟨m - 2, by omega⟩ ⟨m, hm⟩ := by
            dsimp only [diamondChain]
            left
            exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
          exact ⟨p.cons ⟨hadj⟩⟩
        · obtain ⟨p⟩ := ih (m - 1) (by omega) (by omega)
          have hadj : (diamondChain k).Adj ⟨m - 1, by omega⟩ ⟨m, hm⟩ := by
            dsimp only [diamondChain]
            by_cases hm1 : m % 3 = 1
            · left
              exact ⟨by omega, Or.inl (by omega)⟩
            · right; right
              exact ⟨by omega, Or.inl (by omega)⟩
          exact ⟨p.cons ⟨hadj⟩⟩
  refine isStronglyConnected_iff.mpr fun u v ↦ ?_
  obtain ⟨pu⟩ := hreach0 u.val u.isLt
  obtain ⟨pv⟩ := hreach0 v.val v.isLt
  exact ⟨(walkReverseSymm (fun a b h ↦ (diamondChain_symm k a b).mp h) pu).comp pv⟩

private def diamondChainPath : (k : ℕ) → (Fin k → Bool) → List (Fin (3 * k + 1))
  | 0, _ => [⟨0, by omega⟩]
  | k + 1, b =>
    let prefixPath := (diamondChainPath k (fun i ↦ b ⟨i.val, by omega⟩)).map
      fun x ↦ ⟨x.val, by omega⟩
    let mid : Fin (3 * (k + 1) + 1) :=
      if b ⟨k, by omega⟩ then ⟨3 * k + 2, by omega⟩ else ⟨3 * k + 1, by omega⟩
    prefixPath ++ [mid, ⟨3 * (k + 1), by omega⟩]

private theorem diamondChainPath_props (k : ℕ) (b : Fin k → Bool) :
    (diamondChainPath k b).head? = some ⟨0, by omega⟩ ∧
    (diamondChainPath k b).getLast? = some ⟨3 * k, by omega⟩ ∧
    (diamondChainPath k b).length = 2 * k + 1 ∧
    (diamondChainPath k b).IsChain (diamondChain k).Adj ∧
    (∀ x ∈ diamondChainPath k b, x.val ≤ 3 * k) ∧
    (diamondChainPath k b).Nodup := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, List.isChain_singleton _, ?_, List.nodup_singleton _⟩
    intro x hx
    rw [diamondChainPath, List.mem_singleton] at hx
    subst hx; simp
  | succ k ih =>
    set b' : Fin k → Bool := fun i ↦ b ⟨i.val, by omega⟩
    obtain ⟨hh, hl, hlen, hch, hbd, hnd⟩ := ih b'
    set emb : Fin (3 * k + 1) → Fin (3 * (k + 1) + 1) := fun x ↦ ⟨x.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ by
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    set pre := (diamondChainPath k b').map emb
    set mid : Fin (3 * (k + 1) + 1) :=
      if b ⟨k, by omega⟩ then ⟨3 * k + 2, by omega⟩ else ⟨3 * k + 1, by omega⟩
    set fin : Fin (3 * (k + 1) + 1) := ⟨3 * (k + 1), by omega⟩
    have hpre_ne : pre ≠ [] := by
      intro h; have := congrArg List.length h; simp [pre, hlen] at this
    have hpre_last : pre.getLast? = some (emb ⟨3 * k, by omega⟩) := by
      rw [List.getLast?_map, hl]; rfl
    have hpre_bd : ∀ x ∈ pre, x.val ≤ 3 * k := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hbd y hy
    have hmid_gt : 3 * k < mid.val := by
      dsimp only [mid]; cases hbk : b ⟨k, by omega⟩ <;> simp
    have hfin_gt : mid.val < fin.val := by
      dsimp only [mid, fin]; cases hbk : b ⟨k, by omega⟩ <;> simp <;> omega
    have hadj1 : (diamondChain (k + 1)).Adj (emb ⟨3 * k, by omega⟩) mid := by
      dsimp only [diamondChain, emb, mid]
      left
      cases hbk : b ⟨k, by omega⟩ <;> simp
    have hadj2 : (diamondChain (k + 1)).Adj mid fin := by
      dsimp only [diamondChain, mid, fin]
      cases hbk : b ⟨k, by omega⟩
      · right; left; simp; omega
      · right; right; simp; omega
    have hpre_ch : pre.IsChain (diamondChain (k + 1)).Adj := by
      rw [List.isChain_map]
      exact hch.imp fun x y hxy ↦ hxy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (pre ++ [mid, fin]).head? = some ⟨0, by omega⟩
      rw [List.head?_append_of_ne_nil _ hpre_ne, List.head?_map, hh]; rfl
    · change (pre ++ [mid, fin]).getLast? = some fin
      simp
    · change (pre ++ [mid, fin]).length = 2 * (k + 1) + 1
      simp [pre, hlen]; omega
    · change (pre ++ [mid, fin]).IsChain (diamondChain (k + 1)).Adj
      rw [List.isChain_append]
      refine ⟨hpre_ch, ?_, ?_⟩
      · simp [hadj2]
      · intro x hx y hy
        rw [hpre_last, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        exact hadj1
    · intro x hx
      change x ∈ pre ++ [mid, fin] at hx
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with h | rfl | rfl
      · exact (hpre_bd x h).trans (by omega)
      · exact le_of_lt hfin_gt
      · exact le_rfl
    · change (pre ++ [mid, fin]).Nodup
      rw [List.nodup_append]
      refine ⟨hnd.map hemb_inj, ?_, ?_⟩
      · rw [List.nodup_cons, List.mem_singleton]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, List.nodup_singleton _⟩
      · intro x hx y hy hxy
        have hxb := hpre_bd x hx
        rw [List.mem_cons, List.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have := congrArg Fin.val hxy; omega
        · have := congrArg Fin.val hxy; omega

private theorem diamondChainPath_injective (k : ℕ) :
    Function.Injective (diamondChainPath k) := by
  induction k with
  | zero =>
    intro b₁ b₂ _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro b₁ b₂ heq
    set emb : Fin (3 * k + 1) → Fin (3 * (k + 1) + 1) := fun x ↦ ⟨x.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ by
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    set p₁ := (diamondChainPath k (fun i ↦ b₁ ⟨i.val, by omega⟩)).map emb
    set p₂ := (diamondChainPath k (fun i ↦ b₂ ⟨i.val, by omega⟩)).map emb
    have hlen₁ : p₁.length = 2 * k + 1 := by simp [p₁, (diamondChainPath_props k _).2.2.1]
    have hlen₂ : p₂.length = 2 * k + 1 := by simp [p₂, (diamondChainPath_props k _).2.2.1]
    have hpair := List.append_inj heq (hlen₁.trans hlen₂.symm)
    have hpre_eq : diamondChainPath k (fun i ↦ b₁ ⟨i.val, by omega⟩) =
        diamondChainPath k (fun i ↦ b₂ ⟨i.val, by omega⟩) :=
      (List.map_injective_iff (f := emb)).mpr hemb_inj hpair.1
    have hpref_fun := ih hpre_eq
    have hmid_eq := (List.cons.inj hpair.2).1
    have hlast_b : b₁ ⟨k, by omega⟩ = b₂ ⟨k, by omega⟩ := by
      cases hb1 : b₁ ⟨k, by omega⟩ <;> cases hb2 : b₂ ⟨k, by omega⟩
      · rfl
      · simp [hb1, hb2] at hmid_eq
      · simp [hb1, hb2] at hmid_eq
      · rfl
    funext i
    by_cases hi : i.val < k
    · exact congrFun hpref_fun ⟨i.val, hi⟩
    · have hi_val : i.val = k := by omega
      have hik : i = ⟨k, by omega⟩ := Fin.ext hi_val
      rw [hik]
      exact hlast_b

/-- **Exponential all-shortest-paths lower bound (clarifying §3.2 vs §4 $T_2$)**:
while sampling ONE shortest path from `B(u)` takes `d(u, v) ≤ D(G)` steps, enumerating ALL
shortest paths between a single pair `(0, 3k)` in the `(3k + 1)`-vertex undirected, strongly
connected `k`-diamond chain yields at least `2^k` distinct shortest paths
(injection from `Fin k → Bool`). -/
theorem diamondChain_shortestPaths_exponential (k : ℕ) :
    IsSimpleMixedGraph (diamondChain k) ∧
    (∀ a b : Fin (3 * k + 1), (diamondChain k).Adj a b ↔ (diamondChain k).Adj b a) ∧
    IsStronglyConnected (diamondChain k) ∧
    ∃ f : (Fin k → Bool) → List (Fin (3 * k + 1)),
      Function.Injective f ∧
      ∀ b : Fin k → Bool,
        IsShortestPath (diamondChain k) ⟨0, by omega⟩ ⟨3 * k, by omega⟩ (f b) := by
  refine ⟨?_, diamondChain_symm k, diamondChain_stronglyConnected k,
    diamondChainPath k, diamondChainPath_injective k, ?_⟩
  · refine isSimpleMixedGraph_iff.mpr fun v hv ↦ ?_
    simp only [diamondChain] at hv
    omega
  · intro b
    obtain ⟨hh, hl, hlen, hch, _, hnd⟩ := diamondChainPath_props k b
    have hsp : IsSimplePath (diamondChain k) ⟨0, by omega⟩ ⟨3 * k, by omega⟩
        (diamondChainPath k b) := isSimplePath_iff.mpr ⟨hh, hl, hch, hnd⟩
    have hle : edist (diamondChain k) ⟨0, by omega⟩ ⟨3 * k, by omega⟩ ≤ (2 * k : ℕ) := by
      have := edist_le_length_sub_one_of_isSimplePath hsp
      rwa [hlen, Nat.add_sub_cancel] at this
    let L : Fin (3 * k + 1) → ℕ := fun x ↦ 2 * (x.val / 3) + if x.val % 3 = 0 then 0 else 1
    have hL_step : ∀ ⦃a c : Fin (3 * k + 1)⦄, (diamondChain k).Adj a c → L c ≤ L a + 1 := by
      intro a c hac
      dsimp only [diamondChain] at hac
      dsimp only [L]
      rcases hac with ⟨h0, h1 | h2 | h3 | h4⟩ | ⟨h0, h1 | h2⟩ | ⟨h0, h1 | h2⟩ <;>
        split_ifs <;> omega
    have hge : (2 * k : ℕ∞) ≤ edist (diamondChain k) ⟨0, by omega⟩ ⟨3 * k, by omega⟩ := by
      rw [edist_eq_iInf]
      refine le_iInf fun p ↦ ?_
      have hpot := walk_potential_le_length' L (by simp [L]) hL_step p
      have hLk : L ⟨3 * k, by omega⟩ = 2 * k := by
        dsimp only [L]
        simp only [Nat.mul_mod_right, ↓reduceIte, add_zero, Nat.mul_div_right k (by omega : 0 < 3)]
      rw [hLk] at hpot
      exact_mod_cast hpot
    refine isShortestPath_iff.mpr ⟨hsp, ?_⟩
    rw [hlen, Nat.add_sub_cancel]
    exact (le_antisymm hle hge).symm

/-- **Unconditional non-degenerate standing-hypothesis non-vacuity witness**:
confirms simultaneously that all standing hypotheses of the paper (finite, simple/loopless,
unweighted, mixed/undirected, strongly connected, with non-trivial diameter and both undirected
edges and oriented arcs) are inhabited by concrete non-degenerate graphs (`demoGraph` on `Fin 8`,
`completeBipartite k` for all `k ≥ 2`, and `advBaseAdj n` for all `n ≥ 5`). -/
theorem standing_hypotheses_nonvacuous :
    (IsSimpleMixedGraph demoGraph ∧ IsStronglyConnected demoGraph ∧
      IsUndirectedEdge demoGraph 0 1 ∧ IsDirectedArc demoGraph 1 6) ∧
    (∀ k ≥ 2, IsSimpleMixedGraph (completeBipartite k) ∧
      IsStronglyConnected (completeBipartite k)) ∧
    (∀ n ≥ 5, IsConnectedSimpleUndirectedOracle n (advBaseAdj n)) :=
  ⟨⟨demoGraph_isSimpleMixedGraph, demoGraph_stronglyConnected,
      demoGraph_genuinely_mixed.1, demoGraph_genuinely_mixed.2.2.1⟩,
    fun k hk ↦ ⟨completeBipartite_isSimpleMixedGraph k,
      completeBipartite_stronglyConnected (by omega)⟩,
    fun _ hn ↦ advBaseAdj_oracle hn⟩

end ExponentialAllPathsAndNonVacuity

end Papers.arxiv_2410_18772
