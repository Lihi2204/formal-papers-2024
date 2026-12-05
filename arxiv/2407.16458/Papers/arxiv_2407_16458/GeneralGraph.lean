module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Joshua Erde, Mihyun Kang,
   Michael Krivelevich, "Large Matchings and nearly Spanning, nearly Regular Subgraphs of Random
   Subgraphs", arXiv:2407.16458, https://arxiv.org/abs/2407.16458, DOI:
   https://doi.org/10.37236/14036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.GraphPercolation
public import Papers.arxiv_2407_16458.Basic
public import Papers.arxiv_2407_16458.PruningProcess

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Nearly Spanning, Nearly Regular Subgraphs in General Graphs (`arXiv:2407.16458`)

This module formalizes the generalized pruning analysis and repaired Theorem
of Diskin–Erde–Kang–Krivelevich (`arXiv:2407.16458`, Section 3). As shown in
`Papers/arxiv_2407_16458/Errata.lean` and `README.md#formalization-notes`, the literal
statement of  without a vertex-count bound fails on cyclic lifts of
high-girth `d`-regular graphs; here we incorporate the sharp exponential vertex-count hypothesis
`|V| ≤ exp (K * d)` and formulate distance spheres using extended distance `G.edist` so that
disconnected graphs are treated faithfully.

## Main declarations

* `Papers.arxiv_2407_16458.edistSphere`: extended-distance sphere `N^k(v)`.
* `Papers.arxiv_2407_16458.card_edistSphere_le_pow`: sphere size bound `|N^k(v)| ≤ d^k`.
* `Papers.arxiv_2407_16458.HasLogBackwardDegree`: logarithmic backward-degree condition.
* `Papers.arxiv_2407_16458.exists_indepSet_of_forall_inter_card_le`: greedy independent set
  extraction in bounded-induced-degree subsets.
* `Papers.arxiv_2407_16458.helping_claim_general`: inductive sphere-expansion step under
  `HasLogBackwardDegree`.
* `Papers.arxiv_2407_16458.key_lemma_general`: extraction of a large independent set at
  distance `t - 1` lying in `A_1`.
* `Papers.arxiv_2407_16458.general_nearly_regular_subgraph`: repaired Theorem
   under `|V| ≤ exp (K * d)`.

## Source correspondence

* `main.tex` (`arXiv:2407.16458`, Section 3):
  - Theorem  (lines 253–255): `general_nearly_regular_subgraph` (repaired
    with `(Fintype.card V : ℝ) ≤ Real.exp (K * (d : ℝ))`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2407_16458/Errata.lean` for a
counterexample to the unguarded statement of  without a vertex-count bound.
-/

public section

namespace Papers.arxiv_2407_16458

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Papers.arxiv_2407_16458

/-! ### 1. Distance Spheres and Backward-Degree Condition -/

section SpheresAndBackwardDegree

/-- The extended-distance sphere `N^k(v)` of vertices `u` with `G.edist v u = (k : ℕ∞)`. -/
noncomputable def edistSphere {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (k : ℕ) : Finset V :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun u ↦ G.edist v u = (k : ℕ∞)

/-- Definitional expansion of `edistSphere`. -/
theorem edistSphere_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (k : ℕ) :
    edistSphere G v k =
      let _ := Classical.propDecidable
      Finset.univ.filter fun u ↦ G.edist v u = (k : ℕ∞) := by
  rfl

/-- Membership characterization for `edistSphere`. -/
@[simp]
theorem mem_edistSphere {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (k : ℕ)
    {u : V} :
    u ∈ edistSphere G v k ↔ G.edist v u = (k : ℕ∞) := by
  simp [edistSphere]

/-- In any `d`-regular finite graph `G`, `|(edistSphere G v k)| ≤ d ^ k`. -/
theorem card_edistSphere_le_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (v : V) (k : ℕ) :
    (edistSphere G v k).card ≤ d ^ k := by
  classical
  induction k with
  | zero =>
    have hsub : edistSphere G v 0 ⊆ ({v} : Finset V) := by
      intro u hu
      rw [mem_edistSphere, Nat.cast_zero, G.edist_eq_zero_iff] at hu
      simp [hu]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    have hsub : edistSphere G v (k + 1) ⊆
        (edistSphere G v k).biUnion (fun w ↦ G.neighborFinset w) := by
      intro u hu
      rw [mem_edistSphere, G.edist_comm] at hu
      obtain ⟨q, hq⟩ := G.exists_walk_of_edist_eq_coe hu
      cases q with
      | nil => simp at hq
      | @cons _ w _ hadj q' =>
        have hq' : q'.length = k := by simpa using hq
        have hw_le : G.edist w v ≤ (k : ℕ∞) := by simpa [hq'] using q'.edist_le
        have htri : ((k + 1 : ℕ) : ℕ∞) ≤ 1 + G.edist w v := by
          rw [← hu]
          exact G.edist_triangle.trans_eq (by rw [G.edist_eq_one_iff_adj.mpr hadj])
        have hw_ne_top : G.edist w v ≠ ⊤ := by
          intro htop
          rw [htop] at hw_le
          exact absurd hw_le (by simp)
        obtain ⟨m, hm⟩ : ∃ m : ℕ, G.edist w v = (m : ℕ∞) := by
          cases h : G.edist w v with
          | top => exact absurd h hw_ne_top
          | coe m => exact ⟨m, rfl⟩
        have hm_eq : m = k := by
          rw [hm] at hw_le htri
          have h1 : m ≤ k := by exact_mod_cast hw_le
          have h2 : k + 1 ≤ 1 + m := by exact_mod_cast htri
          omega
        have hw_mem : w ∈ edistSphere G v k := by
          rw [mem_edistSphere, G.edist_comm, hm, hm_eq]
        exact Finset.mem_biUnion.mpr ⟨w, hw_mem, (G.mem_neighborFinset w u).mpr hadj.symm⟩
    calc
      (edistSphere G v (k + 1)).card
          ≤ ((edistSphere G v k).biUnion (fun w ↦ G.neighborFinset w)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ w ∈ edistSphere G v k, (G.neighborFinset w).card := Finset.card_biUnion_le
      _ = ∑ _w ∈ edistSphere G v k, d := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [G.card_neighborFinset_eq_degree, hreg.degree_eq w]
      _ = (edistSphere G v k).card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d ^ k * d := Nat.mul_le_mul_right d ih
      _ = d ^ (k + 1) := (pow_succ d k).symm

/-- A finite graph `G` satisfies `HasLogBackwardDegree G d C₀` if for every root `v`, every
`1 ≤ k ≤ log d`, and every `u` at extended distance `k` from `v`, at most `C₀ * log d` neighbors
of `u` lie at extended distance `i ∈ [1, k]` from `v`. -/
def HasLogBackwardDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (v : V) (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log (d : ℝ) → ∀ u : V,
    G.edist v u = (k : ℕ∞) →
      let _ : DecidablePred (fun w : V ↦ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)) :=
        Classical.decPred _
      (((G.neighborFinset u).filter fun w ↦
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)).card : ℝ) ≤ C₀ * Real.log (d : ℝ)

/-- Definitional characterization of `HasLogBackwardDegree`. -/
theorem hasLogBackwardDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (C₀ : ℝ) :
    HasLogBackwardDegree G d C₀ ↔
      ∀ (v : V) (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log (d : ℝ) → ∀ u : V,
        G.edist v u = (k : ℕ∞) →
          let _ : DecidablePred
              (fun w : V ↦ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)) :=
            Classical.decPred _
          (((G.neighborFinset u).filter fun w ↦
            ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)).card : ℝ) ≤
              C₀ * Real.log (d : ℝ) := by
  rfl

private lemma HasLogBackwardDegree.mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {C₀ C₁ : ℝ} (hC : C₀ ≤ C₁)
    (h : HasLogBackwardDegree G d C₀) :
    HasLogBackwardDegree G d C₁ := by
  intro v k hk1 hk_log u hu
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  exact (h v k hk1 hk_log u hu).trans (mul_le_mul_of_nonneg_right hC hlog_pos.le)

private lemma HasLogBackwardDegree.card_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {C₀ : ℝ} (h : HasLogBackwardDegree G d C₀)
    (v : V) {k : ℕ} (hk1 : 1 ≤ k) (hk_log : (k : ℝ) ≤ Real.log (d : ℝ))
    {u : V} (hu : G.edist v u = (k : ℕ∞))
    [DecidablePred fun w ↦ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)] :
    (((G.neighborFinset u).filter fun w ↦
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)).card : ℝ) ≤ C₀ * Real.log (d : ℝ) := by
  have h' := (hasLogBackwardDegree_def G d C₀).mp h v k hk1 hk_log u hu
  dsimp only at h'
  refine le_trans ?_ h'
  exact_mod_cast Finset.card_le_card fun w hw ↦ by
    simp only [Finset.mem_filter, G.mem_neighborFinset] at hw ⊢
    exact hw

end SpheresAndBackwardDegree

/-! ### 2. Greedy Independent Set Extraction -/

section GreedyIndepSet

private lemma exists_indepSet_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) :
    ∀ (n : ℕ) (X' : Finset V), X'.card ≤ n →
      (∀ x ∈ X', (G.neighborFinset x ∩ X').card ≤ Δ) →
      ∃ X : Finset V, X ⊆ X' ∧ (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) ∧
        X'.card ≤ (Δ + 1) * X.card := by
  intro n
  induction n with
  | zero =>
    intro X' hcard _
    have hempty : X' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hempty
    exact ⟨∅, Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩
  | succ n ih =>
    intro X' hcard hdeg
    rcases X'.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩
    · let X'' : Finset V := X' \ insert x (G.neighborFinset x)
      have hsub'' : X'' ⊆ X' := Finset.sdiff_subset
      have hx_not : x ∉ X'' := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)
      have hlt_card : X''.card < X'.card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub'' |>.mpr ⟨x, hx, hx_not⟩)
      have hcard'' : X''.card ≤ n := Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard)
      have hdeg'' : ∀ z ∈ X'', (G.neighborFinset z ∩ X'').card ≤ Δ := fun z hz ↦
        (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl hsub'')).trans
          (hdeg z (hsub'' hz))
      obtain ⟨X₀, hX₀_sub, hX₀_indep, hX₀_card⟩ := ih X'' hcard'' hdeg''
      have hx_not_X₀ : x ∉ X₀ := fun hmem ↦ hx_not (hX₀_sub hmem)
      refine ⟨insert x X₀, Finset.insert_subset hx (hX₀_sub.trans hsub''), ?_, ?_⟩
      · intro a ha b hb hadj
        rcases Finset.mem_insert.mp ha with rfl | ha₀ <;>
          rcases Finset.mem_insert.mp hb with rfl | hb₀
        · exact G.loopless.irrefl _ hadj
        · have hb_nbr : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hadj
          exact (Finset.mem_sdiff.mp (hX₀_sub hb₀)).2 (Finset.mem_insert_of_mem hb_nbr)
        · have ha_nbr : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hadj.symm
          exact (Finset.mem_sdiff.mp (hX₀_sub ha₀)).2 (Finset.mem_insert_of_mem ha_nbr)
        · exact hX₀_indep a ha₀ b hb₀ hadj
      · have hcover : X' ⊆ X'' ∪ insert x (G.neighborFinset x ∩ X') := by
          intro y hy
          by_cases hmem : y ∈ insert x (G.neighborFinset x)
          · rcases Finset.mem_insert.mp hmem with rfl | hy_nbr
            · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hy_nbr, hy⟩))
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hmem⟩)
        have hdel : (insert x (G.neighborFinset x ∩ X')).card ≤ Δ + 1 := by
          have h1 := Finset.card_insert_le x (G.neighborFinset x ∩ X')
          have h2 := hdeg x hx
          omega
        calc
          X'.card ≤ (X'' ∪ insert x (G.neighborFinset x ∩ X')).card := Finset.card_le_card hcover
          _ ≤ X''.card + (insert x (G.neighborFinset x ∩ X')).card := Finset.card_union_le _ _
          _ ≤ (Δ + 1) * X₀.card + (Δ + 1) := Nat.add_le_add hX₀_card hdel
          _ = (Δ + 1) * (X₀.card + 1) := by ring
          _ = (Δ + 1) * (insert x X₀).card := by rw [Finset.card_insert_of_notMem hx_not_X₀]

/-- Greedy independent set extraction: in any finite graph `G`, a vertex subset `X'` whose induced
maximum degree is at most `Δ` contains an independent set `X ⊆ X'` with
`X'.card ≤ (Δ + 1) * X.card`. -/
theorem exists_indepSet_of_forall_inter_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X' : Finset V) (Δ : ℕ)
    (hdeg : ∀ x ∈ X', (G.neighborFinset x ∩ X').card ≤ Δ) :
    ∃ X : Finset V, X ⊆ X' ∧ (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) ∧
      X'.card ≤ (Δ + 1) * X.card :=
  exists_indepSet_aux G Δ X'.card X' le_rfl hdeg

end GreedyIndepSet

/-! ### 3. Generalized Expansion Claim and Key Lemma -/

section GeneralizedKeyLemma

/-- **Generalized expansion claim**: under `HasLogBackwardDegree G d C₁` (`1 ≤ C₁`), if
`S ⊆ pruneSet G d δ p ω t` lies at extended distance `k` from `v`, there exists
`X ⊆ pruneSet G d δ p ω (t - 1)` at extended distance `k + 1` from `v` with
`X.card ≥ S.card * (δ * d * p / (2 * C₁ * (log d)^2))`. -/
theorem helping_claim_general {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d t k : ℕ} {C₁ δ : ℝ} {p : unitInterval} {ω : G.edgeSet → Bool}
    (hd : 8 ≤ d) (hδ : 0 < δ) (hC₁ : 1 ≤ C₁) (hback : HasLogBackwardDegree G d C₁)
    (ht2 : 2 ≤ t) (ht_tau : t ≤ tau d) (hk1 : 1 ≤ k) (hk_tau : k + 1 ≤ tau d)
    (hdp : 2 * (C₁ * Real.log (d : ℝ) + 1) * Real.log (d : ℝ) ≤ δ * (d : ℝ) * (p : ℝ))
    (v : V) (S : Finset V)
    (hS_sub : S ⊆ pruneSet G d δ p ω t)
    (hS_dist : ∀ s ∈ S, G.edist v s = (k : ℕ∞)) :
    ∃ X : Finset V,
      X ⊆ pruneSet G d δ p ω (t - 1) ∧
      (∀ x ∈ X, G.edist v x = ((k + 1 : ℕ) : ℕ∞)) ∧
      (S.card : ℝ) * (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ≤
        (X.card : ℝ) := by
  classical
  have hlog_pos : 0 < Real.log (d : ℝ) := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 8) hd
    exact Real.log_pos hd1
  let Y : V → Finset V := fun s ↦
    if hs : s ∈ S then
      (exists_first_sphere_subset_of_mem_pruneSet hd ht2 ht_tau hδ (hS_sub hs)).choose
    else ∅
  have hY_spec : ∀ s ∈ S, Y s ⊆ pruneSet G d δ p ω (t - 1) ∧ (∀ u ∈ Y s, G.Adj s u) ∧
      δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) < ((Y s).card : ℝ) := fun s hs ↦ by
    simpa [Y, hs] using
      (exists_first_sphere_subset_of_mem_pruneSet hd ht2 ht_tau hδ (hS_sub hs)).choose_spec
  let Xof : V → Finset V := fun s ↦ (Y s).filter fun u ↦ G.edist v u = ((k + 1 : ℕ) : ℕ∞)
  let X : Finset V := S.biUnion Xof
  have hX_sub : X ⊆ pruneSet G d δ p ω (t - 1) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
    exact (hY_spec s hs).1 (Finset.mem_filter.mp hxs).1
  have hX_dist : ∀ x ∈ X, G.edist v x = ((k + 1 : ℕ) : ℕ∞) := by
    intro x hx
    obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxs).2
  have hk_log : (k : ℝ) ≤ Real.log (d : ℝ) :=
    le_trans (by exact_mod_cast (Nat.le_of_succ_le hk_tau).trans (by exact le_rfl)) (tau_le_log d)
  have hk1_log : ((k + 1 : ℕ) : ℝ) ≤ Real.log (d : ℝ) :=
    le_trans (by exact_mod_cast hk_tau) (tau_le_log d)
  have hXof_card : ∀ s ∈ S,
      δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ)) ≤ ((Xof s).card : ℝ) := by
    intro s hs
    obtain ⟨_, hY_adj, hY_gt⟩ := hY_spec s hs
    let B : Finset V := (G.neighborFinset s).filter fun w ↦
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)
    have hY_sub : Y s ⊆ Xof s ∪ insert v B := by
      intro u hu
      by_cases hu_next : G.edist v u = ((k + 1 : ℕ) : ℕ∞)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hu_next⟩)
      · refine Finset.mem_union_right _ ?_
        have hadj : G.Adj s u := hY_adj u hu
        have htri_u : G.edist v u ≤ ((k + 1 : ℕ) : ℕ∞) := by
          have h1 := G.edist_triangle (u := v) (v := s) (w := u)
          rwa [hS_dist s hs, G.edist_eq_one_iff_adj.mpr hadj, ← Nat.cast_add_one] at h1
        have htri_s : (k : ℕ∞) ≤ G.edist v u + 1 := by
          have h1 := G.edist_triangle (u := v) (v := u) (w := s)
          rwa [hS_dist s hs, G.edist_eq_one_iff_adj.mpr hadj.symm] at h1
        have hu_ne_top : G.edist v u ≠ ⊤ := by
          intro htop
          rw [htop] at htri_u
          exact absurd htri_u (by simp)
        obtain ⟨m, hm⟩ : ∃ m : ℕ, G.edist v u = (m : ℕ∞) := by
          cases h : G.edist v u with
          | top => exact absurd h hu_ne_top
          | coe m => exact ⟨m, rfl⟩
        have hm_le : m ≤ k := by
          rw [hm] at htri_u hu_next
          have h1 : m ≤ k + 1 := by exact_mod_cast htri_u
          have h2 : m ≠ k + 1 := by
            intro heq
            apply hu_next
            exact_mod_cast heq
          omega
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have huv : u = v := by
            rw [Nat.cast_zero, G.edist_eq_zero_iff] at hm
            exact hm.symm
          exact huv ▸ Finset.mem_insert_self v B
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_)
          exact ⟨(G.mem_neighborFinset s u).mpr hadj, m, hm_pos, hm_le, hm⟩
    have hB_card : (B.card : ℝ) ≤ C₁ * Real.log (d : ℝ) :=
      hback.card_le v hk1 hk_log (hS_dist s hs)
    have hcard_nat : (Y s).card ≤ (Xof s).card + (B.card + 1) := by
      calc
        (Y s).card ≤ (Xof s ∪ insert v B).card := Finset.card_le_card hY_sub
        _ ≤ (Xof s).card + (insert v B).card := Finset.card_union_le _ _
        _ ≤ (Xof s).card + (B.card + 1) := Nat.add_le_add_left (Finset.card_insert_le v B) _
    have hcard_real : ((Y s).card : ℝ) ≤ ((Xof s).card : ℝ) + ((B.card : ℝ) + 1) := by
      exact_mod_cast hcard_nat
    have hhalf : δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) =
        2 * (δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ))) := by ring
    have hC₁_bound : C₁ * Real.log (d : ℝ) + 1 ≤ δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hsum_low : (S.card : ℝ) * (δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ))) ≤
      ∑ s ∈ S, ((Xof s).card : ℝ) := by
    have hsum := Finset.sum_le_sum fun s hs ↦ hXof_card s hs
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hdouble : ∑ s ∈ S, ((Xof s).card : ℝ) ≤ (X.card : ℝ) * (C₁ * Real.log (d : ℝ)) := by
    have h1 : ∑ s ∈ S, (Xof s).card = ∑ s ∈ S, ∑ x ∈ X, if x ∈ Xof s then 1 else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsub : Xof s ⊆ X := Finset.subset_biUnion_of_mem Xof hs
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have h2 : ∑ s ∈ S, ∑ x ∈ X, (if x ∈ Xof s then 1 else 0) =
        ∑ x ∈ X, (S.filter fun s ↦ x ∈ Xof s).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    have h3 : ∀ x ∈ X, ((S.filter fun s ↦ x ∈ Xof s).card : ℝ) ≤ C₁ * Real.log (d : ℝ) := by
      intro x hx
      let Bx : Finset V := (G.neighborFinset x).filter fun w ↦
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 1 ∧ G.edist v w = (i : ℕ∞)
      have hsub_x : (S.filter fun s ↦ x ∈ Xof s) ⊆ Bx := by
        intro s hs
        rw [Finset.mem_filter] at hs
        have hx_Y : x ∈ Y s := (Finset.mem_filter.mp hs.2).1
        have hadj : G.Adj x s := ((hY_spec s hs.1).2.1 x hx_Y).symm
        exact Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset x s).mpr hadj, k, hk1, Nat.le_succ k, hS_dist s hs.1⟩
      have hcard_le : ((S.filter fun s ↦ x ∈ Xof s).card : ℝ) ≤ (Bx.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_x
      exact hcard_le.trans (hback.card_le v (Nat.succ_pos k) hk1_log (hX_dist x hx))
    have hsum_x : ∑ x ∈ X, ((S.filter fun s ↦ x ∈ Xof s).card : ℝ) ≤
        ∑ _x ∈ X, C₁ * Real.log (d : ℝ) := Finset.sum_le_sum h3
    have hcast12 : (∑ s ∈ S, ((Xof s).card : ℝ)) =
        ∑ x ∈ X, ((S.filter fun s ↦ x ∈ Xof s).card : ℝ) := by
      exact_mod_cast h1.trans h2
    rw [hcast12]
    exact hsum_x.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hC₁_pos : 0 < C₁ * Real.log (d : ℝ) := mul_pos (by linarith) hlog_pos
  refine ⟨X, hX_sub, hX_dist, ?_⟩
  have hdiv := (div_le_iff₀ hC₁_pos).mpr (hsum_low.trans hdouble)
  refine le_trans (le_of_eq ?_) hdiv
  have hC₁_ne : C₁ ≠ 0 := by linarith
  have hlog_ne : Real.log (d : ℝ) ≠ 0 := hlog_pos.ne'
  field_simp [hC₁_ne, hlog_ne]

private lemma key_lemma_general_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d t : ℕ} {C₁ δ : ℝ} {p : unitInterval} {ω : G.edgeSet → Bool}
    (hd : 8 ≤ d) (hδ : 0 < δ) (hC₁ : 1 ≤ C₁) (hback : HasLogBackwardDegree G d C₁)
    (ht2 : 2 ≤ t) (ht_tau : t ≤ tau d)
    (hdp : 2 * (C₁ * Real.log (d : ℝ) + 1) * Real.log (d : ℝ) ≤ δ * (d : ℝ) * (p : ℝ))
    (v : V) (hv : v ∈ pruneSet G d δ p ω t) :
    ∀ j : ℕ, 1 ≤ j → j ≤ t - 1 →
      ∃ S : Finset V,
        S ⊆ pruneSet G d δ p ω (t - j) ∧
        (∀ s ∈ S, G.edist v s = (j : ℕ∞)) ∧
        (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ j ≤ (S.card : ℝ) := by
  have hlog_ge : (2 : ℝ) ≤ Real.log (d : ℝ) :=
    le_trans (by exact_mod_cast two_le_tau_of_eight_le hd) (tau_le_log d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hdp_nonneg : 0 ≤ δ * (d : ℝ) * (p : ℝ) :=
    mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg d)) p.2.1
  intro j hj1 hj_le
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj1 with h1 | hgt1
    · have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨S₁, hS₁_sub, hS₁_adj, hS₁_card⟩ :=
        exists_first_sphere_subset_of_mem_pruneSet hd ht2 ht_tau hδ hv
      refine ⟨S₁, hS₁_sub, fun s hs ↦ ?_, ?_⟩
      · simpa using G.edist_eq_one_iff_adj.mpr (hS₁_adj s hs)
      · have hden_le : Real.log (d : ℝ) ≤ 2 * C₁ * (Real.log (d : ℝ)) ^ 2 := by
          have hmul : 1 ≤ 2 * C₁ * Real.log (d : ℝ) := by nlinarith
          have h := mul_le_mul_of_nonneg_right hmul hlog_pos.le
          nlinarith
        have hdiv_le : δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2) ≤
            δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) :=
          div_le_div_of_nonneg_left hdp_nonneg hlog_pos hden_le
        simpa using (hdiv_le.trans_lt hS₁_card).le
    · have hj_ge1 : 1 ≤ j := by omega
      have hj_lt : j ≤ t - 1 := Nat.le_of_succ_le hj_le
      obtain ⟨S, hS_sub, hS_dist, hS_card⟩ := ih hj_ge1 hj_lt
      have htj2 : 2 ≤ t - j := by omega
      have htj_tau : t - j ≤ tau d := le_trans (Nat.sub_le t j) ht_tau
      have hj1_tau : j + 1 ≤ tau d := le_trans hj_le (le_trans (Nat.sub_le t 1) ht_tau)
      obtain ⟨X, hX_sub, hX_dist, hX_card⟩ := helping_claim_general G hd hδ hC₁ hback
        htj2 htj_tau hj_ge1 hj1_tau hdp v S hS_sub hS_dist
      refine ⟨X, ?_, hX_dist, ?_⟩
      · simpa [Nat.sub_sub] using hX_sub
      · have hbase_nonneg :
            0 ≤ δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2) := by
          positivity
        calc
          (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ (j + 1)
              = (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ j *
                  (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) := pow_succ _ j
          _ ≤ (S.card : ℝ) *
                (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hS_card hbase_nonneg
          _ ≤ (X.card : ℝ) := hX_card

/-- **Generalized key lemma**: under `HasLogBackwardDegree G d C₁` (`1 ≤ C₁`), if
`v ∈ pruneSet G d δ p ω t` (`2 ≤ t ≤ tau d`), then there exists an independent set `X` at
extended distance `t - 1` from `v` lying in `pruneSet G d δ p ω 1` with
`|X| ≥ (δ * d * p / (2 * C₁ * (log d)^2)) ^ (t - 1) / (C₁ * log d + 1)`. -/
theorem key_lemma_general {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d t : ℕ} {C₁ δ : ℝ} {p : unitInterval} {ω : G.edgeSet → Bool}
    (hd : 8 ≤ d) (hδ : 0 < δ) (hC₁ : 1 ≤ C₁) (hback : HasLogBackwardDegree G d C₁)
    (ht2 : 2 ≤ t) (ht_tau : t ≤ tau d)
    (hdp : 2 * (C₁ * Real.log (d : ℝ) + 1) * Real.log (d : ℝ) ≤ δ * (d : ℝ) * (p : ℝ))
    (v : V) (hv : v ∈ pruneSet G d δ p ω t) :
    ∃ X : Finset V,
      (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) ∧
      (∀ x ∈ X, G.edist v x = ((t - 1 : ℕ) : ℕ∞)) ∧
      (∀ x ∈ X, x ∈ pruneSet G d δ p ω 1) ∧
      (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ (t - 1) /
          (C₁ * Real.log (d : ℝ) + 1) ≤
        (X.card : ℝ) := by
  classical
  obtain ⟨X', hX'_sub, hX'_dist, hX'_card⟩ :=
    key_lemma_general_aux G hd hδ hC₁ hback ht2 ht_tau hdp v hv (t - 1) (by omega) le_rfl
  have ht_sub : t - (t - 1) = 1 := by omega
  rw [ht_sub] at hX'_sub
  have hlog_pos : 0 < Real.log (d : ℝ) := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 8) hd
    exact Real.log_pos hd1
  let Δ : ℕ := Nat.floor (C₁ * Real.log (d : ℝ))
  have ht1_1 : 1 ≤ t - 1 := by omega
  have ht1_log : ((t - 1 : ℕ) : ℝ) ≤ Real.log (d : ℝ) :=
    le_trans (by exact_mod_cast le_trans (Nat.sub_le t 1) ht_tau) (tau_le_log d)
  have hdeg : ∀ x ∈ X', (G.neighborFinset x ∩ X').card ≤ Δ := by
    intro x hx
    let Bx : Finset V := (G.neighborFinset x).filter fun w ↦
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ t - 1 ∧ G.edist v w = (i : ℕ∞)
    have hsub : G.neighborFinset x ∩ X' ⊆ Bx := by
      intro w hw
      rw [Finset.mem_inter] at hw
      exact Finset.mem_filter.mpr ⟨hw.1, t - 1, ht1_1, le_rfl, hX'_dist w hw.2⟩
    have hBx : (Bx.card : ℝ) ≤ C₁ * Real.log (d : ℝ) :=
      hback.card_le v ht1_1 ht1_log (hX'_dist x hx)
    have hcard_real : ((G.neighborFinset x ∩ X').card : ℝ) ≤ C₁ * Real.log (d : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hBx
    exact Nat.le_floor hcard_real
  obtain ⟨X, hX_sub, hX_indep, hX_card⟩ :=
    exists_indepSet_of_forall_inter_card_le G X' Δ hdeg
  refine ⟨X, hX_indep, fun x hx ↦ hX'_dist x (hX_sub hx),
    fun x hx ↦ hX'_sub (hX_sub hx), ?_⟩
  have hΔ_le : (Δ : ℝ) ≤ C₁ * Real.log (d : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) hlog_pos.le)
  have hX'_le : (X'.card : ℝ) ≤ (C₁ * Real.log (d : ℝ) + 1) * (X.card : ℝ) := by
    have hnat : (X'.card : ℝ) ≤ ((Δ : ℝ) + 1) * (X.card : ℝ) := by exact_mod_cast hX_card
    exact hnat.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hden_pos : 0 < C₁ * Real.log (d : ℝ) + 1 := by positivity
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

end GeneralizedKeyLemma

/-! ### 4. Repaired Main Theorem -/

section MainTheorem

private lemma prob_pruneSet_one_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) {p : unitInterval}
    (hd : 8 ≤ d) (hlog1 : 1 ≤ Real.log (d : ℝ))
    (hL4 : 4 ≤ Real.sqrt (Real.sqrt (Real.log (d : ℝ))))
    (hp : (Real.log (d : ℝ)) ^ 5 / (d : ℝ) ≤ (p : ℝ)) (v : V) :
    let L := Real.sqrt (Real.sqrt (Real.log (d : ℝ)))
    (G.bondMeasure p).real {ω | v ∈ pruneSet G d L⁻¹ p ω 1} ≤
      Real.exp (-3 * (Real.log (d : ℝ)) ^ 2) := by
  intro L
  set δ : ℝ := L⁻¹
  have hL_pos : 0 < L := by linarith
  have hδ_pos : 0 < δ := inv_pos.mpr hL_pos
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hL2 : L ^ 2 = Real.sqrt (Real.log (d : ℝ)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hL4_eq : L ^ 4 = Real.log (d : ℝ) := by
    calc
      L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.log (d : ℝ))) ^ 2 := by rw [hL2]
      _ = Real.log (d : ℝ) := Real.sq_sqrt (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdp_ge : (Real.log (d : ℝ)) ^ 5 ≤ (d : ℝ) * (p : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hp hd_pos.le
    have hcalc : (d : ℝ) * ((Real.log (d : ℝ)) ^ 5 / (d : ℝ)) = (Real.log (d : ℝ)) ^ 5 :=
      mul_div_cancel₀ _ hd_pos.ne'
    linarith
  have hdp_pos : 0 < (d : ℝ) * (p : ℝ) :=
    lt_of_lt_of_le (pow_pos (by linarith) 5) hdp_ge
  have hτ2 : 2 ≤ tau d := two_le_tau_of_eight_le hd
  have hτ_pos : (0 : ℝ) < (tau d : ℝ) := by exact_mod_cast tau_pos_of_eight_le hd
  have hstep1_pos : 0 < deltaStep d δ 1 := by
    rw [deltaStep_def, Nat.cast_one, one_mul]
    exact div_pos hδ_pos hτ_pos
  have hstep1_le : deltaStep d δ 1 ≤ 1 / 2 := by
    rw [deltaStep_def, Nat.cast_one, one_mul]
    have hτ_real : (2 : ℝ) ≤ (tau d : ℝ) := by exact_mod_cast hτ2
    exact div_le_div₀ zero_le_one hδ_le1 (by norm_num) hτ_real
  set t : ℝ := deltaStep d δ 1 * ((d : ℝ) * (p : ℝ))
  have ht0 : 0 < t := mul_pos hstep1_pos hdp_pos
  have ht_le : t ≤ (d : ℝ) * (p : ℝ) / 2 := by
    calc
      t = deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) := rfl
      _ ≤ (1 / 2) * ((d : ℝ) * (p : ℝ)) := mul_le_mul_of_nonneg_right hstep1_le hdp_pos.le
      _ = (d : ℝ) * (p : ℝ) / 2 := by ring
  have hlaw : HasLaw (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).degree v)
      Bin(d, p) (G.bondMeasure p) := by
    simpa [hreg.degree_eq v] using bondDegree_hasLaw_binomial G p v
  have hset : {ω : G.edgeSet → Bool | v ∈ pruneSet G d δ p ω 1} =
      {ω : G.edgeSet → Bool | t < |((G.bondOpenGraph ω).degree v : ℝ) - (d : ℝ) * (p : ℝ)|} := by
    ext ω
    simp [mem_pruneSet_one, t]
  rw [hset, hlaw.measureReal_eq (p := fun k : ℕ ↦ t < |(k : ℝ) - (d : ℝ) * (p : ℝ)|)
    ((Set.to_countable _).measurableSet)]
  have hchern := chernoff_binomial_abs_sub_gt_le d p ht0 ht_le
  have hexp_ge : 4 * (Real.log (d : ℝ)) ^ 2 ≤ t ^ 2 / (3 * ((d : ℝ) * (p : ℝ))) := by
    have hstep1_ge : 1 / L ^ 5 ≤ deltaStep d δ 1 := by
      rw [deltaStep_def, Nat.cast_one, one_mul]
      have hdiv : δ / Real.log (d : ℝ) ≤ δ / (tau d : ℝ) :=
        div_le_div_of_nonneg_left hδ_pos.le hτ_pos (tau_le_log d)
      have heq : δ / Real.log (d : ℝ) = 1 / L ^ 5 := by
        dsimp [δ]
        rw [← hL4_eq]
        field_simp [hL_pos.ne']
      exact heq ▸ hdiv
    have hstep1_sq : 1 / L ^ 10 ≤ (deltaStep d δ 1) ^ 2 := by
      have h1 : (1 / L ^ 5) ^ 2 ≤ (deltaStep d δ 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hstep1_ge 2
      have h2 : (1 / L ^ 5) ^ 2 = 1 / L ^ 10 := by ring
      linarith
    have hdp_L : L ^ 20 ≤ (d : ℝ) * (p : ℝ) := by
      have hpow : (Real.log (d : ℝ)) ^ 5 = L ^ 20 := by
        rw [← hL4_eq]; ring
      exact hpow ▸ hdp_ge
    have hcalc : t ^ 2 / (3 * ((d : ℝ) * (p : ℝ))) =
        (deltaStep d δ 1) ^ 2 * ((d : ℝ) * (p : ℝ)) / 3 := by
      dsimp [t]
      field_simp [hdp_pos.ne']
    have hL_sq_12 : 12 ≤ L ^ 2 := by
      have h1 := mul_le_mul hL4 hL4 (by norm_num) (by linarith)
      linarith [sq L]
    have hmul_L : (deltaStep d δ 1) ^ 2 * ((d : ℝ) * (p : ℝ)) / 3 ≥ L ^ 10 / 3 := by
      have h1 : (1 / L ^ 10) * L ^ 20 ≤ (deltaStep d δ 1) ^ 2 * ((d : ℝ) * (p : ℝ)) :=
        mul_le_mul hstep1_sq hdp_L (by positivity) (by positivity)
      have h2 : (1 / L ^ 10) * L ^ 20 = L ^ 10 := by
        field_simp [hL_pos.ne']
      linarith
    have hL10 : 4 * (Real.log (d : ℝ)) ^ 2 ≤ L ^ 10 / 3 := by
      have hlog_sq : (Real.log (d : ℝ)) ^ 2 = L ^ 8 := by rw [← hL4_eq]; ring
      rw [hlog_sq]
      have hpow10 : L ^ 10 = L ^ 2 * L ^ 8 := by ring
      rw [hpow10]
      have h1 : 12 * L ^ 8 ≤ L ^ 2 * L ^ 8 :=
        mul_le_mul_of_nonneg_right hL_sq_12 (by positivity)
      linarith
    linarith
  have htwo_le : 2 ≤ Real.exp ((Real.log (d : ℝ)) ^ 2) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq1 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := one_le_pow₀ hlog1
    exact h1.trans (Real.exp_le_exp.mpr hsq1)
  have hexp_le : Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) ≤
      Real.exp (-4 * (Real.log (d : ℝ)) ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  calc
    Bin(d, p).real {k : ℕ | t < |(k : ℝ) - (d : ℝ) * (p : ℝ)|}
        ≤ 2 * Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) := hchern
    _ ≤ Real.exp ((Real.log (d : ℝ)) ^ 2) * Real.exp (-4 * (Real.log (d : ℝ)) ^ 2) :=
        mul_le_mul htwo_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-3 * (Real.log (d : ℝ)) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma prob_pruneSet_ge_two_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d t : ℕ} {C₁ δ : ℝ} {p : unitInterval}
    (hreg : G.IsRegularOfDegree d) (hd : 8 ≤ d) (hδ : 0 < δ) (hC₁ : 1 ≤ C₁)
    (hback : HasLogBackwardDegree G d C₁) (ht2 : 2 ≤ t) (ht_tau : t ≤ tau d)
    (hdp : 2 * (C₁ * Real.log (d : ℝ) + 1) * Real.log (d : ℝ) ≤ δ * (d : ℝ) * (p : ℝ))
    (hA1 : ∀ x : V,
      (G.bondMeasure p).real {ω | x ∈ pruneSet G d δ p ω 1} ≤
        Real.exp (-3 * (Real.log (d : ℝ)) ^ 2))
    (v : V) :
    let r := Nat.ceil
      ((δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ (t - 1) /
        (C₁ * Real.log (d : ℝ) + 1))
    (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω t} ≤
      Real.exp (-2 * (r : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
  classical
  intro r
  let ℐ : Finset (Finset V) := ((edistSphere G v (t - 1)).powersetCard r).filter
    fun X ↦ ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y
  have hcover : {ω : G.edgeSet → Bool | v ∈ pruneSet G d δ p ω t} ⊆
      ⋃ X ∈ ℐ, ⋂ x ∈ X, {ω : G.edgeSet → Bool | x ∈ pruneSet G d δ p ω 1} := by
    intro ω hω
    obtain ⟨X₀, hX₀_indep, hX₀_dist, hX₀_A1, hX₀_card⟩ :=
      key_lemma_general G hd hδ hC₁ hback ht2 ht_tau hdp v hω
    have hr_le : r ≤ X₀.card := Nat.ceil_le.mpr hX₀_card
    obtain ⟨X, hX_sub, hX_card⟩ := Finset.exists_subset_card_eq hr_le
    have hX_sphere : X ⊆ edistSphere G v (t - 1) := fun x hx ↦
      (mem_edistSphere G v (t - 1)).mpr (hX₀_dist x (hX_sub hx))
    have hX_mem : X ∈ ℐ := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hX_sphere, hX_card⟩,
        fun x hx y hy ↦ hX₀_indep x (hX_sub hx) y (hX_sub hy)⟩
    refine Set.mem_iUnion₂.mpr ⟨X, hX_mem, ?_⟩
    exact Set.mem_iInter₂.mpr fun x hx ↦ hX₀_A1 x (hX_sub hx)
  have hterm : ∀ X ∈ ℐ,
      (G.bondMeasure p).real (⋂ x ∈ X, {ω : G.edgeSet → Bool | x ∈ pruneSet G d δ p ω 1}) ≤
        Real.exp (-3 * (r : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
    intro X hX
    have hX_mem := Finset.mem_filter.mp hX
    have hX_card : X.card = r := (Finset.mem_powersetCard.mp hX_mem.1).2
    have hX_indep : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y := hX_mem.2
    have hindep := iIndepFun_bondDegree_of_pairwise_not_adj G p hX_indep
    let S₁ : Set ℕ :=
      {k : ℕ | deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) < |(k : ℝ) - (d : ℝ) * (p : ℝ)|}
    have heq_set : (⋂ x ∈ X, {ω : G.edgeSet → Bool | x ∈ pruneSet G d δ p ω 1}) =
        ⋂ x ∈ (Finset.univ : Finset X),
          (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).degree x.1) ⁻¹' S₁ := by
      ext ω
      simp [S₁, mem_pruneSet_one]
    rw [heq_set, measureReal_def]
    have hmeas_prod := hindep.measure_inter_preimage_eq_mul (Finset.univ : Finset X)
      (sets := fun _ ↦ S₁) (fun _ _ ↦ (Set.to_countable S₁).measurableSet)
    rw [hmeas_prod, ENNReal.toReal_prod]
    have hprod_le :
        (∏ x : X, (G.bondMeasure p
          ((fun ω ↦ (G.bondOpenGraph ω).degree x.1) ⁻¹' S₁)).toReal) ≤
          ∏ _x : X, Real.exp (-3 * (Real.log (d : ℝ)) ^ 2) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun x _ ↦ ?_
      have heq_x : (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).degree x.1) ⁻¹' S₁ =
          {ω : G.edgeSet → Bool | x.1 ∈ pruneSet G d δ p ω 1} := by
        ext ω; simp [S₁, mem_pruneSet_one]
      rw [← measureReal_def, heq_x]
      exact hA1 x.1
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hX_card, ← Real.exp_nat_mul]
    congr 1
    ring
  have hlog_pos : 0 < Real.log (d : ℝ) := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 8) hd
    exact Real.log_pos hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hℐ_card : (ℐ.card : ℝ) ≤ Real.exp ((r : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
    have h1 : ℐ.card ≤ ((edistSphere G v (t - 1)).powersetCard r).card :=
      Finset.card_filter_le _ _
    have h2 : ((edistSphere G v (t - 1)).powersetCard r).card =
        (edistSphere G v (t - 1)).card.choose r := Finset.card_powersetCard _ _
    have h3 : (edistSphere G v (t - 1)).card.choose r ≤ (edistSphere G v (t - 1)).card ^ r :=
      Nat.choose_le_pow _ _
    have h4 : (edistSphere G v (t - 1)).card ^ r ≤ (d ^ (t - 1)) ^ r :=
      Nat.pow_le_pow_left (card_edistSphere_le_pow G hreg v (t - 1)) r
    have hnat : ℐ.card ≤ (d ^ (t - 1)) ^ r := h1.trans (h2 ▸ h3.trans h4)
    have hreal : (ℐ.card : ℝ) ≤ (((d : ℝ) ^ (t - 1)) ^ r) := by exact_mod_cast hnat
    have hexp_d : ((d : ℝ) ^ (t - 1)) ^ r =
        Real.exp ((r : ℝ) * ((t - 1 : ℕ) : ℝ) * Real.log (d : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hd_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring
    have ht1_log : ((t - 1 : ℕ) : ℝ) ≤ Real.log (d : ℝ) :=
      le_trans (by exact_mod_cast le_trans (Nat.sub_le t 1) ht_tau) (tau_le_log d)
    have hexp_bound : (r : ℝ) * ((t - 1 : ℕ) : ℝ) * Real.log (d : ℝ) ≤
        (r : ℝ) * (Real.log (d : ℝ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left ht1_log (Nat.cast_nonneg r)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlog_pos.le
      linarith [sq (Real.log (d : ℝ))]
    exact hreal.trans (hexp_d ▸ Real.exp_le_exp.mpr hexp_bound)
  calc
    (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω t}
        ≤ (G.bondMeasure p).real
            (⋃ X ∈ ℐ, ⋂ x ∈ X, {ω | x ∈ pruneSet G d δ p ω 1}) :=
          measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ X ∈ ℐ, (G.bondMeasure p).real (⋂ x ∈ X, {ω | x ∈ pruneSet G d δ p ω 1}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _X ∈ ℐ, Real.exp (-3 * (r : ℝ) * (Real.log (d : ℝ)) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (ℐ.card : ℝ) * Real.exp (-3 * (r : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp ((r : ℝ) * (Real.log (d : ℝ)) ^ 2) *
          Real.exp (-3 * (r : ℝ) * (Real.log (d : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hℐ_card (Real.exp_pos _).le
    _ = Real.exp (-2 * (r : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Repaired Theorem**: for `C₀, K ≥ 0` and `ε, η > 0`, there exists
`d₀ : ℕ` such that for every `d`-regular finite graph `G` with `d ≥ d₀`,
`HasLogBackwardDegree G d C₀`, and `(Fintype.card V : ℝ) ≤ Real.exp (K * d)`, bond percolation at
`p ≥ (log d)^5 / d` produces with probability at least `1 - η` an induced subgraph on a vertex
subset `S` of size at least `(1 - ε) * |V|` whose vertex degrees all lie within `ε * dp` of
`dp`. -/
theorem general_nearly_regular_subgraph {C₀ K : ℝ} (_hC₀ : 0 ≤ C₀) (_hK : 0 ≤ K)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ) (p : unitInterval),
      d₀ ≤ d →
      G.IsRegularOfDegree d →
      HasLogBackwardDegree G d C₀ →
      (Fintype.card V : ℝ) ≤ Real.exp (K * (d : ℝ)) →
      (Real.log (d : ℝ)) ^ 5 / (d : ℝ) ≤ (p : ℝ) →
      1 - η ≤ (G.bondMeasure p).real
        {ω : G.edgeSet → Bool | ∃ S : Finset V,
          (1 - ε) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
          ∀ v : S,
            |1 - (((G.bondOpenGraph ω).induce (S : Set V)).degree v : ℝ) /
              ((d : ℝ) * (p : ℝ))| ≤ ε} := by
  classical
  set C₁ : ℝ := max C₀ 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := by linarith
  have hC₀_le : C₀ ≤ C₁ := le_max_left _ _
  set M : ℝ := max (max 8 (K + 1)) (max ((max (ε⁻¹) 4) ^ 4) ((2 * (C₁ + 1)) ^ 4))
  set d₀ : ℕ := Nat.ceil (max (Real.exp M) (max (2 / (ε * η)) (2 / η)))
  refine ⟨d₀, fun {V} _ G _ d p hd₀ hreg hback0 hV_exp hp ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hV_pos
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have huniv : {ω : G.edgeSet → Bool | ∃ S : Finset V,
        (1 - ε) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
        ∀ v : S,
          |1 - (((G.bondOpenGraph ω).induce (S : Set V)).degree v : ℝ) /
            ((d : ℝ) * (p : ℝ))| ≤ ε} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨∅, by simp, fun v ↦ False.elim (hEmpty.false v.1)⟩
    rw [huniv, MeasureTheory.probReal_univ]
    linarith
  · have hV_pos_r : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV_pos
    have hd_ge_ceil : max (Real.exp M) (max (2 / (ε * η)) (2 / η)) ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hd₀)
    have hd_expM : Real.exp M ≤ (d : ℝ) := (le_max_left _ _).trans hd_ge_ceil
    have hd_markov : 2 / (ε * η) ≤ (d : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hd_ge_ceil)
    have hd_eta : 2 / η ≤ (d : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hd_ge_ceil)
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hd_expM
    have hlog_geM : M ≤ Real.log (d : ℝ) := (Real.le_log_iff_exp_le hd_pos).mpr hd_expM
    have hlog_ge8 : 8 ≤ Real.log (d : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hlog_geM
    have hK_log : K + 1 ≤ Real.log (d : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hlog_geM
    have hmax4_log : (max (ε⁻¹) 4) ^ 4 ≤ Real.log (d : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_geM
    have hC4_log : (2 * (C₁ + 1)) ^ 4 ≤ Real.log (d : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_geM
    have hlog1 : 1 ≤ Real.log (d : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
    have hlog_le_d : Real.log (d : ℝ) ≤ (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hd_pos]
    have hd8 : 8 ≤ d := by
      have : (8 : ℝ) ≤ (d : ℝ) := hlog_ge8.trans hlog_le_d
      exact_mod_cast this
    have hK_d : K + 1 ≤ (d : ℝ) := hK_log.trans hlog_le_d
    have hτ6 : 6 ≤ tau d := by
      rw [tau_def]
      exact Nat.le_floor (by exact_mod_cast (by linarith : (6 : ℝ) ≤ Real.log (d : ℝ)))
    have hτ2 : 2 ≤ tau d := le_trans (by decide : 2 ≤ 6) hτ6
    have hexp2_log : Real.exp 2 ≤ Real.log (d : ℝ) := by
      have hexp : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        nlinarith
      exact hexp.le.trans hlog_ge8
    set L : ℝ := Real.sqrt (Real.sqrt (Real.log (d : ℝ)))
    set δ : ℝ := L⁻¹
    have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
    have hL2_eq : L ^ 2 = Real.sqrt (Real.log (d : ℝ)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hL4_eq : L ^ 4 = Real.log (d : ℝ) := by
      calc
        L ^ 4 = (L ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (Real.log (d : ℝ))) ^ 2 := by rw [hL2_eq]
        _ = Real.log (d : ℝ) := Real.sq_sqrt hlog_pos.le
    have hmax_le_L : max (ε⁻¹) 4 ≤ L :=
      le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hL_nonneg (hL4_eq.symm ▸ hmax4_log)
    have hC_le_L : 2 * (C₁ + 1) ≤ L :=
      le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hL_nonneg (hL4_eq.symm ▸ hC4_log)
    have hL4 : 4 ≤ L := (le_max_right _ _).trans hmax_le_L
    have hL_pos : 0 < L := by linarith
    have hδ_pos : 0 < δ := inv_pos.mpr hL_pos
    have hδ_le_eps : δ ≤ ε := by
      have h1 : ε⁻¹ ≤ L := (le_max_left _ _).trans hmax_le_L
      calc
        δ = L⁻¹ := rfl
        _ ≤ (ε⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hε) h1
        _ = ε := inv_inv ε
    have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hback : HasLogBackwardDegree G d C₁ := hback0.mono hC₀_le
    have hdp_ge : (Real.log (d : ℝ)) ^ 5 ≤ (d : ℝ) * (p : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hp hd_pos.le
      have hcalc : (d : ℝ) * ((Real.log (d : ℝ)) ^ 5 / (d : ℝ)) = (Real.log (d : ℝ)) ^ 5 :=
        mul_div_cancel₀ _ hd_pos.ne'
      linarith
    have hdp_pos : 0 < (d : ℝ) * (p : ℝ) :=
      lt_of_lt_of_le (pow_pos hlog_pos 5) hdp_ge
    have hdp_L : L ^ 20 ≤ (d : ℝ) * (p : ℝ) := by
      have hpow : (Real.log (d : ℝ)) ^ 5 = L ^ 20 := by rw [← hL4_eq]; ring
      exact hpow ▸ hdp_ge
    have hdp_key : 2 * (C₁ * Real.log (d : ℝ) + 1) * Real.log (d : ℝ) ≤ δ * (d : ℝ) * (p : ℝ) := by
      have hC_mul : C₁ * L ^ 4 + 1 ≤ (C₁ + 1) * L ^ 4 := by
        have h1 : (1 : ℝ) ≤ L ^ 4 := by rw [hL4_eq]; exact hlog1
        linarith
      have hL_pow : 2 * (C₁ + 1) ≤ L ^ 11 := by
        have h1 : L ≤ L ^ 11 := le_self_pow₀ (by linarith) (by decide : 11 ≠ 0)
        exact hC_le_L.trans h1
      have h_lhs : 2 * (C₁ * Real.log (d : ℝ) + 1) * Real.log (d : ℝ) ≤ L ^ 19 := by
        rw [← hL4_eq]
        calc
          2 * (C₁ * L ^ 4 + 1) * L ^ 4 ≤ 2 * ((C₁ + 1) * L ^ 4) * L ^ 4 := by
            gcongr
          _ = (2 * (C₁ + 1)) * L ^ 8 := by ring
          _ ≤ L ^ 11 * L ^ 8 := mul_le_mul_of_nonneg_right hL_pow (pow_nonneg hL_nonneg 8)
          _ = L ^ 19 := by ring
      have h_rhs : L ^ 19 ≤ δ * (d : ℝ) * (p : ℝ) := by
        have h1 : δ * L ^ 20 ≤ δ * ((d : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hdp_L hδ_pos.le
        have h2 : δ * L ^ 20 = L ^ 19 := by
          dsimp [δ]; field_simp [hL_pos.ne']
        linarith
      exact h_lhs.trans h_rhs
    have hbase_ge : L ^ 9 ≤ δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2) := by
      have h2C₁ : 2 * C₁ ≤ L := by linarith
      have h_num : L ^ 19 ≤ δ * (d : ℝ) * (p : ℝ) := by
        have h1 : δ * L ^ 20 ≤ δ * ((d : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hdp_L hδ_pos.le
        have h2 : δ * L ^ 20 = L ^ 19 := by
          dsimp [δ]; field_simp [hL_pos.ne']
        linarith
      have h_den : 2 * C₁ * (Real.log (d : ℝ)) ^ 2 ≤ L ^ 9 := by
        have hsq : (Real.log (d : ℝ)) ^ 2 = L ^ 8 := by rw [← hL4_eq]; ring
        rw [hsq]
        have h1 := mul_le_mul_of_nonneg_right h2C₁ (pow_nonneg hL_nonneg 8)
        linarith [show L * L ^ 8 = L ^ 9 by ring]
      have hL9_L19 : L ^ 9 ≤ L ^ 19 / L ^ 9 := by
        have h1 : L ^ 9 * L ^ 9 = L ^ 18 := by ring
        have h2 : L ^ 18 ≤ L ^ 19 := by
          have : L ^ 18 * 1 ≤ L ^ 18 * L :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hL_nonneg 18)
          linarith
        exact (le_div_iff₀ (pow_pos hL_pos 9)).mpr (by linarith)
      have hden_pos : 0 < 2 * C₁ * (Real.log (d : ℝ)) ^ 2 :=
        mul_pos (mul_pos (by norm_num) hC₁_pos) (sq_pos_of_pos hlog_pos)
      have h_num_nonneg : 0 ≤ δ * (d : ℝ) * (p : ℝ) :=
        mul_nonneg (mul_nonneg hδ_pos.le hd_pos.le) p.2.1
      exact hL9_L19.trans (div_le_div₀ h_num_nonneg h_num hden_pos h_den)
    have hA1 : ∀ x : V,
        (G.bondMeasure p).real {ω | x ∈ pruneSet G d δ p ω 1} ≤
          Real.exp (-3 * (Real.log (d : ℝ)) ^ 2) :=
      prob_pruneSet_one_le G hreg hd8 hlog1 hL4 hp
    let rOf : ℕ → ℕ := fun t ↦ Nat.ceil
      ((δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ (t - 1) /
        (C₁ * Real.log (d : ℝ) + 1))
    have hC₁_log_den_pos : 0 < C₁ * Real.log (d : ℝ) + 1 := by
      have : 0 ≤ C₁ * Real.log (d : ℝ) := mul_nonneg hC₁_pos.le hlog_pos.le
      linarith
    have hbase_nonneg :
        0 ≤ δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg hδ_pos.le hd_pos.le) p.2.1)
        (mul_nonneg (mul_pos (by norm_num) hC₁_pos).le (sq_nonneg _))
    have hden_le : C₁ * Real.log (d : ℝ) + 1 ≤ L ^ 5 := by
      have h1 : 1 ≤ L ^ 4 := by rw [hL4_eq]; exact hlog1
      have h2 : C₁ + 1 ≤ L := by linarith
      calc
        C₁ * Real.log (d : ℝ) + 1 = C₁ * L ^ 4 + 1 := by rw [hL4_eq]
        _ ≤ (C₁ + 1) * L ^ 4 := by linarith
        _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hL_nonneg 4)
        _ = L ^ 5 := by ring
    have hrOf_ge1 : ∀ t, 2 ≤ t → 1 ≤ rOf t := fun t ht2 ↦ by
      apply Nat.one_le_ceil_iff.mpr
      have hpow_ge : L ^ 9 ≤
          (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ (t - 1) := by
        have h1 : L ^ 9 ≤ (L ^ 9) ^ (t - 1) := by
          have hL9_ge1 : 1 ≤ L ^ 9 := one_le_pow₀ (by linarith)
          exact le_self_pow₀ hL9_ge1 (by omega : t - 1 ≠ 0)
        exact h1.trans (pow_le_pow_left₀ (pow_nonneg hL_nonneg 9) hbase_ge (t - 1))
      have hfrac_pos : 0 < L ^ 9 / L ^ 5 := div_pos (pow_pos hL_pos 9) (pow_pos hL_pos 5)
      exact lt_of_lt_of_le hfrac_pos
        (div_le_div₀ (pow_nonneg hbase_nonneg _) hpow_ge hC₁_log_den_pos hden_le)
    have hlog_le_sq : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 :=
      le_self_pow₀ hlog1 (by decide : 2 ≠ 0)
    have hprob_all : ∀ t ∈ Finset.Icc 1 (tau d), ∀ v : V,
        (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω t} ≤ 1 / (d : ℝ) ^ 2 := by
      intro t ht v
      have ht_mem := Finset.mem_Icc.mp ht
      have hexp_d2 : Real.exp (-2 * Real.log (d : ℝ)) = 1 / (d : ℝ) ^ 2 := by
        rw [show (-2 * Real.log (d : ℝ)) = -(2 * Real.log (d : ℝ)) by ring, Real.exp_neg,
          show (2 * Real.log (d : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hd_pos, one_div]
      rw [← hexp_d2]
      rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_gt1
      · refine (hA1 v).trans (Real.exp_le_exp.mpr ?_)
        linarith
      · have ht2 : 2 ≤ t := ht_gt1
        have hprob_t := prob_pruneSet_ge_two_le G hreg hd8 hδ_pos hC₁_ge1 hback ht2 ht_mem.2
          hdp_key hA1 v
        refine hprob_t.trans (Real.exp_le_exp.mpr ?_)
        have hr1 : (1 : ℝ) ≤ (rOf t : ℝ) := by exact_mod_cast hrOf_ge1 t ht2
        have hmul : Real.log (d : ℝ) ≤ (rOf t : ℝ) * (Real.log (d : ℝ)) ^ 2 := by
          simpa [one_mul] using mul_le_mul hr1 hlog_le_sq hlog_pos.le (Nat.cast_nonneg _)
        linarith
    have hτ_r : Real.exp (-2 * (rOf (tau d) : ℝ) * (Real.log (d : ℝ)) ^ 2) ≤
        Real.exp (-((K + 1) * (d : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hnum_ge : L ^ (9 * (tau d - 1)) ≤
          (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ (tau d - 1) := by
        have h1 := pow_le_pow_left₀ (pow_nonneg hL_nonneg 9) hbase_ge (tau d - 1)
        rwa [← pow_mul] at h1
      have hpow_exp : 5 + 8 * (tau d - 1) ≤ 9 * (tau d - 1) := by omega
      have hL_pow : L ^ (5 + 8 * (tau d - 1)) ≤ L ^ (9 * (tau d - 1)) :=
        pow_le_pow_right₀ (by linarith) hpow_exp
      have hL8_ge : (d : ℝ) ^ 2 ≤ L ^ (8 * (tau d - 1)) := by
        have hexp_d : (d : ℝ) ^ 2 = Real.exp (2 * Real.log (d : ℝ)) := by
          conv_lhs => rw [← Real.exp_log hd_pos]
          rw [← Real.exp_nat_mul]
          norm_num
        have hlog_tau : 2 * Real.log (d : ℝ) ≤ 4 * ((tau d - 1 : ℕ) : ℝ) := by
          have h1 : Real.log (d : ℝ) < (tau d : ℝ) + 1 := log_lt_tau_add_one d
          have h2 : (tau d : ℝ) + 1 ≤ 2 * ((tau d - 1 : ℕ) : ℝ) := by
            have hcast : ((tau d - 1 : ℕ) : ℝ) = (tau d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ tau d), Nat.cast_one]
            have hτ3 : (3 : ℝ) ≤ (tau d : ℝ) := by exact_mod_cast (by omega : 3 ≤ tau d)
            linarith
          linarith
        have hexp_pow : Real.exp (4 * ((tau d - 1 : ℕ) : ℝ)) =
            (Real.exp 2) ^ (2 * (tau d - 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        have hpow_log : (Real.exp 2) ^ (2 * (tau d - 1)) ≤
            (Real.log (d : ℝ)) ^ (2 * (tau d - 1)) :=
          pow_le_pow_left₀ (Real.exp_pos 2).le hexp2_log _
        have hL8_eq : (Real.log (d : ℝ)) ^ (2 * (tau d - 1)) = L ^ (8 * (tau d - 1)) := by
          rw [← hL4_eq, ← pow_mul]
          congr 1
          ring
        exact hexp_d ▸ (Real.exp_le_exp.mpr hlog_tau).trans (hexp_pow ▸ hL8_eq ▸ hpow_log)
      have hr_ge_d2 : (d : ℝ) ^ 2 ≤ (rOf (tau d) : ℝ) := by
        have h1 : L ^ (8 * (tau d - 1)) ≤ L ^ (9 * (tau d - 1)) / L ^ 5 := by
          rw [le_div_iff₀ (pow_pos hL_pos 5)]
          calc
            L ^ (8 * (tau d - 1)) * L ^ 5 = L ^ (5 + 8 * (tau d - 1)) := by
              rw [← pow_add]; ring_nf
            _ ≤ L ^ (9 * (tau d - 1)) := hL_pow
        have h2 : L ^ (9 * (tau d - 1)) / L ^ 5 ≤
            (δ * (d : ℝ) * (p : ℝ) / (2 * C₁ * (Real.log (d : ℝ)) ^ 2)) ^ (tau d - 1) /
              (C₁ * Real.log (d : ℝ) + 1) :=
          div_le_div₀ (pow_nonneg hbase_nonneg _) hnum_ge hC₁_log_den_pos hden_le
        exact (hL8_ge.trans (h1.trans h2)).trans (Nat.le_ceil _)
      have hKd : (K + 1) * (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_d hd_pos.le
        linarith [sq (d : ℝ)]
      have hlog_sq1 : 1 ≤ (Real.log (d : ℝ)) ^ 2 := one_le_pow₀ hlog1
      have hmul : (K + 1) * (d : ℝ) ≤ 2 * (rOf (tau d) : ℝ) * (Real.log (d : ℝ)) ^ 2 := by
        have h1 : (K + 1) * (d : ℝ) ≤ (rOf (tau d) : ℝ) := hKd.trans hr_ge_d2
        have h2 : (rOf (tau d) : ℝ) ≤ 2 * (rOf (tau d) : ℝ) * (Real.log (d : ℝ)) ^ 2 := by
          have h2sq : (1 : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 2 := by linarith
          calc
            (rOf (tau d) : ℝ) = (rOf (tau d) : ℝ) * 1 := (mul_one _).symm
            _ ≤ (rOf (tau d) : ℝ) * (2 * (Real.log (d : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left h2sq (Nat.cast_nonneg _)
            _ = 2 * (rOf (tau d) : ℝ) * (Real.log (d : ℝ)) ^ 2 := by ring
        exact h1.trans h2
      linarith
    let Bad₁ : Set (G.edgeSet → Bool) :=
      {ω | ε * (Fintype.card V : ℝ) ≤ ((totalPruned G d δ p ω).card : ℝ)}
    let Bad₂ : Set (G.edgeSet → Bool) :=
      {ω | (pruneSet G d δ p ω (tau d)).Nonempty}
    have hBad₁ : (G.bondMeasure p).real Bad₁ ≤ η / 2 := by
      let f : (G.edgeSet → Bool) → ℝ := fun ω ↦ ((totalPruned G d δ p ω).card : ℝ)
      have hf_exp : ∫ ω, f ω ∂G.bondMeasure p ≤ (Fintype.card V : ℝ) / (d : ℝ) := by
        have hpt : ∀ ω : G.edgeSet → Bool, f ω ≤ ∑ v : V, ∑ t ∈ Finset.Icc 1 (tau d),
            if v ∈ pruneSet G d δ p ω t then (1 : ℝ) else 0 := by
          intro ω
          dsimp [f]
          have hcard : ((totalPruned G d δ p ω).card : ℝ) =
              ∑ v : V, if v ∈ totalPruned G d δ p ω then (1 : ℝ) else 0 := by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hcard]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs with hv
          · obtain ⟨t, ht, hvt⟩ := (mem_totalPruned G d δ p ω).mp hv
            have hle := Finset.single_le_sum
              (f := fun t ↦ if v ∈ pruneSet G d δ p ω t then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) ht
            simpa [hvt] using hle
          · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        have hint_le : ∫ ω, f ω ∂G.bondMeasure p ≤
            ∑ v : V, ∑ t ∈ Finset.Icc 1 (tau d),
              (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω t} := by
          have hmono := integral_mono (μ := G.bondMeasure p)
            Integrable.of_finite Integrable.of_finite hpt
          refine hmono.trans_eq ?_
          rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hm : MeasurableSet {ω : G.edgeSet → Bool | v ∈ pruneSet G d δ p ω t} := by
            rw [MeasurableSet, measurableSpace_pi_bool_eq_top]; trivial
          have hind : (fun ω : G.edgeSet → Bool ↦
              if v ∈ pruneSet G d δ p ω t then (1 : ℝ) else 0) =
              {ω : G.edgeSet → Bool | v ∈ pruneSet G d δ p ω t}.indicator 1 := by
            ext ω; simp [Set.indicator]
          rw [hind, integral_indicator_one hm]
        have hsum_bound : ∑ v : V, ∑ t ∈ Finset.Icc 1 (tau d),
            (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω t} ≤
            (Fintype.card V : ℝ) * (tau d : ℝ) * (1 / (d : ℝ) ^ 2) := by
          calc
            ∑ v : V, ∑ t ∈ Finset.Icc 1 (tau d),
                (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω t}
                ≤ ∑ _v : V, ∑ _t ∈ Finset.Icc 1 (tau d), (1 / (d : ℝ) ^ 2) :=
              Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun t ht ↦ hprob_all t ht v
            _ = (Fintype.card V : ℝ) * (tau d : ℝ) * (1 / (d : ℝ) ^ 2) := by
              simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_assoc]
        have hτ_le_d : (tau d : ℝ) ≤ (d : ℝ) := (tau_le_log d).trans hlog_le_d
        have hcalc : (Fintype.card V : ℝ) * (tau d : ℝ) * (1 / (d : ℝ) ^ 2) ≤
            (Fintype.card V : ℝ) / (d : ℝ) := by
          have h1 : (tau d : ℝ) * (1 / (d : ℝ) ^ 2) ≤ (d : ℝ) * (1 / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hτ_le_d (by positivity)
          have h2 : (d : ℝ) * (1 / (d : ℝ) ^ 2) = 1 / (d : ℝ) := by
            field_simp [hd_pos.ne']
          have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hV_pos_r.le
          linarith [show (Fintype.card V : ℝ) * (1 / (d : ℝ)) = (Fintype.card V : ℝ) / (d : ℝ)
            by ring]
        exact hint_le.trans (hsum_bound.trans hcalc)
      have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (μ := G.bondMeasure p) (f := f) (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
        Integrable.of_finite (ε * (Fintype.card V : ℝ))
      have hle_div : (G.bondMeasure p).real Bad₁ ≤ 1 / (ε * (d : ℝ)) := by
        have hmul : (ε * (Fintype.card V : ℝ)) * (G.bondMeasure p).real Bad₁ ≤
            (Fintype.card V : ℝ) / (d : ℝ) := hmarkov.trans hf_exp
        rw [le_div_iff₀ (by positivity)]
        have h1 : (G.bondMeasure p).real Bad₁ * (ε * (d : ℝ)) * (Fintype.card V : ℝ) =
            (d : ℝ) * ((ε * (Fintype.card V : ℝ)) * (G.bondMeasure p).real Bad₁) := by ring
        have h2 : (d : ℝ) * ((Fintype.card V : ℝ) / (d : ℝ)) = (Fintype.card V : ℝ) :=
          mul_div_cancel₀ _ hd_pos.ne'
        have h3 : (G.bondMeasure p).real Bad₁ * (ε * (d : ℝ)) * (Fintype.card V : ℝ) ≤
            1 * (Fintype.card V : ℝ) := by
          calc
            _ = (d : ℝ) * ((ε * (Fintype.card V : ℝ)) * (G.bondMeasure p).real Bad₁) := h1
            _ ≤ (d : ℝ) * ((Fintype.card V : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul hd_pos.le
            _ = 1 * (Fintype.card V : ℝ) := by linarith
        exact le_of_mul_le_mul_right h3 hV_pos_r
      have h1_le_eta : 1 / (ε * (d : ℝ)) ≤ η / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 := mul_le_mul_of_nonneg_left hd_markov (by positivity : 0 ≤ ε * η)
        have h2 : ε * η * (2 / (ε * η)) = 2 := by field_simp [hε.ne', hη.ne']
        linarith
      exact hle_div.trans h1_le_eta
    have hBad₂ : (G.bondMeasure p).real Bad₂ ≤ η / 2 := by
      have hsub : Bad₂ ⊆ ⋃ v ∈ (Finset.univ : Finset V),
          {ω : G.edgeSet → Bool | v ∈ pruneSet G d δ p ω (tau d)} := by
        intro ω hω
        obtain ⟨v, hv⟩ := hω
        exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_univ v, hv⟩
      have hterm : ∀ v : V,
          (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω (tau d)} ≤
            Real.exp (-((K + 1) * (d : ℝ))) := fun v ↦
        (prob_pruneSet_ge_two_le G hreg hd8 hδ_pos hC₁_ge1 hback hτ2 le_rfl hdp_key hA1 v).trans
          hτ_r
      have hexp_d_le : Real.exp (-(d : ℝ)) ≤ η / 2 := by
        have h1 : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := Real.add_one_le_exp (d : ℝ)
        have hexp_inv : Real.exp (-(d : ℝ)) ≤ 1 / (d : ℝ) := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) hd_pos]
          linarith
        have h1_d : 1 / (d : ℝ) ≤ η / 2 := by
          rw [div_le_div_iff₀ hd_pos (by norm_num)]
          have h2 := mul_le_mul_of_nonneg_left hd_eta hη.le
          have h3 : η * (2 / η) = 2 := by field_simp [hη.ne']
          linarith
        exact hexp_inv.trans h1_d
      calc
        (G.bondMeasure p).real Bad₂
            ≤ (G.bondMeasure p).real (⋃ v ∈ (Finset.univ : Finset V),
                {ω | v ∈ pruneSet G d δ p ω (tau d)}) :=
              measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ v : V, (G.bondMeasure p).real {ω | v ∈ pruneSet G d δ p ω (tau d)} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _v : V, Real.exp (-((K + 1) * (d : ℝ))) := Finset.sum_le_sum fun v _ ↦ hterm v
        _ = (Fintype.card V : ℝ) * Real.exp (-((K + 1) * (d : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Real.exp (K * (d : ℝ)) * Real.exp (-((K + 1) * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hV_exp (Real.exp_pos _).le
        _ = Real.exp (-(d : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ η / 2 := hexp_d_le
    let E_good : Set (G.edgeSet → Bool) :=
      {ω : G.edgeSet → Bool | ∃ S : Finset V,
        (1 - ε) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
        ∀ v : S,
          |1 - (((G.bondOpenGraph ω).induce (S : Set V)).degree v : ℝ) /
            ((d : ℝ) * (p : ℝ))| ≤ ε}
    have h_meas : MeasurableSet E_good := by
      rw [MeasurableSet, measurableSpace_pi_bool_eq_top]
      trivial
    have hgood : (Bad₁ ∪ Bad₂)ᶜ ⊆ E_good := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, Bad₁, Bad₂,
        not_le, Finset.not_nonempty_iff_eq_empty] at hω
      rcases hω with ⟨hA_lt, hempty⟩
      obtain ⟨hact_eq, hdeg_spec⟩ :=
        degree_pruneSubgraph_tau_of_empty (G := G) hτ2 hδ_pos.le hδ_le1 hempty
      refine ⟨pruneActive G d δ p ω (tau d), ?_, fun v ↦ ?_⟩
      · have htot_sub : totalPruned G d δ p ω ⊆ Finset.univ := Finset.subset_univ _
        have hcard_sdiff : (pruneActive G d δ p ω (tau d)).card =
            Fintype.card V - (totalPruned G d δ p ω).card := by
          rw [hact_eq, Finset.card_sdiff_of_subset htot_sub, Finset.card_univ]
        have hcard_r : ((pruneActive G d δ p ω (tau d)).card : ℝ) =
            (Fintype.card V : ℝ) - ((totalPruned G d δ p ω).card : ℝ) := by
          rw [hcard_sdiff, Nat.cast_sub (Finset.card_le_univ _)]
        linarith
      · have h_abs := (hdeg_spec v).1 hdp_pos
        have hdeg_eq : ((G.bondOpenGraph ω).induce
            (pruneActive G d δ p ω (tau d) : Set V)).degree v =
            (pruneSubgraph G d δ p ω (tau d)).degree v := by
          simp only [← SimpleGraph.card_neighborSet_eq_degree, pruneSubgraph_def]
        rw [hdeg_eq]
        exact h_abs.trans hδ_le_eps
    have hcompl : E_goodᶜ ⊆ Bad₁ ∪ Bad₂ := fun ω hω ↦ by
      by_contra hnot
      exact hω (hgood hnot)
    have hfail : 1 - (G.bondMeasure p).real E_good ≤ η := by
      rw [← probReal_compl_eq_one_sub h_meas]
      calc
        (G.bondMeasure p).real E_goodᶜ
            ≤ (G.bondMeasure p).real (Bad₁ ∪ Bad₂) :=
              measureReal_mono hcompl (measure_ne_top _ _)
        _ ≤ (G.bondMeasure p).real Bad₁ + (G.bondMeasure p).real Bad₂ :=
            measureReal_union_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add hBad₁ hBad₂
        _ = η := add_halves η
    linarith

end MainTheorem

end Papers.arxiv_2407_16458
