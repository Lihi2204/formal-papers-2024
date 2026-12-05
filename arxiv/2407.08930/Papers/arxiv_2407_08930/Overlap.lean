module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Bhoumik, Ritajit Majumdar,
   Susmita Sur-Kolay, "Resource-aware scheduling of multiple quantum circuits on a hardware
   device", arXiv:2407.08930, https://arxiv.org/abs/2407.08930. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2407_08930.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary-Qubit Overlap Reduction and Algorithms 1--2 (Section 3.1, Appendices A--C)

This module formalizes Section 3.1 and Appendices A--C of *Resource-aware scheduling of multiple
quantum circuits on a hardware device* (`arXiv:2407.08930`,
`main.tex`):

- **Lemma 1 / Theorem 1 (`thm:overlap`, `main.tex:145-148, 590-597`)**:
  - `thm_overlap_counterexample_nonDisjoint`: counterexample on the 4-qubit path `P₄` showing that
    without disjointness (`Disjoint l₁ l₂`), boundary-qubit distances can strictly overestimate
    layout overlap distance.
  - `layoutDist_eq_boundaryQubits_of_disjoint`, `hasBOverlap_iff_boundaryQubits_of_disjoint`,
    `hasLeBOverlap_iff_boundaryQubits_of_disjoint`: sharp repaired boundary-reduction theorems for
    all disjoint layouts on any simple graph.
  - `hasBOverlap_iff_disjoint_or_boundary` and `hasLeBOverlap_iff_disjoint_or_boundary`: full
    characterizations combining the disjointness pre-check with boundary-qubit distances.
- **Algorithm 1 and Lemma 2 (`alg:find_boundary`, `thm:find_boundary`, `main.tex:156-178, 602`)**:
  - `findBoundaryLiteral` and `alg1_literal_returns_outer_boundary_counterexample`: counterexample
    showing that literal line 167 (`Add q' to boundary`) collects outer neighbors rather than inner
    boundary qubits.
  - `starGraph_isTree` and `planar_starGraph_unbounded_degree_counterexample`: planar trees
    (star graphs `K_{1,m}`) have unbounded degree, so `O(|l|)` runtime requires a hardware degree
    bound `Δ` rather than bare planarity.
  - `findBoundaryM`, `findBoundaryM_ret_toFinset`, and `findBoundaryM_time_le`: repaired timed
    Algorithm 1 in `Cslib.Algorithms.Lean.TimeM`, proved correct and bounded by `(Δ + 1) * |l|`.
- **Algorithm 2 and Lemma 3 (`alg:check_overlap`, `thm:check_overlap`, `main.tex:182-213, 608`)**:
  - `alg2_lt_vs_le_counterexample`: counterexample witnessing the `< b` (`main.tex:136`) vs.
    `≤ b` (`main.tex:199`) boundary threshold discrepancy.
  - `checkOverlapLeM` and `checkOverlapLtM` in `TimeM ℕ Bool`, with exact correctness theorems and
    `O(max(nᵢ, nⱼ) + kᵢ · kⱼ)` complexity bounds (`(2 * Δ + 3) * max n₁ n₂ + k₁ * k₂`).

All declarations live in `namespace Papers.arxiv_2407_08930` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_08930

open Cslib.Algorithms.Lean
open scoped Cslib.Algorithms.Lean.TimeM

section BoundaryReduction

variable {V : Type*}

/-- Any walk starting in a layout `l` and ending outside `l` contains a suffix starting at a
boundary qubit of `l`. -/
private theorem exists_boundary_suffix {H : SimpleGraph V} {l : Set V} {u v : V}
    (p : H.Walk u v) (hu : u ∈ l) (hv : v ∉ l) :
    ∃ b ∈ boundaryQubits H l, ∃ q : H.Walk b v, q.length ≤ p.length := by
  induction p with
  | nil => exact absurd hu hv
  | @cons u w v hadj rest ih =>
    by_cases hw : w ∈ l
    · obtain ⟨b, hb, q, hlen⟩ := ih hw hv
      exact ⟨b, hb, q, Nat.le_succ_of_le hlen⟩
    · exact ⟨u, mem_boundaryQubits_iff.2 ⟨hu, w, hadj, hw⟩,
        SimpleGraph.Walk.cons hadj rest, le_rfl⟩

/-- Any walk between two disjoint layouts `l₁` and `l₂` contains a subwalk connecting a boundary
qubit of `l₁` to a boundary qubit of `l₂` of no greater length (Appendix A, `main.tex:596`). -/
theorem exists_boundary_subwalk_of_disjoint {H : SimpleGraph V} {l₁ l₂ : Set V}
    (hdisj : Disjoint l₁ l₂) {u v : V} (hu : u ∈ l₁) (hv : v ∈ l₂) (p : H.Walk u v) :
    ∃ b₁ ∈ boundaryQubits H l₁, ∃ b₂ ∈ boundaryQubits H l₂,
      ∃ q : H.Walk b₁ b₂, q.length ≤ p.length := by
  have hv1 : v ∉ l₁ := Set.disjoint_right.1 hdisj hv
  obtain ⟨b₁, hb₁, p₁, hp₁⟩ := exists_boundary_suffix p hu hv1
  have hb12 : b₁ ∉ l₂ := Set.disjoint_left.1 hdisj (boundaryQubits_subset H l₁ hb₁)
  obtain ⟨b₂, hb₂, p₂, hp₂⟩ := exists_boundary_suffix p₁.reverse hv hb12
  refine ⟨b₁, hb₁, b₂, hb₂, p₂.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_reverse]
  rw [SimpleGraph.Walk.length_reverse] at hp₂
  exact hp₂.trans hp₁

/-- **Repaired Lemma 1 / Theorem 1 (`thm:overlap`, `main.tex:145-148, 590-597`)**:
For any two disjoint layouts `l₁` and `l₂` on any hardware graph `H`, the minimum graph distance
between `l₁` and `l₂` equals the minimum graph distance between their boundary qubits. -/
theorem layoutDist_eq_boundaryQubits_of_disjoint {H : SimpleGraph V} {l₁ l₂ : Set V}
    (hdisj : Disjoint l₁ l₂) :
    layoutDist H l₁ l₂ = layoutDist H (boundaryQubits H l₁) (boundaryQubits H l₂) := by
  apply le_antisymm
  · exact layoutDist_anti (boundaryQubits_subset H l₁) (boundaryQubits_subset H l₂)
  · rw [le_layoutDist_iff]
    intro u hu v hv
    by_cases htop : H.edist u v = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      obtain ⟨b₁, hb₁, b₂, hb₂, q, hlen⟩ := exists_boundary_subwalk_of_disjoint hdisj hu hv p
      calc
        layoutDist H (boundaryQubits H l₁) (boundaryQubits H l₂)
          ≤ H.edist b₁ b₂ := layoutDist_le hb₁ hb₂
        _ ≤ q.length := SimpleGraph.edist_le q
        _ ≤ p.length := by exact_mod_cast hlen
        _ = H.edist u v := hp

/-- Repaired Lemma 1 (`thm:overlap`) for strict `b`-overlap (`main.tex:136`) on disjoint layouts. -/
theorem hasBOverlap_iff_boundaryQubits_of_disjoint {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V}
    (hdisj : Disjoint l₁ l₂) :
    HasBOverlap H b l₁ l₂ ↔
      HasBOverlap H b (boundaryQubits H l₁) (boundaryQubits H l₂) := by
  rw [hasBOverlap_iff_layoutDist_lt, hasBOverlap_iff_layoutDist_lt,
    layoutDist_eq_boundaryQubits_of_disjoint hdisj]

/-- Repaired Lemma 1 (`thm:overlap`) for closed-threshold `≤ b` overlap (`main.tex:199`) on
disjoint layouts. -/
theorem hasLeBOverlap_iff_boundaryQubits_of_disjoint {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V}
    (hdisj : Disjoint l₁ l₂) :
    HasLeBOverlap H b l₁ l₂ ↔
      HasLeBOverlap H b (boundaryQubits H l₁) (boundaryQubits H l₂) := by
  rw [hasLeBOverlap_iff_layoutDist_le, hasLeBOverlap_iff_layoutDist_le,
    layoutDist_eq_boundaryQubits_of_disjoint hdisj]

/-- Full characterization of `HasBOverlap` for arbitrary (not necessarily disjoint) layouts,
matching the disjointness pre-check followed by boundary comparison in Algorithm 2. -/
theorem hasBOverlap_iff_disjoint_or_boundary {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    HasBOverlap H b l₁ l₂ ↔
      (b ≠ 0 ∧ ¬ Disjoint l₁ l₂) ∨
        HasBOverlap H b (boundaryQubits H l₁) (boundaryQubits H l₂) := by
  by_cases hdisj : Disjoint l₁ l₂
  · simp [hdisj, hasBOverlap_iff_boundaryQubits_of_disjoint hdisj]
  · constructor
    · intro h
      have hb : b ≠ 0 := by
        intro hb0
        subst hb0
        rw [hasBOverlap_iff] at h
        obtain ⟨_, _, _, _, hd⟩ := h
        exact not_lt_bot hd
      exact Or.inl ⟨hb, hdisj⟩
    · rintro (⟨hb, _⟩ | hbd)
      · rw [hasBOverlap_iff_layoutDist_lt, layoutDist_eq_zero_of_not_disjoint hdisj]
        exact_mod_cast Nat.pos_of_ne_zero hb
      · rw [hasBOverlap_iff] at hbd ⊢
        obtain ⟨b₁, hb₁, b₂, hb₂, hd⟩ := hbd
        exact ⟨b₁, boundaryQubits_subset H l₁ hb₁, b₂, boundaryQubits_subset H l₂ hb₂, hd⟩

/-- Full characterization of `HasLeBOverlap` for arbitrary (not necessarily disjoint) layouts,
directly justifying the correctness of Algorithm 2 (`alg:check_overlap`, `main.tex:189-206`). -/
theorem hasLeBOverlap_iff_disjoint_or_boundary {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    HasLeBOverlap H b l₁ l₂ ↔
      ¬ Disjoint l₁ l₂ ∨ HasLeBOverlap H b (boundaryQubits H l₁) (boundaryQubits H l₂) := by
  rw [hasLeBOverlap_iff_hasBOverlap_succ, hasLeBOverlap_iff_hasBOverlap_succ,
    hasBOverlap_iff_disjoint_or_boundary]
  simp

end BoundaryReduction

section PathAndStarExamples

/-- The `n`-vertex path graph `Pₙ` on `Fin n` with edges between consecutive indices. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Adjacency characterization for `pathGraph`. -/
theorem pathGraph_adj_iff {n : ℕ} {u v : Fin n} :
    (pathGraph n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val :=
  Iff.rfl

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun u v ↦
  decidable_of_iff (u.val + 1 = v.val ∨ v.val + 1 = u.val) pathGraph_adj_iff.symm

/-- **Counterexample to literal Lemma 1 (`thm:overlap`, `main.tex:145-148`) without disjointness**:
On the 4-qubit path `P₄` (`0 - 1 - 2 - 3`), the connected nonempty proper layouts
`l₁ = {0, 1, 2}` and `l₂ = {1, 2, 3}` satisfy `layoutDist = 0` (`1, 2 ∈ l₁ ∩ l₂`), whereas their
boundary sets are `{2}` and `{1}` with `layoutDist = 1`. Thus boundary-only distance fails to
detect `1`-overlap when `l₁` and `l₂` are not disjoint. -/
theorem thm_overlap_counterexample_nonDisjoint :
    let H := pathGraph 4
    let l₁ : Set (Fin 4) := {0, 1, 2}
    let l₂ : Set (Fin 4) := {1, 2, 3}
    layoutDist H l₁ l₂ = 0 ∧
      layoutDist H (boundaryQubits H l₁) (boundaryQubits H l₂) = 1 ∧
      HasBOverlap H 1 l₁ l₂ ∧
      ¬ HasBOverlap H 1 (boundaryQubits H l₁) (boundaryQubits H l₂) := by
  intro H l₁ l₂
  have hnotdisj : ¬ Disjoint l₁ l₂ := by
    rw [Set.not_disjoint_iff]
    exact ⟨1, by simp [l₁], by simp [l₂]⟩
  have hdist0 : layoutDist H l₁ l₂ = 0 := layoutDist_eq_zero_of_not_disjoint hnotdisj
  have hb1 : boundaryQubits H l₁ = {2} := by
    ext q
    rw [mem_boundaryQubits_iff, Set.mem_singleton_iff]
    fin_cases q
    · constructor
      · rintro ⟨_, q', hq', hnot⟩
        rw [pathGraph_adj_iff] at hq'
        fin_cases q' <;> simp [l₁] at hq' hnot
      · intro h; simp at h
    · constructor
      · rintro ⟨_, q', hq', hnot⟩
        rw [pathGraph_adj_iff] at hq'
        fin_cases q' <;> simp [l₁] at hq' hnot
      · intro h; simp at h
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by simp [l₁], 3, pathGraph_adj_iff.2 (Or.inl rfl), ?_⟩⟩
      simp [l₁]
    · constructor
      · rintro ⟨hmem, _⟩; simp [l₁] at hmem
      · intro h; simp at h
  have hb2 : boundaryQubits H l₂ = {1} := by
    ext q
    rw [mem_boundaryQubits_iff, Set.mem_singleton_iff]
    fin_cases q
    · constructor
      · rintro ⟨hmem, _⟩; simp [l₂] at hmem
      · intro h; simp at h
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by simp [l₂], 0, pathGraph_adj_iff.2 (Or.inr rfl), ?_⟩⟩
      simp [l₂]
    · constructor
      · rintro ⟨_, q', hq', hnot⟩
        rw [pathGraph_adj_iff] at hq'
        fin_cases q' <;> simp [l₂] at hq' hnot
      · intro h; simp at h
    · constructor
      · rintro ⟨_, q', hq', hnot⟩
        rw [pathGraph_adj_iff] at hq'
        fin_cases q' <;> simp [l₂] at hq' hnot
      · intro h; simp at h
  have hdist1 : layoutDist H (boundaryQubits H l₁) (boundaryQubits H l₂) = 1 := by
    rw [hb1, hb2]
    have hadj : H.Adj 2 1 := pathGraph_adj_iff.2 (Or.inr rfl)
    have hed : H.edist 2 1 = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hadj
    apply le_antisymm
    · rw [← hed]
      exact layoutDist_le (Set.mem_singleton 2) (Set.mem_singleton 1)
    · rw [le_layoutDist_iff]
      intro a ha b hb
      rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      rw [hed]
  refine ⟨hdist0, hdist1, ?_, ?_⟩
  · rw [hasBOverlap_iff_layoutDist_lt, hdist0]
    exact zero_lt_one
  · rw [hasBOverlap_iff_layoutDist_lt, hdist1]
    exact lt_irrefl _

/-- The star graph `K_{1, m}` on `Fin (m + 1)` with hub `0` adjacent to every leaf `1, ..., m`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Adjacency characterization for `starGraph`. -/
theorem starGraph_adj_iff {m : ℕ} {u v : Fin (m + 1)} :
    (starGraph m).Adj u v ↔ (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0) :=
  Iff.rfl

instance (m : ℕ) : DecidableRel (starGraph m).Adj := fun u v ↦
  decidable_of_iff ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)) starGraph_adj_iff.symm

/-- Every star graph `K_{1, m}` is connected. -/
theorem starGraph_connected (m : ℕ) : (starGraph m).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hto0 : ∀ x : Fin (m + 1), (starGraph m).Reachable x 0 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; exact SimpleGraph.Reachable.refl _
    · have hxval : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
      exact SimpleGraph.Adj.reachable (starGraph_adj_iff.2 (Or.inr ⟨rfl, hxval⟩))
  exact (hto0 u).trans (hto0 v).symm

/-- Every star graph `K_{1, m}` is acyclic (a tree, hence planar). -/
theorem starGraph_isTree (m : ℕ) : (starGraph m).IsTree := by
  refine ⟨starGraph_connected m, fun v c hc ↦ ?_⟩
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  cases c with
  | nil => simp at hlen
  | @cons v w _ h1 rest =>
    cases rest with
    | nil => simp at hlen
    | @cons w x _ h2 rest2 =>
      cases rest2 with
      | nil => simp at hlen
      | @cons x y _ h3 rest3 =>
        have hne_vw : v ≠ w := h1.ne
        have hne_wx : w ≠ x := h2.ne
        have h1' := starGraph_adj_iff.1 h1
        have h2' := starGraph_adj_iff.1 h2
        have h3' := starGraph_adj_iff.1 h3
        have hv0_or_w0 : v.val = 0 ∨ w.val = 0 := by
          rcases h1' with ⟨hv, _⟩ | ⟨hw, _⟩
          · exact Or.inl hv
          · exact Or.inr hw
        rcases hv0_or_w0 with hv0 | hw0
        · have hwne : w.val ≠ 0 := fun h ↦ hne_vw (Fin.ext (hv0.trans h.symm))
          have hx0 : x.val = 0 := by
            rcases h2' with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hwne
            · exact h
          have hxv : x = v := Fin.ext (hx0.trans hv0.symm)
          have hsub : (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 rest3)).support.Nodup :=
            by simpa [SimpleGraph.Walk.support_cons] using hnodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hsub
          have hdrop := hsub.2
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hdrop
          have hv_in_rest3 : v ∈ rest3.support := SimpleGraph.Walk.end_mem_support rest3
          rw [hxv] at hdrop
          exact hdrop.1 hv_in_rest3
        · have hxne : x.val ≠ 0 := fun h ↦ hne_wx (Fin.ext (hw0.trans h.symm))
          have hy0 : y.val = 0 := by
            rcases h3' with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hxne
            · exact h
          have hyw : y = w := Fin.ext (hy0.trans hw0.symm)
          have hsub : (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 rest3)).support.Nodup :=
            by simpa [SimpleGraph.Walk.support_cons] using hnodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hsub
          have hy_mem : w ∈ (SimpleGraph.Walk.cons h3 rest3).support := by
            rw [← hyw]
            simp [SimpleGraph.Walk.support_cons]
          exact hsub.1 hy_mem

/-- The hub of `starGraph m` has degree `m`. -/
theorem starGraph_degree_zero (m : ℕ) : (starGraph m).degree 0 = m := by
  rw [SimpleGraph.degree]
  have hset : (starGraph m).neighborFinset 0 = Finset.univ.erase 0 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, starGraph_adj_iff, Fin.val_zero, ne_eq,
      not_true_eq_false, and_false, or_false, true_and, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun h hv ↦ h (congrArg Fin.val hv), fun hv h ↦ hv (Fin.ext h)⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  omega

/-- **Planarity alone does not imply `O(|l|)` boundary-finding complexity (`main.tex:602`)**:
Every star graph `K_{1, m}` is a tree (hence planar), yet the 1-qubit layout `{0}` has degree `m`,
so no constant `C` bounds the neighbor-inspection cost `degree(0)` by `C * |{0}|` across all
planar coupling maps without an explicit hardware maximum-degree bound `Δ`. -/
theorem planar_starGraph_unbounded_degree_counterexample :
    (∀ m : ℕ, (starGraph m).IsTree) ∧
      ¬ ∃ C : ℕ, ∀ m : ℕ, (starGraph m).degree 0 ≤ C * 1 := by
  refine ⟨starGraph_isTree, ?_⟩
  rintro ⟨C, hC⟩
  have h := hC (C + 1)
  rw [starGraph_degree_zero, mul_one] at h
  omega

end PathAndStarExamples

section Algorithm1AndLemma2

variable {V : Type*}

/-- Literal pseudocode of Algorithm 1 (`alg:find_boundary`, `main.tex:156-173`): line 167 appends
the external neighbor `q' ∉ l` rather than the layout qubit `q ∈ l`. -/
def findBoundaryLiteral (neighbors : V → List V) (memL : V → Bool) (l : List V) : List V :=
  l.flatMap fun q ↦ (neighbors q).filter fun q' ↦ !memL q'

/-- **Counterexample to literal Algorithm 1 line 167 (`main.tex:167`)**:
On the 3-qubit path `P₃` (`0 - 1 - 2`) with layout `l = [0]`, the true boundary set is `{0}`,
whereas literal Algorithm 1 (`Add q' to boundary`) returns `[1]`, which is disjoint from `{0}`. -/
theorem alg1_literal_returns_outer_boundary_counterexample :
    let H := pathGraph 3
    let neighbors : Fin 3 → List (Fin 3) :=
      fun q ↦ (List.finRange 3).filter fun q' ↦ decide (H.Adj q q')
    let l : List (Fin 3) := [0]
    let memL : Fin 3 → Bool := fun q ↦ decide (q ∈ l)
    (boundaryQubitsFinset H l.toFinset = {0}) ∧
      (findBoundaryLiteral neighbors memL l = [1]) ∧
      Disjoint (findBoundaryLiteral neighbors memL l).toFinset
        (boundaryQubitsFinset H l.toFinset) := by
  intro H neighbors l memL
  have hb : boundaryQubitsFinset H l.toFinset = {0} := by
    ext q
    rw [mem_boundaryQubitsFinset_iff, Finset.mem_singleton]
    fin_cases q
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by simp [l], 1, pathGraph_adj_iff.2 (Or.inl rfl), ?_⟩⟩
      simp [l]
    · constructor
      · rintro ⟨hmem, _⟩; simp [l] at hmem
      · intro h; simp at h
    · constructor
      · rintro ⟨hmem, _⟩; simp [l] at hmem
      · intro h; simp at h
  have hlit : findBoundaryLiteral neighbors memL l = [1] := by
    have h01 : decide (H.Adj 0 1) = true := by simp [H, pathGraph_adj_iff]
    have h02 : decide (H.Adj 0 2) = false := by simp [H, pathGraph_adj_iff]
    simp [findBoundaryLiteral, l, neighbors, memL, List.finRange_succ, h01, h02]
  refine ⟨hb, hlit, ?_⟩
  rw [hb, hlit]
  decide

/-- Helper for Algorithm 1: scans a neighbor list `nb` charging `1` tick per neighbor inspection
and reports whether any neighbor lies outside the layout (`memL q' = false`). -/
def scanNeighborsOutsideM (memL : V → Bool) : List V → TimeM ℕ Bool
  | [] => ⟨false, 0⟩
  | q' :: qs =>
      let rest := scanNeighborsOutsideM memL qs
      ⟨!memL q' || rest.ret, 1 + rest.time⟩

/-- Correctness of `scanNeighborsOutsideM`. -/
theorem scanNeighborsOutsideM_ret (memL : V → Bool) (nb : List V) :
    ⟪scanNeighborsOutsideM memL nb⟫ = true ↔ ∃ q' ∈ nb, memL q' = false := by
  induction nb with
  | nil => simp [scanNeighborsOutsideM]
  | cons q' qs ih =>
    simp only [scanNeighborsOutsideM, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons]
    rw [ih]
    constructor
    · rintro (h | ⟨x, hx, hfx⟩)
      · exact ⟨q', Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hfx⟩
    · rintro ⟨x, rfl | hx, hfx⟩
      · exact Or.inl hfx
      · exact Or.inr ⟨x, hx, hfx⟩

/-- Exact time cost of `scanNeighborsOutsideM`: `1` tick per neighbor inspected. -/
theorem scanNeighborsOutsideM_time (memL : V → Bool) (nb : List V) :
    (scanNeighborsOutsideM memL nb).time = nb.length := by
  induction nb with
  | nil => simp [scanNeighborsOutsideM]
  | cons q' qs ih =>
    simp only [scanNeighborsOutsideM, List.length_cons, ih]
    omega

/-- **Repaired Algorithm 1 (`alg:find_boundary`, `main.tex:156-173`, `602`)** in `TimeM ℕ`:
iterates once over `q ∈ l` (charging `1` tick per outer iteration plus `1` tick per neighbor
check via `scanNeighborsOutsideM`) and retains `q` iff it has a neighbor outside `l`. -/
def findBoundaryM (neighbors : V → List V) (memL : V → Bool) : List V → TimeM ℕ (List V)
  | [] => ⟨[], 0⟩
  | q :: qs =>
      let isBdy := scanNeighborsOutsideM memL (neighbors q)
      let rest := findBoundaryM neighbors memL qs
      ⟨if isBdy.ret then q :: rest.ret else rest.ret, 1 + isBdy.time + rest.time⟩

/-- Membership characterization for the output of `findBoundaryM`. -/
theorem findBoundaryM_ret_mem_iff (neighbors : V → List V) (memL : V → Bool) (l : List V) (q : V) :
    q ∈ ⟪findBoundaryM neighbors memL l⟫ ↔
      q ∈ l ∧ ∃ q' ∈ neighbors q, memL q' = false := by
  induction l with
  | nil => simp [findBoundaryM]
  | cons x xs ih =>
    simp only [findBoundaryM, List.mem_cons]
    by_cases h : ⟪scanNeighborsOutsideM memL (neighbors x)⟫ = true
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      rw [scanNeighborsOutsideM_ret] at h
      constructor
      · rintro (rfl | ⟨hxs, hq'⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hxs, hq'⟩
      · rintro ⟨rfl | hxs, hq'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxs, hq'⟩
    · rw [ite_eq_right (fun hc ↦ absurd hc h), ih]
      rw [scanNeighborsOutsideM_ret] at h
      constructor
      · rintro ⟨hxs, hq'⟩
        exact ⟨Or.inr hxs, hq'⟩
      · rintro ⟨rfl | hxs, hq'⟩
        · exact absurd hq' h
        · exact ⟨hxs, hq'⟩

/-- `findBoundaryM` preserves duplicate-freeness (`Nodup`). -/
theorem findBoundaryM_ret_nodup (neighbors : V → List V) (memL : V → Bool) {l : List V}
    (hl : l.Nodup) : ⟪findBoundaryM neighbors memL l⟫.Nodup := by
  induction l with
  | nil => simp [findBoundaryM]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [findBoundaryM]
    split_ifs
    · rw [List.nodup_cons]
      refine ⟨fun hx ↦ hl.1 ((findBoundaryM_ret_mem_iff neighbors memL xs x).1 hx).1, ih hl.2⟩
    · exact ih hl.2

/-- **Correctness of repaired Algorithm 1 (`thm:find_boundary`, `main.tex:175-178, 602`)**:
when `neighbors` enumerates `H`-neighbors and `memL` decides membership in `l`, `findBoundaryM`
computes the exact boundary qubit set `boundaryQubits H l`. -/
theorem findBoundaryM_ret_set [DecidableEq V] {H : SimpleGraph V}
    {neighbors : V → List V} {memL : V → Bool} {l : List V}
    (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hmem : ∀ q, memL q = true ↔ q ∈ l) :
    (⟪findBoundaryM neighbors memL l⟫.toFinset : Set V) =
      boundaryQubits H (l.toFinset : Set V) := by
  ext q
  simp only [Finset.mem_coe, List.mem_toFinset, findBoundaryM_ret_mem_iff, mem_boundaryQubits_iff]
  constructor
  · rintro ⟨hq, q', hq'nb, hq'f⟩
    refine ⟨hq, q', (hnb q q').1 hq'nb, fun hmem' ↦ ?_⟩
    have ht : memL q' = true := (hmem q').2 hmem'
    rw [hq'f] at ht
    exact Bool.false_ne_true ht
  · rintro ⟨hq, q', hadj, hnot⟩
    refine ⟨hq, q', (hnb q q').2 hadj, ?_⟩
    cases hval : memL q' with
    | false => rfl
    | true => exact absurd ((hmem q').1 hval) hnot

/-- Finset version of `findBoundaryM` correctness (`boundaryQubitsFinset`). -/
theorem findBoundaryM_ret_toFinset [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {neighbors : V → List V} {memL : V → Bool} {l : List V}
    (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hmem : ∀ q, memL q = true ↔ q ∈ l) :
    ⟪findBoundaryM neighbors memL l⟫.toFinset = boundaryQubitsFinset H l.toFinset := by
  apply Finset.coe_injective
  rw [coe_boundaryQubitsFinset]
  exact findBoundaryM_ret_set hnb hmem

/-- Exact length of the boundary list returned by `findBoundaryM` on a duplicate-free layout. -/
theorem findBoundaryM_ret_length [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {neighbors : V → List V} {memL : V → Bool} {l : List V}
    (hl : l.Nodup) (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hmem : ∀ q, memL q = true ↔ q ∈ l) :
    ⟪findBoundaryM neighbors memL l⟫.length = (boundaryQubitsFinset H l.toFinset).card := by
  rw [← findBoundaryM_ret_toFinset hnb hmem,
    List.toFinset_card_of_nodup (findBoundaryM_ret_nodup neighbors memL hl)]

/-- Exact time cost of `findBoundaryM`: `∑ q ∈ l, (1 + (neighbors q).length)`. -/
theorem findBoundaryM_time_eq (neighbors : V → List V) (memL : V → Bool) (l : List V) :
    (findBoundaryM neighbors memL l).time = (l.map fun q ↦ 1 + (neighbors q).length).sum := by
  induction l with
  | nil => simp [findBoundaryM]
  | cons x xs ih =>
    simp only [findBoundaryM, scanNeighborsOutsideM_time, ih, List.map_cons, List.sum_cons,
      add_assoc]

/-- **Lemma 2 (`thm:find_boundary`, `main.tex:175-178, 599-603`)**:
If every qubit in hardware graph `H` has degree at most `Δ` (and `neighbors q` lists each
neighbor once), then repaired Algorithm 1 runs in time at most `(Δ + 1) * |l| = O(|l|)`. -/
theorem findBoundaryM_time_le [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {neighbors : V → List V} {memL : V → Bool} {l : List V} {Δ : ℕ}
    (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hnb_nodup : ∀ q, (neighbors q).Nodup)
    (hdeg : ∀ q, H.degree q ≤ Δ) :
    (findBoundaryM neighbors memL l).time ≤ (Δ + 1) * l.length := by
  classical
  rw [findBoundaryM_time_eq]
  have hitem : ∀ q ∈ l, 1 + (neighbors q).length ≤ Δ + 1 := fun q _ ↦ by
    have hcard : (neighbors q).length = H.degree q := by
      rw [← List.toFinset_card_of_nodup (hnb_nodup q), SimpleGraph.degree]
      congr 1
      ext q'
      simp [SimpleGraph.mem_neighborFinset, hnb]
    have := hdeg q
    omega
  calc
    (l.map fun q ↦ 1 + (neighbors q).length).sum
      ≤ (l.map fun _ ↦ Δ + 1).sum := List.sum_le_sum fun q hq ↦ hitem q hq
    _ = l.length * (Δ + 1) := by simp
    _ = (Δ + 1) * l.length := Nat.mul_comm _ _

end Algorithm1AndLemma2

section Algorithm2AndLemma3

variable {V : Type*}

/-- **Counterexample to the `< b` vs. `≤ b` discrepancy (`main.tex:136` vs. `main.tex:199`)**:
On `P₃` (`0 - 1 - 2`) with `l₁ = {0}`, `l₂ = {1}`, and `b = 1`, `d(0, 1) = 1`, so `l₁` and `l₂`
are `1`-non-overlapping under `main.tex:136` (`d < b`), whereas Algorithm 2 line 199 (`d ≤ b`)
classifies them as overlapping. -/
theorem alg2_lt_vs_le_counterexample :
    let H := pathGraph 3
    let l₁ : Set (Fin 3) := {0}
    let l₂ : Set (Fin 3) := {1}
    ¬ HasBOverlap H 1 l₁ l₂ ∧ HasLeBOverlap H 1 l₁ l₂ := by
  intro H l₁ l₂
  have hadj : H.Adj 0 1 := pathGraph_adj_iff.2 (Or.inl rfl)
  have hed : H.edist 0 1 = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hadj
  constructor
  · intro h
    rw [hasBOverlap_iff] at h
    obtain ⟨q₁, hq₁, q₂, hq₂, hd⟩ := h
    rw [Set.mem_singleton_iff] at hq₁ hq₂
    subst hq₁ hq₂
    rw [hed] at hd
    exact lt_irrefl _ hd
  · rw [hasLeBOverlap_iff]
    exact ⟨0, Set.mem_singleton 0, 1, Set.mem_singleton 1, by rw [hed]; simp⟩

/-- Linear disjointness scan in `TimeM ℕ Bool`: checks whether any qubit in `l` satisfies `mem`. -/
def listIntersectsM (mem : V → Bool) : List V → TimeM ℕ Bool
  | [] => ⟨false, 0⟩
  | q :: qs =>
      let rest := listIntersectsM mem qs
      ⟨mem q || rest.ret, 1 + rest.time⟩

/-- Correctness of `listIntersectsM`. -/
theorem listIntersectsM_ret (mem : V → Bool) (l : List V) :
    ⟪listIntersectsM mem l⟫ = true ↔ ∃ q ∈ l, mem q = true := by
  induction l with
  | nil => simp [listIntersectsM]
  | cons q qs ih =>
    simp only [listIntersectsM, Bool.or_eq_true, List.mem_cons]
    rw [ih]
    constructor
    · rintro (h | ⟨x, hx, hmx⟩)
      · exact ⟨q, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hmx⟩
    · rintro ⟨x, rfl | hx, hmx⟩
      · exact Or.inl hmx
      · exact Or.inr ⟨x, hx, hmx⟩

/-- Exact time cost of `listIntersectsM`: `l.length` membership probes. -/
theorem listIntersectsM_time (mem : V → Bool) (l : List V) :
    (listIntersectsM mem l).time = l.length := by
  induction l with
  | nil => simp [listIntersectsM]
  | cons q qs ih =>
    simp only [listIntersectsM, List.length_cons, ih]
    omega

/-- Checks `0`-overlap (non-disjointness) between `l₁` and `l₂` by scanning the shorter list in
`min |l₁| |l₂|` time (`main.tex:189, 608`). -/
def checkZeroOverlapM (mem₁ mem₂ : V → Bool) (l₁ l₂ : List V) : TimeM ℕ Bool :=
  if l₁.length ≤ l₂.length then listIntersectsM mem₂ l₁ else listIntersectsM mem₁ l₂

/-- Correctness of `checkZeroOverlapM`. -/
theorem checkZeroOverlapM_ret [DecidableEq V] {mem₁ mem₂ : V → Bool} {l₁ l₂ : List V}
    (h₁ : ∀ q, mem₁ q = true ↔ q ∈ l₁) (h₂ : ∀ q, mem₂ q = true ↔ q ∈ l₂) :
    ⟪checkZeroOverlapM mem₁ mem₂ l₁ l₂⟫ = true ↔
      ¬ Disjoint (l₁.toFinset : Set V) (l₂.toFinset : Set V) := by
  unfold checkZeroOverlapM
  rw [Set.not_disjoint_iff]
  split_ifs
  · rw [listIntersectsM_ret]
    simp only [Finset.mem_coe, List.mem_toFinset, h₂]
  · rw [listIntersectsM_ret]
    simp only [Finset.mem_coe, List.mem_toFinset, h₁]
    exact ⟨fun ⟨q, hq₂, hq₁⟩ ↦ ⟨q, hq₁, hq₂⟩, fun ⟨q, hq₁, hq₂⟩ ↦ ⟨q, hq₂, hq₁⟩⟩

/-- Time cost of `checkZeroOverlapM` is `min |l₁| |l₂|`. -/
theorem checkZeroOverlapM_time (mem₁ mem₂ : V → Bool) (l₁ l₂ : List V) :
    (checkZeroOverlapM mem₁ mem₂ l₁ l₂).time = min l₁.length l₂.length := by
  unfold checkZeroOverlapM
  split_ifs with h
  · rw [listIntersectsM_time, min_eq_left h]
  · rw [listIntersectsM_time, min_eq_right (Nat.le_of_not_le h)]

/-- Inner boundary-distance loop checking `pred q₁ q₂` over `q₂ ∈ b₂`. -/
def boundaryInnerLoopM (pred : V → V → Bool) (q₁ : V) : List V → TimeM ℕ Bool
  | [] => ⟨false, 0⟩
  | q₂ :: qs =>
      let rest := boundaryInnerLoopM pred q₁ qs
      ⟨pred q₁ q₂ || rest.ret, 1 + rest.time⟩

/-- Correctness of `boundaryInnerLoopM`. -/
theorem boundaryInnerLoopM_ret (pred : V → V → Bool) (q₁ : V) (b₂ : List V) :
    ⟪boundaryInnerLoopM pred q₁ b₂⟫ = true ↔ ∃ q₂ ∈ b₂, pred q₁ q₂ = true := by
  induction b₂ with
  | nil => simp [boundaryInnerLoopM]
  | cons q₂ qs ih =>
    simp only [boundaryInnerLoopM, Bool.or_eq_true, List.mem_cons]
    rw [ih]
    constructor
    · rintro (h | ⟨x, hx, hpx⟩)
      · exact ⟨q₂, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hpx⟩
    · rintro ⟨x, rfl | hx, hpx⟩
      · exact Or.inl hpx
      · exact Or.inr ⟨x, hx, hpx⟩

/-- Exact time cost of `boundaryInnerLoopM`. -/
theorem boundaryInnerLoopM_time (pred : V → V → Bool) (q₁ : V) (b₂ : List V) :
    (boundaryInnerLoopM pred q₁ b₂).time = b₂.length := by
  induction b₂ with
  | nil => simp [boundaryInnerLoopM]
  | cons q₂ qs ih =>
    simp only [boundaryInnerLoopM, List.length_cons, ih]
    omega

/-- Outer boundary-distance loop checking `pred q₁ q₂` across `b₁ × b₂`. -/
def boundaryPairLoopM (pred : V → V → Bool) (b₂ : List V) : List V → TimeM ℕ Bool
  | [] => ⟨false, 0⟩
  | q₁ :: qs =>
      let found := boundaryInnerLoopM pred q₁ b₂
      let rest := boundaryPairLoopM pred b₂ qs
      ⟨found.ret || rest.ret, found.time + rest.time⟩

/-- Correctness of `boundaryPairLoopM`. -/
theorem boundaryPairLoopM_ret (pred : V → V → Bool) (b₁ b₂ : List V) :
    ⟪boundaryPairLoopM pred b₂ b₁⟫ = true ↔ ∃ q₁ ∈ b₁, ∃ q₂ ∈ b₂, pred q₁ q₂ = true := by
  induction b₁ with
  | nil => simp [boundaryPairLoopM]
  | cons q₁ qs ih =>
    simp only [boundaryPairLoopM, Bool.or_eq_true, boundaryInnerLoopM_ret, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨x, hx, hpx⟩)
      · exact ⟨q₁, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hpx⟩
    · rintro ⟨x, rfl | hx, hpx⟩
      · exact Or.inl hpx
      · exact Or.inr ⟨x, hx, hpx⟩

/-- Exact time cost of `boundaryPairLoopM`: `|b₁| * |b₂|` distance queries. -/
theorem boundaryPairLoopM_time (pred : V → V → Bool) (b₁ b₂ : List V) :
    (boundaryPairLoopM pred b₂ b₁).time = b₁.length * b₂.length := by
  induction b₁ with
  | nil => simp [boundaryPairLoopM]
  | cons q₁ qs ih =>
    simp only [boundaryPairLoopM, boundaryInnerLoopM_time, ih, List.length_cons]
    rw [Nat.succ_mul, Nat.add_comm]

/-- **Algorithm 2 (`alg:check_overlap`, `main.tex:182-208`, `≤ b` threshold at line 199)** in
`TimeM ℕ Bool`: checks `0`-overlap, computes both boundaries with `findBoundaryM`, and compares
pairwise boundary distances against `b` using a precomputed `O(1)` distance oracle. -/
def checkOverlapLeM (neighbors : V → List V) (distLeB : V → V → Bool)
    (mem₁ mem₂ : V → Bool) (l₁ l₂ : List V) : TimeM ℕ Bool :=
  let zeroOv := checkZeroOverlapM mem₁ mem₂ l₁ l₂
  if zeroOv.ret then
    ⟨true, zeroOv.time⟩
  else
    let b₁ := findBoundaryM neighbors mem₁ l₁
    let b₂ := findBoundaryM neighbors mem₂ l₂
    let pair := boundaryPairLoopM distLeB b₂.ret b₁.ret
    ⟨pair.ret, zeroOv.time + b₁.time + b₂.time + pair.time⟩

/-- **Strict `< b` variant of Algorithm 2** matching `HasBOverlap` (`main.tex:136`). -/
def checkOverlapLtM (neighbors : V → List V) (distLtB : V → V → Bool)
    (mem₁ mem₂ : V → Bool) (b : ℕ) (l₁ l₂ : List V) : TimeM ℕ Bool :=
  if b = 0 then
    ⟨false, 0⟩
  else
    checkOverlapLeM neighbors distLtB mem₁ mem₂ l₁ l₂

/-- **Correctness of Algorithm 2 (`≤ b` convention, `main.tex:199`)**:
`checkOverlapLeM` returns `true` iff `HasLeBOverlap H b l₁ l₂`. -/
theorem checkOverlapLeM_ret_iff [DecidableEq V] {H : SimpleGraph V}
    {neighbors : V → List V} {distLeB : V → V → Bool}
    {mem₁ mem₂ : V → Bool} {b : ℕ} {l₁ l₂ : List V}
    (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hmem₁ : ∀ q, mem₁ q = true ↔ q ∈ l₁)
    (hmem₂ : ∀ q, mem₂ q = true ↔ q ∈ l₂)
    (hdist : ∀ q₁ q₂, distLeB q₁ q₂ = true ↔ H.edist q₁ q₂ ≤ b) :
    ⟪checkOverlapLeM neighbors distLeB mem₁ mem₂ l₁ l₂⟫ = true ↔
      HasLeBOverlap H b (l₁.toFinset : Set V) (l₂.toFinset : Set V) := by
  rw [hasLeBOverlap_iff_disjoint_or_boundary]
  unfold checkOverlapLeM
  by_cases h0 : ⟪checkZeroOverlapM mem₁ mem₂ l₁ l₂⟫ = true
  · simp only [h0, ↓reduceIte, true_iff]
    exact Or.inl ((checkZeroOverlapM_ret hmem₁ hmem₂).1 h0)
  · dsimp only
    rw [ite_eq_right (fun hc ↦ absurd hc h0)]
    dsimp only
    rw [boundaryPairLoopM_ret]
    have hdisj : Disjoint (l₁.toFinset : Set V) (l₂.toFinset : Set V) := by
      by_contra hnd
      exact h0 ((checkZeroOverlapM_ret hmem₁ hmem₂).2 hnd)
    have hb₁ := findBoundaryM_ret_set hnb hmem₁
    have hb₂ := findBoundaryM_ret_set hnb hmem₂
    rw [hasLeBOverlap_iff]
    simp only [hdisj, not_true_eq_false, false_or, ← hb₁, ← hb₂, Finset.mem_coe,
      List.mem_toFinset, hdist]

/-- **Correctness of strict `< b` Algorithm 2 (`main.tex:136`)**:
`checkOverlapLtM` returns `true` iff `HasBOverlap H b l₁ l₂`. -/
theorem checkOverlapLtM_ret_iff [DecidableEq V] {H : SimpleGraph V}
    {neighbors : V → List V} {distLtB : V → V → Bool}
    {mem₁ mem₂ : V → Bool} {b : ℕ} {l₁ l₂ : List V}
    (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hmem₁ : ∀ q, mem₁ q = true ↔ q ∈ l₁)
    (hmem₂ : ∀ q, mem₂ q = true ↔ q ∈ l₂)
    (hdist : ∀ q₁ q₂, distLtB q₁ q₂ = true ↔ H.edist q₁ q₂ < b) :
    ⟪checkOverlapLtM neighbors distLtB mem₁ mem₂ b l₁ l₂⟫ = true ↔
      HasBOverlap H b (l₁.toFinset : Set V) (l₂.toFinset : Set V) := by
  rw [hasBOverlap_iff_disjoint_or_boundary]
  unfold checkOverlapLtM
  by_cases hb0 : b = 0
  · subst hb0
    rw [hasBOverlap_iff]
    simp only [↓reduceIte, Bool.false_eq_true, ne_eq, not_true_eq_false, false_and, false_or,
      false_iff, Nat.cast_zero, not_exists, not_and, not_lt]
    intro _ _ _ _
    exact bot_le
  · simp only [hb0, ↓reduceIte]
    unfold checkOverlapLeM
    by_cases h0 : ⟪checkZeroOverlapM mem₁ mem₂ l₁ l₂⟫ = true
    · simp only [h0, ↓reduceIte, true_iff]
      exact Or.inl ⟨hb0, (checkZeroOverlapM_ret hmem₁ hmem₂).1 h0⟩
    · dsimp only
      rw [ite_eq_right (fun hc ↦ absurd hc h0)]
      dsimp only
      rw [boundaryPairLoopM_ret]
      have hdisj : Disjoint (l₁.toFinset : Set V) (l₂.toFinset : Set V) := by
        by_contra hnd
        exact h0 ((checkZeroOverlapM_ret hmem₁ hmem₂).2 hnd)
      have hb₁ := findBoundaryM_ret_set hnb hmem₁
      have hb₂ := findBoundaryM_ret_set hnb hmem₂
      rw [hasBOverlap_iff]
      simp only [hdisj, not_true_eq_false, and_false, false_or, ← hb₁, ← hb₂, Finset.mem_coe,
        List.mem_toFinset, hdist]

/-- **Lemma 3 (`thm:check_overlap`, `main.tex:210-213, 605-611`)** for `checkOverlapLeM`:
On hardware with maximum degree `≤ Δ`, Algorithm 2 runs in time at most
`(2 * Δ + 3) * max n₁ n₂ + k₁ * k₂ = O(max(n₁, n₂) + k₁ · k₂)`. -/
theorem checkOverlapLeM_time_le [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {neighbors : V → List V} {distLeB : V → V → Bool}
    {mem₁ mem₂ : V → Bool} {l₁ l₂ : List V} {Δ : ℕ}
    (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hnb_nodup : ∀ q, (neighbors q).Nodup)
    (hmem₁ : ∀ q, mem₁ q = true ↔ q ∈ l₁)
    (hmem₂ : ∀ q, mem₂ q = true ↔ q ∈ l₂)
    (hdeg : ∀ q, H.degree q ≤ Δ) :
    (checkOverlapLeM neighbors distLeB mem₁ mem₂ l₁ l₂).time ≤
      (2 * Δ + 3) * max l₁.length l₂.length +
        (boundaryQubitsFinset H l₁.toFinset).card * (boundaryQubitsFinset H l₂.toFinset).card := by
  unfold checkOverlapLeM
  dsimp only
  have hmin : min l₁.length l₂.length ≤ max l₁.length l₂.length :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  split_ifs
  · dsimp only
    rw [checkZeroOverlapM_time]
    have hmul : max l₁.length l₂.length ≤ (2 * Δ + 3) * max l₁.length l₂.length :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans hmin (le_trans hmul (Nat.le_add_right _ _))
  · dsimp only
    rw [checkZeroOverlapM_time, boundaryPairLoopM_time]
    have ht₁ := findBoundaryM_time_le hnb hnb_nodup hdeg (memL := mem₁) (l := l₁)
    have ht₂ := findBoundaryM_time_le hnb hnb_nodup hdeg (memL := mem₂) (l := l₂)
    have hk₁ := findBoundaryM_ret_length hl₁ hnb hmem₁
    have hk₂ := findBoundaryM_ret_length hl₂ hnb hmem₂
    rw [hk₁, hk₂]
    have h1max : l₁.length ≤ max l₁.length l₂.length := le_max_left _ _
    have h2max : l₂.length ≤ max l₁.length l₂.length := le_max_right _ _
    have ht1' : (findBoundaryM neighbors mem₁ l₁).time ≤ (Δ + 1) * max l₁.length l₂.length :=
      ht₁.trans (Nat.mul_le_mul_left _ h1max)
    have ht2' : (findBoundaryM neighbors mem₂ l₂).time ≤ (Δ + 1) * max l₁.length l₂.length :=
      ht₂.trans (Nat.mul_le_mul_left _ h2max)
    have hlin : min l₁.length l₂.length +
        (findBoundaryM neighbors mem₁ l₁).time + (findBoundaryM neighbors mem₂ l₂).time ≤
        (2 * Δ + 3) * max l₁.length l₂.length := by
      calc
        min l₁.length l₂.length +
            (findBoundaryM neighbors mem₁ l₁).time + (findBoundaryM neighbors mem₂ l₂).time
          ≤ max l₁.length l₂.length +
              (Δ + 1) * max l₁.length l₂.length + (Δ + 1) * max l₁.length l₂.length := by
              omega
        _ = (2 * Δ + 3) * max l₁.length l₂.length := by ring
    omega

/-- **Lemma 3 (`thm:check_overlap`, `main.tex:210-213, 605-611`)** for `checkOverlapLtM`:
same `O(max(n₁, n₂) + k₁ · k₂)` complexity bound for the strict `< b` variant. -/
theorem checkOverlapLtM_time_le [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {neighbors : V → List V} {distLtB : V → V → Bool}
    {mem₁ mem₂ : V → Bool} {b : ℕ} {l₁ l₂ : List V} {Δ : ℕ}
    (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (hnb : ∀ q q', q' ∈ neighbors q ↔ H.Adj q q')
    (hnb_nodup : ∀ q, (neighbors q).Nodup)
    (hmem₁ : ∀ q, mem₁ q = true ↔ q ∈ l₁)
    (hmem₂ : ∀ q, mem₂ q = true ↔ q ∈ l₂)
    (hdeg : ∀ q, H.degree q ≤ Δ) :
    (checkOverlapLtM neighbors distLtB mem₁ mem₂ b l₁ l₂).time ≤
      (2 * Δ + 3) * max l₁.length l₂.length +
        (boundaryQubitsFinset H l₁.toFinset).card * (boundaryQubitsFinset H l₂.toFinset).card := by
  unfold checkOverlapLtM
  split_ifs
  · exact Nat.zero_le _
  · exact checkOverlapLeM_time_le hl₁ hl₂ hnb hnb_nodup hmem₁ hmem₂ hdeg

end Algorithm2AndLemma3

end Papers.arxiv_2407_08930
