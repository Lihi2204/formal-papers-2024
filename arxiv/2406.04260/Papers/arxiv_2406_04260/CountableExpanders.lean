module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04260.Defs
public import Papers.arxiv_2406_04260.Orientation
public import Papers.arxiv_2406_04260.CriticalDensity
public import Papers.arxiv_2406_04260.RandomEscapeWay
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Induced Pseudoforests and Forests in Countable Sparse Expanders

This module formalizes the countable-expander theorem of Girão and Hurley (`arXiv:2406.04260`)
under standard Lean axioms only:

1. **Cheeger–average-degree duality** (`inducedAverageDegree_add_edgeBoundaryCard_div`,
   `inducedAverageDegree_lt_of_edgeCheegerConstant_gt`): for any locally finite $d$-regular graph
   $G$ and nonempty finite subset $S$, the induced average degree of $G[S]$ plus the normalized
   edge boundary $e(S, V \setminus S) / |S|$ equals $d$.
2. **Countable spanning $\Delta$-ary pseudoforest theorem** (`thm_countable`): there exists
   $\varepsilon > 0$ such that every countable locally finite $d$-regular graph $G$ with
   $\Delta < \varepsilon d$ and $h(G) > d - 3 + 1 / (10^7 \Delta + 1)$ contains a spanning
   component-wise induced $\Delta$-ary pseudoforest $F$ which becomes an induced forest upon
   deleting one vertex from each component.
3. **Non-vacuity witness** (`exists_nontrivial_countable_witness`): infinite $d$-regular trees
   satisfy $h(G) \ge d - 2$, witnessing that the hypotheses of `thm_countable` are non-vacuously
   satisfied for every $\varepsilon > 0$ and $\Delta \ge 1$.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph Digraph

/-! ### 1. Cheeger–Average-Degree Duality and Common-Neighbour Bound -/

section CheegerDuality

variable {V : Type*}

/-- Duality between induced average degree and normalized edge boundary in a locally finite
$d$-regular graph: for every nonempty finite set $S$,
$\bar{d}(G[S]) + e(S, V \setminus S) / |S| = d$. -/
theorem inducedAverageDegree_add_edgeBoundaryCard_div
    {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {S : Finset V} (hS : S.Nonempty) :
    G.inducedAverageDegree S + (edgeBoundaryCard G S : ℝ) / (S.card : ℝ) = (d : ℝ) := by
  classical
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hnat :
      (∑ v ∈ S, (S.filter (G.Adj v)).card) + edgeBoundaryCard G S = S.card * d := by
    rw [edgeBoundaryCard_def]
    simp only [← Finset.sum_add_distrib]
    calc
      ∑ v ∈ S, ((S.filter (G.Adj v)).card + ((G.neighborFinset v) \ S).card)
        = ∑ v ∈ S, (G.neighborFinset v).card := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hfilt : S.filter (G.Adj v) = G.neighborFinset v ∩ S := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact and_comm
          rw [hfilt, Finset.card_inter_add_card_sdiff]
      _ = ∑ _v ∈ S, d := Finset.sum_congr rfl fun v _ ↦ by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v
      _ = S.card * d := by simp
  have hreal :
      (∑ v ∈ S, ((S.filter (G.Adj v)).card : ℝ)) + (edgeBoundaryCard G S : ℝ) =
        (S.card : ℝ) * (d : ℝ) := by
    exact_mod_cast hnat
  rw [SimpleGraph.inducedAverageDegree_def, ← add_div, hreal, mul_div_cancel_left₀ _ hSpos.ne']

/-- If a locally finite $d$-regular graph has edge Cheeger constant strictly greater than $d - M$,
then every nonempty finite vertex subset induces a subgraph of average degree strictly less
than $M$. -/
theorem inducedAverageDegree_lt_of_edgeCheegerConstant_gt
    {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj] {d : ℕ} {M : ℝ}
    (hreg : G.IsRegularOfDegree d) (hcheeg : (d : ℝ) - M < edgeCheegerConstant G)
    {S : Finset V} (hS : S.Nonempty) :
    G.inducedAverageDegree S < M := by
  have hdual := inducedAverageDegree_add_edgeBoundaryCard_div hreg hS
  have hle := edgeCheegerConstant_le_div G hS
  linarith

private lemma card_commonNeighbors_le_five_of_avgDeg_lt_three
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (havg : ∀ S : Finset V, S.Nonempty → G.inducedAverageDegree S < 3)
    {u r : V} (hur : u ≠ r) {T : Finset V}
    (hT : ∀ w ∈ T, G.Adj u w ∧ G.Adj r w) :
    T.card ≤ 5 := by
  classical
  have huT : u ∉ T := fun hu ↦ G.loopless.irrefl u (hT u hu).1
  have hrT : r ∉ T := fun hr ↦ G.loopless.irrefl r (hT r hr).2
  have hu_ins : u ∉ insert r T := by simp [hur, huT]
  set S : Finset V := insert u (insert r T)
  have hScard : S.card = T.card + 2 := by
    rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hrT]
  have hSne : S.Nonempty := ⟨u, Finset.mem_insert_self u _⟩
  have hlt : G.inducedAverageDegree S < 3 := havg S hSne
  rw [SimpleGraph.inducedAverageDegree_def] at hlt
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hsum_lt : (∑ x ∈ S, ((S.filter (G.Adj x)).card : ℝ)) < 3 * (S.card : ℝ) :=
    (div_lt_iff₀ hSpos).mp hlt
  have hu_deg : T.card ≤ (S.filter (G.Adj u)).card := Finset.card_le_card fun w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), (hT w hw).1⟩
  have hr_deg : T.card ≤ (S.filter (G.Adj r)).card := Finset.card_le_card fun w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), (hT w hw).2⟩
  have hw_deg : ∀ w ∈ T, 2 ≤ (S.filter (G.Adj w)).card := by
    intro w hw
    have hsub : ({u, r} : Finset V) ⊆ S.filter (G.Adj w) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (hT w hw).1.symm⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (hT w hw).2.symm⟩
    exact (Finset.card_pair hur) ▸ Finset.card_le_card hsub
  have hsum_ge : 4 * T.card ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    rw [Finset.sum_insert hu_ins, Finset.sum_insert hrT]
    have hTsum : 2 * T.card ≤ ∑ w ∈ T, (S.filter (G.Adj w)).card := by
      calc 2 * T.card = ∑ _w ∈ T, 2 := by simp [mul_comm]
        _ ≤ ∑ w ∈ T, (S.filter (G.Adj w)).card := Finset.sum_le_sum hw_deg
    omega
  have hsum_ge_r : (4 * T.card : ℝ) ≤ ∑ x ∈ S, ((S.filter (G.Adj x)).card : ℝ) := by
    exact_mod_cast hsum_ge
  have hScard_r : (S.card : ℝ) = (T.card : ℝ) + 2 := by exact_mod_cast hScard
  have hTlt : (T.card : ℝ) < 6 := by linarith
  have hTnat : T.card < 6 := by exact_mod_cast hTlt
  omega

end CheegerDuality

/-! ### 2. Directed Cycles and Backwards Chains in In-Degree-$\le 1$ Digraphs -/

section DirectedCycleStructure

variable {V W : Type*}

private def OnCycle (D : Digraph V) (u : V) : Prop :=
  Relation.TransGen D.Adj u u

private noncomputable def inPred (D : Digraph V) (v : V) : V := by
  classical
  exact if h : ∃ a : V, D.Adj a v then Classical.choose h else v

private noncomputable def backSeq (D : Digraph V) (u : V) : ℕ → V
  | 0 => u
  | n + 1 => inPred D (backSeq D u n)

private lemma inPred_spec {D : Digraph V} {v : V} (h : ∃ a : V, D.Adj a v) :
    D.Adj (inPred D v) v := by
  classical
  dsimp only [inPred]
  split_ifs
  exact Classical.choose_spec h

private lemma inPred_adj {D : Digraph V} {a v : V} (hsub : (D.inNeighborSet v).Subsingleton)
    (hav : D.Adj a v) : inPred D v = a :=
  hsub (inPred_spec ⟨a, hav⟩) hav

private lemma backSeq_add (D : Digraph V) (u : V) (n k : ℕ) :
    backSeq D u (n + k) = backSeq D (backSeq D u n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, backSeq, backSeq, ih]

private lemma exists_eq_backSeq_of_reflTransGen {D : Digraph V}
    (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton) {y u : V}
    (h : Relation.ReflTransGen D.Adj y u) :
    ∃ n : ℕ, y = backSeq D u n ∧ ∀ k < n, D.Adj (backSeq D u (k + 1)) (backSeq D u k) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨0, rfl, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | @head a b hab _ ih =>
    rcases ih with ⟨n, rfl, hadj⟩
    have hpred : backSeq D u (n + 1) = a := inPred_adj (hsub (backSeq D u n)) hab
    refine ⟨n + 1, hpred.symm, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hadj k hlt
    · exact hpred.symm ▸ hab

private lemma backSeq_periodic {D : Digraph V} {u : V} {m : ℕ}
    (hm : backSeq D u m = u) (n : ℕ) :
    backSeq D u (n + m) = backSeq D u n := by
  rw [Nat.add_comm, backSeq_add, hm]

private lemma backSeq_mod {D : Digraph V} {u : V} {m : ℕ}
    (hm : backSeq D u m = u) (n : ℕ) :
    backSeq D u (n % m) = backSeq D u n := by
  have hdiv : ∀ q : ℕ, backSeq D u (n % m + m * q) = backSeq D u (n % m) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, backSeq_periodic hm, ih]
  have heq := hdiv (n / m)
  rw [Nat.mod_add_div] at heq
  exact heq.symm

private lemma exists_backSeq_period_of_onCycle {D : Digraph V}
    (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton) {u : V} (hcyc : OnCycle D u) :
    ∃ m : ℕ, 0 < m ∧ backSeq D u m = u ∧
      (∀ k < m, D.Adj (backSeq D u (k + 1)) (backSeq D u k)) ∧
      (∀ k : ℕ, 0 < k → k < m → backSeq D u k ≠ u) := by
  classical
  have htail : ∃ a : V, Relation.ReflTransGen D.Adj u a ∧ D.Adj a u := by
    cases hcyc with
    | single h => exact ⟨u, .refl, h⟩
    | tail h1 h2 => exact ⟨_, h1.to_reflTransGen, h2⟩
  have hex : ∃ m : ℕ, 0 < m ∧ backSeq D u m = u ∧
      ∀ k < m, D.Adj (backSeq D u (k + 1)) (backSeq D u k) := by
    rcases htail with ⟨a, hua, hau⟩
    rcases exists_eq_backSeq_of_reflTransGen hsub hua with ⟨n, hu_eq, hadj_a⟩
    have ha1 : backSeq D u 1 = a := inPred_adj (hsub u) hau
    refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
    · rw [Nat.add_comm, backSeq_add, ha1, ← hu_eq]
    · intro k hk
      cases k with
      | zero => exact ha1.symm ▸ hau
      | succ k' =>
        have hk' : k' < n := Nat.lt_of_succ_lt_succ hk
        have h1 : backSeq D u (k' + 1) = backSeq D a k' := by
          rw [Nat.add_comm, backSeq_add, ha1]
        have h2 : backSeq D u (k' + 1 + 1) = backSeq D a (k' + 1) := by
          rw [show k' + 1 + 1 = 1 + (k' + 1) by omega, backSeq_add, ha1]
        rw [h1, h2]
        exact hadj_a k' hk'
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq, hm_adj⟩ := Nat.find_spec hex
  refine ⟨m, hm_pos, hm_eq, hm_adj, fun k hk_pos hk_lt hk_eq ↦ ?_⟩
  exact Nat.find_min hex hk_lt ⟨hk_pos, hk_eq, fun j hj ↦ hm_adj j (lt_trans hj hk_lt)⟩

private lemma unique_cycle_succ {D : Digraph V}
    (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton) {u s₁ s₂ : V}
    (hs₁ : D.Adj u s₁ ∧ Relation.ReflTransGen D.Adj s₁ u)
    (hs₂ : D.Adj u s₂ ∧ Relation.ReflTransGen D.Adj s₂ u) :
    s₁ = s₂ := by
  have hcyc : OnCycle D u := Relation.TransGen.head' hs₁.1 hs₁.2
  obtain ⟨m, hm_pos, hm_eq, hm_adj, hm_min⟩ := exists_backSeq_period_of_onCycle hsub hcyc
  have hchar : ∀ s : V, D.Adj u s → Relation.ReflTransGen D.Adj s u → s = backSeq D u (m - 1) := by
    intro s hus hsu
    rcases exists_eq_backSeq_of_reflTransGen hsub hsu with ⟨n, rfl, _⟩
    have hmod := backSeq_mod hm_eq n
    rw [← hmod] at hus ⊢
    set r := n % m
    have hr_lt : r < m := Nat.mod_lt n hm_pos
    have hpred_eq : backSeq D u (r + 1) = u := hsub (backSeq D u r) (hm_adj r hr_lt) hus
    have hr1_eq : r + 1 = m := by
      by_contra hne
      exact hm_min (r + 1) (Nat.succ_pos r) (by omega) hpred_eq
    have hr_eq : r = m - 1 := by omega
    rw [hr_eq]
  exact (hchar s₁ hs₁.1 hs₁.2).trans (hchar s₂ hs₂.1 hs₂.2).symm

private lemma backSeq_injOn_of_period {D : Digraph V} {u : V} {m : ℕ}
    (hm_eq : backSeq D u m = u) (hm_min : ∀ k : ℕ, 0 < k → k < m → backSeq D u k ≠ u)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hij : backSeq D u i = backSeq D u j) :
    i = j := by
  by_contra hne
  have hlt_case : ∀ a b : ℕ, a < b → b < m → backSeq D u a = backSeq D u b → False := by
    intro a b hab hbm heq
    have hshift : backSeq D u (a + (m - b)) = backSeq D u (b + (m - b)) := by
      rw [backSeq_add, backSeq_add, heq]
    have hbm' : b + (m - b) = m := by omega
    rw [hbm', hm_eq] at hshift
    exact hm_min (a + (m - b)) (by omega) (by omega) hshift
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case i j hlt hj hij
  · exact hlt_case j i hgt hi hij.symm

private lemma exists_cycle_walk_of_onCycle {D : Digraph V} {F : SimpleGraph V}
    (hD : D.IsOrientationOf F) (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {u : V} (hcyc : OnCycle D u) :
    ∃ c : F.Walk u u, c.IsCycle := by
  obtain ⟨m, hm_pos, hm_eq, hm_adj, hm_min⟩ := exists_backSeq_period_of_onCycle hsub hcyc
  have hm3 : 3 ≤ m := by
    by_contra hlt
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · have h1 := hm_adj 0 (by omega)
      rw [hm_eq] at h1
      exact hD.isLoopless.not_adj_self u h1
    · have h0 := hm_adj 0 (by omega)
      have h1 := hm_adj 1 (by omega)
      rw [hm_eq] at h1
      exact hD.isOriented h0 h1
  have hpath_aux : ∀ k < m, ∃ p : F.Walk (backSeq D u k) u,
      p.IsPath ∧
      (∀ x ∈ p.support, ∃ j ≤ k, x = backSeq D u j) ∧
      (∀ e ∈ p.edges, ∃ j < k, e = s(backSeq D u (j + 1), backSeq D u j)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Walk.nil, Walk.IsPath.nil,
        fun x hx ↦ ⟨0, le_rfl, by simpa [backSeq] using hx⟩,
        fun _ he ↦ (List.not_mem_nil he).elim⟩
    | succ k ih =>
      obtain ⟨p, hp, hsupp, hedges⟩ := ih (Nat.lt_of_succ_lt hk)
      have hstep : F.Adj (backSeq D u (k + 1)) (backSeq D u k) :=
        hD.adj_of_adj (hm_adj k (Nat.lt_of_succ_lt hk))
      have hnot_mem : backSeq D u (k + 1) ∉ p.support := by
        intro hmem
        rcases hsupp _ hmem with ⟨j, hjk, heq⟩
        have := backSeq_injOn_of_period hm_eq hm_min hk (by omega) heq
        omega
      refine ⟨Walk.cons hstep p, hp.cons hnot_mem, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨k + 1, le_rfl, rfl⟩
        · rcases hsupp x hx' with ⟨j, hjk, rfl⟩
          exact ⟨j, by omega, rfl⟩
      · intro e he
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · rcases hedges e he' with ⟨j, hjk, rfl⟩
          exact ⟨j, Nat.lt_succ_of_lt hjk, rfl⟩
  obtain ⟨p, hp, _, hedges⟩ := hpath_aux (m - 1) (by omega)
  have hm_pred : (m - 1) + 1 = m := by omega
  have hfirst : F.Adj u (backSeq D u (m - 1)) := by
    have h1 := hD.adj_of_adj (hm_adj (m - 1) (by omega))
    rwa [hm_pred, hm_eq] at h1
  refine ⟨Walk.cons hfirst p, (SimpleGraph.Walk.cons_isCycle_iff p hfirst).mpr ⟨hp, ?_⟩⟩
  intro hmem
  rcases hedges _ hmem with ⟨j, hj, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, h1⟩
  · have := backSeq_injOn_of_period hm_eq hm_min hm_pos (by omega) h0
    omega
  · have hj0 : 0 = j := backSeq_injOn_of_period hm_eq hm_min hm_pos (by omega) h0
    have hm1 : m - 1 = j + 1 := backSeq_injOn_of_period hm_eq hm_min (by omega) (by omega) h1
    omega

private lemma isCycle_of_map {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ →g G₂)
    {u : V} {p : G₁.Walk u u} (hp : (p.map f).IsCycle) : p.IsCycle := by
  refine ⟨⟨⟨List.Nodup.of_map (Sym2.map f)
      (by rw [← Walk.edges_map]; exact hp.isTrail.edges_nodup)⟩,
    fun h ↦ hp.ne_nil (by subst h; rfl)⟩, List.Nodup.of_map f ?_⟩
  have htail := hp.support_nodup
  rw [Walk.support_map, ← List.map_tail] at htail
  exact htail

private lemma map_induce_eq {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
      (p.induce S hp).map (SimpleGraph.Embedding.induce S).toHom = p
  | _, _, .nil, _ => rfl
  | _, _, .cons h q, hp => by
    simp only [Walk.induce, Walk.map_cons]
    congr 1
    exact map_induce_eq S q _

private lemma exists_root_or_onCycle_of_finite_ancestors {D : Digraph V}
    (hfin : ∀ x : V, {y : V | Relation.ReflTransGen D.Adj y x}.Finite) (x : V) :
    (∃ r : V, r ∉ vIn D ∧ Relation.ReflTransGen D.Adj r x) ∨
      (∃ c : V, OnCycle D c ∧ Relation.ReflTransGen D.Adj c x) := by
  by_cases hroot : ∃ r : V, r ∉ vIn D ∧ Relation.ReflTransGen D.Adj r x
  · exact Or.inl hroot
  · right
    push Not at hroot
    have hall : ∀ n : ℕ,
        Relation.ReflTransGen D.Adj (backSeq D x n) x ∧
          D.Adj (backSeq D x (n + 1)) (backSeq D x n) := by
      intro n
      induction n with
      | zero =>
        have hx_in : x ∈ vIn D := by
          by_contra hx; exact hroot x hx .refl
        exact ⟨.refl, inPred_spec (mem_vIn_iff.mp hx_in)⟩
      | succ n ih =>
        have hanc : Relation.ReflTransGen D.Adj (backSeq D x (n + 1)) x := .head ih.2 ih.1
        have hin : backSeq D x (n + 1) ∈ vIn D := by
          by_contra hni; exact hroot _ hni hanc
        exact ⟨hanc, inPred_spec (mem_vIn_iff.mp hin)⟩
    have : Finite {y : V // Relation.ReflTransGen D.Adj y x} := (hfin x).to_subtype
    let f : ℕ → {y : V // Relation.ReflTransGen D.Adj y x} := fun n ↦ ⟨backSeq D x n, (hall n).1⟩
    obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hpath : ∀ a b : ℕ, a < b → Relation.TransGen D.Adj (backSeq D x b) (backSeq D x a) := by
      intro a b hab
      induction b with
      | zero => omega
      | succ b ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
        · exact .head (hall b).2 (ih hlt)
        · exact .single (hall a).2
    have hval : backSeq D x i = backSeq D x j := congrArg Subtype.val hfeq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨backSeq D x i, hval ▸ hpath i j hlt, (hall i).1⟩
    · exact ⟨backSeq D x j, hval.symm ▸ hpath j i hgt, (hall j).1⟩

private lemma exists_cycle_in_component_of_onCycle {D : Digraph V} {F : SimpleGraph V}
    (hD : D.IsOrientationOf F) (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {C : F.ConnectedComponent} {c : V} (hc : c ∈ C.supp) (hcyc : OnCycle D c) :
    ∃ w : (F.induce C.supp).Walk ⟨c, hc⟩ ⟨c, hc⟩, w.IsCycle := by
  classical
  obtain ⟨w0, hw0⟩ := exists_cycle_walk_of_onCycle hD hsub hcyc
  have hmem : ∀ v ∈ w0.support, v ∈ C.supp := by
    intro v hv
    have hreach : F.Reachable c v := ⟨w0.takeUntil v hv⟩
    rw [ConnectedComponent.mem_supp_iff] at hc ⊢
    exact (ConnectedComponent.eq.mpr hreach.symm).trans hc
  refine ⟨w0.induce C.supp hmem, isCycle_of_map (SimpleGraph.Embedding.induce C.supp).toHom ?_⟩
  rwa [map_induce_eq]

private lemma component_acyclic_root_and_cyclic_inDeg {D : Digraph V} {F : SimpleGraph V}
    (hD : D.IsOrientationOf F) (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    (hfin : ∀ x : V, {y : V | Relation.ReflTransGen D.Adj y x}.Finite)
    (C : F.ConnectedComponent) :
    ((F.induce C.supp).IsAcyclic →
      ∃ r ∈ C.supp, r ∉ vIn D ∧
        (∀ v ∈ C.supp, v ≠ r → v ∈ vIn D) ∧
        (∀ v ∈ C.supp, Relation.ReflTransGen D.Adj r v)) ∧
    (¬ (F.induce C.supp).IsAcyclic →
      (∀ v ∈ C.supp, v ∈ vIn D) ∧ ∃ c ∈ C.supp, OnCycle D c) := by
  have hreach_of_rt : ∀ {a b : V}, Relation.ReflTransGen D.Adj a b → F.Reachable a b := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.trans (Adj.reachable (hD.adj_of_adj hstep))
  have hmem_of_rt : ∀ {a b : V}, b ∈ C.supp → Relation.ReflTransGen D.Adj a b → a ∈ C.supp := by
    intro a b hb hab
    rw [ConnectedComponent.mem_supp_iff] at hb ⊢
    exact (ConnectedComponent.eq.mpr (hreach_of_rt hab)).trans hb
  constructor
  · intro hacyc
    obtain ⟨x, hx⟩ := C.nonempty_supp
    have hex_root : ∀ v ∈ C.supp, ∃ r ∈ C.supp, r ∉ vIn D ∧ Relation.ReflTransGen D.Adj r v := by
      intro v hv
      rcases exists_root_or_onCycle_of_finite_ancestors hfin v with
        ⟨r, hr_out, hrv⟩ | ⟨c, hcyc, hcv⟩
      · exact ⟨r, hmem_of_rt hv hrv, hr_out, hrv⟩
      · obtain ⟨w, hw⟩ := exists_cycle_in_component_of_onCycle hD hsub (hmem_of_rt hv hcv) hcyc
        exact (hacyc w hw).elim
    obtain ⟨r, hrC, hr_out, _⟩ := hex_root x hx
    have huniq : ∀ r' ∈ C.supp, r' ∉ vIn D → r' = r := by
      intro r' hr'C hr'_out
      have hreach : F.Reachable r' r := by
        rw [ConnectedComponent.mem_supp_iff] at hrC hr'C
        exact ConnectedComponent.exact (hr'C.trans hrC.symm)
      have hemp : ∀ z, z ∉ vIn D → D.inNeighborSet z = ∅ := fun z hz ↦ by
        ext a; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
        exact fun ha ↦ hz (mem_vIn_iff.mpr ⟨a, ha⟩)
      exact unique_inDeg_zero_of_reachable hD hsub hreach (hemp r' hr'_out) (hemp r hr_out)
    refine ⟨r, hrC, hr_out, fun v hv hvr ↦ by by_contra h; exact hvr (huniq v hv h), fun v hv ↦ ?_⟩
    obtain ⟨r', hr'C, hr'_out, hr'v⟩ := hex_root v hv
    exact (huniq r' hr'C hr'_out) ▸ hr'v
  · intro hnot_acyc
    have hall_in : ∀ v ∈ C.supp, v ∈ vIn D := by
      intro v hv
      by_contra hv_out
      have hDC_sub : ∀ z : C.supp, ((D.induce C.supp).inNeighborSet z).Subsingleton := by
        intro z a ha b hb
        rw [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj] at ha hb
        exact Subtype.ext (hsub z.1 ha hb)
      have hv_emp : (D.induce C.supp).inNeighborSet ⟨v, hv⟩ = ∅ := by
        ext a
        simp only [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj, Set.mem_empty_iff_false,
          iff_false]
        exact fun hav ↦ hv_out (mem_vIn_iff.mpr ⟨a.1, hav⟩)
      have htree : (F.induce C.supp).IsTree :=
        (connected_isTree_iff_exists_inDeg_le_one_orientation_with_zero
          C.connected_toSimpleGraph).mpr
          ⟨D.induce C.supp, hD.induce C.supp, hDC_sub, ⟨v, hv⟩, hv_emp⟩
      exact hnot_acyc htree.isAcyclic
    obtain ⟨x, hx⟩ := C.nonempty_supp
    rcases exists_root_or_onCycle_of_finite_ancestors hfin x with
      ⟨r, hr_out, hrx⟩ | ⟨c, hcyc, hcx⟩
    · exact (hr_out (hall_in r (hmem_of_rt hx hrx))).elim
    · exact ⟨hall_in, c, hmem_of_rt hx hcx, hcyc⟩

end DirectedCycleStructure

/-! ### 3. Critical-Set Finiteness and Well-Founded Countable Exhaustion -/

section CountableExhaustion

variable {V : Type*}

private lemma criticalSet_empty_eq_empty (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) :
    criticalSet G d ∅ = ∅ := by
  have hiter : ∀ n : ℕ, criticalIter G d ∅ n = ∅ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      ext v
      simp only [criticalIter_succ, mem_criticalStep_iff, ih, Set.mem_empty_iff_false, false_or,
        iff_false, not_exists]
      rintro T ⟨hTcard, hT⟩
      rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨u, hu⟩
      rcases (withinDistTwoWithout_iff.mp (hT u hu).2).2 with
        ha | ⟨_, ha, _, _⟩ | ⟨_, ha, _, _, _, _, _⟩ <;> exact ha
  ext v
  simp [mem_criticalSet_iff, hiter]

private lemma criticalSet_finite_of_avgDeg_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {d_crit : ℕ} (hd : 1 ≤ d_crit)
    (havg : ∀ S : Finset V, S.Nonempty →
      G.inducedAverageDegree S < 3 * (1 - 1 / ((d_crit : ℝ) + 1)))
    (X : Finset V) :
    (criticalSet G d_crit (X : Set V)).Finite := by
  by_contra hinf
  obtain ⟨S, hSne, hSlt⟩ := exists_dense_subgraph_of_infinite_criticalSet_strict hd hinf
  exact not_lt_of_ge (le_of_lt (havg S hSne)) hSlt

private lemma outNeighborSet_subset_availNeighbors_of_agreesWith {F : SimpleGraph V}
    {D H : Digraph V} (hD : IsEscapeWay F D) (hag : AgreesWith D H) (x : V) :
    D.outNeighborSet x ⊆ availNeighbors F H x := by
  intro y hy
  rw [mem_availNeighbors_iff]
  have hD_iff := isEscapeWay_iff.mp hD
  have hag_iff := agreesWith_iff.mp hag
  refine ⟨hD_iff.1 hy, fun w hwx hHwy ↦ ?_, fun hHyx ↦ hag_iff.2 hHyx hy⟩
  have hEq := hag_iff.1 y (mem_vIn_iff.mpr ⟨w, hHwy⟩) (mem_vIn_iff.mpr ⟨x, hy⟩)
  have hwD : D.Adj w y := by
    have : w ∈ H.inNeighborSet y := hHwy
    rwa [hEq] at this
  exact hwx (hD_iff.2.2.1 y hwD hy)

private lemma log_bound_for_countable {d Δ : ℕ} (hΔ : 1 ≤ Δ) (hd : 10 ^ 13 * Δ < d) :
    let d_crit := 3 * (10 ^ 7 * Δ + 1)
    5 * 10 ^ 7 * Real.log (max (d : ℝ) 1) + 100 ≤ ((d - d_crit : ℕ) : ℝ) ∧
      ((Δ + 6 : ℕ) : ℝ) ≤ ((d - d_crit : ℕ) : ℝ) / 100 := by
  intro d_crit
  have hdc_le : 2 * d_crit ≤ d := by dsimp only [d_crit]; omega
  have hd_ge : (10 ^ 13 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 10 ^ 13 ≤ d by omega)
  have hmax : max (d : ℝ) 1 = (d : ℝ) := max_eq_left (by linarith)
  have hsub_ge : (d : ℝ) / 2 ≤ ((d - d_crit : ℕ) : ℝ) := by
    have hreal : (d : ℝ) ≤ 2 * ((d - d_crit : ℕ) : ℝ) := by
      exact_mod_cast (show d ≤ 2 * (d - d_crit) by omega)
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le)
      _ = 1 := Real.log_exp 1
  have hlog10_9 : Real.log ((10 : ℝ) ^ 9) ≤ 30 := by
    calc Real.log ((10 : ℝ) ^ 9) ≤ Real.log ((2 : ℝ) ^ 30) :=
          Real.log_le_log (by positivity) (by norm_num)
      _ = 30 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 30 := by linarith
  have hlog_d : Real.log (d : ℝ) ≤ 30 + (d : ℝ) / (10 : ℝ) ^ 9 := by
    have hpos : (0 : ℝ) < (d : ℝ) / (10 : ℝ) ^ 9 := by positivity
    have hsplit : (d : ℝ) = (10 : ℝ) ^ 9 * ((d : ℝ) / (10 : ℝ) ^ 9) := by ring
    have hmul : Real.log (d : ℝ) = Real.log ((10 : ℝ) ^ 9) + Real.log ((d : ℝ) / (10 : ℝ) ^ 9) := by
      conv_lhs => rw [hsplit]
      exact Real.log_mul (by positivity) hpos.ne'
    have hlin : Real.log ((d : ℝ) / (10 : ℝ) ^ 9) ≤ (d : ℝ) / (10 : ℝ) ^ 9 - 1 :=
      Real.log_le_sub_one_of_pos hpos
    calc
      Real.log (d : ℝ) = Real.log ((10 : ℝ) ^ 9) + Real.log ((d : ℝ) / (10 : ℝ) ^ 9) := hmul
      _ ≤ 30 + ((d : ℝ) / (10 : ℝ) ^ 9 - 1) := add_le_add hlog10_9 hlin
      _ ≤ 30 + (d : ℝ) / (10 : ℝ) ^ 9 := by linarith
  constructor
  · rw [hmax]; linarith
  · have hreal : (200 * (Δ + 6 : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show 200 * (Δ + 6) ≤ d by omega)
    push_cast at hreal ⊢
    linarith

private lemma countable_exhaustion_step
    {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj] {d Δ : ℕ}
    (hreg : G.IsRegularOfDegree d) (hΔ : 1 ≤ Δ) (hd : 10 ^ 13 * Δ < d)
    (havg3 : ∀ S : Finset V, S.Nonempty → G.inducedAverageDegree S < 3)
    (hcrit_fin : ∀ X : Finset V, (criticalSet G (3 * (10 ^ 7 * Δ + 1)) (X : Set V)).Finite)
    (Ck : Finset V) (Bk : Digraph V)
    (hCk_closed : (Ck : Set V) = criticalSet G (3 * (10 ^ 7 * Δ + 1)) (Ck : Set V))
    (hBk_esc : IsEscapeWay G Bk)
    (hBk_out : vOut Bk = (Ck : Set V))
    (hBk_deg : ∀ v ∈ Ck, (Bk.outNeighborSet v).ncard = Δ + 6)
    (x : V) :
    ∃ (C' : Finset V) (B' : Digraph V),
      Ck ⊆ C' ∧ x ∈ C' ∧ Bk ≤ B' ∧
      (C' : Set V) = criticalSet G (3 * (10 ^ 7 * Δ + 1)) (C' : Set V) ∧
      IsEscapeWay G B' ∧
      vOut B' = (C' : Set V) ∧
      (∀ v ∈ C', (B'.outNeighborSet v).ncard = Δ + 6) ∧
      (∀ u v : V, B'.Adj u v → ¬ Bk.Adj u v → u ∉ Ck ∧ v ∉ Ck) := by
  classical
  set d_crit := 3 * (10 ^ 7 * Δ + 1)
  by_cases hxCk : x ∈ Ck
  · exact ⟨Ck, Bk, Finset.Subset.rfl, hxCk, le_rfl, hCk_closed, hBk_esc, hBk_out, hBk_deg,
      fun _ _ h1 h2 ↦ (h2 h1).elim⟩
  · let X : Finset V := insert x Ck
    have hC'_fin := hcrit_fin X
    let C' : Finset V := hC'_fin.toFinset
    have hC'_coe : (C' : Set V) = criticalSet G d_crit (X : Set V) :=
      Set.Finite.coe_toFinset hC'_fin
    have hCk_sub_C' : Ck ⊆ C' := fun v hv ↦ by
      rw [← Finset.mem_coe, hC'_coe]
      exact subset_criticalSet G d_crit (X : Set V)
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv))
    have hxC' : x ∈ C' := by
      rw [← Finset.mem_coe, hC'_coe]
      exact subset_criticalSet G d_crit (X : Set V)
        (Finset.mem_coe.mpr (Finset.mem_insert_self x Ck))
    have hC'_closed : (C' : Set V) = criticalSet G d_crit (C' : Set V) := by
      rw [hC'_coe, criticalSet_idem]
    let Cstar : Finset V := C' \ Ck
    let good : V → Finset V := fun v ↦
      (G.neighborFinset v).filter (fun u ↦ u ∈ availNeighbors G (closureK G Bk) v ∧ u ∉ Ck)
    have hgood_card : ∀ v ∈ Cstar, d - d_crit ≤ (good v).card := by
      intro v hv
      have hv_notCrit : v ∉ criticalSet G d_crit (Ck : Set V) := by
        rw [← hCk_closed]; exact (Finset.mem_sdiff.mp hv).2
      let blocked := (G.neighborFinset v).filter
        (WithinDistTwoWithout G v (criticalSet G d_crit (Ck : Set V)))
      have hsub : G.neighborFinset v ⊆ good v ∪ blocked := by
        intro u hu
        rw [Finset.mem_union]
        by_cases hg : u ∈ availNeighbors G (closureK G Bk) v ∧ u ∉ Ck
        · exact Or.inl (Finset.mem_filter.mpr ⟨hu, hg⟩)
        · refine Or.inr (Finset.mem_filter.mpr ⟨hu, ?_⟩)
          have hGvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
          by_cases huCk : u ∈ Ck
          · exact withinDistTwoWithout_iff.mpr ⟨hGvu.ne.symm, Or.inl (hCk_closed ▸ huCk)⟩
          · have hvOut_sub : vOut Bk ⊆ criticalSet G d_crit (Ck : Set V) := by
              rw [hBk_out]; exact hCk_closed.subset
            exact withinDistTwoWithout_of_not_mem_availNeighbors_closureK
              (isEscapeWay_iff.mp hBk_esc).1 hvOut_sub hv_notCrit hGvu (fun h ↦ hg ⟨h, huCk⟩)
      have hdeg_v : (G.neighborFinset v).card = d := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v
      have hbl_lt : blocked.card < d_crit := not_mem_criticalSet_card_blocked_lt hv_notCrit
      have hle : d ≤ (good v).card + blocked.card :=
        hdeg_v ▸ (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    let U₀ : Finset V := Cstar ∪ Cstar.biUnion good
    have hU₀_disj : ∀ z ∈ U₀, z ∉ Ck := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact (Finset.mem_sdiff.mp hz1).2
      · rcases Finset.mem_biUnion.mp hz2 with ⟨v, _, hzg⟩
        exact (Finset.mem_filter.mp hzg).2.2
    let hasExtIn : V → Prop := fun y ↦ ∃ w : V, w ∉ U₀ ∧ (closureK G Bk).Adj w y
    let wit : V → V := fun y ↦ if h : hasExtIn y then Classical.choose h else y
    let W_extra : Finset V := (Cstar.filter hasExtIn).image wit
    let U : Finset V := U₀ ∪ W_extra
    let F_sub : SimpleGraph U := G.induce (U : Set V)
    let H_sub : Digraph U := (closureK G Bk).induce (U : Set V)
    let G_sub : SimpleGraph U :=
      { Adj := fun a b ↦ F_sub.Adj a b ∧ a.1 ∈ U₀ ∧ b.1 ∈ U₀
        symm := ⟨fun _ _ ⟨h, ha, hb⟩ ↦ ⟨h.symm, hb, ha⟩⟩
        loopless := ⟨fun a ⟨h, _, _⟩ ↦ F_sub.loopless.irrefl a h⟩ }
    have hGsub_le : G_sub ≤ F_sub := fun _ _ h ↦ h.1
    have hHsub_le : H_sub ≤ F_sub.toDigraph := fun _ _ h ↦
      closureK_le_toDigraph (isEscapeWay_iff.mp hBk_esc).1 (Digraph.induce_adj.mp h)
    have hHsub_ori : H_sub.IsOriented := hBk_esc.isOriented_closureK.induce (U : Set V)
    have hFsub_deg : ∀ a : U, F_sub.degree a ≤ d := by
      intro a
      have hcard : (F_sub.neighborFinset a).card ≤ (G.neighborFinset a.1).card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun b hb ↦ (SimpleGraph.mem_neighborFinset G a.1 b.1).mpr
            ((SimpleGraph.mem_neighborFinset F_sub a b).mp hb))
          (fun _ _ _ _ h ↦ Subtype.ext h)
      have hdeg_a : (G.neighborFinset a.1).card = d := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg a.1
      simpa [SimpleGraph.card_neighborFinset_eq_degree, hdeg_a] using hcard
    have hFsub_mad : F_sub.maxAverageDegree ≤ 3 := by
      rw [SimpleGraph.maxAverageDegree_le_iff (by norm_num)]
      intro S hSne
      let f : F_sub ↪g G := SimpleGraph.Embedding.induce (U : Set V)
      rw [← SimpleGraph.inducedAverageDegree_map_embedding f S]
      exact le_of_lt (havg3 (S.map f.toEmbedding) hSne.map)
    have havail_iff : ∀ (a : U), a.1 ∈ Cstar → ∀ (b : U),
        b ∈ availNeighborsIn F_sub G_sub H_sub a ↔ b.1 ∈ good a.1 := by
      intro a ha b
      rw [mem_availNeighborsIn_iff, mem_availNeighbors_iff]
      constructor
      · rintro ⟨⟨hFab, hno_in, hnot_ba⟩, _, _, hbU₀⟩
        refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G a.1 b.1).mpr hFab, ?_,
          hU₀_disj b.1 hbU₀⟩
        rw [mem_availNeighbors_iff]
        refine ⟨hFab, fun w hwa hKwb ↦ ?_, fun hba ↦ hnot_ba (Digraph.induce_adj.mpr hba)⟩
        by_cases hwU : w ∈ U
        · exact hno_in ⟨w, hwU⟩ (fun h ↦ hwa (congrArg Subtype.val h)) (Digraph.induce_adj.mpr hKwb)
        · have hwU₀ : w ∉ U₀ := fun h ↦ hwU (Finset.mem_union_left W_extra h)
          rcases Finset.mem_union.mp hbU₀ with hbCstar | hbGood
          · have hext : hasExtIn b.1 := ⟨w, hwU₀, hKwb⟩
            have hwit_spec : wit b.1 ∉ U₀ ∧ (closureK G Bk).Adj (wit b.1) b.1 := by
              dsimp only [wit]
              split_ifs
              exact Classical.choose_spec hext
            have hwit_U : wit b.1 ∈ U := Finset.mem_union_right U₀
              (Finset.mem_image.mpr ⟨b.1, Finset.mem_filter.mpr ⟨hbCstar, hext⟩, rfl⟩)
            have hwit_ne : (⟨wit b.1, hwit_U⟩ : U) ≠ a := fun h ↦
              hwit_spec.1 (by
                have hval : wit b.1 = a.1 := congrArg Subtype.val h
                rw [hval]; exact Finset.mem_union_left _ ha)
            exact hno_in ⟨wit b.1, hwit_U⟩ hwit_ne (Digraph.induce_adj.mpr hwit_spec.2)
          · rcases Finset.mem_biUnion.mp hbGood with ⟨v, hvCstar, hbgv⟩
            have hwv : w ≠ v := fun h ↦ hwU₀ (h ▸ Finset.mem_union_left _ hvCstar)
            exact (mem_availNeighbors_iff.mp (Finset.mem_filter.mp hbgv).2.1).2.1 w hwv hKwb
      · intro hbg
        have hav_mem := mem_availNeighbors_iff.mp (Finset.mem_filter.mp hbg).2.1
        have haU₀ : a.1 ∈ U₀ := Finset.mem_union_left _ ha
        have hbU₀ : b.1 ∈ U₀ :=
          Finset.mem_union_right Cstar (Finset.mem_biUnion.mpr ⟨a.1, ha, hbg⟩)
        exact ⟨⟨hav_mem.1, fun w hwa hKwb ↦
          hav_mem.2.1 w.1 (fun h ↦ hwa (Subtype.ext h)) (Digraph.induce_adj.mp hKwb),
          fun hba ↦ hav_mem.2.2 (Digraph.induce_adj.mp hba)⟩, ⟨hav_mem.1, haU₀, hbU₀⟩⟩
    obtain ⟨D_sub, hDsub_esc, hDsub_leG, hDsub_ag, hDsub_sharp, _⟩ :=
      exists_escapeWay_agreesWith_sharp hGsub_le hHsub_le hHsub_ori hFsub_deg hFsub_mad
    obtain ⟨hlog_thr, hdeg_thr⟩ := log_bound_for_countable hΔ hd
    have hDsub_out_ge : ∀ (v : V) (hv : v ∈ Cstar),
        Δ + 6 ≤ D_sub.outDegree
          ⟨v, Finset.mem_union_left W_extra (Finset.mem_union_left _ hv)⟩ := by
      intro v hv
      set a : U := ⟨v, Finset.mem_union_left W_extra (Finset.mem_union_left _ hv)⟩
      have hcard_eq : (availNeighborsIn F_sub G_sub H_sub a).ncard = (good v).card := by
        have hset : (availNeighborsIn F_sub G_sub H_sub a).ncard =
            (Finset.univ.filter (fun b : U ↦ b.1 ∈ good v)).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext b; simpa using havail_iff a hv b
        rw [hset]
        refine Finset.card_bij (fun b _ ↦ b.1) (fun _ hb ↦ (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦ ?_
        have huU : u ∈ U := Finset.mem_union_left W_extra
          (Finset.mem_union_right Cstar (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩))
        exact ⟨⟨u, huU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      have hge_real : ((d - d_crit : ℕ) : ℝ) ≤
          ((availNeighborsIn F_sub G_sub H_sub a).ncard : ℝ) := by
        exact_mod_cast (hcard_eq.symm ▸ hgood_card v hv)
      have hbound := hDsub_sharp a (hlog_thr.trans hge_real)
      have hdeg_thr' : ((Δ + 6 : ℕ) : ℝ) ≤ ((d - d_crit : ℕ) : ℝ) / 100 := hdeg_thr
      exact_mod_cast (show ((Δ + 6 : ℕ) : ℝ) ≤ (D_sub.outDegree a : ℝ) by linarith)
    let outLift : ∀ v ∈ Cstar, Finset V := fun v hv ↦
      (Finset.univ.filter (fun b : U ↦
        D_sub.Adj ⟨v, Finset.mem_union_left W_extra (Finset.mem_union_left _ hv)⟩ b)).image
        Subtype.val
    have houtLift_card : ∀ (v : V) (hv : v ∈ Cstar), Δ + 6 ≤ (outLift v hv).card := by
      intro v hv
      have hcard : (outLift v hv).card =
          D_sub.outDegree ⟨v, Finset.mem_union_left W_extra (Finset.mem_union_left _ hv)⟩ := by
        rw [Digraph.outDegree_eq_card_filter]
        exact Finset.card_image_of_injective _ Subtype.val_injective
      rw [hcard]; exact hDsub_out_ge v hv
    choose P hP_sub hP_card using fun v hv ↦ Finset.exists_subset_card_eq (houtLift_card v hv)
    let I' : Digraph V := ⟨fun u v ↦ ∃ hu : u ∈ Cstar, v ∈ P u hu⟩
    let liftD : Digraph V := ⟨fun u v ↦ ∃ (hu : u ∈ U) (hv : v ∈ U), D_sub.Adj ⟨u, hu⟩ ⟨v, hv⟩⟩
    have hI'_le_lift : I' ≤ liftD := by
      rintro u v ⟨hu, hvP⟩
      rcases Finset.mem_image.mp (hP_sub u hu hvP) with ⟨b, hb, rfl⟩
      exact ⟨Finset.mem_union_left W_extra (Finset.mem_union_left _ hu), b.2,
        (Finset.mem_filter.mp hb).2⟩
    have hlift_esc : IsEscapeWay G liftD := by
      have hDsub_iff := isEscapeWay_iff.mp hDsub_esc
      rw [isEscapeWay_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro u v ⟨_, _, h⟩; exact hDsub_iff.1 h
      · rintro u v ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hDsub_iff.2.1 h1 h2
      · rintro v u₁ ⟨_, hv, h1⟩ u₂ ⟨_, _, h2⟩
        exact congrArg Subtype.val (hDsub_iff.2.2.1 ⟨v, hv⟩ h1 h2)
      · intro u v hu hv hGuv
        rcases mem_vIn_iff.mp hu with ⟨a, haU, huU, hau⟩
        rcases mem_vIn_iff.mp hv with ⟨b, hbU, hvU, hbv⟩
        rcases hDsub_iff.2.2.2 (mem_vIn_iff.mpr ⟨⟨a, haU⟩, hau⟩)
            (mem_vIn_iff.mpr ⟨⟨b, hbU⟩, hbv⟩) hGuv with h | h
        · exact Or.inl ⟨huU, hvU, h⟩
        · exact Or.inr ⟨hvU, huU, h⟩
    have hI'_esc : IsEscapeWay G I' := hlift_esc.anti hI'_le_lift
    have hI'_good : ∀ u v : V, I'.Adj u v → u ∈ Cstar ∧ v ∈ good u := by
      rintro u v ⟨hu, hvP⟩
      refine ⟨hu, ?_⟩
      rcases Finset.mem_image.mp (hP_sub u hu hvP) with ⟨b, hb, rfl⟩
      set a : U := ⟨u, Finset.mem_union_left W_extra (Finset.mem_union_left _ hu)⟩
      have hadj : D_sub.Adj a b := (Finset.mem_filter.mp hb).2
      exact (havail_iff a hu b).mp (mem_availNeighborsIn_iff.mpr
        ⟨outNeighborSet_subset_availNeighbors_of_agreesWith hDsub_esc hDsub_ag a hadj,
          hDsub_leG hadj⟩)
    have hB'_esc : IsEscapeWay G (Bk ⊔ I') := by
      rw [isEscapeWay_sup_iff_outNeighborSet_subset_availNeighbors hBk_esc hI'_esc]
      exact fun u v huv ↦ (Finset.mem_filter.mp (hI'_good u v huv).2).2.1
    refine ⟨C', Bk ⊔ I', hCk_sub_C', hxC', le_sup_left, hC'_closed, hB'_esc, ?_, ?_, ?_⟩
    · ext u
      simp only [mem_vOut_iff, Digraph.sup_adj, Finset.mem_coe]
      constructor
      · rintro ⟨v, hBk | hI'⟩
        · exact hCk_sub_C' (by rw [← Finset.mem_coe, ← hBk_out]; exact mem_vOut_iff.mpr ⟨v, hBk⟩)
        · exact (Finset.mem_sdiff.mp hI'.1).1
      · intro huC'
        by_cases huCk : u ∈ Ck
        · have huOut : u ∈ vOut Bk := by rw [hBk_out]; exact huCk
          rcases mem_vOut_iff.mp huOut with ⟨v, hv⟩
          exact ⟨v, Or.inl hv⟩
        · have huCs : u ∈ Cstar := Finset.mem_sdiff.mpr ⟨huC', huCk⟩
          rcases Finset.card_pos.mp (by rw [hP_card u huCs]; omega) with ⟨v, hv⟩
          exact ⟨v, Or.inr ⟨huCs, hv⟩⟩
    · intro v hvC'
      by_cases hvCk : v ∈ Ck
      · have hset : (Bk ⊔ I').outNeighborSet v = Bk.outNeighborSet v := by
          ext u; simp only [Digraph.mem_outNeighborSet_iff, Digraph.sup_adj, or_iff_left_iff_imp]
          exact fun hI' ↦ ((Finset.mem_sdiff.mp hI'.1).2 hvCk).elim
        rw [hset]; exact hBk_deg v hvCk
      · have hvCs : v ∈ Cstar := Finset.mem_sdiff.mpr ⟨hvC', hvCk⟩
        have hset : (Bk ⊔ I').outNeighborSet v = (P v hvCs : Set V) := by
          ext u; simp only [Digraph.mem_outNeighborSet_iff, Digraph.sup_adj, Finset.mem_coe]
          exact ⟨fun h ↦ h.elim (fun hBk ↦
            (hvCk (by rw [← Finset.mem_coe, ← hBk_out]; exact mem_vOut_iff.mpr ⟨u, hBk⟩)).elim)
            (fun hI' ↦ hI'.2), fun huP ↦ Or.inr ⟨hvCs, huP⟩⟩
        rw [hset, Set.ncard_coe_finset, hP_card v hvCs]
    · intro u v hsup hnotBk
      have hg := hI'_good u v (hsup.resolve_left hnotBk)
      exact ⟨(Finset.mem_sdiff.mp hg.1).2, (Finset.mem_filter.mp hg.2).2.2⟩

private lemma exists_spanning_escapeWay_with_finite_ancestors
    [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {d Δ : ℕ} (hreg : G.IsRegularOfDegree d) (hΔ : 1 ≤ Δ) (hd : 10 ^ 13 * Δ < d)
    (hcheeg : (d : ℝ) - 3 + 1 / (10 ^ 7 * (Δ : ℝ) + 1) < edgeCheegerConstant G) :
    ∃ B : Digraph V,
      IsEscapeWay G B ∧
      (∀ u : V, (B.outNeighborSet u).Finite ∧ (B.outNeighborSet u).ncard = Δ + 6) ∧
      (∀ x : V, {y : V | Relation.ReflTransGen B.Adj y x}.Finite) := by
  classical
  set d_crit := 3 * (10 ^ 7 * Δ + 1)
  have hd_crit_ge : 1 ≤ d_crit := by dsimp only [d_crit]; omega
  have havg_bound : ∀ S : Finset V, S.Nonempty →
      G.inducedAverageDegree S < 3 - 1 / (10 ^ 7 * (Δ : ℝ) + 1) := fun S hSne ↦
    inducedAverageDegree_lt_of_edgeCheegerConstant_gt hreg (by linarith) hSne
  have havg3 : ∀ S : Finset V, S.Nonempty → G.inducedAverageDegree S < 3 := fun S hSne ↦ by
    have hpos : (0 : ℝ) < 1 / (10 ^ 7 * (Δ : ℝ) + 1) := by positivity
    linarith [havg_bound S hSne]
  have hcrit_fin : ∀ X : Finset V, (criticalSet G d_crit (X : Set V)).Finite := fun X ↦ by
    refine criticalSet_finite_of_avgDeg_lt hd_crit_ge (fun S hSne ↦ ?_) X
    set A : ℝ := 10 ^ 7 * (Δ : ℝ) + 1
    have hApos : 0 < A := by positivity
    have hdc_cast : (d_crit : ℝ) + 1 = 3 * A + 1 := by dsimp only [d_crit, A]; push_cast; ring
    have h1 : 3 / (3 * A + 1) < 1 / A := by
      rw [div_lt_div_iff₀ (by positivity) hApos]; linarith
    have hrew : 3 * (1 - 1 / (3 * A + 1)) = 3 - 3 / (3 * A + 1) := by ring
    rw [hdc_cast, hrew]
    linarith [havg_bound S hSne]
  obtain ⟨e, he_surj⟩ := exists_surjective_nat V
  let State := {p : Finset V × Digraph V //
    (p.1 : Set V) = criticalSet G d_crit (p.1 : Set V) ∧
    IsEscapeWay G p.2 ∧
    vOut p.2 = (p.1 : Set V) ∧
    ∀ v ∈ p.1, (p.2.outNeighborSet v).ncard = Δ + 6}
  let init : State := ⟨(∅, ⊥), by simp [criticalSet_empty_eq_empty G hd_crit_ge],
    isEscapeWay_bot G, by simp, by simp⟩
  have hstep_fn : ∀ (k : ℕ) (s : State),
      ∃ s' : State, s.1.1 ⊆ s'.1.1 ∧ e k ∈ s'.1.1 ∧ s.1.2 ≤ s'.1.2 ∧
        ∀ u v : V, s'.1.2.Adj u v → ¬ s.1.2.Adj u v → u ∉ s.1.1 ∧ v ∉ s.1.1 := by
    intro k s
    obtain ⟨C', B', hsub, hx, hle, hcl, hesc, hout, hdeg, hnoback⟩ :=
      countable_exhaustion_step hreg hΔ hd havg3 hcrit_fin s.1.1 s.1.2
        s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 (e k)
    exact ⟨⟨(C', B'), hcl, hesc, hout, hdeg⟩, hsub, hx, hle, hnoback⟩
  let seq : ℕ → State := Nat.rec init (fun k s ↦ Classical.choose (hstep_fn k s))
  have hseq_step : ∀ k : ℕ,
      (seq k).1.1 ⊆ (seq (k + 1)).1.1 ∧
      e k ∈ (seq (k + 1)).1.1 ∧
      (seq k).1.2 ≤ (seq (k + 1)).1.2 ∧
      ∀ u v : V, (seq (k + 1)).1.2.Adj u v → ¬ (seq k).1.2.Adj u v →
        u ∉ (seq k).1.1 ∧ v ∉ (seq k).1.1 :=
    fun k ↦ Classical.choose_spec (hstep_fn k (seq k))
  let C : ℕ → Finset V := fun k ↦ (seq k).1.1
  let Bseq : ℕ → Digraph V := fun k ↦ (seq k).1.2
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun k ↦ (hseq_step k).1
  have hB_mono : Monotone Bseq := monotone_nat_of_le_succ fun k ↦ (hseq_step k).2.2.1
  let B : Digraph V := ⟨fun u v ↦ ∃ k : ℕ, (Bseq k).Adj u v⟩
  have hB_esc : IsEscapeWay G B := by
    rw [isEscapeWay_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro u v ⟨k, h⟩
      exact (isEscapeWay_iff.mp (seq k).2.2.1).1 h
    · rintro u v ⟨k₁, h1⟩ ⟨k₂, h2⟩
      exact (isEscapeWay_iff.mp (seq (max k₁ k₂)).2.2.1).2.1
        (hB_mono (le_max_left k₁ k₂) h1) (hB_mono (le_max_right k₁ k₂) h2)
    · rintro v u₁ ⟨k₁, h1⟩ u₂ ⟨k₂, h2⟩
      exact (isEscapeWay_iff.mp (seq (max k₁ k₂)).2.2.1).2.2.1 v
        (hB_mono (le_max_left k₁ k₂) h1) (hB_mono (le_max_right k₁ k₂) h2)
    · intro x y hx hy hGxy
      rcases mem_vIn_iff.mp hx with ⟨a, k₁, h1⟩
      rcases mem_vIn_iff.mp hy with ⟨b, k₂, h2⟩
      set k := max k₁ k₂
      rcases (isEscapeWay_iff.mp (seq k).2.2.1).2.2.2
          (mem_vIn_iff.mpr ⟨a, hB_mono (le_max_left k₁ k₂) h1⟩)
          (mem_vIn_iff.mpr ⟨b, hB_mono (le_max_right k₁ k₂) h2⟩) hGxy with h | h
      · exact Or.inl ⟨k, h⟩
      · exact Or.inr ⟨k, h⟩
  have hex_mem : ∀ u : V, ∃ k : ℕ, u ∈ C k := fun u ↦ by
    obtain ⟨n, rfl⟩ := he_surj u
    exact ⟨n + 1, (hseq_step n).2.1⟩
  let step : V → ℕ := fun u ↦ Nat.find (hex_mem u)
  have hstep_mem : ∀ u : V, u ∈ C (step u) := fun u ↦ Nat.find_spec (hex_mem u)
  have hstep_pos : ∀ u : V, 0 < step u := fun u ↦ by
    by_contra h0
    have hu0 : u ∈ C 0 := (show step u = 0 by omega) ▸ hstep_mem u
    simp [C, seq, init] at hu0
  have hstep_prev : ∀ u : V, u ∉ C (step u - 1) := fun u ↦ by
    have hlt : step u - 1 < Nat.find (hex_mem u) := by
      have hp := hstep_pos u
      dsimp only [step] at hp ⊢
      omega
    exact Nat.find_min (hex_mem u) hlt
  have hout_stab : ∀ u : V, B.outNeighborSet u = (Bseq (step u)).outNeighborSet u := by
    intro u; ext v; simp only [Digraph.mem_outNeighborSet_iff]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hle : k ≤ step u
      · exact hB_mono hle hk
      · have hdown : ∀ m : ℕ, step u ≤ m → (Bseq m).Adj u v → (Bseq (step u)).Adj u v := by
          intro m hm
          induction m with
          | zero => have := hstep_pos u; omega
          | succ m ih =>
            intro hsucc
            by_cases heq : step u = m + 1
            · exact heq ▸ hsucc
            · have hle' : step u ≤ m := by omega
              have hm_adj : (Bseq m).Adj u v := by
                by_contra hnot
                exact ((hseq_step m).2.2.2 u v hsucc hnot).1 (hC_mono hle' (hstep_mem u))
              exact ih hle' hm_adj
        exact hdown k (by omega) hk
    · exact fun h ↦ ⟨step u, h⟩
  have hstep_mono : ∀ u v : V, B.Adj u v → step u ≤ step v := by
    intro u v huv
    have huv_s : (Bseq (step u)).Adj u v := by
      have : v ∈ (Bseq (step u)).outNeighborSet u := (hout_stab u) ▸ huv
      exact this
    set s' := step u - 1
    have hs_eq : step u = s' + 1 := by have := hstep_pos u; omega
    have hnot_prev : ¬ (Bseq s').Adj u v := fun hprev ↦ hstep_prev u (by
      rw [← Finset.mem_coe, ← (seq s').2.2.2.1]; exact mem_vOut_iff.mpr ⟨v, hprev⟩)
    have hv_not : v ∉ C s' := ((hseq_step s').2.2.2 u v (hs_eq ▸ huv_s) hnot_prev).2
    by_contra hlt
    exact hv_not (hC_mono (by omega : step v ≤ s') (hstep_mem v))
  refine ⟨B, hB_esc, fun u ↦ ?_, fun x ↦ (C (step x)).finite_toSet.subset fun y hy ↦ ?_⟩
  · refine ⟨(G.neighborFinset u).finite_toSet.subset fun v hv ↦
        (SimpleGraph.mem_neighborFinset G u v).mpr ((isEscapeWay_iff.mp hB_esc).1 hv), ?_⟩
    rw [hout_stab u]
    exact (seq (step u)).2.2.2.2 u (hstep_mem u)
  · have hle : step y ≤ step x := by
      induction hy with
      | refl => exact le_rfl
      | tail _ hstep ih => exact le_trans ih (hstep_mono _ _ hstep)
    exact hC_mono hle (hstep_mem y)

end CountableExhaustion

/-! ### 4. Main Countable Expander Theorem (`thm:countable`) -/

section CountableTheorem

private lemma thm_countable_empty {V : Type*} [IsEmpty V] (G : SimpleGraph V) (Δ : ℕ) :
    ∃ (F : SimpleGraph V) (_ : F.LocallyFinite),
      IsDeltaAryPseudoforest Δ F ∧
      IsComponentWiseInduced F G ∧
      ∃ del : F.ConnectedComponent → V,
        (∀ C : F.ConnectedComponent, del C ∈ C.supp) ∧
        (F.induce (Set.range del)ᶜ).IsAcyclic ∧
        (∀ u v : V, u ∉ Set.range del → v ∉ Set.range del → G.Adj u v → F.Adj u v) := by
  let hlf : (⊥ : SimpleGraph V).LocallyFinite := fun v ↦ IsEmpty.elim inferInstance v
  refine ⟨⊥, hlf, ?_, ?_,
    fun C ↦ IsEmpty.elim inferInstance C.nonempty_supp.some,
    fun C ↦ IsEmpty.elim inferInstance C.nonempty_supp.some,
    fun x ↦ IsEmpty.elim inferInstance x.1,
    fun u _ _ _ _ ↦ IsEmpty.elim inferInstance u⟩
  · rw [isDeltaAryPseudoforest_def]
    exact ⟨isPseudoforest_iff_exists_inDeg_le_one_orientation.mpr
      ⟨⊥, ⟨isOriented_bot, by ext u; exact IsEmpty.elim inferInstance u⟩,
        fun v ↦ IsEmpty.elim inferInstance v⟩,
      fun C ↦ IsEmpty.elim inferInstance C.nonempty_supp.some⟩
  · rw [isComponentWiseInduced_def]
    exact ⟨bot_le, fun _ u _ _ _ _ ↦ IsEmpty.elim inferInstance u⟩

private lemma thm_countable_delta_zero {V : Type*} (G : SimpleGraph V) :
    ∃ (F : SimpleGraph V) (_ : F.LocallyFinite),
      IsDeltaAryPseudoforest 0 F ∧
      IsComponentWiseInduced F G ∧
      ∃ del : F.ConnectedComponent → V,
        (∀ C : F.ConnectedComponent, del C ∈ C.supp) ∧
        (F.induce (Set.range del)ᶜ).IsAcyclic ∧
        (∀ u v : V, u ∉ Set.range del → v ∉ Set.range del → G.Adj u v → F.Adj u v) := by
  classical
  let hlf : (⊥ : SimpleGraph V).LocallyFinite := fun _ ↦ Fintype.ofFinset ∅ (by simp)
  have hbot_eq : ∀ {u v : V}, (⊥ : SimpleGraph V).Reachable u v → u = v := by
    intro u v ⟨w⟩
    cases w with
    | nil => rfl
    | cons h _ => exact h.elim
  have hbot_pf : (⊥ : SimpleGraph V).IsPseudoforest :=
    isPseudoforest_iff_exists_inDeg_le_one_orientation.mpr
      ⟨⊥, ⟨isOriented_bot, by ext u v; simp [Digraph.toSimpleGraphInclusive]⟩,
        fun _ _ h ↦ h.elim⟩
  let del : (⊥ : SimpleGraph V).ConnectedComponent → V := fun C ↦ C.nonempty_supp.some
  have hdel_mem : ∀ C : (⊥ : SimpleGraph V).ConnectedComponent, del C ∈ C.supp :=
    fun C ↦ C.nonempty_supp.some_mem
  have hsupp_eq : ∀ (C : (⊥ : SimpleGraph V).ConnectedComponent) (v : V),
      v ∈ C.supp → v = del C := fun C v hv ↦ hbot_eq (ConnectedComponent.exact
    (((ConnectedComponent.mem_supp_iff C v).mp hv).trans
      ((ConnectedComponent.mem_supp_iff C (del C)).mp (hdel_mem C)).symm))
  refine ⟨⊥, hlf, ?_, ?_, del, hdel_mem, ?_, ?_⟩
  · rw [isDeltaAryPseudoforest_def]
    refine ⟨hbot_pf, fun C ↦ Or.inl ⟨?_, ⟨del C, hdel_mem C⟩, ?_, fun v hne ↦
      (hne (Subtype.ext (hsupp_eq C v.1 v.2))).elim⟩⟩
    · intro x c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ => exact h.elim
    · simp [SimpleGraph.degree, hlf]
  · rw [isComponentWiseInduced_def]
    refine ⟨bot_le, fun C u v hu hv hGuv ↦ ?_⟩
    exact (G.loopless.irrefl u (((hsupp_eq C u hu).trans (hsupp_eq C v hv).symm) ▸ hGuv)).elim
  · intro x c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => exact h.elim
  · intro u _ hu _ _
    let C := (⊥ : SimpleGraph V).connectedComponentMk u
    exact (hu ⟨C, (hsupp_eq C u ((ConnectedComponent.mem_supp_iff C u).mpr rfl)).symm⟩).elim

/-- **Theorem `thm:countable` of Girão and Hurley (`arXiv:2406.04260`)**: there exists a universal
constant $\varepsilon > 0$ such that if $G$ is a countable locally finite $d$-regular graph with
$\Delta < \varepsilon d$ and edge Cheeger constant $h(G) > d - 3 + 1 / (10^7 \Delta + 1)$, then
$G$ contains a spanning component-wise induced $\Delta$-ary pseudoforest $F$ which can be turned
into an induced forest of $G$ by deleting one vertex from each connected component of $F$. -/
theorem thm_countable :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] {d Δ : ℕ},
        G.IsRegularOfDegree d →
        (Δ : ℝ) < ε * (d : ℝ) →
        (d : ℝ) - 3 + 1 / (10 ^ 7 * (Δ : ℝ) + 1) < edgeCheegerConstant G →
        ∃ (F : SimpleGraph V) (_ : F.LocallyFinite),
          IsDeltaAryPseudoforest Δ F ∧
          IsComponentWiseInduced F G ∧
          ∃ del : F.ConnectedComponent → V,
            (∀ C : F.ConnectedComponent, del C ∈ C.supp) ∧
            (F.induce (Set.range del)ᶜ).IsAcyclic ∧
            (∀ u v : V, u ∉ Set.range del → v ∉ Set.range del → G.Adj u v → F.Adj u v) := by
  refine ⟨1 / 10 ^ 13, by norm_num, ?_⟩
  intro V _ G _ d Δ hreg hΔd hcheeg
  classical
  by_cases hemp : IsEmpty V
  · exact thm_countable_empty G Δ
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    by_cases hΔ0 : Δ = 0
    · subst hΔ0; exact thm_countable_delta_zero G
    · have hΔ1 : 1 ≤ Δ := by omega
      have hd_nat : 10 ^ 13 * Δ < d := by
        exact_mod_cast (show (10 ^ 13 * Δ : ℝ) < (d : ℝ) by linarith)
      have havg3 : ∀ S : Finset V, S.Nonempty → G.inducedAverageDegree S < 3 := fun S hSne ↦ by
        have hlt := inducedAverageDegree_lt_of_edgeCheegerConstant_gt hreg
          (M := 3 - 1 / (10 ^ 7 * (Δ : ℝ) + 1)) (by linarith) hSne
        have hpos : (0 : ℝ) < 1 / (10 ^ 7 * (Δ : ℝ) + 1) := by positivity
        linarith
      obtain ⟨B, hB_esc, hB_out, hB_fin_anc⟩ :=
        exists_spanning_escapeWay_with_finite_ancestors hreg hΔ1 hd_nat hcheeg
      have hB_sub : ∀ v : V, (B.inNeighborSet v).Subsingleton := (isEscapeWay_iff.mp hB_esc).2.2.1
      have hB_ori : B.IsOriented := (isEscapeWay_iff.mp hB_esc).2.1
      have hB_leG : B ≤ G.toDigraph := (isEscapeWay_iff.mp hB_esc).1
      let FB : SimpleGraph V := B.toSimpleGraphInclusive
      have hB_isOri : B.IsOrientationOf FB := ⟨hB_ori, rfl⟩
      have hreach_B : ∀ {a b : V}, Relation.ReflTransGen B.Adj a b → FB.Reachable a b := by
        intro a b h
        induction h with
        | refl => exact .refl _
        | tail _ hst ih => exact ih.trans (Adj.reachable (hB_isOri.adj_of_adj hst))
      let outB : V → Finset V := fun u ↦ (hB_out u).1.toFinset
      have houtB_mem : ∀ u v : V, v ∈ outB u ↔ B.Adj u v := fun u v ↦ by simp [outB]
      have houtB_card : ∀ u : V, (outB u).card = Δ + 6 := fun u ↦ by
        have h := (hB_out u).2
        rwa [← Set.Finite.coe_toFinset (hB_out u).1, Set.ncard_coe_finset] at h
      have hex_keep : ∀ u : V, ∃ K : Finset V, K ⊆ outB u ∧ K.card = Δ ∧
          (∀ s : V, B.Adj u s → Relation.ReflTransGen B.Adj s u → s ∈ K) ∧
          (∀ r : V, ¬ OnCycle B u → r ∉ vIn B → Relation.ReflTransGen B.Adj r u → u ≠ r →
            ∀ w ∈ K, ¬ G.Adj r w) := by
        intro u
        by_cases hcyc : OnCycle B u
        · have hhead_gen : ∀ {x y : V}, Relation.TransGen B.Adj x y →
              ∃ s₀ : V, B.Adj x s₀ ∧ Relation.ReflTransGen B.Adj s₀ y := by
            intro x y h
            induction h with
            | single h1 => exact ⟨_, h1, .refl⟩
            | tail _ h2 ih =>
              rcases ih with ⟨s₀, hs₀, hrt⟩
              exact ⟨s₀, hs₀, hrt.tail h2⟩
          rcases hhead_gen hcyc with ⟨s₀, hus₀, hs₀u⟩
          have hs₀_mem : s₀ ∈ outB u := (houtB_mem u s₀).mpr hus₀
          have herase_card : Δ - 1 ≤ ((outB u).erase s₀).card := by
            rw [Finset.card_erase_of_mem hs₀_mem, houtB_card u]; omega
          obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq herase_card
          have hs₀_notR : s₀ ∉ R := fun h ↦ (Finset.notMem_erase s₀ (outB u)) (hRsub h)
          refine ⟨insert s₀ R, Finset.insert_subset hs₀_mem
            (hRsub.trans (Finset.erase_subset s₀ (outB u))),
            by rw [Finset.card_insert_of_notMem hs₀_notR, hRcard]; omega,
            fun s hus hsu ↦ (unique_cycle_succ hB_sub ⟨hus, hsu⟩ ⟨hus₀, hs₀u⟩) ▸
              Finset.mem_insert_self s₀ R,
            fun _ hnc _ _ _ _ _ ↦ (hnc hcyc).elim⟩
        · by_cases hroot : ∃ r : V, r ∉ vIn B ∧ Relation.ReflTransGen B.Adj r u ∧ u ≠ r
          · rcases hroot with ⟨r₀, hr₀_out, hr₀u, hur₀⟩
            let rem : Finset V := (outB u).filter (fun w ↦ ¬ G.Adj r₀ w)
            let bad : Finset V := (outB u).filter (fun w ↦ G.Adj r₀ w)
            have hbad_le : bad.card ≤ 5 :=
              card_commonNeighbors_le_five_of_avgDeg_lt_three havg3 hur₀ fun w hw ↦
                ⟨hB_leG ((houtB_mem u w).mp (Finset.mem_filter.mp hw).1),
                  (Finset.mem_filter.mp hw).2⟩
            have hsum : bad.card + rem.card = (outB u).card :=
              Finset.card_filter_add_card_filter_not (s := outB u) (p := fun w ↦ G.Adj r₀ w)
            obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq
              (show Δ ≤ rem.card by rw [houtB_card u] at hsum; omega)
            refine ⟨K, hKsub.trans (Finset.filter_subset _ _), hKcard,
              fun s hus hsu ↦ (hcyc (Relation.TransGen.head' hus hsu)).elim, ?_⟩
            intro r _ hr_out hru _ w hwK
            have hemp_in : ∀ z, z ∉ vIn B → B.inNeighborSet z = ∅ := fun z hz ↦ by
              ext a; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
              exact fun ha ↦ hz (mem_vIn_iff.mpr ⟨a, ha⟩)
            have hr_eq : r = r₀ := unique_inDeg_zero_of_reachable hB_isOri hB_sub
              ((hreach_B hru).trans (hreach_B hr₀u).symm) (hemp_in r hr_out) (hemp_in r₀ hr₀_out)
            exact hr_eq ▸ (Finset.mem_filter.mp (hKsub hwK)).2
          · obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq
              (show Δ ≤ (outB u).card by rw [houtB_card u]; omega)
            exact ⟨K, hKsub, hKcard,
              fun s hus hsu ↦ (hcyc (Relation.TransGen.head' hus hsu)).elim,
              fun r _ hr_out hru hur _ _ ↦ (hroot ⟨r, hr_out, hru, hur⟩).elim⟩
      choose keepOut hkeep_sub hkeep_card hkeep_cyc hkeep_root using hex_keep
      let D : Digraph V := ⟨fun u v ↦ v ∈ keepOut u⟩
      have hD_le_B : D ≤ B := fun u v h ↦ (houtB_mem u v).mp (hkeep_sub u h)
      have hD_esc : IsEscapeWay G D := hB_esc.anti hD_le_B
      have hD_ori : D.IsOriented := (isEscapeWay_iff.mp hD_esc).2.1
      have hD_sub : ∀ v : V, (D.inNeighborSet v).Subsingleton := (isEscapeWay_iff.mp hD_esc).2.2.1
      let F : SimpleGraph V := D.toSimpleGraphInclusive
      have hD_isOri : D.IsOrientationOf F := ⟨hD_ori, rfl⟩
      have hFG : F ≤ G := fun _ _ huv ↦
        (hD_isOri.adj_or_adj_of_adj huv).elim (fun h ↦ (isEscapeWay_iff.mp hD_esc).1 h)
          (fun h ↦ ((isEscapeWay_iff.mp hD_esc).1 h).symm)
      let hF_lf : F.LocallyFinite := fun v ↦
        ((G.neighborFinset v).finite_toSet.subset fun w hw ↦
          (SimpleGraph.mem_neighborFinset G v w).mpr (hFG hw)).fintype
      have hrt_D_to_B : ∀ {a b : V}, Relation.ReflTransGen D.Adj a b →
          Relation.ReflTransGen B.Adj a b := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hst ih => exact ih.tail (hD_le_B hst)
      have hD_fin_anc : ∀ x : V, {y : V | Relation.ReflTransGen D.Adj y x}.Finite :=
        fun x ↦ (hB_fin_anc x).subset fun _ hy ↦ hrt_D_to_B hy
      have hF_deg : ∀ u : V,
          (u ∉ vIn D → F.degree u = Δ) ∧ (u ∈ vIn D → F.degree u = Δ + 1) := by
        intro u
        have hF_nbr : F.neighborSet u = (keepOut u : Set V) ∪ D.inNeighborSet u := by
          ext v; simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Finset.mem_coe,
            Digraph.mem_inNeighborSet_iff]
          exact ⟨fun huv ↦ hD_isOri.adj_or_adj_of_adj huv,
            fun h ↦ h.elim hD_isOri.adj_of_adj fun h' ↦ (hD_isOri.adj_of_adj h').symm⟩
        have hdisj : Disjoint (keepOut u : Set V) (D.inNeighborSet u) :=
          Set.disjoint_left.mpr fun _ hv1 hv2 ↦ hD_ori hv1 hv2
        constructor
        · intro hu_out
          have hin_emp : D.inNeighborSet u = ∅ := by
            ext a; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
            exact fun ha ↦ hu_out (mem_vIn_iff.mpr ⟨a, ha⟩)
          rw [← SimpleGraph.ncard_neighborSet, hF_nbr, hin_emp, Set.union_empty,
            Set.ncard_coe_finset, hkeep_card u]
        · intro hu_in
          rcases mem_vIn_iff.mp hu_in with ⟨p, hpu⟩
          have hin_sing : D.inNeighborSet u = {p} := by
            ext a; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
            exact ⟨fun ha ↦ hD_sub u ha hpu, fun h ↦ h ▸ hpu⟩
          rw [← SimpleGraph.ncard_neighborSet, hF_nbr, hin_sing,
            Set.ncard_union_eq (by rwa [hin_sing] at hdisj) (keepOut u).finite_toSet
              (Set.finite_singleton p),
            Set.ncard_coe_finset, hkeep_card u, Set.ncard_singleton]
      have hF_pf : F.IsPseudoforest :=
        isPseudoforest_iff_exists_inDeg_le_one_orientation.mpr ⟨D, hD_isOri, hD_sub⟩
      have hF_delta : IsDeltaAryPseudoforest Δ F := by
        rw [isDeltaAryPseudoforest_def]
        refine ⟨hF_pf, fun C ↦ ?_⟩
        have hcomp := component_acyclic_root_and_cyclic_inDeg hD_isOri hD_sub hD_fin_anc C
        by_cases hacyc : (F.induce C.supp).IsAcyclic
        · obtain ⟨r, hrC, hr_out, hothers, _⟩ := hcomp.1 hacyc
          exact Or.inl ⟨hacyc, ⟨r, hrC⟩, (hF_deg r).1 hr_out, fun v hv ↦
            (hF_deg v.1).2 (hothers v.1 v.2 (fun h ↦ hv (Subtype.ext h)))⟩
        · exact Or.inr ⟨hacyc, fun v ↦ (hF_deg v.1).2 ((hcomp.2 hacyc).1 v.1 v.2)⟩
      have hF_cwi : IsComponentWiseInduced F G := by
        rw [isComponentWiseInduced_def]
        refine ⟨hFG, fun C u v hu hv hGuv ↦ ?_⟩
        have hcomp := component_acyclic_root_and_cyclic_inDeg hD_isOri hD_sub hD_fin_anc C
        have hcase : ∀ a b : V, a ∈ C.supp → b ∈ C.supp → a ∉ vIn D → G.Adj a b → F.Adj a b := by
          intro a b haC hbC ha_out hGab
          have hacyc : (F.induce C.supp).IsAcyclic := by
            by_contra hna; exact ha_out ((hcomp.2 hna).1 a haC)
          obtain ⟨r, hrC, _, hothers, hrt⟩ := hcomp.1 hacyc
          have har : a = r := by by_contra hne; exact ha_out (hothers a haC hne)
          subst har
          have hb_in : b ∈ vIn D := hothers b hbC (G.ne_of_adj hGab).symm
          rcases mem_vIn_iff.mp hb_in with ⟨p, hpb⟩
          by_cases hpa : p = a
          · exact hD_isOri.adj_of_adj (hpa ▸ hpb)
          · exfalso
            have hpC : p ∈ C.supp := by
              rw [ConnectedComponent.mem_supp_iff] at hbC ⊢
              exact (ConnectedComponent.eq.mpr (Adj.reachable (hD_isOri.adj_of_adj hpb))).trans hbC
            have hap_B : Relation.ReflTransGen B.Adj a p := hrt_D_to_B (hrt p hpC)
            have hab_B : Relation.ReflTransGen B.Adj a b := hrt_D_to_B (hrt b hbC)
            by_cases ha_inB : a ∈ vIn B
            · rcases (isEscapeWay_iff.mp hB_esc).2.2.2 ha_inB (vIn_mono hD_le_B hb_in) hGab with
                hBab | hBba
              · exact hpa (hB_sub b (hD_le_B hpb) hBab)
              · exact ha_out (mem_vIn_iff.mpr ⟨b, hkeep_cyc b a hBba hab_B⟩)
            · have hp_not_cyc : ¬ OnCycle B p := fun hcyc ↦ by
                have ha_reach : FB.Reachable a p := hreach_B hap_B
                let CB := FB.connectedComponentMk p
                have hpCB : p ∈ CB.supp := (ConnectedComponent.mem_supp_iff CB p).mpr rfl
                have haCB : a ∈ CB.supp :=
                  (ConnectedComponent.mem_supp_iff CB a).mpr (ConnectedComponent.eq.mpr ha_reach)
                obtain ⟨w, hw⟩ := exists_cycle_in_component_of_onCycle hB_isOri hB_sub hpCB hcyc
                exact ha_inB ((component_acyclic_root_and_cyclic_inDeg
                  hB_isOri hB_sub hB_fin_anc CB).2 (fun h ↦ h w hw) |>.1 a haCB)
              exact hkeep_root p a hp_not_cyc ha_inB hap_B hpa b hpb hGab
        by_cases hu_in : u ∈ vIn D
        · by_cases hv_in : v ∈ vIn D
          · exact ((isEscapeWay_iff.mp hD_esc).2.2.2 hu_in hv_in hGuv).elim
              hD_isOri.adj_of_adj fun h ↦ (hD_isOri.adj_of_adj h).symm
          · exact (hcase v u hv hu hv_in hGuv.symm).symm
        · exact hcase u v hu hv hu_in hGuv
      have hex_del : ∀ C : F.ConnectedComponent, ∃ z : V, z ∈ C.supp ∧
          (((F.induce C.supp).IsAcyclic ∧ z ∉ vIn D) ∨
            (¬ (F.induce C.supp).IsAcyclic ∧ OnCycle D z)) := fun C ↦ by
        have hcomp := component_acyclic_root_and_cyclic_inDeg hD_isOri hD_sub hD_fin_anc C
        by_cases hacyc : (F.induce C.supp).IsAcyclic
        · obtain ⟨r, hrC, hr_out, _, _⟩ := hcomp.1 hacyc
          exact ⟨r, hrC, Or.inl ⟨hacyc, hr_out⟩⟩
        · obtain ⟨_, c, hcC, hcyc⟩ := hcomp.2 hacyc
          exact ⟨c, hcC, Or.inr ⟨hacyc, hcyc⟩⟩
      choose del hdel_mem hdel_spec using hex_del
      refine ⟨F, hF_lf, hF_delta, hF_cwi, del, hdel_mem, ?_, ?_⟩
      · intro x w hw
        let fDel : F.induce (Set.range del)ᶜ →g F :=
          (SimpleGraph.Embedding.induce (Set.range del)ᶜ).toHom
        let wF : F.Walk (fDel x) (fDel x) := w.map fDel
        have hwF_cyc : wF.IsCycle := hw.map Subtype.val_injective
        let C := F.connectedComponentMk x.1
        have hmem_C : ∀ z ∈ wF.support, z ∈ C.supp := fun z hz ↦
          (ConnectedComponent.mem_supp_iff C z).mpr
            (ConnectedComponent.eq.mpr ⟨(wF.takeUntil z hz).reverse⟩)
        let wC : (F.induce C.supp).Walk ⟨fDel x, hmem_C (fDel x) wF.start_mem_support⟩
            ⟨fDel x, hmem_C (fDel x) wF.start_mem_support⟩ := wF.induce C.supp hmem_C
        have hwC_cyc : wC.IsCycle :=
          isCycle_of_map (SimpleGraph.Embedding.induce C.supp).toHom
            (by rwa [map_induce_eq])
        have hdel_cyc : OnCycle D (del C) :=
          (hdel_spec C).elim (fun h ↦ (h.1 wC hwC_cyc).elim) (fun h ↦ h.2)
        obtain ⟨w₁, hw₁⟩ :=
          exists_cycle_in_component_of_onCycle hD_isOri hD_sub (hdel_mem C) hdel_cyc
        have hγ : SimpleCycle.ofWalk w₁ hw₁ = SimpleCycle.ofWalk wC hwC_cyc := (hF_pf C).elim _ _
        cases w₁ with
        | nil => exact hw₁.ne_nil rfl
        | @cons _ b _ h₁ q₁ =>
          have he₀ : s(⟨del C, hdel_mem C⟩, b) ∈ wC.edges := by
            rw [← SimpleCycle.mem_edges_ofWalk_iff (hc := hwC_cyc), ← hγ,
              SimpleCycle.mem_edges_ofWalk_iff]
            exact List.mem_cons_self
          have hdel_wF : del C ∈ wF.support := by
            have h1 : (⟨del C, hdel_mem C⟩ : C.supp) ∈ wC.support :=
              Walk.fst_mem_support_of_mem_edges wC he₀
            have h2 := List.mem_map_of_mem
              (f := (SimpleGraph.Embedding.induce (G := F) C.supp).toHom) h1
            rw [← Walk.support_map, map_induce_eq] at h2
            exact h2
          dsimp only [wF] at hdel_wF
          rw [Walk.support_map, List.mem_map] at hdel_wF
          rcases hdel_wF with ⟨z, _, hz_eq⟩
          exact z.2 ⟨C, hz_eq.symm⟩
      · intro u v hu hv hGuv
        have hmem_vIn : ∀ z : V, z ∉ Set.range del → z ∈ vIn D := fun z hz ↦ by
          let C := F.connectedComponentMk z
          have hzC : z ∈ C.supp := (ConnectedComponent.mem_supp_iff C z).mpr rfl
          have hcomp := component_acyclic_root_and_cyclic_inDeg hD_isOri hD_sub hD_fin_anc C
          rcases hdel_spec C with ⟨hacyc, hdel_out⟩ | ⟨hna, _⟩
          · obtain ⟨r, _, _, hothers, _⟩ := hcomp.1 hacyc
            have hdel_eq_r : del C = r := by
              by_contra hne; exact hdel_out (hothers (del C) (hdel_mem C) hne)
            exact hothers z hzC fun h ↦ hz ⟨C, hdel_eq_r.trans h.symm⟩
          · exact (hcomp.2 hna).1 z hzC
        exact ((isEscapeWay_iff.mp hD_esc).2.2.2 (hmem_vIn u hu) (hmem_vIn v hv) hGuv).elim
          hD_isOri.adj_of_adj fun h ↦ (hD_isOri.adj_of_adj h).symm

end CountableTheorem

/-! ### 5. Non-Vacuity Witness: Infinite $d$-Regular Trees -/

section NonVacuityWitness

private def regularTree (d : ℕ) : SimpleGraph {w : List (Fin d) // w.IsChain (· ≠ ·)} where
  Adj u v := (∃ a : Fin d, u.1 = a :: v.1) ∨ (∃ a : Fin d, v.1 = a :: u.1)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, ha⟩ | ⟨_, ha⟩ <;> (have := congrArg List.length ha; simp at this)⟩

private def regularTreeChildren (d : ℕ) (b : Fin d) (tl : List (Fin d))
    (hbtl : (b :: tl).IsChain (· ≠ ·)) :
    Finset {w : List (Fin d) // w.IsChain (· ≠ ·)} :=
  (Finset.univ.filter (fun a : Fin d ↦ a ≠ b)).attach.map
    ⟨fun a ↦ ⟨a.1 :: b :: tl,
      List.isChain_cons_cons.mpr ⟨by have h := a.2; rw [Finset.mem_filter] at h; exact h.2, hbtl⟩⟩,
      fun _ _ h ↦ Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1⟩

private def regularTreeNbrs (d : ℕ) (u : {w : List (Fin d) // w.IsChain (· ≠ ·)}) :
    Finset {w : List (Fin d) // w.IsChain (· ≠ ·)} :=
  match hu : u.1 with
  | [] =>
    Finset.univ.attach.map
      ⟨fun a ↦ ⟨[a.1], List.IsChain.singleton a.1⟩, fun _ _ h ↦
        Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1⟩
  | b :: tl =>
    insert ⟨tl, (hu ▸ u.2).tail⟩ (regularTreeChildren d b tl (hu ▸ u.2))

private lemma mem_regularTreeNbrs_iff (d : ℕ)
    (u v : {w : List (Fin d) // w.IsChain (· ≠ ·)}) :
    v ∈ regularTreeNbrs d u ↔ (regularTree d).Adj u v := by
  rcases u with ⟨lu, hlu⟩
  rcases v with ⟨lv, hlv⟩
  cases lu with
  | nil =>
    simp only [regularTreeNbrs, regularTree, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨a, _, h⟩
      exact Or.inr ⟨a, (congrArg Subtype.val h).symm⟩
    · rintro (⟨_, ha⟩ | ⟨a, ha⟩)
      · exact nomatch ha
      · exact ⟨a, Finset.mem_univ a, Subtype.ext ha.symm⟩
  | cons b tl =>
    simp only [regularTreeNbrs, regularTreeChildren, regularTree, Finset.mem_insert,
      Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
      Finset.mem_univ]
    constructor
    · rintro (h | ⟨a, _, h⟩)
      · have hval : lv = tl := congrArg Subtype.val h
        exact Or.inl ⟨b, by rw [hval]⟩
      · exact Or.inr ⟨a, (congrArg Subtype.val h).symm⟩
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact Or.inl (Subtype.ext (List.cons.inj ha).2.symm)
      · have hne : a ≠ b := (List.isChain_cons_cons.mp (ha ▸ hlv)).1
        exact Or.inr ⟨a, hne, Subtype.ext ha.symm⟩

private lemma card_regularTreeNbrs (d : ℕ) (u : {w : List (Fin d) // w.IsChain (· ≠ ·)}) :
    (regularTreeNbrs d u).card = d := by
  rcases u with ⟨lu, hlu⟩
  cases lu with
  | nil => simp [regularTreeNbrs]
  | cons b tl =>
    simp only [regularTreeNbrs]
    have hnot : (⟨tl, hlu.tail⟩ : {w : List (Fin d) // w.IsChain (· ≠ ·)}) ∉
        regularTreeChildren d b tl hlu := by
      simp only [regularTreeChildren, Finset.mem_map, Finset.mem_attach, true_and, not_exists]
      intro a hEq
      have hval : a.1 :: b :: tl = tl := congrArg Subtype.val hEq
      have hlen := congrArg List.length hval
      simp at hlen
      omega
    rw [Finset.card_insert_of_notMem hnot, regularTreeChildren, Finset.card_map, Finset.card_attach]
    have hfilt : (Finset.univ.filter (fun a : Fin d ↦ a ≠ b)) = Finset.univ.erase b := by
      ext a; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
    have := Fin.pos b; omega

/-- Non-vacuity witness for `thm_countable`: for every $\varepsilon > 0$ and $\Delta \ge 1$,
an infinite $d$-regular tree (with $d > \Delta / \varepsilon$) is a countable locally finite
$d$-regular graph with $h(G) \ge d - 2 > d - 3 + 1 / (10^7 \Delta + 1)$. -/
theorem exists_nontrivial_countable_witness {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ (d : ℕ) (G : SimpleGraph {w : List (Fin d) // w.IsChain (· ≠ ·)}) (_ : G.LocallyFinite),
      G.IsRegularOfDegree d ∧
      (Δ : ℝ) < ε * (d : ℝ) ∧
      (d : ℝ) - 3 + 1 / (10 ^ 7 * (Δ : ℝ) + 1) < edgeCheegerConstant G := by
  classical
  let d : ℕ := Nat.floor ((Δ : ℝ) / ε) + 2
  let G := regularTree d
  let hlf : G.LocallyFinite := fun u ↦
    Fintype.ofFinset (regularTreeNbrs d u) (fun v ↦ mem_regularTreeNbrs_iff d u v)
  have hreg : G.IsRegularOfDegree d := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hEq : G.neighborFinset u = regularTreeNbrs d u := by
      ext v; rw [SimpleGraph.mem_neighborFinset, mem_regularTreeNbrs_iff]
    rw [hEq, card_regularTreeNbrs]
  have hΔd : (Δ : ℝ) < ε * (d : ℝ) := by
    have hlt : (Δ : ℝ) / ε < (d : ℝ) := by
      dsimp only [d]; push_cast; linarith [Nat.lt_floor_add_one ((Δ : ℝ) / ε)]
    linarith [(div_lt_iff₀ hε).mp hlt]
  have havg_lt_two : ∀ S : Finset {w : List (Fin d) // w.IsChain (· ≠ ·)},
      S.Nonempty → G.inducedAverageDegree S < 2 := by
    intro S hSne
    let D : Digraph {w : List (Fin d) // w.IsChain (· ≠ ·)} :=
      ⟨fun u v ↦ ∃ a : Fin d, v.1 = a :: u.1⟩
    have hD_ori : D.IsOriented := by
      rintro u v ⟨_, ha⟩ ⟨_, hb⟩
      have h1 := congrArg List.length ha; have h2 := congrArg List.length hb
      simp at h1 h2; omega
    have hD_sub : ∀ v, (D.inNeighborSet v).Subsingleton := by
      rintro v u₁ ⟨_, h1⟩ u₂ ⟨_, h2⟩
      exact Subtype.ext (List.cons.inj (h1.symm.trans h2)).2
    have hG_eq : ∀ u v, G.Adj u v ↔ D.Adj u v ∨ D.Adj v u := fun u v ↦ by
      simp [G, regularTree, D, or_comm]
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := S.exists_min_image (fun x ↦ x.1.length) hSne
    have hsum_eq : ∑ v ∈ S, (S.filter (G.Adj v)).card =
        2 * ∑ v ∈ S, (S.filter (fun u ↦ D.Adj u v)).card := by
      have hsplit : ∀ v ∈ S, (S.filter (G.Adj v)).card =
          (S.filter (fun u ↦ D.Adj v u)).card + (S.filter (fun u ↦ D.Adj u v)).card := fun v _ ↦ by
        have hunion : S.filter (G.Adj v) =
            S.filter (fun u ↦ D.Adj v u) ∪ S.filter (fun u ↦ D.Adj u v) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_union, hG_eq]; tauto
        have hdisj : Disjoint (S.filter (fun u ↦ D.Adj v u)) (S.filter (fun u ↦ D.Adj u v)) :=
          Finset.disjoint_left.mpr fun u h1 h2 ↦
            hD_ori (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hswap : ∑ v ∈ S, (S.filter (fun u ↦ D.Adj v u)).card =
          ∑ v ∈ S, (S.filter (fun u ↦ D.Adj u v)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap, two_mul]
    have hx₀_zero : (S.filter (fun u ↦ D.Adj u x₀)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu ⟨_, ha⟩
      have hlen : x₀.1.length = u.1.length + 1 := by simpa using congrArg List.length ha
      have := hx₀_min u hu; omega
    have hle_one : ∀ v ∈ S, (S.filter (fun u ↦ D.Adj u v)).card ≤ 1 := fun v _ ↦
      Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
        hD_sub v (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    have hsum_le : ∑ v ∈ S, (S.filter (fun u ↦ D.Adj u v)).card ≤ S.card - 1 := by
      rw [← Finset.add_sum_erase S _ hx₀S, hx₀_zero, zero_add]
      calc ∑ v ∈ S.erase x₀, (S.filter (fun u ↦ D.Adj u v)).card
          ≤ ∑ _v ∈ S.erase x₀, 1 :=
            Finset.sum_le_sum fun v hv ↦ hle_one v (Finset.mem_of_mem_erase hv)
        _ = S.card - 1 := by simp [Finset.card_erase_of_mem hx₀S]
    have hSpos : 0 < S.card := hSne.card_pos
    have hsum_lt : ∑ v ∈ S, (S.filter (G.Adj v)).card < 2 * S.card := by omega
    rw [SimpleGraph.inducedAverageDegree_def, div_lt_iff₀ (Nat.cast_pos.mpr hSpos)]
    exact_mod_cast hsum_lt
  have hcheeg_ge : (d : ℝ) - 2 ≤ edgeCheegerConstant G := by
    rw [edgeCheegerConstant_def]
    refine le_csInf ⟨_, {⟨[], List.IsChain.nil⟩}, Finset.singleton_nonempty _, rfl⟩ ?_
    rintro r ⟨S, hSne, rfl⟩
    linarith [inducedAverageDegree_add_edgeBoundaryCard_div hreg hSne, havg_lt_two S hSne]
  have hfrac_lt : 1 / (10 ^ 7 * (Δ : ℝ) + 1) < 1 := by
    have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨d, G, hlf, hreg, hΔd, by linarith⟩

end NonVacuityWitness

end Papers.arxiv_2406_04260
