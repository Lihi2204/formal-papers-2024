module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Graph-Theoretic Bounds for Trees and Near-Linear Stable Sets

This module establishes the five finite-graph combinatorial bounds used across the formalization of
Nguyen–Scott–Seymour, *Trees and near-linear stable sets* (`arXiv:2409.09397`):

1. **Ramsey bound**: geometric-sum and power upper bounds on $|V(G)|$ in terms
   of $\omega(G)$ for `k`-independent-set-free graphs, together with the contrapositive existence
   of a `t`-independent set when $\omega(G) \le k$ and $k^t \le |V(G)|$.
2. **Clique-number sparsification**: real-valued and integer versions
   extracting an induced subgraph $G[S]$ of size at least $n_p$ and maximum degree strictly less
   than $n_{p+1}$ from any graph of clique number at most $k$.
3. **Min-cut local degree halving**: partitioning a graph into $n$ parts
   minimizing internal edges yields an induced subgraph of order at least $|V(G)| / n$ and
   maximum degree less than $d / n$ (both strict and non-strict forms).
4. **Turán / average-degree independence bound**: the Caro–Wei / Cauchy–Schwarz quadratic
   inequality $|V(G)|^2 \le (2|E(G)| + |V(G)|)\alpha(G)$ and its average-degree and
   maximum-degree corollaries.
5. **Recursive stable-set deletion chromatic bound**: bounding `G.Colorable` and
   `G.chromaticNumber` from a uniform linear lower bound on induced independence numbers.

## Main declarations

- `Papers.arxiv_2409_09397.card_le_sum_cliqueNum_pow_of_indepSetFree`,
  `Papers.arxiv_2409_09397.card_lt_cliqueNum_pow_of_indepSetFree`,
  `Papers.arxiv_2409_09397.exists_isNIndepSet_of_cliqueNum_le_of_pow_le`
- `Papers.arxiv_2409_09397.exists_induce_card_ge_and_degree_lt_real`,
  `Papers.arxiv_2409_09397.exists_induce_card_ge_and_degree_lt`
- `Papers.arxiv_2409_09397.exists_induce_card_div_and_degree_lt`,
  `Papers.arxiv_2409_09397.exists_induce_card_div_and_degree_le`
- `Papers.arxiv_2409_09397.sq_card_le_two_mul_edge_add_card_mul_indepNum`,
  `Papers.arxiv_2409_09397.indepNum_ge_of_card_edgeFinset_le`,
  `Papers.arxiv_2409_09397.indepNum_ge_div_maxDegree_add_one`
- `Papers.arxiv_2409_09397.colorable_of_forall_induce_indepNum_ge`,
  `Papers.arxiv_2409_09397.chromaticNumber_le_of_forall_induce_indepNum_ge`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`):
- `\label{Ramsey}`: `card_le_sum_cliqueNum_pow_of_indepSetFree`,
  `card_lt_cliqueNum_pow_of_indepSetFree`, `exists_isNIndepSet_of_cliqueNum_le_of_pow_le`.
- `\label{lem:sparse}`: `exists_induce_card_ge_and_degree_lt_real`,
  `exists_induce_card_ge_and_degree_lt`.
- `\label{lem:local}`: `exists_induce_card_div_and_degree_lt`,
  `exists_induce_card_div_and_degree_le`.
- Section 2 (line 487, Turán average-degree bound): `sq_card_le_two_mul_edge_add_card_mul_indepNum`,
  `indepNum_ge_of_card_edgeFinset_le`, `indepNum_ge_div_maxDegree_add_one`.
- Section 1 (line 123, recursive deletion of maximum stable sets):
  `colorable_of_forall_induce_indepNum_ge`, `chromaticNumber_le_of_forall_induce_indepNum_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

/-! ### 1. Ramsey Bound -/

section RamseyBound

private lemma cliqueNum_induce_neighborSet_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    (v : V) : (G.induce (G.neighborSet v)).cliqueNum + 1 ≤ G.cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
  let K' : Finset V := insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_not : v ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ huv
    have hadj : G.Adj v u.1 := u.2
    rw [huv] at hadj
    exact G.loopless.irrefl v hadj
  have hK'_cl : G.IsClique (K' : Set V) := by
    intro a ha b hb hab
    simp only [K', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
    · exact absurd rfl hab
    · exact w.2
    · exact u.2.symm
    · exact hK.1 hu hw (fun h ↦ hab (congrArg Subtype.val h))
  have hcard : K'.card = (G.induce (G.neighborSet v)).cliqueNum + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hK.2]
  exact hcard ▸ hK'_cl.card_le_cliqueNum

private lemma indepSetFree_induce_nonNeighbor {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.IndepSetFree (k + 1)) (v : V) :
    (G.induce {w : V | w ≠ v ∧ ¬G.Adj v w}).IndepSetFree k := by
  classical
  intro S hS
  let S' : Finset V := insert v (S.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_not : v ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ huv
    exact u.2.1 huv
  have hS'_ind : G.IsIndepSet (S' : Set V) := by
    intro a ha b hb hab hadj
    simp only [S', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
    · exact hab rfl
    · exact w.2.2 hadj
    · exact u.2.2 hadj.symm
    · exact hS.1 hu hw (fun h ↦ hab (congrArg Subtype.val h)) hadj
  have hS'_card : S'.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hS.2]
  exact h S' ⟨hS'_ind, hS'_card⟩

private lemma card_le_sum_cliqueNum_pow_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ},
      1 ≤ k → G.cliqueNum + k = m → G.IndepSetFree k →
      Fintype.card V ≤ ∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ i := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G k hk hm hfree
    classical
    cases isEmpty_or_nonempty V with
    | inl _ => simp
    | inr hne =>
      rcases hk.eq_or_lt with rfl | hk2
      · obtain ⟨v⟩ := hne
        exfalso
        exact hfree {v} ⟨by simp, Finset.card_singleton v⟩
      · obtain ⟨v⟩ := hne
        let N : Set V := G.neighborSet v
        let M : Set V := {w : V | w ≠ v ∧ ¬G.Adj v w}
        have hpart : Fintype.card V ≤ 1 + Fintype.card N + Fintype.card M := by
          have hsub : (Finset.univ : Finset V) ⊆ insert v (N.toFinset ∪ M.toFinset) := by
            intro w _
            simp only [Finset.mem_insert, Finset.mem_union, Set.mem_toFinset, N, M,
              mem_neighborSet, Set.mem_ofPred_eq]
            tauto
          have h1 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
          rw [Finset.card_univ, Set.toFinset_card, Set.toFinset_card] at h1
          omega
        have hωN : (G.induce N).cliqueNum + 1 ≤ G.cliqueNum :=
          cliqueNum_induce_neighborSet_lt v
        have hωM : (G.induce M).cliqueNum ≤ G.cliqueNum := G.cliqueNum_induce_le M
        have hfreeN : (G.induce N).IndepSetFree k := by
          intro S hS
          refine hfree (S.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simp [hS.2]⟩
          intro a ha b hb hab hadj
          simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
            Finset.mem_coe] at ha hb
          obtain ⟨u, hu, rfl⟩ := ha
          obtain ⟨w, hw, rfl⟩ := hb
          exact hS.1 hu hw (fun h ↦ hab (congrArg Subtype.val h)) hadj
        have hfreeM : (G.induce M).IndepSetFree (k - 1) := by
          have hk' : k = (k - 1) + 1 := by omega
          exact indepSetFree_induce_nonNeighbor (hk' ▸ hfree) v
        have hcardN : Fintype.card N ≤ ∑ i ∈ Finset.Ico 1 k, (G.induce N).cliqueNum ^ i :=
          ih ((G.induce N).cliqueNum + k) (by omega) hk rfl hfreeN
        have hcardM : Fintype.card M ≤ ∑ i ∈ Finset.Ico 1 (k - 1), (G.induce M).cliqueNum ^ i :=
          ih ((G.induce M).cliqueNum + (k - 1)) (by omega) (by omega) rfl hfreeM
        have hN_le : ∑ i ∈ Finset.Ico 1 k, (G.induce N).cliqueNum ^ i ≤
            ∑ i ∈ Finset.Ico 1 k, (G.cliqueNum - 1) ^ i :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (by omega) i
        have hM_le : ∑ i ∈ Finset.Ico 1 (k - 1), (G.induce M).cliqueNum ^ i ≤
            ∑ i ∈ Finset.Ico 1 (k - 1), G.cliqueNum ^ i :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hωM i
        have : Nonempty V := ⟨v⟩
        have hω_pos : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
        have hstep : ∀ i : ℕ, 1 ≤ i → (G.cliqueNum - 1) ^ i + G.cliqueNum ^ (i - 1) ≤
            G.cliqueNum ^ i := by
          intro i hi
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ']
          have hpow : (G.cliqueNum - 1) ^ j ≤ G.cliqueNum ^ j :=
            Nat.pow_le_pow_left (Nat.sub_le _ _) _
          have hmul : (G.cliqueNum - 1) * (G.cliqueNum - 1) ^ j ≤
              (G.cliqueNum - 1) * G.cliqueNum ^ j :=
            Nat.mul_le_mul_left _ hpow
          have hadd : (G.cliqueNum - 1) * G.cliqueNum ^ j + G.cliqueNum ^ j =
              G.cliqueNum * G.cliqueNum ^ j := by
            calc (G.cliqueNum - 1) * G.cliqueNum ^ j + G.cliqueNum ^ j
                = ((G.cliqueNum - 1) + 1) * G.cliqueNum ^ j := by ring
              _ = G.cliqueNum * G.cliqueNum ^ j := by rw [Nat.sub_add_cancel hω_pos]
          omega
        have hshift : 1 + ∑ i ∈ Finset.Ico 1 (k - 1), G.cliqueNum ^ i =
            ∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ (i - 1) := by
          have hIco : Finset.Ico 1 k = insert 1 (Finset.Ico 2 k) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hIco, Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, pow_zero]
          congr 1
          refine Finset.sum_bij (fun i _ ↦ i + 1)
            (fun i hi ↦ by simp only [Finset.mem_Ico] at hi ⊢; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Ico] at hj ⊢; omega, by
              simp only [Finset.mem_Ico] at hj; omega⟩)
            (fun i _ ↦ by simp)
        calc Fintype.card V
            ≤ 1 + Fintype.card N + Fintype.card M := hpart
          _ ≤ (∑ i ∈ Finset.Ico 1 k, (G.cliqueNum - 1) ^ i) +
                (1 + ∑ i ∈ Finset.Ico 1 (k - 1), G.cliqueNum ^ i) := by
              have := Nat.add_le_add hcardN hcardM
              omega
          _ = ∑ i ∈ Finset.Ico 1 k, ((G.cliqueNum - 1) ^ i + G.cliqueNum ^ (i - 1)) := by
              rw [hshift, Finset.sum_add_distrib]
          _ ≤ ∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ i :=
              Finset.sum_le_sum fun i hi ↦ hstep i (Finset.mem_Ico.mp hi).1

/-- **Ramsey geometric-sum bound.** If a finite graph `G` has no independent set of size `k`
(`1 ≤ k`), then $|V(G)| \le \sum_{i=1}^{k-1} \omega(G)^i$. -/
theorem card_le_sum_cliqueNum_pow_of_indepSetFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (h : G.IndepSetFree k) :
    Fintype.card V ≤ ∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ i :=
  card_le_sum_cliqueNum_pow_aux (G.cliqueNum + k) hk rfl h

/-- **Ramsey power bound.** If a finite graph `G` has $\omega(G) > 1$ and no independent set of
size `k` (`1 ≤ k`), then $|V(G)| < \omega(G)^k$. -/
theorem card_lt_cliqueNum_pow_of_indepSetFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hω : 1 < G.cliqueNum) (h : G.IndepSetFree k) :
    Fintype.card V < G.cliqueNum ^ k := by
  have hsum : ∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ i < G.cliqueNum ^ k := by
    have hgeom : (∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ i) * (G.cliqueNum - 1) + G.cliqueNum =
        G.cliqueNum ^ k := by
      clear h
      induction k with
      | zero => omega
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          rw [Finset.sum_Ico_succ_top hn1, add_mul, add_assoc, add_comm (G.cliqueNum ^ n * _),
            ← add_assoc, ih hn1]
          have : G.cliqueNum ^ n + G.cliqueNum ^ n * (G.cliqueNum - 1) =
              G.cliqueNum ^ n * G.cliqueNum := by
            calc G.cliqueNum ^ n + G.cliqueNum ^ n * (G.cliqueNum - 1)
                = G.cliqueNum ^ n * (1 + (G.cliqueNum - 1)) := by ring
              _ = G.cliqueNum ^ n * G.cliqueNum := by
                  rw [Nat.add_sub_of_le (by omega : 1 ≤ G.cliqueNum)]
          rw [this, ← pow_succ]
    have hge : ∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ i ≤
        (∑ i ∈ Finset.Ico 1 k, G.cliqueNum ^ i) * (G.cliqueNum - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact lt_of_le_of_lt (card_le_sum_cliqueNum_pow_of_indepSetFree hk h) hsum

/-- **Contrapositive Ramsey bound.** Every finite graph `G` with $\omega(G) \le k$ (`k ≥ 2`) and
at least $k^t$ vertices (`t ≥ 1`) contains an independent set of size `t`. -/
theorem exists_isNIndepSet_of_cliqueNum_le_of_pow_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hω : G.cliqueNum ≤ k) (hcard : k ^ t ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsNIndepSet t S := by
  by_cases hω1 : 1 < G.cliqueNum
  · by_contra hno
    push Not at hno
    have hlt : Fintype.card V < G.cliqueNum ^ t :=
      card_lt_cliqueNum_pow_of_indepSetFree ht hω1 hno
    have hpow : G.cliqueNum ^ t ≤ k ^ t := Nat.pow_le_pow_left hω t
    omega
  · have hbot : G = ⊥ := by
      rw [eq_bot_iff_forall_not_adj]
      intro u v hadj
      classical
      have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      have h2 : 2 ≤ G.cliqueNum := by
        simpa [Finset.card_pair hadj.ne] using hcl.card_le_cliqueNum
      omega
    have ht_le : t ≤ Fintype.card V := by
      calc t ≤ 2 ^ t := Nat.lt_two_pow_self.le
        _ ≤ k ^ t := Nat.pow_le_pow_left hk t
        _ ≤ Fintype.card V := hcard
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa using ht_le)
    refine ⟨S, ?_, hScard⟩
    intro a _ b _ _
    simp [hbot]

end RamseyBound

/-! ### 2. Sparsification by Clique Number -/

section Sparsification

private lemma exists_induce_card_ge_and_degree_lt_real_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      1 ≤ k → G.cliqueNum ≤ k → ∀ (n : Fin (k + 1) → ℝ),
      (∀ i, 0 < n i) → n 0 ≤ (Fintype.card V : ℝ) →
      ∃ (p : Fin k) (S : Finset V),
        n p.castSucc ≤ (S.card : ℝ) ∧
        ∀ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) < n p.succ := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ m ih =>
    intro V _ G _ _ hω n hn_pos hcard
    classical
    by_cases hdeg : ∀ v : V, (G.degree v : ℝ) < n 1
    · refine ⟨0, Finset.univ, by simpa using hcard, fun v ↦ ?_⟩
      have hdeg_eq : (G.induce ((Finset.univ : Finset V) : Set V)).degree v = G.degree v.1 := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro w hw
          rw [mem_neighborFinset] at hw ⊢
          exact hw
        · intro w hw
          rw [mem_neighborFinset] at hw
          refine ⟨⟨w, Finset.mem_univ w⟩, ?_, rfl⟩
          rw [mem_neighborFinset]
          exact hw
      rw [hdeg_eq]
      exact hdeg v.1
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm : m = 0 := by omega
        subst hm
        have hpos : 0 < G.degree v := by
          have : (0 : ℝ) < (G.degree v : ℝ) := lt_of_lt_of_le (hn_pos 1) hv
          exact_mod_cast this
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        rw [mem_neighborFinset] at hw
        have hcl : G.IsClique (({v, w} : Finset V) : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hw
          · exact hw.symm
          · exact absurd rfl hab
        have h2 : 2 ≤ G.cliqueNum := by
          simpa [Finset.card_pair hw.ne] using hcl.card_le_cliqueNum
        omega
      let N : Set V := G.neighborSet v
      have hωN : (G.induce N).cliqueNum ≤ m := by
        have hlt : (G.induce N).cliqueNum + 1 ≤ G.cliqueNum :=
          cliqueNum_induce_neighborSet_lt (G := G) v
        omega
      have hcardN : n 1 ≤ (Fintype.card N : ℝ) := by
        rwa [G.card_neighborSet_eq_degree]
      obtain ⟨p, S', hS'card, hS'deg⟩ := ih hm_pos hωN (fun i ↦ n i.succ)
        (fun i ↦ hn_pos i.succ) hcardN
      let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨p.succ, S, ?_, ?_⟩
      · rw [Finset.card_map]
        simpa only [Fin.succ_castSucc] using hS'card
      · intro u
        have huS : u.1 ∈ S := u.2
        simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at huS
        obtain ⟨u', hu'S', hu'eq⟩ := huS
        have hdeg_eq : (G.induce (S : Set V)).degree u =
            ((G.induce N).induce (S' : Set N)).degree ⟨u', hu'S'⟩ := by
          simp only [← card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij
            (fun w' _ ↦ ⟨w'.1.1, Finset.mem_map.mpr ⟨w'.1, w'.2, rfl⟩⟩) ?_ ?_ ?_
          · intro w' hw'
            rw [mem_neighborFinset] at hw' ⊢
            change G.Adj u.1 w'.1.1
            rw [← hu'eq]
            exact hw'
          · intro w₁ _ w₂ _ heq
            exact Subtype.ext (Subtype.ext (congrArg (fun x : (S : Set V) ↦ x.1) heq))
          · intro w hw
            rw [mem_neighborFinset] at hw
            have hwS : w.1 ∈ S := w.2
            simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at hwS
            obtain ⟨w', hw'S', hw'eq⟩ := hwS
            refine ⟨⟨w', hw'S'⟩, ?_, Subtype.ext hw'eq⟩
            rw [mem_neighborFinset]
            change G.Adj u'.1 w'.1
            rw [hu'eq, hw'eq]
            exact hw
        rw [hdeg_eq]
        exact hS'deg ⟨u', hu'S'⟩

/-- **Real-valued clique-number sparsification.** If a finite graph `G` has $\omega(G) \le k$
(`1 ≤ k`) and $n : \mathrm{Fin}\,(k + 1) \to \mathbb{R}_{>0}$ satisfies $n(0) \le |V(G)|$, then
there exist $p : \mathrm{Fin}\,k$ and $S \subseteq V(G)$ such that $|S| \ge n(p)$ and every vertex
in $G[S]$ has degree strictly less than $n(p + 1)$. -/
theorem exists_induce_card_ge_and_degree_lt_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hω : G.cliqueNum ≤ k) {n : Fin (k + 1) → ℝ}
    (hn_pos : ∀ i, 0 < n i) (hcard : n 0 ≤ (Fintype.card V : ℝ)) :
    ∃ (p : Fin k) (S : Finset V),
      n p.castSucc ≤ (S.card : ℝ) ∧
      ∀ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) < n p.succ :=
  exists_induce_card_ge_and_degree_lt_real_aux k hk hω n hn_pos hcard

/-- **Integer clique-number sparsification.** If a finite graph `G` has $\omega(G) \le k$
(`1 ≤ k`) and $n : \mathrm{Fin}\,(k + 1) \to \mathbb{N}$ satisfies $n(i) \ge 1$ and
$n(0) \le |V(G)|$, then there exist $p : \mathrm{Fin}\,k$ and $S \subseteq V(G)$ such that
$|S| \ge n(p)$ and every vertex in $G[S]$ has degree strictly less than $n(p + 1)$. -/
theorem exists_induce_card_ge_and_degree_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hω : G.cliqueNum ≤ k) {n : Fin (k + 1) → ℕ}
    (hn_pos : ∀ i, 1 ≤ n i) (hcard : n 0 ≤ Fintype.card V) :
    ∃ (p : Fin k) (S : Finset V),
      n p.castSucc ≤ S.card ∧
      ∀ v : (S : Set V), (G.induce (S : Set V)).degree v < n p.succ := by
  obtain ⟨p, S, hScard, hSdeg⟩ :=
    exists_induce_card_ge_and_degree_lt_real hk hω (n := fun i ↦ (n i : ℝ))
      (fun i ↦ by exact_mod_cast hn_pos i) (by exact_mod_cast hcard)
  exact ⟨p, S, by exact_mod_cast hScard, fun v ↦ by exact_mod_cast hSdeg v⟩

end Sparsification

/-! ### 3. Min-Cut Local Degree Halving -/

section LocalDegreeHalving

private lemma exists_min_monochromatic_partition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : V → Fin n,
      ∀ v : V, ∀ j : Fin n,
        (Finset.univ.filter fun w ↦ G.Adj v w ∧ c w = c v).card ≤
          (Finset.univ.filter fun w ↦ G.Adj v w ∧ c w = j).card := by
  classical
  let weight : (V → Fin n) → ℕ := fun c ↦
    ∑ v : V, (Finset.univ.filter fun w ↦ G.Adj v w ∧ c w = c v).card
  have hne : (Finset.univ : Finset (V → Fin n)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨c, -, hmin⟩ := Finset.exists_min_image Finset.univ weight hne
  refine ⟨c, fun v j ↦ ?_⟩
  by_cases hj : j = c v
  · rw [hj]
  · let c' : V → Fin n := Function.update c v j
    have hle : weight c ≤ weight c' := hmin c' (Finset.mem_univ c')
    let degIn : (V → Fin n) → V → Fin n → ℕ := fun f u k ↦
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ f w = k).card
    have hsum_c : weight c = degIn c v (c v) +
        ∑ u ∈ Finset.univ.erase v, degIn c u (c u) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
    have hsum_c' : weight c' = degIn c' v (c' v) +
        ∑ u ∈ Finset.univ.erase v, degIn c' u (c' u) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
    have hv_c' : degIn c' v (c' v) = degIn c v j := by
      simp only [degIn, c', Function.update_self]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hadj, hcw⟩
      · exact ⟨hadj, by rwa [Function.update_of_ne hadj.ne'] at hcw⟩
      · exact ⟨hadj, by rwa [Function.update_of_ne hadj.ne']⟩
    have hdiff_u : ∀ u ∈ Finset.univ.erase v,
        degIn c' u (c' u) + (if G.Adj v u ∧ c u = c v then 1 else 0) =
          degIn c u (c u) + (if G.Adj v u ∧ c u = j then 1 else 0) := by
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hcu : c' u = c u := Function.update_of_ne huv j c
      simp only [degIn, hcu]
      let A := Finset.univ.filter fun w ↦ G.Adj u w ∧ c' w = c u
      let B := Finset.univ.filter fun w ↦ G.Adj u w ∧ c w = c u
      have hA_erase : A.erase v = B.erase v := by
        ext w
        simp only [A, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hwv, hadj, hcw⟩
        · exact ⟨hwv, hadj, by simpa only [c', Function.update_of_ne hwv] using hcw⟩
        · exact ⟨hwv, hadj, by simpa only [c', Function.update_of_ne hwv] using hcw⟩
      have hvA : v ∈ A ↔ G.Adj v u ∧ c u = j := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, c', Function.update_self,
          adj_comm, eq_comm]
      have hvB : v ∈ B ↔ G.Adj v u ∧ c u = c v := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, adj_comm, eq_comm]
      have hA_card : A.card = (A.erase v).card + (if v ∈ A then 1 else 0) := by
        by_cases h : v ∈ A
        · simp only [h, ↓reduceIte]; exact (Finset.card_erase_add_one h).symm
        · simp only [h, ↓reduceIte, Finset.erase_eq_of_notMem h, add_zero]
      have hB_card : B.card = (B.erase v).card + (if v ∈ B then 1 else 0) := by
        by_cases h : v ∈ B
        · simp only [h, ↓reduceIte]; exact (Finset.card_erase_add_one h).symm
        · simp only [h, ↓reduceIte, Finset.erase_eq_of_notMem h, add_zero]
      rw [hA_card, hB_card, hA_erase]
      simp only [hvA, hvB]
      omega
    have hsum_diff := Finset.sum_congr rfl hdiff_u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_diff
    have hsum_cv : ∑ u ∈ Finset.univ.erase v, (if G.Adj v u ∧ c u = c v then 1 else 0) =
        degIn c v (c v) := by
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.ne', h⟩⟩
    have hsum_j : ∑ u ∈ Finset.univ.erase v, (if G.Adj v u ∧ c u = j then 1 else 0) =
        degIn c v j := by
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.ne', h⟩⟩
    rw [hsum_cv, hsum_j] at hsum_diff
    rw [hsum_c, hsum_c', hv_c'] at hle
    change degIn c v (c v) ≤ degIn c v j
    omega

private lemma exists_induce_card_div_and_degree_mul_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset V,
      Fintype.card V ≤ n * S.card ∧
      ∀ v : (S : Set V), n * (G.induce (S : Set V)).degree v ≤ G.degree v.1 := by
  classical
  obtain ⟨c, hc⟩ := exists_min_monochromatic_partition G hn
  have hsum_card : ∑ i : Fin n, (Finset.univ.filter fun v ↦ c v = i).card = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _).symm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n ↦ (Finset.univ.filter fun v ↦ c v = j).card) hne
  let S : Finset V := Finset.univ.filter fun v ↦ c v = i
  refine ⟨S, ?_, ?_⟩
  · calc Fintype.card V
        = ∑ j : Fin n, (Finset.univ.filter fun v ↦ c v = j).card := hsum_card.symm
      _ ≤ ∑ _j : Fin n, S.card := Finset.sum_le_sum fun j _ ↦ himax j (Finset.mem_univ j)
      _ = n * S.card := by simp [S]
  · intro v
    have hcv : c v.1 = i := (Finset.mem_filter.mp v.2).2
    have hdeg_eq : (G.induce (S : Set V)).degree v =
        (Finset.univ.filter fun w ↦ G.Adj v.1 w ∧ c w = c v.1).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro w hw
        rw [mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hw, (Finset.mem_filter.mp w.2).2.trans hcv.symm⟩
      · intro w hw
        obtain ⟨-, hadj, hcw⟩ := Finset.mem_filter.mp hw
        refine ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw.trans hcv⟩⟩, ?_, rfl⟩
        rw [mem_neighborFinset]
        exact hadj
    have hsum_deg : ∑ j : Fin n, (Finset.univ.filter fun w ↦ G.Adj v.1 w ∧ c w = j).card =
        G.degree v.1 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_card_fiberwise (f := c)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext w
      simp [mem_neighborFinset]
    calc n * (G.induce (S : Set V)).degree v
        = ∑ _j : Fin n, (Finset.univ.filter fun w ↦ G.Adj v.1 w ∧ c w = c v.1).card := by
          rw [hdeg_eq]; simp
      _ ≤ ∑ j : Fin n, (Finset.univ.filter fun w ↦ G.Adj v.1 w ∧ c w = j).card :=
          Finset.sum_le_sum fun j _ ↦ hc v.1 j
      _ = G.degree v.1 := hsum_deg

/-- **Min-cut local degree halving (strict form).** If every vertex of `G` has degree strictly
less than `d` (`0 < d`), then for every integer `n ≥ 1` there is an induced subgraph $G[S]$ with
$|S| \ge |V(G)| / n$ and maximum degree strictly less than $d / n$. -/
theorem exists_induce_card_div_and_degree_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ v : V, (G.degree v : ℝ) < d) :
    ∃ S : Finset V,
      (Fintype.card V : ℝ) / (n : ℝ) ≤ (S.card : ℝ) ∧
      ∀ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) < d / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  cases isEmpty_or_nonempty V with
  | inl _ =>
    refine ⟨∅, by simp, fun v ↦ ?_⟩
    exact (False.elim (by simpa using v.2))
  | inr _ =>
    obtain ⟨S, hScard, hSdeg⟩ := exists_induce_card_div_and_degree_mul_le (G := G) hn
    refine ⟨S, ?_, fun v ↦ ?_⟩
    · rw [div_le_iff₀ hn_pos]
      have : (Fintype.card V : ℝ) ≤ (n : ℝ) * (S.card : ℝ) := by exact_mod_cast hScard
      linarith
    · rw [lt_div_iff₀ hn_pos]
      have hmul : (n : ℝ) * ((G.induce (S : Set V)).degree v : ℝ) ≤ (G.degree v.1 : ℝ) := by
        exact_mod_cast hSdeg v
      have hlt : (G.degree v.1 : ℝ) < d := lt_of_le_of_lt (le_max_left _ 0) (max_lt (hdeg v.1) hd)
      linarith

/-- **Min-cut local degree halving (non-strict form).** If every vertex of `G` has degree at most
`d` (`0 ≤ d`), then for every integer `n ≥ 1` there is an induced subgraph $G[S]$ with
$|S| \ge |V(G)| / n$ and maximum degree at most $d / n$. -/
theorem exists_induce_card_div_and_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ d) :
    ∃ S : Finset V,
      (Fintype.card V : ℝ) / (n : ℝ) ≤ (S.card : ℝ) ∧
      ∀ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) ≤ d / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨S, hScard, hSdeg⟩ := exists_induce_card_div_and_degree_mul_le (G := G) hn
  refine ⟨S, ?_, fun v ↦ ?_⟩
  · rw [div_le_iff₀ hn_pos]
    have : (Fintype.card V : ℝ) ≤ (n : ℝ) * (S.card : ℝ) := by exact_mod_cast hScard
    linarith
  · rw [le_div_iff₀ hn_pos]
    have hmul : (n : ℝ) * ((G.induce (S : Set V)).degree v : ℝ) ≤ (G.degree v.1 : ℝ) := by
      exact_mod_cast hSdeg v
    have hle : (G.degree v.1 : ℝ) ≤ d := (le_max_left _ 0).trans (max_le (hdeg v.1) hd)
    linarith

end LocalDegreeHalving

/-! ### 4. Turán / Average-Degree Independence Bound -/

section TuranIndepBound

private lemma caro_wei_sum_inv_degree_add_one :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m →
      ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (G.indepNum : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G _ hm
    classical
    cases isEmpty_or_nonempty V with
    | inl _ => simp
    | inr hne =>
      obtain ⟨v, -, hvmin⟩ := Finset.exists_min_image Finset.univ (fun u : V ↦ G.degree u)
        (Finset.univ_nonempty_iff.mpr hne)
      let s : Set V := {w : V | w ≠ v ∧ ¬G.Adj v w}
      let G' : SimpleGraph s := G.induce s
      have hs_lt : Fintype.card s < m := hm ▸ Fintype.card_lt_of_injective_of_notMem
        Subtype.val Subtype.val_injective (b := v) (fun ⟨⟨_, hu⟩, huv⟩ ↦ hu.1 huv)
      have hih : ∑ u : s, (1 : ℝ) / ((G'.degree u : ℝ) + 1) ≤ (G'.indepNum : ℝ) :=
        ih (Fintype.card s) hs_lt G' rfl
      obtain ⟨I', hI'⟩ := G'.exists_isNIndepSet_indepNum
      let I : Finset V := insert v (I'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hv_not : v ∉ I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun u _ huv ↦ u.2.1 huv
      have hI_ind : G.IsIndepSet (I : Set V) := by
        intro a ha b hb hab hadj
        simp only [I, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
          Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
        rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
        · exact hab rfl
        · exact w.2.2 hadj
        · exact u.2.2 hadj.symm
        · exact hI'.1 hu hw (fun h ↦ hab (congrArg Subtype.val h)) hadj
      have hind_le : (G'.indepNum : ℝ) + 1 ≤ (G.indepNum : ℝ) := by
        exact_mod_cast (by simpa [I, Finset.card_insert_of_notMem hv_not, hI'.2] using
          hI_ind.card_le_indepNum : G'.indepNum + 1 ≤ G.indepNum)
      let closedN : Finset V := insert v (G.neighborFinset v)
      have hdisj : Disjoint closedN s.toFinset := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [closedN, Finset.mem_insert, mem_neighborFinset] at hw1
        simp only [Set.mem_toFinset, s, Set.mem_ofPred_eq] at hw2
        rcases hw1 with rfl | hadj
        · exact hw2.1 rfl
        · exact hw2.2 hadj
      have hunion : closedN ∪ s.toFinset = Finset.univ := by
        ext w
        simp only [Finset.mem_union, closedN, Finset.mem_insert, mem_neighborFinset,
          Set.mem_toFinset, s, Set.mem_ofPred_eq, Finset.mem_univ, iff_true]
        tauto
      have hsplit : ∑ w : V, (1 : ℝ) / ((G.degree w : ℝ) + 1) =
          (∑ w ∈ closedN, (1 : ℝ) / ((G.degree w : ℝ) + 1)) +
          (∑ w ∈ s.toFinset, (1 : ℝ) / ((G.degree w : ℝ) + 1)) := by
        rw [← Finset.sum_union hdisj, hunion]
      have hclosedN_card : closedN.card = G.degree v + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
          card_neighborFinset_eq_degree]
      have hclosedN_le : ∑ w ∈ closedN, (1 : ℝ) / ((G.degree w : ℝ) + 1) ≤ 1 := by
        calc ∑ w ∈ closedN, (1 : ℝ) / ((G.degree w : ℝ) + 1)
            ≤ ∑ _w ∈ closedN, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              have hle : (G.degree v : ℝ) + 1 ≤ (G.degree w : ℝ) + 1 := by
                have := hvmin w (Finset.mem_univ w)
                exact_mod_cast Nat.add_le_add_right this 1
              exact one_div_le_one_div_of_le (by positivity) hle
          _ = (closedN.card : ℝ) * ((1 : ℝ) / ((G.degree v : ℝ) + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := by
              rw [hclosedN_card, Nat.cast_add, Nat.cast_one]
              field_simp
      have hs_le : ∑ w ∈ s.toFinset, (1 : ℝ) / ((G.degree w : ℝ) + 1) ≤
          ∑ u : s, (1 : ℝ) / ((G'.degree u : ℝ) + 1) := by
        rw [← Finset.sum_coe_sort s.toFinset]
        have heq_sum : ∑ u : s.toFinset, (1 : ℝ) / ((G.degree u.1 : ℝ) + 1) =
            ∑ u : s, (1 : ℝ) / ((G.degree u.1 : ℝ) + 1) := by
          refine Fintype.sum_equiv
            (Equiv.subtypeEquivRight fun x ↦ Set.mem_toFinset) _ _ (fun _ ↦ rfl)
        rw [heq_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hdeg_le : G'.degree u ≤ G.degree u.1 := by
          simp only [← card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
          intro w hw
          rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
          exact hw
        have hle : (G'.degree u : ℝ) + 1 ≤ (G.degree u.1 : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hdeg_le 1
        exact one_div_le_one_div_of_le (by positivity) hle
      linarith

/-- **Turán / Caro–Wei quadratic independence bound.** For every finite simple graph `G`,
$|V(G)|^2 \le (2 |E(G)| + |V(G)|) \, \alpha(G)$. -/
theorem sq_card_le_two_mul_edge_add_card_mul_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) ^ 2 ≤
      (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) * (G.indepNum : ℝ) := by
  have hcw : ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (G.indepNum : ℝ) :=
    caro_wei_sum_inv_degree_add_one (Fintype.card V) G rfl
  have hsum_deg : ∑ v : V, ((G.degree v : ℝ) + 1) =
      2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hshake : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hshake]
  have hcs : (Fintype.card V : ℝ) ^ 2 ≤
      (∑ v : V, ((G.degree v : ℝ) + 1)) *
      (∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset V))
      (f := fun v : V ↦ Real.sqrt ((G.degree v : ℝ) + 1))
      (g := fun v : V ↦ 1 / Real.sqrt ((G.degree v : ℝ) + 1))
    have hlhs : (∑ v : V, Real.sqrt ((G.degree v : ℝ) + 1) *
        (1 / Real.sqrt ((G.degree v : ℝ) + 1))) = (Fintype.card V : ℝ) := by
      have hterm : ∀ v : V, Real.sqrt ((G.degree v : ℝ) + 1) *
          (1 / Real.sqrt ((G.degree v : ℝ) + 1)) = 1 := fun v ↦ by
        have hpos : 0 < Real.sqrt ((G.degree v : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        field_simp
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
      simp
    have hsq1 : ∑ v : V, Real.sqrt ((G.degree v : ℝ) + 1) ^ 2 =
        ∑ v : V, ((G.degree v : ℝ) + 1) :=
      Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (by positivity)
    have hsq2 : ∑ v : V, (1 / Real.sqrt ((G.degree v : ℝ) + 1)) ^ 2 =
        ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rwa [hlhs, hsq1, hsq2] at h
  rw [hsum_deg] at hcs
  have hnonneg : 0 ≤ 2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) := by positivity
  exact hcs.trans (mul_le_mul_of_nonneg_left hcw hnonneg)

/-- **Average-degree Turán independence bound.** If $2 |E(G)| \le c |V(G)|$ with $c \ge 0$, then
$|V(G)| / (c + 1) \le \alpha(G)$. -/
theorem indepNum_ge_of_card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c)
    (hedge : (2 * G.edgeFinset.card : ℝ) ≤ c * (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) / (c + 1) ≤ (G.indepNum : ℝ) := by
  have hc1 : 0 < c + 1 := by linarith
  rw [div_le_iff₀ hc1]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp only [h0, Nat.cast_zero]
    positivity
  · have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hpos
    have hsq := sq_card_le_two_mul_edge_add_card_mul_indepNum G
    have hle : (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) ≤
        (c + 1) * (Fintype.card V : ℝ) := by
      have : 2 * (G.edgeFinset.card : ℝ) ≤ c * (Fintype.card V : ℝ) := by simpa using hedge
      linarith
    have hcomb : (Fintype.card V : ℝ) ^ 2 ≤
        (c + 1) * (Fintype.card V : ℝ) * (G.indepNum : ℝ) :=
      hsq.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
    nlinarith

/-- **Maximum-degree independence bound.** If every vertex of `G` has degree at most $d \ge 0$,
then $|V(G)| / (d + 1) \le \alpha(G)$. -/
theorem indepNum_ge_div_maxDegree_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ d) :
    (Fintype.card V : ℝ) / (d + 1) ≤ (G.indepNum : ℝ) := by
  refine indepNum_ge_of_card_edgeFinset_le hd ?_
  have hshake : (2 * G.edgeFinset.card : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
  rw [hshake]
  calc ∑ v : V, (G.degree v : ℝ)
      ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = d * (Fintype.card V : ℝ) := by simp [mul_comm]

end TuranIndepBound

/-! ### 5. Recursive Stable-Set Deletion Chromatic Bound -/

section RecursiveColoring

private lemma exists_colorable_of_indep_decay {V : Type*} {G : SimpleGraph V} {M : ℝ}
    (hM : 1 ≤ M)
    (h : ∀ S : Finset V, S.Nonempty →
      (S.card : ℝ) / M ≤ ((G.induce (S : Set V)).indepNum : ℝ)) :
    ∀ (k : ℕ) (S : Finset V),
      (S.card : ℝ) * (1 - 1 / M) ^ k < 1 →
      (G.induce (S : Set V)).Colorable k := by
  intro k
  induction k with
  | zero =>
    intro S hS
    simp only [pow_zero, mul_one] at hS
    have hS0 : S.card = 0 := by
      have : (S.card : ℝ) < (1 : ℕ) := by simpa using hS
      have hlt : S.card < 1 := Nat.cast_lt.mp this
      omega
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSempty
    have : IsEmpty ((∅ : Finset V) : Set V) := by rw [Finset.coe_empty]; infer_instance
    exact Colorable.of_isEmpty 0
  | succ k ih =>
    intro S hS
    classical
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · have : IsEmpty ((∅ : Finset V) : Set V) := by rw [Finset.coe_empty]; infer_instance
      exact Colorable.of_isEmpty (k + 1)
    · obtain ⟨I', hI'⟩ := (G.induce (S : Set V)).exists_isNIndepSet_indepNum
      let I : Finset V := I'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hIS : I ⊆ S := by
        intro v hv
        simp only [I, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
        obtain ⟨u, _, rfl⟩ := hv
        exact u.2
      have hIcard : (S.card : ℝ) / M ≤ (I.card : ℝ) := by
        rw [Finset.card_map, hI'.2]
        exact h S hSne
      let S' : Finset V := S \ I
      have hS'card_nat : S'.card + I.card = S.card := by
        rw [Finset.card_sdiff_of_subset hIS]
        exact Nat.sub_add_cancel (Finset.card_le_card hIS)
      have hS'card : (S'.card : ℝ) ≤ (S.card : ℝ) * (1 - 1 / M) := by
        have hadd : (S'.card : ℝ) + (I.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hS'card_nat
        have hmul_div : (S.card : ℝ) * (1 - 1 / M) = (S.card : ℝ) - (S.card : ℝ) / M := by ring
        linarith
      have h1M_nonneg : 0 ≤ 1 - 1 / M := by
        have hM_pos : 0 < M := by linarith
        have : 1 / M ≤ 1 := by rw [div_le_one hM_pos]; exact hM
        linarith
      have hS'_lt : (S'.card : ℝ) * (1 - 1 / M) ^ k < 1 := by
        calc (S'.card : ℝ) * (1 - 1 / M) ^ k
            ≤ ((S.card : ℝ) * (1 - 1 / M)) * (1 - 1 / M) ^ k :=
              mul_le_mul_of_nonneg_right hS'card (pow_nonneg h1M_nonneg k)
          _ = (S.card : ℝ) * (1 - 1 / M) ^ (k + 1) := by rw [pow_succ']; ring
          _ < 1 := hS
      obtain ⟨c'⟩ := ih S' hS'_lt
      refine ⟨⟨fun v ↦ if hv : v.1 ∈ I then Fin.last k else (c' ⟨v.1,
          Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).castSucc, ?_⟩⟩
      intro a b hadj
      by_cases ha : a.1 ∈ I <;> by_cases hb : b.1 ∈ I
      · exfalso
        simp only [I, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
        obtain ⟨a', ha', haeq⟩ := ha
        obtain ⟨b', hb', hbeq⟩ := hb
        have hne : a' ≠ b' := fun heq ↦ hadj.ne (Subtype.ext (haeq.symm.trans
          ((congrArg Subtype.val heq).trans hbeq)))
        exact hI'.1 ha' hb' hne (by change G.Adj a'.1 b'.1; rw [haeq, hbeq]; exact hadj)
      · simp only [ha, hb, ↓reduceDIte]
        exact (Fin.castSucc_ne_last _).symm
      · simp only [ha, hb, ↓reduceDIte]
        exact Fin.castSucc_ne_last _
      · simp only [ha, hb, ↓reduceDIte]
        intro heq
        exact c'.valid (show (G.induce (S' : Set V)).Adj ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
          ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩ from hadj) (Fin.castSucc_injective k heq)

/-- **Recursive stable-set deletion chromatic bound (colorability).** If every nonempty induced
subgraph $G[S]$ of a finite graph $G$ has independence number at least $|S| / M$ ($M \ge 1$), then
$G$ is $(\lceil M \log(|V(G)| + 1) \rceil + 1)$-colorable. -/
theorem colorable_of_forall_induce_indepNum_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ S : Finset V, S.Nonempty →
      (S.card : ℝ) / M ≤ ((G.induce (S : Set V)).indepNum : ℝ)) :
    G.Colorable (Nat.ceil (M * Real.log (Fintype.card V + 1)) + 1) := by
  classical
  let k : ℕ := Nat.ceil (M * Real.log (Fintype.card V + 1))
  have hM_pos : (0 : ℝ) < M := by linarith
  have hk_ge : M * Real.log ((Fintype.card V : ℝ) + 1) ≤ (k : ℝ) := Nat.le_ceil _
  have h1M_nonneg : 0 ≤ 1 - 1 / M := by
    have : 1 / M ≤ 1 := by rw [div_le_one hM_pos]; exact hM
    linarith
  have h1M_le_exp : 1 - 1 / M ≤ Real.exp (-(1 / M)) := by
    have := Real.add_one_le_exp (-(1 / M))
    linarith
  have hpow_le : (1 - 1 / M) ^ k ≤ Real.exp (-((k : ℝ) / M)) := by
    calc (1 - 1 / M) ^ k
        ≤ (Real.exp (-(1 / M))) ^ k := pow_le_pow_left₀ h1M_nonneg h1M_le_exp k
      _ = Real.exp ((k : ℝ) * (-(1 / M))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-((k : ℝ) / M)) := by congr 1; ring
  have hexp_le : Real.exp (-((k : ℝ) / M)) ≤ ((Fintype.card V : ℝ) + 1)⁻¹ := by
    have hlog_le : Real.log ((Fintype.card V : ℝ) + 1) ≤ (k : ℝ) / M := by
      rw [le_div_iff₀ hM_pos]
      linarith
    have hneg : -((k : ℝ) / M) ≤ -Real.log ((Fintype.card V : ℝ) + 1) := by linarith
    calc Real.exp (-((k : ℝ) / M))
        ≤ Real.exp (-Real.log ((Fintype.card V : ℝ) + 1)) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log ((Fintype.card V : ℝ) + 1)))⁻¹ := Real.exp_neg _
      _ = ((Fintype.card V : ℝ) + 1)⁻¹ := by
          rw [Real.exp_log (by positivity : (0 : ℝ) < (Fintype.card V : ℝ) + 1)]
  have hlt : ((Finset.univ : Finset V).card : ℝ) * (1 - 1 / M) ^ k < 1 := by
    rw [Finset.card_univ]
    have hV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
    calc (Fintype.card V : ℝ) * (1 - 1 / M) ^ k
        ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) hV_nonneg
      _ < ((Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1)⁻¹ :=
          mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hpos)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hcol_k : (G.induce ((Finset.univ : Finset V) : Set V)).Colorable k :=
    exists_colorable_of_indep_decay hM h k Finset.univ hlt
  have hiso : G ≃g G.induce ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ]
    exact G.induceUnivIso.symm
  exact (hcol_k.of_hom hiso.toHom).mono (Nat.le_succ k)

/-- **Recursive stable-set deletion chromatic bound (`chromaticNumber`).** If every nonempty
induced subgraph $G[S]$ of a finite graph $G$ has independence number at least $|S| / M$
($M \ge 1$), then $\chi(G) \le \lceil M \log(|V(G)| + 1) \rceil + 1$. -/
theorem chromaticNumber_le_of_forall_induce_indepNum_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ S : Finset V, S.Nonempty →
      (S.card : ℝ) / M ≤ ((G.induce (S : Set V)).indepNum : ℝ)) :
    G.chromaticNumber ≤ (Nat.ceil (M * Real.log (Fintype.card V + 1)) + 1 : ℕ) :=
  (colorable_of_forall_induce_indepNum_ge hM h).chromaticNumber_le

end RecursiveColoring

end Papers.arxiv_2409_09397
