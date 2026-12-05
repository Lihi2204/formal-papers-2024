module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.P8FreeGirthFive

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Classification and $3$-Colorability of $\{C_3, C_4, P_8\}$-Free Graphs

This module completes the self-contained formalization of Theorem A (`\label{Thm-P8-free}`,
Chudnovsky and Stacho) and the induced $3$-colorability consequence (`main.tex` lines 599–607)
under standard Lean axioms: every finite connected $\{C_3, C_4, P_8\}$-free simple graph with
minimum degree at least $3$ is isomorphic to the Petersen graph, the Heawood graph, or the
single-edge contraction of the Heawood graph, and in particular has chromatic number at most $3$;
consequently, every finite $\{C_3, C_4, P_8\}$-free simple graph is $3$-colorable.

## Proof outline

1. **Shortest-cycle extraction and girth bound `5 ≤ G.girth ≤ 6`**:
   - A finite connected graph with minimum degree at least $3$ cannot be a tree, so it admits a
     shortest cycle $C$ of length $g = G.\mathrm{girth} \ge 5$, which is automatically induced.
   - If $g \ge 9$, eight consecutive vertices of $C$ induce $P_8$; if $g \in \{7, 8\}$, external
     neighbors of $C$ extend a 7- or 6-vertex arc of $C$ to an induced $P_8$.
2. **Girth $6$ case (`nonempty_iso_heawoodGraph_of_girth_six`)**:
   - Analyzing the layers $V(C)$, $A_i = N(v_i) \setminus V(C)$ ($i \in \mathrm{Fin}\ 6$), and
     $D = (V(C) \cup \bigcup A_i)^c$ forces $|A_i| = 1$, antipodal edges $a_i a_{i+3}$, and
     exact distance-2 hubs $D = \{z_0, z_1\}$, identifying $G \simeq_g \mathrm{heawoodGraph}$.
3. **Girth $5$ case (`nonempty_iso_petersen_or_heawoodContracted_of_fiveCycle`)**:
   - Imported from `P8FreeGirthFive`, classifying induced $5$-cycle hosts as either
     `petersenGraph` (`D = ∅`) or `heawoodContracted` (`D ≠ ∅`).
4. **Classification and $3$-colorability (`thm_P8_free`, `thm_P8_free_of_isInG3Tilde`,
   `isInG3Tilde_pathGraph_eight_iff`, `isG3TildeFinite_pathGraph_eight`,
   `colorable_three_of_isC3C4Free_of_not_pathGraph_eight`,
   `chromaticNumber_le_three_of_isC3C4Free_of_not_pathGraph_eight`)**:
   - Combines the girth-$5$ and girth-$6$ classifications with the $3$-colorings of the three
     sporadic graphs, and deduces $3$-colorability of arbitrary finite $\{C_3, C_4, P_8\}$-free
     graphs by strong induction on $|V(G)|$.

## Main declarations

- `nonempty_iso_heawoodGraph_of_girth_six`.
- `thm_P8_free`, `thm_P8_free_of_isInG3Tilde`, `isInG3Tilde_pathGraph_eight_iff`,
  `isG3TildeFinite_pathGraph_eight`.
- `colorable_three_of_isC3C4Free_of_not_pathGraph_eight`,
  `chromaticNumber_le_three_of_isC3C4Free_of_not_pathGraph_eight`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 1.1 (`main.tex` lines
  599–607):
  - Theorem A (`\label{Thm-P8-free}`, Chudnovsky and Stacho): `thm_P8_free`,
    `thm_P8_free_of_isInG3Tilde`, `isInG3Tilde_pathGraph_eight_iff`,
    `isG3TildeFinite_pathGraph_eight`.
  - General $3$-colorability of finite $\{C_3, C_4, P_8\}$-free graphs (`main.tex` lines 599–600):
    `colorable_three_of_isC3C4Free_of_not_pathGraph_eight`,
    `chromaticNumber_le_three_of_isC3C4Free_of_not_pathGraph_eight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### Shortest-cycle extraction, induced cycles, and girth bound `5 ≤ G.girth ≤ 6` -/

section ShortestCycle

private lemma exists_girth_cycle {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hc34 : IsC3C4Free G) (hdeg : 3 ≤ G.minDegree) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ G.girth = c.length ∧ 5 ≤ G.girth := by
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨v₁, hv₀₁, _⟩ := exists_adj_ne_of_two_le_minDegree (Nat.le_of_succ_le hdeg) v₀ v₀
    have : Nontrivial V := ⟨⟨v₀, v₁, hv₀₁.ne⟩⟩
    have htree : G.IsTree := ⟨hconn, hacyc⟩
    obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hnc1 : (G.neighborSet v).ncard = 1 := (G.ncard_neighborSet v).trans hv
    have hnc3 : 3 ≤ (G.neighborSet v).ncard := three_le_ncard_neighborSet_of_minDegree hdeg v
    omega
  obtain ⟨u, c, hc, hlen⟩ := exists_girth_eq_length.mpr hnot_acyc
  have h5 : 5 ≤ G.girth := by
    rw [hlen]
    exact (isC3C4Free_iff_forall_isCycle_five_le_length.mp hc34) u c hc
  exact ⟨u, c, hc, hlen, h5⟩

private lemma walk_getVert_adj_succ_mod {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (i : Fin c.length) :
    G.Adj (c.getVert i.1) (c.getVert ((i.1 + 1) % c.length)) := by
  have h3 := hc.three_le_length
  by_cases hlast : i.1 + 1 < c.length
  · rw [Nat.mod_eq_of_lt hlast]; exact c.adj_getVert_succ i.2
  · have hi : i.1 + 1 = c.length := by omega
    rw [hi, Nat.mod_self, c.getVert_zero]
    have hstep := c.adj_getVert_succ i.2
    rwa [hi, c.getVert_length] at hstep

private lemma exists_path_of_step_inj {V : Type*} {G : SimpleGraph V} :
    ∀ (f : ℕ → V) (n : ℕ), (∀ k < n, G.Adj (f k) (f (k + 1))) →
      (∀ ⦃a b : ℕ⦄, a ≤ n → b ≤ n → f a = f b → a = b) →
      ∃ p : G.Walk (f 0) (f n), p.IsPath ∧ p.length = n ∧
        ∀ x ∈ p.support, ∃ k ≤ n, x = f k
  | f, 0, _, _ =>
    ⟨.nil, Walk.IsPath.nil, rfl, fun x hx ↦ ⟨0, le_rfl, by simpa using hx⟩⟩
  | f, n + 1, hadj, hinj => by
    obtain ⟨p, hp, hplen, hpsupp⟩ := exists_path_of_step_inj (fun k ↦ f (k + 1)) n
      (fun k hk ↦ hadj (k + 1) (Nat.succ_lt_succ hk))
      (fun a b ha hb hab ↦ Nat.succ.inj (hinj (Nat.succ_le_succ ha) (Nat.succ_le_succ hb) hab))
    have hnot_mem : f 0 ∉ p.support := fun hmem ↦ by
      obtain ⟨k, hk, hfk⟩ := hpsupp (f 0) hmem
      have := hinj (Nat.zero_le _) (Nat.succ_le_succ hk) hfk
      omega
    let q : G.Walk (f 0) (f (n + 1)) := .cons (hadj 0 (Nat.zero_lt_succ n)) p
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      exact List.nodup_cons.mpr ⟨hnot_mem, hp.support_nodup⟩
    refine ⟨q, hq_path, by simp [q, hplen], fun x hx ↦ ?_⟩
    simp only [q, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxp
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := hpsupp x hxp
      exact ⟨k + 1, Nat.succ_le_succ hk, rfl⟩

private lemma add_mod_eq_if {s x L : ℕ} (hs : s < L) (hx : x < L) :
    (s + x) % L = if s + x < L then s + x else s + x - L := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma exists_cycle_arc_path {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {s d : ℕ} (hs : s < c.length) (hd : d < c.length) :
    ∃ p : G.Walk (c.getVert s) (c.getVert ((s + d) % c.length)),
      p.IsPath ∧ p.length = d ∧
        ∀ w ∈ p.support, ∃ k : Fin c.length, w = c.getVert k.1 := by
  have h3 := hc.three_le_length
  let f : ℕ → V := fun k ↦ c.getVert ((s + k) % c.length)
  have hf0 : f 0 = c.getVert s := congrArg c.getVert (Nat.mod_eq_of_lt hs)
  have hstep : ∀ k < d, G.Adj (f k) (f (k + 1)) := fun k _ ↦ by
    let m : Fin c.length := ⟨(s + k) % c.length, Nat.mod_lt _ (by omega)⟩
    have hm : (m.1 + 1) % c.length = (s + (k + 1)) % c.length := by
      dsimp [m]; rw [Nat.mod_add_mod, add_assoc]
    simpa [f, m, hm] using walk_getVert_adj_succ_mod hc m
  have hinj : ∀ ⦃a b : ℕ⦄, a ≤ d → b ≤ d → f a = f b → a = b := fun a b ha hb hab ↦ by
    have hlt1 := Nat.mod_lt (s + a) (by omega : 0 < c.length)
    have hlt2 := Nat.mod_lt (s + b) (by omega : 0 < c.length)
    have hmod_eq : (s + a) % c.length = (s + b) % c.length :=
      hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hab
    rw [add_mod_eq_if hs (Nat.lt_of_le_of_lt ha hd),
      add_mod_eq_if hs (Nat.lt_of_le_of_lt hb hd)] at hmod_eq
    split_ifs at hmod_eq <;> omega
  obtain ⟨p₀, hp₀, hplen₀, hpsupp₀⟩ := exists_path_of_step_inj f d hstep hinj
  let p : G.Walk (c.getVert s) (c.getVert ((s + d) % c.length)) := p₀.copy hf0 rfl
  have hp : p.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hp₀.support_nodup
  refine ⟨p, hp, by simp [p, hplen₀], fun w hw ↦ ?_⟩
  rw [Walk.support_copy] at hw
  obtain ⟨k, _, rfl⟩ := hpsupp₀ w hw
  exact ⟨⟨(s + k) % c.length, Nat.mod_lt _ (by omega)⟩, rfl⟩

private lemma exists_arc_paths {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {i j : Fin c.length} (hlt : i.1 < j.1) :
    ∃ (p : G.Walk (c.getVert i.1) (c.getVert j.1))
      (q : G.Walk (c.getVert j.1) (c.getVert i.1)),
      p.IsPath ∧ q.IsPath ∧ p.length = j.1 - i.1 ∧ q.length = c.length - (j.1 - i.1) ∧
        (∀ w ∈ p.support, ∃ k : Fin c.length, w = c.getVert k.1) ∧
        (∀ w ∈ q.support, ∃ k : Fin c.length, w = c.getVert k.1) := by
  obtain ⟨p₀, hp₀, hplen₀, hpsupp₀⟩ := exists_cycle_arc_path hc i.2 (d := j.1 - i.1) (by omega)
  have hp_end : (i.1 + (j.1 - i.1)) % c.length = j.1 := by
    rw [Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt j.2]
  obtain ⟨q₀, hq₀, hqlen₀, hqsupp₀⟩ :=
    exists_cycle_arc_path hc j.2 (d := c.length - (j.1 - i.1)) (by omega)
  have hq_end : (j.1 + (c.length - (j.1 - i.1))) % c.length = i.1 := by
    have : j.1 + (c.length - (j.1 - i.1)) = c.length + i.1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
  let p := p₀.copy rfl (congrArg c.getVert hp_end)
  let q := q₀.copy rfl (congrArg c.getVert hq_end)
  exact ⟨p, q, by rw [Walk.isPath_def, Walk.support_copy]; exact hp₀.support_nodup,
    by rw [Walk.isPath_def, Walk.support_copy]; exact hq₀.support_nodup,
    by simp [p, hplen₀], by simp [q, hqlen₀],
    fun w hw ↦ hpsupp₀ w (by rwa [Walk.support_copy] at hw),
    fun w hw ↦ hqsupp₀ w (by rwa [Walk.support_copy] at hw)⟩

private lemma girth_le_of_path_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    {p q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    G.girth ≤ p.length + q.length := by
  obtain ⟨_, _, _, c, hc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  exact hc.girth_le_length.trans hlen

private lemma shortestCycle_induced {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hmin : G.girth = c.length) :
    Function.Injective (fun i : Fin c.length ↦ c.getVert i.1) ∧
      ∀ i j : Fin c.length,
        G.Adj (c.getVert i.1) (c.getVert j.1) ↔
          (i.1 + 1) % c.length = j.1 ∨ (j.1 + 1) % c.length = i.1 := by
  have h3 := hc.three_le_length
  have hinj : Function.Injective (fun i : Fin c.length ↦ c.getVert i.1) := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij)
  refine ⟨hinj, fun i j ↦ ⟨fun hadj ↦ ?_, fun hstep ↦ ?_⟩⟩
  · by_contra hno
    have hij_ne : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ hadj)
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hadj.symm (by tauto) hij_ne.symm (by omega)
    have hsep1 : 2 ≤ j.1 - i.1 := by
      by_contra hlt2
      have : i.1 + 1 = j.1 := by omega
      exact hno (Or.inl (by rw [this, Nat.mod_eq_of_lt j.2]))
    have hsep2 : 2 ≤ c.length - (j.1 - i.1) := by
      by_contra hlt2
      have hwrap : j.1 + 1 = c.length ∧ i.1 = 0 := by omega
      exact hno (Or.inr (by rw [hwrap.1, Nat.mod_self, hwrap.2]))
    obtain ⟨p, q, hp, hq, hplen, hqlen, _, _⟩ := exists_arc_paths hc hlt
    rcases le_or_gt (j.1 - i.1) (c.length - (j.1 - i.1)) with hside | hside
    · have hne : p ≠ hadj.toWalk := fun heq ↦ by
        have := congrArg Walk.length heq; simp [hplen] at this; omega
      have hle := girth_le_of_path_ne hp hadj.isPath_toWalk hne
      simp only [hplen, Adj.toWalk, Walk.length_cons, Walk.length_nil] at hle; omega
    · have hne : q ≠ hadj.symm.toWalk := fun heq ↦ by
        have := congrArg Walk.length heq; simp [hqlen] at this; omega
      have hle := girth_le_of_path_ne hq hadj.symm.isPath_toWalk hne
      simp only [hqlen, Adj.toWalk, Walk.length_cons, Walk.length_nil] at hle; omega
  · rcases hstep with h1 | h1
    · rw [← h1]; exact walk_getVert_adj_succ_mod hc i
    · rw [← h1]; exact (walk_getVert_adj_succ_mod hc j).symm

private lemma shortestCycle_ext_unique_neighbor {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hmin : G.girth = c.length) (h5 : 5 ≤ c.length)
    {x : V} (hx : ∀ k : Fin c.length, x ≠ c.getVert k.1)
    {i j : Fin c.length} (hi : G.Adj x (c.getVert i.1)) (hj : G.Adj x (c.getVert j.1)) :
    i = j := by
  by_contra hij
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this hj hi (Ne.symm hij) (by omega)
  obtain ⟨p, q, hp, hq, hplen, hqlen, hpsupp, hqsupp⟩ := exists_arc_paths hc hlt
  have hinj := (shortestCycle_induced hc hmin).1
  have h2ij : (Walk.cons hi.symm (Walk.cons hj .nil)).IsPath := by
    simp [Walk.isPath_def, hi.ne.symm, hj.ne, hinj.ne hij]
  have h2ji : (Walk.cons hj.symm (Walk.cons hi .nil)).IsPath := by
    simp [Walk.isPath_def, hj.ne.symm, hi.ne, (hinj.ne hij).symm]
  rcases le_or_gt (j.1 - i.1) (c.length - (j.1 - i.1)) with hside | hside
  · have hne : p ≠ Walk.cons hi.symm (Walk.cons hj .nil) := fun heq ↦ by
      have hx_mem : x ∈ p.support := by rw [heq]; simp
      obtain ⟨k, hk⟩ := hpsupp x hx_mem
      exact hx k hk
    have hle := girth_le_of_path_ne hp h2ij hne
    simp only [hplen, Walk.length_cons, Walk.length_nil] at hle; omega
  · have hne : q ≠ Walk.cons hj.symm (Walk.cons hi .nil) := fun heq ↦ by
      have hx_mem : x ∈ q.support := by rw [heq]; simp
      obtain ⟨k, hk⟩ := hqsupp x hx_mem
      exact hx k hk
    have hle := girth_le_of_path_ne hq h2ji hne
    simp only [hqlen, Walk.length_cons, Walk.length_nil] at hle; omega

private lemma girth_le_six_of_not_pathGraph_eight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    (hdeg : 3 ≤ G.minDegree) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hmin : G.girth = c.length) (h5 : 5 ≤ c.length) :
    c.length ≤ 6 := by
  by_contra! hgt
  obtain ⟨hinj, hadj⟩ := shortestCycle_induced hc hmin
  let w : ℕ → V := c.getVert
  have hw_ne : ∀ {a b : ℕ}, a < c.length → b < c.length → a ≠ b → w a ≠ w b :=
    fun {a b} ha hb hab ↦ hinj.ne (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Fin.ne_of_val_ne hab)
  by_cases h9 : 9 ≤ c.length
  · refine hfree (exists_isInducedPathSeq_iff_isIndContained.mp ⟨fun i : Fin 8 ↦ w i.1,
      fun i j hij ↦ Fin.ext (by
        have := hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
        exact Fin.mk.inj this),
      fun i j ↦ ?_⟩)
    have h0 := hadj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    dsimp only at h0
    rw [h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h78 : c.length = 7 ∨ c.length = 8 := by omega
  have hext : ∀ {i : ℕ} (hi : i < c.length),
      ∃ x : V, G.Adj (w i) x ∧ (∀ k < c.length, x ≠ w k) ∧
        ∀ k < c.length, G.Adj x (w k) → k = i := by
    intro i hi
    let ip : ℕ := (i + c.length - 1) % c.length
    let is : ℕ := (i + 1) % c.length
    obtain ⟨x, hvx, hxp, hxs⟩ := exists_adj_ne_ne_of_three_le_minDegree hdeg (w i) (w ip) (w is)
    have hx_notC : ∀ k : Fin c.length, x ≠ w k.1 := fun k hxk ↦ by
      have hadj_ik : G.Adj (w i) (w k.1) := hxk ▸ hvx
      have h0 := (hadj ⟨i, hi⟩ k).mp hadj_ik
      dsimp only at h0
      rcases h0 with h1 | h1
      · exact hxs (hxk.trans (congrArg w h1.symm))
      · have hk_eq : k.1 = ip := by
          have hklt := k.2
          dsimp [ip]
          by_cases hk1 : k.1 + 1 < c.length
          · rw [Nat.mod_eq_of_lt hk1] at h1
            have : i + c.length - 1 = c.length + k.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hklt]
          · have hk_last : k.1 + 1 = c.length := by omega
            rw [hk_last, Nat.mod_self] at h1
            have hi0 : i = 0 := h1.symm
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        exact hxp (hxk.trans (congrArg w hk_eq))
    exact ⟨x, hvx, fun k hk ↦ hx_notC ⟨k, hk⟩, fun k hk hxk ↦
      Fin.mk.inj (shortestCycle_ext_unique_neighbor hc hmin h5 hx_notC
        (i := ⟨k, hk⟩) (j := ⟨i, hi⟩) hxk hvx.symm)⟩
  rcases h78 with h7 | h8
  · obtain ⟨x₀, hv0x₀, hx₀_notC, hx₀_only⟩ := hext (i := 0) (by omega)
    obtain ⟨x₅, hv5x₅, hx₅_notC, hx₅_only⟩ := hext (i := 5) (by omega)
    have hw_adj : ∀ {a b : ℕ}, a < 7 → b < 7 →
        (G.Adj (w a) (w b) ↔ (a + 1) % 7 = b ∨ (b + 1) % 7 = a) := fun {a b} ha hb ↦ by
      have h0 := hadj ⟨a, by omega⟩ ⟨b, by omega⟩
      dsimp only at h0
      rwa [h7] at h0
    have hn_x0_x5 : ¬ G.Adj x₀ x₅ := fun h ↦ by
      have h06 : G.Adj (w 0) (w 6) := (hw_adj (by decide) (by decide)).mpr (Or.inr (by decide))
      have h56 : G.Adj (w 5) (w 6) := (hw_adj (by decide) (by decide)).mpr (Or.inl (by decide))
      have h5cyc : (Walk.cons hv0x₀.symm (Walk.cons h06
          (Walk.cons h56.symm (Walk.cons hv5x₅ .nil)))).IsPath := by
        simp [Walk.isPath_def, hv0x₀.ne.symm, hx₀_notC 6 (by omega), hx₀_notC 5 (by omega), h.ne,
          h06.ne, hw_ne (a := 0) (b := 5) (by omega) (by omega) (by decide),
          (hx₅_notC 0 (by omega)).symm, h56.ne.symm, (hx₅_notC 6 (by omega)).symm, hv5x₅.ne]
      have hne_w : Walk.cons hv0x₀.symm (Walk.cons h06
          (Walk.cons h56.symm (Walk.cons hv5x₅ .nil))) ≠ h.toWalk := fun heq ↦ by
        have := congrArg Walk.length heq; simp at this
      have hle := girth_le_of_path_ne h5cyc h.isPath_toWalk hne_w
      simp only [Adj.toWalk, Walk.length_cons, Walk.length_nil] at hle; omega
    have hnx0 : ∀ {k : ℕ}, k < 7 → k ≠ 0 → ¬ G.Adj x₀ (w k) :=
      fun hk hk0 hadjk ↦ hk0 (hx₀_only _ (by omega) hadjk)
    have hnx5 : ∀ {k : ℕ}, k < 7 → k ≠ 5 → ¬ G.Adj (w k) x₅ :=
      fun hk hk5 hadjk ↦ hk5 (hx₅_only _ (by omega) hadjk.symm)
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := x₀) (v₁ := w 0) (v₂ := w 1) (v₃ := w 2)
      (v₄ := w 3) (v₅ := w 4) (v₆ := w 5) (v₇ := x₅)
      hv0x₀.symm
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      hv5x₅
      (hx₀_notC 1 (by omega))
      (hw_ne (by omega) (by omega) (by decide))
      (hw_ne (by omega) (by omega) (by decide))
      (hw_ne (by omega) (by omega) (by decide))
      (hw_ne (by omega) (by omega) (by decide))
      (hx₅_notC 4 (by omega)).symm
      (hnx0 (by decide) (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      (hnx5 (by decide) (by decide))
      (hnx0 (by decide) (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      (hnx5 (by decide) (by decide))
      (hnx0 (by decide) (by decide))
      (hnx5 (by decide) (by decide))
      hn_x0_x5)
  · obtain ⟨x₀, hv0x₀, hx₀_notC, hx₀_only⟩ := hext (i := 0) (by omega)
    have hw_adj : ∀ {a b : ℕ}, a < 8 → b < 8 →
        (G.Adj (w a) (w b) ↔ (a + 1) % 8 = b ∨ (b + 1) % 8 = a) := fun {a b} ha hb ↦ by
      have h0 := hadj ⟨a, by omega⟩ ⟨b, by omega⟩
      dsimp only at h0
      rwa [h8] at h0
    have hnx0 : ∀ {k : ℕ}, k < 8 → k ≠ 0 → ¬ G.Adj x₀ (w k) :=
      fun hk hk0 hadjk ↦ hk0 (hx₀_only _ (by omega) hadjk)
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := x₀) (v₁ := w 0) (v₂ := w 1) (v₃ := w 2)
      (v₄ := w 3) (v₅ := w 4) (v₆ := w 5) (v₇ := w 6)
      hv0x₀.symm
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      ((hw_adj (by decide) (by decide)).mpr (Or.inl (by decide)))
      (hx₀_notC 1 (by omega))
      (hw_ne (by omega) (by omega) (by decide))
      (hw_ne (by omega) (by omega) (by decide))
      (hw_ne (by omega) (by omega) (by decide))
      (hw_ne (by omega) (by omega) (by decide))
      (hw_ne (by omega) (by omega) (by decide))
      (hnx0 (by decide) (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      (hnx0 (by decide) (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      (hnx0 (by decide) (by decide))
      ((hw_adj (by decide) (by decide)).not.mpr (by decide))
      (hnx0 (by decide) (by decide)))

end ShortestCycle

/-! ### Girth $6$ case: isomorphism with `heawoodGraph` -/

section GirthSix

/-- Every finite connected $\{C_3, C_4, P_8\}$-free simple graph with minimum degree at least `3`
and girth `6` is isomorphic to `heawoodGraph`. -/
theorem nonempty_iso_heawoodGraph_of_girth_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hmin : G.girth = c.length) (h6 : c.length = 6) :
    Nonempty (G ≃g heawoodGraph) := by
  let v : Fin 6 → V := fun i ↦ c.getVert i.1
  obtain ⟨hinj0, hadj0⟩ := shortestCycle_induced hc hmin
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    have := hinj0 (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (Fin.mk.inj this)
  have hv_adj : ∀ i j : Fin 6, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1 := by
    intro i j
    have h0 := hadj0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    dsimp only at h0
    change G.Adj (v i) (v j) ↔ _ at h0
    rw [h0, h6]
    fin_cases i <;> fin_cases j <;> decide
  have hv_adj_succ : ∀ i : Fin 6, G.Adj (v i) (v (i + 1)) :=
    fun i ↦ (hv_adj i (i + 1)).mpr (Or.inl rfl)
  have hv_adj_pred : ∀ i : Fin 6, G.Adj (v i) (v (i - 1)) :=
    fun i ↦ (hv_adj i (i - 1)).mpr (Or.inr rfl)
  have huniqC : ∀ {x : V}, (∀ k : Fin 6, x ≠ v k) →
      ∀ {i j : Fin 6}, G.Adj x (v i) → G.Adj x (v j) → i = j := fun {x} hx {i j} hi hj ↦ by
    have hx' : ∀ k : Fin c.length, x ≠ c.getVert k.1 := fun k ↦ hx ⟨k.1, by omega⟩
    have := shortestCycle_ext_unique_neighbor hc hmin (by omega) hx'
      (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩) hi hj
    exact Fin.ext (Fin.mk.inj this)
  have hno5 : ∀ {x₀ x₁ x₂ x₃ x₄ : V}, List.Nodup [x₀, x₁, x₂, x₃, x₄] →
      G.Adj x₀ x₁ → G.Adj x₁ x₂ → G.Adj x₂ x₃ → G.Adj x₃ x₄ → ¬ G.Adj x₄ x₀ := by
    intro x₀ x₁ x₂ x₃ x₄ hnd h01 h12 h23 h34 h40
    have hp : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 .nil)))).IsPath := by
      simpa [Walk.isPath_def] using hnd
    have hne : Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 .nil))) ≠
        h40.symm.toWalk := fun heq ↦ by have := congrArg Walk.length heq; simp at this
    have hle := girth_le_of_path_ne hp h40.symm.isPath_toWalk hne
    simp only [Adj.toWalk, Walk.length_cons, Walk.length_nil] at hle; omega
  let C : Set V := Set.range v
  let A : Fin 6 → Set V := fun i ↦ G.neighborSet (v i) \ C
  let D : Set V := (C ∪ ⋃ i : Fin 6, A i)ᶜ
  have hA_nonC : ∀ {i : Fin 6} {x : V}, x ∈ A i → ∀ k : Fin 6, x ≠ v k := fun hx k hxk ↦
    hx.2 ⟨k, hxk.symm⟩
  have hA_not_adj_v : ∀ {i j : Fin 6} {x : V}, x ∈ A i → i ≠ j → ¬ G.Adj x (v j) :=
    fun hx hij hxv ↦ hij (huniqC (hA_nonC hx) hx.1.symm hxv)
  have hA_disj : ∀ {i j : Fin 6} {x : V}, x ∈ A i → x ∈ A j → i = j :=
    fun hxi hxj ↦ huniqC (hA_nonC hxi) hxi.1.symm hxj.1.symm
  have hA_nonempty : ∀ i : Fin 6, (A i).Nonempty := by
    intro i
    obtain ⟨x, hvx, hxp, hxs⟩ :=
      exists_adj_ne_ne_of_three_le_minDegree hdeg (v i) (v (i - 1)) (v (i + 1))
    refine ⟨x, hvx, ?_⟩
    rintro ⟨k, rfl⟩
    rcases (hv_adj i k).mp hvx with rfl | rfl <;> [exact hxs rfl; exact hxp rfl]
  have hA_adj_only_opp :
      ∀ {i j : Fin 6} {x y : V}, x ∈ A i → y ∈ A j → G.Adj x y → j = i + 3 := by
    intro i j x y hx hy hxy
    by_contra hne3
    have hij : i ≠ j := fun h ↦ hc34.not_adj_of_adj_adj hx.1.symm (h ▸ hy.1) hxy
    have hne_adj : j ≠ i + 1 ∧ j ≠ i - 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · subst h
        exact hc34.not_adj_of_common_neighbors (hA_nonC hx (i + 1))
          (hA_nonC hy i).symm hx.1.symm hxy (hv_adj_succ i).symm hy.1
      · subst h
        exact hc34.not_adj_of_common_neighbors (hA_nonC hx (i - 1))
          (hA_nonC hy i).symm hx.1.symm hxy (hv_adj_pred i).symm hy.1
    have hfin6 : ∀ a b : Fin 6,
        a ≠ b → b ≠ a + 3 → b ≠ a + 1 → b ≠ a - 1 → b = a + 2 ∨ b = a - 2 := by decide
    rcases hfin6 i j hij hne3 hne_adj.1 hne_adj.2 with rfl | rfl
    · refine hno5 (x₀ := x) (x₁ := v i) (x₂ := v (i + 1)) (x₃ := v (i + 2)) (x₄ := y) ?_
        hx.1.symm (hv_adj_succ i) (by simpa [add_assoc] using hv_adj_succ (i + 1)) hy.1 hxy.symm
      have hv01 : v i ≠ v (i + 1) := hv_inj.ne (by fin_cases i <;> decide)
      have hv02 : v i ≠ v (i + 2) := hv_inj.ne (by fin_cases i <;> decide)
      have hv12 : v (i + 1) ≠ v (i + 2) := hv_inj.ne (by fin_cases i <;> decide)
      simp [hA_nonC hx, (hA_nonC hy _).symm, hxy.ne, hv01, hv02, hv12]
    · refine hno5 (x₀ := x) (x₁ := v i) (x₂ := v (i - 1)) (x₃ := v (i - 2)) (x₄ := y) ?_
        hx.1.symm (hv_adj_pred i) (by simpa [sub_sub] using hv_adj_pred (i - 1)) hy.1 hxy.symm
      have hv01 : v i ≠ v (i - 1) := hv_inj.ne (by fin_cases i <;> decide)
      have hv02 : v i ≠ v (i - 2) := hv_inj.ne (by fin_cases i <;> decide)
      have hv12 : v (i - 1) ≠ v (i - 2) := hv_inj.ne (by fin_cases i <;> decide)
      simp [hA_nonC hx, (hA_nonC hy _).symm, hxy.ne, hv01, hv02, hv12]
  have hD_not_C : ∀ {z : V}, z ∈ D → ∀ k : Fin 6, z ≠ v k :=
    fun hz k hzk ↦ hz (Or.inl ⟨k, hzk.symm⟩)
  have hD_not_adj_C : ∀ {z : V}, z ∈ D → ∀ k : Fin 6, ¬ G.Adj z (v k) := fun hz k hzk ↦
    hz (Or.inr (Set.mem_iUnion.mpr ⟨k, hzk.symm, fun ⟨j, hj⟩ ↦ hD_not_C hz j hj.symm⟩))
  have hD_not_A : ∀ {z : V}, z ∈ D → ∀ k : Fin 6, z ∉ A k := fun hz k hzk ↦
    hz (Or.inr (Set.mem_iUnion.mpr ⟨k, hzk⟩))
  have hD_hits_plus4 : ∀ {i : Fin 6} {z x y : V}, z ∈ D → x ∈ A i → y ∈ A (i + 4) →
      G.Adj z x → G.Adj z y := by
    intro i z x y hz hx hy hzx
    by_contra hnz
    have hxy : ¬ G.Adj x y := fun h ↦ by
      have h3 := hA_adj_only_opp hx hy h
      have hne : ∀ a : Fin 6, a + 4 ≠ a + 3 := by decide
      exact hne i h3
    have hne_i : ∀ d₁ d₂ : Fin 6, d₁ ≠ d₂ → v (i + d₁) ≠ v (i + d₂) := fun d₁ d₂ hd ↦
      hv_inj.ne (fun h ↦ hd (add_left_cancel h))
    have hnv : ∀ d₁ d₂ : Fin 6, d₂ ≠ d₁ + 1 → d₂ ≠ d₁ - 1 →
        ¬ G.Adj (v (i + d₁)) (v (i + d₂)) := fun d₁ d₂ h1 h2 h ↦ by
      rcases (hv_adj (i + d₁) (i + d₂)).mp h with h' | h'
      · exact h1 (add_left_cancel (by rw [h', add_assoc]))
      · exact h2 (add_left_cancel (by rw [h', add_sub_assoc]))
    have hi0 : i + 0 = i := add_zero i
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      hzx hx.1.symm
      (by simpa [hi0] using hv_adj_succ i)
      (by simpa [add_assoc] using hv_adj_succ (i + 1))
      (by simpa [add_assoc] using hv_adj_succ (i + 2))
      (by simpa [add_assoc] using hv_adj_succ (i + 3))
      hy.1
      (hD_not_C hz i)
      (hA_nonC hx (i + 1))
      (by simpa [hi0] using hne_i 0 2 (by decide))
      (hne_i 1 3 (by decide))
      (hne_i 2 4 (by decide))
      (hA_nonC hy (i + 3)).symm
      (hD_not_adj_C hz (i + 2))
      (hA_not_adj_v hx (by fin_cases i <;> decide))
      (by simpa [hi0] using hnv 0 4 (by decide) (by decide))
      (fun h ↦ hA_not_adj_v hy (by fin_cases i <;> decide) h.symm)
      (hD_not_adj_C hz (i + 3))
      (hA_not_adj_v hx (by fin_cases i <;> decide))
      (fun h ↦ hA_not_adj_v hy (by fin_cases i <;> decide) h.symm)
      (hD_not_adj_C hz (i + 4))
      hxy
      hnz)
  have hD_hits_plus2 : ∀ {i : Fin 6} {z x y : V}, z ∈ D → x ∈ A i → y ∈ A (i + 2) →
      G.Adj z x → G.Adj z y := by
    intro i z x y hz hx hy hzx
    by_contra hnz
    have hxy : ¬ G.Adj x y := fun h ↦ by
      have h3 := hA_adj_only_opp hx hy h
      have hne : ∀ a : Fin 6, a + 2 ≠ a + 3 := by decide
      exact hne i h3
    have hne_i : ∀ d₁ d₂ : Fin 6, d₁ ≠ d₂ → v (i - d₁) ≠ v (i - d₂) := fun d₁ d₂ hd ↦
      hv_inj.ne (fun h ↦ hd (sub_right_inj.mp h))
    have hnv : ∀ d₁ d₂ : Fin 6, d₂ ≠ d₁ + 1 → d₂ ≠ d₁ - 1 →
        ¬ G.Adj (v (i - d₁)) (v (i - d₂)) := fun d₁ d₂ h1 h2 h ↦ by
      have h0 := (hv_adj (i - d₁) (i - d₂)).mp h
      have hfin : ∀ a b c : Fin 6, b ≠ c + 1 → b ≠ c - 1 →
          ¬ (a - b = (a - c) + 1 ∨ a - b = (a - c) - 1) := by decide
      exact hfin i d₂ d₁ h1 h2 h0
    have hi4 : i - 4 = i + 2 := by fin_cases i <;> decide
    have hi0 : i - 0 = i := sub_zero i
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      hzx hx.1.symm
      (by simpa [hi0] using hv_adj_pred i)
      (by simpa [sub_sub] using hv_adj_pred (i - 1))
      (by simpa [sub_sub] using hv_adj_pred (i - 2))
      (by simpa [sub_sub] using hv_adj_pred (i - 3))
      (hi4.symm ▸ hy.1)
      (hD_not_C hz i)
      (hA_nonC hx (i - 1))
      (by simpa [hi0] using hne_i 0 2 (by decide))
      (hne_i 1 3 (by decide))
      (hne_i 2 4 (by decide))
      (hA_nonC hy (i - 3)).symm
      (hD_not_adj_C hz (i - 2))
      (hA_not_adj_v hx (by fin_cases i <;> decide))
      (by simpa [hi0] using hnv 0 4 (by decide) (by decide))
      (fun h ↦ hA_not_adj_v hy (by fin_cases i <;> decide) h.symm)
      (hD_not_adj_C hz (i - 3))
      (hA_not_adj_v hx (by fin_cases i <;> decide))
      (fun h ↦ hA_not_adj_v hy (by fin_cases i <;> decide) h.symm)
      (hD_not_adj_C hz (i - 4))
      hxy
      hnz)
  have hA_exists_D : ∀ {i : Fin 6} {x : V}, x ∈ A i → ∃ z ∈ D, G.Adj x z := by
    intro i x hx
    have hsub_opp : (G.neighborSet x ∩ A (i + 3)).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
      hc34.eq_of_common_neighbors (hA_nonC hx (i + 3)) hy₁.1 hy₂.1 hy₁.2.1 hy₂.2.1
    obtain ⟨w, hwx, hw_ne_v, hw_not_opp⟩ :
        ∃ w : V, G.Adj x w ∧ w ≠ v i ∧ w ∉ A (i + 3) := by
      rcases hsub_opp.eq_empty_or_singleton with hemp | ⟨y₀, hy₀⟩
      · obtain ⟨w, hwx, hne⟩ :=
          exists_adj_ne_of_two_le_minDegree (Nat.le_of_succ_le hdeg) x (v i)
        refine ⟨w, hwx, hne, fun hmem ↦ ?_⟩
        have : w ∈ (∅ : Set V) := hemp ▸ ⟨hwx, hmem⟩
        exact this
      · obtain ⟨w, hwx, hne1, hne2⟩ :=
          exists_adj_ne_ne_of_three_le_minDegree hdeg x (v i) y₀
        refine ⟨w, hwx, hne1, fun hmem ↦ hne2 ?_⟩
        have : w ∈ ({y₀} : Set V) := hy₀ ▸ ⟨hwx, hmem⟩
        exact this
    refine ⟨w, ?_, hwx⟩
    rintro (⟨k, rfl⟩ | hU)
    · exact hw_ne_v (congrArg v (huniqC (hA_nonC hx) hwx hx.1.symm))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
      have hj3 := hA_adj_only_opp hx hj hwx
      exact hw_not_opp (hj3 ▸ hj)
  have hA_sub : ∀ i : Fin 6, (A i).Subsingleton := by
    intro i x₁ hx₁ x₂ hx₂
    obtain ⟨y, hy⟩ := hA_nonempty (i + 4)
    obtain ⟨z, hzD, hyz⟩ := hA_exists_D hy
    have hi_eq : (i + 4) + 2 = i := by fin_cases i <;> decide
    have hzx₁ : G.Adj z x₁ := hD_hits_plus2 hzD hy (hi_eq.symm ▸ hx₁) hyz.symm
    have hzx₂ : G.Adj z x₂ := hD_hits_plus2 hzD hy (hi_eq.symm ▸ hx₂) hyz.symm
    exact hc34.eq_of_common_neighbors (hD_not_C hzD i) hzx₁ hzx₂ hx₁.1 hx₂.1
  let a : Fin 6 → V := fun i ↦ (hA_nonempty i).some
  have ha_mem : ∀ i : Fin 6, a i ∈ A i := fun i ↦ (hA_nonempty i).some_mem
  have ha_inj : Function.Injective a := fun i j hij ↦ hA_disj (ha_mem i) (hij ▸ ha_mem j)
  have hD_uniq_a : ∀ i : Fin 6, (G.neighborSet (a i) ∩ D).Subsingleton := by
    intro i z₁ hz₁ z₂ hz₂
    have h1 : G.Adj z₁ (a (i + 2)) := hD_hits_plus2 hz₁.2 (ha_mem i) (ha_mem (i + 2)) hz₁.1.symm
    have h2 : G.Adj z₂ (a (i + 2)) := hD_hits_plus2 hz₂.2 (ha_mem i) (ha_mem (i + 2)) hz₂.1.symm
    exact hc34.eq_of_common_neighbors (ha_inj.ne (by fin_cases i <;> decide))
      hz₁.1 hz₂.1 h1.symm h2.symm
  obtain ⟨z₀, hz₀D, ha0z₀⟩ := hA_exists_D (ha_mem 0)
  obtain ⟨z₁, hz₁D, ha1z₁⟩ := hA_exists_D (ha_mem 1)
  have hz₀_even : ∀ i : Fin 6, i.1 % 2 = 0 → G.Adj z₀ (a i) := by
    intro i hi
    have h024 : ∀ k : Fin 6, k.1 % 2 = 0 → k = 0 ∨ k = 2 ∨ k = 4 := by decide
    rcases h024 i hi with rfl | rfl | rfl
    · exact ha0z₀.symm
    · exact hD_hits_plus2 hz₀D (ha_mem 0) (ha_mem 2) ha0z₀.symm
    · exact hD_hits_plus4 hz₀D (ha_mem 0) (ha_mem 4) ha0z₀.symm
  have hz₁_odd : ∀ i : Fin 6, i.1 % 2 ≠ 0 → G.Adj z₁ (a i) := by
    intro i hi
    have h135 : ∀ k : Fin 6, k.1 % 2 ≠ 0 → k = 1 ∨ k = 3 ∨ k = 5 := by decide
    rcases h135 i hi with rfl | rfl | rfl
    · exact ha1z₁.symm
    · exact hD_hits_plus2 hz₁D (ha_mem 1) (ha_mem 3) ha1z₁.symm
    · exact hD_hits_plus4 hz₁D (ha_mem 1) (ha_mem 5) ha1z₁.symm
  have hz_not_opp_parity :
      ∀ {z : V} {i : Fin 6}, z ∈ D → G.Adj z (a i) → ¬ G.Adj z (a (i + 1)) := by
    intro z i hz hzi hzi1
    refine hno5 (x₀ := z) (x₁ := a i) (x₂ := v i) (x₃ := v (i + 1)) (x₄ := a (i + 1)) ?_
      hzi (ha_mem i).1.symm (hv_adj_succ i) (ha_mem (i + 1)).1 hzi1.symm
    have hne_a : a i ≠ a (i + 1) := ha_inj.ne (by fin_cases i <;> decide)
    have hne_v : v i ≠ v (i + 1) := hv_inj.ne (by fin_cases i <;> decide)
    have hzn0 : z ≠ a i := hzi.ne; have hzn1 : z ≠ a (i + 1) := hzi1.ne
    simp [hzn0, hzn1, hD_not_C hz, hA_nonC (ha_mem i), (hA_nonC (ha_mem (i + 1)) _).symm,
      hne_a, hne_v]
  have hz01_ne : z₀ ≠ z₁ := fun h ↦
    hz_not_opp_parity hz₀D ha0z₀.symm (h ▸ ha1z₁.symm)
  have ha_opp_adj : ∀ i : Fin 6, G.Adj (a i) (a (i + 3)) := by
    intro i
    let z := if i.1 % 2 = 0 then z₀ else z₁
    have hzD : z ∈ D := by dsimp [z]; split_ifs <;> assumption
    have haz : G.Adj (a i) z := by
      dsimp [z]; split_ifs with h
      · exact (hz₀_even i h).symm
      · exact (hz₁_odd i h).symm
    obtain ⟨w, haw, hwv, hwz⟩ := exists_adj_ne_ne_of_three_le_minDegree hdeg (a i) (v i) z
    by_cases hwC : w ∈ C
    · obtain ⟨k, rfl⟩ := hwC
      exact False.elim (hwv (congrArg v (huniqC (hA_nonC (ha_mem i)) haw (ha_mem i).1.symm)))
    by_cases hwU : w ∈ ⋃ j : Fin 6, A j
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwU
      have hj3 := hA_adj_only_opp (ha_mem i) hj haw
      have hwa : w = a (i + 3) := hA_sub (i + 3) (hj3 ▸ hj) (ha_mem (i + 3))
      exact hwa ▸ haw
    · have hwD : w ∈ D := fun h ↦ h.elim hwC hwU
      exact False.elim (hwz (hD_uniq_a i ⟨haw, hwD⟩ ⟨haz, hzD⟩))
  have hD_no_D_adj : ∀ {z w : V} {i : Fin 6}, z ∈ D → w ∈ D → G.Adj z (a i) → ¬ G.Adj z w := by
    intro z w i hzD hwD hza hzw
    have hnv : ∀ d₁ d₂ : Fin 6, d₂ ≠ d₁ + 1 → d₂ ≠ d₁ - 1 →
        ¬ G.Adj (v (i + d₁)) (v (i + d₂)) := fun d₁ d₂ h1 h2 h ↦ by
      rcases (hv_adj (i + d₁) (i + d₂)).mp h with h' | h'
      · exact h1 (add_left_cancel (by rw [h', add_assoc]))
      · exact h2 (add_left_cancel (by rw [h', add_sub_assoc]))
    have hne_i : ∀ d₁ d₂ : Fin 6, d₁ ≠ d₂ → v (i + d₁) ≠ v (i + d₂) := fun d₁ d₂ hd ↦
      hv_inj.ne (fun h ↦ hd (add_left_cancel h))
    have hi0 : i + 0 = i := add_zero i
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      hzw.symm hza (ha_mem i).1.symm
      (by simpa [hi0] using hv_adj_succ i)
      (by simpa [add_assoc] using hv_adj_succ (i + 1))
      (by simpa [add_assoc] using hv_adj_succ (i + 2))
      (by simpa [add_assoc] using hv_adj_succ (i + 3))
      (fun h ↦ hD_not_A hwD i (h ▸ ha_mem i))
      (hD_not_C hzD i)
      (hA_nonC (ha_mem i) (i + 1))
      (by simpa [hi0] using hne_i 0 2 (by decide))
      (hne_i 1 3 (by decide))
      (hne_i 2 4 (by decide))
      (hD_not_adj_C hwD (i + 1))
      (hD_not_adj_C hzD (i + 2))
      (hA_not_adj_v (ha_mem i) (by fin_cases i <;> decide))
      (by simpa [hi0] using hnv 0 4 (by decide) (by decide))
      (hD_not_adj_C hwD (i + 2))
      (hD_not_adj_C hzD (i + 3))
      (hA_not_adj_v (ha_mem i) (by fin_cases i <;> decide))
      (hD_not_adj_C hwD (i + 3))
      (hD_not_adj_C hzD (i + 4))
      (hD_not_adj_C hwD (i + 4)))
  have hNv : ∀ i : Fin 6, G.neighborSet (v i) = {v (i - 1), v (i + 1), a i} := by
    intro i; ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ C
      · obtain ⟨k, rfl⟩ := hwC
        rcases (hv_adj i k).mp hw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr (hA_sub i ⟨hw, hwC⟩ (ha_mem i)))
    · rcases hw with rfl | rfl | rfl
      · exact hv_adj_pred i
      · exact hv_adj_succ i
      · exact (ha_mem i).1
  have hNa : ∀ i : Fin 6,
      G.neighborSet (a i) = {v i, a (i + 3), if i.1 % 2 = 0 then z₀ else z₁} := by
    intro i; ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    let z := if i.1 % 2 = 0 then z₀ else z₁
    have hzD : z ∈ D := by dsimp [z]; split_ifs <;> assumption
    have haz : G.Adj (a i) z := by
      dsimp [z]; split_ifs with h
      · exact (hz₀_even i h).symm
      · exact (hz₁_odd i h).symm
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ C
      · obtain ⟨k, rfl⟩ := hwC
        exact Or.inl (congrArg v (huniqC (hA_nonC (ha_mem i)) hw (ha_mem i).1.symm))
      by_cases hwU : w ∈ ⋃ j : Fin 6, A j
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwU
        have hj3 := hA_adj_only_opp (ha_mem i) hj hw
        exact Or.inr (Or.inl (hA_sub (i + 3) (hj3 ▸ hj) (ha_mem (i + 3))))
      · exact Or.inr (Or.inr (hD_uniq_a i ⟨hw, fun h ↦ h.elim hwC hwU⟩ ⟨haz, hzD⟩))
    · rcases hw with rfl | rfl | rfl
      · exact (ha_mem i).1.symm
      · exact ha_opp_adj i
      · exact haz
  have hNz₀ : G.neighborSet z₀ = {a 0, a 2, a 4} := by
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ C
      · obtain ⟨k, rfl⟩ := hwC; exact False.elim (hD_not_adj_C hz₀D k hw)
      by_cases hwU : w ∈ ⋃ j : Fin 6, A j
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwU
        have hwa : w = a j := hA_sub j hj (ha_mem j)
        subst hwa
        fin_cases j
        · exact Or.inl rfl
        · exact False.elim (hz_not_opp_parity hz₀D ha0z₀.symm hw)
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hz_not_opp_parity hz₀D (hz₀_even 2 (by decide)) hw)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hz_not_opp_parity hz₀D (hz₀_even 4 (by decide)) hw)
      · exact False.elim (hD_no_D_adj hz₀D (fun h ↦ h.elim hwC hwU) ha0z₀.symm hw)
    · rcases hw with rfl | rfl | rfl
      · exact ha0z₀.symm
      · exact hz₀_even 2 (by decide)
      · exact hz₀_even 4 (by decide)
  have hNz₁ : G.neighborSet z₁ = {a 1, a 3, a 5} := by
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ C
      · obtain ⟨k, rfl⟩ := hwC; exact False.elim (hD_not_adj_C hz₁D k hw)
      by_cases hwU : w ∈ ⋃ j : Fin 6, A j
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwU
        have hwa : w = a j := hA_sub j hj (ha_mem j)
        subst hwa
        fin_cases j
        · exact False.elim (hz_not_opp_parity hz₁D (hz₁_odd 5 (by decide)) hw)
        · exact Or.inl rfl
        · exact False.elim (hz_not_opp_parity hz₁D ha1z₁.symm hw)
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hz_not_opp_parity hz₁D (hz₁_odd 3 (by decide)) hw)
        · exact Or.inr (Or.inr rfl)
      · exact False.elim (hD_no_D_adj hz₁D (fun h ↦ h.elim hwC hwU) ha1z₁.symm hw)
    · rcases hw with rfl | rfl | rfl
      · exact ha1z₁.symm
      · exact hz₁_odd 3 (by decide)
      · exact hz₁_odd 5 (by decide)
  exact nonempty_iso_heawoodGraph_of_sixCycle hconn v a z₀ z₁ hv_inj ha_inj
    (fun i j h ↦ hA_nonC (ha_mem j) i h.symm)
    (fun i h ↦ hD_not_C hz₀D i h.symm)
    (fun i h ↦ hD_not_C hz₁D i h.symm)
    (fun i h ↦ hD_not_A hz₀D i (h ▸ ha_mem i))
    (fun i h ↦ hD_not_A hz₁D i (h ▸ ha_mem i))
    hz01_ne hNv hNa hNz₀ hNz₁

end GirthSix

/-! ### Full $\{C_3, C_4, P_8\}$-free classification and $3$-colorability -/

section ClassificationAndColoring

/-- Every finite connected $\{C_3, C_4, P_8\}$-free simple graph `G` with minimum degree at least
`3` is isomorphic to `petersenGraph`, `heawoodGraph`, or `heawoodContracted`, and in particular
has chromatic number at most `3`. -/
theorem thm_P8_free {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    (hdeg : 3 ≤ G.minDegree) :
    (Nonempty (G ≃g petersenGraph) ∨ Nonempty (G ≃g heawoodGraph) ∨
      Nonempty (G ≃g heawoodContracted)) ∧ G.chromaticNumber ≤ 3 := by
  have hiso : Nonempty (G ≃g petersenGraph) ∨ Nonempty (G ≃g heawoodGraph) ∨
      Nonempty (G ≃g heawoodContracted) := by
    obtain ⟨u, c, hc, hmin, h5⟩ := exists_girth_cycle hconn hc34 hdeg
    have h5' : 5 ≤ c.length := hmin ▸ h5
    have hle6 : c.length ≤ 6 := girth_le_six_of_not_pathGraph_eight hc34 hfree hdeg hc hmin h5'
    have h56 : c.length = 5 ∨ c.length = 6 := by omega
    rcases h56 with hlen5 | hlen6
    · let v : Fin 5 → V := fun i ↦ c.getVert i.1
      obtain ⟨hinj0, hadj0⟩ := shortestCycle_induced hc hmin
      have hv_inj : Function.Injective v := fun i j hij ↦ by
        have := hinj0 (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
        exact Fin.ext (Fin.mk.inj this)
      have hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1 := by
        intro i j
        have h0 := hadj0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        dsimp only at h0
        change G.Adj (v i) (v j) ↔ _ at h0
        rw [h0, hlen5]
        fin_cases i <;> fin_cases j <;> decide
      rcases nonempty_iso_petersen_or_heawoodContracted_of_fiveCycle hconn hc34 hfree hdeg
          v hv_inj hv_adj with hp | hhc
      · exact Or.inl hp
      · exact Or.inr (Or.inr hhc)
    · exact Or.inr (Or.inl (nonempty_iso_heawoodGraph_of_girth_six hconn hc34 hfree hdeg
        hc hmin hlen6))
  refine ⟨hiso, ?_⟩
  rcases hiso with h | h | h
  · obtain ⟨e⟩ := h; exact (colorable_three_petersenGraph.of_hom e.toHom).chromaticNumber_le
  · obtain ⟨e⟩ := h; exact (colorable_three_heawoodGraph.of_hom e.toHom).chromaticNumber_le
  · obtain ⟨e⟩ := h; exact (colorable_three_heawoodContracted.of_hom e.toHom).chromaticNumber_le

/-- Classification and chromatic bound for every graph `G` in
$\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\})$. -/
theorem thm_P8_free_of_isInG3Tilde {V : Type*} {G : SimpleGraph V}
    (hG : IsInG3Tilde G (pathGraph 8)) :
    (Nonempty (G ≃g petersenGraph) ∨ Nonempty (G ≃g heawoodGraph) ∨
      Nonempty (G ≃g heawoodContracted)) ∧ G.chromaticNumber ≤ 3 := by
  classical
  have : Finite V := hG.finite
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hconn, hc34, hfree, hdeg⟩ := isInG3Tilde_iff_minDegree.mp hG
  exact thm_P8_free hconn hc34 hfree hdeg

/-- Exact characterization of $\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\})$: a simple graph belongs
to the family if and only if it is isomorphic to `petersenGraph`, `heawoodGraph`, or
`heawoodContracted`. -/
theorem isInG3Tilde_pathGraph_eight_iff {V : Type*} {G : SimpleGraph V} :
    IsInG3Tilde G (pathGraph 8) ↔
      Nonempty (G ≃g petersenGraph) ∨ Nonempty (G ≃g heawoodGraph) ∨
        Nonempty (G ≃g heawoodContracted) := by
  refine ⟨fun hG ↦ (thm_P8_free_of_isInG3Tilde hG).1, ?_⟩
  rintro (h | h | h)
  · obtain ⟨e⟩ := h; exact (isInG3Tilde_iff_of_iso e).mpr isInG3Tilde_petersenGraph_pathGraph_eight
  · obtain ⟨e⟩ := h; exact (isInG3Tilde_iff_of_iso e).mpr isInG3Tilde_heawoodGraph_pathGraph_eight
  · obtain ⟨e⟩ := h
    exact (isInG3Tilde_iff_of_iso e).mpr isInG3Tilde_heawoodContracted_pathGraph_eight

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\})$ contains only finitely many graphs up to
isomorphism. -/
theorem isG3TildeFinite_pathGraph_eight : IsG3TildeFinite (pathGraph 8) := by
  rw [isG3TildeFinite_iff_exists_fin_bound]
  refine ⟨14, fun n G hG ↦ ?_⟩
  rcases (thm_P8_free_of_isInG3Tilde hG).1 with h | h | h
  · obtain ⟨e⟩ := h; rw [← Fintype.card_fin n, Fintype.card_congr e.toEquiv]; decide
  · obtain ⟨e⟩ := h; rw [← Fintype.card_fin n, Fintype.card_congr e.toEquiv]; decide
  · obtain ⟨e⟩ := h; rw [← Fintype.card_fin n, Fintype.card_congr e.toEquiv]
    exact (Fintype.card_le_of_surjective _ Quotient.mk_surjective).trans (by decide)

private lemma colorable_three_of_card_eq.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → IsC3C4Free G → ¬ (pathGraph 8 ⊴ G) → G.Colorable 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hc34 hfree
    classical
    by_cases hemp : IsEmpty V
    · exact ⟨Coloring.mk isEmptyElim (fun {v} ↦ isEmptyElim v)⟩
    have hneV : Nonempty V := not_isEmpty_iff.mp hemp
    have hind_emb : ∀ (S : Set V), (G.induce S) ↪g G := fun S ↦
      { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
    have hcard_sub_lt : ∀ (S : Set V) {y : V}, y ∉ S → Fintype.card S < n := by
      intro S y hy
      rw [← hcard, ← Finset.card_univ, ← Finset.card_univ]
      have hmap : ((Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩).card =
          (Finset.univ : Finset S).card := Finset.card_map _
      rw [← hmap]
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩)
      have hy_mem : y ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ :=
        heq ▸ Finset.mem_univ y
      rcases Finset.mem_map.mp hy_mem with ⟨⟨z, hz⟩, _, rfl⟩
      exact hy hz
    have hind_col : ∀ (S : Set V) {y : V}, y ∉ S → (G.induce S).Colorable 3 :=
      fun S {_} hy ↦ ih (Fintype.card S) (hcard_sub_lt S hy) rfl
        (isC3C4Free_of_isIndContained ⟨hind_emb S⟩ hc34)
        (fun hP ↦ hfree (hP.trans ⟨hind_emb S⟩))
    by_cases hconn : G.Connected
    · by_cases hlow : ∃ v : V, G.degree v ≤ 2
      · obtain ⟨v, hv_deg⟩ := hlow
        let S : Set V := {x : V | x ≠ v}
        obtain ⟨c₀⟩ := hind_col S (y := v) (fun hvv ↦ hvv rfl)
        let nbrSub : Finset S := Finset.univ.filter (fun u : S ↦ G.Adj v u.1)
        have hnbr_card : nbrSub.card ≤ 2 := by
          have hsub : nbrSub.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ G.neighborFinset v := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
            rw [mem_neighborFinset]
            exact (Finset.mem_filter.mp hu).2
          calc nbrSub.card
            _ = (nbrSub.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
            _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
            _ = G.degree v := G.card_neighborFinset_eq_degree v
            _ ≤ 2 := hv_deg
        let used : Finset (Fin 3) := nbrSub.image c₀
        have hex_col : ∃ col₀ : Fin 3, col₀ ∉ used := by
          by_contra hall
          push Not at hall
          have heq : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          have h3 : used.card = 3 := by rw [heq]; decide
          have hle : used.card ≤ nbrSub.card := Finset.card_image_le
          omega
        obtain ⟨col₀, hcol₀⟩ := hex_col
        refine ⟨Coloring.mk (fun x ↦ if hx : x = v then col₀ else c₀ ⟨x, hx⟩) ?_⟩
        intro x y hxy
        by_cases hx : x = v
        · subst hx
          have hy : y ≠ x := hxy.ne.symm
          simp only [↓reduceDIte, hy]
          intro heq
          exact hcol₀ (heq ▸ Finset.mem_image.mpr
            ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
        · by_cases hy : y = v
          · subst hy
            simp only [hx, ↓reduceDIte]
            intro heq
            exact hcol₀ (heq.symm ▸ Finset.mem_image.mpr
              ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, rfl⟩)
          · simp only [hx, hy, ↓reduceDIte]
            exact c₀.valid hxy
      · push Not at hlow
        have hdeg : 3 ≤ G.minDegree :=
          le_minDegree_iff.mpr fun v ↦ Nat.succ_le_of_lt (hlow v)
        rcases (thm_P8_free hconn hc34 hfree hdeg).1 with h | h | h
        · obtain ⟨e⟩ := h; exact colorable_three_petersenGraph.of_hom e.toHom
        · obtain ⟨e⟩ := h; exact colorable_three_heawoodGraph.of_hom e.toHom
        · obtain ⟨e⟩ := h; exact colorable_three_heawoodContracted.of_hom e.toHom
    · have hnot_pre : ¬ G.Preconnected := fun hp ↦ hconn (G.connected_iff.mpr ⟨hp, hneV⟩)
      have hex_unreach : ∃ u w : V, ¬ G.Reachable u w := by
        by_contra hall
        push Not at hall
        exact hnot_pre hall
      obtain ⟨u, w, hunreach⟩ := hex_unreach
      let S : Set V := {x : V | G.Reachable u x}
      let T : Set V := Sᶜ
      obtain ⟨cS⟩ := hind_col S (y := w) hunreach
      obtain ⟨cT⟩ := hind_col T (y := u) (fun huT ↦ huT (Reachable.refl u))
      refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ S then cS ⟨x, hx⟩ else cT ⟨x, hx⟩) ?_⟩
      intro x y hxy
      by_cases hx : x ∈ S
      · have hy : y ∈ S := hx.trans hxy.reachable
        simp only [hx, hy, ↓reduceDIte]
        exact cS.valid hxy
      · have hy : y ∉ S := fun hyS ↦ hx (hyS.trans hxy.symm.reachable)
        simp only [hx, hy, ↓reduceDIte]
        exact cT.valid hxy

/-- Every finite $\{C_3, C_4, P_8\}$-free simple graph is $3$-colorable. -/
theorem colorable_three_of_isC3C4Free_of_not_pathGraph_eight {V : Type*} [Finite V]
    {G : SimpleGraph V} (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G)) :
    G.Colorable 3 := by
  let _ : Fintype V := Fintype.ofFinite V
  exact colorable_three_of_card_eq (Fintype.card V) rfl hc34 hfree

/-- Every finite $\{C_3, C_4, P_8\}$-free simple graph has chromatic number at most `3`. -/
theorem chromaticNumber_le_three_of_isC3C4Free_of_not_pathGraph_eight {V : Type*} [Finite V]
    {G : SimpleGraph V} (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G)) :
    G.chromaticNumber ≤ 3 :=
  (colorable_three_of_isC3C4Free_of_not_pathGraph_eight hc34 hfree).chromaticNumber_le

end ClassificationAndColoring

end Papers.arxiv_2404_10996
