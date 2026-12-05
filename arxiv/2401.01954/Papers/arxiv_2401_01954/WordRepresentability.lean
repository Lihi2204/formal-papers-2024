module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2401_01954.WordsUniformity

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find

/-!
# Representation Number, Complete Graphs, and Bipartite Graphs

This module defines the representation number $\mathcal{R}(G)$ (`repNumber G`) of a finite simple
graph, establishes its threshold and hereditary monotonicity properties, proves
$\mathcal{R}(K_n) = 1$, and proves that every finite bipartite graph is word-representable,
following Section 2 and the applications of Section 3 of Tithi Dwary and K. V. Krishna,
*Word-Representability of Graphs with respect to Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.repNumber`: the representation number $\mathcal{R}(G)$.
- `Papers.arxiv_2401_01954.repNumber_pos`,
  `Papers.arxiv_2401_01954.isKWordRepresentable_repNumber`,
  `Papers.arxiv_2401_01954.repNumber_le_iff`,
  `Papers.arxiv_2401_01954.repNumber_le_of_embedding`,
  `Papers.arxiv_2401_01954.repNumber_congr`: characterization and monotonicity of
  $\mathcal{R}(G)$.
- `Papers.arxiv_2401_01954.repNumber_top`: $\mathcal{R}(K_n) = 1$.
- `Papers.arxiv_2401_01954.IsBipartite.isWordRepresentable`: every finite bipartite graph is
  word-representable.

## Source correspondence

- Section 2 (`paper.tex`, lines 85–88): `repNumber`,
  `repNumber_le_of_embedding`, `repNumber_top`.
- Section 3 (`paper.tex`, line 159):
  `IsBipartite.isWordRepresentable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section RepresentationNumber

variable {V : Type*}

/-- The *representation number* $\mathcal{R}(G)$ of a simple graph $G$: the smallest
positive integer $k$ such that $G$ is $k$-word-representable (or $0$ if $G$ is not
word-representable). -/
noncomputable def repNumber (G : SimpleGraph V) : ℕ := by
  classical exact if h : ∃ k, IsKWordRepresentable G k then Nat.find h else 0

theorem repNumber_pos [Finite V] {G : SimpleGraph V} (hG : IsWordRepresentable G) :
    1 ≤ repNumber G := by
  classical
  have hex : ∃ k, IsKWordRepresentable G k := hG.exists_isKWordRepresentable
  have hrep_eq : repNumber G = Nat.find hex := by unfold repNumber; split_ifs; rfl
  rw [hrep_eq]
  exact (Nat.find_spec hex).1

theorem isKWordRepresentable_repNumber [Finite V] {G : SimpleGraph V} (hG : IsWordRepresentable G) :
    IsKWordRepresentable G (repNumber G) := by
  classical
  have hex : ∃ k, IsKWordRepresentable G k := hG.exists_isKWordRepresentable
  have hrep_eq : repNumber G = Nat.find hex := by unfold repNumber; split_ifs; rfl
  rw [hrep_eq]
  exact Nat.find_spec hex

theorem IsKWordRepresentable.repNumber_le {G : SimpleGraph V} {k : ℕ}
    (hk : IsKWordRepresentable G k) : repNumber G ≤ k := by
  classical
  have hex : ∃ m, IsKWordRepresentable G m := ⟨k, hk⟩
  have hrep_eq : repNumber G = Nat.find hex := by unfold repNumber; split_ifs; rfl
  rw [hrep_eq]
  exact Nat.find_min' hex hk

theorem repNumber_le_iff [Finite V] {G : SimpleGraph V} (hG : IsWordRepresentable G) {k : ℕ} :
    repNumber G ≤ k ↔ IsKWordRepresentable G k :=
  ⟨fun hle ↦ (isKWordRepresentable_repNumber hG).of_le hle, IsKWordRepresentable.repNumber_le⟩

theorem repNumber_le_of_embedding {W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (hH : IsWordRepresentable H) :
    repNumber G ≤ repNumber H :=
  ((isKWordRepresentable_repNumber hH).of_embedding f).repNumber_le

theorem repNumber_congr [Finite V] {W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    repNumber G = repNumber H := by
  by_cases hH : IsWordRepresentable H
  · have hG : IsWordRepresentable G := hH.of_embedding e.toEmbedding
    exact le_antisymm (repNumber_le_of_embedding e.toEmbedding hH)
      (repNumber_le_of_embedding e.symm.toEmbedding hG)
  · have hG : ¬ IsWordRepresentable G := fun hG ↦ hH (hG.of_embedding e.symm.toEmbedding)
    classical
    have hnG : ¬ ∃ k, IsKWordRepresentable G k := fun ⟨_, hk⟩ ↦ hG hk.isWordRepresentable
    have hnH : ¬ ∃ k, IsKWordRepresentable H k := fun ⟨_, hk⟩ ↦ hH hk.isWordRepresentable
    have h1 : repNumber G = 0 := by unfold repNumber; split_ifs; rfl
    have h2 : repNumber H = 0 := by unfold repNumber; split_ifs; rfl
    rw [h1, h2]

/-- The complete graph $K_n$ (`⊤ : SimpleGraph V`) has representation number
$\mathcal{R}(K_n) = 1$. -/
theorem repNumber_top [Finite V] : repNumber (⊤ : SimpleGraph V) = 1 := by
  classical
  cases nonempty_fintype V
  let w : List V := Finset.univ.toList
  have hunif : IsKUniform w 1 := by
    rw [isKUniform_iff]
    intro v
    exact List.count_eq_one_of_mem
      (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ v))
  have hrep : IsWordRepresentedBy (⊤ : SimpleGraph V) w := by
    refine ⟨fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v), fun a b hab ↦ ?_⟩
    simp only [top_adj, hab, ne_eq, not_false_eq_true, true_iff]
    refine ⟨hab, Finset.mem_toList.mpr (Finset.mem_univ a),
      Finset.mem_toList.mpr (Finset.mem_univ b), ?_⟩
    have hnodup : (subword w {a, b}).Nodup :=
      (Finset.nodup_toList _).sublist (subword_sublist w {a, b})
    exact hnodup.isChain
  have h1 : IsKWordRepresentable (⊤ : SimpleGraph V) 1 := ⟨le_rfl, w, hunif, hrep⟩
  exact le_antisymm h1.repNumber_le (repNumber_pos h1.isWordRepresentable)

private lemma subword_pair_of_nodup_mem {l : List V} (hnodup : l.Nodup) {a b : V} (hab : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) :
    subword l {a, b} = [a, b] ∨ subword l {a, b} = [b, a] := by
  have hnd : (subword l {a, b}).Nodup := hnodup.sublist (subword_sublist l {a, b})
  have ha_in : a ∈ subword l {a, b} := mem_subword_iff.mpr ⟨ha, by simp⟩
  have hb_in : b ∈ subword l {a, b} := mem_subword_iff.mpr ⟨hb, by simp⟩
  have hmem : ∀ z ∈ subword l {a, b}, z = a ∨ z = b := fun z hz ↦ (mem_subword_iff.mp hz).2
  cases hl : subword l {a, b} with
  | nil => simp [hl] at ha_in
  | cons x xs =>
    rw [hl] at ha_in hb_in hnd hmem
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha_in hb_in
      exact absurd (ha_in.trans hb_in.symm) hab
    | cons y ys =>
      cases ys with
      | nil =>
        have hxy : x ≠ y := by
          rintro rfl
          exact (List.nodup_cons.mp hnd).1 (by simp)
        rcases hmem x (by simp) with rfl | rfl <;> rcases hmem y (by simp) with rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hxy
      | cons z zs =>
        exfalso
        rw [List.nodup_cons, List.nodup_cons] at hnd
        have hxyz : ∀ u ∈ [x, y, z], u = a ∨ u = b := by
          intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with hu1 | hu2 | hu3
          · rw [hu1]; exact hmem x (by simp)
          · rw [hu2]; exact hmem y (by simp)
          · rw [hu3]; exact hmem z (by simp)
        rcases hxyz x (by simp) with rfl | rfl <;>
          rcases hxyz y (by simp) with rfl | rfl <;>
          rcases hxyz z (by simp) with rfl | rfl <;>
          simp_all

/-- Every finite bipartite graph is word-representable. -/
theorem IsBipartite.isWordRepresentable [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    IsWordRepresentable G := by
  classical
  cases nonempty_fintype V
  obtain ⟨c⟩ := hG
  let s : Set V := {v | c v = 0}
  let t : Set V := {v | c v = 1}
  have hst_disj : Disjoint s t := Set.disjoint_left.mpr fun v h0 h1 ↦ by
    change c v = 0 at h0
    change c v = 1 at h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hst_cov : ∀ v : V, v ∈ s ∨ v ∈ t := fun v ↦ by
    change c v = 0 ∨ c v = 1
    generalize c v = cv
    fin_cases cv <;> simp
  have hadj_st : ∀ a b : V, G.Adj a b → (a ∈ s ∧ b ∈ t) ∨ (a ∈ t ∧ b ∈ s) := by
    intro a b hab
    have hne := c.valid hab
    change (c a = 0 ∧ c b = 1) ∨ (c a = 1 ∧ c b = 0)
    generalize c a = ca at hne ⊢
    generalize c b = cb at hne ⊢
    fin_cases ca <;> fin_cases cb <;> simp_all
  let ls : List V := (Finset.univ.filter (· ∈ s)).toList
  let lt : List V := (Finset.univ.filter (· ∈ t)).toList
  have hls_mem : ∀ v : V, v ∈ ls ↔ v ∈ s := by simp [ls]
  have hlt_mem : ∀ v : V, v ∈ lt ↔ v ∈ t := by simp [lt]
  have hls_nodup : ls.Nodup := Finset.nodup_toList _
  have hlt_nodup : lt.Nodup := Finset.nodup_toList _
  let P0 : List V := lt ++ ls
  let Prev : List V := lt.reverse ++ ls
  let Pu (u : V) : List V :=
    lt.filter (fun v ↦ decide (G.Adj u v)) ++ [u] ++
      lt.filter (fun v ↦ decide (¬ G.Adj u v)) ++ ls.filter (fun u' ↦ decide (u' ≠ u))
  let w : List V := P0 ++ Prev ++ (ls.map Pu).flatten
  have hmem_P0 : ∀ z : V, z ∈ P0 := fun z ↦ by
    rcases hst_cov z with hzs | hzt
    · exact List.mem_append.mpr (Or.inr ((hls_mem z).mpr hzs))
    · exact List.mem_append.mpr (Or.inl ((hlt_mem z).mpr hzt))
  have hPu_nodup : ∀ u ∈ s, (Pu u).Nodup := by
    intro u hus
    dsimp only [Pu]
    rw [List.append_assoc, List.append_assoc, List.nodup_append]
    refine ⟨hlt_nodup.filter _, ?_, fun x hx y hy heq ↦ ?_⟩
    · rw [List.singleton_append, List.nodup_cons]
      refine ⟨fun hu_mem ↦ ?_, List.nodup_append.mpr ⟨hlt_nodup.filter _, hls_nodup.filter _,
        fun x hx y hy heq ↦ ?_⟩⟩
      · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hu_mem
        rcases hu_mem with ⟨hu_lt, _⟩ | ⟨_, hne⟩
        · exact Set.disjoint_left.mp hst_disj hus ((hlt_mem u).mp hu_lt)
        · exact hne rfl
      · subst heq
        simp only [List.mem_filter] at hx hy
        exact Set.disjoint_left.mp hst_disj ((hls_mem x).mp hy.1) ((hlt_mem x).mp hx.1)
    · subst heq
      simp only [List.singleton_append, List.mem_filter, List.mem_cons, List.mem_append,
        decide_eq_true_eq] at hx hy
      rcases hy with rfl | ⟨_, hnot⟩ | ⟨hxs, _⟩
      · exact G.loopless.irrefl x hx.2
      · exact hnot hx.2
      · exact Set.disjoint_left.mp hst_disj ((hls_mem x).mp hxs) ((hlt_mem x).mp hx.1)
  have hPu_mem_all : ∀ u z : V, z ∈ Pu u := by
    intro u z
    dsimp only [Pu]
    rcases hst_cov z with hzs | hzt
    · by_cases hzu : z = u
      · subst hzu; simp
      · simp [hzu, (hls_mem z).mpr hzs]
    · by_cases hadj : G.Adj u z <;> simp [hadj, (hlt_mem z).mpr hzt]
  have hsub_lt_single : ∀ {u v : V}, u ∈ s → v ∈ t → subword lt {u, v} = [v] := by
    intro u v hus hvt
    have hnd : (subword lt {u, v}).Nodup := hlt_nodup.sublist (subword_sublist _ _)
    have hv_in : v ∈ subword lt {u, v} := mem_subword_iff.mpr ⟨(hlt_mem v).mpr hvt, by simp⟩
    have hu_not : u ∉ subword lt {u, v} := fun h ↦
      Set.disjoint_left.mp hst_disj hus ((hlt_mem u).mp (mem_subword_iff.mp h).1)
    cases hl : subword lt {u, v} with
    | nil => simp [hl] at hv_in
    | cons x xs =>
      have hx_sub : x ∈ subword lt {u, v} := by rw [hl]; simp
      rw [hl] at hv_in hu_not hnd
      have hx_eq : x = v := by
        rcases (mem_subword_iff.mp hx_sub).2 with rfl | rfl
        · exact absurd (by simp) hu_not
        · rfl
      rw [hx_eq] at hnd
      cases xs with
      | nil => simp [hx_eq]
      | cons y ys =>
        exfalso
        have hy_sub : y ∈ subword lt {u, v} := by rw [hl]; simp
        have hy_eq : y = v := by
          rcases (mem_subword_iff.mp hy_sub).2 with rfl | rfl
          · exact absurd (by simp) hu_not
          · rfl
        rw [hy_eq] at hnd
        exact (List.nodup_cons.mp hnd).1 (by simp)
  have hsub_ls_single : ∀ {u v : V}, u ∈ s → v ∈ t → subword ls {u, v} = [u] := by
    intro u v hus hvt
    have hnd : (subword ls {u, v}).Nodup := hls_nodup.sublist (subword_sublist _ _)
    have hu_in : u ∈ subword ls {u, v} := mem_subword_iff.mpr ⟨(hls_mem u).mpr hus, by simp⟩
    have hv_not : v ∉ subword ls {u, v} := fun h ↦
      Set.disjoint_left.mp hst_disj ((hls_mem v).mp (mem_subword_iff.mp h).1) hvt
    cases hl : subword ls {u, v} with
    | nil => simp [hl] at hu_in
    | cons x xs =>
      have hx_sub : x ∈ subword ls {u, v} := by rw [hl]; simp
      rw [hl] at hu_in hv_not hnd
      have hx_eq : x = u := by
        rcases (mem_subword_iff.mp hx_sub).2 with rfl | rfl
        · rfl
        · exact absurd (by simp) hv_not
      rw [hx_eq] at hnd
      cases xs with
      | nil => simp [hx_eq]
      | cons y ys =>
        exfalso
        have hy_sub : y ∈ subword ls {u, v} := by rw [hl]; simp
        have hy_eq : y = u := by
          rcases (mem_subword_iff.mp hy_sub).2 with rfl | rfl
          · rfl
          · exact absurd (by simp) hv_not
        rw [hy_eq] at hnd
        exact (List.nodup_cons.mp hnd).1 (by simp)
  have hP0_vt : ∀ {u v : V}, u ∈ s → v ∈ t → subword P0 {u, v} = [v, u] := by
    intro u v hus hvt
    simp [P0, hsub_lt_single hus hvt, hsub_ls_single hus hvt]
  have hPrev_vt : ∀ {u v : V}, u ∈ s → v ∈ t → subword Prev {u, v} = [v, u] := by
    intro u v hus hvt
    have hrev : subword lt.reverse {u, v} = (subword lt {u, v}).reverse := by
      simp [subword_def, List.filter_reverse]
    simp [Prev, hrev, hsub_lt_single hus hvt, hsub_ls_single hus hvt]
  have hPu_adj : ∀ {u v : V}, u ∈ s → v ∈ t → G.Adj u v → subword (Pu u) {u, v} = [v, u] := by
    intro u v hus hvt hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    rcases subword_pair_of_nodup_mem (hPu_nodup u hus) huv
        (hPu_mem_all u u) (hPu_mem_all u v) with h | h
    · exfalso
      have hv_lt : v ∈ lt.filter (fun z ↦ decide (G.Adj u z)) := by
        simp [(hlt_mem v).mpr hvt, hadj]
      have hsub_v : subword (lt.filter (fun z ↦ decide (G.Adj u z))) {u, v} = [v] := by
        have hnd := (hlt_nodup.filter (fun z ↦ decide (G.Adj u z))).sublist
          (subword_sublist _ ({u, v} : Set V))
        have hv_in : v ∈ subword (lt.filter (fun z ↦ decide (G.Adj u z))) {u, v} :=
          mem_subword_iff.mpr ⟨hv_lt, by simp⟩
        have hu_not : u ∉ subword (lt.filter (fun z ↦ decide (G.Adj u z))) {u, v} := fun hm ↦
          Set.disjoint_left.mp hst_disj hus
            ((hlt_mem u).mp (List.mem_filter.mp (mem_subword_iff.mp hm).1).1)
        cases hl : subword (lt.filter (fun z ↦ decide (G.Adj u z))) {u, v} with
        | nil => simp [hl] at hv_in
        | cons x xs =>
          have hx_sub : x ∈ subword (lt.filter (fun z ↦ decide (G.Adj u z))) {u, v} := by
            rw [hl]; simp
          rw [hl] at hv_in hu_not hnd
          have hx_eq : x = v := by
            rcases (mem_subword_iff.mp hx_sub).2 with rfl | rfl
            · exact absurd (by simp) hu_not
            · rfl
          rw [hx_eq] at hnd
          cases xs with
          | nil => simp [hx_eq]
          | cons y ys =>
            exfalso
            have hy_sub : y ∈ subword (lt.filter (fun z ↦ decide (G.Adj u z))) {u, v} := by
              rw [hl]; simp
            have hy_eq : y = v := by
              rcases (mem_subword_iff.mp hy_sub).2 with rfl | rfl
              · exact absurd (by simp) hu_not
              · rfl
            rw [hy_eq] at hnd
            exact (List.nodup_cons.mp hnd).1 (by simp)
      have hpre : subword (lt.filter (fun z ↦ decide (G.Adj u z)) ++ [u]) {u, v} <+:
          subword (Pu u) {u, v} := by
        dsimp only [Pu]
        rw [subword_append, subword_append, subword_append]
        exact ⟨subword (lt.filter (fun z ↦ decide (¬ G.Adj u z))) {u, v} ++
          subword (ls.filter (fun u' ↦ decide (u' ≠ u))) {u, v}, by simp [List.append_assoc]⟩
      rw [subword_append, hsub_v, subword_cons_of_mem _ (by simp), subword_nil, h] at hpre
      simp only [List.singleton_append, List.cons_prefix_cons] at hpre
      exact huv hpre.1.symm
    · exact h
  have hPu_other : ∀ {u u' v : V}, u ∈ s → u' ∈ s → u' ≠ u → v ∈ t →
      subword (Pu u') {u, v} = [v, u] := by
    intro u u' v hus hu's hne hvt
    have huv : u ≠ v := fun heq ↦ Set.disjoint_left.mp hst_disj hus (heq ▸ hvt)
    rcases subword_pair_of_nodup_mem (hPu_nodup u' hu's) huv
        (hPu_mem_all u' u) (hPu_mem_all u' v) with h | h
    · exfalso
      have hu_ls : u ∈ ls.filter (fun z ↦ decide (z ≠ u')) := by
        simp [(hls_mem u).mpr hus, hne.symm]
      have hsuf : subword (ls.filter (fun z ↦ decide (z ≠ u'))) {u, v} <:+
          subword (Pu u') {u, v} := by
        dsimp only [Pu]
        rw [subword_append]
        exact List.suffix_append _ _
      rw [h] at hsuf
      have hu_in : u ∈ subword (ls.filter (fun z ↦ decide (z ≠ u'))) {u, v} :=
        mem_subword_iff.mpr ⟨hu_ls, by simp⟩
      cases hl : subword (ls.filter (fun z ↦ decide (z ≠ u'))) {u, v} with
      | nil =>
        rw [hl] at hu_in
        simp at hu_in
      | cons x xs =>
        rw [hl] at hsuf hu_in
        cases xs with
        | nil =>
          simp only [List.mem_singleton] at hu_in
          subst hu_in
          obtain ⟨t', ht'⟩ := hsuf
          cases t' with
          | nil => simp at ht'
          | cons a' t'' =>
            cases t'' with
            | nil =>
              simp only [List.singleton_append, List.cons.injEq, and_true] at ht'
              exact huv ht'.2
            | cons _ _ => simp at ht'
        | cons y ys =>
          obtain ⟨t', ht'⟩ := hsuf
          cases t' with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at ht'
            have hv_sub : v ∈ subword (ls.filter (fun z ↦ decide (z ≠ u'))) {u, v} := by
              rw [hl, ht'.1, ht'.2.1]
              simp
            have hv_in := (mem_subword_iff.mp hv_sub).1
            simp only [List.mem_filter, hls_mem] at hv_in
            exact Set.disjoint_left.mp hst_disj hv_in.1 hvt
          | cons _ _ =>
            have hlen := congrArg List.length ht'
            simp at hlen
            omega
    · exact h
  have hPu_nonadj : ∀ {u v : V}, u ∈ s → v ∈ t → ¬ G.Adj u v →
      subword (Pu u) {u, v} = [u, v] := by
    intro u v hus hvt hnotadj
    have huv : u ≠ v := fun heq ↦ Set.disjoint_left.mp hst_disj hus (heq ▸ hvt)
    rcases subword_pair_of_nodup_mem (hPu_nodup u hus) huv
        (hPu_mem_all u u) (hPu_mem_all u v) with h | h
    · exact h
    · exfalso
      have hsub_u : subword (lt.filter (fun z ↦ decide (G.Adj u z)) ++ [u]) {u, v} = [u] := by
        rw [subword_append, subword_cons_of_mem _ (by simp), subword_nil]
        have hemp : subword (lt.filter (fun z ↦ decide (G.Adj u z))) {u, v} = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro z hz
          simp only [mem_subword_iff, List.mem_filter, decide_eq_true_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz.2 with h1 | h2
          · subst h1
            exact Set.disjoint_left.mp hst_disj hus ((hlt_mem z).mp hz.1.1)
          · subst h2
            exact hnotadj hz.1.2
        simp [hemp]
      have hpre : subword (lt.filter (fun z ↦ decide (G.Adj u z)) ++ [u]) {u, v} <+:
          subword (Pu u) {u, v} := by
        dsimp only [Pu]
        rw [subword_append, subword_append, subword_append]
        exact ⟨subword (lt.filter (fun z ↦ decide (¬ G.Adj u z))) {u, v} ++
          subword (ls.filter (fun u' ↦ decide (u' ≠ u))) {u, v}, by simp [List.append_assoc]⟩
      rw [hsub_u, h] at hpre
      simp only [List.cons_prefix_cons] at hpre
      exact huv hpre.1
  refine ⟨w, fun z ↦ List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hmem_P0 z)))), ?_⟩
  intro a b hab
  refine ⟨fun hadj ↦ ?_, fun halt ↦ ?_⟩
  · suffices hdir : ∀ {u v : V}, u ∈ s → v ∈ t → G.Adj u v → Alternates w u v by
      rcases hadj_st a b hadj with ⟨has, hbt⟩ | ⟨hat, hbs⟩
      · exact hdir has hbt hadj
      · exact (hdir hbs hat hadj.symm).symm
    intro u v hus hvt hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    have hmap_sub : ∀ L : List V, (∀ z ∈ L, z ∈ s) →
        subword ((L.map Pu).flatten) {u, v} = altPairList v u L.length := by
      intro L hLs
      induction L with
      | nil => simp
      | cons u' L' ih =>
        simp only [List.map_cons, List.flatten_cons, subword_append, List.length_cons,
          ih (fun z hz ↦ hLs z (by simp [hz]))]
        by_cases hu' : u' = u
        · subst hu'
          rw [hPu_adj hus hvt hadj]
          rfl
        · rw [hPu_other hus (hLs u' (by simp)) hu' hvt]
          rfl
    have hsub_w : subword w {v, u} = altPairList v u (2 + ls.length) := by
      rw [Set.pair_comm]
      dsimp only [w]
      rw [subword_append, subword_append, hP0_vt hus hvt, hPrev_vt hus hvt,
        hmap_sub ls (fun z hz ↦ (hls_mem z).mp hz)]
      have h2 : 2 + ls.length = (ls.length + 1) + 1 := by omega
      rw [h2]
      rfl
    exact (alternates_of_subword_eq_altPairList huv.symm (by omega : 0 < 2 + ls.length) hsub_w).symm
  · have hpair_infix : ∀ {u v : V}, u ∈ s → v ∈ t → ¬ G.Adj u v →
        [u, u] <:+: subword w {u, v} := by
      intro u v hus hvt hnotadj
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((hls_mem u).mpr hus)
      have hnd_l₁ : ∀ z ∈ l₁, z ∈ s ∧ z ≠ u := by
        intro z hz
        refine ⟨(hls_mem z).mp (by rw [hl]; simp [hz]), ?_⟩
        have hnd := hls_nodup
        rw [hl, List.nodup_append] at hnd
        exact fun hzu ↦ hnd.2.2 z hz u (by simp) hzu
      let rec hpref_ba : ∀ (L : List V), (∀ z ∈ L, z ∈ s ∧ z ≠ u) →
          ∃ p : List V, [v, u] ++ subword (L.map Pu).flatten {u, v} = p ++ [v, u]
        | [], _ => ⟨[], rfl⟩
        | z :: zs, hL => by
          obtain ⟨hzs, hzu⟩ := hL z (by simp)
          obtain ⟨p, hp⟩ := hpref_ba zs (fun w hw ↦ hL w (by simp [hw]))
          refine ⟨[v, u] ++ p, ?_⟩
          simp only [List.map_cons, List.flatten_cons, subword_append,
            hPu_other hus hzs hzu hvt, List.append_assoc] at hp ⊢
          rw [hp]
      obtain ⟨p, hp⟩ := hpref_ba l₁ hnd_l₁
      refine ⟨[v, u] ++ p ++ [v], [v] ++ subword (l₂.map Pu).flatten {u, v}, ?_⟩
      dsimp only [w]
      rw [subword_append, subword_append, hP0_vt hus hvt, hPrev_vt hus hvt, hl,
        List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        subword_append, subword_append, hPu_nonadj hus hvt hnotadj]
      have hreassoc : ([v, u] ++ [v, u]) ++
          (subword (l₁.map Pu).flatten {u, v} ++ ([u, v] ++ subword (l₂.map Pu).flatten {u, v})) =
          [v, u] ++ ([v, u] ++ subword (l₁.map Pu).flatten {u, v}) ++
            ([u, v] ++ subword (l₂.map Pu).flatten {u, v}) := rfl
      rw [hreassoc, hp]
      simp [List.append_assoc]
    by_contra hnotadj
    rcases hst_cov a with has | hat <;> rcases hst_cov b with hbs | hbt
    · have hemp_lt : subword lt {a, b} = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro z hz
        simp only [mem_subword_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz.2 with h1 | h2
        · subst h1
          exact Set.disjoint_left.mp hst_disj has ((hlt_mem z).mp hz.1)
        · subst h2
          exact Set.disjoint_left.mp hst_disj hbs ((hlt_mem z).mp hz.1)
      have hemp_lt_rev : subword lt.reverse {a, b} = [] := by
        simp only [subword_def, List.filter_reverse, List.reverse_eq_nil_iff]
        simpa [subword_def] using hemp_lt
      have hs_infix : ∀ {x y : V}, x ∈ s → y ∈ s → x ≠ y →
          subword ls {x, y} = [x, y] → [y, y] <:+: subword w {x, y} := by
        intro x y hxs hys hxy hxy_sub
        have hemp_lt' : subword lt {x, y} = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro z hz
          simp only [mem_subword_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz.2 with rfl | rfl
          · exact Set.disjoint_left.mp hst_disj hxs ((hlt_mem z).mp hz.1)
          · exact Set.disjoint_left.mp hst_disj hys ((hlt_mem z).mp hz.1)
        have hemp_lt_rev' : subword lt.reverse {x, y} = [] := by
          simp only [subword_def, List.filter_reverse, List.reverse_eq_nil_iff]
          simpa [subword_def] using hemp_lt'
        obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem ((hls_mem y).mpr hys)
        have hy_not_l₁ : y ∉ l₁ := by
          have hnd := hls_nodup
          rw [hl_eq, List.nodup_append] at hnd
          exact fun hy1 ↦ hnd.2.2 y hy1 y (by simp) rfl
        have hPu_l₁ : ∀ z ∈ l₁, subword (Pu z) {x, y} = [x, y] := by
          intro z hz
          have hzs : z ∈ s := (hls_mem z).mp (by rw [hl_eq]; simp [hz])
          have hzy : z ≠ y := fun h ↦ hy_not_l₁ (h ▸ hz)
          have hPuz_pair : subword (Pu z) {x, y} =
              subword ([z] ++ ls.filter (fun u' ↦ decide (u' ≠ z))) {x, y} := by
            dsimp only [Pu]
            rw [List.append_assoc, List.append_assoc, subword_append, subword_append]
            have hf1 : subword (lt.filter (fun v ↦ decide (G.Adj z v))) {x, y} = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro u hu
              have hu_lt := (List.mem_filter.mp (mem_subword_iff.mp hu).1).1
              rcases (mem_subword_iff.mp hu).2 with rfl | rfl
              · exact Set.disjoint_left.mp hst_disj hxs ((hlt_mem u).mp hu_lt)
              · exact Set.disjoint_left.mp hst_disj hys ((hlt_mem u).mp hu_lt)
            have hf2 : subword (lt.filter (fun v ↦ decide (¬ G.Adj z v))) {x, y} = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro u hu
              have hu_lt := (List.mem_filter.mp (mem_subword_iff.mp hu).1).1
              rcases (mem_subword_iff.mp hu).2 with rfl | rfl
              · exact Set.disjoint_left.mp hst_disj hxs ((hlt_mem u).mp hu_lt)
              · exact Set.disjoint_left.mp hst_disj hys ((hlt_mem u).mp hu_lt)
            rw [hf1, subword_append, hf2, List.nil_append, subword_append, List.nil_append]
          rw [hPuz_pair]
          by_cases hzx : z = x
          · subst hzx
            have hx_in : (z : V) ∈ ({z, y} : Set V) := by simp
            rw [subword_append, subword_cons_of_mem _ hx_in, subword_nil]
            have hrest : subword (ls.filter (fun u' ↦ decide (u' ≠ z))) {z, y} = [y] := by
              have hnd := (hls_nodup.filter (fun u' ↦ decide (u' ≠ z))).sublist
                (subword_sublist _ ({z, y} : Set V))
              have hy_in : y ∈ subword (ls.filter (fun u' ↦ decide (u' ≠ z))) {z, y} :=
                mem_subword_iff.mpr ⟨by simp [(hls_mem y).mpr hys, hxy.symm], by simp⟩
              have hz_not : z ∉ subword (ls.filter (fun u' ↦ decide (u' ≠ z))) {z, y} := by
                simp [mem_subword_iff]
              cases hl' : subword (ls.filter (fun u' ↦ decide (u' ≠ z))) {z, y} with
              | nil => rw [hl'] at hy_in; simp at hy_in
              | cons a' as' =>
                have ha'_sub : a' ∈ subword (ls.filter (fun u' ↦ decide (u' ≠ z))) {z, y} := by
                  rw [hl']; simp
                rw [hl'] at hy_in hz_not hnd
                have ha'_eq : a' = y := by
                  rcases (mem_subword_iff.mp ha'_sub).2 with rfl | rfl
                  · exact absurd (by simp) hz_not
                  · rfl
                rw [ha'_eq] at hnd
                cases as' with
                | nil => simp [ha'_eq]
                | cons b' bs' =>
                  exfalso
                  have hb'_sub : b' ∈ subword (ls.filter (fun u' ↦ decide (u' ≠ z))) {z, y} := by
                    rw [hl']; simp
                  have hb'_eq : b' = y := by
                    rcases (mem_subword_iff.mp hb'_sub).2 with rfl | rfl
                    · exact absurd (by simp) hz_not
                    · rfl
                  rw [hb'_eq] at hnd
                  exact (List.nodup_cons.mp hnd).1 (by simp)
            rw [hrest]; rfl
          · have hz_not : z ∉ ({x, y} : Set V) := by simp [hzx, hzy]
            rw [subword_append, subword_cons_of_notMem _ hz_not, subword_nil, List.nil_append]
            have hfilt_eq : subword (ls.filter (fun u' ↦ decide (u' ≠ z))) {x, y} =
                subword ls {x, y} := by
              induction ls with
              | nil => simp [subword_nil]
              | cons u' us' ihu =>
                by_cases hu'z : u' = z
                · subst hu'z
                  simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                    Bool.false_eq_true, ↓reduceIte, subword_cons_of_notMem _ hz_not, ihu]
                · by_cases hu'_xy : u' ∈ ({x, y} : Set V)
                  · simp only [List.filter_cons, ne_eq, hu'z, not_false_eq_true, decide_true,
                      ↓reduceIte, subword_cons_of_mem _ hu'_xy, ihu]
                  · simp only [List.filter_cons, ne_eq, hu'z, not_false_eq_true, decide_true,
                      ↓reduceIte, subword_cons_of_notMem _ hu'_xy, ihu]
            rw [hfilt_eq, hxy_sub]
        have hPub : subword (Pu y) {x, y} = [y, x] := by
          have hy_in : y ∈ ({x, y} : Set V) := by simp
          dsimp only [Pu]
          rw [List.append_assoc, List.append_assoc, subword_append, subword_append]
          have hf1 : subword (lt.filter (fun v ↦ decide (G.Adj y v))) {x, y} = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro u hu
            have hu_lt := (List.mem_filter.mp (mem_subword_iff.mp hu).1).1
            rcases (mem_subword_iff.mp hu).2 with rfl | rfl
            · exact Set.disjoint_left.mp hst_disj hxs ((hlt_mem u).mp hu_lt)
            · exact Set.disjoint_left.mp hst_disj hys ((hlt_mem u).mp hu_lt)
          have hf2 : subword (lt.filter (fun v ↦ decide (¬ G.Adj y v))) {x, y} = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro u hu
            have hu_lt := (List.mem_filter.mp (mem_subword_iff.mp hu).1).1
            rcases (mem_subword_iff.mp hu).2 with rfl | rfl
            · exact Set.disjoint_left.mp hst_disj hxs ((hlt_mem u).mp hu_lt)
            · exact Set.disjoint_left.mp hst_disj hys ((hlt_mem u).mp hu_lt)
          rw [hf1, subword_append, hf2, List.nil_append,
            subword_cons_of_mem _ hy_in, subword_nil, List.nil_append]
          have hrest : subword (ls.filter (fun u' ↦ decide (u' ≠ y))) {x, y} = [x] := by
            have hnd := (hls_nodup.filter (fun u' ↦ decide (u' ≠ y))).sublist
              (subword_sublist _ ({x, y} : Set V))
            have hx_in : x ∈ subword (ls.filter (fun u' ↦ decide (u' ≠ y))) {x, y} :=
              mem_subword_iff.mpr ⟨by simp [(hls_mem x).mpr hxs, hxy], by simp⟩
            have hy_not : y ∉ subword (ls.filter (fun u' ↦ decide (u' ≠ y))) {x, y} := by
              simp [mem_subword_iff]
            cases hl' : subword (ls.filter (fun u' ↦ decide (u' ≠ y))) {x, y} with
            | nil => rw [hl'] at hx_in; simp at hx_in
            | cons a' as' =>
              have ha'_sub : a' ∈ subword (ls.filter (fun u' ↦ decide (u' ≠ y))) {x, y} := by
                rw [hl']; simp
              rw [hl'] at hx_in hy_not hnd
              have ha'_eq : a' = x := by
                rcases (mem_subword_iff.mp ha'_sub).2 with rfl | rfl
                · rfl
                · exact absurd (by simp) hy_not
              rw [ha'_eq] at hnd
              cases as' with
              | nil => simp [ha'_eq]
              | cons b' bs' =>
                exfalso
                have hb'_sub : b' ∈ subword (ls.filter (fun u' ↦ decide (u' ≠ y))) {x, y} := by
                  rw [hl']; simp
                have hb'_eq : b' = x := by
                  rcases (mem_subword_iff.mp hb'_sub).2 with rfl | rfl
                  · rfl
                  · exact absurd (by simp) hy_not
                rw [hb'_eq] at hnd
                exact (List.nodup_cons.mp hnd).1 (by simp)
          rw [hrest]; rfl
        let rec hpref_xy : ∀ (L : List V), (∀ z ∈ L, subword (Pu z) {x, y} = [x, y]) →
            ∃ p : List V, [x, y] ++ subword (L.map Pu).flatten {x, y} = p ++ [x, y]
          | [], _ => ⟨[], rfl⟩
          | z :: zs, hL => by
            obtain ⟨p, hp⟩ := hpref_xy zs (fun u hu ↦ hL u (by simp [hu]))
            refine ⟨[x, y] ++ p, ?_⟩
            simp only [List.map_cons, List.flatten_cons, subword_append, hL z (by simp),
              List.append_assoc] at hp ⊢
            rw [hp]
        obtain ⟨p, hp⟩ := hpref_xy l₁ hPu_l₁
        refine ⟨[x, y] ++ p ++ [x], [x] ++ subword (l₂.map Pu).flatten {x, y}, ?_⟩
        dsimp only [w]
        rw [subword_append, subword_append]
        simp only [P0, Prev, subword_append, hemp_lt', hemp_lt_rev', List.nil_append, hxy_sub]
        rw [hl_eq, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          subword_append, subword_append, hPub]
        have hreassoc : ([x, y] ++ [x, y]) ++
            (subword (l₁.map Pu).flatten {x, y} ++
              ([y, x] ++ subword (l₂.map Pu).flatten {x, y})) =
            [x, y] ++ ([x, y] ++ subword (l₁.map Pu).flatten {x, y}) ++
              ([y, x] ++ subword (l₂.map Pu).flatten {x, y}) := rfl
        rw [hreassoc, hp]
        simp [List.append_assoc]
      rcases subword_pair_of_nodup_mem hls_nodup hab ((hls_mem a).mpr has) ((hls_mem b).mpr hbs)
        with hl | hl
      · exact not_alternates_of_infix_pair (hs_infix has hbs hab hl) halt
      · rw [Set.pair_comm] at hl
        exact not_alternates_of_infix_pair (hs_infix hbs has hab.symm hl) halt.symm
    · exact not_alternates_of_infix_pair (hpair_infix has hbt hnotadj) halt
    · exact not_alternates_of_infix_pair (hpair_infix hbs hat (fun h ↦ hnotadj h.symm)) halt.symm
    · have hemp_ls : subword ls {a, b} = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro z hz
        simp only [mem_subword_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz.2 with h1 | h2
        · subst h1
          exact Set.disjoint_left.mp hst_disj ((hls_mem z).mp hz.1) hat
        · subst h2
          exact Set.disjoint_left.mp hst_disj ((hls_mem z).mp hz.1) hbt
      have hrev_lt : subword lt.reverse {a, b} = (subword lt {a, b}).reverse := by
        simp [subword_def, List.filter_reverse]
      rcases subword_pair_of_nodup_mem hlt_nodup hab ((hlt_mem a).mpr hat) ((hlt_mem b).mpr hbt)
        with hl | hl
      · have hinf : [b, b] <:+: subword w {a, b} := by
          dsimp only [w]
          rw [subword_append, subword_append]
          simp only [P0, Prev, subword_append, hemp_ls, List.append_nil, hrev_lt, hl,
            List.reverse_cons, List.reverse_nil, List.nil_append]
          exact ⟨[a], [a] ++ subword (ls.map Pu).flatten {a, b}, by simp⟩
        exact not_alternates_of_infix_pair hinf halt
      · have hinf : [a, a] <:+: subword w {a, b} := by
          dsimp only [w]
          rw [subword_append, subword_append]
          simp only [P0, Prev, subword_append, hemp_ls, List.append_nil, hrev_lt, hl,
            List.reverse_cons, List.reverse_nil, List.nil_append]
          exact ⟨[b], [b] ++ subword (ls.map Pu).flatten {a, b}, by simp⟩
        exact not_alternates_of_infix_pair hinf halt

end RepresentationNumber

end Papers.arxiv_2401_01954
