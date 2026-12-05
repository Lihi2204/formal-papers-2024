module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2408_10553.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Forest Decomposition, 6-Coloring, and Star-Forest Partition (`arXiv:2408.10553`)

Formalization of Steps 1 and 2 of Algorithm 1 in Zhaoyang Chen, Guanzhong Li, and Lvzhou Li,
*Implementation of Continuous-Time Quantum Walk on Sparse Graph* (`arXiv:2408.10553`,
Section 3 and Appendix A).

## Main definitions

- `Papers.arxiv_2408_10553.IsRootedForestOrientation`: parent-map orientation of an acyclic
  graph such that every connected component has a unique root.
- `Papers.arxiv_2408_10553.coinFlipStep`: one round of the Goldberg–Plotkin–Shannon
  deterministic coin-flipping recoloring procedure on a rooted forest.
- `Papers.arxiv_2408_10553.starForestSubgraph` and `Papers.arxiv_2408_10553.starForestLeaves`:
  partition of a 6-colored rooted forest into 6 vertex-disjoint unions of stars.

## Main results

- `Papers.arxiv_2408_10553.forest_decomposition` (Lemma 3, Appendix A): any `d`-sparse finite
  simple graph decomposes into `d` edge-disjoint rooted forests.
- `Papers.arxiv_2408_10553.rooted_tree_six_coloring` (Lemma 4): any finite rooted forest
  (in particular any rooted tree) admits a valid `6`-coloring via deterministic coin-flipping.
- `Papers.arxiv_2408_10553.star_forest_decomposition` (Step 2): any `d`-sparse graph
  decomposes into `6 * d` pairwise edge-disjoint star forests whose adjacency matrices sum to
  `G.adjMatrix ℂ`.
-/

public section

namespace Papers.arxiv_2408_10553

open SimpleGraph

/-! ### Rooted forests and Lemma 3 (Forest Decomposition, Appendix A) -/

section ForestDecomposition

variable {V : Type*}

/-- A parent map `parent : V → V` is a rooted-forest orientation of `F : SimpleGraph V` if `F` is
acyclic, every edge of `F` connects a vertex to its parent (oriented parent → child), and every
connected component of `F` has a unique root (`parent r = r`). -/
structure IsRootedForestOrientation (F : SimpleGraph V) (parent : V → V) : Prop where
  /-- The underlying undirected graph `F` is acyclic (a forest). -/
  isAcyclic : F.IsAcyclic
  /-- Undirected edges are precisely parent-child pairs. -/
  adj_iff : ∀ u v : V, F.Adj u v ↔ u ≠ v ∧ (parent u = v ∨ parent v = u)
  /-- No two distinct vertices are mutual parents. -/
  no_two_cycle : ∀ u v : V, parent u = v → parent v = u → u = v
  /-- Every connected component of `F` contains a unique root. -/
  existsUnique_root : ∀ C : F.ConnectedComponent, ∃! r : V, F.connectedComponentMk r = C ∧
    parent r = r

private lemma exists_max_in_list {α : Type*} (f : α → ℕ) :
    ∀ (l : List α), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, fun y hy ↦ by simp only [List.mem_singleton] at hy; rw [hy]⟩
  | x :: a :: t, _ => by
      obtain ⟨m, hm_mem, hm_max⟩ := exists_max_in_list f (a :: t) (List.cons_ne_nil a t)
      by_cases h : f x ≤ f m
      · exact ⟨m, List.mem_cons_of_mem x hm_mem, fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact h
          · exact hm_max y hy'⟩
      · exact ⟨x, List.mem_cons_self, fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact (hm_max y hy').trans (Nat.le_of_not_le h)⟩

private lemma exists_min_in_finset {α : Type*} (f : α → ℕ) {s : Finset α} (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  classical
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image s f hs
  exact ⟨x, hx, hmin⟩

private lemma walk_internal_two_neighbors {F : SimpleGraph V} {u v : V}
    (p : F.Walk u v) (hp : p.IsPath) {w : V} (hw : w ∈ p.support)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ a b : V, a ≠ b ∧ F.Adj w a ∧ F.Adj w b ∧ a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact absurd hw hwu
  | @cons x y z hxy q ih =>
      simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact absurd rfl hwu
      · have hq : q.IsPath := hp.of_cons
        by_cases hwy : w = y
        · subst hwy
          cases q with
          | nil => exact absurd rfl hwv
          | @cons _ t _ hyt q' =>
              have hxt : x ≠ t := by
                intro h
                subst h
                have hnd : (x :: w :: x :: q'.support.tail).Nodup := by
                  simpa [Walk.support_cons] using hp.support_nodup
                rw [List.nodup_cons] at hnd
                exact hnd.1 (by simp)
              refine ⟨x, t, hxt, hxy.symm, hyt, ?_, ?_⟩
              · simp [Walk.support_cons]
              · simp [Walk.support_cons]
        · obtain ⟨a, b, hab, hwa, hwb, ha, hb⟩ := ih hq hw' hwy hwv
          exact ⟨a, b, hab, hwa, hwb,
            List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb⟩

/-- **Lemma 3 (Forest Decomposition, `arXiv:2408.10553`, Section 3 & Appendix A).**
For any `d`-sparse finite simple graph `G` (every vertex has degree at most `d`), there is a
partition of the edge set of `G` into `d` pairwise edge-disjoint acyclic subgraphs `F i`
(`i : Fin d`), together with a parent-map orientation `parent i` of each `F i` making every
connected component a rooted tree with a unique root. -/
theorem forest_decomposition [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hsparse : ∀ v : V, G.degree v ≤ d) :
    ∃ (F : Fin d → SimpleGraph V) (parent : Fin d → V → V),
      (∀ i, F i ≤ G) ∧
      (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) ∧
      (∀ i, IsRootedForestOrientation (F i) (parent i)) := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let rank : V → ℕ := fun v ↦ (eV v).val
  have hrank_inj : Function.Injective rank := fun u v h ↦ eV.injective (Fin.ext h)
  -- Each vertex `v` assigns distinct proposals in `Fin d` to its incident neighbors.
  let prop : ∀ v : V, { u : V // u ∈ G.neighborFinset v } → Fin d := fun v u ↦
    ⟨((G.neighborFinset v).equivFin u).val,
      lt_of_lt_of_le ((G.neighborFinset v).equivFin u).isLt (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hsparse v)⟩
  have hprop_inj : ∀ v : V, Function.Injective (prop v) := by
    intro v u₁ u₂ h
    have hval : (prop v u₁).val = (prop v u₂).val := congrArg Fin.val h
    exact (G.neighborFinset v).equivFin.injective (Fin.ext hval)
  -- Edge color is chosen by the higher-rank endpoint (Appendix A).
  let edgeColor : ∀ {u v : V}, G.Adj u v → Fin d := fun {u v} huv ↦
    if rank u < rank v then
      prop v ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
    else
      prop u ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hedgeColor_symm : ∀ {u v : V} (huv : G.Adj u v), edgeColor huv = edgeColor huv.symm := by
    intro u v huv
    have hne : rank u ≠ rank v := fun h ↦ huv.ne (hrank_inj h)
    unfold edgeColor
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ rank v < rank u := not_lt.mpr hlt.le
      simp [hlt, hnot]
    · have hnot : ¬ rank u < rank v := not_lt.mpr hgt.le
      simp [hgt, hnot]
  let F : Fin d → SimpleGraph V := fun i ↦
    { Adj := fun u v ↦ ∃ huv : G.Adj u v, edgeColor huv = i
      symm := ⟨fun _ _ ⟨huv, hc⟩ ↦ ⟨huv.symm, (hedgeColor_symm huv).symm.trans hc⟩⟩
      loopless := ⟨fun v ⟨hvv, _⟩ ↦ G.loopless.irrefl v hvv⟩ }
  have hF_le : ∀ i, F i ≤ G := fun i _ _ ⟨huv, _⟩ ↦ huv
  -- Key Appendix A property: a vertex `v` has at most one lower-rank neighbor in `F i`.
  have huniq_lower : ∀ (i : Fin d) (v u₁ u₂ : V),
      (F i).Adj u₁ v → (F i).Adj u₂ v → rank u₁ < rank v → rank u₂ < rank v → u₁ = u₂ := by
    intro i v u₁ u₂ ⟨h₁, hc₁⟩ ⟨h₂, hc₂⟩ hr₁ hr₂
    have hp₁ : prop v ⟨u₁, (G.mem_neighborFinset v u₁).mpr h₁.symm⟩ = i := by
      simpa [edgeColor, hr₁] using hc₁
    have hp₂ : prop v ⟨u₂, (G.mem_neighborFinset v u₂).mpr h₂.symm⟩ = i := by
      simpa [edgeColor, hr₂] using hc₂
    have heq := hprop_inj v (hp₁.trans hp₂.symm)
    exact congrArg Subtype.val heq
  -- Parent map: unique lower-rank neighbor in `F i`, or `v` itself if none exists.
  let parent : Fin d → V → V := fun i v ↦
    if h : ∃ u : V, (F i).Adj u v ∧ rank u < rank v then h.choose else v
  have hparent_lt : ∀ i v, parent i v ≠ v → (F i).Adj (parent i v) v ∧ rank (parent i v) < rank v :=
    by
      intro i v hne
      unfold parent at hne ⊢
      split_ifs at hne ⊢ with h
      · exact h.choose_spec
      · exact absurd rfl hne
  have hparent_eq_of_lt : ∀ i u v, (F i).Adj u v → rank u < rank v → parent i v = u := by
    intro i u v huv hlt
    have hex : ∃ w : V, (F i).Adj w v ∧ rank w < rank v := ⟨u, huv, hlt⟩
    have hspec := hex.choose_spec
    have hp : parent i v = hex.choose := by simp [parent, hex]
    rw [hp]
    exact huniq_lower i v hex.choose u hspec.1 huv hspec.2 hlt
  refine ⟨F, parent, hF_le, ?_, ?_, ?_⟩
  · -- Union of all `F i` equals `G`.
    ext u v
    simp only [SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, huv, _⟩; exact huv
    · intro huv; exact ⟨edgeColor huv, huv, rfl⟩
  · -- Pairwise edge-disjointness.
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, hci⟩ := hei
      obtain ⟨_, hcj⟩ := hej
      exact hij (hci.symm.trans hcj)
  · -- Each `(F i, parent i)` is a rooted forest orientation.
    intro i
    have hno_two_cycle : ∀ u v, parent i u = v → parent i v = u → u = v := by
      intro u v huv hvu
      by_contra hne
      have h1 := (hparent_lt i u (by rw [huv]; exact Ne.symm hne)).2
      have h2 := (hparent_lt i v (by rw [hvu]; exact hne)).2
      rw [huv] at h1
      rw [hvu] at h2
      omega
    have hadj_iff : ∀ u v, (F i).Adj u v ↔ u ≠ v ∧ (parent i u = v ∨ parent i v = u) := by
      intro u v
      constructor
      · intro huv
        refine ⟨huv.ne, ?_⟩
        rcases lt_or_gt_of_ne (fun h ↦ huv.ne (hrank_inj h)) with hlt | hgt
        · exact Or.inr (hparent_eq_of_lt i u v huv hlt)
        · exact Or.inl (hparent_eq_of_lt i v u huv.symm hgt)
      · rintro ⟨hne, h | h⟩
        · have h1 := hparent_lt i u (by rw [h]; exact hne.symm)
          rw [h] at h1
          exact h1.1.symm
        · have h1 := hparent_lt i v (by rw [h]; exact hne)
          rw [h] at h1
          exact h1.1
    have hacyc : (F i).IsAcyclic := by
      intro v p hp
      obtain ⟨m, hm_mem, hm_max⟩ :=
        exists_max_in_list rank p.support (Walk.support_ne_nil p)
      let q := p.rotate m hm_mem
      have hq_cyc : q.IsCycle := hp.rotate hm_mem
      have hq_not_nil : ¬ q.Nil := hq_cyc.not_nil
      have hq_supp_sub : ∀ x ∈ q.support, x ∈ p.support := by
        intro x hx
        exact (Walk.mem_support_rotate_iff p m hm_mem).mp hx
      have hq_snd_adj : (F i).Adj m q.snd := Walk.adj_snd hq_not_nil
      have hq_pen_adj : (F i).Adj q.penultimate m := Walk.adj_penultimate hq_not_nil
      have hq_snd_mem : q.snd ∈ p.support :=
        hq_supp_sub _ (List.mem_of_mem_tail (Walk.snd_mem_tail_support hq_not_nil))
      have hq_pen_mem : q.penultimate ∈ p.support :=
        hq_supp_sub _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hq_not_nil))
      have hq_snd_lt : rank q.snd < rank m :=
        lt_of_le_of_ne (hm_max _ hq_snd_mem) (fun h ↦ hq_snd_adj.ne' (hrank_inj h))
      have hq_pen_lt : rank q.penultimate < rank m :=
        lt_of_le_of_ne (hm_max _ hq_pen_mem) (fun h ↦ hq_pen_adj.ne (hrank_inj h))
      have hsame : q.snd = q.penultimate :=
        huniq_lower i m q.snd q.penultimate hq_snd_adj.symm hq_pen_adj hq_snd_lt hq_pen_lt
      exact hq_cyc.snd_ne_penultimate hsame
    refine ⟨hacyc, hadj_iff, hno_two_cycle, fun C ↦ ?_⟩
    -- Unique root in each connected component: minimum-rank vertex.
    let sC : Finset V := Finset.univ.filter fun v ↦ (F i).connectedComponentMk v = C
    have hsC : sC.Nonempty := by
      obtain ⟨v, hv⟩ := C.exists_rep
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    obtain ⟨r, hr_mem, hr_min⟩ := exists_min_in_finset rank hsC
    have hrC : (F i).connectedComponentMk r = C := (Finset.mem_filter.mp hr_mem).2
    have hr_root : parent i r = r := by
      by_contra hne
      have hpr := hparent_lt i r hne
      have hpr_mem : parent i r ∈ sC := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hrC]
        exact ConnectedComponent.eq.mpr hpr.1.reachable
      have hle := hr_min (parent i r) hpr_mem
      omega
    refine ⟨r, ⟨hrC, hr_root⟩, fun r' ⟨hr'C, hr'_root⟩ ↦ ?_⟩
    by_contra hne
    have hreach : (F i).Reachable r r' := ConnectedComponent.exact (hrC.trans hr'C.symm)
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    obtain ⟨m, hm_mem, hm_max⟩ := exists_max_in_list rank p.support (Walk.support_ne_nil p)
    by_cases hmr : m = r
    · subst hmr
      have hnot_nil : ¬ p.Nil := by
        cases p with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp
      have hadj : (F i).Adj m p.snd := Walk.adj_snd hnot_nil
      have hlt : rank p.snd < rank m :=
        lt_of_le_of_ne (hm_max _ (List.mem_of_mem_tail (Walk.snd_mem_tail_support hnot_nil)))
          (fun h ↦ hadj.ne' (hrank_inj h))
      have hpeq := hparent_eq_of_lt i p.snd m hadj.symm hlt
      exact hadj.ne' (hpeq.symm.trans hr_root)
    · by_cases hmr' : m = r'
      · subst hmr'
        have hnot_nil : ¬ p.Nil := by
          cases p with
          | nil => exact (hne rfl).elim
          | cons _ _ => simp
        have hadj : (F i).Adj p.penultimate m := Walk.adj_penultimate hnot_nil
        have hlt : rank p.penultimate < rank m :=
          lt_of_le_of_ne
            (hm_max _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hnot_nil)))
            (fun h ↦ hadj.ne (hrank_inj h))
        have hpeq := hparent_eq_of_lt i p.penultimate m hadj hlt
        exact hadj.ne (hpeq.symm.trans hr'_root)
      · obtain ⟨a, b, hab, hma, hmb, ha, hb⟩ := walk_internal_two_neighbors p hp hm_mem hmr hmr'
        have hla : rank a < rank m :=
          lt_of_le_of_ne (hm_max a ha) (fun h ↦ hma.ne' (hrank_inj h))
        have hlb : rank b < rank m :=
          lt_of_le_of_ne (hm_max b hb) (fun h ↦ hmb.ne' (hrank_inj h))
        exact hab (huniq_lower i m a b hma.symm hmb.symm hla hlb)

end ForestDecomposition

/-! ### Lemma 4: 6-Coloring of Rooted Trees via Deterministic Coin-Flipping -/

section RootedTreeColoring

variable {V : Type*}

private lemma exists_testBit_ne_of_ne {a b : ℕ} (h : a ≠ b) :
    ∃ k : ℕ, a.testBit k ≠ b.testBit k := by
  by_contra hall
  push Not at hall
  exact h (Nat.eq_of_testBit_eq hall)

private lemma testBit_eq_false_of_lt_two_pow {a L k : ℕ} (ha : a < 2 ^ L) (hk : L ≤ k) :
    a.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hk))

/-- One deterministic coin-flipping recoloring step (`arXiv:2408.10553`, Lemma 4 proof,
following Goldberg–Plotkin–Shannon 1987): each non-root vertex `v` finds the least bit index `k`
where `c v` and `c (parent v)` differ and recolors itself as `2 * k + bit(c v, k)`; a root takes
`k = 0`. -/
noncomputable def coinFlipStep (parent : V → V) (c : V → ℕ) (v : V) : ℕ :=
  @ite ℕ (parent v = v) (Classical.propDecidable _)
    (if (c v).testBit 0 then 1 else 0)
    (if hne : c v ≠ c (parent v) then
      2 * Nat.find (exists_testBit_ne_of_ne hne) +
        if (c v).testBit (Nat.find (exists_testBit_ne_of_ne hne)) then 1 else 0
    else 0)

/-- The deterministic coin-flipping step preserves validity of a vertex coloring along all
parent-child edges. -/
theorem coinFlipStep_preserves_valid (parent : V → V) (c : V → ℕ)
    (hvalid : ∀ v : V, parent v ≠ v → c v ≠ c (parent v)) :
    ∀ v : V, parent v ≠ v → coinFlipStep parent c v ≠ coinFlipStep parent c (parent v) := by
  classical
  intro u hu
  have hne_uv : c u ≠ c (parent u) := hvalid u hu
  have hu_eq : coinFlipStep parent c u =
      2 * Nat.find (exists_testBit_ne_of_ne hne_uv) +
        if (c u).testBit (Nat.find (exists_testBit_ne_of_ne hne_uv)) then 1 else 0 := by
    unfold coinFlipStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false hu), dite_eq_left_of_eq_true (eq_true hne_uv)]
  set v := parent u
  set j := Nat.find (exists_testBit_ne_of_ne hne_uv)
  have hj_spec : (c u).testBit j ≠ (c v).testBit j :=
    Nat.find_spec (exists_testBit_ne_of_ne hne_uv)
  by_cases hv : parent v = v
  · have hv_eq : coinFlipStep parent c v = if (c v).testBit 0 then 1 else 0 := by
      unfold coinFlipStep
      simp only [hv, ↓reduceIte]
    rw [hu_eq, hv_eq]
    by_cases hj0 : j = 0
    · rw [hj0] at hj_spec ⊢
      cases hcu : (c u).testBit 0 <;> cases hcv : (c v).testBit 0 <;> simp_all
    · split_ifs <;> omega
  · have hne_vp : c v ≠ c (parent v) := hvalid v hv
    have hv_eq : coinFlipStep parent c v =
        2 * Nat.find (exists_testBit_ne_of_ne hne_vp) +
          if (c v).testBit (Nat.find (exists_testBit_ne_of_ne hne_vp)) then 1 else 0 := by
      unfold coinFlipStep
      rw [ite_eq_right_of_eq_false _ _ (eq_false hv), dite_eq_left_of_eq_true (eq_true hne_vp)]
    set i := Nat.find (exists_testBit_ne_of_ne hne_vp)
    rw [hu_eq, hv_eq]
    by_cases hij : j = i
    · rw [← hij]
      cases hcu : (c u).testBit j <;> cases hcv : (c v).testBit j <;> simp_all
    · split_ifs <;> omega

/-- If all colors fit in `L ≥ 1` bits (`c v < 2 ^ L`), then one deterministic coin-flipping step
produces colors strictly below `2 * L`. -/
theorem coinFlipStep_lt (parent : V → V) (c : V → ℕ) {L : ℕ} (hL : 1 ≤ L)
    (hbound : ∀ v : V, c v < 2 ^ L) :
    ∀ v : V, coinFlipStep parent c v < 2 * L := by
  classical
  intro v
  unfold coinFlipStep
  by_cases hroot : parent v = v
  · simp only [hroot, ↓reduceIte]
    split_ifs <;> omega
  · simp only [hroot, ↓reduceIte]
    by_cases hne : c v ≠ c (parent v)
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      set k := Nat.find (exists_testBit_ne_of_ne hne)
      have hk_lt : k < L := by
        by_contra hge
        push Not at hge
        have h1 := testBit_eq_false_of_lt_two_pow (hbound v) hge
        have h2 := testBit_eq_false_of_lt_two_pow (hbound (parent v)) hge
        exact Nat.find_spec (exists_testBit_ne_of_ne hne) (h1.trans h2.symm)
      split_ifs <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      omega

private lemma two_mul_le_two_pow_pred {L : ℕ} (hL : 4 ≤ L) : 2 * L ≤ 2 ^ (L - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero => norm_num
  | succ m ih =>
      have h1 : 4 + (m + 1) - 1 = (4 + m - 1) + 1 := by omega
      rw [h1, pow_succ]
      omega

private lemma exists_iter_coinFlipStep_lt_six (parent : V → V) :
    ∀ (L : ℕ) (c : V → ℕ),
      (∀ v, parent v ≠ v → c v ≠ c (parent v)) →
      (∀ v, c v < 2 ^ L) →
      ∃ t : ℕ,
        (∀ v, parent v ≠ v →
          (coinFlipStep parent)^[t] c v ≠ (coinFlipStep parent)^[t] c (parent v)) ∧
        (∀ v, (coinFlipStep parent)^[t] c v < 6) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro c hvalid hbound
    by_cases hL3 : L ≤ 3
    · by_cases hL0 : L = 0
      · subst hL0
        refine ⟨0, hvalid, fun v ↦ lt_of_lt_of_le (hbound v) (by norm_num)⟩
      · refine ⟨1, ?_, ?_⟩
        · simpa using coinFlipStep_preserves_valid parent c hvalid
        · intro v
          have hlt := coinFlipStep_lt parent c (by omega : 1 ≤ L) hbound v
          simpa using lt_of_lt_of_le hlt (by omega)
    · have hL4 : 4 ≤ L := by omega
      let c₁ := coinFlipStep parent c
      have hvalid₁ := coinFlipStep_preserves_valid parent c hvalid
      have hbound₁ : ∀ v, c₁ v < 2 ^ (L - 1) := fun v ↦
        lt_of_lt_of_le (coinFlipStep_lt parent c (by omega) hbound v)
          (two_mul_le_two_pow_pred hL4)
      obtain ⟨t, ht_valid, ht_bound⟩ := ih (L - 1) (by omega) c₁ hvalid₁ hbound₁
      refine ⟨t + 1, ?_, ?_⟩
      · simpa [Function.iterate_succ_apply] using ht_valid
      · simpa [Function.iterate_succ_apply] using ht_bound

/-- **Lemma 4 (6-Coloring of Rooted Trees, `arXiv:2408.10553`, Section 3).**
For any finite rooted forest `(F, parent)` (in particular any finite rooted tree), iterating
deterministic coin-flipping produces a valid `6`-coloring `F.Coloring (Fin 6)`. -/
theorem rooted_tree_six_coloring [Finite V] {F : SimpleGraph V} {parent : V → V}
    (horient : IsRootedForestOrientation F parent) :
    Nonempty (F.Coloring (Fin 6)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let c₀ : V → ℕ := fun v ↦ (eV v).val
  have hvalid₀ : ∀ v, parent v ≠ v → c₀ v ≠ c₀ (parent v) := fun v hne h ↦
    hne (eV.injective (Fin.ext h)).symm
  have hbound₀ : ∀ v, c₀ v < 2 ^ (Fintype.card V) := fun v ↦
    lt_of_lt_of_le (eV v).isLt (Nat.lt_two_pow_self.le)
  obtain ⟨t, ht_valid, ht_bound⟩ :=
    exists_iter_coinFlipStep_lt_six parent (Fintype.card V) c₀ hvalid₀ hbound₀
  let c : V → Fin 6 := fun v ↦ ⟨(coinFlipStep parent)^[t] c₀ v, ht_bound v⟩
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv
  obtain ⟨hne, h | h⟩ := (horient.adj_iff u v).mp huv
  · intro heq
    have hval := congrArg Fin.val heq
    have hpne : parent u ≠ u := by rw [h]; exact hne.symm
    have := ht_valid u hpne
    rw [h] at this
    exact this hval
  · intro heq
    have hval := congrArg Fin.val heq
    have hpne : parent v ≠ v := by rw [h]; exact hne
    have := ht_valid v hpne
    rw [h] at this
    exact this hval.symm

end RootedTreeColoring

/-! ### Step 2: Partitioning 6-Colored Rooted Forests into Star Forests -/

section StarForestPartition

variable {V : Type*}

/-- Subgraph `F_{ik}` obtained from a rooted forest `(F, parent)` and a valid `6`-coloring `col`
by keeping precisely the directed edges `parent v → v` whose target vertex `v` has color `k`
(`arXiv:2408.10553`, Algorithm 1 Step 2). -/
def starForestSubgraph (F : SimpleGraph V) (parent : V → V) (col : F.Coloring (Fin 6))
    (k : Fin 6) : SimpleGraph V where
  Adj u v := F.Adj u v ∧ ((parent v = u ∧ col v = k) ∨ (parent u = v ∧ col u = k))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ F.loopless.irrefl v h.1⟩

/-- The leaf set of the star centered at `u` inside `starForestSubgraph F parent col k`. -/
def starForestLeaves [Fintype V] [DecidableEq V] (F : SimpleGraph V) (parent : V → V)
    (col : F.Coloring (Fin 6)) (k : Fin 6) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ parent v = u ∧ v ≠ u ∧ col v = k

/-- Every vertex is excluded from its own star leaf set. -/
theorem not_mem_starForestLeaves [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (parent : V → V) (col : F.Coloring (Fin 6)) (k : Fin 6) (u : V) :
    u ∉ starForestLeaves F parent col k u := by
  simp [starForestLeaves]

/-- If `starForestLeaves` at center `u` is nonempty, then `col u ≠ k`. -/
theorem color_ne_of_starForestLeaves_nonempty [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    {parent : V → V} (horient : IsRootedForestOrientation F parent)
    (col : F.Coloring (Fin 6)) (k : Fin 6) {u : V}
    (hnonempty : (starForestLeaves F parent col k u).Nonempty) :
    col u ≠ k := by
  obtain ⟨v, hv⟩ := hnonempty
  simp only [starForestLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hadj : F.Adj u v := (horient.adj_iff u v).mpr ⟨hv.2.1.symm, Or.inr hv.1⟩
  rw [← hv.2.2]
  exact col.valid hadj

/-- Distinct nontrivial stars in `starForestSubgraph F parent col k` have pairwise disjoint
vertex supports `{u} ∪ leaves(u)`. -/
theorem starForest_supports_disjoint [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    {parent : V → V} (horient : IsRootedForestOrientation F parent)
    (col : F.Coloring (Fin 6)) (k : Fin 6) {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (h₁ : (starForestLeaves F parent col k u₁).Nonempty)
    (h₂ : (starForestLeaves F parent col k u₂).Nonempty) :
    Disjoint (insert u₁ (starForestLeaves F parent col k u₁))
      (insert u₂ (starForestLeaves F parent col k u₂)) := by
  have hc₁ : col u₁ ≠ k := color_ne_of_starForestLeaves_nonempty horient col k h₁
  have hc₂ : col u₂ ≠ k := color_ne_of_starForestLeaves_nonempty horient col k h₂
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  simp only [Finset.mem_insert, starForestLeaves, Finset.mem_filter, Finset.mem_univ,
    true_and] at hw₁ hw₂
  rcases hw₁ with rfl | ⟨hp₁, _, hcw₁⟩
  · rcases hw₂ with rfl | ⟨_, _, hcw₂⟩
    · exact hne rfl
    · exact hc₁ hcw₂
  · rcases hw₂ with rfl | ⟨hp₂, _, _⟩
    · exact hc₂ hcw₁
    · exact hne (hp₁.symm.trans hp₂)

/-- The star leaf sets across all centers `u : V` are pairwise disjoint, so their cardinalities
sum to at most `|V|`. -/
theorem sum_card_starForestLeaves_le [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (parent : V → V) (col : F.Coloring (Fin 6)) (k : Fin 6) :
    ∑ u : V, (starForestLeaves F parent col k u).card ≤ Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set V) (starForestLeaves F parent col k) := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [starForestLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.1.symm.trans hv₂.1)
  rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦ hdisj (Set.mem_univ u₁) (Set.mem_univ u₂) hne)]
  exact Finset.card_le_univ _

/-- Adjacency in `starForestSubgraph F parent col k` is the disjoint union of the star graphs
`starSimpleGraph u (starForestLeaves F parent col k u)`. -/
theorem starForestSubgraph_adjMatrix_eq_sum [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    {parent : V → V} (horient : IsRootedForestOrientation F parent)
    (col : F.Coloring (Fin 6)) (k : Fin 6)
    [DecidableRel (starForestSubgraph F parent col k).Adj] :
    (starForestSubgraph F parent col k).adjMatrix ℂ =
      ∑ u : V, starAdjMatrix u (starForestLeaves F parent col k u) := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply, Matrix.sum_apply]
  by_cases hxy : (starForestSubgraph F parent col k).Adj x y
  · simp only [hxy, ↓reduceIte]
    rcases hxy with ⟨hF, ⟨hpy, hcy⟩ | ⟨hpx, hcx⟩⟩
    · have hy_mem : y ∈ starForestLeaves F parent col k x := by
        simp [starForestLeaves, hpy, hF.ne.symm, hcy]
      have hx_ne_k : col x ≠ k := by
        rw [← hcy]; exact col.valid hF
      rw [Finset.sum_eq_single x]
      · rw [starAdjMatrix_apply (not_mem_starForestLeaves F parent col k x)]
        simp [hy_mem]
      · intro u _ hux
        rw [starAdjMatrix_apply (not_mem_starForestLeaves F parent col k u)]
        have hnot : ¬ ((x = u ∧ y ∈ starForestLeaves F parent col k u) ∨
            (y = u ∧ x ∈ starForestLeaves F parent col k u)) := by
          rintro (⟨rfl, _⟩ | ⟨rfl, hx_in⟩)
          · exact hux rfl
          · simp only [starForestLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hx_in
            exact hx_ne_k hx_in.2.2
        simp [hnot]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · have hx_mem : x ∈ starForestLeaves F parent col k y := by
        simp [starForestLeaves, hpx, hF.ne, hcx]
      have hy_ne_k : col y ≠ k := by
        rw [← hcx]; exact col.valid hF.symm
      rw [Finset.sum_eq_single y]
      · rw [starAdjMatrix_apply (not_mem_starForestLeaves F parent col k y)]
        simp [hx_mem]
      · intro u _ huy
        rw [starAdjMatrix_apply (not_mem_starForestLeaves F parent col k u)]
        have hnot : ¬ ((x = u ∧ y ∈ starForestLeaves F parent col k u) ∨
            (y = u ∧ x ∈ starForestLeaves F parent col k u)) := by
          rintro (⟨rfl, hy_in⟩ | ⟨rfl, _⟩)
          · simp only [starForestLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hy_in
            exact hy_ne_k hy_in.2.2
          · exact huy rfl
        simp [hnot]
      · intro hy; exact absurd (Finset.mem_univ y) hy
  · simp only [hxy, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [starAdjMatrix_apply (not_mem_starForestLeaves F parent col k u)]
    have hnot : ¬ ((x = u ∧ y ∈ starForestLeaves F parent col k u) ∨
        (y = u ∧ x ∈ starForestLeaves F parent col k u)) := by
      rintro (⟨rfl, hy_in⟩ | ⟨rfl, hx_in⟩)
      · simp only [starForestLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hy_in
        have hF : F.Adj x y := (horient.adj_iff x y).mpr ⟨hy_in.2.1.symm, Or.inr hy_in.1⟩
        exact hxy ⟨hF, Or.inl ⟨hy_in.1, hy_in.2.2⟩⟩
      · simp only [starForestLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hx_in
        have hF : F.Adj x y := (horient.adj_iff x y).mpr ⟨hx_in.2.1, Or.inl hx_in.1⟩
        exact hxy ⟨hF, Or.inr ⟨hx_in.1, hx_in.2.2⟩⟩
    simp [hnot]

/-- The 6 star-forest subgraphs of a 6-colored rooted forest partition its adjacency matrix. -/
theorem rootedForest_adjMatrix_eq_sum_starForests {F : SimpleGraph V}
    [DecidableRel F.Adj] {parent : V → V} (horient : IsRootedForestOrientation F parent)
    (col : F.Coloring (Fin 6))
    [∀ k : Fin 6, DecidableRel (starForestSubgraph F parent col k).Adj] :
    F.adjMatrix ℂ = ∑ k : Fin 6, (starForestSubgraph F parent col k).adjMatrix ℂ := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply, Matrix.sum_apply]
  by_cases hxy : F.Adj x y
  · simp only [hxy, ↓reduceIte]
    obtain ⟨hne, hpx | hpy⟩ := (horient.adj_iff x y).mp hxy
    · have hpy_ne : parent y ≠ x := fun h ↦ hne (horient.no_two_cycle x y hpx h)
      rw [Finset.sum_eq_single (col x)]
      · rw [SimpleGraph.adjMatrix_apply]
        have : (starForestSubgraph F parent col (col x)).Adj x y :=
          ⟨hxy, Or.inr ⟨hpx, rfl⟩⟩
        simp [this]
      · intro k _ hkx
        rw [SimpleGraph.adjMatrix_apply]
        have hnot : ¬ (starForestSubgraph F parent col k).Adj x y := by
          rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact hpy_ne h1
          · exact hkx h2.symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpx_ne : parent x ≠ y := fun h ↦ hne (horient.no_two_cycle x y h hpy)
      rw [Finset.sum_eq_single (col y)]
      · rw [SimpleGraph.adjMatrix_apply]
        have : (starForestSubgraph F parent col (col y)).Adj x y :=
          ⟨hxy, Or.inl ⟨hpy, rfl⟩⟩
        simp [this]
      · intro k _ hky
        rw [SimpleGraph.adjMatrix_apply]
        have hnot : ¬ (starForestSubgraph F parent col k).Adj x y := by
          rintro ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
          · exact hky h1.symm
          · exact hpx_ne h2
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hxy, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [SimpleGraph.adjMatrix_apply]
    have hnot : ¬ (starForestSubgraph F parent col k).Adj x y := fun h ↦ hxy h.1
    simp [hnot]

/-- A single star forest on vertex set `V`: a subgraph `H` together with leaf sets `leaves u`
whose stars are pairwise vertex-disjoint and sum to `H.adjMatrix ℂ`. -/
structure StarForestData (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The underlying star-forest subgraph. -/
  graph : SimpleGraph V
  /-- Decidability of adjacency. -/
  decAdj : DecidableRel graph.Adj
  /-- For each vertex `u`, the leaf set of the star centered at `u`. -/
  leaves : V → Finset V
  /-- No center belongs to its own leaf set. -/
  not_mem_leaves : ∀ u : V, u ∉ leaves u
  /-- Distinct nontrivial stars have pairwise disjoint vertex supports. -/
  supports_disjoint : ∀ {u₁ u₂ : V}, u₁ ≠ u₂ → (leaves u₁).Nonempty → (leaves u₂).Nonempty →
    Disjoint (insert u₁ (leaves u₁)) (insert u₂ (leaves u₂))
  /-- Total number of leaves across all stars is at most `|V|`. -/
  sum_card_leaves_le : ∑ u : V, (leaves u).card ≤ Fintype.card V
  /-- The adjacency matrix equals the sum of the constituent star adjacency matrices. -/
  adjMatrix_eq_sum :
    @SimpleGraph.adjMatrix ℂ V graph decAdj _ _ = ∑ u : V, starAdjMatrix u (leaves u)

/-- **Combined Steps 1–2 Star-Forest Decomposition (`arXiv:2408.10553`, Algorithm 1).**
Every `d`-sparse finite simple graph `G` decomposes into `6 * d` edge-disjoint star forests
`SF j ≤ G` (`j : Fin (6 * d)`) whose adjacency matrices sum to `G.adjMatrix ℂ`. -/
theorem star_forest_decomposition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hsparse : ∀ v : V, G.degree v ≤ d) :
    ∃ SF : Fin (6 * d) → StarForestData V,
      (∀ j, (SF j).graph ≤ G) ∧
      G.adjMatrix ℂ = ∑ j : Fin (6 * d),
        @SimpleGraph.adjMatrix ℂ V (SF j).graph (SF j).decAdj _ _ := by
  classical
  obtain ⟨F, parent, hF_le, hF_sup, hF_disj, horient⟩ := forest_decomposition G hsparse
  have hcol_ex : ∀ i : Fin d, Nonempty ((F i).Coloring (Fin 6)) :=
    fun i ↦ rooted_tree_six_coloring (horient i)
  let col : ∀ i : Fin d, (F i).Coloring (Fin 6) := fun i ↦ Classical.choice (hcol_ex i)
  let e : Fin (6 * d) ≃ Fin 6 × Fin d := finProdFinEquiv.symm
  let SFpair : Fin 6 × Fin d → StarForestData V := fun ⟨k, i⟩ ↦
    { graph := starForestSubgraph (F i) (parent i) (col i) k
      decAdj := Classical.decRel _
      leaves := starForestLeaves (F i) (parent i) (col i) k
      not_mem_leaves := not_mem_starForestLeaves (F i) (parent i) (col i) k
      supports_disjoint := fun hne h₁ h₂ ↦
        starForest_supports_disjoint (horient i) (col i) k hne h₁ h₂
      sum_card_leaves_le := sum_card_starForestLeaves_le (F i) (parent i) (col i) k
      adjMatrix_eq_sum := starForestSubgraph_adjMatrix_eq_sum (horient i) (col i) k }
  refine ⟨fun j ↦ SFpair (e j), ?_, ?_⟩
  · intro j u v huv
    exact hF_le (e j).2 huv.1
  · -- First show `G.adjMatrix ℂ = ∑ i : Fin d, (F i).adjMatrix ℂ`.
    have hG_sum : G.adjMatrix ℂ = ∑ i : Fin d, (F i).adjMatrix ℂ := by
      ext x y
      rw [SimpleGraph.adjMatrix_apply, Matrix.sum_apply]
      by_cases hxy : G.Adj x y
      · simp only [hxy, ↓reduceIte]
        have hxy' : (⨆ i, F i).Adj x y := hF_sup.symm ▸ hxy
        rw [SimpleGraph.iSup_adj] at hxy'
        obtain ⟨i₀, hi₀⟩ := hxy'
        rw [Finset.sum_eq_single i₀]
        · simp [SimpleGraph.adjMatrix_apply, hi₀]
        · intro i _ hi_ne
          have hnot : ¬ (F i).Adj x y := fun hi ↦ by
            have hmem₀ : s(x, y) ∈ (F i₀).edgeSet := hi₀
            have hmem : s(x, y) ∈ (F i).edgeSet := hi
            exact Set.disjoint_left.mp (hF_disj hi_ne) hmem hmem₀
          simp [SimpleGraph.adjMatrix_apply, hnot]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · simp only [hxy, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : ¬ (F i).Adj x y := fun hi ↦ hxy (hF_le i hi)
        simp [SimpleGraph.adjMatrix_apply, hnot]
    rw [hG_sum]
    have hsum_equiv : (∑ j : Fin (6 * d),
        @SimpleGraph.adjMatrix ℂ V (SFpair (e j)).graph (SFpair (e j)).decAdj _ _) =
        ∑ p : Fin 6 × Fin d,
          @SimpleGraph.adjMatrix ℂ V (SFpair p).graph (SFpair p).decAdj _ _ :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hsum_equiv, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact rootedForest_adjMatrix_eq_sum_starForests (horient i) (col i)

end StarForestPartition

end Papers.arxiv_2408_10553
