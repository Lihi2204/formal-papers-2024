module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Frei, Matthias Gehnen, Dennis Komm,
   Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker, "Tree Coloring:
   Random Order and Predictions", arXiv:2405.18151, https://arxiv.org/abs/2405.18151. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18151.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Consistent Prediction Algorithms on Trees

Formalization of Section 3.1.2 (`A Lower Bound for Trees with Predictions`, `main.tex:423-482`)
of *Tree Coloring: Random Order and Predictions* (`arXiv:2405.18151`).

## Main results

- `OnlinePredictionAlgorithm.IsValidOnTrees.valid_on_acyclic`: any online algorithm valid on
  trees is valid on every finite acyclic graph (forest).
- `consistent_isolated_colors`: any consistent online prediction algorithm colors all isolated
  bit-0 vertices with one color and all isolated bit-1 vertices with a distinct second color.
- `adversarial_tree_exists`: for any consistent online prediction algorithm and any `ℓ ≥ 3`,
  there exists a tree on `3 * 2 ^ (ℓ - 3)` vertices and advice forcing at least `ℓ` colors.
- `theorem_consistent_tree_lower_bound` & `theorem_consistent_tree_lower_bound_cofinal`
  (Theorem `thm:lowerbound`, `main.tex:429-433`): no consistent prediction algorithm uses strictly
  fewer than `log₂ n + 3 - log₂ 3` colors on all trees.
-/

public section

namespace Papers.arxiv_2405_18151

open Finset Real

/-- Graph obtained from `F : SimpleGraph (Fin N)` by adjoining a new apex vertex `Fin.last N`
connected to every vertex in `R : Finset (Fin N)`. -/
private def addApexGraph {N : ℕ} (F : SimpleGraph (Fin N)) (R : Finset (Fin N)) :
    SimpleGraph (Fin (N + 1)) where
  Adj u v :=
    if hu : u.val < N then
      if hv : v.val < N then F.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else ⟨u.val, hu⟩ ∈ R
    else
      if hv : v.val < N then ⟨v.val, hv⟩ ∈ R
      else False
  symm := ⟨fun u v h => by
    split_ifs at h ⊢ with hu hv hv
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    split_ifs at h with hu
    · exact F.loopless.irrefl _ h⟩

private theorem addApexGraph_adj_castSucc {N : ℕ} (F : SimpleGraph (Fin N)) (R : Finset (Fin N))
    (a b : Fin N) :
    (addApexGraph F R).Adj a.castSucc b.castSucc ↔ F.Adj a b := by
  simp [addApexGraph]

private theorem addApexGraph_adj_castSucc_last {N : ℕ} (F : SimpleGraph (Fin N))
    (R : Finset (Fin N)) (a : Fin N) :
    (addApexGraph F R).Adj a.castSucc (Fin.last N) ↔ a ∈ R := by
  simp [addApexGraph]

private theorem addApexGraph_adj_last_castSucc {N : ℕ} (F : SimpleGraph (Fin N))
    (R : Finset (Fin N)) (a : Fin N) :
    (addApexGraph F R).Adj (Fin.last N) a.castSucc ↔ a ∈ R := by
  simp [addApexGraph]

/-- Adding a new vertex connected to a subset `R` of vertices in pairwise distinct connected
components of an acyclic graph `F` preserves acyclicity. -/
private theorem isAcyclic_addApexGraph {N : ℕ} {F : SimpleGraph (Fin N)} (hF : F.IsAcyclic)
    (R : Finset (Fin N)) (hR : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ F.Reachable x y) :
    (addApexGraph F R).IsAcyclic := by
  intro v c hc
  classical
  let F' := addApexGraph F R
  let apex : Fin (N + 1) := Fin.last N
  have hlt_of_ne_apex : ∀ z : Fin (N + 1), z ≠ apex → z.val < N := by
    intro z hz
    have hval : z.val ≠ N := fun h => hz (Fin.ext (by simpa [apex] using h))
    have := z.isLt
    omega
  by_cases hapex : apex ∈ c.support
  · have hc_rot : (c.rotate apex hapex).IsCycle :=
      (SimpleGraph.Walk.isCycle_rotate hapex).mpr hc
    generalize hc'_eq : c.rotate apex hapex = c' at hc_rot
    cases c' with
    | nil => exact hc_rot.ne_nil rfl
    | @cons _ u₁ _ hadj₁ rest =>
      have hu₁_lt : u₁.val < N := hlt_of_ne_apex u₁ hadj₁.ne.symm
      have hu₁_R : ⟨u₁.val, hu₁_lt⟩ ∈ R := by
        have h1 : (addApexGraph F R).Adj (Fin.last N) (Fin.castSucc ⟨u₁.val, hu₁_lt⟩) := hadj₁
        exact (addApexGraph_adj_last_castSucc F R _).mp h1
      have hrest_nd : rest.support.Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using hc_rot.support_nodup
      have hrest_len : 2 ≤ rest.length := by
        have h3 := hc_rot.three_le_length
        simp only [SimpleGraph.Walk.length_cons] at h3
        omega
      suffices hex : ∀ {a t : Fin (N + 1)} (w : F'.Walk a t), t = apex →
          w.support.Nodup → 2 ≤ w.length →
          ∃ (b : Fin (N + 1)) (ha : a.val < N) (hb : b.val < N),
            b ≠ a ∧ b ∈ w.support ∧ F'.Adj b apex ∧ F.Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ by
        obtain ⟨b, _, hb_lt, hba, _, hbadj, hreach⟩ := hex rest rfl hrest_nd hrest_len
        have hb_R : ⟨b.val, hb_lt⟩ ∈ R := by
          have h1 : (addApexGraph F R).Adj (Fin.castSucc ⟨b.val, hb_lt⟩) (Fin.last N) := hbadj
          exact (addApexGraph_adj_castSucc_last F R _).mp h1
        exact hR ⟨u₁.val, hu₁_lt⟩ hu₁_R ⟨b.val, hb_lt⟩ hb_R
          (fun heq => hba (Fin.ext (congrArg (Fin.val : Fin N → ℕ) heq.symm))) hreach
      intro a t w
      induction w with
      | nil => intro _ _ hlen; simp at hlen
      | @cons x y z hadj tail ih =>
        intro hz hnd hlen
        subst hz
        have hnd_cons : x ∉ tail.support ∧ tail.support.Nodup := by
          simpa [SimpleGraph.Walk.support_cons, List.nodup_cons] using hnd
        have hx_ne_z : x ≠ apex := fun h => hnd_cons.1 (h ▸ SimpleGraph.Walk.end_mem_support tail)
        have hx_lt : x.val < N := hlt_of_ne_apex x hx_ne_z
        cases tail with
        | nil =>
          simp at hlen
        | @cons _ w₁ _ hadj₂ tail₂ =>
          cases tail₂ with
          | nil =>
            have hy_lt : y.val < N := hlt_of_ne_apex y hadj₂.ne
            have hadjF : F.Adj ⟨x.val, hx_lt⟩ ⟨y.val, hy_lt⟩ := by
              have h1 : (addApexGraph F R).Adj
                  (Fin.castSucc ⟨x.val, hx_lt⟩) (Fin.castSucc ⟨y.val, hy_lt⟩) := hadj
              exact (addApexGraph_adj_castSucc F R _ _).mp h1
            exact ⟨y, hx_lt, hy_lt, hadj.ne.symm, by simp, hadj₂, hadjF.reachable⟩
          | @cons _ w₂ _ hadj₃ tail₃ =>
            have htail_len :
                2 ≤ (SimpleGraph.Walk.cons hadj₂ (SimpleGraph.Walk.cons hadj₃ tail₃)).length := by
              simp
            obtain ⟨b, hy_lt, hb_lt, _, hb_mem, hbadj, hreach_y⟩ := ih rfl hnd_cons.2 htail_len
            have hadjF : F.Adj ⟨x.val, hx_lt⟩ ⟨y.val, hy_lt⟩ := by
              have h1 : (addApexGraph F R).Adj
                  (Fin.castSucc ⟨x.val, hx_lt⟩) (Fin.castSucc ⟨y.val, hy_lt⟩) := hadj
              exact (addApexGraph_adj_castSucc F R _ _).mp h1
            have hbx : b ≠ x := fun h => hnd_cons.1 (h ▸ hb_mem)
            exact ⟨b, hx_lt, hb_lt, hbx, List.mem_cons_of_mem _ hb_mem, hbadj,
              hadjF.reachable.trans hreach_y⟩
  · have hall : ∀ z ∈ c.support, z.val < N := fun z hz =>
      hlt_of_ne_apex z (fun h => hapex (h ▸ hz))
    suffices hlift : ∀ {a b : Fin (N + 1)} (q : F'.Walk a b)
        (hq : ∀ z ∈ q.support, z.val < N),
        ∃ qF : F.Walk ⟨a.val, hq a (SimpleGraph.Walk.start_mem_support q)⟩
          ⟨b.val, hq b (SimpleGraph.Walk.end_mem_support q)⟩,
          qF.support.map Fin.castSucc = q.support ∧
          qF.edges.map (Sym2.map Fin.castSucc) = q.edges ∧
          qF.length = q.length by
      obtain ⟨cF, hsupp, hedges, hlen⟩ := hlift c hall
      apply hF cF
      have htail_nd : cF.support.tail.Nodup := by
        have hmt : ∀ l : List (Fin N), l.tail.map Fin.castSucc = (l.map Fin.castSucc).tail :=
          fun l => by cases l <;> rfl
        have h1 : cF.support.tail.map Fin.castSucc = c.support.tail := by
          rw [hmt, hsupp]
        exact List.Nodup.of_map Fin.castSucc (h1 ▸ hc.support_nodup)
      have hedges_nd : cF.edges.Nodup :=
        List.Nodup.of_map (Sym2.map Fin.castSucc) (hedges ▸ hc.edges_nodup)
      have hne_nil : cF ≠ SimpleGraph.Walk.nil := by
        intro hnil
        have h0 : cF.length = 0 := by rw [hnil]; rfl
        have h3 := hc.three_le_length
        omega
      exact SimpleGraph.Walk.IsCycle.mk
        (SimpleGraph.Walk.IsCircuit.mk (SimpleGraph.Walk.IsTrail.mk hedges_nd) hne_nil)
        htail_nd
    intro a b q
    induction q with
    | nil =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, by simp, by simp, rfl⟩
    | @cons x y z hadj rest ih =>
      intro hq
      have hx : x.val < N := hq x (SimpleGraph.Walk.start_mem_support _)
      have hy : y.val < N :=
        hq y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      have hrest : ∀ t ∈ rest.support, t.val < N :=
        fun t ht => hq t (List.mem_cons_of_mem _ ht)
      obtain ⟨qF, hsupp, hedges, hlen⟩ := ih hrest
      have hadjF : F.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
        have h1 : (addApexGraph F R).Adj
            (Fin.castSucc ⟨x.val, hx⟩) (Fin.castSucc ⟨y.val, hy⟩) := hadj
        exact (addApexGraph_adj_castSucc F R _ _).mp h1
      refine ⟨SimpleGraph.Walk.cons hadjF qF, ?_, ?_, by simp [hlen]⟩
      · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hsupp]
        rfl
      · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hedges]
        rfl

/-- Any algorithm valid on trees is valid on every acyclic graph (forest). -/
theorem OnlinePredictionAlgorithm.IsValidOnTrees.valid_on_acyclic
    {alg : OnlinePredictionAlgorithm} (hvalid : alg.IsValidOnTrees)
    {N : ℕ} {F : SimpleGraph (Fin N)} (hF : F.IsAcyclic) (p : Fin N → Fin 2)
    {u v : Fin N} (hadj : F.Adj u v) : alg.run F p u ≠ alg.run F p v := by
  classical
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let rep (C : F.ConnectedComponent) : Fin N := Classical.choose C.exists_rep
  have hrep_mem : ∀ C : F.ConnectedComponent, F.connectedComponentMk (rep C) = C :=
    fun C => Classical.choose_spec C.exists_rep
  let R : Finset (Fin N) := Finset.univ.image rep
  have hR : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ F.Reachable x y := by
    intro x hx y hy hne hreach
    rcases Finset.mem_image.mp hx with ⟨Cx, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨Cy, _, rfl⟩
    have hCeq : Cx = Cy := by
      rw [← hrep_mem Cx, ← hrep_mem Cy]
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach
    exact hne (congrArg rep hCeq)
  let T : SimpleGraph (Fin (N + 1)) := addApexGraph F R
  have hT_acyc : T.IsAcyclic := isAcyclic_addApexGraph hF R hR
  have hT_conn : T.Connected := by
    refine SimpleGraph.Connected.mk ?_
    have hreach_last : ∀ a : Fin (N + 1), T.Reachable a (Fin.last N) := by
      intro a
      by_cases ha : a.val < N
      · let x : Fin N := ⟨a.val, ha⟩
        let r : Fin N := rep (F.connectedComponentMk x)
        have hxr : F.Reachable x r :=
          SimpleGraph.ConnectedComponent.exact (hrep_mem (F.connectedComponentMk x)).symm
        let f : F →g T :=
          { toFun := Fin.castSucc
            map_rel' := fun hadj' => (addApexGraph_adj_castSucc F R _ _).mpr hadj' }
        have h1 : T.Reachable a (Fin.castSucc r) := by
          have ha_eq : a = Fin.castSucc x := Fin.ext rfl
          rw [ha_eq]
          exact hxr.map f
        have h2 : T.Adj (Fin.castSucc r) (Fin.last N) :=
          (addApexGraph_adj_castSucc_last F R r).mpr
            (Finset.mem_image_of_mem rep (Finset.mem_univ _))
        exact h1.trans h2.reachable
      · have heq : a = Fin.last N := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
        rw [heq]
    intro a b
    exact (hreach_last a).trans (hreach_last b).symm
  have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
  let p' : Fin (N + 1) → Fin 2 := fun a => if ha : a.val < N then p ⟨a.val, ha⟩ else 0
  have hpref : ∀ i : Fin N, alg.run F p i = alg.run T p' (Fin.castLE (Nat.le_succ N) i) := by
    intro i
    exact alg.run_prefix_eq le_rfl (Nat.le_succ N)
      (fun a b => (addApexGraph_adj_castSucc F R a b).symm) (fun a => by simp [p']) i
  rw [hpref u, hpref v]
  exact hvalid.adj_ne hT_tree p' ((addApexGraph_adj_castSucc F R u v).mpr hadj)

/-- Double-star consistency lemma (`main.tex:436-449`): on an empty prefix `⊥` of `m` isolated
vertices with advice `q : Fin m → Fin 2`, any tree-consistent online prediction algorithm assigns
the same color to all bit-0 vertices, the same color to all bit-1 vertices, and those two colors
are distinct. -/
theorem consistent_isolated_colors {alg : OnlinePredictionAlgorithm}
    (hcons : alg.IsConsistentOnTrees) {m : ℕ} (q : Fin m → Fin 2) :
    ∃ c₀ c₁ : ℕ, c₀ ≠ c₁ ∧
      ∀ i : Fin m, alg.run ⊥ q i = if q i = 0 then c₀ else c₁ := by
  let R0 : Finset (Fin m) := Finset.univ.filter (fun i => q i = 0)
  let D1 : SimpleGraph (Fin (m + 1)) := addApexGraph (⊥ : SimpleGraph (Fin m)) R0
  have hD1_acyc : D1.IsAcyclic :=
    isAcyclic_addApexGraph SimpleGraph.isAcyclic_bot R0 (fun x _ y _ hne hreach => by
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact hne rfl
      | cons hadj _ => exact hadj)
  let R1 : Finset (Fin (m + 1)) :=
    insert (Fin.last m) ((Finset.univ.filter (fun i : Fin m => q i = 1)).image Fin.castSucc)
  have hR1_disj : ∀ x ∈ R1, ∀ y ∈ R1, x ≠ y → ¬ D1.Reachable x y := by
    intro x hx y hy hne hreach
    have hcomp : ∀ (a : Fin (m + 1)), a ∈ R1 → a ≠ Fin.last m →
        ∀ b : Fin (m + 1), ¬ D1.Adj a b := by
      intro a ha hne_last b hadj
      simp only [R1, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha
      rcases ha with rfl | ⟨i, hi1, rfl⟩
      · exact hne_last rfl
      · by_cases hb : b.val < m
        · have hb' : b = Fin.castSucc ⟨b.val, hb⟩ := Fin.ext rfl
          rw [hb'] at hadj
          exact (addApexGraph_adj_castSucc _ _ _ _).mp hadj
        · have hb' : b = Fin.last m := Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
          rw [hb'] at hadj
          have hi0 : i ∈ R0 := (addApexGraph_adj_castSucc_last _ _ _).mp hadj
          have hq0 : q i = 0 := (Finset.mem_filter.mp hi0).2
          rw [hi1] at hq0
          exact (by decide : (1 : Fin 2) ≠ 0) hq0
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact hne rfl
    | @cons x z y hadj rest =>
      by_cases hxl : x = Fin.last m
      · have hyl : y ≠ Fin.last m := fun h => hne (hxl.trans h.symm)
        cases (SimpleGraph.Walk.cons hadj rest).reverse with
        | nil => exact hne rfl
        | cons hadj' _ => exact hcomp y hy hyl _ hadj'
      · exact hcomp x hx hxl z hadj
  let D : SimpleGraph (Fin (m + 2)) := addApexGraph D1 R1
  have hD_acyc : D.IsAcyclic := isAcyclic_addApexGraph hD1_acyc R1 hR1_disj
  let w0 : Fin (m + 2) := (Fin.last m).castSucc
  let w1 : Fin (m + 2) := Fin.last (m + 1)
  have h01_adj : D.Adj w0 w1 :=
    (addApexGraph_adj_castSucc_last D1 R1 (Fin.last m)).mpr (Finset.mem_insert_self _ _)
  have hD_conn : D.Connected := by
    refine SimpleGraph.Connected.mk ?_
    have hreach0 : ∀ u : Fin (m + 2), D.Reachable u w0 := by
      intro u
      by_cases hu1 : u.val < m + 1
      · by_cases hu : u.val < m
        · let i : Fin m := ⟨u.val, hu⟩
          have hu_eq : u = i.castSucc.castSucc := Fin.ext rfl
          rw [hu_eq]
          have hq01 : q i = 0 ∨ q i = 1 := by generalize q i = b; fin_cases b <;> simp
          rcases hq01 with h0 | h1
          · have hadj1 : D1.Adj i.castSucc (Fin.last m) :=
              (addApexGraph_adj_castSucc_last _ _ _).mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
            exact ((addApexGraph_adj_castSucc D1 R1 _ _).mpr hadj1).reachable
          · have hadj2 : D.Adj i.castSucc.castSucc w1 :=
              (addApexGraph_adj_castSucc_last D1 R1 i.castSucc).mpr
                (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩))
            exact hadj2.reachable.trans h01_adj.symm.reachable
        · have hueq : u = w0 := Fin.ext (by simp only [w0, Fin.val_castSucc, Fin.val_last]; omega)
          rw [hueq]
      · have hueq : u = w1 := Fin.ext (by have := u.isLt; simp only [w1, Fin.val_last]; omega)
        rw [hueq]
        exact h01_adj.symm.reachable
    intro u v
    exact (hreach0 u).trans (hreach0 v).symm
  have hD_tree : D.IsTree := ⟨hD_conn, hD_acyc⟩
  let pFun : Fin (m + 2) → Fin 2 := fun u =>
    if hu : u.val < m then q ⟨u.val, hu⟩
    else if u = w0 then 1 else 0
  have hpFun_valid : ∀ {u v : Fin (m + 2)}, D.Adj u v → pFun u ≠ pFun v := by
    have hside : ∀ (a : Fin (m + 1)), a ∈ R1 → pFun a.castSucc ≠ pFun w1 := by
      intro a ha
      have hw1_val : pFun w1 = 0 := by
        have hne : w1 ≠ w0 := by simp [w0, w1, Fin.ext_iff]
        simp [pFun, w1, hne]
      rw [hw1_val]
      simp only [R1, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha
      rcases ha with rfl | ⟨i, hi1, rfl⟩
      · simp [pFun, w0]
      · simp [pFun, hi1]
    intro u v hadj
    by_cases hu : u.val < m + 1 <;> by_cases hv : v.val < m + 1
    · have hu_eq : u = (⟨u.val, hu⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
      have hv_eq : v = (⟨v.val, hv⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
      rw [hu_eq, hv_eq] at hadj ⊢
      have hadj1 : D1.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := (addApexGraph_adj_castSucc D1 R1 _ _).mp hadj
      by_cases hu' : u.val < m <;> by_cases hv' : v.val < m
      · have h1 : (⟨u.val, hu⟩ : Fin (m + 1)) = (⟨u.val, hu'⟩ : Fin m).castSucc := Fin.ext rfl
        have h2 : (⟨v.val, hv⟩ : Fin (m + 1)) = (⟨v.val, hv'⟩ : Fin m).castSucc := Fin.ext rfl
        rw [h1, h2] at hadj1
        exact ((addApexGraph_adj_castSucc _ _ _ _).mp hadj1).elim
      · have hv_last : (⟨v.val, hv⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
        have h1 : (⟨u.val, hu⟩ : Fin (m + 1)) = (⟨u.val, hu'⟩ : Fin m).castSucc := Fin.ext rfl
        rw [h1, hv_last] at hadj1
        have hq0 : q ⟨u.val, hu'⟩ = 0 :=
          (Finset.mem_filter.mp ((addApexGraph_adj_castSucc_last _ _ _).mp hadj1)).2
        have hveq : (⟨v.val, hv⟩ : Fin (m + 1)).castSucc = w0 := by rw [hv_last]
        rw [hveq]
        simp [pFun, hu', hq0, w0]
      · have hu_last : (⟨u.val, hu⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
        have h2 : (⟨v.val, hv⟩ : Fin (m + 1)) = (⟨v.val, hv'⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hu_last, h2] at hadj1
        have hq0 : q ⟨v.val, hv'⟩ = 0 :=
          (Finset.mem_filter.mp ((addApexGraph_adj_last_castSucc _ _ _).mp hadj1)).2
        have hueq : (⟨u.val, hu⟩ : Fin (m + 1)).castSucc = w0 := by rw [hu_last]
        rw [hueq]
        simp [pFun, hv', hq0, w0]
      · have hu_last : (⟨u.val, hu⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
        have hv_last : (⟨v.val, hv⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
        rw [hu_last, hv_last] at hadj1
        exact (D1.loopless.irrefl _ hadj1).elim
    · have hu_eq : u = (⟨u.val, hu⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
      have hv_eq : v = w1 := Fin.ext (by have := v.isLt; simp only [w1, Fin.val_last]; omega)
      rw [hu_eq, hv_eq] at hadj ⊢
      exact hside _ ((addApexGraph_adj_castSucc_last D1 R1 _).mp hadj)
    · have hu_eq : u = w1 := Fin.ext (by have := u.isLt; simp only [w1, Fin.val_last]; omega)
      have hv_eq : v = (⟨v.val, hv⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
      rw [hu_eq, hv_eq] at hadj ⊢
      exact (hside _ ((addApexGraph_adj_last_castSucc D1 R1 _).mp hadj)).symm
    · have hu_eq : u = w1 := Fin.ext (by have := u.isLt; simp only [w1, Fin.val_last]; omega)
      have hv_eq : v = w1 := Fin.ext (by have := v.isLt; simp only [w1, Fin.val_last]; omega)
      rw [hu_eq, hv_eq] at hadj
      exact (D.loopless.irrefl _ hadj).elim
  let pStar : D.Coloring (Fin 2) := SimpleGraph.Coloring.mk pFun hpFun_valid
  have hnum_le : numColors (alg.run D pStar) ≤ 2 := hcons.consistent D hD_tree pStar
  have hc_ne : alg.run D pStar w1 ≠ alg.run D pStar w0 :=
    (hcons.valid.adj_ne hD_tree pStar h01_adj).symm
  have hcol_mem : ∀ u : Fin (m + 2),
      alg.run D pStar u = alg.run D pStar w1 ∨ alg.run D pStar u = alg.run D pStar w0 := by
    intro u
    by_contra hnot
    push Not at hnot
    have hsub : ({alg.run D pStar u, alg.run D pStar w1, alg.run D pStar w0} : Finset ℕ) ⊆
        Finset.univ.image (alg.run D pStar) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ w1)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ w0)
    have hcard := Finset.card_le_card hsub
    have h3 :
        ({alg.run D pStar u, alg.run D pStar w1, alg.run D pStar w0} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hc_ne]
    rw [← numColors_eq] at hcard
    omega
  refine ⟨alg.run D pStar w1, alg.run D pStar w0, hc_ne, fun i => ?_⟩
  have hpref : alg.run ⊥ q i = alg.run D pStar (Fin.castLE (by omega : m ≤ m + 2) i) := by
    refine alg.run_prefix_eq le_rfl (by omega) (fun a b => ?_) (fun a => ?_) i
    · have ha : Fin.castLE (by omega : m ≤ m + 2) a = a.castSucc.castSucc := Fin.ext rfl
      have hb : Fin.castLE (by omega : m ≤ m + 2) b = b.castSucc.castSucc := Fin.ext rfl
      rw [ha, hb, addApexGraph_adj_castSucc, addApexGraph_adj_castSucc]
      simp [Fin.castLE]
    · change q a = pFun (Fin.castLE (by omega : m ≤ m + 2) a)
      simp [pFun]
  rw [hpref]
  let ui : Fin (m + 2) := Fin.castLE (by omega) i
  have hui_eq : ui = i.castSucc.castSucc := Fin.ext rfl
  rcases hcol_mem ui with h1 | h0
  · split_ifs with hq
    · exact h1
    · have hq1 : q i = 1 := by generalize q i = b at hq ⊢; fin_cases b <;> simp_all
      have hadj : D.Adj ui w1 := by
        rw [hui_eq]
        exact (addApexGraph_adj_castSucc_last D1 R1 i.castSucc).mpr
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩, rfl⟩))
      exact (hcons.valid.adj_ne hD_tree pStar hadj h1).elim
  · split_ifs with hq
    · have hadj : D.Adj ui w0 := by
        rw [hui_eq]
        exact (addApexGraph_adj_castSucc D1 R1 i.castSucc (Fin.last m)).mpr
          ((addApexGraph_adj_castSucc_last _ _ i).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))
      exact (hcons.valid.adj_ne hD_tree pStar hadj h0).elim
    · exact h0

/-- Combined `P(d)` and `Q(d)` inductive state for building adversarial trees from a pool of
isolated vertices pre-colored with `c₀ ≠ c₁`. -/
private theorem build_adversarial_tree_and_family
    {alg : OnlinePredictionAlgorithm} (hvalid : alg.IsValidOnTrees) {c₀ c₁ : ℕ} (hcne : c₀ ≠ c₁) :
    ∀ d : ℕ,
      (∀ {N : ℕ} (F : SimpleGraph (Fin N)) (_hF : F.IsAcyclic) (p : Fin N → Fin 2)
        (A₀ A₁ : Finset (Fin N)),
        Disjoint A₀ A₁ → A₀.card = 2 ^ d - 1 → A₁.card = 2 ^ d - 1 →
        (∀ x ∈ A₀, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₀) →
        (∀ x ∈ A₁, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₁) →
        ∃ (F' : SimpleGraph (Fin (N + (2 ^ d - 1)))) (p' : Fin (N + (2 ^ d - 1)) → Fin 2)
          (R : Finset (Fin (N + (2 ^ d - 1)))),
          let U : Finset (Fin (N + (2 ^ d - 1))) :=
            (A₀ ∪ A₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
              Finset.univ.filter (fun z => N ≤ z.val)
          F'.IsAcyclic ∧
          (∀ a b : Fin N, F'.Adj (Fin.castLE (Nat.le_add_right _ _) a)
            (Fin.castLE (Nat.le_add_right _ _) b) ↔ F.Adj a b) ∧
          (∀ a : Fin N, p' (Fin.castLE (Nat.le_add_right _ _) a) = p a) ∧
          (∀ x : Fin N, x ∉ A₀ ∪ A₁ → ∀ y : Fin (N + (2 ^ d - 1)),
            F'.Adj (Fin.castLE (Nat.le_add_right _ _) x) y →
              ∃ y0 : Fin N, y = Fin.castLE (Nat.le_add_right _ _) y0) ∧
          (∀ x ∈ U, ∀ y, F'.Adj x y → y ∈ U) ∧
          R ⊆ U ∧ R.card = d ∧
          (∀ u ∈ U, ∃ r ∈ R, F'.Reachable u r) ∧
          (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ F'.Reachable r₁ r₂) ∧
          (∀ r ∈ R, alg.run F' p' r ≠ c₀ ∧ alg.run F' p' r ≠ c₁) ∧
          (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → alg.run F' p' r₁ ≠ alg.run F' p' r₂)) ∧
      (∀ {N : ℕ} (F : SimpleGraph (Fin N)) (_hF : F.IsAcyclic) (p : Fin N → Fin 2)
        (A₀ A₁ : Finset (Fin N)),
        Disjoint A₀ A₁ → A₀.card = 2 ^ d → A₁.card = 2 ^ d →
        (∀ x ∈ A₀, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₀) →
        (∀ x ∈ A₁, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₁) →
        ∃ (F' : SimpleGraph (Fin (N + 2 ^ d))) (p' : Fin (N + 2 ^ d) → Fin 2),
          let U : Finset (Fin (N + 2 ^ d)) :=
            (A₀ ∪ A₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
              Finset.univ.filter (fun z => N ≤ z.val)
          F'.IsAcyclic ∧
          (∀ a b : Fin N, F'.Adj (Fin.castLE (Nat.le_add_right _ _) a)
            (Fin.castLE (Nat.le_add_right _ _) b) ↔ F.Adj a b) ∧
          (∀ a : Fin N, p' (Fin.castLE (Nat.le_add_right _ _) a) = p a) ∧
          (∀ x : Fin N, x ∉ A₀ ∪ A₁ → ∀ y : Fin (N + 2 ^ d),
            F'.Adj (Fin.castLE (Nat.le_add_right _ _) x) y →
              ∃ y0 : Fin N, y = Fin.castLE (Nat.le_add_right _ _) y0) ∧
          (∀ x ∈ U, ∀ y, F'.Adj x y → y ∈ U) ∧
          (∀ x ∈ U, ∀ y ∈ U, F'.Reachable x y) ∧
          d + 3 ≤ (U.image (alg.run F' p')).card) := by
  have hQtoP : ∀ d : ℕ,
      (∀ {N : ℕ} (F : SimpleGraph (Fin N)) (_hF : F.IsAcyclic) (p : Fin N → Fin 2)
        (A₀ A₁ : Finset (Fin N)),
        Disjoint A₀ A₁ → A₀.card = 2 ^ d - 1 → A₁.card = 2 ^ d - 1 →
        (∀ x ∈ A₀, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₀) →
        (∀ x ∈ A₁, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₁) →
        ∃ (F' : SimpleGraph (Fin (N + (2 ^ d - 1)))) (p' : Fin (N + (2 ^ d - 1)) → Fin 2)
          (R : Finset (Fin (N + (2 ^ d - 1)))),
          let U : Finset (Fin (N + (2 ^ d - 1))) :=
            (A₀ ∪ A₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
              Finset.univ.filter (fun z => N ≤ z.val)
          F'.IsAcyclic ∧
          (∀ a b : Fin N, F'.Adj (Fin.castLE (Nat.le_add_right _ _) a)
            (Fin.castLE (Nat.le_add_right _ _) b) ↔ F.Adj a b) ∧
          (∀ a : Fin N, p' (Fin.castLE (Nat.le_add_right _ _) a) = p a) ∧
          (∀ x : Fin N, x ∉ A₀ ∪ A₁ → ∀ y : Fin (N + (2 ^ d - 1)),
            F'.Adj (Fin.castLE (Nat.le_add_right _ _) x) y →
              ∃ y0 : Fin N, y = Fin.castLE (Nat.le_add_right _ _) y0) ∧
          (∀ x ∈ U, ∀ y, F'.Adj x y → y ∈ U) ∧
          R ⊆ U ∧ R.card = d ∧
          (∀ u ∈ U, ∃ r ∈ R, F'.Reachable u r) ∧
          (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ F'.Reachable r₁ r₂) ∧
          (∀ r ∈ R, alg.run F' p' r ≠ c₀ ∧ alg.run F' p' r ≠ c₁) ∧
          (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → alg.run F' p' r₁ ≠ alg.run F' p' r₂)) →
      (∀ {N : ℕ} (F : SimpleGraph (Fin N)) (_hF : F.IsAcyclic) (p : Fin N → Fin 2)
        (A₀ A₁ : Finset (Fin N)),
        Disjoint A₀ A₁ → A₀.card = 2 ^ d → A₁.card = 2 ^ d →
        (∀ x ∈ A₀, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₀) →
        (∀ x ∈ A₁, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₁) →
        ∃ (F' : SimpleGraph (Fin (N + 2 ^ d))) (p' : Fin (N + 2 ^ d) → Fin 2),
          let U : Finset (Fin (N + 2 ^ d)) :=
            (A₀ ∪ A₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
              Finset.univ.filter (fun z => N ≤ z.val)
          F'.IsAcyclic ∧
          (∀ a b : Fin N, F'.Adj (Fin.castLE (Nat.le_add_right _ _) a)
            (Fin.castLE (Nat.le_add_right _ _) b) ↔ F.Adj a b) ∧
          (∀ a : Fin N, p' (Fin.castLE (Nat.le_add_right _ _) a) = p a) ∧
          (∀ x : Fin N, x ∉ A₀ ∪ A₁ → ∀ y : Fin (N + 2 ^ d),
            F'.Adj (Fin.castLE (Nat.le_add_right _ _) x) y →
              ∃ y0 : Fin N, y = Fin.castLE (Nat.le_add_right _ _) y0) ∧
          (∀ x ∈ U, ∀ y, F'.Adj x y → y ∈ U) ∧
          (∀ x ∈ U, ∀ y ∈ U, F'.Reachable x y) ∧
          d + 3 ≤ (U.image (alg.run F' p')).card) := by
    intro d hQd N F hF p A₀ A₁ hdisj hA₀ hA₁ hiso₀ hiso₁
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A₀.card)
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
    let B₀ := A₀.erase a₀
    let B₁ := A₁.erase a₁
    have hB₀_card : B₀.card = 2 ^ d - 1 := by rw [Finset.card_erase_of_mem ha₀, hA₀]
    have hB₁_card : B₁.card = 2 ^ d - 1 := by rw [Finset.card_erase_of_mem ha₁, hA₁]
    have hB_disj : Disjoint B₀ B₁ :=
      Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj
    obtain ⟨F₁, p₁, R, hF₁_acyc, hF₁_adj, hF₁_p, hF₁_out, hF₁_closed, hR_sub, hR_card,
      hR_reach, hR_disj, hR_ne01, hR_inj⟩ :=
      hQd F hF p B₀ B₁ hB_disj hB₀_card hB₁_card
        (fun x hx => hiso₀ x (Finset.mem_of_mem_erase hx))
        (fun x hx => hiso₁ x (Finset.mem_of_mem_erase hx))
    let M := N + (2 ^ d - 1)
    have hM1 : M + 1 = N + 2 ^ d := by omega
    let a₀' : Fin M := Fin.castLE (by omega) a₀
    let a₁' : Fin M := Fin.castLE (by omega) a₁
    have ha₀_not_B : a₀ ∉ B₀ ∪ B₁ := by
      simp only [Finset.mem_union, B₀, B₁, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h => (h rfl).elim, fun _ h => Finset.disjoint_left.mp hdisj ha₀ h⟩
    have ha₁_not_B : a₁ ∉ B₀ ∪ B₁ := by
      simp only [Finset.mem_union, B₀, B₁, Finset.mem_erase, not_or, not_and]
      exact ⟨fun _ h => Finset.disjoint_right.mp hdisj ha₁ h, fun h => (h rfl).elim⟩
    have ha₀_iso₁ : ∀ y : Fin M, ¬ F₁.Adj a₀' y := by
      intro y hadj
      obtain ⟨y0, rfl⟩ := hF₁_out a₀ ha₀_not_B y hadj
      exact (hiso₀ a₀ ha₀).1 y0 ((hF₁_adj a₀ y0).mp hadj)
    have ha₁_iso₁ : ∀ y : Fin M, ¬ F₁.Adj a₁' y := by
      intro y hadj
      obtain ⟨y0, rfl⟩ := hF₁_out a₁ ha₁_not_B y hadj
      exact (hiso₁ a₁ ha₁).1 y0 ((hF₁_adj a₁ y0).mp hadj)
    let R' : Finset (Fin M) := insert a₀' (insert a₁' R)
    have hR'_disj : ∀ x ∈ R', ∀ y ∈ R', x ≠ y → ¬ F₁.Reachable x y := by
      intro x hx y hy hne hreach
      obtain ⟨q⟩ := hreach
      cases q with
      | nil => exact hne rfl
      | @cons x z y hadj rest =>
        simp only [R', Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hxR
        · exact ha₀_iso₁ z hadj
        · exact ha₁_iso₁ z hadj
        · rcases hy with rfl | rfl | hyR
          · cases (SimpleGraph.Walk.cons hadj rest).reverse with
            | nil => exact hne rfl
            | cons hadj' _ => exact ha₀_iso₁ _ hadj'
          · cases (SimpleGraph.Walk.cons hadj rest).reverse with
            | nil => exact hne rfl
            | cons hadj' _ => exact ha₁_iso₁ _ hadj'
          · exact hR_disj x hxR y hyR hne (SimpleGraph.Walk.cons hadj rest).reachable
    let F₂_raw : SimpleGraph (Fin (M + 1)) := addApexGraph F₁ R'
    have hF₂_raw_acyc : F₂_raw.IsAcyclic := isAcyclic_addApexGraph hF₁_acyc R' hR'_disj
    let eCast : Fin (N + 2 ^ d) ≃ Fin (M + 1) := finCongr hM1.symm
    let F' : SimpleGraph (Fin (N + 2 ^ d)) := F₂_raw.comap eCast
    let p' : Fin (N + 2 ^ d) → Fin 2 := fun z =>
      if hz : z.val < M then p₁ ⟨z.val, hz⟩ else 0
    have hF'_acyc : F'.IsAcyclic := hF₂_raw_acyc.comap
      ⟨eCast, fun hadj => hadj⟩ eCast.injective
    have hF'_adj1 : ∀ a b : Fin M,
        F'.Adj (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) ↔ F₁.Adj a b := by
      intro a b
      have ha : eCast (Fin.castLE (by omega) a) = a.castSucc := Fin.ext rfl
      have hb : eCast (Fin.castLE (by omega) b) = b.castSucc := Fin.ext rfl
      simp only [F', SimpleGraph.comap_adj, ha, hb, F₂_raw, addApexGraph_adj_castSucc]
    have hF'_adj : ∀ a b : Fin N,
        F'.Adj (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) ↔ F.Adj a b := by
      intro a b
      have h1 := hF'_adj1 (Fin.castLE (by omega) a) (Fin.castLE (by omega) b)
      rw [hF₁_adj] at h1
      simpa using h1
    have hF'_p1 : ∀ a : Fin M, p' (Fin.castLE (by omega) a) = p₁ a := by
      intro a; simp [p']
    have hF'_p : ∀ a : Fin N, p' (Fin.castLE (by omega) a) = p a := by
      intro a
      have h1 := hF'_p1 (Fin.castLE (by omega) a)
      rw [hF₁_p] at h1
      simpa using h1
    let U : Finset (Fin (N + 2 ^ d)) :=
      (A₀ ∪ A₁).image (Fin.castLE (by omega)) ∪ Finset.univ.filter (fun z => N ≤ z.val)
    let w : Fin (N + 2 ^ d) := ⟨M, by omega⟩
    have hw_cast : eCast w = Fin.last M := Fin.ext rfl
    have hw_U : w ∈ U := by
      simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, w]
      right; omega
    have h_adj_w : ∀ r : Fin M, F'.Adj (Fin.castLE (by omega) r) w ↔ r ∈ R' := by
      intro r
      have hr : eCast (Fin.castLE (by omega) r) = r.castSucc := Fin.ext rfl
      simp only [F', SimpleGraph.comap_adj, hr, hw_cast, F₂_raw, addApexGraph_adj_castSucc_last]
    have hR'_in_U : ∀ r ∈ R', Fin.castLE (by omega : M ≤ N + 2 ^ d) r ∈ U := by
      intro r hr
      simp only [R', Finset.mem_insert] at hr
      simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases hr with rfl | rfl | hrR
      · left; exact ⟨a₀, Or.inl ha₀, Fin.ext rfl⟩
      · left; exact ⟨a₁, Or.inr ha₁, Fin.ext rfl⟩
      · have hU1 := hR_sub hrR
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hU1
        rcases hU1 with ⟨x, hxB, rfl⟩ | hge
        · left
          refine ⟨x, ?_, Fin.ext rfl⟩
          rcases hxB with hx0 | hx1
          · exact Or.inl (Finset.mem_of_mem_erase hx0)
          · exact Or.inr (Finset.mem_of_mem_erase hx1)
        · right; simpa using hge
    have hF'_out : ∀ x : Fin N, x ∉ A₀ ∪ A₁ → ∀ y : Fin (N + 2 ^ d),
        F'.Adj (Fin.castLE (by omega) x) y → ∃ y0 : Fin N, y = Fin.castLE (by omega) y0 := by
      intro x hx y hadj
      have hxM : x.val < M := by have := x.isLt; omega
      by_cases hyM : y.val < M
      · have hy_eq : y = Fin.castLE (by omega) (⟨y.val, hyM⟩ : Fin M) := Fin.ext rfl
        have hadj' : F'.Adj (Fin.castLE (by omega : M ≤ N + 2 ^ d) (Fin.castLE (by omega) x))
            (Fin.castLE (by omega : M ≤ N + 2 ^ d) ⟨y.val, hyM⟩) := by
          have hx_eq : Fin.castLE (by omega : N ≤ N + 2 ^ d) x =
              Fin.castLE (by omega : M ≤ N + 2 ^ d) (Fin.castLE (by omega) x) := Fin.ext rfl
          rwa [← hx_eq, ← hy_eq]
        have hadj1 : F₁.Adj (Fin.castLE (by omega) x) ⟨y.val, hyM⟩ := (hF'_adj1 _ _).mp hadj'
        have hx_not_B : x ∉ B₀ ∪ B₁ := fun h => hx (by
          rcases Finset.mem_union.mp h with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h0)
          · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h1))
        obtain ⟨y0, hy0⟩ := hF₁_out x hx_not_B ⟨y.val, hyM⟩ hadj1
        exact ⟨y0, Fin.ext (by simpa [Fin.ext_iff] using hy0)⟩
      · have hyw : y = w := Fin.ext (by have := y.isLt; simp only [w]; omega)
        have hadj' : F'.Adj (Fin.castLE (by omega : M ≤ N + 2 ^ d) ⟨x.val, hxM⟩) w := by
          have hx_eq : Fin.castLE (by omega : N ≤ N + 2 ^ d) x =
              Fin.castLE (by omega : M ≤ N + 2 ^ d) ⟨x.val, hxM⟩ := Fin.ext rfl
          rwa [← hx_eq, ← hyw]
        have hxR' : (⟨x.val, hxM⟩ : Fin M) ∈ R' := (h_adj_w _).mp hadj'
        have hxU : Fin.castLE (by omega : M ≤ N + 2 ^ d) ⟨x.val, hxM⟩ ∈ U := hR'_in_U _ hxR'
        simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxU
        rcases hxU with ⟨z, hzA, hz⟩ | hge
        · have : z = x := Fin.ext (by simpa [Fin.ext_iff] using hz)
          exact (hx (this ▸ Finset.mem_union.mpr hzA)).elim
        · have := x.isLt; simp at hge; omega
    have hF'_closed : ∀ x ∈ U, ∀ y, F'.Adj x y → y ∈ U := by
      intro x hx y hadj
      by_cases hyM : y.val < M
      · have hy_eq : y = Fin.castLE (by omega) (⟨y.val, hyM⟩ : Fin M) := Fin.ext rfl
        by_cases hxM : x.val < M
        · have hx_eq : x = Fin.castLE (by omega) (⟨x.val, hxM⟩ : Fin M) := Fin.ext rfl
          have hadj1 : F₁.Adj ⟨x.val, hxM⟩ ⟨y.val, hyM⟩ := by
            have h' : F'.Adj (Fin.castLE (by omega : M ≤ N + 2 ^ d) ⟨x.val, hxM⟩)
                (Fin.castLE (by omega : M ≤ N + 2 ^ d) ⟨y.val, hyM⟩) := by
              rwa [← hx_eq, ← hy_eq]
            exact (hF'_adj1 _ _).mp h'
          simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          rcases hx with ⟨z, hzA, hzx⟩ | hge
          · have hzx' : (⟨x.val, hxM⟩ : Fin M) = Fin.castLE (by omega) z :=
              Fin.ext (by simpa [Fin.ext_iff] using hzx.symm)
            rw [hzx'] at hadj1
            by_cases hza0 : z = a₀
            · subst hza0; exact (ha₀_iso₁ ⟨y.val, hyM⟩ hadj1).elim
            · by_cases hza1 : z = a₁
              · subst hza1; exact (ha₁_iso₁ ⟨y.val, hyM⟩ hadj1).elim
              · have hzB : z ∈ B₀ ∪ B₁ := by
                  rcases hzA with h0 | h1
                  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hza0, h0⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hza1, h1⟩)
                have hxU1 : Fin.castLE (Nat.le_add_right N (2 ^ d - 1)) z ∈
                    (B₀ ∪ B₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
                      Finset.univ.filter (fun t : Fin M => N ≤ t.val) :=
                  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hzB, rfl⟩)
                have hyU1 := hF₁_closed _ hxU1 ⟨y.val, hyM⟩ hadj1
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hyU1
                simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                rcases hyU1 with ⟨t, htB, hty⟩ | hge'
                · left
                  refine ⟨t, ?_, Fin.ext (by simpa [Fin.ext_iff] using hty)⟩
                  rcases htB with h0 | h1
                  · exact Or.inl (Finset.mem_of_mem_erase h0)
                  · exact Or.inr (Finset.mem_of_mem_erase h1)
                · right; simpa using hge'
          · have hxU1 : (⟨x.val, hxM⟩ : Fin M) ∈
                (B₀ ∪ B₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
                  Finset.univ.filter (fun t : Fin M => N ≤ t.val) :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
            have hyU1 := hF₁_closed _ hxU1 ⟨y.val, hyM⟩ hadj1
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and] at hyU1
            simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and]
            rcases hyU1 with ⟨t, htB, hty⟩ | hge'
            · left
              refine ⟨t, ?_, Fin.ext (by simpa [Fin.ext_iff] using hty)⟩
              rcases htB with h0 | h1
              · exact Or.inl (Finset.mem_of_mem_erase h0)
              · exact Or.inr (Finset.mem_of_mem_erase h1)
            · right; simpa using hge'
        · have hxw : x = w := Fin.ext (by have := x.isLt; simp only [w]; omega)
          have hadj' : F'.Adj (Fin.castLE (by omega : M ≤ N + 2 ^ d) ⟨y.val, hyM⟩) w := by
            rw [← hxw, ← hy_eq]; exact hadj.symm
          have hyR' : (⟨y.val, hyM⟩ : Fin M) ∈ R' := (h_adj_w _).mp hadj'
          rw [hy_eq]
          exact hR'_in_U ⟨y.val, hyM⟩ hyR'
      · simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        right; omega
    have hreach_w : ∀ x ∈ U, F'.Reachable x w := by
      intro x hx
      by_cases hxM : x.val < M
      · let liftF : F₁ →g F' :=
          { toFun := Fin.castLE (by omega)
            map_rel' := fun hadj => (hF'_adj1 _ _).mpr hadj }
        simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx
        rcases hx with ⟨z, hzA, hzx⟩ | hge
        · rw [← hzx]
          by_cases hza0 : z = a₀
          · rw [hza0]
            have : Fin.castLE (by omega : N ≤ N + 2 ^ d) a₀ =
                Fin.castLE (by omega : M ≤ N + 2 ^ d) a₀' := Fin.ext rfl
            rw [this]
            exact ((h_adj_w a₀').mpr (Finset.mem_insert_self _ _)).reachable
          · by_cases hza1 : z = a₁
            · rw [hza1]
              have : Fin.castLE (by omega : N ≤ N + 2 ^ d) a₁ =
                  Fin.castLE (by omega : M ≤ N + 2 ^ d) a₁' := Fin.ext rfl
              rw [this]
              exact ((h_adj_w a₁').mpr
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).reachable
            · have hzB : z ∈ B₀ ∪ B₁ := by
                rcases hzA with h0 | h1
                · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hza0, h0⟩)
                · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hza1, h1⟩)
              have hxU1 : Fin.castLE (Nat.le_add_right N (2 ^ d - 1)) z ∈
                  (B₀ ∪ B₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
                    Finset.univ.filter (fun t : Fin M => N ≤ t.val) :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hzB, rfl⟩)
              obtain ⟨r, hrR, hreach1⟩ := hR_reach _ hxU1
              have hx_eq : Fin.castLE (by omega : N ≤ N + 2 ^ d) z =
                  liftF (Fin.castLE (Nat.le_add_right N (2 ^ d - 1)) z) := Fin.ext rfl
              rw [hx_eq]
              exact (hreach1.map liftF).trans ((h_adj_w r).mpr
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrR))).reachable
        · have hxU1 : (⟨x.val, hxM⟩ : Fin M) ∈
              (B₀ ∪ B₁).image (Fin.castLE (Nat.le_add_right _ _)) ∪
                Finset.univ.filter (fun t : Fin M => N ≤ t.val) :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          obtain ⟨r, hrR, hreach1⟩ := hR_reach _ hxU1
          have hx_eq : x = liftF ⟨x.val, hxM⟩ := Fin.ext rfl
          rw [hx_eq]
          exact (hreach1.map liftF).trans ((h_adj_w r).mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrR))).reachable
      · have hxw : x = w := Fin.ext (by have := x.isLt; simp only [w]; omega)
        rw [hxw]
    have hrun_pref : ∀ a : Fin M,
        alg.run F' p' (Fin.castLE (by omega) a) = alg.run F₁ p₁ a := fun a =>
      (alg.run_prefix_eq le_rfl (by omega : M ≤ N + 2 ^ d)
        (fun x y => (hF'_adj1 x y).symm) (fun x => (hF'_p1 x).symm) a).symm
    have hrun_pref0 : ∀ a : Fin N,
        alg.run F' p' (Fin.castLE (by omega) a) = alg.run F p a := fun a =>
      (alg.run_prefix_eq le_rfl (by omega : N ≤ N + 2 ^ d)
        (fun x y => (hF'_adj x y).symm) (fun x => (hF'_p x).symm) a).symm
    have hcol_a0 : alg.run F' p' (Fin.castLE (by omega) a₀') = c₀ := by
      have : Fin.castLE (by omega : M ≤ N + 2 ^ d) a₀' = Fin.castLE (by omega) a₀ := Fin.ext rfl
      rw [this, hrun_pref0 a₀]
      exact (hiso₀ a₀ ha₀).2
    have hcol_a1 : alg.run F' p' (Fin.castLE (by omega) a₁') = c₁ := by
      have : Fin.castLE (by omega : M ≤ N + 2 ^ d) a₁' = Fin.castLE (by omega) a₁ := Fin.ext rfl
      rw [this, hrun_pref0 a₁]
      exact (hiso₁ a₁ ha₁).2
    have hw_ne_r : ∀ r ∈ R', alg.run F' p' w ≠ alg.run F' p' (Fin.castLE (by omega) r) :=
      fun r hr => (hvalid.valid_on_acyclic hF'_acyc p' ((h_adj_w r).mpr hr)).symm
    let S_cols : Finset ℕ :=
      insert (alg.run F' p' w) (insert c₀ (insert c₁ (R.image (alg.run F₁ p₁))))
    have hS_sub : S_cols ⊆ U.image (alg.run F' p') := by
      intro c hc
      simp only [S_cols, Finset.mem_insert, Finset.mem_image] at hc
      rcases hc with rfl | rfl | rfl | ⟨r, hrR, rfl⟩
      · exact Finset.mem_image_of_mem _ hw_U
      · exact Finset.mem_image.mpr ⟨Fin.castLE (by omega) a₀',
          hR'_in_U a₀' (Finset.mem_insert_self _ _), hcol_a0⟩
      · exact Finset.mem_image.mpr ⟨Fin.castLE (by omega) a₁',
          hR'_in_U a₁' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hcol_a1⟩
      · exact Finset.mem_image.mpr ⟨Fin.castLE (by omega) r,
          hR'_in_U r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrR)), hrun_pref r⟩
    have hR_img_card : (R.image (alg.run F₁ p₁)).card = d := by
      rw [Finset.card_image_of_injOn (fun x hx y hy hxy => by
        by_contra hne; exact hR_inj x hx y hy hne hxy), hR_card]
    have hc1_not : c₁ ∉ R.image (alg.run F₁ p₁) := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨r, hr, hrc⟩
      exact (hR_ne01 r hr).2 hrc
    have hc0_not : c₀ ∉ insert c₁ (R.image (alg.run F₁ p₁)) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨hcne, fun r hr hrc => (hR_ne01 r hr).1 hrc⟩
    have hw_not : alg.run F' p' w ∉ insert c₀ (insert c₁ (R.image (alg.run F₁ p₁))) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨?_, ?_, fun r hr hrc => ?_⟩
      · rw [← hcol_a0]; exact hw_ne_r a₀' (Finset.mem_insert_self _ _)
      · rw [← hcol_a1]; exact hw_ne_r a₁' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact hw_ne_r r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
          (by rw [hrun_pref r, hrc])
    have hS_card : S_cols.card = d + 3 := by
      dsimp [S_cols]
      rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hc0_not,
        Finset.card_insert_of_notMem hc1_not, hR_img_card]
    exact ⟨F', p', hF'_acyc, hF'_adj, hF'_p, hF'_out, hF'_closed,
      fun x hx y hy => (hreach_w x hx).trans (hreach_w y hy).symm,
      by rw [← hS_card]; exact Finset.card_le_card hS_sub⟩
  intro d
  induction d with
  | zero =>
    have hQ0 :
        ∀ {N : ℕ} (F : SimpleGraph (Fin N)) (_hF : F.IsAcyclic) (p : Fin N → Fin 2)
          (A₀ A₁ : Finset (Fin N)),
          Disjoint A₀ A₁ → A₀.card = 2 ^ 0 - 1 → A₁.card = 2 ^ 0 - 1 →
          (∀ x ∈ A₀, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₀) →
          (∀ x ∈ A₁, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₁) →
          ∃ (F' : SimpleGraph (Fin (N + (2 ^ 0 - 1)))) (p' : Fin (N + (2 ^ 0 - 1)) → Fin 2)
            (R : Finset (Fin (N + (2 ^ 0 - 1)))),
            let U : Finset (Fin (N + (2 ^ 0 - 1))) :=
              (A₀ ∪ A₁).image (Fin.castLE (by omega)) ∪
                Finset.univ.filter (fun z => N ≤ z.val)
            F'.IsAcyclic ∧
            (∀ a b : Fin N, F'.Adj (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) ↔
              F.Adj a b) ∧
            (∀ a : Fin N, p' (Fin.castLE (by omega) a) = p a) ∧
            (∀ x : Fin N, x ∉ A₀ ∪ A₁ → ∀ y : Fin (N + (2 ^ 0 - 1)),
              F'.Adj (Fin.castLE (by omega) x) y → ∃ y0 : Fin N, y = Fin.castLE (by omega) y0) ∧
            (∀ x ∈ U, ∀ y, F'.Adj x y → y ∈ U) ∧
            R ⊆ U ∧ R.card = 0 ∧
            (∀ u ∈ U, ∃ r ∈ R, F'.Reachable u r) ∧
            (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ F'.Reachable r₁ r₂) ∧
            (∀ r ∈ R, alg.run F' p' r ≠ c₀ ∧ alg.run F' p' r ≠ c₁) ∧
            (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → alg.run F' p' r₁ ≠ alg.run F' p' r₂) := by
      intro N F hF p A₀ A₁ _ hA₀ hA₁ _ _
      have hA0e : A₀ = ∅ := Finset.card_eq_zero.mp hA₀
      have hA1e : A₁ = ∅ := Finset.card_eq_zero.mp hA₁
      subst hA0e hA1e
      refine ⟨F, p, ∅, hF, fun _ _ => Iff.rfl, fun _ => rfl,
        fun _ _ y _ => ⟨y, rfl⟩, ?_, Finset.empty_subset _, rfl, ?_, by simp, by simp, by simp⟩
      · intro x hx
        simp only [Finset.empty_union, Finset.image_empty,
          Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have := x.isLt; omega
      · intro u hu
        simp only [Finset.empty_union, Finset.image_empty,
          Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have := u.isLt; omega
    exact ⟨hQ0, hQtoP 0 hQ0⟩
  | succ d ih =>
    rcases ih with ⟨hQd, hPd⟩
    have hQsucc :
        ∀ {N : ℕ} (F : SimpleGraph (Fin N)) (_hF : F.IsAcyclic) (p : Fin N → Fin 2)
          (A₀ A₁ : Finset (Fin N)),
          Disjoint A₀ A₁ → A₀.card = 2 ^ (d + 1) - 1 → A₁.card = 2 ^ (d + 1) - 1 →
          (∀ x ∈ A₀, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₀) →
          (∀ x ∈ A₁, (∀ y, ¬ F.Adj x y) ∧ alg.run F p x = c₁) →
          ∃ (F' : SimpleGraph (Fin (N + (2 ^ (d + 1) - 1))))
            (p' : Fin (N + (2 ^ (d + 1) - 1)) → Fin 2)
            (R : Finset (Fin (N + (2 ^ (d + 1) - 1)))),
            let U : Finset (Fin (N + (2 ^ (d + 1) - 1))) :=
              (A₀ ∪ A₁).image (Fin.castLE (by omega)) ∪
                Finset.univ.filter (fun z => N ≤ z.val)
            F'.IsAcyclic ∧
            (∀ a b : Fin N, F'.Adj (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) ↔
              F.Adj a b) ∧
            (∀ a : Fin N, p' (Fin.castLE (by omega) a) = p a) ∧
            (∀ x : Fin N, x ∉ A₀ ∪ A₁ → ∀ y : Fin (N + (2 ^ (d + 1) - 1)),
              F'.Adj (Fin.castLE (by omega) x) y → ∃ y0 : Fin N, y = Fin.castLE (by omega) y0) ∧
            (∀ x ∈ U, ∀ y, F'.Adj x y → y ∈ U) ∧
            R ⊆ U ∧ R.card = d + 1 ∧
            (∀ u ∈ U, ∃ r ∈ R, F'.Reachable u r) ∧
            (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ F'.Reachable r₁ r₂) ∧
            (∀ r ∈ R, alg.run F' p' r ≠ c₀ ∧ alg.run F' p' r ≠ c₁) ∧
            (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → alg.run F' p' r₁ ≠ alg.run F' p' r₂) := by
      intro N F hF p A₀ A₁ hdisj hA₀ hA₁ hiso₀ hiso₁
      have hpow_ge : 2 ^ d - 1 ≤ 2 ^ (d + 1) - 1 := by
        have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega
      obtain ⟨B₀, hB₀_sub, hB₀_card⟩ :=
        Finset.exists_subset_card_eq (by omega : 2 ^ d - 1 ≤ A₀.card)
      obtain ⟨B₁, hB₁_sub, hB₁_card⟩ :=
        Finset.exists_subset_card_eq (by omega : 2 ^ d - 1 ≤ A₁.card)
      let C₀ := A₀ \ B₀
      let C₁ := A₁ \ B₁
      have hC₀_card : C₀.card = 2 ^ d := by
        rw [Finset.card_sdiff_of_subset hB₀_sub, hA₀, hB₀_card, pow_succ]
        have := Nat.one_le_two_pow (n := d); omega
      have hC₁_card : C₁.card = 2 ^ d := by
        rw [Finset.card_sdiff_of_subset hB₁_sub, hA₁, hB₁_card, pow_succ]
        have := Nat.one_le_two_pow (n := d); omega
      obtain ⟨F₁, p₁, R₁, hF₁_acyc, hF₁_adj, hF₁_p, hF₁_out, hF₁_closed, hR₁_sub, hR₁_card,
        hR₁_reach, hR₁_disj, hR₁_ne01, hR₁_inj⟩ :=
        hQd F hF p B₀ B₁ (Disjoint.mono hB₀_sub hB₁_sub hdisj) hB₀_card hB₁_card
          (fun x hx => hiso₀ x (hB₀_sub hx)) (fun x hx => hiso₁ x (hB₁_sub hx))
      let M := N + (2 ^ d - 1)
      have hM_add : M + 2 ^ d = N + (2 ^ (d + 1) - 1) := by
        have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega
      let C₀' : Finset (Fin M) := C₀.image (Fin.castLE (by omega))
      let C₁' : Finset (Fin M) := C₁.image (Fin.castLE (by omega))
      have hinj_NM : Function.Injective (Fin.castLE (by omega : N ≤ M)) :=
        fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)
      have hC₀'_card : C₀'.card = 2 ^ d := by
        rw [Finset.card_image_of_injective _ hinj_NM, hC₀_card]
      have hC₁'_card : C₁'.card = 2 ^ d := by
        rw [Finset.card_image_of_injective _ hinj_NM, hC₁_card]
      have hC'_disj : Disjoint C₀' C₁' := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx0 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hx1 with ⟨b, hb, hab⟩
        have hab' : a = b := hinj_NM hab.symm
        subst hab'
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1
      have hrun_01 : ∀ a : Fin N, alg.run F₁ p₁ (Fin.castLE (by omega) a) = alg.run F p a :=
        fun a => (alg.run_prefix_eq le_rfl (by omega : N ≤ M)
          (fun x y => (hF₁_adj x y).symm) (fun x => (hF₁_p x).symm) a).symm
      have hC₀'_iso : ∀ x ∈ C₀', (∀ y, ¬ F₁.Adj x y) ∧ alg.run F₁ p₁ x = c₀ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        have haA : a ∈ A₀ := (Finset.mem_sdiff.mp ha).1
        have ha_notB : a ∉ B₀ ∪ B₁ := by
          simp only [Finset.mem_union, not_or]
          exact ⟨(Finset.mem_sdiff.mp ha).2,
            fun h => Finset.disjoint_left.mp hdisj haA (hB₁_sub h)⟩
        refine ⟨fun y hadj => ?_, by rw [hrun_01 a]; exact (hiso₀ a haA).2⟩
        obtain ⟨y0, rfl⟩ := hF₁_out a ha_notB y hadj
        exact (hiso₀ a haA).1 y0 ((hF₁_adj a y0).mp hadj)
      have hC₁'_iso : ∀ x ∈ C₁', (∀ y, ¬ F₁.Adj x y) ∧ alg.run F₁ p₁ x = c₁ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        have haA : a ∈ A₁ := (Finset.mem_sdiff.mp ha).1
        have ha_notB : a ∉ B₀ ∪ B₁ := by
          simp only [Finset.mem_union, not_or]
          exact ⟨fun h => Finset.disjoint_right.mp hdisj haA (hB₀_sub h),
            (Finset.mem_sdiff.mp ha).2⟩
        refine ⟨fun y hadj => ?_, by rw [hrun_01 a]; exact (hiso₁ a haA).2⟩
        obtain ⟨y0, rfl⟩ := hF₁_out a ha_notB y hadj
        exact (hiso₁ a haA).1 y0 ((hF₁_adj a y0).mp hadj)
      obtain ⟨F₂_raw, p₂_raw, hF₂_acyc, hF₂_adj, hF₂_p, hF₂_out, hF₂_closed, hF₂_conn, hF₂_cols⟩ :=
        hPd F₁ hF₁_acyc p₁ C₀' C₁' hC'_disj hC₀'_card hC₁'_card hC₀'_iso hC₁'_iso
      let eCast : Fin (N + (2 ^ (d + 1) - 1)) ≃ Fin (M + 2 ^ d) := finCongr hM_add.symm
      let F' : SimpleGraph (Fin (N + (2 ^ (d + 1) - 1))) := F₂_raw.comap eCast
      let p' : Fin (N + (2 ^ (d + 1) - 1)) → Fin 2 := fun z => p₂_raw (eCast z)
      have hF'_acyc : F'.IsAcyclic :=
        hF₂_acyc.comap ⟨eCast, fun hadj => hadj⟩ eCast.injective
      have hF'_adj1 : ∀ a b : Fin M,
          F'.Adj (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) ↔ F₁.Adj a b := by
        intro a b
        have ha : eCast (Fin.castLE (by omega) a) = Fin.castLE (by omega) a := Fin.ext rfl
        have hb : eCast (Fin.castLE (by omega) b) = Fin.castLE (by omega) b := Fin.ext rfl
        simp only [F', SimpleGraph.comap_adj, ha, hb, hF₂_adj]
      have hF'_adj0 : ∀ a b : Fin N,
          F'.Adj (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) ↔ F.Adj a b := by
        intro a b
        have h1 := hF'_adj1 (Fin.castLE (by omega) a) (Fin.castLE (by omega) b)
        rw [hF₁_adj] at h1
        simpa using h1
      have hF'_p1 : ∀ a : Fin M, p' (Fin.castLE (by omega) a) = p₁ a := by
        intro a
        have ha : eCast (Fin.castLE (by omega) a) = Fin.castLE (by omega) a := Fin.ext rfl
        simp only [p', ha, hF₂_p]
      have hF'_p0 : ∀ a : Fin N, p' (Fin.castLE (by omega) a) = p a := by
        intro a
        have h1 := hF'_p1 (Fin.castLE (by omega) a)
        rw [hF₁_p] at h1
        simpa using h1
      have hrun_cast : ∀ z : Fin (N + (2 ^ (d + 1) - 1)),
          alg.run F' p' z = alg.run F₂_raw p₂_raw (eCast z) := by
        intro z
        have hEq := alg.run_prefix_eq (n₁ := N + (2 ^ (d + 1) - 1)) (n₂ := M + 2 ^ d)
          (m := N + (2 ^ (d + 1) - 1)) le_rfl (by omega)
          (G₁ := F') (G₂ := F₂_raw) (p₁ := p') (p₂ := p₂_raw)
          (fun a b => by
            have ha : eCast a = Fin.castLE (by omega) a := Fin.ext rfl
            have hb : eCast b = Fin.castLE (by omega) b := Fin.ext rfl
            simp [F', ha, hb])
          (fun a => by
            have ha : eCast a = Fin.castLE (by omega) a := Fin.ext rfl
            simp [p', ha]) z
        have hz : Fin.castLE (by omega : N + (2 ^ (d + 1) - 1) ≤ M + 2 ^ d) z = eCast z :=
          Fin.ext rfl
        simpa [hz] using hEq
      have hrun_12 : ∀ a : Fin M,
          alg.run F' p' (Fin.castLE (by omega) a) = alg.run F₁ p₁ a := fun a =>
        (alg.run_prefix_eq le_rfl (by omega : M ≤ N + (2 ^ (d + 1) - 1))
          (fun x y => (hF'_adj1 x y).symm) (fun x => (hF'_p1 x).symm) a).symm
      let U₁ : Finset (Fin M) :=
        (B₀ ∪ B₁).image (Fin.castLE (by omega)) ∪ Finset.univ.filter (fun z : Fin M => N ≤ z.val)
      let U₂_raw : Finset (Fin (M + 2 ^ d)) :=
        (C₀' ∪ C₁').image (Fin.castLE (by omega)) ∪
          Finset.univ.filter (fun z : Fin (M + 2 ^ d) => M ≤ z.val)
      let U₁' : Finset (Fin (N + (2 ^ (d + 1) - 1))) := U₁.image (Fin.castLE (by omega))
      let U₂' : Finset (Fin (N + (2 ^ (d + 1) - 1))) := U₂_raw.image eCast.symm
      have hU_union : U₁' ∪ U₂' =
          (A₀ ∪ A₁).image (Fin.castLE (by omega)) ∪
            Finset.univ.filter (fun z : Fin (N + (2 ^ (d + 1) - 1)) => N ≤ z.val) := by
        ext z
        simp only [U₁', U₁, U₂', U₂_raw, C₀', C₁', Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, eCast]
        constructor
        · rintro (⟨y, ⟨a, haB, rfl⟩ | hge, rfl⟩ |
              ⟨y, ⟨x, ⟨a, haC, rfl⟩ | ⟨a, haC, rfl⟩, rfl⟩ | hge, rfl⟩)
          · left
            refine ⟨a, ?_, Fin.ext rfl⟩
            rcases haB with h0 | h1
            · exact Or.inl (hB₀_sub h0)
            · exact Or.inr (hB₁_sub h1)
          · right; simpa using hge
          · left; exact ⟨a, Or.inl (Finset.mem_sdiff.mp haC).1, Fin.ext rfl⟩
          · left; exact ⟨a, Or.inr (Finset.mem_sdiff.mp haC).1, Fin.ext rfl⟩
          · right; simp only [finCongr_symm, finCongr_apply, Fin.val_cast] at *; omega
        · rintro (⟨a, haA, rfl⟩ | hge)
          · rcases haA with ha0 | ha1
            · by_cases haB : a ∈ B₀
              · left
                exact ⟨Fin.castLE (by omega) a, Or.inl ⟨a, Or.inl haB, rfl⟩,
                  Fin.ext rfl⟩
              · right
                refine ⟨Fin.castLE (by omega) (Fin.castLE (by omega) a),
                  Or.inl ⟨Fin.castLE (by omega) a,
                    Or.inl ⟨a, Finset.mem_sdiff.mpr ⟨ha0, haB⟩, rfl⟩, rfl⟩, Fin.ext rfl⟩
            · by_cases haB : a ∈ B₁
              · left
                exact ⟨Fin.castLE (by omega) a, Or.inl ⟨a, Or.inr haB, rfl⟩,
                  Fin.ext rfl⟩
              · right
                refine ⟨Fin.castLE (by omega) (Fin.castLE (by omega) a),
                  Or.inl ⟨Fin.castLE (by omega) a,
                    Or.inr ⟨a, Finset.mem_sdiff.mpr ⟨ha1, haB⟩, rfl⟩, rfl⟩, Fin.ext rfl⟩
          · by_cases hzM : z.val < M
            · left; exact ⟨⟨z.val, hzM⟩, Or.inr hge, Fin.ext rfl⟩
            · right; exact ⟨finCongr hM_add.symm z, Or.inr (by simp; omega), by simp⟩
      have hU₁U₂_disj : Disjoint U₁' U₂' := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [U₁', U₁, U₂', U₂_raw, C₀', C₁', Finset.mem_image, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and, eCast] at hz1 hz2
        rcases hz1 with ⟨y1, ⟨a1, ha1B, rfl⟩ | hge1, rfl⟩
        · rcases hz2 with ⟨y2, ⟨x2, ⟨a2, ha2C, rfl⟩ | ⟨a2, ha2C, rfl⟩, rfl⟩ | hge2, hy2z⟩
          · have hEq : a1 = a2 := Fin.ext (by simpa [Fin.ext_iff] using hy2z.symm)
            subst hEq
            rcases ha1B with h0 | h1
            · exact (Finset.mem_sdiff.mp ha2C).2 h0
            · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp ha2C).1 (hB₁_sub h1)
          · have hEq : a1 = a2 := Fin.ext (by simpa [Fin.ext_iff] using hy2z.symm)
            subst hEq
            rcases ha1B with h0 | h1
            · exact Finset.disjoint_left.mp hdisj (hB₀_sub h0) (Finset.mem_sdiff.mp ha2C).1
            · exact (Finset.mem_sdiff.mp ha2C).2 h1
          · have := congrArg Fin.val hy2z; simp only [finCongr_symm, finCongr_apply, Fin.val_cast,
              Fin.val_castLE] at this; have := a1.isLt; omega
        · rcases hz2 with ⟨y2, ⟨x2, ⟨a2, _, rfl⟩ | ⟨a2, _, rfl⟩, rfl⟩ | hge2, hy2z⟩
          · have := congrArg Fin.val hy2z; simp only [finCongr_symm, finCongr_apply, Fin.val_cast,
              Fin.val_castLE] at this; have := a2.isLt; omega
          · have := congrArg Fin.val hy2z; simp only [finCongr_symm, finCongr_apply, Fin.val_cast,
              Fin.val_castLE] at this; have := a2.isLt; omega
          · have := congrArg Fin.val hy2z; simp only [finCongr_symm, finCongr_apply, Fin.val_cast,
              Fin.val_castLE] at this; have := y1.isLt; omega
      have hU₁'_closed : ∀ x ∈ U₁', ∀ y, F'.Adj x y → y ∈ U₁' := by
        intro x hx y hadj
        rcases Finset.mem_image.mp hx with ⟨x1, hx1, rfl⟩
        have hx1_notC : x1 ∉ C₀' ∪ C₁' := by
          intro hxC
          have hxU2 : Fin.castLE (by omega : M ≤ N + (2 ^ (d + 1) - 1)) x1 ∈ U₂' := by
            refine Finset.mem_image.mpr ⟨Fin.castLE (by omega) x1,
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxC), Fin.ext rfl⟩
          exact Finset.disjoint_left.mp hU₁U₂_disj (Finset.mem_image_of_mem _ hx1) hxU2
        have hx_cast : eCast (Fin.castLE (by omega) x1) = Fin.castLE (by omega) x1 := Fin.ext rfl
        have hadj_raw : F₂_raw.Adj (Fin.castLE (by omega) x1) (eCast y) := by
          rw [← hx_cast]; exact hadj
        obtain ⟨y1, hy1⟩ := hF₂_out x1 hx1_notC (eCast y) hadj_raw
        have hy_eq : y = Fin.castLE (by omega) y1 := Fin.ext (by
          have := congrArg Fin.val hy1; simpa [eCast] using this)
        have hadj1 : F₁.Adj x1 y1 := (hF'_adj1 x1 y1).mp (hy_eq ▸ hadj)
        rw [hy_eq]
        exact Finset.mem_image_of_mem _ (hF₁_closed x1 hx1 y1 hadj1)
      have hU₂'_closed : ∀ x ∈ U₂', ∀ y, F'.Adj x y → y ∈ U₂' := by
        intro x hx y hadj
        rcases Finset.mem_image.mp hx with ⟨x2, hx2, rfl⟩
        have hadj_raw : F₂_raw.Adj x2 (eCast y) := by
          simpa [F', eCast] using hadj
        exact Finset.mem_image.mpr ⟨eCast y, hF₂_closed x2 hx2 (eCast y) hadj_raw, by simp⟩
      let forbidden : Finset ℕ := insert c₀ (insert c₁ (R₁.image (alg.run F₁ p₁)))
      have hforb_card : forbidden.card ≤ d + 2 := by
        have h1 := Finset.card_insert_le c₀ (insert c₁ (R₁.image (alg.run F₁ p₁)))
        have h2 := Finset.card_insert_le c₁ (R₁.image (alg.run F₁ p₁))
        have h3 := Finset.card_image_le (s := R₁) (f := alg.run F₁ p₁)
        dsimp [forbidden]
        omega
      have hU₂'_cols : d + 3 ≤ (U₂'.image (alg.run F' p')).card := by
        have himg : U₂'.image (alg.run F' p') = U₂_raw.image (alg.run F₂_raw p₂_raw) := by
          ext c
          simp only [U₂', Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨z, hz, by rw [hrun_cast]; simp⟩
          · rintro ⟨z, hz, rfl⟩
            exact ⟨eCast.symm z, ⟨z, hz, rfl⟩, by rw [hrun_cast]; simp⟩
        rw [himg]
        exact hF₂_cols
      have hdiff_ne : ((U₂'.image (alg.run F' p')) \ forbidden).Nonempty := by
        refine Finset.card_pos.mp ?_
        have h1 : (U₂'.image (alg.run F' p')).card - forbidden.card ≤
            ((U₂'.image (alg.run F' p')) \ forbidden).card := Finset.le_card_sdiff _ _
        omega
      obtain ⟨cd, hcd⟩ := hdiff_ne
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hcd).1 with ⟨rd, hrd_U₂, hrd_col⟩
      have hrd_not_forb : alg.run F' p' rd ∉ forbidden := hrd_col ▸ (Finset.mem_sdiff.mp hcd).2
      let R₁' : Finset (Fin (N + (2 ^ (d + 1) - 1))) := R₁.image (Fin.castLE (by omega))
      have hinj_MN : Function.Injective (Fin.castLE (by omega : M ≤ N + (2 ^ (d + 1) - 1))) :=
        fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)
      have hrd_not_R₁' : rd ∉ R₁' := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨r, hr, hreq⟩
        exact Finset.disjoint_left.mp hU₁U₂_disj
          (hreq ▸ Finset.mem_image_of_mem _ (hR₁_sub hr)) hrd_U₂
      let R' : Finset (Fin (N + (2 ^ (d + 1) - 1))) := insert rd R₁'
      refine ⟨F', p', R', hF'_acyc, hF'_adj0, hF'_p0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hadj
        have hx_notC : Fin.castLE (by omega : N ≤ M) x ∉ C₀' ∪ C₁' := by
          intro hmem
          simp only [Finset.mem_union, C₀', C₁', Finset.mem_image] at hmem
          rcases hmem with ⟨a, ha, hax⟩ | ⟨a, ha, hax⟩
          · have : a = x := hinj_NM hax; subst this
            exact hx (Finset.mem_union_left _ (Finset.mem_sdiff.mp ha).1)
          · have : a = x := hinj_NM hax; subst this
            exact hx (Finset.mem_union_right _ (Finset.mem_sdiff.mp ha).1)
        have hx_cast : eCast (Fin.castLE (by omega) x) =
            Fin.castLE (Nat.le_add_right M (2 ^ d)) (Fin.castLE (by omega : N ≤ M) x) := Fin.ext rfl
        have hadj_raw : F₂_raw.Adj
            (Fin.castLE (Nat.le_add_right M (2 ^ d)) (Fin.castLE (by omega : N ≤ M) x))
            (eCast y) := by
          rw [← hx_cast]; exact hadj
        obtain ⟨y1, hy1⟩ := hF₂_out (Fin.castLE (by omega) x) hx_notC (eCast y) hadj_raw
        have hy_eq : y = Fin.castLE (by omega) y1 := Fin.ext (by
          have := congrArg Fin.val hy1; simpa [eCast] using this)
        have hadj1 : F₁.Adj (Fin.castLE (by omega) x) y1 := (hF'_adj1 _ _).mp (hy_eq ▸ hadj)
        have hx_notB : x ∉ B₀ ∪ B₁ := fun h => hx (by
          rcases Finset.mem_union.mp h with h0 | h1
          · exact Finset.mem_union_left _ (hB₀_sub h0)
          · exact Finset.mem_union_right _ (hB₁_sub h1))
        obtain ⟨y0, hy0⟩ := hF₁_out x hx_notB y1 hadj1
        exact ⟨y0, hy_eq.trans (by rw [hy0]; exact Fin.ext rfl)⟩
      · intro x hx y hadj
        rw [← hU_union] at hx ⊢
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (hU₁'_closed x h1 y hadj)
        · exact Finset.mem_union_right _ (hU₂'_closed x h2 y hadj)
      · rw [← hU_union]
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr1
        · exact Finset.mem_union_right _ hrd_U₂
        · rcases Finset.mem_image.mp hr1 with ⟨r0, hr0, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hR₁_sub hr0))
      · rw [Finset.card_insert_of_notMem hrd_not_R₁',
          Finset.card_image_of_injective _ hinj_MN, hR₁_card]
      · intro u hu
        rw [← hU_union] at hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨u1, hu1, rfl⟩
          obtain ⟨r1, hr1, hreach1⟩ := hR₁_reach u1 hu1
          let lift1 : F₁ →g F' :=
            { toFun := Fin.castLE (by omega)
              map_rel' := fun hadj => (hF'_adj1 _ _).mpr hadj }
          exact ⟨Fin.castLE (by omega) r1,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr1), hreach1.map lift1⟩
        · rcases Finset.mem_image.mp h2 with ⟨u2, hu2, rfl⟩
          rcases Finset.mem_image.mp hrd_U₂ with ⟨rd2, hrd2, hrd_eq⟩
          have hreach2 := hF₂_conn u2 hu2 rd2 hrd2
          let lift2 : F₂_raw →g F' :=
            { toFun := eCast.symm
              map_rel' := fun hadj => by simpa [F'] using hadj }
          exact ⟨rd, Finset.mem_insert_self _ _, hrd_eq ▸ hreach2.map lift2⟩
      · have hstay_all : ∀ {a b : Fin (N + (2 ^ (d + 1) - 1))} (w : F'.Walk a b),
            a ∈ U₁' → ∀ z ∈ w.support, z ∈ U₁' := by
          intro a b w
          induction w with
          | nil =>
            intro ha z hz
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            exact hz ▸ ha
          | @cons u v w hadj rest ih =>
            intro hu z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hu
            · exact ih (hU₁'_closed _ hu _ hadj) z hz'
        have hno_cross : ∀ x ∈ U₁', ∀ y ∈ U₂', ¬ F'.Reachable x y := by
          intro x hx y hy hreach
          obtain ⟨q⟩ := hreach
          exact Finset.disjoint_left.mp hU₁U₂_disj
            (hstay_all q hx y (SimpleGraph.Walk.end_mem_support q)) hy
        intro r₁ hr₁ r₂ hr₂ hne hreach
        rcases Finset.mem_insert.mp hr₁ with hr1_eq | hr1
        · rcases Finset.mem_insert.mp hr₂ with hr2_eq | hr2
          · exact hne (hr1_eq.trans hr2_eq.symm)
          · rcases Finset.mem_image.mp hr2 with ⟨a2, ha2, rfl⟩
            exact hno_cross _ (Finset.mem_image_of_mem _ (hR₁_sub ha2)) rd hrd_U₂
              (hr1_eq ▸ hreach).symm
        · rcases Finset.mem_image.mp hr1 with ⟨a1, ha1, rfl⟩
          rcases Finset.mem_insert.mp hr₂ with hr2_eq | hr2
          · exact hno_cross _ (Finset.mem_image_of_mem _ (hR₁_sub ha1)) rd hrd_U₂
              (hr2_eq ▸ hreach)
          · rcases Finset.mem_image.mp hr2 with ⟨a2, ha2, rfl⟩
            have hne_a : a1 ≠ a2 := fun h => hne (congrArg _ h)
            obtain ⟨q⟩ := hreach
            have hstay : ∀ z ∈ q.support, z ∈ U₁' :=
              hstay_all q (Finset.mem_image_of_mem _ (hR₁_sub ha1))
            suffices hlift : ∀ {a b : Fin (N + (2 ^ (d + 1) - 1))} (w : F'.Walk a b)
                (hw : ∀ z ∈ w.support, z ∈ U₁'),
                ∀ (ha : a.val < M) (hb : b.val < M), F₁.Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ by
              exact hR₁_disj a1 ha1 a2 ha2 hne_a (hlift q hstay a1.isLt a2.isLt)
            intro a b w
            induction w with
            | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
            | @cons x y z hadj rest ih =>
              intro hw hx hz
              have hyU : y ∈ U₁' :=
                hw y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
              rcases Finset.mem_image.mp hyU with ⟨y1, _, hy_eq⟩
              have hadj1 : F₁.Adj ⟨x.val, hx⟩ y1 := by
                have hx_eq : x = Fin.castLE (by omega) ⟨x.val, hx⟩ := Fin.ext rfl
                have h' : F'.Adj (Fin.castLE (by omega) ⟨x.val, hx⟩)
                    (Fin.castLE (by omega) y1) := by
                  rwa [← hx_eq, hy_eq]
                exact (hF'_adj1 _ _).mp h'
              have hrest := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) (hy_eq ▸ y1.isLt) hz
              have hy1_eq : (⟨y.val, hy_eq ▸ y1.isLt⟩ : Fin M) = y1 :=
                Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val hy_eq.symm)
              rw [hy1_eq] at hrest
              exact hadj1.reachable.trans hrest
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr1
        · simp only [forbidden, Finset.mem_insert, not_or] at hrd_not_forb
          exact ⟨hrd_not_forb.1, hrd_not_forb.2.1⟩
        · rcases Finset.mem_image.mp hr1 with ⟨r1, hr1', rfl⟩
          rw [hrun_12 r1]
          exact hR₁_ne01 r1 hr1'
      · intro r₁ hr₁ r₂ hr₂ hne
        rcases Finset.mem_insert.mp hr₁ with rfl | hr1
        · rcases Finset.mem_insert.mp hr₂ with rfl | hr2
          · exact (hne rfl).elim
          · rcases Finset.mem_image.mp hr2 with ⟨a2, ha2, rfl⟩
            rw [hrun_12 a2]
            intro heq
            exact hrd_not_forb (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨a2, ha2, heq.symm⟩)))
        · rcases Finset.mem_image.mp hr1 with ⟨a1, ha1, rfl⟩
          rcases Finset.mem_insert.mp hr₂ with rfl | hr2
          · rw [hrun_12 a1]
            intro heq
            exact hrd_not_forb (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨a1, ha1, heq⟩)))
          · rcases Finset.mem_image.mp hr2 with ⟨a2, ha2, rfl⟩
            rw [hrun_12 a1, hrun_12 a2]
            exact hR₁_inj a1 ha1 a2 ha2 (fun h => hne (congrArg _ h))
    exact ⟨hQsucc, hQtoP (d + 1) hQsucc⟩

/-- Adversarial tree construction (`main.tex:451-482`): for any consistent online prediction
algorithm `alg` and any `ℓ ≥ 3`, there exists a tree `T` on `3 * 2 ^ (ℓ - 3)` vertices and a
prediction vector `p` such that `alg` uses at least `ℓ` colors on `(T, p)`. -/
theorem adversarial_tree_exists {alg : OnlinePredictionAlgorithm}
    (hcons : alg.IsConsistentOnTrees) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ (T : SimpleGraph (Fin (3 * 2 ^ (ℓ - 3)))) (p : Fin (3 * 2 ^ (ℓ - 3)) → Fin 2),
      T.IsTree ∧ ℓ ≤ numColors (alg.run T p) := by
  let d := ℓ - 3
  let N := 2 ^ d + 2 ^ d
  have h3 : N + 2 ^ d = 3 * 2 ^ d := by omega
  let q : Fin N → Fin 2 := fun i => if i.val < 2 ^ d then 0 else 1
  obtain ⟨c₀, c₁, hcne, hq_col⟩ := consistent_isolated_colors hcons q
  let A₀ : Finset (Fin N) := Finset.univ.filter (fun i => i.val < 2 ^ d)
  let A₁ : Finset (Fin N) := Finset.univ.filter (fun i => ¬ i.val < 2 ^ d)
  have hA₀_card : A₀.card = 2 ^ d := by
    have hbij : A₀.card = (Finset.univ : Finset (Fin (2 ^ d))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
      · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_fin]
  have hA₁_card : A₁.card = 2 ^ d := by
    have hdisj : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : A₀ ∪ A₁ = Finset.univ := by
      ext i; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact em _
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hA₀_card] at hcard
    omega
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  obtain ⟨F', p', hF'_acyc, _, _, _, _, hF'_conn, hF'_cols⟩ :=
    (build_adversarial_tree_and_family hcons.valid hcne d).2 (⊥ : SimpleGraph (Fin N))
      SimpleGraph.isAcyclic_bot q A₀ A₁ hdisj hA₀_card hA₁_card
      (fun x hx => ⟨fun _ h => h, by
        rw [hq_col x]; simp [q, (Finset.mem_filter.mp hx).2]⟩)
      (fun x hx => ⟨fun _ h => h, by
        rw [hq_col x]; simp [q, (Finset.mem_filter.mp hx).2]⟩)
  have hU_univ : (A₀ ∪ A₁).image (Fin.castLE (by omega : N ≤ N + 2 ^ d)) ∪
      Finset.univ.filter (fun z : Fin (N + 2 ^ d) => N ≤ z.val) = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hz : z.val < N
    · left
      refine ⟨⟨z.val, hz⟩, ?_, Fin.ext rfl⟩
      by_cases hlt : z.val < 2 ^ d
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · right; omega
  have hF'_tree : F'.IsTree := by
    refine ⟨SimpleGraph.Connected.mk fun x y => hF'_conn x (hU_univ.symm ▸ Finset.mem_univ x)
      y (hU_univ.symm ▸ Finset.mem_univ y), hF'_acyc⟩
  rw [hU_univ] at hF'_cols
  let e : Fin (3 * 2 ^ d) ≃ Fin (N + 2 ^ d) := finCongr h3.symm
  let T : SimpleGraph (Fin (3 * 2 ^ d)) := F'.comap e
  let p : Fin (3 * 2 ^ d) → Fin 2 := fun z => p' (e z)
  have hT_iso : T ≃g F' :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hT_tree : T.IsTree := hT_iso.isTree_iff.mpr hF'_tree
  have hrun_eq : ∀ z : Fin (3 * 2 ^ d), alg.run T p z = alg.run F' p' (e z) := by
    intro z
    have hEq := alg.run_prefix_eq (n₁ := 3 * 2 ^ d) (n₂ := N + 2 ^ d) (m := 3 * 2 ^ d)
      le_rfl (by omega) (G₁ := T) (G₂ := F') (p₁ := p) (p₂ := p')
      (fun a b => by
        have ha : e a = Fin.castLE (by omega) a := Fin.ext rfl
        have hb : e b = Fin.castLE (by omega) b := Fin.ext rfl
        simp [T, ha, hb])
      (fun a => by
        have ha : e a = Fin.castLE (by omega) a := Fin.ext rfl
        simp [p, ha]) z
    have hz : Fin.castLE (by omega : 3 * 2 ^ d ≤ N + 2 ^ d) z = e z := Fin.ext rfl
    simpa [hz] using hEq
  have hnum_eq : numColors (alg.run T p) = numColors (alg.run F' p') := by
    rw [numColors_eq, numColors_eq]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨e z, (hrun_eq z).symm⟩
    · rintro ⟨z, rfl⟩; exact ⟨e.symm z, by rw [hrun_eq, Equiv.apply_symm_apply]⟩
  refine ⟨T, p, hT_tree, ?_⟩
  rw [hnum_eq, numColors_eq]
  omega

/-- Theorem `thm:lowerbound` (`main.tex:429-433`): there is no consistent prediction algorithm
that uses strictly fewer than `log₂ n + 3 - log₂ 3` colors on all trees of order `n`. -/
theorem theorem_consistent_tree_lower_bound {alg : OnlinePredictionAlgorithm}
    (hcons : alg.IsConsistentOnTrees) :
    ¬ (∀ (n : ℕ), 3 ≤ n → ∀ (T : SimpleGraph (Fin n)), T.IsTree →
        ∀ (p : Fin n → Fin 2),
          (numColors (alg.run T p) : ℝ) < Real.logb 2 (n : ℝ) + 3 - Real.logb 2 3) := by
  intro hlt
  obtain ⟨T, p, hT, hcol⟩ := adversarial_tree_exists hcons (ℓ := 3) le_rfl
  have h3 : (3 : ℕ) * 2 ^ (3 - 3) = 3 := by norm_num
  have hbound := hlt (3 * 2 ^ (3 - 3)) (by omega) T hT p
  have hlog : Real.logb 2 ((3 * 2 ^ (3 - 3) : ℕ) : ℝ) + 3 - Real.logb 2 3 = 3 := by
    rw [h3]
    push_cast
    ring
  have hcol_r : (3 : ℝ) ≤ (numColors (alg.run T p) : ℝ) := by exact_mod_cast hcol
  linarith

/-- Infinitely-many-`n` form of Theorem `thm:lowerbound`: for every consistent prediction algorithm
`alg` and every lower threshold `N`, there exists `n ≥ N`, a tree `T` on `Fin n`, and advice `p`
such that `numColors (alg.run T p) ≥ log₂ n + 3 - log₂ 3`. -/
theorem theorem_consistent_tree_lower_bound_cofinal {alg : OnlinePredictionAlgorithm}
    (hcons : alg.IsConsistentOnTrees) (N : ℕ) :
    ∃ (n : ℕ), N ≤ n ∧ ∃ (T : SimpleGraph (Fin n)) (p : Fin n → Fin 2),
      T.IsTree ∧
      Real.logb 2 (n : ℝ) + 3 - Real.logb 2 3 ≤ (numColors (alg.run T p) : ℝ) := by
  let ℓ := N + 3
  obtain ⟨T, p, hT, hcol⟩ := adversarial_tree_exists hcons (ℓ := ℓ) (by omega)
  have hge : N ≤ 3 * 2 ^ (ℓ - 3) := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : ℓ - 3 = N := by omega
    rw [h2]; omega
  refine ⟨3 * 2 ^ (ℓ - 3), hge, T, p, hT, ?_⟩
  have hlog : Real.logb 2 ((3 * 2 ^ (ℓ - 3) : ℕ) : ℝ) + 3 - Real.logb 2 3 = (ℓ : ℝ) := by
    push_cast
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    have hsub : ((ℓ - 3 : ℕ) : ℝ) = (ℓ : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ ℓ)]; norm_num
    linarith
  rw [hlog]
  exact_mod_cast hcol

end Papers.arxiv_2405_18151

end
