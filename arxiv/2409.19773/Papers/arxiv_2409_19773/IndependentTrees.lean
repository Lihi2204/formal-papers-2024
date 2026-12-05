module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19773.Dominators
import Papers.arxiv_2409_19773.LowHighOrder
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Lex

/-!
# Georgiadis–Tarjan Independent Spanning Trees

This module proves the **Georgiadis–Tarjan (2005)** theorem that every finite flowgraph `G(s)`
admits two independent spanning out-arborescences `T₁, T₂ ≤ G` rooted at `s`.

The construction builds the dominator tree via immediate dominators `idom`, extracts an injective
low-high ranking on the children of each vertex via `exists_lowHighRank_of_isFlatFlowgraph`, and
defines twin lexicographic root-to-vertex codes whose parent pointers induce `T₁` and `T₂`.

## Main results

* `Papers.arxiv_2409_19773.exists_independentSpanningTrees`: every finite flowgraph rooted at `s`
  admits two independent spanning trees rooted at `s`.

## References

* L. Georgiadis and R. E. Tarjan, *Dominator tree verification and vertex-disjoint paths*,
  SODA 2005, 433–442.
* R. Jaberi and R. Mansour, *The problem of computing a $2$-T-connected spanning subgraph with
  minimum number of edges in directed graphs*, arXiv:2409.19773, 2024.
-/

open Relation TauCeti
open scoped Finset

namespace Papers.arxiv_2409_19773

public section

variable {V : Type*}

private theorem list_lex_append_left {p l₁ l₂ : List ℕ} :
    List.Lex (· < ·) (p ++ l₁) (p ++ l₂) ↔ List.Lex (· < ·) l₁ l₂ := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append]
    constructor
    · intro h
      cases h with
      | rel hlt => exact (lt_irrefl x hlt).elim
      | cons h' => exact ih.mp h'
    · intro h
      exact List.Lex.cons (ih.mpr h)

private theorem list_lex_nil_of_ne_nil {l : List ℕ} (hl : l ≠ []) :
    List.Lex (· < ·) [] l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => exact List.Lex.nil

private theorem list_lex_irrefl (l : List ℕ) : ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl x hlt
    | cons h' => exact ih h'

private theorem list_lex_trans {l₁ l₂ l₃ : List ℕ}
    (h12 : List.Lex (· < ·) l₁ l₂) (h23 : List.Lex (· < ·) l₂ l₃) :
    List.Lex (· < ·) l₁ l₃ := by
  induction h12 generalizing l₃ with
  | nil =>
    cases h23 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hlt =>
    cases h23 with
    | rel hlt' => exact List.Lex.rel (hlt.trans hlt')
    | cons _ => exact List.Lex.rel hlt
  | cons _ ih =>
    cases h23 with
    | rel hlt' => exact List.Lex.rel hlt'
    | cons h' => exact List.Lex.cons (ih h')

/-- Fuel-bounded root-to-vertex path (excluding the root `s`) along an immediate-dominator map. -/
private def domPathAux {α : Type*} [DecidableEq α] (s : α) (idom : α → α) : ℕ → α → List α
  | 0, _ => []
  | fuel + 1, v => if v = s then [] else domPathAux s idom fuel (idom v) ++ [v]

/-- **Georgiadis–Tarjan (2005)**: every finite flowgraph `G(s)` (in which every vertex is
reachable from `s`) admits two independent spanning out-arborescences `T₁, T₂ ≤ G` rooted at `s`. -/
theorem exists_independentSpanningTrees [Finite V] {G : Digraph V} {s : V}
    (hs : ∀ v : V, ReflTransGen G.Adj s v) :
    ∃ T₁ T₂ : Digraph V, AreIndependentSpanningTrees G s T₁ T₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- 1. Dominator tree via immediate dominators (`idom`).
  let domSet : V → Finset V := fun v ↦ Finset.univ.filter fun x : V ↦ Dominates G s x v
  have hmem_domSet : ∀ x v : V, x ∈ domSet v ↔ Dominates G s x v := fun x v ↦ by simp [domSet]
  have hdom_depth_lt : ∀ {x v : V}, Dominates G s x v → x ≠ v → #(domSet x) < #(domSet v) := by
    intro x v hxv hne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · rw [hmem_domSet] at hz ⊢
      exact hz.trans hxv
    · have hv : v ∈ domSet x := by
        rw [heq, hmem_domSet]
        exact dominates_refl G s v
      exact hne (Dominates.antisymm (hs v) hxv ((hmem_domSet v x).mp hv))
  have hex_idom : ∀ v : V, v ≠ s →
      ∃ d : V, d ≠ v ∧ Dominates G s d v ∧
        ∀ x : V, x ≠ v → Dominates G s x v → Dominates G s x d := by
    intro v hvs
    let S := (domSet v).erase v
    have hS : S.Nonempty :=
      ⟨s, Finset.mem_erase.mpr ⟨hvs.symm, (hmem_domSet s v).mpr (dominates_root G s v)⟩⟩
    obtain ⟨d, hdS, hdmax⟩ := Finset.exists_max_image S (fun x ↦ #(domSet x)) hS
    obtain ⟨hdv, hdom_dv⟩ := Finset.mem_erase.mp hdS
    rw [hmem_domSet] at hdom_dv
    refine ⟨d, hdv, hdom_dv, fun x hxv hdom_xv ↦ ?_⟩
    rcases Dominates.total_of_dominates (hs v) hdom_xv hdom_dv with hxd | hdx
    · exact hxd
    · by_cases heq : x = d
      · exact heq ▸ dominates_refl G s d
      · have hlt : #(domSet d) < #(domSet x) := hdom_depth_lt hdx (Ne.symm heq)
        have hle : #(domSet x) ≤ #(domSet d) :=
          hdmax x (Finset.mem_erase.mpr ⟨hxv, (hmem_domSet x v).mpr hdom_xv⟩)
        omega
  let idom : V → V := fun v ↦ if hv : v = s then s else (hex_idom v hv).choose
  have hidom_self : idom s = s := by simp [idom]
  have hidom_ne : ∀ {v : V}, v ≠ s → idom v ≠ v := fun {v} hv ↦ by
    simp only [idom, hv, ↓reduceDIte]; exact (hex_idom v hv).choose_spec.1
  have hidom_dom : ∀ v : V, Dominates G s (idom v) v := fun v ↦ by
    by_cases hv : v = s
    · rw [hv, hidom_self]; exact dominates_refl G s s
    · simp only [idom, hv, ↓reduceDIte]; exact (hex_idom v hv).choose_spec.2.1
  have hidom_max : ∀ {x v : V}, v ≠ s → x ≠ v → Dominates G s x v → Dominates G s x (idom v) :=
    fun {x v} hv hxv hdom ↦ by
      simp only [idom, hv, ↓reduceDIte]; exact (hex_idom v hv).choose_spec.2.2 x hxv hdom
  have hidom_depth_lt : ∀ {v : V}, v ≠ s → #(domSet (idom v)) < #(domSet v) := fun {v} hv ↦
    hdom_depth_lt (hidom_dom v) (hidom_ne hv)
  have hdom_of_adj : ∀ {u v x : V}, G.Adj u v → Dominates G s x v → x ≠ v → Dominates G s x u := by
    intro u v x huv hxv hnev
    rw [dominates_iff] at hxv ⊢
    intro p
    have hm := hxv (p.cons ⟨huv⟩)
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hm
    exact hm.resolve_right hnev
  have hdom_iff_iter : ∀ x v : V, Dominates G s x v ↔ ∃ k : ℕ, idom^[k] v = x := by
    intro x v
    constructor
    · suffices ∀ d : ℕ, ∀ v : V, #(domSet v) = d → Dominates G s x v → ∃ k, idom^[k] v = x by
        exact this #(domSet v) v rfl
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro v hdv hxv
        by_cases heq : x = v
        · exact ⟨0, heq.symm⟩
        · have hvs : v ≠ s := fun h ↦ by
            rw [h] at hxv heq
            exact heq (Dominates.antisymm (hs s) hxv (dominates_root G s x))
          have hxd : Dominates G s x (idom v) := hidom_max hvs heq hxv
          obtain ⟨k, hk⟩ := ih #(domSet (idom v)) (hdv ▸ hidom_depth_lt hvs) (idom v) rfl hxd
          exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => exact dominates_refl G s v
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hidom_dom _).trans ih
  have hex_child : ∀ {d v : V}, Dominates G s d v → v ≠ d →
      ∃ c : V, c ≠ s ∧ idom c = d ∧ Dominates G s c v := by
    intro d v hdv hvd
    suffices ∀ m : ℕ, ∀ v : V, #(domSet v) = m → Dominates G s d v → v ≠ d →
        ∃ c : V, c ≠ s ∧ idom c = d ∧ Dominates G s c v by
      exact this #(domSet v) v rfl hdv hvd
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hmv hdv hvd
      have hvs : v ≠ s := fun h ↦ by
        rw [h] at hdv hvd
        exact hvd (Dominates.antisymm (hs d) (dominates_root G s d) hdv)
      by_cases hid : idom v = d
      · exact ⟨v, hvs, hid, dominates_refl G s v⟩
      · have hdi : Dominates G s d (idom v) := hidom_max hvs hvd.symm hdv
        obtain ⟨c, hcs, hcid, hci⟩ :=
          ih #(domSet (idom v)) (hmv ▸ hidom_depth_lt hvs) (idom v) rfl hdi hid
        exact ⟨c, hcs, hcid, hci.trans (hidom_dom v)⟩
  have hchild_uniq : ∀ {d c₁ c₂ v : V}, c₁ ≠ s → c₂ ≠ s → idom c₁ = d → idom c₂ = d →
      Dominates G s c₁ v → Dominates G s c₂ v → c₁ = c₂ := by
    intro d c₁ c₂ v hc₁s hc₂s h1 h2 hdom1 hdom2
    rcases Dominates.total_of_dominates (hs v) hdom1 hdom2 with h12 | h21
    · by_contra hne
      have h1d : Dominates G s c₁ d := h2 ▸ hidom_max hc₂s hne h12
      have hd1 : Dominates G s d c₁ := h1 ▸ hidom_dom c₁
      exact hidom_ne hc₁s (h1.trans (Dominates.antisymm (hs c₁) hd1 h1d))
    · by_contra hne
      have h2d : Dominates G s c₂ d := h1 ▸ hidom_max hc₁s (Ne.symm hne) h21
      have hd2 : Dominates G s d c₂ := h2 ▸ hidom_dom c₂
      exact hidom_ne hc₂s (h2.trans (Dominates.antisymm (hs c₂) hd2 h2d))
  -- 2. Flat derived graph `Hderived d` on children of `d` in the dominator tree.
  let Child (d : V) := {c : V // c ≠ s ∧ idom c = d}
  let Hderived (d : V) : Digraph (Option (Child d)) :=
    { Adj := fun a b ↦
        match a, b with
        | none, some c => G.Adj d c.1
        | some c₁, some c₂ => c₁ ≠ c₂ ∧ ∃ u : V, Dominates G s c₁.1 u ∧ G.Adj u c₂.1
        | _, none => False }
  have hflat_derived : ∀ d : V, IsFlatFlowgraph (Hderived d) := by
    intro d
    have hproj : ∀ {c : Child d} (X : Set V)
        (p : ArrowWalk G.AdjHom s c.1), (∀ z ∈ p.vertices, z ∉ X) →
        ∃ q : ArrowWalk (Hderived d).AdjHom none (some c),
          ∀ x : Child d, some x ∈ q.vertices → x.1 ∉ X := by
      intro c X p hpX
      have hdom_dc : Dominates G s d c.1 := by simpa only [c.2.2] using hidom_dom c.1
      have hdp : d ∈ p.vertices := (dominates_iff.mp hdom_dc) p
      have hex_tail : ∃ r : ArrowWalk G.AdjHom d c.1,
          (∀ z ∈ r.vertices, z ∉ X) ∧ (∀ z ∈ r.vertices.tail, z ≠ d) := by
        obtain ⟨_, r0, hr0⟩ := exists_split_of_mem_vertices p hdp
        have hr0X : ∀ z ∈ r0.vertices, z ∉ X := fun z hz ↦ hpX z (by
          rw [← hr0, ArrowWalk.vertices_comp, List.mem_append]; exact Or.inr hz)
        obtain ⟨r, hr_path, hr_sub⟩ := ArrowWalk.exists_isPath_vertices_subset r0
        refine ⟨r, fun z hz ↦ hr0X z (hr_sub hz), ?_⟩
        have hnd := (ArrowWalk.isPath_def r).mp hr_path
        rw [r.vertices_eq_cons_map_target_arrows, List.nodup_cons] at hnd
        intro z hz heq
        rw [r.vertices_eq_cons_map_target_arrows, List.tail_cons] at hz
        exact hnd.1 (heq ▸ hz)
      obtain ⟨r, hrX, hr_nod⟩ := hex_tail
      have hall_dom : ∀ z ∈ r.vertices, Dominates G s d z := by
        intro z hz
        by_cases hzd : z = d
        · exact hzd ▸ dominates_refl G s d
        · by_contra hnot
          have hAv : ReachableAvoiding G.AdjHom {d} s z :=
            not_not.mp ((dominates_iff_not_reachableAvoiding).not.mp hnot)
          obtain ⟨w, hw⟩ := TauCeti.reachableAvoiding_def.mp hAv
          obtain ⟨r₁, r₂, hr_comp⟩ := exists_split_of_mem_vertices r hz
          have hd_not_r2 : d ∉ r₂.vertices := by
            intro hmem
            have hr_tail : r₂.vertices ⊆ r.vertices.tail := by
              intro y hy
              rw [← hr_comp, ArrowWalk.vertices_comp]
              cases hr1v : r₁.vertices with
              | nil => simp [r₁.vertices_eq_cons_map_target_arrows] at hr1v
              | cons h tl =>
                cases tl with
                | nil =>
                  have hlast := r₁.vertices_getLast?
                  have hhead : h = d := by
                    have := r₁.vertices_eq_cons_map_target_arrows
                    rw [hr1v] at this
                    exact (List.cons.inj this).1
                  rw [hr1v] at hlast
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                  exact (hzd (hlast.symm.trans hhead)).elim
                | cons h2 tl2 =>
                  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil h2 tl2),
                    List.cons_append, List.tail_cons, List.mem_append]
                  exact Or.inr hy
            exact hr_nod d (hr_tail hmem) rfl
          have hmem_d : d ∈ (w.comp r₂).vertices := (dominates_iff.mp hdom_dc) (w.comp r₂)
          rw [ArrowWalk.vertices_comp, List.mem_append] at hmem_d
          rcases hmem_d with h1 | h2
          · exact hw d (List.mem_of_mem_dropLast h1) rfl
          · exact hd_not_r2 h2
      have hwalk : ∀ {t : V} (q : ArrowWalk G.AdjHom d t),
          (∀ z ∈ q.vertices, Dominates G s d z) →
          (∀ z ∈ q.vertices, z ∉ X) →
          (∀ z ∈ q.vertices.tail, z ≠ d) →
          ∀ (o : Option (Child d)),
            (o = none ∧ t = d) ∨ (∃ c' : Child d, o = some c' ∧ Dominates G s c'.1 t) →
            ∃ q' : ArrowWalk (Hderived d).AdjHom none o,
              ∀ x : Child d, some x ∈ q'.vertices → x.1 ∉ X := by
        intro t q
        induction q with
        | nil =>
          intro _ _ _ o ho
          rcases ho with ⟨rfl, _⟩ | ⟨c', rfl, hc'd⟩
          · exact ⟨ArrowWalk.nil none, fun x hx ↦ by simp at hx⟩
          · exfalso
            have hdc' : Dominates G s d c'.1 := by simpa only [c'.2.2] using hidom_dom c'.1
            exact hidom_ne c'.2.1 (c'.2.2.trans (Dominates.antisymm (hs c'.1) hdc' hc'd))
        | @cons a b q' e ihq =>
          intro hdomq hXq hnodq o ho
          have hdom' : ∀ z ∈ ArrowWalk.vertices q', Dominates G s d z := fun z hz ↦
            hdomq z (by
              change z ∈ (ArrowWalk.cons q' e).vertices
              rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact Or.inl hz)
          have hX' : ∀ z ∈ ArrowWalk.vertices q', z ∉ X := fun z hz ↦
            hXq z (by
              change z ∈ (ArrowWalk.cons q' e).vertices
              rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact Or.inl hz)
          have hnod' : ∀ z ∈ (ArrowWalk.vertices q').tail, z ≠ d := fun z hz ↦ by
            apply hnodq z
            change z ∈ (ArrowWalk.cons q' e).vertices.tail
            rw [ArrowWalk.vertices_cons]
            cases hqv : ArrowWalk.vertices q' with
            | nil => simp [hqv] at hz
            | cons h tl =>
              rw [hqv] at hz
              simp only [List.concat_eq_append, List.cons_append, List.tail_cons,
                List.mem_append] at hz ⊢
              exact Or.inl hz
          have hbd : b ≠ d := by
            apply hnodq b
            change b ∈ (ArrowWalk.cons q' e).vertices.tail
            rw [ArrowWalk.vertices_cons]
            cases hqv : ArrowWalk.vertices q' with
            | nil => simp [ArrowWalk.vertices_eq_cons_map_target_arrows q'] at hqv
            | cons h tl =>
              simp only [List.concat_eq_append, List.cons_append, List.tail_cons,
                List.mem_append, List.mem_singleton, or_true]
          rcases ho with ⟨rfl, hbd'⟩ | ⟨c₂, rfl, hc₂b⟩
          · exact (hbd hbd').elim
          · by_cases had : a = d
            · have hbc₂ : b = c₂.1 := by
                by_contra hne
                have hc₂a : Dominates G s c₂.1 a := hdom_of_adj e.down hc₂b (Ne.symm hne)
                have hc₂d : Dominates G s c₂.1 d := Eq.mp (congrArg (Dominates G s c₂.1) had) hc₂a
                have hdc₂ : Dominates G s d c₂.1 := by simpa only [c₂.2.2] using hidom_dom c₂.1
                exact hidom_ne c₂.2.1 (c₂.2.2.trans (Dominates.antisymm (hs c₂.1) hdc₂ hc₂d))
              have hstep : (Hderived d).Adj none (some c₂) := by
                have h1 : G.Adj d b := Eq.mp (congrArg (fun x ↦ G.Adj x b) had) e.down
                have h2 : G.Adj d c₂.1 := Eq.mp (congrArg (G.Adj d) hbc₂) h1
                exact h2
              refine ⟨ArrowWalk.cons (ArrowWalk.nil none) ⟨hstep⟩, fun x hx ↦ ?_⟩
              rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
                List.mem_append, List.mem_singleton, List.mem_singleton] at hx
              rcases hx with h | h
              · cases h
              · have hxc : x = c₂ := Option.some.inj h
                subst hxc
                rw [← hbc₂]
                exact hXq b (by
                  change b ∈ (ArrowWalk.cons q' e).vertices
                  rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                    List.mem_singleton]
                  exact Or.inr rfl)
            · have hda : Dominates G s d a :=
                hdom' a (List.mem_of_getLast? (ArrowWalk.vertices_getLast? q'))
              obtain ⟨c₁, hc₁s, hc₁id, hc₁a⟩ := hex_child hda had
              let c₁' : Child d := ⟨c₁, hc₁s, hc₁id⟩
              obtain ⟨w₁, hw₁⟩ := ihq hdom' hX' hnod' (some c₁') (Or.inr ⟨c₁', rfl, hc₁a⟩)
              by_cases hc12 : c₁' = c₂
              · exact hc12 ▸ ⟨w₁, hw₁⟩
              · have hbc₂ : b = c₂.1 := by
                  by_contra hne
                  have hc₂a : Dominates G s c₂.1 a := hdom_of_adj e.down hc₂b (Ne.symm hne)
                  exact hc12 (Subtype.ext (hchild_uniq hc₁s c₂.2.1 hc₁id c₂.2.2 hc₁a hc₂a))
                have hstep : (Hderived d).Adj (some c₁') (some c₂) :=
                  ⟨hc12, a, hc₁a, hbc₂ ▸ e.down⟩
                refine ⟨w₁.cons ⟨hstep⟩, fun x hx ↦ ?_⟩
                change some x ∈ (ArrowWalk.cons w₁ _).vertices at hx
                rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                  List.mem_singleton] at hx
                rcases hx with hx | h
                · exact hw₁ x hx
                · have hxc : x = c₂ := Option.some.inj h
                  subst hxc
                  rw [← hbc₂]
                  exact hXq b (by
                    change b ∈ (ArrowWalk.cons q' e).vertices
                    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                      List.mem_singleton]
                    exact Or.inr rfl)
      exact hwalk r hall_dom hrX hr_nod (some c) (Or.inr ⟨c, rfl, dominates_refl G s c.1⟩)
    rw [isFlatFlowgraph_iff]
    refine ⟨fun c ↦ ?_, fun c x hxc ↦ ?_⟩
    · obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hs c.1)
      obtain ⟨q, _⟩ := hproj ∅ p (fun _ _ h ↦ False.elim h)
      exact ⟨q⟩
    · have hnotdom : ¬ Dominates G s x.1 c.1 := by
        intro hdom
        have hxd : Dominates G s x.1 d := by
          simpa only [c.2.2] using hidom_max c.2.1 (fun h ↦ hxc (Subtype.ext h)) hdom
        have hdx : Dominates G s d x.1 := by simpa only [x.2.2] using hidom_dom x.1
        exact hidom_ne x.2.1 (x.2.2.trans (Dominates.antisymm (hs x.1) hdx hxd))
      obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp
        (not_not.mp ((dominates_iff_not_reachableAvoiding).not.mp hnotdom))
      obtain ⟨q, hq⟩ := hproj {x.1} p hp
      rw [TauCeti.reachableAvoiding_def]
      refine ⟨q, fun z hz heq ↦ ?_⟩
      subst heq
      exact hq x hz rfl
  -- Extract injective low-high ranking `rkChild d : Child d → ℕ` for each `d : V`.
  have hex_rk : ∀ d : V, ∃ rkd : Child d → ℕ, Function.Injective rkd ∧
      ∀ c : Child d, G.Adj d c.1 ∨
        ∃ c₁ c₂ : Child d, (∃ u₁, Dominates G s c₁.1 u₁ ∧ G.Adj u₁ c.1) ∧
          (∃ u₂, Dominates G s c₂.1 u₂ ∧ G.Adj u₂ c.1) ∧
          rkd c₁ < rkd c ∧ rkd c < rkd c₂ := by
    intro d
    obtain ⟨rkd, hinj, hLH⟩ := exists_lowHighRank_of_isFlatFlowgraph (hflat_derived d)
    refine ⟨rkd, hinj, fun c ↦ ?_⟩
    rcases hLH c with h | ⟨c₁, c₂, h1, h2, hlt1, hlt2⟩
    · exact Or.inl h
    · exact Or.inr ⟨c₁, c₂, h1.2, h2.2, hlt1, hlt2⟩
  let rkChild : ∀ d : V, Child d → ℕ := fun d ↦ (hex_rk d).choose
  have hrkChild_inj : ∀ d : V, Function.Injective (rkChild d) := fun d ↦ (hex_rk d).choose_spec.1
  have hrkChild_prop : ∀ d : V, ∀ c : Child d, G.Adj d c.1 ∨
      ∃ c₁ c₂ : Child d, (∃ u₁, Dominates G s c₁.1 u₁ ∧ G.Adj u₁ c.1) ∧
        (∃ u₂, Dominates G s c₂.1 u₂ ∧ G.Adj u₂ c.1) ∧
        rkChild d c₁ < rkChild d c ∧ rkChild d c < rkChild d c₂ :=
    fun d ↦ (hex_rk d).choose_spec.2
  let rk : V → ℕ := fun v ↦ if hv : v = s then 0 else rkChild (idom v) ⟨v, hv, rfl⟩
  let M : ℕ := Finset.univ.sup rk + 1
  have hrk_lt : ∀ v : V, rk v < M := fun v ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := rk) (Finset.mem_univ v))
  have hrk_eq_child : ∀ {d : V} (c : Child d), rk c.1 = rkChild d c := by
    intro d c
    rcases c with ⟨v, hvs, rfl⟩
    simp only [rk, hvs, ↓reduceDIte]
  have hrk_inj_sib : ∀ {d : V} {c₁ c₂ : Child d}, rk c₁.1 = rk c₂.1 → c₁ = c₂ := by
    intro d c₁ c₂ h
    rw [hrk_eq_child c₁, hrk_eq_child c₂] at h
    exact hrkChild_inj d h
  -- 3. Dominator-tree paths `domPath v` and twin lexicographic codes `codeL`, `codeR`.
  have hdomPathAux_eq : ∀ (f₁ f₂ : ℕ) (v : V), #(domSet v) ≤ f₁ → #(domSet v) ≤ f₂ →
      domPathAux s idom f₁ v = domPathAux s idom f₂ v := by
    intro f₁
    induction f₁ with
    | zero =>
      intro f₂ v hf₁ _
      have hpos : 0 < #(domSet v) :=
        Finset.card_pos.mpr ⟨v, (hmem_domSet v v).mpr (dominates_refl G s v)⟩
      omega
    | succ f₁ ih =>
      intro f₂ v hf₁ hf₂
      cases f₂ with
      | zero =>
        have hpos : 0 < #(domSet v) :=
          Finset.card_pos.mpr ⟨v, (hmem_domSet v v).mpr (dominates_refl G s v)⟩
        omega
      | succ f₂ =>
        simp only [domPathAux]
        split_ifs with hvs
        · rfl
        · have hlt := hidom_depth_lt hvs
          rw [ih f₂ (idom v) (by omega) (by omega)]
  let domPath : V → List V := fun v ↦ domPathAux s idom (Fintype.card V) v
  have hdomPath_s : domPath s = [] := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    simp [domPath, hm, domPathAux]
  have hdomPath_step : ∀ {v : V}, v ≠ s → domPath v = domPath (idom v) ++ [v] := by
    intro v hvs
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hle_i : #(domSet (idom v)) ≤ m := by
      have hlt := hidom_depth_lt hvs
      have hle := Finset.card_le_univ (domSet v)
      omega
    simp only [domPath]
    conv_lhs => rw [hm]
    simp only [domPathAux, hvs, ↓reduceIte]
    rw [hdomPathAux_eq m (Fintype.card V) (idom v) hle_i (Finset.card_le_univ _)]
  have hdomPath_prefix : ∀ {x v : V}, Dominates G s x v → domPath x <+: domPath v := by
    intro x v hxv
    obtain ⟨k, rfl⟩ := (hdom_iff_iter x v).mp hxv
    clear hxv
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hvs : idom^[k] v = s
      · rw [hvs, hidom_self, hdomPath_s]
        exact List.nil_prefix
      · have hpre : domPath (idom (idom^[k] v)) <+: domPath (idom^[k] v) := by
          rw [hdomPath_step hvs]
          exact List.prefix_append _ _
        exact hpre.trans ih
  have hdomPath_ne_of_ne : ∀ {x v : V}, Dominates G s x v → x ≠ v → domPath x ≠ domPath v := by
    intro x v hxv hne heq
    have hlen_lt : (domPath x).length < (domPath v).length := by
      suffices ∀ m : ℕ, ∀ v : V, #(domSet v) = m → ∀ x : V, Dominates G s x v → x ≠ v →
          (domPath x).length < (domPath v).length by
        exact this #(domSet v) v rfl x hxv hne
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hmv x hxv hne
        have hvs : v ≠ s := fun h ↦ by
          rw [h] at hxv hne
          exact hne (Dominates.antisymm (hs s) hxv (dominates_root G s x))
        rw [hdomPath_step hvs, List.length_append, List.length_singleton]
        by_cases hxi : x = idom v
        · subst hxi; omega
        · have hxd : Dominates G s x (idom v) := hidom_max hvs hne hxv
          have hlt := ih #(domSet (idom v)) (hmv ▸ hidom_depth_lt hvs) (idom v) rfl x hxd hxi
          omega
    exact (Nat.ne_of_lt hlen_lt) (congrArg List.length heq)
  let codeL : V → List ℕ := fun v ↦ (domPath v).map rk
  let codeR : V → List ℕ := fun v ↦ (domPath v).map (fun x ↦ M - rk x)
  have hcodeL_lt_of_dom : ∀ {x v : V}, Dominates G s x v → x ≠ v →
      List.Lex (· < ·) (codeL x) (codeL v) := by
    intro x v hxv hne
    obtain ⟨t, ht⟩ := hdomPath_prefix hxv
    have ht_ne : t ≠ [] := fun h ↦ hdomPath_ne_of_ne hxv hne (by simpa [h] using ht)
    simp only [codeL, ← ht, List.map_append]
    conv_lhs => rw [← List.append_nil ((domPath x).map rk)]
    rw [list_lex_append_left]
    exact list_lex_nil_of_ne_nil (by simpa using ht_ne)
  have hcodeR_lt_of_dom : ∀ {x v : V}, Dominates G s x v → x ≠ v →
      List.Lex (· < ·) (codeR x) (codeR v) := by
    intro x v hxv hne
    obtain ⟨t, ht⟩ := hdomPath_prefix hxv
    have ht_ne : t ≠ [] := fun h ↦ hdomPath_ne_of_ne hxv hne (by simpa [h] using ht)
    simp only [codeR, ← ht, List.map_append]
    conv_lhs => rw [← List.append_nil ((domPath x).map (fun y ↦ M - rk y))]
    rw [list_lex_append_left]
    exact list_lex_nil_of_ne_nil (by simpa using ht_ne)
  have hcodeL_lt_of_sib : ∀ {d : V} {c₁ c₂ : Child d} {u₁ u₂ : V},
      Dominates G s c₁.1 u₁ → Dominates G s c₂.1 u₂ →
      rk c₁.1 < rk c₂.1 → List.Lex (· < ·) (codeL u₁) (codeL u₂) := by
    intro d c₁ c₂ u₁ u₂ h1 h2 hlt
    obtain ⟨t₁, ht₁⟩ := hdomPath_prefix h1
    obtain ⟨t₂, ht₂⟩ := hdomPath_prefix h2
    have hp1 : domPath u₁ = domPath d ++ c₁.1 :: t₁ := by
      rw [← ht₁, hdomPath_step c₁.2.1, c₁.2.2, List.append_assoc, List.singleton_append]
    have hp2 : domPath u₂ = domPath d ++ c₂.1 :: t₂ := by
      rw [← ht₂, hdomPath_step c₂.2.1, c₂.2.2, List.append_assoc, List.singleton_append]
    simp only [codeL, hp1, hp2, List.map_append, List.map_cons, list_lex_append_left]
    exact List.Lex.rel hlt
  have hcodeR_lt_of_sib : ∀ {d : V} {c₁ c₂ : Child d} {u₁ u₂ : V},
      Dominates G s c₁.1 u₁ → Dominates G s c₂.1 u₂ →
      rk c₁.1 < rk c₂.1 → List.Lex (· < ·) (codeR u₂) (codeR u₁) := by
    intro d c₁ c₂ u₁ u₂ h1 h2 hlt
    obtain ⟨t₁, ht₁⟩ := hdomPath_prefix h1
    obtain ⟨t₂, ht₂⟩ := hdomPath_prefix h2
    have hp1 : domPath u₁ = domPath d ++ c₁.1 :: t₁ := by
      rw [← ht₁, hdomPath_step c₁.2.1, c₁.2.2, List.append_assoc, List.singleton_append]
    have hp2 : domPath u₂ = domPath d ++ c₂.1 :: t₂ := by
      rw [← ht₂, hdomPath_step c₂.2.1, c₂.2.2, List.append_assoc, List.singleton_append]
    simp only [codeR, hp1, hp2, List.map_append, List.map_cons, list_lex_append_left]
    have hlt1 := hrk_lt c₁.1
    have hlt2 := hrk_lt c₂.1
    exact List.Lex.rel (by omega)
  have hdom_of_le_codes : ∀ {x v : V},
      (codeL x = codeL v ∨ List.Lex (· < ·) (codeL x) (codeL v)) →
      (codeR x = codeR v ∨ List.Lex (· < ·) (codeR x) (codeR v)) →
      Dominates G s x v := by
    intro x v hL_le hR_le
    by_contra hnot
    let CD := domSet x ∩ domSet v
    have hCD : CD.Nonempty := ⟨s, Finset.mem_inter.mpr
      ⟨(hmem_domSet s x).mpr (dominates_root G s x),
       (hmem_domSet s v).mpr (dominates_root G s v)⟩⟩
    obtain ⟨d, hdCD, hdmax⟩ := Finset.exists_max_image CD (fun z ↦ #(domSet z)) hCD
    obtain ⟨hdx, hdv⟩ := Finset.mem_inter.mp hdCD
    rw [hmem_domSet] at hdx hdv
    have hxd_ne : x ≠ d := fun h ↦ hnot (h ▸ hdv)
    have hvd_ne : v ≠ d := by
      intro h; subst h
      have hlt := hcodeL_lt_of_dom hdx hxd_ne.symm
      rcases hL_le with heq | hlt'
      · exact list_lex_irrefl (codeL v) (heq ▸ hlt)
      · exact list_lex_irrefl (codeL x) (list_lex_trans hlt' hlt)
    obtain ⟨c₁, hc₁s, hc₁id, hc₁x⟩ := hex_child hdx hxd_ne
    obtain ⟨c₂, hc₂s, hc₂id, hc₂v⟩ := hex_child hdv hvd_ne
    have hc12_ne : c₁ ≠ c₂ := by
      intro heq; subst heq
      have hmem : c₁ ∈ CD := Finset.mem_inter.mpr
        ⟨(hmem_domSet c₁ x).mpr hc₁x, (hmem_domSet c₁ v).mpr hc₂v⟩
      have hle := hdmax c₁ hmem
      have hlt : #(domSet d) < #(domSet c₁) := hc₁id ▸ hidom_depth_lt hc₁s
      omega
    let c₁' : Child d := ⟨c₁, hc₁s, hc₁id⟩
    let c₂' : Child d := ⟨c₂, hc₂s, hc₂id⟩
    have hrk_ne : rk c₁ ≠ rk c₂ := fun h ↦
      hc12_ne (congrArg Subtype.val (hrk_inj_sib (c₁ := c₁') (c₂ := c₂') h))
    by_cases hlt : rk c₁ < rk c₂
    · have hRgt : List.Lex (· < ·) (codeR v) (codeR x) :=
        hcodeR_lt_of_sib (c₁ := c₁') (c₂ := c₂') hc₁x hc₂v hlt
      rcases hR_le with heq | hRlt
      · exact list_lex_irrefl (codeR v) (heq ▸ hRgt)
      · exact list_lex_irrefl (codeR x) (list_lex_trans hRlt hRgt)
    · have hgt : rk c₂ < rk c₁ := by omega
      have hLgt : List.Lex (· < ·) (codeL v) (codeL x) :=
        hcodeL_lt_of_sib (c₁ := c₂') (c₂ := c₁') hc₂v hc₁x hgt
      rcases hL_le with heq | hLlt
      · exact list_lex_irrefl (codeL v) (heq ▸ hLgt)
      · exact list_lex_irrefl (codeL x) (list_lex_trans hLlt hLgt)
  -- 4. Parent maps `p₁` (decreasing `codeL`) and `p₂` (decreasing `codeR`).
  have hex_p₁ : ∀ v : V, v ≠ s → ∃ u : V, G.Adj u v ∧ List.Lex (· < ·) (codeL u) (codeL v) := by
    intro v hvs
    let d := idom v
    let cv : Child d := ⟨v, hvs, rfl⟩
    rcases hrkChild_prop d cv with hdv | ⟨c₁, _, ⟨u₁, hc₁u₁, hu₁v⟩, _, hlt1, _⟩
    · exact ⟨d, hdv, hcodeL_lt_of_dom (hidom_dom v) (hidom_ne hvs)⟩
    · have hrk1 : rk c₁.1 < rk cv.1 := by
        rw [hrk_eq_child c₁, hrk_eq_child cv]; exact hlt1
      exact ⟨u₁, hu₁v, hcodeL_lt_of_sib hc₁u₁ (dominates_refl G s v) hrk1⟩
  have hex_p₂ : ∀ v : V, v ≠ s → ∃ u : V, G.Adj u v ∧ List.Lex (· < ·) (codeR u) (codeR v) := by
    intro v hvs
    let d := idom v
    let cv : Child d := ⟨v, hvs, rfl⟩
    rcases hrkChild_prop d cv with hdv | ⟨_, c₂, _, ⟨u₂, hc₂u₂, hu₂v⟩, _, hlt2⟩
    · exact ⟨d, hdv, hcodeR_lt_of_dom (hidom_dom v) (hidom_ne hvs)⟩
    · have hrk2 : rk cv.1 < rk c₂.1 := by
        rw [hrk_eq_child cv, hrk_eq_child c₂]; exact hlt2
      exact ⟨u₂, hu₂v, hcodeR_lt_of_sib (dominates_refl G s v) hc₂u₂ hrk2⟩
  let p₁ : V → V := fun v ↦ if hv : v = s then s else (hex_p₁ v hv).choose
  let p₂ : V → V := fun v ↦ if hv : v = s then s else (hex_p₂ v hv).choose
  have hreach_of_dec : ∀ (code : V → List ℕ) (p : V → V),
      (∀ v : V, v ≠ s → List.Lex (· < ·) (code (p v)) (code v)) →
      ∀ v : V, ∃ n : ℕ, p^[n] v = s := by
    intro code p hdec
    let rkCount : V → ℕ := fun v ↦ #{w : V | List.Lex (· < ·) (code w) (code v)}
    suffices ∀ m : ℕ, ∀ v : V, rkCount v = m → ∃ n : ℕ, p^[n] v = s by
      exact fun v ↦ this (rkCount v) v rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hmv
      by_cases hvs : v = s
      · exact ⟨0, hvs⟩
      · have hlt_code : List.Lex (· < ·) (code (p v)) (code v) := hdec v hvs
        have hlt_rk : rkCount (p v) < m := by
          rw [← hmv]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact list_lex_trans hw hlt_code
          · have hmem :
                p v ∈ Finset.univ.filter fun w : V ↦ List.Lex (· < ·) (code w) (code v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_code⟩
            rw [← heq] at hmem
            exact list_lex_irrefl (code (p v)) (Finset.mem_filter.mp hmem).2
        obtain ⟨n, hn⟩ := ih _ hlt_rk (p v) rfl
        exact ⟨n + 1, by simpa only [Function.iterate_succ_apply] using hn⟩
  have hwalk_le : ∀ (code : V → List ℕ) (p : V → V),
      (∀ v : V, v ≠ s → List.Lex (· < ·) (code (p v)) (code v)) →
      ∀ {a b : V} (q : ArrowWalk (Digraph.outParentDigraph s p).AdjHom a b) (z : V),
        z ∈ q.vertices → code z = code b ∨ List.Lex (· < ·) (code z) (code b) := by
    intro code p hdec a b q
    induction q with
    | nil =>
      intro z hz
      change z ∈ (ArrowWalk.nil a).vertices at hz
      rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz
      exact Or.inl (congrArg code hz)
    | @cons x y q' e ihq =>
      intro z hz
      change z ∈ (ArrowWalk.cons q' e).vertices at hz
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · have hxy : List.Lex (· < ·) (code x) (code y) := by
          obtain ⟨hys, hpy⟩ := (Digraph.outParentDigraph_adj).mp e.down
          exact hpy ▸ hdec y hys
        rcases ihq z hz with heq | hlt
        · exact Or.inr (heq ▸ hxy)
        · exact Or.inr (list_lex_trans hlt hxy)
      · exact Or.inl rfl
  let T₁ := Digraph.outParentDigraph s p₁
  let T₂ := Digraph.outParentDigraph s p₂
  have hdec₁ : ∀ v : V, v ≠ s → List.Lex (· < ·) (codeL (p₁ v)) (codeL v) := fun v hv ↦ by
    simp only [p₁, hv, ↓reduceDIte]; exact (hex_p₁ v hv).choose_spec.2
  have hdec₂ : ∀ v : V, v ≠ s → List.Lex (· < ·) (codeR (p₂ v)) (codeR v) := fun v hv ↦ by
    simp only [p₂, hv, ↓reduceDIte]; exact (hex_p₂ v hv).choose_spec.2
  refine ⟨T₁, T₂, areIndependentSpanningTrees_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v huv
    obtain ⟨hvs, rfl⟩ := (Digraph.outParentDigraph_adj).mp huv
    simp only [p₁, hvs, ↓reduceDIte]; exact (hex_p₁ v hvs).choose_spec.1
  · intro u v huv
    obtain ⟨hvs, rfl⟩ := (Digraph.outParentDigraph_adj).mp huv
    simp only [p₂, hvs, ↓reduceDIte]; exact (hex_p₂ v hvs).choose_spec.1
  · exact (Digraph.isOutArborescence_outParentDigraph_iff).mpr (hreach_of_dec codeL p₁ hdec₁)
  · exact (Digraph.isOutArborescence_outParentDigraph_iff).mpr (hreach_of_dec codeR p₂ hdec₂)
  · intro x _ q₁ q₂ z hz₁ hz₂
    exact hdom_of_le_codes (hwalk_le codeL p₁ hdec₁ q₁ z hz₁) (hwalk_le codeR p₂ hdec₂ q₂ z hz₂)

end

end Papers.arxiv_2409_19773
