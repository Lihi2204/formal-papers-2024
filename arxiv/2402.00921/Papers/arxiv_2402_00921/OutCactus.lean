module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.Preliminaries
public import Papers.arxiv_2402_00921.OutTree
public import Papers.arxiv_2402_00921.SeriesParallelDefs
public import Papers.arxiv_2402_00921.OutCactusDefs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Section 5 (Part 2b): Out-Cactus Good Allocations and Incomparability (Theorem 15)

Formalization of **Theorem `thm:out-cactus`** (Theorem 15) from Section 5 of `arXiv:2402.00921`
(*Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
Dissatisfaction*), proving that every finite out-cactus admits a good (hence optimal) allocation
for every number `k` of agents, together with the incomparability witness between out-cacti and
`s,t`-series-parallel graphs (`main.tex` line 1232).

## Main results

* `Papers.arxiv_2402_00921.isOutCactus_exists_good_allocation`,
  `Papers.arxiv_2402_00921.isOutCactus_exists_optimal_allocation`: **Theorem `thm:out-cactus`**
  — every finite out-cactus admits a good (hence optimal) allocation for every number `k` of
  agents via top-down block processing with type (i) and type (ii) assignments.
* `Papers.arxiv_2402_00921.exampleOutCactus`,
  `Papers.arxiv_2402_00921.exampleOutCactus_isOutCactus`: concrete 7-vertex 2-cycle + bridge
  out-cactus witness.
* `Papers.arxiv_2402_00921.outCactus_incomparable_seriesParallel`: concrete witnesses showing
  that out-cacti and `s,t`-series-parallel graphs are incomparable (`main.tex` line 1232).

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 5.
-/

namespace Papers.arxiv_2402_00921

open Relation

public section

section OutCactusGood

variable {V : Type*} [Fintype V] {G : Digraph V} {r : V}

/-- Tail-recursive head-to-tail version of the type-(i) / type-(ii) cycle assignment
(`main.tex` lines 1197–1200): processes `L = [x₀, …, x_{ℓ-1}]` in order, assigning `xᵢ` to
`kList[i]` when `i < kList.length` (type (i)) and to an agent in `kList` not yet dominating `xᵢ`
via `pred G xᵢ` when `i ≥ kList.length` (type (ii)). -/
private noncomputable def assignCycleAux [DecidableEq V] (G : Digraph V) {k : ℕ}
    (kList : List (Fin k)) : List V → ℕ → (V → Option (Fin k)) → (V → Option (Fin k))
  | [], _, lab => lab
  | x :: rest, idx, lab =>
    let choice : Option (Fin k) :=
      if h : idx < kList.length then
        some (kList[idx])
      else
        kList.find? fun a =>
          decide (∀ y ∈ pred G x, lab y ≠ some a)
    assignCycleAux G kList rest (idx + 1) (Function.update lab x choice)

/-- Helper: `assignCycleAux` never modifies labels outside the remaining list `L`. -/
private theorem assignCycleAux_of_notMem [DecidableEq V] (G : Digraph V) {k : ℕ}
    (kList : List (Fin k)) (L : List V) (idx : ℕ) (lab : V → Option (Fin k))
    {v : V} (hv : v ∉ L) :
    assignCycleAux G kList L idx lab v = lab v := by
  induction L generalizing idx lab with
  | nil => rfl
  | cons x rest ih =>
    have hvx : v ≠ x := fun h => hv (by simp [h])
    have hvrest : v ∉ rest := fun h => hv (by simp [h])
    simp only [assignCycleAux]
    rw [ih _ _ hvrest, Function.update_of_ne hvx]

/-- Helper: at a `Nodup` list `L` with `L[j] = x`, `assignCycleAux` assigns `x` at step `j` using
only the labels already set on vertices appearing before `j`, and never overwrites `x` later. -/
private theorem assignCycleAux_getElem [DecidableEq V] (G : Digraph V) {k : ℕ}
    (kList : List (Fin k)) (L : List V) (hnd : L.Nodup) (idx : ℕ) (lab : V → Option (Fin k)) :
    ∀ (j : ℕ) (hj : j < L.length),
      let labBefore := assignCycleAux G kList (L.take j) idx lab
      assignCycleAux G kList L idx lab L[j] =
        if h : idx + j < kList.length then
          some (kList[idx + j])
        else
          kList.find? fun a => decide (∀ y ∈ pred G L[j], labBefore y ≠ some a) := by
  induction L generalizing idx lab with
  | nil => intro j hj; simp at hj
  | cons x rest ih =>
    intro j hj
    have hnd' := List.nodup_cons.mp hnd
    cases j with
    | zero =>
      dsimp only
      simp only [List.getElem_cons_zero, List.take_zero, assignCycleAux, Nat.add_zero]
      rw [assignCycleAux_of_notMem G kList rest _ _ hnd'.1, Function.update_self]
    | succ j' =>
      dsimp only
      simp only [List.getElem_cons_succ, List.take_succ_cons, assignCycleAux]
      have hih := ih hnd'.2 (idx + 1)
        (Function.update lab x
          (if h : idx < kList.length then some kList[idx]
            else kList.find? fun a => decide (∀ y ∈ pred G x, lab y ≠ some a)))
        j' (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hih

private theorem transGen_exists_first {α : Type*} {r : α → α → Prop} {a b : α}
    (h : TransGen r a b) : ∃ c, r a c := by
  induction h with
  | single e => exact ⟨_, e⟩
  | tail _ _ ih => exact ih

private theorem transGen_exists_last {α : Type*} {r : α → α → Prop} {a b : α}
    (h : TransGen r a b) : ∃ c, r c b := by
  cases h with
  | single e => exact ⟨_, e⟩
  | tail _ e => exact ⟨_, e⟩

private theorem transGen_trans_reflTransGen {α : Type*} {r : α → α → Prop} {a b c : α}
    (h1 : TransGen r a b) (h2 : ReflTransGen r b c) : TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ e ih => exact TransGen.tail ih e

/-- **Theorem `thm:out-cactus` (goodness)**: every finite out-cactus admits a good allocation for
every number `k` of agents (`main.tex` lines 1185–1228). -/
theorem isOutCactus_exists_good_allocation.{u} :
    ∀ {V : Type u} [Fintype V] {G : Digraph V} {r : V},
      IsOutCactus G r → ∀ k : ℕ, ∃ π : Allocation V (Fin k), IsGood G π := by
  suffices hstrong : ∀ (n : ℕ) {V : Type u} [Fintype V], Fintype.card V = n →
      ∀ {G : Digraph V} {r : V}, IsOutCactus G r →
      ∀ k : ℕ, ∃ π : Allocation V (Fin k), IsGood G π from
    fun {V} _ {G} {r} h k => hstrong (Fintype.card V) rfl h k
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G r hOC k
    classical
    by_cases hk : k = 0
    · subst hk
      refine ⟨Allocation.empty, ?_⟩
      rw [isGood_iff_card_dominatingAgents]
      intro v
      have hemp : dominatingAgents G (Allocation.empty : Allocation V (Fin 0)) v = ∅ := by
        ext i; exact Fin.elim0 i
      simp [hemp]
    by_cases htriv : ∀ v : V, v = r
    · -- Single-vertex out-cactus `{r}`.
      refine ⟨Allocation.ofLabeling fun _ => some ⟨0, by omega⟩, ?_⟩
      rw [isGood_iff_card_dominatingAgents]
      intro v
      have hv : v = r := htriv v
      have hpred : predClosed G v = {v} := by
        ext x; simp only [mem_predClosed, Finset.mem_singleton]
        constructor
        · intro _; exact (htriv x).trans hv.symm
        · rintro rfl; exact ReflTransGen.refl
      have hdom : dominatingAgents G (Allocation.ofLabeling fun _ => some (⟨0, by omega⟩ : Fin k))
          v = {⟨0, by omega⟩} := by
        ext i
        simp only [mem_dominatingAgents, agentDominates_iff_predClosed, hpred, Finset.mem_singleton,
          exists_eq_left, Allocation.toLabeling_ofLabeling, Option.some.injEq]
        exact eq_comm
      rw [hpred, hdom, Finset.card_singleton, Finset.card_singleton, Fintype.card_fin]
      omega
    -- Non-trivial case: `∃ v ≠ r`, so `r` has at least one outgoing arc and is a block source.
    push Not at htriv
    obtain ⟨v₀, hv₀⟩ := htriv
    let BlockSource (x : V) : Prop :=
      ∃ y : V, G.Adj x y ∧
        ∀ {u : V} (c : (underlying G).Walk u u), c.IsCycle → s(x, y) ∈ c.edges →
          ∀ z ∈ c.support, ¬ G.Adj z x
    have hr_bs : BlockSource r := by
      have hrtg := hOC.root_dominates v₀
      rcases reflTransGen_iff_eq_or_transGen.mp hrtg with heq | htr
      · exact (hv₀ heq).elim
      · obtain ⟨y, hry⟩ := transGen_exists_first htr
        exact ⟨y, hry, fun _ _ _ z _ hzr => hOC.not_adj_root z hzr⟩
    -- Pick a DAG-maximal block source `s` (maximizing `(predClosed G s).card`).
    let bsSet : Finset V := Finset.univ.filter fun x => BlockSource x
    have hbs_ne : bsSet.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_bs⟩⟩
    obtain ⟨s, hs_mem, hs_max⟩ := bsSet.exists_max_image (fun x => (predClosed G x).card) hbs_ne
    have hs_bs : BlockSource s := (Finset.mem_filter.mp hs_mem).2
    have hno_bs_after : ∀ s', TransGen G.Adj s s' → ¬ BlockSource s' := by
      intro s' hss' hbs'
      have hssub : predClosed G s ⊂ predClosed G s' := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨predClosed_subset_of_reflTransGen G hss'.to_reflTransGen, fun heq => ?_⟩
        have hs'_in : s' ∈ predClosed G s := heq ▸ self_mem_predClosed G s'
        exact (isDAG_iff.mp hOC.isDAG) s
          (transGen_trans_reflTransGen hss' ((mem_predClosed G).mp hs'_in))
      have hlt := Finset.card_lt_card hssub
      have hle := hs_max s' (Finset.mem_filter.mpr ⟨Finset.mem_univ s', hbs'⟩)
      omega
    obtain ⟨y, hsy, hsy_src⟩ := hs_bs
    -- Split on whether edge `s(s, y)` lies in a simple cycle of `underlying G`.
    by_cases hcyc : ∃ (u : V) (c : (underlying G).Walk u u), c.IsCycle ∧ s(s, y) ∈ c.edges
    · -- **Case 2: Leaf cycle block `c` with source `s` and sink `t`.**
      obtain ⟨u₀, c, hc, hsy_edge⟩ := hcyc
      obtain ⟨⟨s_c, hs_c_mem, hs_c_src, hs_c_uniq, hs_c_enter⟩,
        ⟨t, ht_mem, _, ht_uniq⟩⟩ := hOC.cycle_spec c hc
      have hs_mem_c : s ∈ c.support := walk_mem_support_of_mem_edges hsy_edge (by simp)
      have hy_mem_c : y ∈ c.support := walk_mem_support_of_mem_edges hsy_edge (by simp)
      have hs_eq : s = s_c := hs_c_uniq s hs_mem_c (hsy_src c hc hsy_edge)
      subst hs_eq
      let D : Set V := {x : V | x ∈ c.support ∧ x ≠ s}
      have hy_in_D : y ∈ D := ⟨hy_mem_c, (hOC.isDAG.ne_of_adj hsy).symm⟩
      have hr_not_D : r ∉ D := by
        rintro ⟨hr_c, hrs⟩
        have hdom := hOC.cycle_source_dominates hs_c_uniq hr_c
        rcases reflTransGen_iff_eq_or_transGen.mp hdom with heq | htr
        · exact hrs heq
        · obtain ⟨a, har⟩ := transGen_exists_last htr
          exact hOC.not_adj_root a har
      -- No arc leaves `D` (since `s` is DAG-maximal among block sources!).
      have hD_closed : ∀ x ∈ D, ∀ z : V, G.Adj x z → z ∈ D := by
        intro x ⟨hx_c, hxs⟩ z hxz
        have hsx : TransGen G.Adj s x :=
          (reflTransGen_iff_eq_or_transGen.mp
            (hOC.cycle_source_dominates hs_c_uniq hx_c)).resolve_left hxs
        by_cases hz_c : z ∈ c.support
        · exact ⟨hz_c, fun hzs => hs_c_src x hx_c (hzs ▸ hxz)⟩
        · exfalso
          apply hno_bs_after x hsx
          refine ⟨z, hxz, fun c' hc' hxz_e w hw hwx => ?_⟩
          have hw_not_c : w ∉ c.support := by
            intro hwc
            have hw_edge : s(w, x) ∈ c.edges :=
              IsCactus.no_chord hOC.isCactus hc hwc hx_c
                (underlying_adj.mpr ⟨hOC.isDAG.ne_of_adj hwx, Or.inl hwx⟩)
            have hw_edge' : s(w, x) ∈ c'.edges :=
              IsCactus.no_chord hOC.isCactus hc' hw
                (walk_mem_support_of_mem_edges hxz_e (by simp))
                (underlying_adj.mpr ⟨hOC.isDAG.ne_of_adj hwx, Or.inl hwx⟩)
            have hsame := hOC.isCactus.edges_iff_of_share c c' hc hc' ⟨s(w, x), hw_edge, hw_edge'⟩
            exact hz_c (walk_mem_support_of_mem_edges ((hsame _).mpr hxz_e) (by simp))
          exact hxs (hs_c_enter w x hw_not_c hx_c hwx)
      -- Induce smaller out-cactus `G'` on `V' = {x // x ∉ D}`.
      let V' := {x : V // x ∉ D}
      let G' : Digraph V' := ⟨fun a b => G.Adj a.1 b.1⟩
      have hOC' : IsOutCactus G' ⟨r, hr_not_D⟩ := hOC.induce_of_sinkClosed hr_not_D hD_closed
      have hcard' : Fintype.card V' < n := by
        rw [← hcard]
        have hlt :
            (Finset.univ.filter fun x : V => x ∉ D).card < (Finset.univ : Finset V).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            ?_⟩)
          intro heq
          have hy_f : y ∈ Finset.univ.filter (fun x : V => x ∉ D) := by
            rw [heq]; exact Finset.mem_univ y
          exact (Finset.mem_filter.mp hy_f).2 hy_in_D
        simpa [V', Fintype.card_subtype] using hlt
      obtain ⟨π', hgood'⟩ := ih (Fintype.card V') hcard' rfl hOC' k
      -- Predecessor preservation on `V'`.
      have hrtg_V' : ∀ a b : V', ReflTransGen G'.Adj a b ↔ ReflTransGen G.Adj a.1 b.1 := by
        intro a b
        constructor
        · intro hab
          induction hab with
          | refl => exact ReflTransGen.refl
          | tail _ e ih' => exact ReflTransGen.tail ih' e
        · intro hab
          have haux : ∀ {p q : V} (hp : p ∉ D) (hq : q ∉ D), ReflTransGen G.Adj p q →
              ReflTransGen G'.Adj ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q hp hq hpq
            induction hpq with
            | refl => exact ReflTransGen.refl
            | @tail m q' hpm hmq ih' =>
              have hm : m ∉ D := fun hmD => hq (hD_closed m hmD q' hmq)
              exact ReflTransGen.tail (ih' hm) hmq
          exact haux a.2 b.2 hab
      -- Predecessor characterization for `x ∈ D`: `predClosed G x = predClosed G s ∪ (predClosed G
      -- x ∩ D)`.
      have hs_not_D : s ∉ D := fun h => h.2 rfl
      have hpred_s_not_D : ∀ w ∈ predClosed G s, w ∉ D := by
        intro w hw hwD
        have hsw := hOC.cycle_source_dominates hs_c_uniq hwD.1
        rcases reflTransGen_iff_eq_or_transGen.mp hsw with heq | htr
        · exact hwD.2 heq
        · exact (isDAG_iff.mp hOC.isDAG) s
            (transGen_trans_reflTransGen htr ((mem_predClosed G).mp hw))
      have hpred_D_decomp : ∀ x ∈ D, ∀ w, ReflTransGen G.Adj w x → w ∈ predClosed G s ∨ w ∈ D := by
        intro x hx w hwx
        induction hwx with
        | refl => exact Or.inr hx
        | @tail a b hwa hab ih' =>
          by_cases haD : a ∈ D
          · exact ih' haD
          · have has : a = s := by
              by_cases hac : a ∈ c.support
              · by_contra hne; exact haD ⟨hac, hne⟩
              · exact (hx.2 (hs_c_enter a b hac hx.1 hab)).elim
            subst has
            exact Or.inl ((mem_predClosed G).mpr hwa)
      -- Set up base labeling on `V`, `K'`, and topologically sorted list `L` of `D`.
      let baseLab : V → Option (Fin k) := fun v =>
        if hv : v ∉ D then π'.toLabeling ⟨v, hv⟩ else none
      let domS : Finset (Fin k) := dominatingAgents G' π' ⟨s, hs_not_D⟩
      let K' : Finset (Fin k) := Finset.univ \ domS
      let kList : List (Fin k) := K'.toList
      have hkList_nodup : kList.Nodup := K'.nodup_toList
      have hkList_mem : ∀ a : Fin k, a ∈ kList ↔ a ∈ K' := fun a => Finset.mem_toList
      let Dfin : Finset V := c.support.toFinset.erase s
      have hDfin_iff : ∀ x : V, x ∈ Dfin ↔ x ∈ D := by
        intro x; simp [Dfin, D, and_comm]
      -- Sort `Dfin` by increasing `(predClosed G x).card` (automatically topological, with `t`
      -- last!).
      let leCard : V → V → Bool := fun a b => decide ((predClosed G a).card ≤ (predClosed G b).card)
      let L : List V := Dfin.toList.mergeSort leCard
      have hL_perm : L.Perm Dfin.toList := List.mergeSort_perm Dfin.toList leCard
      have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr Dfin.nodup_toList
      have hL_mem : ∀ x : V, x ∈ L ↔ x ∈ D := fun x => by
        rw [hL_perm.mem_iff, Finset.mem_toList, hDfin_iff]
      have hL_len : L.length = Dfin.card := by
        rw [hL_perm.length_eq, Finset.length_toList]
      have hL_sorted : L.Pairwise (fun a b => leCard a b = true) :=
        List.pairwise_mergeSort (le := leCard)
          (trans := fun _ _ _ h1 h2 =>
            decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
          (total := fun a b => by
            rw [Bool.or_eq_true]
            by_cases hle : (predClosed G a).card ≤ (predClosed G b).card
            · exact Or.inl (decide_eq_true hle)
            · exact Or.inr (decide_eq_true (by omega)))
          Dfin.toList
      have hL_topo : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
          L[i] ∈ pred G L[j] → i < j := by
        intro i j hi hj hpred
        have hss : predClosed G L[i] ⊂ predClosed G L[j] := by
          rw [Finset.ssubset_iff_subset_ne]
          have htr := (mem_pred_of_isDAG G hOC.isDAG).mp hpred
          refine ⟨predClosed_subset_of_reflTransGen G htr.to_reflTransGen, fun heq => ?_⟩
          have hj_in : L[j] ∈ predClosed G L[i] := heq ▸ self_mem_predClosed G L[j]
          exact (isDAG_iff.mp hOC.isDAG) L[i]
            (transGen_trans_reflTransGen htr ((mem_predClosed G).mp hj_in))
        have hlt : (predClosed G L[i]).card < (predClosed G L[j]).card := Finset.card_lt_card hss
        by_contra hge
        have hji : j ≤ i := by omega
        rcases eq_or_lt_of_le hji with rfl | hjlt
        · exact Nat.lt_irrefl _ hlt
        · have hle := of_decide_eq_true (List.pairwise_iff_getElem.mp hL_sorted j i hj hi hjlt)
          omega
      have ht_in_D : t ∈ D := by
        refine ⟨ht_mem, fun hts => ?_⟩
        have hst := hOC.cycle_dominates_sink ht_uniq hy_mem_c
        rcases reflTransGen_iff_eq_or_transGen.mp hst with heq | htr
        · exact hy_in_D.2 (heq.symm.trans hts)
        · exact (isDAG_iff.mp hOC.isDAG) s (TransGen.head hsy (hts ▸ htr))
      have ht_last : ∀ (j : ℕ) (hj : j < L.length), L[j] = t → j + 1 = L.length := by
        intro j hj hjt
        by_contra hne
        have hlt : j + 1 < L.length := by omega
        have hnext_D : L[j + 1] ∈ D := (hL_mem _).mp (List.getElem_mem hlt)
        have hne_t : L[j + 1] ≠ t := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hL_nodup
          have hfin : (⟨j, hj⟩ : Fin L.length) = ⟨j + 1, hlt⟩ := hinj (hjt.trans heq.symm)
          have : j = j + 1 := congrArg Fin.val hfin
          omega
        have hpred_t : L[j + 1] ∈ pred G L[j] := by
          rw [hjt, mem_pred_of_isDAG G hOC.isDAG]
          exact (reflTransGen_iff_eq_or_transGen.mp
            (hOC.cycle_dominates_sink ht_uniq hnext_D.1)).resolve_left hne_t.symm
        have := hL_topo (j + 1) j hlt hj hpred_t
        omega
      let finalLab : V → Option (Fin k) := assignCycleAux G kList L 0 baseLab
      let π : Allocation V (Fin k) := Allocation.ofLabeling finalLab
      refine ⟨π, ?_⟩
      rw [isGood_iff_card_dominatingAgents]
      -- First verify goodness for every `v ∉ D`, then for every `v ∈ D` by strong induction on
      -- index in `L`.
      have hlab_outside : ∀ w (hw : w ∉ D), finalLab w = π'.toLabeling ⟨w, hw⟩ := by
        intro w hw
        have hwL : w ∉ L := fun h => hw ((hL_mem w).mp h)
        rw [show finalLab w = baseLab w from assignCycleAux_of_notMem G kList L 0 baseLab hwL]
        simp [baseLab, hw]
      have hgood_outside : ∀ v (hv : v ∉ D),
          (dominatingAgents G π v).card = min (Fintype.card (Fin k)) (predClosed G v).card := by
        intro v hv
        have hdom_eq : dominatingAgents G π v = dominatingAgents G' π' ⟨v, hv⟩ := by
          ext i
          simp only [mem_dominatingAgents, agentDominates_iff_predClosed, mem_predClosed,
            π, Allocation.toLabeling_ofLabeling]
          constructor
          · rintro ⟨w, hwv, hlw⟩
            have hw : w ∉ D := fun hwD => hv (by
              clear hv hlw
              induction hwv with
              | refl => exact hwD
              | tail _ e ih' => exact hD_closed _ ih' _ e)
            refine ⟨⟨w, hw⟩, (hrtg_V' ⟨w, hw⟩ ⟨v, hv⟩).mpr hwv, ?_⟩
            rw [← hlab_outside w hw]; exact hlw
          · rintro ⟨⟨w, hw⟩, hwv, hlw⟩
            exact ⟨w, (hrtg_V' ⟨w, hw⟩ ⟨v, hv⟩).mp hwv, by rw [hlab_outside w hw]; exact hlw⟩
        have hpred_eq : (predClosed G v).card = (predClosed G' ⟨v, hv⟩).card := by
          symm
          refine Finset.card_nbij Subtype.val (fun a ha => ?_)
            (fun _ _ _ _ heq => Subtype.ext heq) ?_
          · exact Finset.mem_coe.mpr ((mem_predClosed G).mpr
              ((hrtg_V' a ⟨v, hv⟩).mp ((mem_predClosed G').mp (Finset.mem_coe.mp ha))))
          · intro w hw
            have hwv := (mem_predClosed G).mp (Finset.mem_coe.mp hw)
            have hwD : w ∉ D := fun hwd => hv (by
              clear hdom_eq hv hw
              induction hwv with
              | refl => exact hwd
              | tail _ e ih' => exact hD_closed _ ih' _ e)
            exact ⟨⟨w, hwD⟩, Finset.mem_coe.mpr ((mem_predClosed G').mpr
              ((hrtg_V' ⟨w, hwD⟩ ⟨v, hv⟩).mpr hwv)), rfl⟩
        rw [hdom_eq, hpred_eq]
        exact (isGood_iff_card_dominatingAgents.mp hgood') ⟨v, hv⟩
      -- Every vertex `x ∈ D` assigned by `finalLab` gets either `none` or an agent in `K'`,
      -- and for `j < min kList.length L.length`, `finalLab L[j] = some kList[j]`.
      have hlab_at : ∀ (j : ℕ) (hj : j < L.length),
          finalLab L[j] =
            if h : j < kList.length then some kList[j]
            else kList.find? fun a =>
              decide (∀ y ∈ pred G L[j], finalLab y ≠ some a) := by
        intro j hj
        have hget := assignCycleAux_getElem G kList L hL_nodup 0 baseLab j hj
        dsimp only at hget
        simp only [Nat.zero_add] at hget
        change assignCycleAux G kList L 0 baseLab L[j] = _
        rw [hget]
        split_ifs with hjk
        · rfl
        · congr 1; funext a; congr 1
          refine propext (forall₂_congr fun y hy => ?_)
          have hagree : assignCycleAux G kList (L.take j) 0 baseLab y = finalLab y := by
            have hdrop : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
            -- `y ∉ L.drop j` because if `y ∈ L` then its index `< j` by `hL_topo`.
            have hy_not_drop : y ∉ L.drop j := by
              intro hyd
              obtain ⟨m, hm_lt, hmy⟩ := List.getElem_of_mem hyd
              rw [List.getElem_drop] at hmy
              have hm_L : j + m < L.length := by
                have := List.length_drop (i := j) (l := L); omega
              have hlt := hL_topo (j + m) j hm_L hj (hmy ▸ hy)
              omega
            -- Split `assignCycleAux` over `L.take j ++ L.drop j`.
            have hsplit : ∀ (A B : List V) (i₀ : ℕ) (f : V → Option (Fin k)),
                assignCycleAux G kList (A ++ B) i₀ f =
                  assignCycleAux G kList B (i₀ + A.length) (assignCycleAux G kList A i₀ f) := by
              intro A B
              induction A with
              | nil => intro i₀ f; simp [assignCycleAux]
              | cons hd tl ihA =>
                intro i₀ f
                simp only [List.cons_append, List.length_cons, assignCycleAux]
                rw [ihA]
                congr 1; omega
            change assignCycleAux G kList (L.take j) 0 baseLab y =
              assignCycleAux G kList L 0 baseLab y
            conv_rhs => rw [hdrop, hsplit]
            rw [assignCycleAux_of_notMem G kList (L.drop j) _ _ hy_not_drop]
          rw [hagree]
      have hlab_in_K' : ∀ x ∈ D, ∀ a : Fin k, finalLab x = some a → a ∈ K' := by
        intro x hx a ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL_mem x).mpr hx)
        rw [hlab_at j hj] at ha
        split_ifs at ha with hjk
        · rw [← Option.some.inj ha]
          exact (hkList_mem _).mp (List.getElem_mem hjk)
        · exact (hkList_mem a).mp (List.mem_of_find?_eq_some ha)
      -- Every vertex `x ∈ D` is dominated by all of `domS` (via `predClosed G s ⊆ predClosed G x`),
      -- and the remaining dominating agents are precisely `{finalLab y | y ∈ predClosed G x ∩ D}` ⊆
      -- `K'`.
      have hdom_D_split : ∀ x ∈ D,
          dominatingAgents G π x =
            domS ∪ Finset.univ.filter fun a : Fin k =>
              ∃ y ∈ predClosed G x, y ∈ D ∧ finalLab y = some a := by
        intro x hx
        ext a
        rw [Finset.mem_union]
        simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
          π, Allocation.toLabeling_ofLabeling, Finset.mem_filter, Finset.mem_univ, true_and, domS]
        constructor
        · rintro ⟨w, hwx, hlw⟩
          rcases hpred_D_decomp x hx w ((mem_predClosed G).mp hwx) with hws | hwD
          · left
            have hw_not_D : w ∉ D := hpred_s_not_D w hws
            refine ⟨⟨w, hw_not_D⟩, (mem_predClosed G').mpr
              ((hrtg_V' ⟨w, hw_not_D⟩ ⟨s, hs_not_D⟩).mpr ((mem_predClosed G).mp hws)), ?_⟩
            rw [← hlab_outside w hw_not_D]; exact hlw
          · exact Or.inr ⟨w, hwx, hwD, hlw⟩
        · rintro (⟨⟨w, hw⟩, hws, hlw⟩ | ⟨w, hwx, -, hlw⟩)
          · have hwx : w ∈ predClosed G x := (mem_predClosed G).mpr
              (((hrtg_V' ⟨w, hw⟩ ⟨s, hs_not_D⟩).mp ((mem_predClosed G').mp hws)).trans
                (hOC.cycle_source_dominates hs_c_uniq hx.1))
            exact ⟨w, hwx, by rw [hlab_outside w hw]; exact hlw⟩
          · exact ⟨w, hwx, hlw⟩
      have hgood_D : ∀ (j : ℕ) (hj : j < L.length),
          (dominatingAgents G π L[j]).card =
            min (Fintype.card (Fin k)) (predClosed G L[j]).card := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ihj =>
          intro hj
          have hxD : L[j] ∈ D := (hL_mem _).mp (List.getElem_mem hj)
          have hpred_split : (predClosed G L[j]).card =
              (predClosed G s).card + ((predClosed G L[j]).filter fun y => y ∈ D).card := by
            have hun : predClosed G L[j] =
                predClosed G s ∪ (predClosed G L[j]).filter fun y => y ∈ D := by
              ext w
              simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hw
                rcases hpred_D_decomp L[j] hxD w ((mem_predClosed G).mp hw) with hws | hwD
                · exact Or.inl hws
                · exact Or.inr ⟨hw, hwD⟩
              · rintro (hws | ⟨hw, -⟩)
                · exact (mem_predClosed G).mpr
                    (((mem_predClosed G).mp hws).trans
                      (hOC.cycle_source_dominates hs_c_uniq hxD.1))
                · exact hw
            have hdisj : Disjoint (predClosed G s) ((predClosed G L[j]).filter fun y => y ∈ D) := by
              rw [Finset.disjoint_left]
              intro w hws hwd
              exact hpred_s_not_D w hws (Finset.mem_filter.mp hwd).2
            conv_lhs => rw [hun]
            exact Finset.card_union_of_disjoint hdisj
          by_cases hjk : j < kList.length
          · -- **Type (i) assignment (`j < |K'|`)**
            -- Since `|K'| > 0`, `|domS| < k`, so by `{s}`-goodness of `π'`, `|domS| = |predClosed G
            -- s|`.
            have hK'_pos : 0 < K'.card := by
              have : kList.length = K'.card := Finset.length_toList K'
              omega
            have hdomS_lt : domS.card < Fintype.card (Fin k) := by
              have hcardK' : K'.card = Fintype.card (Fin k) - domS.card := by
                simp [K', Finset.card_sdiff]
              omega
            have hgood_s := hgood_outside s hs_not_D
            have hdomS_eq : domS.card = (predClosed G s).card := by
              have heq_dom : dominatingAgents G π s = domS := by
                ext i
                simp only [mem_dominatingAgents, agentDominates_iff_predClosed, mem_predClosed,
                  π, Allocation.toLabeling_ofLabeling, domS]
                constructor
                · rintro ⟨w, hws, hlw⟩
                  have hw : w ∉ D := hpred_s_not_D w ((mem_predClosed G).mpr hws)
                  exact ⟨⟨w, hw⟩, (hrtg_V' ⟨w, hw⟩ ⟨s, hs_not_D⟩).mpr hws,
                    by rw [← hlab_outside w hw]; exact hlw⟩
                · rintro ⟨⟨w, hw⟩, hws, hlw⟩
                  exact ⟨w, (hrtg_V' ⟨w, hw⟩ ⟨s, hs_not_D⟩).mp hws,
                    by rw [hlab_outside w hw]; exact hlw⟩
              rw [heq_dom] at hgood_s
              omega
            -- Every `y ∈ predClosed G L[j] ∩ D` has index `m ≤ j < kList.length`, so receives
            -- distinct `kList[m] ∈ K'`.
            let Dpred : Finset V := (predClosed G L[j]).filter fun y => y ∈ D
            let f_type1 : Finset (Fin k) :=
              Finset.univ.filter fun a : Fin k => ∃ y ∈ predClosed G L[j], y ∈ D ∧
                finalLab y = some a
            have hf_mem : ∀ a : Fin k, a ∈ f_type1 ↔
                ∃ y ∈ predClosed G L[j], y ∈ D ∧ finalLab y = some a := fun a => by
              simp [f_type1]
            have hdisj_dom : Disjoint domS f_type1 := by
              rw [Finset.disjoint_left]
              intro a haS haF
              obtain ⟨y, -, hyD, hly⟩ := (hf_mem a).mp haF
              exact (Finset.mem_sdiff.mp (hlab_in_K' y hyD a hly)).2 haS
            have hf_card : f_type1.card = Dpred.card := by
              symm
              refine Finset.card_nbij (fun y => if h : y ∈ L then
                  if h' : L.idxOf y < kList.length then kList[L.idxOf y] else ⟨0, by omega⟩
                else ⟨0, by omega⟩) (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ heq => ?_) (fun a ha => ?_)
              · have hyP := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
                have hyD := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
                have hyL : y ∈ L := (hL_mem y).mpr hyD
                have hidx_lt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hyL
                have hidx_le : L.idxOf y ≤ j := by
                  rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed G).mp hyP) with
                    heq | htr
                  · subst heq; rw [List.Nodup.idxOf_getElem hL_nodup j hj]
                  · have hlt := hL_topo (L.idxOf y) j hidx_lt hj (by
                      rw [List.getElem_idxOf hidx_lt]
                      exact (mem_pred_of_isDAG G hOC.isDAG).mpr htr)
                    omega
                have hidx_k : L.idxOf y < kList.length := by omega
                simp only [Finset.mem_coe, hyL, hidx_k, ↓reduceDIte]
                rw [hf_mem]
                refine ⟨y, hyP, hyD, ?_⟩
                have hget := hlab_at (L.idxOf y) hidx_lt
                rw [List.getElem_idxOf hidx_lt] at hget
                simpa [hidx_k] using hget
              · have hstep : ∀ y ∈ Dpred, y ∈ L ∧ L.idxOf y < kList.length := by
                  intro y hy
                  have hyP := (Finset.mem_filter.mp hy).1
                  have hyD := (Finset.mem_filter.mp hy).2
                  have hyL : y ∈ L := (hL_mem y).mpr hyD
                  have hidx_lt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hyL
                  have hidx_le : L.idxOf y ≤ j := by
                    rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed G).mp hyP) with
                      h0 | htr
                    · subst h0; rw [List.Nodup.idxOf_getElem hL_nodup j hj]
                    · have hlt := hL_topo (L.idxOf y) j hidx_lt hj
                        (by rw [List.getElem_idxOf hidx_lt]
                            exact (mem_pred_of_isDAG G hOC.isDAG).mpr htr)
                      omega
                  exact ⟨hyL, by omega⟩
                obtain ⟨h1L, h1k⟩ := hstep y₁ (Finset.mem_coe.mp hy₁)
                obtain ⟨h2L, h2k⟩ := hstep y₂ (Finset.mem_coe.mp hy₂)
                simp only [h1L, h1k, h2L, h2k, ↓reduceDIte] at heq
                have hfin_eq : (⟨L.idxOf y₁, h1k⟩ : Fin kList.length) = ⟨L.idxOf y₂, h2k⟩ :=
                  (List.nodup_iff_injective_getElem.mp hkList_nodup) heq
                have hidx_eq : L.idxOf y₁ = L.idxOf y₂ := congrArg Fin.val hfin_eq
                have h1lt := List.idxOf_lt_length_iff.mpr h1L
                have h2lt := List.idxOf_lt_length_iff.mpr h2L
                rw [← List.getElem_idxOf h1lt, ← List.getElem_idxOf h2lt]
                congr 1
              · obtain ⟨y, hyP, hyD, hly⟩ := (hf_mem a).mp (Finset.mem_coe.mp ha)
                have hyL : y ∈ L := (hL_mem y).mpr hyD
                have hidx_lt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hyL
                have hidx_le : L.idxOf y ≤ j := by
                  rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed G).mp hyP) with
                    h0 | htr
                  · subst h0; rw [List.Nodup.idxOf_getElem hL_nodup j hj]
                  · have hlt := hL_topo (L.idxOf y) j hidx_lt hj
                      (by rw [List.getElem_idxOf hidx_lt]
                          exact (mem_pred_of_isDAG G hOC.isDAG).mpr htr)
                    omega
                have hidx_k : L.idxOf y < kList.length := by omega
                have hget := hlab_at (L.idxOf y) hidx_lt
                rw [List.getElem_idxOf hidx_lt] at hget
                simp only [hidx_k, ↓reduceDIte] at hget
                rw [hget, Option.some.injEq] at hly
                refine ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hyP, hyD⟩), ?_⟩
                simp only [hyL, hidx_k, ↓reduceDIte]
                exact hly
            have hle_k : (dominatingAgents G π L[j]).card ≤ Fintype.card (Fin k) := by
              simpa [Finset.card_univ] using Finset.card_le_univ (dominatingAgents G π L[j])
            have hdom_eq_f : dominatingAgents G π L[j] = domS ∪ f_type1 := by
              rw [hdom_D_split L[j] hxD]
              ext a; simp [hf_mem]
            rw [hdom_eq_f, Finset.card_union_of_disjoint hdisj_dom, hf_card,
              hdomS_eq, ← hpred_split] at hle_k ⊢
            omega
          · -- **Type (ii) assignment (`j ≥ |K'|`)**
            by_cases hjt : L[j] = t
            · -- Sink `t` of `c`: all `|K'|` type-(i) vertices lie in `pred G t`, so all of `Fin k`
              -- dominates `t`.
              have hdom_univ : dominatingAgents G π L[j] = Finset.univ := by
                rw [hdom_D_split L[j] hxD]
                ext a
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                by_cases haS : a ∈ domS
                · exact Or.inl haS
                · right
                  have haK' : a ∈ kList :=
                    (hkList_mem a).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩)
                  obtain ⟨m, hm_k, rfl⟩ := List.getElem_of_mem haK'
                  have hm_L : m < L.length := by omega
                  have hmD : L[m] ∈ D := (hL_mem _).mp (List.getElem_mem hm_L)
                  have hm_pred : L[m] ∈ predClosed G L[j] := by
                    rw [hjt, mem_predClosed]
                    exact hOC.cycle_dominates_sink ht_uniq hmD.1
                  have hmlab := hlab_at m hm_L
                  simp only [hm_k, ↓reduceDIte] at hmlab
                  exact ⟨L[m], hm_pred, hmD, hmlab⟩
              rw [hdom_univ, Finset.card_univ]
              -- Also `|predClosed G t| ≥ |K'| + |domS| = k` (Wait: need `|predClosed G s| ≥
              -- |domS|`, which holds since `|domS| ≤ |predClosed G s|`!).
              have hdomS_le : domS.card ≤ (predClosed G s).card := by
                have hle0 : domS.card ≤ (predClosed G' ⟨s, hs_not_D⟩).card :=
                  card_dominatingAgents_le_card_predClosed G' π' ⟨s, hs_not_D⟩
                have hpeq : (predClosed G' ⟨s, hs_not_D⟩).card = (predClosed G s).card := by
                  refine Finset.card_nbij Subtype.val (fun a ha => ?_)
                    (fun _ _ _ _ heq => Subtype.ext heq) ?_
                  · exact Finset.mem_coe.mpr ((mem_predClosed G).mpr
                      ((hrtg_V' a ⟨s,
                        hs_not_D⟩).mp ((mem_predClosed G').mp (Finset.mem_coe.mp ha))))
                  · intro w hw
                    have hwD := hpred_s_not_D w (Finset.mem_coe.mp hw)
                    exact ⟨⟨w, hwD⟩, Finset.mem_coe.mpr ((mem_predClosed G').mpr
                      ((hrtg_V' ⟨w, hwD⟩ ⟨s, hs_not_D⟩).mpr
                        ((mem_predClosed G).mp (Finset.mem_coe.mp hw)))), rfl⟩
                omega
              have hDpred_ge : K'.card ≤ ((predClosed G L[j]).filter fun y => y ∈ D).card := by
                have hsub : Dfin ⊆ (predClosed G L[j]).filter fun y => y ∈ D := by
                  intro y hy
                  have hyD := (hDfin_iff y).mp hy
                  exact Finset.mem_filter.mpr
                    ⟨by rw [hjt, mem_predClosed]; exact hOC.cycle_dominates_sink ht_uniq hyD.1,
                      hyD⟩
                have hc1 := Finset.card_le_card hsub
                have hc3 : kList.length = K'.card := Finset.length_toList K'
                omega
              have hsumK : domS.card + K'.card = Fintype.card (Fin k) := by
                have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ domS)
                rw [Finset.card_univ] at h
                change K'.card + domS.card = Fintype.card (Fin k) at h
                omega
              omega
            · -- Non-sink `x = L[j] ∈ D \ {t}`: unique parent `p ∈ c.support`!
              obtain ⟨p, hp_c, hp_in⟩ :=
                hOC.cycle_inNeighbors_nonSink hc hs_c_enter ht_uniq hs_c_uniq
                  hxD.1 hxD.2 hjt
              have hp_pred : pred G L[j] = predClosed G p := by
                rw [pred_eq_biUnion_inNeighbors G hOC.isDAG L[j], hp_in, Finset.singleton_biUnion]
              have hp_good : (dominatingAgents G π p).card =
                  min (Fintype.card (Fin k)) (predClosed G p).card := by
                by_cases hps : p = s
                · subst hps; exact hgood_outside p hs_not_D
                · have hpD : p ∈ D := ⟨hp_c, hps⟩
                  obtain ⟨m, hmL, hmp⟩ := List.getElem_of_mem ((hL_mem p).mpr hpD)
                  have hmj : m < j := hL_topo m j hmL hj
                    (by rw [hmp, hp_pred]; exact self_mem_predClosed G p)
                  rw [← hmp]; exact ihj m hmj hmL
              have hlab_j := hlab_at j hj
              simp only [hjk, ↓reduceDIte] at hlab_j
              cases hfind : kList.find? (fun a => decide (∀ y ∈ pred G L[j], finalLab y ≠
                some a)) with
              | none =>
                -- Every `a ∈ K'` already dominates `L[j]` via `pred G L[j]`, and every `a ∈ domS`
                -- dominates `L[j]` via `s`.
                have hdom_univ : dominatingAgents G π L[j] = Finset.univ := by
                  ext a
                  simp only [Finset.mem_univ, iff_true]
                  by_cases haS : a ∈ domS
                  · rw [hdom_D_split L[j] hxD]; exact Finset.mem_union_left _ haS
                  · have haK : a ∈ kList :=
                      (hkList_mem a).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩)
                    have hnot := List.find?_eq_none.mp hfind a haK
                    simp only [decide_eq_true_eq, not_forall, Classical.not_not] at hnot
                    obtain ⟨y, hyp, hly⟩ := hnot
                    rw [mem_dominatingAgents, agentDominates_iff_predClosed]
                    exact ⟨y, (mem_predClosed G).mpr
                        ((mem_pred_of_isDAG G hOC.isDAG).mp hyp).to_reflTransGen,
                      by rw [Allocation.toLabeling_ofLabeling]; exact hly⟩
                rw [hdom_univ, Finset.card_univ]
                have hle_p := card_dominatingAgents_le_card_predClosed G π L[j]
                rw [hdom_univ, Finset.card_univ] at hle_p
                omega
              | some a =>
                rw [hfind] at hlab_j
                have ha_not : ∀ y ∈ pred G L[j], finalLab y ≠ some a := by
                  have hs := @List.find?_some _
                    (fun b => decide (∀ y ∈ pred G L[j], finalLab y ≠ some b)) _ _ hfind
                  exact of_decide_eq_true hs
                have ha_not_p : a ∉ dominatingAgents G π p := by
                  rw [mem_dominatingAgents, agentDominates_iff_predClosed]
                  rintro ⟨y, hyp, hly⟩
                  rw [Allocation.toLabeling_ofLabeling] at hly
                  exact ha_not y (hp_pred ▸ hyp) hly
                have hdom_j : dominatingAgents G π L[j] = insert a (dominatingAgents G π p) := by
                  ext b
                  simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                    predClosed_eq_insert_pred, hp_pred, Finset.mem_insert,
                    π, Allocation.toLabeling_ofLabeling]
                  constructor
                  · rintro ⟨y, rfl | hyp, hly⟩
                    · left; rw [hlab_j] at hly; exact (Option.some.inj hly).symm
                    · exact Or.inr ⟨y, hyp, hly⟩
                  · rintro (rfl | ⟨y, hyp, hly⟩)
                    · exact ⟨L[j], Or.inl rfl, hlab_j⟩
                    · exact ⟨y, Or.inr hyp, hly⟩
                have hp_lt_k : (dominatingAgents G π p).card < Fintype.card (Fin k) := by
                  have hsub : dominatingAgents G π p ⊂ Finset.univ := by
                    rw [Finset.ssubset_iff_subset_ne]
                    exact ⟨Finset.subset_univ _, fun heq => ha_not_p (heq ▸ Finset.mem_univ a)⟩
                  simpa [Finset.card_univ] using Finset.card_lt_card hsub
                have hpred_j_card : (predClosed G L[j]).card = (predClosed G p).card + 1 := by
                  rw [card_predClosed, hp_pred]
                rw [hdom_j, Finset.card_insert_of_notMem ha_not_p, hpred_j_card]
                omega
      intro v
      by_cases hv : v ∈ D
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL_mem v).mpr hv)
        exact hgood_D j hj
      · exact hgood_outside v hv
    · -- **Case 1: Leaf bridge `s → y` (not in any simple cycle of `underlying G`).**
      have hy_sink : ∀ z : V, ¬ G.Adj y z := by
        intro z hyz
        apply hno_bs_after y (TransGen.single hsy)
        refine ⟨z, hyz, fun c' hc' hyz_e w hw hwy => ?_⟩
        -- If `G.Adj w y` with `w ∈ c'.support`, could `w = s`? No, else `s(s, y) ∈ c'.edges`!
        have hws : w ≠ s := fun h0 =>
          hcyc ⟨_, c', hc', IsCactus.no_chord hOC.isCactus hc' (h0 ▸ hw)
            (walk_mem_support_of_mem_edges hyz_e (by simp))
            (underlying_adj.mpr ⟨hOC.isDAG.ne_of_adj hsy, Or.inl hsy⟩)⟩
        obtain ⟨c₀, hc₀, hsy_e, -⟩ := hOC.exists_cycle_of_two_inNeighbors hsy hwy hws.symm
        exact hcyc ⟨y, c₀, hc₀, hsy_e⟩
      have hy_in : inNeighbors G y = {s} := by
        ext w
        rw [mem_inNeighbors, Finset.mem_singleton]
        constructor
        · intro hwy
          by_contra hws
          obtain ⟨c₀, hc₀, hsy_e, -⟩ := hOC.exists_cycle_of_two_inNeighbors hsy hwy
            (Ne.symm hws)
          exact hcyc ⟨y, c₀, hc₀, hsy_e⟩
        · rintro rfl; exact hsy
      have hr_ne_y : r ≠ y := fun h0 => hOC.not_adj_root s (h0 ▸ hsy)
      have hD_closed : ∀ x ∈ ({y} : Set V), ∀ z : V, G.Adj x z → z ∈ ({y} : Set V) := by
        intro x hx z hxz; simp only [Set.mem_singleton_iff] at hx; subst hx
        exact (hy_sink z hxz).elim
      let V' := {x : V // x ∉ ({y} : Set V)}
      let G' : Digraph V' := ⟨fun a b => G.Adj a.1 b.1⟩
      have hOC' : IsOutCactus G' ⟨r, hr_ne_y⟩ := hOC.induce_of_sinkClosed hr_ne_y hD_closed
      have hcard' : Fintype.card V' < n := by
        rw [← hcard]
        have hlt : (Finset.univ.filter fun x : V => x ∉ ({y} : Set V)).card <
            (Finset.univ : Finset V).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            ?_⟩)
          intro heq
          have hyf : y ∈ Finset.univ.filter (fun x : V => x ∉ ({y} : Set V)) := by
            rw [heq]; exact Finset.mem_univ y
          exact (Finset.mem_filter.mp hyf).2 rfl
        simpa [V', Fintype.card_subtype] using hlt
      obtain ⟨π', hgood'⟩ := ih (Fintype.card V') hcard' rfl hOC' k
      have hs_ne_y : s ∉ ({y} : Set V) := fun h0 => hOC.isDAG.ne_of_adj hsy h0
      let domS : Finset (Fin k) := dominatingAgents G' π' ⟨s, hs_ne_y⟩
      let yLab : Option (Fin k) :=
        if h : (Finset.univ \ domS).Nonempty then some h.choose else none
      let π : Allocation V (Fin k) := Allocation.ofLabeling fun v =>
        if hv : v ∉ ({y} : Set V) then π'.toLabeling ⟨v, hv⟩ else yLab
      have hrtg_V' : ∀ a b : V', ReflTransGen G'.Adj a b ↔ ReflTransGen G.Adj a.1 b.1 := by
        intro a b
        constructor
        · intro hab
          induction hab with
          | refl => exact ReflTransGen.refl
          | tail _ e ih' => exact ReflTransGen.tail ih' e
        · intro hab
          have haux : ∀ {p q : V} (hp : p ∉ ({y} : Set V)) (hq : q ∉ ({y} : Set V)),
              ReflTransGen G.Adj p q → ReflTransGen G'.Adj ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q hp hq hpq
            induction hpq with
            | refl => exact ReflTransGen.refl
            | @tail m q' hpm hmq ih' =>
              have hm : m ∉ ({y} : Set V) := fun hmD => hq (hD_closed m hmD q' hmq)
              exact ReflTransGen.tail (ih' hm) hmq
          exact haux a.2 b.2 hab
      have hdom_outside : ∀ v (hv : v ∉ ({y} : Set V)),
          dominatingAgents G π v = dominatingAgents G' π' ⟨v, hv⟩ ∧
          (predClosed G v).card = (predClosed G' ⟨v, hv⟩).card := by
        intro v hv
        refine ⟨?_, ?_⟩
        · ext i
          simp only [mem_dominatingAgents, agentDominates_iff_predClosed, mem_predClosed,
            π, Allocation.toLabeling_ofLabeling]
          constructor
          · rintro ⟨w, hwv, hlw⟩
            have hw : w ∉ ({y} : Set V) := fun hwd => hv (by
              clear hv hlw
              induction hwv with
              | refl => exact hwd
              | tail _ e ih' => exact hD_closed _ ih' _ e)
            simp only [hw] at hlw
            exact ⟨⟨w, hw⟩, (hrtg_V' ⟨w, hw⟩ ⟨v, hv⟩).mpr hwv, hlw⟩
          · rintro ⟨⟨w, hw⟩, hwv, hlw⟩
            exact ⟨w, (hrtg_V' ⟨w, hw⟩ ⟨v, hv⟩).mp hwv, by simp [hw, hlw]⟩
        · symm
          refine Finset.card_nbij Subtype.val (fun a ha => ?_)
            (fun _ _ _ _ heq => Subtype.ext heq) ?_
          · exact Finset.mem_coe.mpr ((mem_predClosed G).mpr
              ((hrtg_V' a ⟨v, hv⟩).mp ((mem_predClosed G').mp (Finset.mem_coe.mp ha))))
          · intro w hw
            have hwv := (mem_predClosed G).mp (Finset.mem_coe.mp hw)
            have hwD : w ∉ ({y} : Set V) := fun hwd => hv (by
              clear hv hw
              induction hwv with
              | refl => exact hwd
              | tail _ e ih' => exact hD_closed _ ih' _ e)
            exact ⟨⟨w, hwD⟩, Finset.mem_coe.mpr ((mem_predClosed G').mpr
              ((hrtg_V' ⟨w, hwD⟩ ⟨v, hv⟩).mpr hwv)), rfl⟩
      refine ⟨π, ?_⟩
      rw [isGood_iff_card_dominatingAgents]
      intro v
      by_cases hvy : v = y
      · subst hvy
        have hpred_y : pred G v = predClosed G s := by
          rw [pred_eq_biUnion_inNeighbors G hOC.isDAG v, hy_in, Finset.singleton_biUnion]
        have hpred_y_card : (predClosed G v).card = (predClosed G s).card + 1 := by
          rw [card_predClosed, hpred_y]
        have hdom_s := hdom_outside s hs_ne_y
        have hgood_s := (isGood_iff_card_dominatingAgents.mp hgood') ⟨s, hs_ne_y⟩
        rw [← hdom_s.2] at hgood_s
        by_cases hne : (Finset.univ \ domS).Nonempty
        · let a := hne.choose
          have ha_not : a ∉ domS := (Finset.mem_sdiff.mp hne.choose_spec).2
          have hdom_y : dominatingAgents G π v = insert a domS := by
            ext i
            rw [Finset.mem_insert]
            change i ∈ dominatingAgents G π v ↔ i = a ∨ i ∈ dominatingAgents G' π' ⟨s, hs_ne_y⟩
            rw [← hdom_s.1]
            simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
              predClosed_eq_insert_pred, hpred_y, Finset.mem_insert,
              π, Allocation.toLabeling_ofLabeling]
            constructor
            · rintro ⟨w, rfl | hws, hlw⟩
              · left
                simp only [Set.mem_singleton_iff, not_true_eq_false, ↓reduceDIte, yLab, hne,
                  Option.some.injEq] at hlw
                exact hlw.symm
              · exact Or.inr ⟨w, hws, hlw⟩
            · rintro (rfl | ⟨w, hws, hlw⟩)
              · refine ⟨v, Or.inl rfl, ?_⟩
                simp only [Set.mem_singleton_iff, not_true_eq_false, ↓reduceDIte, yLab, hne]
                rfl
              · exact ⟨w, Or.inr hws, hlw⟩
          have hdomS_lt : domS.card < Fintype.card (Fin k) := by
            have hsub : domS ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun heq => ha_not (heq ▸ Finset.mem_univ a)⟩
            simpa [Finset.card_univ] using Finset.card_lt_card hsub
          rw [hdom_y, Finset.card_insert_of_notMem ha_not, hpred_y_card]
          change domS.card = min (Fintype.card (Fin k)) (predClosed G s).card at hgood_s
          omega
        · have hdomS_univ : domS = Finset.univ := by
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
            exact Finset.eq_univ_iff_forall.mpr fun a => hne (Finset.mem_univ a)
          have hdom_y : dominatingAgents G π v = Finset.univ := by
            ext i
            simp only [Finset.mem_univ, iff_true]
            have hi : i ∈ dominatingAgents G π s := by
              rw [hdom_s.1]; change i ∈ domS; rw [hdomS_univ]; exact Finset.mem_univ i
            rw [mem_dominatingAgents, agentDominates_iff_predClosed] at hi ⊢
            obtain ⟨w, hws, hlw⟩ := hi
            exact ⟨w, predClosed_subset_of_reflTransGen G (ReflTransGen.single hsy) hws, hlw⟩
          rw [hdom_y, Finset.card_univ, hpred_y_card]
          change domS.card = min (Fintype.card (Fin k)) (predClosed G s).card at hgood_s
          rw [hdomS_univ, Finset.card_univ] at hgood_s
          omega
      · have hvo := hdom_outside v hvy
        rw [hvo.1, hvo.2]
        exact (isGood_iff_card_dominatingAgents.mp hgood') ⟨v, hvy⟩

/-- **Theorem `thm:out-cactus` (optimality)**: every finite out-cactus admits an optimal
allocation minimizing total dissatisfaction for every number `k` of agents. -/
theorem isOutCactus_exists_optimal_allocation
    {G : Digraph V} {r : V} (h : IsOutCactus G r) (k : ℕ) :
    ∃ π : Allocation V (Fin k), IsOptimal G π := by
  obtain ⟨π, hgood⟩ := isOutCactus_exists_good_allocation h k
  exact ⟨π, hgood.isOptimal⟩

end OutCactusGood

/-! ### Non-trivial out-cactus witness and incomparability with `s,t`-series-parallel graphs -/

/-- A concrete 7-vertex out-cactus with two cycles (`0-1-3-2-0` and `3-4-5-3`), a bridge (`1→6`),
root `0`, and two distinct sinks (`5` and `6`). Witnesses Theorem 15 and the incomparability
remark (`main.tex` line 1232). -/
def exampleOutCactus : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 1 ∧ v = 6)

/-- Helper: every simple cycle in `underlying exampleOutCactus` is either the 4-cycle
`{0, 1, 2, 3}` or the 3-cycle `{3, 4, 5}`. -/
private theorem exampleOutCactus_cycle_cases {u : Fin 7}
    {c : (underlying exampleOutCactus).Walk u u} (hc : c.IsCycle) :
    (∀ e, e ∈ c.edges ↔ e ∈ ({s(0, 1), s(0, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 7)))) ∨
    (∀ e, e ∈ c.edges ↔ e ∈ ({s(3, 4), s(3, 5), s(4, 5)} : Finset (Sym2 (Fin 7)))) := by
  -- `6` has degree 1 (`1` is its only neighbor), so `6 ∉ c.support`.
  have h6_not : (6 : Fin 7) ∉ c.support := by
    intro h6
    obtain ⟨w₁, w₂, hne, he1, he2, -⟩ := isCycle_incident_edges hc h6
    have hadj1 : (underlying exampleOutCactus).Adj 6 w₁ := c.adj_of_mem_edges he1
    have hadj2 : (underlying exampleOutCactus).Adj 6 w₂ := c.adj_of_mem_edges he2
    have h1 : w₁ = 1 := by
      rw [underlying_adj] at hadj1; fin_cases w₁ <;> simp [exampleOutCactus] at hadj1 ⊢
    have h2 : w₂ = 1 := by
      rw [underlying_adj] at hadj2; fin_cases w₂ <;> simp [exampleOutCactus] at hadj2 ⊢
    exact hne (h1.trans h2.symm)
  -- `3` is a cut vertex separating `{0, 1, 2}` from `{4, 5}`.
  -- Every vertex `v ∈ {0, 1, 2}` in `c.support` has only neighbors in `{0, 1, 2, 3}` (since `6 ∉
  -- c.support`),
  -- and every vertex `v ∈ {4, 5}` in `c.support` has only neighbors in `{3, 4, 5}`.
  have h_only_deg2 : ∀ (v a b : Fin 7), v ∈ c.support →
      (∀ x : Fin 7, (underlying exampleOutCactus).Adj v x → x ≠ 6 → x = a ∨ x = b) →
      s(v, a) ∈ c.edges ∧ s(v, b) ∈ c.edges := by
    intro v a b hv hall
    obtain ⟨w₁, w₂, hne, he1, he2, -⟩ := isCycle_incident_edges hc hv
    have h1 := hall w₁ (c.adj_of_mem_edges he1)
      (fun h => h6_not (walk_mem_support_of_mem_edges he1 (by simp [h])))
    have h2 := hall w₂ (c.adj_of_mem_edges he2)
      (fun h => h6_not (walk_mem_support_of_mem_edges he2 (by simp [h])))
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨he1, he2⟩
    · exact ⟨he2, he1⟩
    · exact (hne rfl).elim
  by_cases h45 : (4 : Fin 7) ∈ c.support ∨ (5 : Fin 7) ∈ c.support
  · right
    have h345 : s((3 : Fin 7), 4) ∈ c.edges ∧ s((3 : Fin 7), 5) ∈ c.edges ∧
        s((4 : Fin 7), 5) ∈ c.edges := by
      rcases h45 with h4 | h5
      · have h4e := h_only_deg2 4 3 5 h4 (by
          intro x hx _; rw [underlying_adj] at hx
          fin_cases x <;> simp [exampleOutCactus] at hx ⊢)
        have h5 : (5 : Fin 7) ∈ c.support := walk_mem_support_of_mem_edges h4e.2 (by simp)
        have h5e := h_only_deg2 5 3 4 h5 (by
          intro x hx _; rw [underlying_adj] at hx
          fin_cases x <;> simp [exampleOutCactus] at hx ⊢)
        exact ⟨by simpa [Sym2.eq_swap] using h4e.1, by simpa [Sym2.eq_swap] using h5e.1, h4e.2⟩
      · have h5e := h_only_deg2 5 3 4 h5 (by
          intro x hx _; rw [underlying_adj] at hx
          fin_cases x <;> simp [exampleOutCactus] at hx ⊢)
        have h4 : (4 : Fin 7) ∈ c.support := walk_mem_support_of_mem_edges h5e.2 (by simp)
        have h4e := h_only_deg2 4 3 5 h4 (by
          intro x hx _; rw [underlying_adj] at hx
          fin_cases x <;> simp [exampleOutCactus] at hx ⊢)
        exact ⟨by simpa [Sym2.eq_swap] using h4e.1, by simpa [Sym2.eq_swap] using h5e.1, h4e.2⟩
    have h3 : (3 : Fin 7) ∈ c.support := walk_mem_support_of_mem_edges h345.1 (by simp)
    -- `3` already has two incident edges `s(3, 4)` and `s(3, 5)` in `c`, so no other edge incident
    -- to `3` is in `c`!
    obtain ⟨w₁, w₂, hne3, he31, he32, huniq3⟩ := isCycle_incident_edges hc h3
    have hno13 : s((1 : Fin 7), 3) ∉ c.edges := by
      intro h13
      have h3m : ∀ x, s((3 : Fin 7), x) ∈ c.edges → x = w₁ ∨ x = w₂ := by
        intro x hx
        rcases huniq3 s(3, x) hx (by simp) with heq | heq <;>
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · first | exact Or.inl rfl | exact Or.inr rfl
          · first | exact Or.inl rfl | exact Or.inr rfl
      rcases h3m 4 h345.1 with h4 | h4 <;>
      rcases h3m 5 h345.2.1 with h5 | h5 <;>
      rcases h3m 1 (by simpa [Sym2.eq_swap] using h13) with h1 | h1 <;>
      first
      | exact (by decide : (4 : Fin 7) ≠ 5) (h4.trans h5.symm)
      | exact (by decide : (4 : Fin 7) ≠ 1) (h4.trans h1.symm)
      | exact (by decide : (5 : Fin 7) ≠ 1) (h5.trans h1.symm)
    have hno23 : s((2 : Fin 7), 3) ∉ c.edges := by
      intro h23
      have h3m : ∀ x, s((3 : Fin 7), x) ∈ c.edges → x = w₁ ∨ x = w₂ := by
        intro x hx
        rcases huniq3 s(3, x) hx (by simp) with heq | heq <;>
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · first | exact Or.inl rfl | exact Or.inr rfl
          · first | exact Or.inl rfl | exact Or.inr rfl
      rcases h3m 4 h345.1 with h4 | h4 <;>
      rcases h3m 5 h345.2.1 with h5 | h5 <;>
      rcases h3m 2 (by simpa [Sym2.eq_swap] using h23) with h2 | h2 <;>
      first
      | exact (by decide : (4 : Fin 7) ≠ 5) (h4.trans h5.symm)
      | exact (by decide : (4 : Fin 7) ≠ 2) (h4.trans h2.symm)
      | exact (by decide : (5 : Fin 7) ≠ 2) (h5.trans h2.symm)
    -- Consequently `1 ∉ c.support`, `2 ∉ c.support`, `0 ∉ c.support`.
    have h1_not : (1 : Fin 7) ∉ c.support := fun h1 =>
      hno13 (h_only_deg2 1 0 3 h1 (by
        intro x hx hx6; rw [underlying_adj] at hx
        fin_cases x <;> simp [exampleOutCactus] at hx hx6 ⊢)).2
    have h2_not : (2 : Fin 7) ∉ c.support := fun h2 =>
      hno23 (h_only_deg2 2 0 3 h2 (by
        intro x hx _; rw [underlying_adj] at hx
        fin_cases x <;> simp [exampleOutCactus] at hx ⊢)).2
    have h0_not : (0 : Fin 7) ∉ c.support := fun h0 =>
      h1_not (walk_mem_support_of_mem_edges (h_only_deg2 0 1 2 h0 (by
        intro x hx _; rw [underlying_adj] at hx
        fin_cases x <;> simp [exampleOutCactus] at hx ⊢)).1 (by simp))
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        have ha : a ∈ c.support := walk_mem_support_of_mem_edges he (by simp)
        have hb : b ∈ c.support := walk_mem_support_of_mem_edges he (by simp)
        have hadj := c.adj_of_mem_edges he
        rw [underlying_adj] at hadj
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd ha h0_not | exact absurd ha h1_not | exact absurd ha h2_not
          | exact absurd ha h6_not | exact absurd hb h0_not | exact absurd hb h1_not
          | exact absurd hb h2_not | exact absurd hb h6_not
          | simp [exampleOutCactus] at hadj ⊢
      · rintro (h | h | h) <;> rw [h]
        · exact h345.1
        · exact h345.2.1
        · exact h345.2.2
  · left
    push Not at h45
    -- Since `c.support` is nonempty and disjoint from `{4, 5, 6}`, it contains a vertex in `{0, 1,
    -- 2}`
    -- (cannot be `{3}` alone since `c` is a cycle of length ≥ 3).
    have h012 : (0 : Fin 7) ∈ c.support ∨ (1 : Fin 7) ∈ c.support ∨ (2 : Fin 7) ∈ c.support := by
      obtain ⟨w₁, w₂, hne, he1, -, -⟩ := isCycle_incident_edges hc c.start_mem_support
      have hu_ne : u ∈ c.support := c.start_mem_support
      have hw1 : w₁ ∈ c.support := walk_mem_support_of_mem_edges he1 (by simp)
      fin_cases u
      · exact Or.inl hu_ne
      · exact Or.inr (Or.inl hu_ne)
      · exact Or.inr (Or.inr hu_ne)
      · fin_cases w₁
        · exact Or.inl hw1
        · exact Or.inr (Or.inl hw1)
        · exact Or.inr (Or.inr hw1)
        · exact ((c.adj_of_mem_edges he1).ne rfl).elim
        · exact (h45.1 hw1).elim
        · exact (h45.2 hw1).elim
        · exact (h6_not hw1).elim
      · exact (h45.1 hu_ne).elim
      · exact (h45.2 hu_ne).elim
      · exact (h6_not hu_ne).elim
    have hall4 : s((0 : Fin 7), 1) ∈ c.edges ∧ s((0 : Fin 7), 2) ∈ c.edges ∧
        s((1 : Fin 7), 3) ∈ c.edges ∧ s((2 : Fin 7), 3) ∈ c.edges := by
      have h0_imp : (0 : Fin 7) ∈ c.support →
          s((0 : Fin 7), 1) ∈ c.edges ∧ s((0 : Fin 7), 2) ∈ c.edges ∧
          s((1 : Fin 7), 3) ∈ c.edges ∧ s((2 : Fin 7), 3) ∈ c.edges := by
        intro h0
        have h0e := h_only_deg2 0 1 2 h0 (by
          intro x hx _; rw [underlying_adj] at hx; fin_cases x <;> simp [exampleOutCactus] at hx ⊢)
        have h1 : (1 : Fin 7) ∈ c.support := walk_mem_support_of_mem_edges h0e.1 (by simp)
        have h2 : (2 : Fin 7) ∈ c.support := walk_mem_support_of_mem_edges h0e.2 (by simp)
        have h1e := h_only_deg2 1 0 3 h1 (by
          intro x hx hx6; rw [underlying_adj] at hx
          fin_cases x <;> simp [exampleOutCactus] at hx hx6 ⊢)
        have h2e := h_only_deg2 2 0 3 h2 (by
          intro x hx _; rw [underlying_adj] at hx; fin_cases x <;> simp [exampleOutCactus] at hx ⊢)
        exact ⟨h0e.1, h0e.2, h1e.2, h2e.2⟩
      rcases h012 with h0 | h1 | h2
      · exact h0_imp h0
      · have h1e := h_only_deg2 1 0 3 h1 (by
          intro x hx hx6; rw [underlying_adj] at hx
          fin_cases x <;> simp [exampleOutCactus] at hx hx6 ⊢)
        exact h0_imp (walk_mem_support_of_mem_edges h1e.1 (by simp))
      · have h2e := h_only_deg2 2 0 3 h2 (by
          intro x hx _; rw [underlying_adj] at hx; fin_cases x <;> simp [exampleOutCactus] at hx ⊢)
        exact h0_imp (walk_mem_support_of_mem_edges h2e.1 (by simp))
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        have ha : a ∈ c.support := walk_mem_support_of_mem_edges he (by simp)
        have hb : b ∈ c.support := walk_mem_support_of_mem_edges he (by simp)
        have hadj := c.adj_of_mem_edges he
        rw [underlying_adj] at hadj
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd ha h45.1 | exact absurd ha h45.2 | exact absurd ha h6_not
          | exact absurd hb h45.1 | exact absurd hb h45.2 | exact absurd hb h6_not
          | simp [exampleOutCactus] at hadj ⊢
      · rintro (h | h | h | h) <;> rw [h]
        · exact hall4.1
        · exact hall4.2.1
        · exact hall4.2.2.1
        · exact hall4.2.2.2

theorem exampleOutCactus_isOutCactus : IsOutCactus exampleOutCactus 0 := by
  have hdag : IsDAG exampleOutCactus := by
    rw [isDAG_iff]
    intro v hv
    have hlt : ∀ a b : Fin 7, TransGen exampleOutCactus.Adj a b → a.val < b.val := by
      intro a b h
      induction h with
      | single e =>
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ e ih =>
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact Nat.lt_irrefl v.val (hlt v v hv)
  rw [isOutCactus_iff]
  refine ⟨hdag, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- IsCactus
    rw [isCactus_iff]
    intro u₁ u₂ c₁ c₂ hc₁ hc₂ ⟨e₀, he1, he2⟩ e
    rcases exampleOutCactus_cycle_cases hc₁ with h1 | h1 <;>
    rcases exampleOutCactus_cycle_cases hc₂ with h2 | h2
    · rw [h1, h2]
    · exfalso
      rw [h1] at he1; rw [h2] at he2
      revert e₀ he1 he2; decide
    · exfalso
      rw [h1] at he1; rw [h2] at he2
      revert e₀ he1 he2; decide
    · rw [h1, h2]
  · -- IsSource 0
    rw [isSource_iff]
    intro u hu
    fin_cases u <;> simp [exampleOutCactus] at hu
  · -- Unique source
    intro v hv
    rw [isSource_iff] at hv
    fin_cases v
    · rfl
    · exact (hv 0 (Or.inl ⟨rfl, rfl⟩)).elim
    · exact (hv 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
    · exact (hv 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
    · exact (hv 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).elim
    · exact (hv 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))).elim
    · exact (hv 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))).elim
  · -- Cycle condition
    intro u c hc
    rcases exampleOutCactus_cycle_cases hc with h1 | h1
    · have hsupp : ∀ x : Fin 7, x ∈ c.support ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
        intro x
        constructor
        · intro hx
          obtain ⟨e, he, hxe⟩ := walk_exists_mem_edges_of_mem_support hc.not_nil hx
          rw [h1] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> (fin_cases x <;> simp at hxe ⊢)
        · rintro (rfl | rfl | rfl | rfl)
          · exact walk_mem_support_of_mem_edges ((h1 s(0, 1)).mpr (by decide)) (by simp)
          · exact walk_mem_support_of_mem_edges ((h1 s(0, 1)).mpr (by decide)) (by simp)
          · exact walk_mem_support_of_mem_edges ((h1 s(0, 2)).mpr (by decide)) (by simp)
          · exact walk_mem_support_of_mem_edges ((h1 s(1, 3)).mpr (by decide)) (by simp)
      refine ⟨⟨0, (hsupp 0).mpr (Or.inl rfl), ?_, ?_, ?_⟩,
        ⟨3, (hsupp 3).mpr (Or.inr (Or.inr (Or.inr rfl))), ?_, ?_⟩⟩
      · intro x _; fin_cases x <;> simp [exampleOutCactus]
      · intro v hv hmin
        rcases (hsupp v).mp hv with rfl | rfl | rfl | rfl
        · rfl
        · exact (hmin 0 ((hsupp 0).mpr (Or.inl rfl)) (Or.inl ⟨rfl, rfl⟩)).elim
        · exact (hmin 0 ((hsupp 0).mpr (Or.inl rfl)) (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
        · exact (hmin 1 ((hsupp 1).mpr (Or.inr (Or.inl rfl)))
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
      · intro a b ha hb hab
        rw [hsupp] at ha hb
        fin_cases a <;> fin_cases b <;> simp [exampleOutCactus] at ha hb hab ⊢
      · intro x hx
        rw [hsupp] at hx
        fin_cases x <;> simp [exampleOutCactus] at hx ⊢
      · intro v hv hmax
        rcases (hsupp v).mp hv with rfl | rfl | rfl | rfl
        · exact (hmax 1 ((hsupp 1).mpr (Or.inr (Or.inl rfl))) (Or.inl ⟨rfl, rfl⟩)).elim
        · exact (hmax 3 ((hsupp 3).mpr (Or.inr (Or.inr (Or.inr rfl))))
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
        · exact (hmax 3 ((hsupp 3).mpr (Or.inr (Or.inr (Or.inr rfl))))
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).elim
        · rfl
    · have hsupp : ∀ x : Fin 7, x ∈ c.support ↔ x = 3 ∨ x = 4 ∨ x = 5 := by
        intro x
        constructor
        · intro hx
          obtain ⟨e, he, hxe⟩ := walk_exists_mem_edges_of_mem_support hc.not_nil hx
          rw [h1] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> (fin_cases x <;> simp at hxe ⊢)
        · rintro (rfl | rfl | rfl)
          · exact walk_mem_support_of_mem_edges ((h1 s(3, 4)).mpr (by decide)) (by simp)
          · exact walk_mem_support_of_mem_edges ((h1 s(3, 4)).mpr (by decide)) (by simp)
          · exact walk_mem_support_of_mem_edges ((h1 s(3, 5)).mpr (by decide)) (by simp)
      refine ⟨⟨3, (hsupp 3).mpr (Or.inl rfl), ?_, ?_, ?_⟩,
        ⟨5, (hsupp 5).mpr (Or.inr (Or.inr rfl)), ?_, ?_⟩⟩
      · intro x hx; rw [hsupp] at hx; fin_cases x <;> simp [exampleOutCactus] at hx ⊢
      · intro v hv hmin
        rcases (hsupp v).mp hv with rfl | rfl | rfl
        · rfl
        · exact (hmin 3 ((hsupp 3).mpr (Or.inl rfl))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).elim
        · exact (hmin 3 ((hsupp 3).mpr (Or.inl rfl))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))).elim
      · intro a b ha hb hab
        rw [hsupp] at ha hb
        fin_cases a <;> fin_cases b <;> simp [exampleOutCactus] at ha hb hab ⊢
      · intro x hx; rw [hsupp] at hx; fin_cases x <;> simp [exampleOutCactus] at hx ⊢
      · intro v hv hmax
        rcases (hsupp v).mp hv with rfl | rfl | rfl
        · exact (hmax 4 ((hsupp 4).mpr (Or.inr (Or.inl rfl)))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).elim
        · exact (hmax 5 ((hsupp 5).mpr (Or.inr (Or.inr rfl)))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))).elim
        · rfl

/-- Three internally vertex-disjoint directed `s-t` paths of length 2 (`K_{2,3}` oriented from
`s` to `t`), serving as an `s,t`-series-parallel digraph that is not an out-cactus. -/
abbrev k23SPTree : SPTree :=
  SPTree.parallel (SPTree.series .edge .edge)
    (SPTree.parallel (SPTree.series .edge .edge) (SPTree.series .edge .edge))

/-- **Incomparability (`main.tex` line 1232)**:
1. `exampleOutCactus` is an out-cactus (admitting a good allocation by Theorem 15), yet is NOT
   `s,t`-series-parallel for any `s, t` (because it has two distinct sinks `5` and `6`).
2. `k23SPTree.toDigraph` is `s,t`-series-parallel (three internally vertex-disjoint `s-t` paths
   of length 2), yet is NOT an out-cactus for any root `r` (because two 4-cycles share edges
   `0-1` and `1-4`). -/
theorem outCactus_incomparable_seriesParallel :
    IsOutCactus exampleOutCactus 0 ∧
    (¬ ∃ s t : Fin 7, IsSTSeriesParallel exampleOutCactus s t) ∧
    IsSTSeriesParallel k23SPTree.toDigraph k23SPTree.source k23SPTree.sink ∧
    (¬ ∃ r : Fin k23SPTree.numVerts, IsOutCactus k23SPTree.toDigraph r) := by
  refine ⟨exampleOutCactus_isOutCactus, ?_, k23SPTree.isSTSeriesParallel_toDigraph, ?_⟩
  · rintro ⟨s, t, hSP⟩
    obtain ⟨T, e, -, ht, hadj⟩ := isSTSeriesParallel_iff.mp hSP
    have hdom_t : ∀ v : Fin 7, ReflTransGen exampleOutCactus.Adj v t := by
      intro v
      have hrtg := T.dominates_sink (e.symm v)
      have hmap : ∀ {x y : Fin T.numVerts}, ReflTransGen T.toDigraph.Adj x y →
          ReflTransGen exampleOutCactus.Adj (e x) (e y) := by
        intro x y hxy
        induction hxy with
        | refl => exact ReflTransGen.refl
        | tail _ exy ih => exact ReflTransGen.tail ih ((hadj _ _).mpr exy)
      simpa [ht] using hmap hrtg
    -- Both `5` and `6` are sinks of `exampleOutCactus`, so `5 = t` and `6 = t`, contradiction!
    have h5t : (5 : Fin 7) = t := by
      rcases reflTransGen_iff_eq_or_transGen.mp (hdom_t 5) with h | htr
      · exact h.symm
      · exfalso
        obtain ⟨w, h5w⟩ := transGen_exists_first htr
        fin_cases w <;> simp [exampleOutCactus] at h5w
    have h6t : (6 : Fin 7) = t := by
      rcases reflTransGen_iff_eq_or_transGen.mp (hdom_t 6) with h | htr
      · exact h.symm
      · exfalso
        obtain ⟨w, h6w⟩ := transGen_exists_first htr
        fin_cases w <;> simp [exampleOutCactus] at h6w
    exact (by decide : (5 : Fin 7) ≠ 6) (h5t.trans h6t.symm)
  · rintro ⟨r, hOC⟩
    -- Build two distinct 4-cycles `0-1-4-2-0` and `0-1-4-3-0` in `underlying k23SPTree.toDigraph`.
    let v0 : Fin k23SPTree.numVerts := ⟨0, by decide⟩
    let v1 : Fin k23SPTree.numVerts := ⟨1, by decide⟩
    let v2 : Fin k23SPTree.numVerts := ⟨2, by decide⟩
    let v3 : Fin k23SPTree.numVerts := ⟨3, by decide⟩
    let v4 : Fin k23SPTree.numVerts := ⟨4, by decide⟩
    have e01 : k23SPTree.toDigraph.Adj v0 v1 := by
      rw [SPTree.parallel_adj_iff]
      left
      refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.series_adj_iff]; left
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
        (SPTree.edge_adj_iff _ _).mpr ⟨rfl, rfl⟩⟩
    have e14 : k23SPTree.toDigraph.Adj v1 v4 := by
      rw [SPTree.parallel_adj_iff]
      left
      refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.series_adj_iff]; right
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
        (SPTree.edge_adj_iff _ _).mpr ⟨rfl, rfl⟩⟩
    have e02 : k23SPTree.toDigraph.Adj v0 v2 := by
      rw [SPTree.parallel_adj_iff]; right
      refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.parallel_adj_iff]; left
      refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.series_adj_iff]; left
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
        (SPTree.edge_adj_iff _ _).mpr ⟨rfl, rfl⟩⟩
    have e24 : k23SPTree.toDigraph.Adj v2 v4 := by
      rw [SPTree.parallel_adj_iff]; right
      refine ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.parallel_adj_iff]; left
      refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.series_adj_iff]; right
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
        (SPTree.edge_adj_iff _ _).mpr ⟨rfl, rfl⟩⟩
    have e03 : k23SPTree.toDigraph.Adj v0 v3 := by
      rw [SPTree.parallel_adj_iff]; right
      refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.parallel_adj_iff]; right
      refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.series_adj_iff]; left
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
        (SPTree.edge_adj_iff _ _).mpr ⟨rfl, rfl⟩⟩
    have e34 : k23SPTree.toDigraph.Adj v3 v4 := by
      rw [SPTree.parallel_adj_iff]; right
      refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.parallel_adj_iff]; right
      refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, ?_⟩
      rw [SPTree.series_adj_iff]; right
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
        (SPTree.edge_adj_iff _ _).mpr ⟨rfl, rfl⟩⟩
    have u01 : (underlying k23SPTree.toDigraph).Adj v0 v1 :=
      underlying_adj.mpr ⟨by decide, Or.inl e01⟩
    have u14 : (underlying k23SPTree.toDigraph).Adj v1 v4 :=
      underlying_adj.mpr ⟨by decide, Or.inl e14⟩
    have u42 : (underlying k23SPTree.toDigraph).Adj v4 v2 :=
      underlying_adj.mpr ⟨by decide, Or.inr e24⟩
    have u20 : (underlying k23SPTree.toDigraph).Adj v2 v0 :=
      underlying_adj.mpr ⟨by decide, Or.inr e02⟩
    have u43 : (underlying k23SPTree.toDigraph).Adj v4 v3 :=
      underlying_adj.mpr ⟨by decide, Or.inr e34⟩
    have u30 : (underlying k23SPTree.toDigraph).Adj v3 v0 :=
      underlying_adj.mpr ⟨by decide, Or.inr e03⟩
    let c₁ : (underlying k23SPTree.toDigraph).Walk v0 v0 :=
      .cons u01 (.cons u14 (.cons u42 (.cons u20 .nil)))
    let c₂ : (underlying k23SPTree.toDigraph).Walk v0 v0 :=
      .cons u01 (.cons u14 (.cons u43 (.cons u30 .nil)))
    have hc₁ : c₁.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, by simp [c₁], ?_⟩
      · simp only [c₁, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]; decide
      · simp only [c₁, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons]; decide
    have hc₂ : c₂.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, by simp [c₂], ?_⟩
      · simp only [c₂, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]; decide
      · simp only [c₂, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons]; decide
    have hsame := hOC.isCactus.edges_iff_of_share c₁ c₂ hc₁ hc₂
      ⟨s(v0, v1), by simp [c₁], by simp [c₂]⟩ s(v2, v0)
    have hmem1 : s(v2, v0) ∈ c₁.edges := by simp [c₁]
    have hmem2 : s(v2, v0) ∈ c₂.edges := hsame.mp hmem1
    simp only [c₂, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem2
    revert hmem2; decide

end

end Papers.arxiv_2402_00921
