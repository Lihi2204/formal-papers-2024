module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.TutteBerge
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph

import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitConnectivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Star-Split-Clique Constructions

Explicit extremal star-split-clique graph constructions (`starSplitCliqueGraph`, `st1Graph`,
`st2Graph`) together with their cycle-freeness, exact matching numbers, and exact `r`-clique counts
for Xiamiao Zhao and Mei Lu, *Generalized Turán problems for a matching and long cycles*
(`arXiv:2412.18853`). All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-- The graph obtained by gluing `h` cliques of orders `b 0, ..., b (h - 1)` onto
`extremalSplitGraph m a a₀` at the hub vertex `Sum.inl ⟨0, _⟩`. -/
def starSplitCliqueGraph (m a a₀ : ℕ) {h : ℕ} (b : Fin h → ℕ) :
    SimpleGraph (Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => (extremalSplitGraph m a a₀).Adj x y
    | Sum.inl x, Sum.inr _ => x.1 = 0
    | Sum.inr _, Sum.inl y => y.1 = 0
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ p ≠ q
  symm := ⟨fun u v huv ↦ by
    cases u <;> cases v <;> simp only at huv ⊢
    · exact (extremalSplitGraph m a a₀).adj_symm huv
    · exact huv
    · exact huv
    · exact ⟨huv.1.symm, huv.2.symm⟩⟩
  loopless := ⟨fun u hu ↦ by
    cases u with
    | inl x => exact (extremalSplitGraph m a a₀).loopless.irrefl x hu
    | inr _ => exact hu.2 rfl⟩

/-- Definitional expansion of adjacency in `starSplitCliqueGraph`. -/
theorem starSplitCliqueGraph_adj_def (m a a₀ : ℕ) {h : ℕ} (b : Fin h → ℕ)
    (u v : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))) :
    (starSplitCliqueGraph m a a₀ b).Adj u v ↔
      match u, v with
      | Sum.inl x, Sum.inl y => (extremalSplitGraph m a a₀).Adj x y
      | Sum.inl x, Sum.inr _ => x.1 = 0
      | Sum.inr _, Sum.inl y => y.1 = 0
      | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ p ≠ q := by rfl

/-- Adjacency between two base vertices in `starSplitCliqueGraph`. -/
@[simp] theorem starSplitCliqueGraph_adj_inl_inl {m a a₀ h : ℕ} {b : Fin h → ℕ} {x y : Fin m} :
    (starSplitCliqueGraph m a a₀ b).Adj (Sum.inl x) (Sum.inl y) ↔
      (extremalSplitGraph m a a₀).Adj x y := by rfl

/-- Adjacency between a base vertex and a clique vertex in `starSplitCliqueGraph`. -/
@[simp] theorem starSplitCliqueGraph_adj_inl_inr {m a a₀ h : ℕ} {b : Fin h → ℕ} {x : Fin m}
    {p : Σ i : Fin h, Fin (b i - 1)} :
    (starSplitCliqueGraph m a a₀ b).Adj (Sum.inl x) (Sum.inr p) ↔ x.1 = 0 := by rfl

/-- Adjacency between a clique vertex and a base vertex in `starSplitCliqueGraph`. -/
@[simp] theorem starSplitCliqueGraph_adj_inr_inl {m a a₀ h : ℕ} {b : Fin h → ℕ}
    {p : Σ i : Fin h, Fin (b i - 1)} {y : Fin m} :
    (starSplitCliqueGraph m a a₀ b).Adj (Sum.inr p) (Sum.inl y) ↔ y.1 = 0 := by rfl

/-- Adjacency between two clique vertices in `starSplitCliqueGraph`. -/
@[simp] theorem starSplitCliqueGraph_adj_inr_inr {m a a₀ h : ℕ} {b : Fin h → ℕ}
    {p q : Σ i : Fin h, Fin (b i - 1)} :
    (starSplitCliqueGraph m a a₀ b).Adj (Sum.inr p) (Sum.inr q) ↔ p.1 = q.1 ∧ p ≠ q := by rfl

/-- Explicit decidability of adjacency in `starSplitCliqueGraph`. -/
instance instDecidableRelStarSplitCliqueGraphAdj (m a a₀ : ℕ) {h : ℕ} (b : Fin h → ℕ) :
    DecidableRel (starSplitCliqueGraph m a a₀ b).Adj
  | Sum.inl _, Sum.inl _ => decidable_of_iff _ starSplitCliqueGraph_adj_inl_inl.symm
  | Sum.inl _, Sum.inr _ => decidable_of_iff _ starSplitCliqueGraph_adj_inl_inr.symm
  | Sum.inr _, Sum.inl _ => decidable_of_iff _ starSplitCliqueGraph_adj_inr_inl.symm
  | Sum.inr _, Sum.inr _ => decidable_of_iff _ starSplitCliqueGraph_adj_inr_inr.symm

private lemma walk_support_tail_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : w.support.tail.length = w.length := by
  have := w.length_support
  cases hs : w.support with
  | nil => exact (SimpleGraph.Walk.support_ne_nil w hs).elim
  | cons _ _ => simp [hs] at this ⊢; omega

private def starRegion {m h : ℕ} {b : Fin h → ℕ} :
    Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)) → Option (Fin h)
  | Sum.inl _ => none
  | Sum.inr p => some p.1

private def isStarHub {m h : ℕ} {b : Fin h → ℕ} :
    Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)) → Prop
  | Sum.inl x => x.1 = 0
  | Sum.inr _ => False

private lemma eq_of_isStarHub {m h : ℕ} {b : Fin h → ℕ}
    {u v : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))} (hu : isStarHub u) (hv : isStarHub v) :
    u = v := by
  cases u <;> cases v
  · exact congrArg Sum.inl (Fin.ext (hu.trans hv.symm))
  · exact hv.elim
  · exact hu.elim
  · exact hu.elim

private lemma starRegion_const_on_walk {m a a₀ h : ℕ} {b : Fin h → ℕ}
    {u v : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))} (q : (starSplitCliqueGraph m a a₀ b).Walk u v)
    (hnh : ∀ z ∈ q.support, ¬ isStarHub z) : starRegion u = starRegion v := by
  induction q with
  | nil => rfl
  | @cons x y _ hxy q' ih =>
    have hstep : starRegion x = starRegion y := by
      cases x <;> cases y
      · rfl
      · exact (hnh (Sum.inl _) (by simp) hxy).elim
      · exact (hnh (Sum.inl _) (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))
          hxy).elim
      · exact congrArg some hxy.1
    exact hstep.trans (ih fun z hz ↦ hnh z (by simp [hz]))

private lemma liftWalk_inl {m a a₀ h : ℕ} {b : Fin h → ℕ} :
    ∀ {u v : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))}
      (q : (starSplitCliqueGraph m a a₀ b).Walk u v) (x y : Fin m),
      u = Sum.inl x → v = Sum.inl y → (∀ z ∈ q.support, ∃ w : Fin m, z = Sum.inl w) →
      ∃ q' : (extremalSplitGraph m a a₀).Walk x y,
        q'.length = q.length ∧ q'.support.map Sum.inl = q.support ∧
        q'.edges.map (Sym2.map Sum.inl) = q.edges
  | _, _, .nil, x, y, hx, hy, _ => by
    cases Sum.inl.inj (hx.symm.trans hy); exact ⟨.nil, rfl, by subst hx; rfl, rfl⟩
  | _, _, .cons hadj q', x, y, hx, hy, hq => by
    subst hx
    obtain ⟨w, hw⟩ := hq _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))
    obtain ⟨q'', hlen, hsupp, hedges⟩ := liftWalk_inl q' w y hw hy fun z hz ↦ hq z (by simp [hz])
    subst hw
    exact ⟨.cons (starSplitCliqueGraph_adj_inl_inl.mp hadj) q'',
      by simp [hlen], by simp [hsupp], by simp [hedges]⟩

/-- `starSplitCliqueGraph m a a₀ b` has no cycle of length `≥ L` when `1 ≤ a₀`, `2 * a₀ + 1 ≤ a`,
`a ≤ L`, and `1 ≤ b i ≤ L - 1` for all `i`. -/
theorem isLongCycleFree_starSplitCliqueGraph {m a a₀ h L : ℕ} {b : Fin h → ℕ}
    (ha₀ : 1 ≤ a₀) (hka : 2 * a₀ + 1 ≤ a) (haL : a ≤ L)
    (hb : ∀ i, 1 ≤ b i ∧ b i ≤ L - 1) :
    (starSplitCliqueGraph m a a₀ b).IsLongCycleFree L := by
  rw [SimpleGraph.isLongCycleFree_def]; set G := starSplitCliqueGraph m a a₀ b; intro u c hc
  have hL3 : 3 ≤ c.length := hc.three_le_length
  have hregion_const : ∀ {v w : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))},
      v ∈ c.support → w ∈ c.support → ¬ isStarHub v → ¬ isStarHub w →
      starRegion v = starRegion w := fun {v w} hv hw hvh hwh ↦ by
    by_cases hhub : ∃ h0 ∈ c.support, isStarHub h0
    · obtain ⟨h0, hh0_mem, hh0⟩ := hhub
      obtain ⟨_, p, hp, _, hp_supp⟩ := hc.exists_isPath_from_mem_support hh0_mem
      cases p with
      | nil =>
        have hv' := (hp_supp v).mpr hv
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv'
        exact (hvh (hv' ▸ hh0)).elim
      | @cons _ y _ _ q =>
        have hnohub_q : ∀ z ∈ q.support, ¬ isStarHub z := fun z hz hzh ↦
          (List.nodup_cons.mp hp.support_nodup).1 (eq_of_isStarHub hh0 hzh ▸ hz)
        have hall_eq : ∀ z ∈ q.support, starRegion z = starRegion y := fun z hz ↦
          (starRegion_const_on_walk (q.takeUntil z hz) fun x hx ↦
            hnohub_q x (SimpleGraph.Walk.support_takeUntil_subset_support q hz hx)).symm
        have mem_q : ∀ {z}, z ∈ c.support → ¬ isStarHub z → z ∈ q.support := fun hz hzh ↦
          (List.mem_cons.mp ((hp_supp _).mpr hz)).elim (fun h ↦ (hzh (h ▸ hh0)).elim) id
        exact (hall_eq v (mem_q hv hvh)).trans (hall_eq w (mem_q hw hwh)).symm
    · push Not at hhub
      exact (starRegion_const_on_walk (c.takeUntil v hv) fun z hz ↦
        hhub z (SimpleGraph.Walk.support_takeUntil_subset_support c hv hz)).symm.trans
        (starRegion_const_on_walk (c.takeUntil w hw) fun z hz ↦
          hhub z (SimpleGraph.Walk.support_takeUntil_subset_support c hw hz))
  have hex_nonhub : ∃ v ∈ c.support, ¬ isStarHub v := by
    by_contra hall; push Not at hall
    have h1 := hall (c.getVert 0) (SimpleGraph.Walk.getVert_mem_support c 0)
    have h2 := hall (c.getVert 1) (SimpleGraph.Walk.getVert_mem_support c 1)
    have hadj := c.adj_getVert_succ (i := 0) (by omega)
    rw [eq_of_isStarHub h1 h2] at hadj; exact G.loopless.irrefl _ hadj
  obtain ⟨v₀, hv₀_mem, hv₀_nh⟩ := hex_nonhub
  cases hreg : starRegion v₀ with
  | none =>
    have hall_inl : ∀ z ∈ c.support, ∃ x : Fin m, z = Sum.inl x := fun z hz ↦ by
      by_cases hzh : isStarHub z
      · cases z with | inl x => exact ⟨x, rfl⟩ | inr _ => exact hzh.elim
      · have hzr := (hregion_const hz hv₀_mem hzh hv₀_nh).trans hreg
        cases z with | inl x => exact ⟨x, rfl⟩ | inr _ => simp [starRegion] at hzr
    obtain ⟨u', hu'⟩ := hall_inl u (SimpleGraph.Walk.start_mem_support c)
    obtain ⟨c', hlen, hsupp, hedges⟩ := liftWalk_inl c u' u' hu' hu' hall_inl
    have hc' : c'.IsCycle :=
      ⟨⟨⟨by have hnd := hc.edges_nodup; rw [← hedges] at hnd; exact List.Nodup.of_map _ hnd⟩,
        fun hnil ↦ by rw [hnil] at hlen; simp at hlen; omega⟩,
        by have hnd := hc.support_nodup
           rw [← show c'.support.tail.map Sum.inl = c.support.tail by rw [List.map_tail, hsupp]]
             at hnd
           exact List.Nodup.of_map _ hnd⟩
    have hlt := (SimpleGraph.isLongCycleFree_def _ _).mp
      (SimpleGraph.isLongCycleFree_extremalSplitGraph ha₀ hka) c' hc'; omega
  | some i =>
    let Ki : Finset (Fin m ⊕ (Σ j : Fin h, Fin (b j - 1))) :=
      (Finset.univ.filter fun x : Fin m ↦ x.1 = 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (b i - 1))).map
          ⟨fun t ↦ Sum.inr ⟨i, t⟩, fun _ _ h' ↦
            eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h')).2⟩
    have hsub : c.support.tail.toFinset ⊆ Ki := fun z hz ↦ by
      have hz_supp := List.mem_of_mem_tail (List.mem_toFinset.mp hz)
      by_cases hzh : isStarHub z
      · cases z with
        | inl x => exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hzh⟩, rfl⟩)
        | inr _ => exact hzh.elim
      · have hzr := (hregion_const hz_supp hv₀_mem hzh hv₀_nh).trans hreg
        cases z with
        | inl _ => simp [starRegion] at hzr
        | inr p => cases p with | mk j t =>
          cases Option.some.inj hzr
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    have h1 : (Finset.univ.filter fun x : Fin m ↦ x.1 = 0).card ≤ 1 :=
      Finset.card_le_one.mpr fun _ hx _ hy ↦
        Fin.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hKi_le : Ki.card ≤ 1 + (b i - 1) := le_trans (Finset.card_union_le _ _) (by simp [h1])
    have hcard_le : c.length ≤ Ki.card := by
      rw [← walk_support_tail_length c, ← List.toFinset_card_of_nodup hc.support_nodup]
      exact Finset.card_le_card hsub
    have hbi1 := (hb i).1; have hbi2 := (hb i).2; omega

/-- Upper bound on the matching number of `starSplitCliqueGraph`:
`ν(starSplitCliqueGraph m a a₀ b) ≤ a / 2 + ∑ i, (b i - 1) / 2`. -/
theorem matchingNumber_starSplitCliqueGraph_le {m a a₀ h : ℕ} {b : Fin h → ℕ}
    (ha₀ : 1 ≤ a₀) (hka : 2 * a₀ ≤ a) (hm : a - a₀ ≤ m) :
    (starSplitCliqueGraph m a a₀ b).matchingNumber ≤ a / 2 + ∑ i : Fin h, (b i - 1) / 2 := by
  let Aset : Finset (Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))) :=
    (extremalSplitGraphPartA m a₀).map ⟨Sum.inl, Sum.inl_injective⟩
  let F : Option (Fin h) → Finset (Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)))
    | none => (extremalSplitGraphPartC m a a₀).map ⟨Sum.inl, Sum.inl_injective⟩
    | some i => (Finset.univ : Finset (Fin (b i - 1))).map
        ⟨fun j ↦ Sum.inr ⟨i, j⟩, fun _ _ h' ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h')).2⟩
  have hnotA : ∀ x : Fin m, Sum.inl x ∉ Aset → a₀ ≤ x.1 := fun x hx ↦ by
    by_contra hlt
    exact hx (Finset.mem_map.mpr ⟨x, SimpleGraph.mem_extremalSplitGraphPartA.mpr (by omega), rfl⟩)
  have hedge : ∀ u w, u ∉ Aset → w ∉ Aset → (starSplitCliqueGraph m a a₀ b).Adj u w →
      ∃ o, u ∈ F o ∧ w ∈ F o := fun u w hu hw h' ↦ by
    cases u with
    | inl x =>
      have hx := hnotA x hu
      cases w with
      | inl y =>
        have hy := hnotA y hw; have hxy := (SimpleGraph.extremalSplitGraph_adj).mp h'
        exact ⟨none, Finset.mem_map.mpr ⟨x, SimpleGraph.mem_extremalSplitGraphPartC.mpr
          ⟨hx, by omega⟩, rfl⟩, Finset.mem_map.mpr ⟨y, SimpleGraph.mem_extremalSplitGraphPartC.mpr
          ⟨hy, by omega⟩, rfl⟩⟩
      | inr _ => change x.1 = 0 at h'; omega
    | inr p => cases w with
      | inl y => have hy := hnotA y hw; change y.1 = 0 at h'; omega
      | inr q => cases p with | mk i j₁ => cases q with | mk i' j₂ =>
        cases h'.1; exact ⟨some i, Finset.mem_map.mpr ⟨j₁, Finset.mem_univ _, rfl⟩,
          Finset.mem_map.mpr ⟨j₂, Finset.mem_univ _, rfl⟩⟩
  have hF_uniq : ∀ o₁ o₂ u, u ∈ F o₁ → u ∈ F o₂ → o₁ = o₂ := fun o₁ o₂ u h1 h2 ↦ by
    cases o₁ <;> cases o₂
    · rfl
    · obtain ⟨_, _, e1⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, e2⟩ := Finset.mem_map.mp h2
      rw [← e1] at e2; cases e2
    · obtain ⟨_, _, e1⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, e2⟩ := Finset.mem_map.mp h2
      rw [← e1] at e2; cases e2
    · obtain ⟨_, _, e1⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, e2⟩ := Finset.mem_map.mp h2
      exact congrArg some (Sigma.mk.inj_iff.mp (Sum.inr.inj (e1.trans e2.symm))).1
  have hle := matchingNumber_le_card_add_sum_div_two (starSplitCliqueGraph m a a₀ b) Aset F hedge
    (fun o u w hu hw huv huF ↦ by
      obtain ⟨o', hu', hw'⟩ := hedge u w hu hw huv; rwa [hF_uniq o o' u huF hu'])
  rw [Fintype.sum_option] at hle
  have hA : Aset.card = a₀ := by
    rw [Finset.card_map, SimpleGraph.card_extremalSplitGraphPartA (by omega)]
  have hC : (F none).card = a - 2 * a₀ := by
    rw [Finset.card_map, SimpleGraph.card_extremalSplitGraphPartC hm]
  have hK : ∀ i : Fin h, (F (some i)).card = b i - 1 := fun i ↦ by simp [F]
  rw [hA, hC] at hle; simp_rw [hK] at hle; omega

private lemma le_matchingNumber_of_disjoint_pairs {V ι : Type*} [Finite V] [Fintype ι]
    (G : SimpleGraph V) (u v : ι → V) (hadj : ∀ i, G.Adj (u i) (v i))
    (hinj : Function.Injective (Sum.elim u v)) : Fintype.card ι ≤ G.matchingNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let m : V → Option V := fun x ↦
    if h1 : ∃ i, u i = x then some (v h1.choose)
    else if h2 : ∃ i, v i = x then some (u h2.choose)
    else none
  have hu_ne_v : ∀ i j, u i ≠ v j := fun i j h ↦ by
    have := hinj (show Sum.elim u v (Sum.inl i) = Sum.elim u v (Sum.inr j) from h); cases this
  have hu_inj : Function.Injective u := fun _ _ h ↦ Sum.inl.inj (hinj h)
  have hv_inj : Function.Injective v := fun _ _ h ↦ Sum.inr.inj (hinj h)
  have hm_u : ∀ i, m (u i) = some (v i) := fun i ↦ by
    have h1 : ∃ j, u j = u i := ⟨i, rfl⟩; simp only [m, h1, dite_true, hu_inj h1.choose_spec]
  have hm_v : ∀ i, m (v i) = some (u i) := fun i ↦ by
    have h1 : ¬ ∃ j, u j = v i := fun ⟨j, hj⟩ ↦ hu_ne_v j i hj
    have h2 : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [m, h1, dite_false, h2, dite_true, hv_inj h2.choose_spec]
  have hm : G.IsMatchOn Finset.univ m := by
    rw [SimpleGraph.isMatchOn_def]; refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp only [m] at hxy; split_ifs at hxy with h1 h2
      · injection hxy with hy; subst hy; generalize hi : h1.choose = i
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hi ▸ h1.choose_spec) ▸ hadj i⟩
      · injection hxy with hy; subst hy; generalize hi : h2.choose = i
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hi ▸ h2.choose_spec) ▸ (hadj i).symm⟩
    · simp only [m] at hxy; split_ifs at hxy with h1 h2
      · injection hxy with hy; subst hy; rw [hm_v, h1.choose_spec]
      · injection hxy with hy; subst hy; rw [hm_u, h2.choose_spec]
  have h2card : 2 * Fintype.card ι ≤ matchedOn Finset.univ m := by
    rw [SimpleGraph.matchedOn_def, ← show (Finset.univ : Finset (ι ⊕ ι)).card = 2 * Fintype.card ι
      by rw [Finset.card_univ, Fintype.card_sum]; omega]
    refine Finset.card_le_card_of_injOn (Sum.elim u v) (fun s _ ↦ ?_) (fun _ _ _ _ h ↦ hinj h)
    cases s with | inl i => simp [hm_u i] | inr i => simp [hm_v i]
  have hle := SimpleGraph.matchedOn_le_maxMatchedOn hm
  rw [← two_mul_matchingNumber_eq_maxMatchedOn G] at hle; omega

/-- Exact matching number of `starSplitCliqueGraph`: when `1 ≤ a₀`, `2 * a₀ ≤ a`, and `a ≤ m`,
`ν(starSplitCliqueGraph m a a₀ b) = a / 2 + ∑ i, (b i - 1) / 2`. -/
theorem matchingNumber_starSplitCliqueGraph {m a a₀ h : ℕ} {b : Fin h → ℕ}
    (ha₀ : 1 ≤ a₀) (hka : 2 * a₀ ≤ a) (hm : a ≤ m) :
    (starSplitCliqueGraph m a a₀ b).matchingNumber = a / 2 + ∑ i : Fin h, (b i - 1) / 2 := by
  apply le_antisymm (matchingNumber_starSplitCliqueGraph_le ha₀ hka (by omega))
  let ι := Fin a₀ ⊕ (Fin ((a - 2 * a₀) / 2) ⊕ (Σ i : Fin h, Fin ((b i - 1) / 2)))
  let u : ι → Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))
    | Sum.inl j => Sum.inl ⟨j.1, by omega⟩
    | Sum.inr (Sum.inl j) => Sum.inl ⟨a₀ + 2 * j.1, by omega⟩
    | Sum.inr (Sum.inr ⟨i, j⟩) => Sum.inr ⟨i, ⟨2 * j.1, by omega⟩⟩
  let v : ι → Fin m ⊕ (Σ i : Fin h, Fin (b i - 1))
    | Sum.inl j => Sum.inl ⟨a - a₀ + j.1, by omega⟩
    | Sum.inr (Sum.inl j) => Sum.inl ⟨a₀ + 2 * j.1 + 1, by omega⟩
    | Sum.inr (Sum.inr ⟨i, j⟩) => Sum.inr ⟨i, ⟨2 * j.1 + 1, by omega⟩⟩
  have hge := le_matchingNumber_of_disjoint_pairs (starSplitCliqueGraph m a a₀ b) u v
    (fun s ↦ by
      rcases s with j | j | ⟨i, j⟩
      · rw [starSplitCliqueGraph_adj_inl_inl, SimpleGraph.extremalSplitGraph_adj]
        exact ⟨fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega, Or.inl j.2⟩
      · rw [starSplitCliqueGraph_adj_inl_inl, SimpleGraph.extremalSplitGraph_adj]
        exact ⟨fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega,
          Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
      · rw [starSplitCliqueGraph_adj_inr_inr]
        exact ⟨rfl, fun h' ↦ by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h').2); dsimp at this; omega⟩)
    (fun s₁ s₂ heq ↦ by
      rcases s₁ with (j₁ | j₁ | ⟨i₁, j₁⟩) | (j₁ | j₁ | ⟨i₁, j₁⟩) <;>
        rcases s₂ with (j₂ | j₂ | ⟨i₂, j₂⟩) | (j₂ | j₂ | ⟨i₂, j₂⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, u, v, reduceCtorEq] at heq <;>
        first
        | (have hval := congrArg Fin.val (Sum.inl.inj heq); dsimp at hval;
           first | omega | (cases Fin.ext (show j₁.1 = j₂.1 by omega); rfl))
        | (have h1 := Sigma.mk.inj_iff.mp (Sum.inr.inj heq); cases h1.1;
           have hval := congrArg Fin.val (eq_of_heq h1.2); dsimp at hval;
           first | omega | (cases Fin.ext (show j₁.1 = j₂.1 by omega); rfl)))
  have hcard : Fintype.card ι = a / 2 + ∑ i : Fin h, (b i - 1) / 2 := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]; omega
  omega

/-- Exact `r`-clique count of `starSplitCliqueGraph m a a₀ b` for `r ≥ 2`. -/
theorem card_cliqueFinset_starSplitCliqueGraph {m a a₀ h r : ℕ} {b : Fin h → ℕ}
    (ha₀ : 1 ≤ a₀) (hka : 2 * a₀ ≤ a) (hm : a - a₀ ≤ m) (hb : ∀ i, 1 ≤ b i) (hr : 2 ≤ r) :
    ((starSplitCliqueGraph m a a₀ b).cliqueFinset r).card =
      extremalCliqueCount m a a₀ r + ∑ i : Fin h, (b i).choose r := by
  classical
  set G := starSplitCliqueGraph m a a₀ b; have hm_pos : 0 < m := by omega
  let hub : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)) := Sum.inl ⟨0, hm_pos⟩
  let inlEmb : Fin m ↪ Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)) := ⟨Sum.inl, Sum.inl_injective⟩
  let baseCliques := ((extremalSplitGraph m a a₀).cliqueFinset r).map
    ⟨Finset.map inlEmb, Finset.map_injective inlEmb⟩
  let Ki (i : Fin h) : Finset (Fin m ⊕ (Σ j : Fin h, Fin (b j - 1))) :=
    insert hub ((Finset.univ : Finset (Fin (b i - 1))).map
      ⟨fun j ↦ Sum.inr ⟨i, j⟩, fun _ _ h' ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h')).2⟩)
  let attachedCliques (i : Fin h) := (Ki i).powersetCard r
  have hpart : G.cliqueFinset r = baseCliques ∪ Finset.univ.biUnion attachedCliques := by
    ext T; simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro hT
      by_cases hall : ∀ v ∈ T, ∃ x : Fin m, v = Sum.inl x
      · left; let T' : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ Sum.inl x ∈ T
        have hTmap : T'.map inlEmb = T := by
          ext v; simp only [Finset.mem_map, T', inlEmb, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx,
            fun hv ↦ by obtain ⟨x, rfl⟩ := hall v hv; exact ⟨x, hv, rfl⟩⟩
        refine Finset.mem_map.mpr ⟨T', SimpleGraph.mem_cliqueFinset_iff.mpr
          ⟨fun _ hx _ hy hxy ↦ hT.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            (fun h' ↦ hxy (Sum.inl.inj h')),
          by have := congrArg Finset.card hTmap
             rw [Finset.card_map] at this; exact this.trans hT.2⟩, hTmap⟩
      · right; push Not at hall; obtain ⟨v₀, hv₀T, hv₀_not⟩ := hall
        cases v₀ with
        | inl x => exact (hv₀_not x rfl).elim
        | inr p₀ => cases p₀ with | mk i j₀ =>
          refine ⟨i, Finset.mem_powersetCard.mpr ⟨fun v hvT ↦ ?_, hT.2⟩⟩
          by_cases hveq : v = Sum.inr ⟨i, j₀⟩
          · subst hveq
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩)
          · have hadj : G.Adj (Sum.inr ⟨i, j₀⟩) v := hT.1 hv₀T hvT (Ne.symm hveq)
            cases v with
            | inl x =>
              have hx0 : x = ⟨0, hm_pos⟩ := Fin.ext hadj
              subst hx0; exact Finset.mem_insert_self _ _
            | inr q => cases q with | mk i' j' =>
              cases hadj.1
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j', Finset.mem_univ j', rfl⟩)
    · rintro (hbase | ⟨i, hTi⟩)
      · obtain ⟨T', hT', rfl⟩ := Finset.mem_map.mp hbase
        rw [SimpleGraph.mem_cliqueFinset_iff] at hT'
        refine ⟨fun u hu v hv huv ↦ ?_, by simpa [Finset.card_map] using hT'.2⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
        exact hT'.1 hx hy fun h' ↦ huv (congrArg Sum.inl h')
      · rw [Finset.mem_powersetCard] at hTi; refine ⟨fun u hu v hv huv ↦ ?_, hTi.2⟩
        have hu' := hTi.1 hu; have hv' := hTi.1 hv
        simp only [Ki, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and] at hu' hv'
        rcases hu' with rfl | ⟨_, rfl⟩ <;> rcases hv' with rfl | ⟨_, rfl⟩
        · exact (huv rfl).elim
        · exact rfl
        · exact rfl
        · exact ⟨rfl, fun h' ↦ huv (congrArg Sum.inr h')⟩
  have hsub_hub_absurd : ∀ {T : Finset _}, T.card = r → T ⊆ {hub} → False := fun hcard hsub ↦ by
    have := Finset.card_le_card hsub; rw [hcard, Finset.card_singleton] at this; omega
  have hdisj_base : Disjoint baseCliques (Finset.univ.biUnion attachedCliques) := by
    rw [Finset.disjoint_left]; intro T hT1 hT2
    obtain ⟨T', _, rfl⟩ := Finset.mem_map.mp hT1; obtain ⟨i, _, hTi⟩ := Finset.mem_biUnion.mp hT2
    rw [Finset.mem_powersetCard] at hTi
    refine hsub_hub_absurd hTi.2 fun v hv ↦ ?_
    have hvKi := hTi.1 hv; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hv
    simp only [Ki, inlEmb, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      reduceCtorEq, and_false, exists_false, or_false] at hvKi
    exact Finset.mem_singleton.mpr hvKi
  have hdisj_att :
      ((Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint attachedCliques :=
    fun i₁ _ i₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro T hT1 hT2
      rw [Finset.mem_powersetCard] at hT1 hT2
      refine hsub_hub_absurd hT1.2 fun v hv ↦ ?_
      have h1 := hT1.1 hv; have h2 := hT2.1 hv
      simp only [Ki, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | ⟨_, rfl⟩
      · exact Finset.mem_singleton_self _
      · rcases h2 with heq | ⟨_, heq⟩
        · simp [hub] at heq
        · exact (hne ((Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1).symm).elim
  rw [hpart, Finset.card_union_of_disjoint hdisj_base, Finset.card_biUnion hdisj_att]; congr 1
  · rw [Finset.card_map, SimpleGraph.card_cliqueFinset_extremalSplitGraph hka hm (by omega)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, show (Ki i).card = b i by
      rw [Finset.card_insert_of_notMem (by simp [hub]), Finset.card_map, Finset.card_fin]
      have := hb i; omega]

/-- The special star graph $St^1(n, 2k, q)$ (`B₁ = H_{n-(q-1)(2k-2), 2k-1, k-1}` + `q - 1` cliques
`K_{2k-1}`). -/
def st1Graph (n k q : ℕ) :
    SimpleGraph (Fin (n - (q - 1) * (2 * k - 2)) ⊕ (Σ _ : Fin (q - 1), Fin (2 * k - 1 - 1))) :=
  starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k - 1) (k - 1)
    (fun (_ : Fin (q - 1)) ↦ 2 * k - 1)

/-- The special star graph $St^2(n, 2k, q)$ (`B₁ = H_{n-(q-1)(2k-2), 2k, k-1}` + `q - 1` cliques
`K_{2k-1}`). -/
def st2Graph (n k q : ℕ) :
    SimpleGraph (Fin (n - (q - 1) * (2 * k - 2)) ⊕ (Σ _ : Fin (q - 1), Fin (2 * k - 1 - 1))) :=
  starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k) (k - 1)
    (fun (_ : Fin (q - 1)) ↦ 2 * k - 1)

/-- Definitional expansion of `st1Graph`. -/
theorem st1Graph_def (n k q : ℕ) :
    st1Graph n k q = starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k - 1) (k - 1)
      (fun (_ : Fin (q - 1)) ↦ 2 * k - 1) := by rfl

/-- Definitional expansion of `st2Graph`. -/
theorem st2Graph_def (n k q : ℕ) :
    st2Graph n k q = starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k) (k - 1)
      (fun (_ : Fin (q - 1)) ↦ 2 * k - 1) := by rfl

/-- Explicit decidability of adjacency in `st1Graph`. -/
instance instDecidableRelSt1GraphAdj (n k q : ℕ) : DecidableRel (st1Graph n k q).Adj :=
  fun u v ↦ decidable_of_iff
    ((starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k - 1) (k - 1)
      (fun (_ : Fin (q - 1)) ↦ 2 * k - 1)).Adj u v) (by rw [st1Graph_def])

/-- Explicit decidability of adjacency in `st2Graph`. -/
instance instDecidableRelSt2GraphAdj (n k q : ℕ) : DecidableRel (st2Graph n k q).Adj :=
  fun u v ↦ decidable_of_iff
    ((starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k) (k - 1)
      (fun (_ : Fin (q - 1)) ↦ 2 * k - 1)).Adj u v) (by rw [st2Graph_def])

/-- The vertex type of `st1Graph` and `st2Graph` has cardinality `n`. -/
theorem card_stGraph_verts {n k q : ℕ} (hn : (q - 1) * (2 * k - 2) ≤ n) :
    Fintype.card
        (Fin (n - (q - 1) * (2 * k - 2)) ⊕ (Σ _ : Fin (q - 1), Fin (2 * k - 1 - 1))) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega]; omega

/-- `st1Graph n k q` has no cycle of length at least `2 * k` when `k ≥ 2`. -/
theorem isLongCycleFree_st1Graph {n k q : ℕ} (hk : 2 ≤ k) :
    (st1Graph n k q).IsLongCycleFree (2 * k) :=
  st1Graph_def n k q ▸ isLongCycleFree_starSplitCliqueGraph (by omega) (by omega) (by omega)
    (fun _ ↦ ⟨by omega, by omega⟩)

/-- `st2Graph n k q` has no cycle of length at least `2 * k` when `k ≥ 2`. -/
theorem isLongCycleFree_st2Graph {n k q : ℕ} (hk : 2 ≤ k) :
    (st2Graph n k q).IsLongCycleFree (2 * k) :=
  st2Graph_def n k q ▸ isLongCycleFree_starSplitCliqueGraph (by omega) (by omega) (by omega)
    (fun _ ↦ ⟨by omega, by omega⟩)

/-- Matching number of `st1Graph n k q` equals `q * (k - 1)`. -/
theorem matchingNumber_st1Graph {n k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hn : (q - 1) * (2 * k - 2) + (2 * k - 1) ≤ n) :
    (st1Graph n k q).matchingNumber = q * (k - 1) := by
  rw [st1Graph_def, matchingNumber_starSplitCliqueGraph (by omega) (by omega) (by omega)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show (2 * k - 1) / 2 = k - 1 by omega, show (2 * k - 1 - 1) / 2 = k - 1 by omega]
  have hq' : q = (q - 1) + 1 := by omega
  nlinarith

/-- Matching number of `st2Graph n k q` equals `q * (k - 1) + 1`. -/
theorem matchingNumber_st2Graph {n k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hn : (q - 1) * (2 * k - 2) + 2 * k ≤ n) :
    (st2Graph n k q).matchingNumber = q * (k - 1) + 1 := by
  rw [st2Graph_def, matchingNumber_starSplitCliqueGraph (by omega) (by omega) (by omega)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show (2 * k) / 2 = k by omega, show (2 * k - 1 - 1) / 2 = k - 1 by omega]
  have hk' : k = (k - 1) + 1 := by omega
  have hq' : q = (q - 1) + 1 := by omega
  nlinarith

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; obtain ⟨t, ht⟩ := Nat.even_mul_pred_self n; omega

private lemma card_cliqueFinset_stGraph_two_aux {n k q a : ℕ} (hk : 2 ≤ k)
    (hka : 2 * (k - 1) ≤ a) (hn : (q - 1) * (2 * k - 2) + (a - (k - 1)) ≤ n) :
    (((starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) a (k - 1)
        (fun (_ : Fin (q - 1)) ↦ 2 * k - 1)).cliqueFinset 2).card : ℤ) =
      (((a - (k - 1)).choose 2 : ℕ) : ℤ) +
        (((n - (q - 1) * (2 * k - 2) - (a - (k - 1)) : ℕ) : ℤ)) * ((k - 1 : ℕ) : ℤ) +
        ((q - 1 : ℕ) : ℤ) * (((2 * k - 1).choose 2 : ℕ) : ℤ) := by
  rw [card_cliqueFinset_starSplitCliqueGraph (by omega) hka (by omega) (fun _ ↦ by omega) le_rfl,
    SimpleGraph.extremalCliqueCount_two]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; push_cast; ring

/-- Exact edge count of `st1Graph n k q`. -/
theorem card_cliqueFinset_st1Graph_two {n k q : ℕ} (hk : 2 ≤ k)
    (hn : (q - 1) * (2 * k - 2) + k ≤ n) :
    (((st1Graph n k q).cliqueFinset 2).card : ℤ) =
      ((k - 1 : ℕ) : ℤ) * (n : ℤ) - (k.choose 2 : ℤ) +
        ((k - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
  have hclq : ((st1Graph n k q).cliqueFinset 2).card =
      ((starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k - 1) (k - 1)
        (fun (_ : Fin (q - 1)) ↦ 2 * k - 1)).cliqueFinset 2).card := by rfl
  rw [hclq, card_cliqueFinset_stGraph_two_aux hk (by omega) (by omega),
    show 2 * k - 1 - (k - 1) = k by omega]
  have hc1 := two_mul_choose_two k; have hc2 := two_mul_choose_two (2 * k - 1)
  rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hc2
  have hn1 : (q - 1) * (2 * k - 2) ≤ n := by omega
  have hn2 : k ≤ n - (q - 1) * (2 * k - 2) := by omega
  have h1k : 1 ≤ k := by omega
  have h2k : 2 ≤ 2 * k := by omega
  have h12k : 1 ≤ 2 * k := by omega
  zify [hn1, hn2, h1k, h2k, h12k] at hc1 hc2 ⊢; nlinarith

/-- Exact edge count of `st2Graph n k q`. -/
theorem card_cliqueFinset_st2Graph_two {n k q : ℕ} (hk : 2 ≤ k)
    (hn : (q - 1) * (2 * k - 2) + (k + 1) ≤ n) :
    (((st2Graph n k q).cliqueFinset 2).card : ℤ) =
      ((k - 1 : ℕ) : ℤ) * (n : ℤ) - (k.choose 2 : ℤ) +
        ((k - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) + 1 := by
  have hclq : ((st2Graph n k q).cliqueFinset 2).card =
      ((starSplitCliqueGraph (n - (q - 1) * (2 * k - 2)) (2 * k) (k - 1)
        (fun (_ : Fin (q - 1)) ↦ 2 * k - 1)).cliqueFinset 2).card := by rfl
  rw [hclq, card_cliqueFinset_stGraph_two_aux hk (by omega) (by omega),
    show 2 * k - (k - 1) = k + 1 by omega]
  have hc1 := two_mul_choose_two k
  have hc2 := two_mul_choose_two (k + 1); simp only [Nat.add_sub_cancel] at hc2
  have hc3 := two_mul_choose_two (2 * k - 1)
  rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hc3
  have hn1 : (q - 1) * (2 * k - 2) ≤ n := by omega
  have hn2 : k + 1 ≤ n - (q - 1) * (2 * k - 2) := by omega
  have h1k : 1 ≤ k := by omega
  have h2k : 2 ≤ 2 * k := by omega
  have h12k : 1 ≤ 2 * k := by omega
  zify [hn1, hn2, h1k, h2k, h12k] at hc1 hc2 hc3 ⊢; nlinarith

end Papers.arxiv_2412_18853
