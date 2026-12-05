module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Tight Approximation Bounds
   on a Simple Algorithm for Minimum Average Search Time in Trees", arXiv:2402.05560,
   https://arxiv.org/abs/2402.05560. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05560.AugmentedSplitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1.5-Approximation Bound for the Balanced Cut Algorithm

This module proves the main results of Section 3 of `arXiv:2402.05560`:
* **Root-Balancing Lemma** (`root_balance_augEptSum_le`): implementing the 7-case modification
  analysis (Cases 1–7, `main.tex:257-356`) to show that for any balanced edge `s(u, v)` of `G[S]`
  and any EPT `T` of `G[S]`, there exist EPTs `T₁, T₂` of the two components of `G[S] \ {s(u, v)}`
  with `setWeight w S + augEptSum w T₁ + augEptSum w T₂ ≤ augEptSum w T`.
* **Theorem 2** (`thm:approx`, `main.tex:230-357`): every unweighted balanced EPT `T'` of a finite
  tree `G` satisfies `EPT-sum(G, T') ≤ (3 / 2) * EPT-sum(G)`.
* **Corollary 1** (`cor:weights`, `main.tex:359-364`): every vertex-weighted balanced EPT `T'` of
  a finite tree `G` with positive vertex weights satisfies `EPT-sum(G, T') ≤ (3 / 2) * EPT-sum(G)`
  (and for general nonnegative vertex weights, there exists a balanced EPT achieving the same
  `3 / 2` bound).

## Main results

* `Papers.arxiv_2402_05560.root_balance_augEptSum_le`: 7-case local balancing invariant.
* `Papers.arxiv_2402_05560.eptSumWeighted_le_augEptSum`: for positive vertex weights, every
  balanced EPT has cost at most `augEptSum w T` for any EPT `T`.
* `Papers.arxiv_2402_05560.balancedEPT_approx_weighted`: Corollary 1 (`cor:weights`, universal
  over all balanced EPTs for positive vertex weights).
* `Papers.arxiv_2402_05560.exists_balancedEPT_approx_nonneg`: existential `3 / 2` bound for
  arbitrary nonnegative vertex weights.
* `Papers.arxiv_2402_05560.balancedEPT_approx_unweighted`,
  `Papers.arxiv_2402_05560.balancedEPT_approx_unweighted_nat`: Theorem 2 (`thm:approx`).
-/

public section

namespace Papers.arxiv_2402_05560

open SimpleGraph

section HelperInequalities

/-- Algebraic inequality for Case 6 (subcases 6a–6d, `main.tex:324-341`). -/
private lemma case6_ineq {a l r₁ r₂ b : ℝ} (hl : 0 ≤ l) (hr₁ : 0 ≤ r₁) (hbal : b ≤ a + l) :
    min a l + min (r₁ + r₂) b + min r₁ r₂ ≤
      min a (l + (r₁ + r₂)) + l + min (l + r₁) r₂ + min l r₁ := by
  rcases le_total a (l + (r₁ + r₂)) with hA | hA
  · rw [min_eq_left hA]
    rcases le_total l r₁ with hL | hL
    · -- Case 6b: `a ≤ l + r` and `l ≤ r₁`
      rw [min_eq_left hL]
      have h1 : min a l ≤ l := min_le_right _ _
      have h2 : min (r₁ + r₂) b ≤ b := min_le_right _ _
      have h3 : min r₁ r₂ ≤ min (l + r₁) r₂ := min_le_min_right r₂ (by linarith)
      linarith
    · -- `a ≤ l + r` and `r₁ ≤ l`
      rw [min_eq_right hL]
      rcases le_total (l + r₁) r₂ with hR | hR
      · -- Case 6d: `l + r₁ ≤ r₂`
        rw [min_eq_left hR]
        have h1 : min a l ≤ l := min_le_right _ _
        have h2 : min (r₁ + r₂) b ≤ b := min_le_right _ _
        have h3 : min r₁ r₂ ≤ r₁ := min_le_left _ _
        linarith
      · -- Case 6c: `r₂ ≤ l + r₁`
        rw [min_eq_right hR]
        have h1 : min a l ≤ a := min_le_left _ _
        have h2 : min (r₁ + r₂) b ≤ r₁ + r₂ := min_le_left _ _
        have h3 : min r₁ r₂ ≤ r₁ := min_le_left _ _
        linarith
  · -- Case 6a: `l + r ≤ a`
    rw [min_eq_right hA]
    have h1 : min a l ≤ l := min_le_right _ _
    have h2 : min (r₁ + r₂) b ≤ r₁ + r₂ := min_le_left _ _
    have h3 : min r₁ r₂ ≤ min (l + r₁) r₂ := min_le_min_right r₂ (by linarith)
    have h4 : 0 ≤ min l r₁ := le_min hl hr₁
    linarith

/-- Algebraic step inequality for Case 7 spine induction. -/
private lemma case7_step_ineq {L D P' : ℝ} (hDL : D ≤ L) :
    min L (D + P') + min D P' ≤ L + min L P' := by
  rcases le_total L P' with h | h
  · rw [min_eq_left h]
    have h1 : min L (D + P') ≤ L := min_le_left _ _
    have h2 : min D P' ≤ D := min_le_left _ _
    linarith
  · rw [min_eq_right h]
    have h1 : min L (D + P') ≤ L := min_le_left _ _
    have h2 : min D P' ≤ P' := min_le_right _ _
    linarith

/-- Helper: in a valid EPT, the left and right subtrees have disjoint internal edge sets. -/
private lemma disjoint_edges_of_node {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    {a b : V} {l r : FullEPT V} (hab : G.Adj a b)
    (hl : IsEPTOn G (S ∩ compSide G a b) l) (hr : IsEPTOn G (S ∩ compSide G b a) r) :
    Disjoint l.edges r.edges := by
  rw [hl.edges_eq hG, hr.edges_eq hG, Set.disjoint_left]
  intro e he₁ he₂
  obtain ⟨p, q, rfl, hp₁, _, _⟩ := isEdgeIn_iff.mp he₁
  obtain ⟨p', q', heq, hp₂, hq₂, _⟩ := isEdgeIn_iff.mp he₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Set.disjoint_left.mp (disjoint_compSide hG hab) hp₁.2 hp₂.2
  · exact Set.disjoint_left.mp (disjoint_compSide hG hab) hp₁.2 hq₂.2

/-- Helper: for any edge `s(a, b)` inside `S₀ ⊆ S` on the `v`-side of `s(u, v)`, if `S₀` contains
all of `L = S ∩ compSide G u v`, then the side of `s(a, b)` not containing `L` has weight at most
`setWeight w L` whenever `s(u, v)` is balanced in `S`. -/
private lemma weight_side_le_of_balanced {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {w : V → ℝ} (hw : ∀ x, 0 < w x) {S S₀ : Set V} (hS₀ : S₀ ⊆ S) {u v a b : V}
    (huv : G.Adj u v) (hab : G.Adj a b) (ha : a ∈ S₀) (hb : b ∈ S₀)
    (he : IsBalancedEdgeOn G w S s(u, v))
    (ha_v : a ∈ compSide G v u) (hv_side : v ∈ compSide G b a) :
    setWeight w (S₀ ∩ compSide G a b) ≤ setWeight w (S ∩ compSide G u v) := by
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ (hw x).le
  have hsub_vu : S ∩ compSide G a b ⊂ S ∩ compSide G v u := by
    -- `compSide G a b ⊆ compSide G v u` since `s(u, v)` lies on the `b`-side of `s(a, b)`
    have hconn_ab : (G.induce (compSide G a b)).Connected := connected_induce_compSide hG
    have hv_not : v ∉ compSide G a b :=
      fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) h hv_side
    have hsub : compSide G a b ⊆ compSide G v u := by
      rcases subset_compSide_of_not_both_mem hG hconn_ab huv (fun h ↦ hv_not h.2) with h1 | h1
      · exfalso
        exact Set.disjoint_left.mp (disjoint_compSide hG huv) (h1 mem_compSide_self) ha_v
      · exact h1
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ⟨hx.1, hsub hx.2⟩, fun heq ↦ ?_⟩
    have hvS : v ∈ S := by
      obtain ⟨p, q, hpq, hpS, hqS, _⟩ := isEdgeIn_iff.mp (isBalancedEdgeOn_iff.mp he).1
      rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqS
      · exact hpS
    have : v ∈ S ∩ compSide G a b := heq ▸ ⟨hvS, mem_compSide_self⟩
    exact hv_not this.2
  have hle1 : setWeight w (S₀ ∩ compSide G a b) ≤ setWeight w (S ∩ compSide G a b) :=
    setWeight_mono hw0 (Set.inter_subset_inter_left _ hS₀)
  have hle2 : setWeight w (S ∩ compSide G a b) ≤ setWeight w (S ∩ compSide G u v) :=
    setWeight_le_of_balancedEdgeOn hG hw huv.symm hab
      (by rwa [Sym2.eq_swap]) (isEdgeIn_mk_iff.mpr ⟨hS₀ ha, hS₀ hb, hab⟩) hsub_vu
  exact hle1.trans hle2

/-- **Case 7 spine induction**:
For any subset `S₀ ⊆ S` containing `L = S ∩ compSide G u v` and `v`, and any valid EPT `T₀` of
`G[S₀]`, splitting `T₀` along the balanced edge `s(u, v)` of `G[S]` satisfies
`w(S₀ ∩ compSide G v u) + min(w(L), w(S₀ ∩ compSide G v u)) + augCost(T₀^u) + augCost(T₀^v) ≤`
`augCost(T₀)`. -/
private lemma case7_spine_bound {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {w : V → ℝ} (hw : ∀ x, 0 < w x) {S : Set V} {u v : V} (huv : G.Adj u v)
    (he : IsBalancedEdgeOn G w S s(u, v)) {S₀ : Set V} (hS₀ : S₀ ⊆ S)
    (hL_sub : S ∩ compSide G u v ⊆ S₀) (hu₀ : u ∈ S₀) (hv₀ : v ∈ S₀)
    {T₀ : FullEPT V} (hT₀ : IsEPTOn G S₀ T₀) :
    setWeight w (S₀ ∩ compSide G v u) +
      min (setWeight w (S ∩ compSide G u v)) (setWeight w (S₀ ∩ compSide G v u)) +
      augEptSum w (splitSide G u v T₀) + augEptSum w (splitSide G v u T₀) ≤
      augEptSum w T₀ := by
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ (hw x).le
  have hL_eq : S₀ ∩ compSide G u v = S ∩ compSide G u v := by
    ext x
    exact ⟨fun ⟨hx₀, hxu⟩ ↦ ⟨hS₀ hx₀, hxu⟩, fun ⟨hxS, hxu⟩ ↦ ⟨hL_sub ⟨hxS, hxu⟩, hxu⟩⟩
  induction hT₀ with
  | leaf x =>
    have hu' : u = x := hu₀
    have hv' : v = x := hv₀
    exact False.elim (huv.ne (hu'.trans hv'.symm))
  | @node S₀ a b l r ha hb hab hl hr ihl ihr =>
    by_cases hR : IsEdgeIn G (S₀ ∩ compSide G v u) s(a, b)
    · -- Root edge `s(a, b)` lies in `S₀ ∩ compSide G v u`: peel off the side not containing `L`.
      obtain ⟨haR, hbR, _⟩ := isEdgeIn_mk_iff.mp hR
      have hne : s(a, b) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact not_mem_compSide_other hG huv.symm haR.2
        · exact not_mem_compSide_other hG huv.symm hbR.2
      have hL_eq' : S₀ ∩ compSide G u v = S ∩ compSide G u v := hL_eq
      -- `u` and `v` lie on the same side of `s(a, b)`.
      rcases mem_compSide_or_swap hG hab u with hua | hub
      · -- `u, v ∈ compSide G a b`, so `L ⊆ S₀ ∩ compSide G a b`, and `D = S₀ ∩ compSide G b a ⊆ P`.
        have hva : v ∈ compSide G a b := mem_compSide_of_adj hua huv hne.symm
        have hL_in_l : S ∩ compSide G u v ⊆ S₀ ∩ compSide G a b := by
          intro x hx
          have hconnL : (G.induce (S ∩ compSide G u v)).Connected := by
            rw [← hL_eq']
            exact connected_induce_inter_compSide hG
              ((IsEPTOn.node ha hb hab hl hr).connected hG) hu₀
          have ha_not : a ∉ S ∩ compSide G u v :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG huv) h.2 haR.2
          rcases subset_compSide_of_not_both_mem hG hconnL hab (fun h ↦ ha_not h.1) with hsub | hsub
          · exact ⟨hL_sub hx, hsub hx⟩
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG hab) hua (hsub ⟨hS₀ hu₀,
              mem_compSide_self⟩)
        have hL_eq_l : (S₀ ∩ compSide G a b) ∩ compSide G u v = S ∩ compSide G u v := by
          ext x
          exact ⟨fun ⟨⟨hx₀, _⟩, hxu⟩ ↦ ⟨hS₀ hx₀, hxu⟩, fun hx ↦ ⟨hL_in_l hx, hx.2⟩⟩
        have hih := ihl (Set.inter_subset_left.trans hS₀) hL_in_l ⟨hu₀, hua⟩ ⟨hv₀, hva⟩ hL_eq_l
        have hD_le_L : setWeight w (S₀ ∩ compSide G b a) ≤ setWeight w (S ∩ compSide G u v) :=
          weight_side_le_of_balanced hG hw hS₀ huv hab.symm hb ha he hbR.2 hva
        -- Compute `splitSide` of `node s(a, b) l r`.
        have hR_sub : S₀ ∩ compSide G b a ⊆ compSide G v u := by
          have hconnR := hr.connected hG
          have hu_not : u ∉ S₀ ∩ compSide G b a :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) hua h.2
          rcases subset_compSide_of_not_both_mem hG hconnR huv (fun h ↦ hu_not h.1) with hsub | hsub
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG huv) (hsub ⟨hb,
              mem_compSide_self⟩) hbR.2
          · exact hsub
        have hres_r_u : restrictEPT (compSide G u v) r = none :=
          restrictEPT_eq_none_of_disjoint (by
            rw [hr.leaves_eq hG]
            exact (disjoint_compSide hG huv).symm.mono_left hR_sub)
        have hres_r_v : restrictEPT (compSide G v u) r = some r :=
          restrictEPT_eq_some_of_subset hr hR_sub
        obtain ⟨l_u, hl_u, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G u v)
          (connected_induce_compSide hG) hl ⟨u, ⟨hu₀, hua⟩, mem_compSide_self⟩
        obtain ⟨l_v, hl_v, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G v u)
          (connected_induce_compSide hG) hl ⟨v, ⟨hv₀, hva⟩, mem_compSide_self⟩
        have hsp_u : splitSide G u v (.node s(a, b) l r) = splitSide G u v l := by
          simp [splitSide_eq_getD, restrictEPT_node, hl_u, hres_r_u]
        have hsp_v : splitSide G v u (.node s(a, b) l r) = .node s(a, b) (splitSide G v u l) r := by
          simp [splitSide_eq_getD, restrictEPT_node, hl_v, hres_r_v]
        have hP_add : setWeight w (S₀ ∩ compSide G v u) =
            setWeight w (S₀ ∩ compSide G b a) +
              setWeight w ((S₀ ∩ compSide G a b) ∩ compSide G v u) := by
          have h1 := setWeight_inter_compSide_add hG w S₀ hab
          have h2 := setWeight_inter_compSide_add hG w S₀ huv
          have h3 := setWeight_inter_compSide_add hG w (S₀ ∩ compSide G a b) huv
          rw [hL_eq'] at h2
          rw [hL_eq_l] at h3
          linarith
        have hwl : l.weight w =
            setWeight w (S ∩ compSide G u v) +
              setWeight w ((S₀ ∩ compSide G a b) ∩ compSide G v u) := by
          rw [hl.weight_eq hG w, ← setWeight_inter_compSide_add hG w (S₀ ∩ compSide G a b) huv,
            hL_eq_l]
        have hwr : r.weight w = setWeight w (S₀ ∩ compSide G b a) := hr.weight_eq hG w
        have hlv_wt : (splitSide G v u l).weight w =
            setWeight w ((S₀ ∩ compSide G a b) ∩ compSide G v u) :=
          (splitSide_isEPTOn hG hl ⟨hv₀, hva⟩).weight_eq hG w
        have hmin_T : min (l.weight w) (r.weight w) = setWeight w (S₀ ∩ compSide G b a) := by
          rw [hwl, hwr]
          exact min_eq_right
            (by linarith [setWeight_nonneg hw0 ((S₀ ∩ compSide G a b) ∩ compSide G v u)])
        have hstep := case7_step_ineq (P' :=
          setWeight w ((S₀ ∩ compSide G a b) ∩ compSide G v u)) hD_le_L
        rw [hsp_u, hsp_v, augEptSum_node, augEptSum_node, hmin_T, hwl, hwr, hlv_wt, hP_add,
          min_comm (setWeight w ((S₀ ∩ compSide G a b) ∩ compSide G v u))]
        linarith
      · -- Symmetric: `u, v ∈ compSide G b a`, so `L ⊆ S₀ ∩ compSide G b a`,
        -- `D = S₀ ∩ compSide G a b ⊆ P`.
        have hvb : v ∈ compSide G b a :=
          mem_compSide_of_adj hub huv (fun h ↦ hne (Sym2.eq_swap.trans h.symm))
        have hL_in_r : S ∩ compSide G u v ⊆ S₀ ∩ compSide G b a := by
          intro x hx
          have hconnL : (G.induce (S ∩ compSide G u v)).Connected := by
            rw [← hL_eq']
            exact connected_induce_inter_compSide hG
              ((IsEPTOn.node ha hb hab hl hr).connected hG) hu₀
          have hb_not : b ∉ S ∩ compSide G u v :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG huv) h.2 hbR.2
          rcases subset_compSide_of_not_both_mem hG hconnL hab (fun h ↦ hb_not h.2) with hsub | hsub
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG hab) (hsub ⟨hS₀ hu₀,
              mem_compSide_self⟩) hub
          · exact ⟨hL_sub hx, hsub hx⟩
        have hL_eq_r : (S₀ ∩ compSide G b a) ∩ compSide G u v = S ∩ compSide G u v := by
          ext x
          exact ⟨fun ⟨⟨hx₀, _⟩, hxu⟩ ↦ ⟨hS₀ hx₀, hxu⟩, fun hx ↦ ⟨hL_in_r hx, hx.2⟩⟩
        have hih := ihr (Set.inter_subset_left.trans hS₀) hL_in_r ⟨hu₀, hub⟩ ⟨hv₀, hvb⟩ hL_eq_r
        have hD_le_L : setWeight w (S₀ ∩ compSide G a b) ≤ setWeight w (S ∩ compSide G u v) :=
          weight_side_le_of_balanced hG hw hS₀ huv hab ha hb he haR.2 hvb
        have hL_sub_v : S₀ ∩ compSide G a b ⊆ compSide G v u := by
          have hconnL := hl.connected hG
          have hu_not : u ∉ S₀ ∩ compSide G a b :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) h.2 hub
          rcases subset_compSide_of_not_both_mem hG hconnL huv (fun h ↦ hu_not h.1) with hsub | hsub
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG huv) (hsub ⟨ha,
              mem_compSide_self⟩) haR.2
          · exact hsub
        have hres_l_u : restrictEPT (compSide G u v) l = none :=
          restrictEPT_eq_none_of_disjoint (by
            rw [hl.leaves_eq hG]
            exact (disjoint_compSide hG huv).symm.mono_left hL_sub_v)
        have hres_l_v : restrictEPT (compSide G v u) l = some l :=
          restrictEPT_eq_some_of_subset hl hL_sub_v
        obtain ⟨r_u, hr_u, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G u v)
          (connected_induce_compSide hG) hr ⟨u, ⟨hu₀, hub⟩, mem_compSide_self⟩
        obtain ⟨r_v, hr_v, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G v u)
          (connected_induce_compSide hG) hr ⟨v, ⟨hv₀, hvb⟩, mem_compSide_self⟩
        have hsp_u : splitSide G u v (.node s(a, b) l r) = splitSide G u v r := by
          simp [splitSide_eq_getD, restrictEPT_node, hres_l_u, hr_u]
        have hsp_v : splitSide G v u (.node s(a, b) l r) = .node s(a, b) l (splitSide G v u r) := by
          simp [splitSide_eq_getD, restrictEPT_node, hres_l_v, hr_v]
        have hP_add : setWeight w (S₀ ∩ compSide G v u) =
            setWeight w (S₀ ∩ compSide G a b) +
              setWeight w ((S₀ ∩ compSide G b a) ∩ compSide G v u) := by
          have h1 := setWeight_inter_compSide_add hG w S₀ hab
          have h2 := setWeight_inter_compSide_add hG w S₀ huv
          have h3 := setWeight_inter_compSide_add hG w (S₀ ∩ compSide G b a) huv
          rw [hL_eq'] at h2
          rw [hL_eq_r] at h3
          linarith
        have hwl : l.weight w = setWeight w (S₀ ∩ compSide G a b) := hl.weight_eq hG w
        have hwr : r.weight w =
            setWeight w (S ∩ compSide G u v) +
              setWeight w ((S₀ ∩ compSide G b a) ∩ compSide G v u) := by
          rw [hr.weight_eq hG w, ← setWeight_inter_compSide_add hG w (S₀ ∩ compSide G b a) huv,
            hL_eq_r]
        have hrv_wt : (splitSide G v u r).weight w =
            setWeight w ((S₀ ∩ compSide G b a) ∩ compSide G v u) :=
          (splitSide_isEPTOn hG hr ⟨hv₀, hvb⟩).weight_eq hG w
        have hmin_T : min (l.weight w) (r.weight w) = setWeight w (S₀ ∩ compSide G a b) := by
          rw [hwl, hwr]
          exact min_eq_left
            (by linarith [setWeight_nonneg hw0 ((S₀ ∩ compSide G b a) ∩ compSide G v u)])
        have hstep := case7_step_ineq (P' :=
          setWeight w ((S₀ ∩ compSide G b a) ∩ compSide G v u)) hD_le_L
        rw [hsp_u, hsp_v, augEptSum_node, augEptSum_node, hmin_T, hwl, hwr, hrv_wt, hP_add]
        linarith
    · -- Base case: root edge `s(a, b)` does NOT lie in `S₀ ∩ compSide G v u`.
      have hbase := augEptSum_splitSide_asym_le hG hw0 (IsEPTOn.node ha hb hab hl hr) hu₀ hv₀ huv hR
      rw [hL_eq] at hbase
      linarith

end HelperInequalities

section RootBalancing

variable {V : Type*} [Fintype V]

/-- **Root-Balancing Lemma** (Cases 1–7 of Theorem 2, `main.tex:257-356`):
Let `G` be a finite tree with strictly positive vertex weights `w`, let `s(u, v)` be a `w`-balanced
edge of `G[S]`, and let `T` be any valid EPT of `G[S]`. Then there exist valid EPTs `T₁` of
`G[S ∩ compSide G u v]` and `T₂` of `G[S ∩ compSide G v u]` such that
`setWeight w S + augEptSum w T₁ + augEptSum w T₂ ≤ augEptSum w T`. -/
theorem root_balance_augEptSum_le {G : SimpleGraph V} (hG : G.IsTree) {w : V → ℝ}
    (hw : ∀ x, 0 < w x) {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (hbal : IsBalancedEdgeOn G w S s(u, v)) {T : FullEPT V} (hT : IsEPTOn G S T) :
    ∃ T₁ T₂ : FullEPT V,
      IsEPTOn G (S ∩ compSide G u v) T₁ ∧
      IsEPTOn G (S ∩ compSide G v u) T₂ ∧
      setWeight w S + augEptSum w T₁ + augEptSum w T₂ ≤ augEptSum w T := by
  classical
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ (hw x).le
  -- Strong induction on the depth of `s(u, v)` in `T`.
  suffices h : ∀ d : ℕ, ∀ (T : FullEPT V), IsEPTOn G S T → T.edgeDepth s(u, v) = d →
      ∃ T₁ T₂ : FullEPT V,
        IsEPTOn G (S ∩ compSide G u v) T₁ ∧
        IsEPTOn G (S ∩ compSide G v u) T₂ ∧
        setWeight w S + augEptSum w T₁ + augEptSum w T₂ ≤ augEptSum w T from
    h _ T hT rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T hT hd
    -- `T` cannot be a leaf because `s(u, v)` is an edge in `S`.
    cases hT with
    | leaf x =>
      have hu' : u = x := hu
      have hv' : v = x := hv
      exact False.elim (huv.ne (hu'.trans hv'.symm))
    | @node _ v₁ v₂ Lv Rv hv₁ hv₂ hv₁₂ hLv hRv =>
      -- **Case 1** (`main.tex:257-266`): root edge equals `s(u, v)`.
      by_cases hcase1 : s(v₁, v₂) = s(u, v)
      · rcases Sym2.eq_iff.mp hcase1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨Lv, Rv, hLv, hRv, ?_⟩
          rw [augEptSum_node, hLv.weight_eq hG w, hRv.weight_eq hG w,
            setWeight_inter_compSide_add hG w S huv]
          linarith [le_min (setWeight_nonneg hw0 (S ∩ compSide G v₁ v₂))
            (setWeight_nonneg hw0 (S ∩ compSide G v₂ v₁))]
        · refine ⟨Rv, Lv, hRv, hLv, ?_⟩
          rw [augEptSum_node, hLv.weight_eq hG w, hRv.weight_eq hG w,
            setWeight_inter_compSide_add hG w S huv.symm]
          linarith [le_min (setWeight_nonneg hw0 (S ∩ compSide G v₁ v₂))
            (setWeight_nonneg hw0 (S ∩ compSide G v₂ v₁))]
      · -- `s(u, v)` lies in either `Lv` or `Rv`. WLOG orient the root so `s(u, v)` lies in `Lv`.
        have hstep_oriented : ∀ (p₁ p₂ : V) (Lp Rp : FullEPT V),
            p₁ ∈ S → p₂ ∈ S → G.Adj p₁ p₂ →
            IsEPTOn G (S ∩ compSide G p₁ p₂) Lp →
            IsEPTOn G (S ∩ compSide G p₂ p₁) Rp →
            u ∈ S ∩ compSide G p₁ p₂ → v ∈ S ∩ compSide G p₁ p₂ →
            (FullEPT.node s(p₁, p₂) Lp Rp).edgeDepth s(u, v) = d →
            ∃ T₁ T₂ : FullEPT V,
              IsEPTOn G (S ∩ compSide G u v) T₁ ∧
              IsEPTOn G (S ∩ compSide G v u) T₂ ∧
              setWeight w S + augEptSum w T₁ + augEptSum w T₂ ≤
                augEptSum w (.node s(p₁, p₂) Lp Rp) := by
          intro p₁ p₂ Lp Rp hp₁ hp₂ hp₁₂ hLp hRp huL hvL hdp
          let SL := S ∩ compSide G p₁ p₂
          let B := S ∩ compSide G p₂ p₁
          have hconnS : (G.induce S).Connected :=
            (IsEPTOn.node hp₁ hp₂ hp₁₂ hLp hRp).connected hG
          -- Line 251: `w(B) < w(SL)`, so `min(w(SL), w(B)) = w(B)`.
          have hB_lt_SL : setWeight w B < setWeight w SL :=
            setWeight_other_side_lt_of_balancedEdgeOn hG hw hconnS huv hp₁₂ hp₁ hp₂ hbal huL hvL
          -- `Lp` cannot be a leaf since `s(u, v)` lies in `SL`.
          generalize hSL_var : S ∩ compSide G p₁ p₂ = SL_v at hLp
          cases hLp with
          | leaf x =>
            have hu' : u = x := by rw [hSL_var] at huL; exact huL
            have hv' : v = x := by rw [hSL_var] at hvL; exact hvL
            exact False.elim (huv.ne (hu'.trans hv'.symm))
          | @node _ l₁ l₂ T_l1 T_l2 hl₁ hl₂ hl₁₂ hTl1 hTl2 =>
            rw [← hSL_var] at hl₁ hl₂ hTl1 hTl2
            -- Orient `l = s(l₁, l₂)` so `p₁ ∈ SL ∩ compSide G l₂ l₁` (the `M` side), hence `B`
            -- attaches to `M` via `s(p₁, p₂)` and `A` is separated from `B` by `M`.
            have hstep_l : ∀ (a₁ a₂ : V) (TA TM : FullEPT V),
                a₁ ∈ SL → a₂ ∈ SL → G.Adj a₁ a₂ →
                IsEPTOn G (SL ∩ compSide G a₁ a₂) TA →
                IsEPTOn G (SL ∩ compSide G a₂ a₁) TM →
                p₁ ∈ SL ∩ compSide G a₂ a₁ →
                (FullEPT.node s(p₁, p₂) (.node s(a₁, a₂) TA TM) Rp).edgeDepth s(u, v) = d →
                ∃ T₁ T₂ : FullEPT V,
                  IsEPTOn G (S ∩ compSide G u v) T₁ ∧
                  IsEPTOn G (S ∩ compSide G v u) T₂ ∧
                  setWeight w S + augEptSum w T₁ + augEptSum w T₂ ≤
                    augEptSum w (.node s(p₁, p₂) (.node s(a₁, a₂) TA TM) Rp) := by
              intro a₁ a₂ TA TM ha₁ ha₂ ha₁₂ hTA hTM hp₁M hdp'
              let A := SL ∩ compSide G a₁ a₂
              let M := SL ∩ compSide G a₂ a₁
              have hdisj_AM : Disjoint A M :=
                (disjoint_compSide hG ha₁₂).mono Set.inter_subset_right Set.inter_subset_right
              have hdisj_SLB : Disjoint SL B :=
                (disjoint_compSide hG hp₁₂).mono Set.inter_subset_right Set.inter_subset_right
              have hdisj_MB : Disjoint M B := hdisj_SLB.mono_left Set.inter_subset_left
              have hdisj_AB : Disjoint A B := hdisj_SLB.mono_left Set.inter_subset_left
              have hdisj_A_MB : Disjoint A (M ∪ B) := Disjoint.union_right hdisj_AM hdisj_AB
              have hunion_AM : A ∪ M = SL := by
                dsimp only [A, M]
                rw [← Set.inter_union_distrib_left, union_compSide hG ha₁₂, Set.inter_univ]
              have hunion_SLB : SL ∪ B = S := by
                dsimp only [SL, B]
                rw [← Set.inter_union_distrib_left, union_compSide hG hp₁₂, Set.inter_univ]
              have hunion_AMB : A ∪ (M ∪ B) = S := by
                rw [← Set.union_assoc, hunion_AM, hunion_SLB]
              have hMB_ept : IsEPTOn G (M ∪ B) (.node s(p₁, p₂) TM Rp) :=
                hTM.glue hG hRp hdisj_MB hp₁₂ hp₁M ⟨hp₂, mem_compSide_self⟩
              have hA_eq : S ∩ compSide G a₁ a₂ = A := by
                obtain ⟨hsub1, hsub2⟩ := subset_compSide_of_disjoint_adj hG (hTA.connected hG)
                  (hMB_ept.connected hG) hdisj_A_MB ha₁₂ ⟨ha₁, mem_compSide_self⟩
                  (Or.inl ⟨ha₂, mem_compSide_self⟩)
                ext x
                constructor
                · rintro ⟨hxS, hxa⟩
                  rw [← hunion_AMB] at hxS
                  rcases hxS with hxA | hxMB
                  · exact hxA
                  · exact False.elim
                      (Set.disjoint_left.mp (disjoint_compSide hG ha₁₂) hxa (hsub2 hxMB))
                · intro hxA
                  exact ⟨hunion_AMB ▸ Or.inl hxA, hsub1 hxA⟩
              have hMB_eq : S ∩ compSide G a₂ a₁ = M ∪ B := by
                obtain ⟨hsub1, hsub2⟩ := subset_compSide_of_disjoint_adj hG (hTA.connected hG)
                  (hMB_ept.connected hG) hdisj_A_MB ha₁₂ ⟨ha₁, mem_compSide_self⟩
                  (Or.inl ⟨ha₂, mem_compSide_self⟩)
                ext x
                constructor
                · rintro ⟨hxS, hxa⟩
                  rw [← hunion_AMB] at hxS
                  rcases hxS with hxA | hxMB
                  · exact False.elim
                      (Set.disjoint_left.mp (disjoint_compSide hG ha₁₂) (hsub1 hxA) hxa)
                  · exact hxMB
                · intro hxMB
                  exact ⟨hunion_AMB ▸ Or.inr hxMB, hsub2 hxMB⟩
              have hw_SL : setWeight w SL = setWeight w A + setWeight w M := by
                rw [← hunion_AM, setWeight_union_of_disjoint w hdisj_AM]
              have hw_S : setWeight w S = setWeight w A + setWeight w M + setWeight w B := by
                rw [← hunion_SLB, setWeight_union_of_disjoint w hdisj_SLB, hw_SL]
              have hw_TA : TA.weight w = setWeight w A := hTA.weight_eq hG w
              have hw_TM : TM.weight w = setWeight w M := hTM.weight_eq hG w
              have hw_Rp : Rp.weight w = setWeight w B := hRp.weight_eq hG w
              have hmin_root :
                  min (setWeight w A + setWeight w M) (setWeight w B) = setWeight w B := by
                rw [← hw_SL]
                exact min_eq_right hB_lt_SL.le
              -- **Case 2** (`main.tex:267-280`): `s(a₁, a₂) = s(u, v)`.
              by_cases hcase2 : s(a₁, a₂) = s(u, v)
              · have hB_ss : S ∩ compSide G p₂ p₁ ⊂ S ∩ compSide G a₂ a₁ := by
                  rw [hMB_eq]
                  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_right, fun heq ↦ ?_⟩
                  have hp₁B : p₁ ∈ B := by
                    change p₁ ∈ S ∩ compSide G p₂ p₁
                    rw [heq]
                    exact Or.inl hp₁M
                  exact not_mem_compSide_other hG hp₁₂.symm hp₁B.2
                have hB_le_A : setWeight w B ≤ setWeight w A := by
                  have hle := setWeight_le_of_balancedEdgeOn hG hw ha₁₂.symm hp₁₂.symm
                    (by rw [Sym2.eq_swap, hcase2]; exact hbal)
                    (isEdgeIn_mk_iff.mpr ⟨hp₂, hp₁, hp₁₂.symm⟩) hB_ss
                  rwa [hA_eq] at hle
                rcases Sym2.eq_iff.mp hcase2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · refine ⟨TA, .node s(p₁, p₂) TM Rp, hA_eq.symm ▸ hTA, hMB_eq.symm ▸ hMB_ept, ?_⟩
                  simp only [augEptSum_node, FullEPT.weight_node, hw_TA, hw_TM, hw_Rp, hmin_root]
                  have h1 : min (setWeight w M) (setWeight w B) ≤ setWeight w B := min_le_right _ _
                  have h2 : 0 ≤ min (setWeight w A) (setWeight w M) :=
                    le_min (setWeight_nonneg hw0 A) (setWeight_nonneg hw0 M)
                  linarith
                · refine ⟨.node s(p₁, p₂) TM Rp, TA, hMB_eq.symm ▸ hMB_ept, hA_eq.symm ▸ hTA, ?_⟩
                  simp only [augEptSum_node, FullEPT.weight_node, hw_TA, hw_TM, hw_Rp, hmin_root]
                  have h1 : min (setWeight w M) (setWeight w B) ≤ setWeight w B := min_le_right _ _
                  have h2 : 0 ≤ min (setWeight w A) (setWeight w M) :=
                    le_min (setWeight_nonneg hw0 A) (setWeight_nonneg hw0 M)
                  linarith
              · -- `s(u, v)` lies in `A` (Case 3) or in `M` (Cases 4–7).
                have huv_AM : (u ∈ A ∧ v ∈ A) ∨ (u ∈ M ∧ v ∈ M) := by
                  rcases mem_compSide_or_swap hG ha₁₂ u with hua | hum
                  · exact Or.inl ⟨⟨huL, hua⟩, ⟨hvL, mem_compSide_of_adj hua huv (Ne.symm hcase2)⟩⟩
                  · exact Or.inr ⟨⟨huL, hum⟩,
                      ⟨hvL, mem_compSide_of_adj hum huv
                        (fun h ↦ hcase2 (Sym2.eq_swap.trans h.symm))⟩⟩
                rcases huv_AM with ⟨huA, hvA⟩ | ⟨huM, hvM⟩
                · -- **Case 3** (`main.tex:281-292`): `s(u, v)` lies inside `A`.
                  let Trot : FullEPT V := .node s(a₁, a₂) TA (.node s(p₁, p₂) TM Rp)
                  have hTrot : IsEPTOn G S Trot := by
                    rw [← hunion_AMB]
                    exact hTA.glue hG hMB_ept hdisj_A_MB ha₁₂ ⟨ha₁, mem_compSide_self⟩
                      (Or.inl ⟨ha₂, mem_compSide_self⟩)
                  have hMB_lt_A : setWeight w (M ∪ B) < setWeight w A := by
                    have hlt := setWeight_other_side_lt_of_balancedEdgeOn hG hw hconnS huv ha₁₂
                      ha₁.1 ha₂.1 hbal (hA_eq.symm ▸ huA) (hA_eq.symm ▸ hvA)
                    rwa [hA_eq, hMB_eq] at hlt
                  have hw_MB : setWeight w (M ∪ B) = setWeight w M + setWeight w B :=
                    setWeight_union_of_disjoint w hdisj_MB
                  have haug_rot : augEptSum w Trot ≤
                      augEptSum w (.node s(p₁, p₂) (.node s(a₁, a₂) TA TM) Rp) := by
                    simp only [Trot, augEptSum_node, FullEPT.weight_node,
                      hw_TA, hw_TM, hw_Rp, hmin_root]
                    have hmin_l : min (setWeight w A) (setWeight w M) = setWeight w M :=
                      min_eq_right (by linarith [setWeight_nonneg hw0 B])
                    have hmin_rot : min (setWeight w A) (setWeight w M + setWeight w B) =
                        setWeight w M + setWeight w B :=
                      min_eq_right (by linarith)
                    have hmin_mb : min (setWeight w M) (setWeight w B) ≤ setWeight w M :=
                      min_le_left _ _
                    rw [hmin_l, hmin_rot]
                    linarith
                  -- `edgeDepth` strictly decreases!
                  have he_in_TA : s(u, v) ∈ TA.edges := by
                    rw [hTA.edges_eq hG]
                    exact isEdgeIn_mk_iff.mpr ⟨huA, hvA, huv⟩
                  have he_in_node : s(u, v) ∈ (FullEPT.node s(a₁, a₂) TA TM).edges := by
                    simp [FullEPT.edges_node, he_in_TA]
                  have hne_p : s(u, v) ≠ s(p₁, p₂) := by
                    intro hEq
                    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact not_mem_compSide_other hG hp₁₂ hvL.2
                    · exact not_mem_compSide_other hG hp₁₂ huL.2
                  have hd_old : d = TA.edgeDepth s(u, v) + 2 := by
                    rw [← hdp',
                      FullEPT.edgeDepth_node_left hne_p he_in_node,
                      FullEPT.edgeDepth_node_left (Ne.symm hcase2) he_in_TA]
                  have hd_new : Trot.edgeDepth s(u, v) = TA.edgeDepth s(u, v) + 1 :=
                    FullEPT.edgeDepth_node_left (Ne.symm hcase2) he_in_TA
                  obtain ⟨T₁, T₂, hT₁, hT₂, hcost⟩ := ih _ (by omega) Trot hTrot rfl
                  exact ⟨T₁, T₂, hT₁, hT₂, hcost.trans haug_rot⟩
                · -- **Cases 4–7** (`main.tex:293-355`): `s(u, v)` lies inside `M`.
                  -- Split on whether `a₂ ∈ M` and `p₁ ∈ M` lie on different sides (Cases 4–6) or
                  -- the same side (Case 7) of `s(u, v)`.
                  have hdiff_side : ∀ (x y : V),
                      s(x, y) = s(u, v) → G.Adj x y → x ∈ M → y ∈ M →
                      a₂ ∈ M ∩ compSide G x y → p₁ ∈ M ∩ compSide G y x →
                      ∃ Tx Ty : FullEPT V,
                        IsEPTOn G (S ∩ compSide G x y) Tx ∧
                        IsEPTOn G (S ∩ compSide G y x) Ty ∧
                        setWeight w S + augEptSum w Tx + augEptSum w Ty ≤
                          augEptSum w (.node s(p₁, p₂) (.node s(a₁, a₂) TA TM) Rp) := by
                    intro x y hxy_eq hxy hxM hyM ha₂L hp₁R
                    let L := M ∩ compSide G x y
                    let R := M ∩ compSide G y x
                    have hbal_xy : IsBalancedEdgeOn G w S s(x, y) := hxy_eq.symm ▸ hbal
                    have hdisj_LR : Disjoint L R :=
                      (disjoint_compSide hG hxy).mono Set.inter_subset_right Set.inter_subset_right
                    have hunion_LR : L ∪ R = M := by
                      dsimp only [L, R]
                      rw [← Set.inter_union_distrib_left, union_compSide hG hxy, Set.inter_univ]
                    have hdisj_AL : Disjoint A L := hdisj_AM.mono_right Set.inter_subset_left
                    have hdisj_RB : Disjoint R B := hdisj_MB.mono_left Set.inter_subset_left
                    have hdisj_AL_RB : Disjoint (A ∪ L) (R ∪ B) := by
                      refine Disjoint.union_left
                        (Disjoint.union_right (hdisj_AM.mono_right Set.inter_subset_left) hdisj_AB)
                        (Disjoint.union_right hdisj_LR (hdisj_MB.mono_left Set.inter_subset_left))
                    have hunion_ALRB : (A ∪ L) ∪ (R ∪ B) = S := by
                      rw [← hunion_AMB, ← hunion_LR]
                      ext z; simp only [Set.mem_union]; tauto
                    have hconnL : (G.induce L).Connected :=
                      connected_induce_inter_compSide hG (hTM.connected hG) hxM
                    have hconnR : (G.induce R).Connected :=
                      connected_induce_inter_compSide hG (hTM.connected hG) hyM
                    have hconnAL : (G.induce (A ∪ L)).Connected :=
                      connected_induce_union_of_adj (hTA.connected hG) hconnL ha₁₂
                        ⟨ha₁, mem_compSide_self⟩ ha₂L
                    have hconnRB : (G.induce (R ∪ B)).Connected :=
                      connected_induce_union_of_adj hconnR (hRp.connected hG) hp₁₂
                        hp₁R ⟨hp₂, mem_compSide_self⟩
                    have hAL_eq : S ∩ compSide G x y = A ∪ L := by
                      obtain ⟨hsub1, hsub2⟩ := subset_compSide_of_disjoint_adj hG hconnAL hconnRB
                        hdisj_AL_RB hxy (Or.inr ⟨hxM, mem_compSide_self⟩)
                        (Or.inl ⟨hyM, mem_compSide_self⟩)
                      ext z
                      constructor
                      · rintro ⟨hzS, hzx⟩
                        rw [← hunion_ALRB] at hzS
                        rcases hzS with hz1 | hz2
                        · exact hz1
                        · exact False.elim
                            (Set.disjoint_left.mp (disjoint_compSide hG hxy) hzx (hsub2 hz2))
                      · intro hz1
                        exact ⟨hunion_ALRB ▸ Or.inl hz1, hsub1 hz1⟩
                    have hRB_eq : S ∩ compSide G y x = R ∪ B := by
                      obtain ⟨hsub1, hsub2⟩ := subset_compSide_of_disjoint_adj hG hconnAL hconnRB
                        hdisj_AL_RB hxy (Or.inr ⟨hxM, mem_compSide_self⟩)
                        (Or.inl ⟨hyM, mem_compSide_self⟩)
                      ext z
                      constructor
                      · rintro ⟨hzS, hzy⟩
                        rw [← hunion_ALRB] at hzS
                        rcases hzS with hz1 | hz2
                        · exact False.elim
                            (Set.disjoint_left.mp (disjoint_compSide hG hxy) (hsub1 hz1) hzy)
                        · exact hz2
                      · intro hz2
                        exact ⟨hunion_ALRB ▸ Or.inr hz2, hsub2 hz2⟩
                    have hw_M : setWeight w M = setWeight w L + setWeight w R := by
                      rw [← hunion_LR, setWeight_union_of_disjoint w hdisj_LR]
                    -- Balance inequality for Case 6: `w(B) ≤ w(A) + w(L)`.
                    have hB_le_AL : setWeight w B ≤ setWeight w A + setWeight w L := by
                      have hB_ss : S ∩ compSide G p₂ p₁ ⊂ S ∩ compSide G y x := by
                        rw [hRB_eq]
                        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_right, fun heq ↦ ?_⟩
                        have hp₁B : p₁ ∈ B := by
                          change p₁ ∈ S ∩ compSide G p₂ p₁
                          rw [heq]
                          exact Or.inl hp₁R
                        exact not_mem_compSide_other hG hp₁₂.symm hp₁B.2
                      have hle := setWeight_le_of_balancedEdgeOn hG hw hxy.symm hp₁₂.symm
                        (by rwa [Sym2.eq_swap]) (isEdgeIn_mk_iff.mpr ⟨hp₂, hp₁, hp₁₂.symm⟩) hB_ss
                      rw [hAL_eq, setWeight_union_of_disjoint w hdisj_AL] at hle
                      exact hle
                    -- Inspect the root `b = s(b₁, b₂)` of `TM`.
                    generalize hM_var : SL ∩ compSide G a₂ a₁ = M_v at hTM
                    cases hTM with
                    | leaf z =>
                      dsimp only [M] at hxM hyM
                      have hx' : x = z := by rw [hM_var] at hxM; exact hxM
                      have hy' : y = z := by rw [hM_var] at hyM; exact hyM
                      exact False.elim (hxy.ne (hx'.trans hy'.symm))
                    | @node _ b₁ b₂ S₁ S₂ hb₁ hb₂ hb₁₂ hS₁ hS₂ =>
                      rw [← hM_var] at hb₁ hb₂ hS₁ hS₂
                      -- **Case 4** (`main.tex:295-304`): `s(b₁, b₂) = s(x, y)`.
                      by_cases hcase4 : s(b₁, b₂) = s(x, y)
                      · rcases Sym2.eq_iff.mp hcase4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · let Tx := FullEPT.node s(a₁, a₂) TA S₁
                          let Ty := FullEPT.node s(p₁, p₂) S₂ Rp
                          have hTx : IsEPTOn G (S ∩ compSide G b₁ b₂) Tx :=
                            hAL_eq.symm ▸ hTA.glue hG hS₁ hdisj_AL ha₁₂ ⟨ha₁,
                              mem_compSide_self⟩ ha₂L
                          have hTy : IsEPTOn G (S ∩ compSide G b₂ b₁) Ty :=
                            hRB_eq.symm ▸ hS₂.glue hG hRp hdisj_RB hp₁₂ hp₁R ⟨hp₂,
                              mem_compSide_self⟩
                          refine ⟨Tx, Ty, hTx, hTy, ?_⟩
                          have hmin_root4 :
                              min (setWeight w A + (setWeight w L + setWeight w R))
                                (setWeight w B) = setWeight w B := by
                            rw [← hw_M]; exact hmin_root
                          simp only [Tx, Ty, augEptSum_node, FullEPT.weight_node,
                            hw_TA, hw_Rp, hS₁.weight_eq hG w, hS₂.weight_eq hG w]
                          have h1 : min (setWeight w A) (setWeight w L) ≤ setWeight w L :=
                            min_le_right _ _
                          have h2 : min (setWeight w R) (setWeight w B) ≤ setWeight w R :=
                            min_le_left _ _
                          have h3 : 0 ≤ min (setWeight w A) (setWeight w L + setWeight w R) :=
                            le_min (setWeight_nonneg hw0 A)
                              (add_nonneg (setWeight_nonneg hw0 L) (setWeight_nonneg hw0 R))
                          have h4 : 0 ≤ min (setWeight w L) (setWeight w R) :=
                            le_min (setWeight_nonneg hw0 L) (setWeight_nonneg hw0 R)
                          linarith
                        · let Tx := FullEPT.node s(a₁, a₂) TA S₂
                          let Ty := FullEPT.node s(p₁, p₂) S₁ Rp
                          have hTx : IsEPTOn G (S ∩ compSide G b₂ b₁) Tx :=
                            hAL_eq.symm ▸ hTA.glue hG hS₂ hdisj_AL ha₁₂ ⟨ha₁,
                              mem_compSide_self⟩ ha₂L
                          have hTy : IsEPTOn G (S ∩ compSide G b₁ b₂) Ty :=
                            hRB_eq.symm ▸ hS₁.glue hG hRp hdisj_RB hp₁₂ hp₁R ⟨hp₂,
                              mem_compSide_self⟩
                          refine ⟨Tx, Ty, hTx, hTy, ?_⟩
                          have hmin_root4 :
                              min (setWeight w A + (setWeight w R + setWeight w L))
                                (setWeight w B) = setWeight w B := by
                            rw [add_comm (setWeight w R), ← hw_M]; exact hmin_root
                          simp only [Tx, Ty, augEptSum_node, FullEPT.weight_node,
                            hw_TA, hw_Rp, hS₁.weight_eq hG w, hS₂.weight_eq hG w]
                          have h1 : min (setWeight w A) (setWeight w L) ≤ setWeight w L :=
                            min_le_right _ _
                          have h2 : min (setWeight w R) (setWeight w B) ≤ setWeight w R :=
                            min_le_left _ _
                          have h3 : 0 ≤ min (setWeight w A) (setWeight w R + setWeight w L) :=
                            le_min (setWeight_nonneg hw0 A)
                              (add_nonneg (setWeight_nonneg hw0 R) (setWeight_nonneg hw0 L))
                          have h4 : 0 ≤ min (setWeight w R) (setWeight w L) :=
                            le_min (setWeight_nonneg hw0 R) (setWeight_nonneg hw0 L)
                          linarith
                      · -- `s(b₁, b₂) ≠ s(x, y)`: `b₁, b₂ ∈ L` (**Case 5**) or `∈ R` (**Case 6**).
                        -- In both cases, we just split `TM = .node s(b₁, b₂) S₁ S₂` along `s(x, y)`
                        -- using `splitSide`!
                        let TL := splitSide G x y (.node s(b₁, b₂) S₁ S₂)
                        let TR := splitSide G y x (.node s(b₁, b₂) S₁ S₂)
                        have hTL : IsEPTOn G L TL :=
                          splitSide_isEPTOn hG (IsEPTOn.node hb₁ hb₂ hb₁₂ hS₁ hS₂) hxM
                        have hTR : IsEPTOn G R TR :=
                          splitSide_isEPTOn hG (IsEPTOn.node hb₁ hb₂ hb₁₂ hS₁ hS₂) hyM
                        let Tx := FullEPT.node s(a₁, a₂) TA TL
                        let Ty := FullEPT.node s(p₁, p₂) TR Rp
                        have hTx : IsEPTOn G (S ∩ compSide G x y) Tx :=
                          hAL_eq.symm ▸ hTA.glue hG hTL hdisj_AL ha₁₂ ⟨ha₁, mem_compSide_self⟩ ha₂L
                        have hTy : IsEPTOn G (S ∩ compSide G y x) Ty :=
                          hRB_eq.symm ▸ hTR.glue hG hRp hdisj_RB hp₁₂ hp₁R ⟨hp₂, mem_compSide_self⟩
                        refine ⟨Tx, Ty, hTx, hTy, ?_⟩
                        -- Helper: check `augEptSum w TL + augEptSum w TR` in Case 5 and Case 6!
                        have hcase5_or_6 : (b₁ ∈ L ∧ b₂ ∈ L) ∨ (b₁ ∈ R ∧ b₂ ∈ R) := by
                          rcases mem_compSide_or_swap hG hxy b₁ with hb₁L | hb₁R
                          · exact Or.inl ⟨⟨hb₁, hb₁L⟩, ⟨hb₂, mem_compSide_of_adj hb₁L hb₁₂ hcase4⟩⟩
                          · exact Or.inr ⟨⟨hb₁, hb₁R⟩,
                              ⟨hb₂, mem_compSide_of_adj hb₁R hb₁₂
                                (fun h ↦ hcase4 (h.trans Sym2.eq_swap))⟩⟩
                        rcases hcase5_or_6 with ⟨hb₁L, hb₂L⟩ | ⟨hb₁R, hb₂R⟩
                        · -- **Case 5** (`main.tex:305-314`): `s(b₁, b₂)` lies in `L`, so root of
                          -- `TM` is NOT in `R`! Apply `augEptSum_splitSide_asym_le` directly!
                          have hnotR : ¬ IsEdgeIn G R s(b₁, b₂) := by
                            intro hmem
                            obtain ⟨h1, _, _⟩ := isEdgeIn_mk_iff.mp hmem
                            exact Set.disjoint_left.mp hdisj_LR hb₁L h1
                          have hsplit_asym := augEptSum_splitSide_asym_le hG hw0
                            (IsEPTOn.node hb₁ hb₂ hb₁₂ hS₁ hS₂) hxM hyM hxy hnotR
                          have hw_TM' : S₁.weight w + S₂.weight w = setWeight w M := by
                            rw [hS₁.weight_eq hG w, hS₂.weight_eq hG w,
                              setWeight_inter_compSide_add hG w M hb₁₂]
                          simp only [Tx, Ty, augEptSum_node, FullEPT.weight_node,
                            hw_TA, hw_Rp, hw_TM', hmin_root, hTL.weight_eq hG w, hTR.weight_eq hG w]
                          have h1 : min (setWeight w A) (setWeight w L) ≤
                              min (setWeight w A) (setWeight w M) :=
                            min_le_min_left _ (by linarith [setWeight_nonneg hw0 R])
                          have h2 : min (setWeight w R) (setWeight w B) ≤ setWeight w R :=
                            min_le_left _ _
                          have h3 : 0 ≤ min (setWeight w L) (setWeight w R) :=
                            le_min (setWeight_nonneg hw0 L) (setWeight_nonneg hw0 R)
                          have haug_M : augEptSum w (.node s(b₁, b₂) S₁ S₂) =
                              augEptSum w S₁ + augEptSum w S₂ +
                                (S₁.weight w + S₂.weight w) + min (S₁.weight w) (S₂.weight w) :=
                            augEptSum_node w s(b₁, b₂) S₁ S₂
                          linarith
                        · -- **Case 6** (`main.tex:315-343`): `s(b₁, b₂)` lies in `R`!
                          -- Orient `S₁, S₂` so `x, y` lie in `S₁` (covering `L ∪ R₁`) and `S₂`
                          -- covers `R₂ ⊆ R`.
                          have hcase6_aux : ∀ (c₁ c₂ : V) (U₁ U₂ : FullEPT V),
                              c₁ ∈ R → c₂ ∈ R → G.Adj c₁ c₂ →
                              IsEPTOn G (M ∩ compSide G c₁ c₂) U₁ →
                              IsEPTOn G (M ∩ compSide G c₂ c₁) U₂ →
                              x ∈ M ∩ compSide G c₁ c₂ → y ∈ M ∩ compSide G c₁ c₂ →
                              setWeight w S + augEptSum w (FullEPT.node s(a₁, a₂) TA
                                (splitSide G x y (.node s(c₁, c₂) U₁ U₂))) +
                              augEptSum w (FullEPT.node s(p₁, p₂)
                                (splitSide G y x (.node s(c₁, c₂) U₁ U₂)) Rp) ≤
                              augEptSum w (.node s(p₁, p₂)
                                (.node s(a₁, a₂) TA (.node s(c₁, c₂) U₁ U₂)) Rp) := by
                            intro c₁ c₂ U₁ U₂ hc₁ hc₂ hc₁₂ hU₁ hU₂ hxU₁ hyU₁
                            let R₁ := (M ∩ compSide G c₁ c₂) ∩ compSide G y x
                            let R₂ := M ∩ compSide G c₂ c₁
                            have hR₂_sub : R₂ ⊆ compSide G y x := by
                              have hconnU₂ := hU₂.connected hG
                              have hx_not : x ∉ R₂ :=
                                fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hc₁₂) hxU₁.2 h.2
                              rcases subset_compSide_of_not_both_mem hG hconnU₂ hxy
                                (fun h ↦ hx_not h.1) with hsub | hsub
                              · exfalso
                                exact Set.disjoint_left.mp (disjoint_compSide hG hxy)
                                  (hsub ⟨hc₂.1, mem_compSide_self⟩) hc₂.2
                              · exact hsub
                            have hL_eq_U₁ : (M ∩ compSide G c₁ c₂) ∩ compSide G x y = L := by
                              ext z
                              constructor
                              · rintro ⟨⟨hzM, _⟩, hzx⟩; exact ⟨hzM, hzx⟩
                              · rintro ⟨hzM, hzx⟩
                                rcases mem_compSide_or_swap hG hc₁₂ z with hzc₁ | hzc₂
                                · exact ⟨⟨hzM, hzc₁⟩, hzx⟩
                                · exfalso
                                  exact Set.disjoint_left.mp (disjoint_compSide hG hxy) hzx
                                    (hR₂_sub ⟨hzM, hzc₂⟩)
                            have hres_U₂_x : restrictEPT (compSide G x y) U₂ = none :=
                              restrictEPT_eq_none_of_disjoint (by
                                rw [hU₂.leaves_eq hG]
                                exact (disjoint_compSide hG hxy).symm.mono_left hR₂_sub)
                            have hres_U₂_y : restrictEPT (compSide G y x) U₂ = some U₂ :=
                              restrictEPT_eq_some_of_subset hU₂ hR₂_sub
                            obtain ⟨u1x, hu1x, _⟩ := restrictEPT_eq_some_and_isEPTOn hG
                              (A := compSide G x y) (connected_induce_compSide hG) hU₁
                              ⟨x, hxU₁, mem_compSide_self⟩
                            obtain ⟨u1y, hu1y, _⟩ := restrictEPT_eq_some_and_isEPTOn hG
                              (A := compSide G y x) (connected_induce_compSide hG) hU₁
                              ⟨y, hyU₁, mem_compSide_self⟩
                            have hsp_x : splitSide G x y (.node s(c₁, c₂) U₁ U₂) =
                                splitSide G x y U₁ := by
                              simp [splitSide_eq_getD, restrictEPT_node, hu1x, hres_U₂_x]
                            have hsp_y : splitSide G y x (.node s(c₁, c₂) U₁ U₂) =
                                .node s(c₁, c₂) (splitSide G y x U₁) U₂ := by
                              simp [splitSide_eq_getD, restrictEPT_node, hu1y, hres_U₂_y]
                            have hsplit_U₁ :=
                              augEptSum_splitSide_two_min_le hG hw0 hU₁ hxU₁ hyU₁ hxy
                            rw [hL_eq_U₁] at hsplit_U₁
                            have hw_U₁ : U₁.weight w = setWeight w L + setWeight w R₁ := by
                              rw [hU₁.weight_eq hG w,
                                ← setWeight_inter_compSide_add hG w (M ∩ compSide G c₁ c₂) hxy,
                                hL_eq_U₁]
                            have hw_U₂ : U₂.weight w = setWeight w R₂ := hU₂.weight_eq hG w
                            have hw_sp_x : (splitSide G x y U₁).weight w = setWeight w L := by
                              rw [(splitSide_isEPTOn hG hU₁ hxU₁).weight_eq hG w, hL_eq_U₁]
                            have hw_sp_y : (splitSide G y x U₁).weight w = setWeight w R₁ :=
                              (splitSide_isEPTOn hG hU₁ hyU₁).weight_eq hG w
                            have hw_R : setWeight w R = setWeight w R₁ + setWeight w R₂ := by
                              have h1 := setWeight_inter_compSide_add hG w M hc₁₂
                              have h2 :=
                                setWeight_inter_compSide_add hG w (M ∩ compSide G c₁ c₂) hxy
                              rw [hL_eq_U₁] at h2
                              linarith
                            have hmin_root' :
                                min (setWeight w A +
                                  (setWeight w L + setWeight w R₁ + setWeight w R₂))
                                  (setWeight w B) = setWeight w B := by
                              have hsum : setWeight w L + setWeight w R₁ + setWeight w R₂ =
                                  setWeight w M := by
                                linarith
                              rw [hsum, ← hw_SL]
                              exact min_eq_right hB_lt_SL.le
                            have h6 := case6_ineq (r₂ := setWeight w R₂)
                              (setWeight_nonneg hw0 L) (setWeight_nonneg hw0 R₁) hB_le_AL
                            rw [← add_assoc (setWeight w L)] at h6
                            have hmin_pos : 0 ≤ min (setWeight w L) (setWeight w R₁) :=
                              le_min (setWeight_nonneg hw0 L) (setWeight_nonneg hw0 R₁)
                            rw [hsp_x, hsp_y]
                            simp only [augEptSum_node, FullEPT.weight_node, hw_TA, hw_Rp,
                              hw_U₁, hw_U₂, hw_sp_x, hw_sp_y, hmin_root']
                            linarith
                          have hxy_same : (x ∈ M ∩ compSide G b₁ b₂ ∧ y ∈ M ∩ compSide G b₁ b₂) ∨
                              (x ∈ M ∩ compSide G b₂ b₁ ∧ y ∈ M ∩ compSide G b₂ b₁) := by
                            rcases mem_compSide_or_swap hG hb₁₂ x with hxb₁ | hxb₂
                            · exact Or.inl ⟨⟨hxM, hxb₁⟩,
                                ⟨hyM, mem_compSide_of_adj hxb₁ hxy (Ne.symm hcase4)⟩⟩
                            · exact Or.inr ⟨⟨hxM, hxb₂⟩,
                                ⟨hyM, mem_compSide_of_adj hxb₂ hxy
                                  (fun h ↦ hcase4 (Sym2.eq_swap.trans h.symm))⟩⟩
                          rcases hxy_same with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
                          · exact hcase6_aux b₁ b₂ S₁ S₂ hb₁R hb₂R hb₁₂ hS₁ hS₂ hx1 hy1
                          · have hsw_x : splitSide G x y (.node s(b₁, b₂) S₁ S₂) =
                                splitSide G x y (.node s(b₂, b₁) S₂ S₁) := by
                              have hS₁_sub : M ∩ compSide G b₁ b₂ ⊆ compSide G y x := by
                                have hconn1 := hS₁.connected hG
                                have hx_not : x ∉ M ∩ compSide G b₁ b₂ := fun h ↦
                                  Set.disjoint_left.mp (disjoint_compSide hG hb₁₂) h.2 hx2.2
                                rcases subset_compSide_of_not_both_mem hG hconn1 hxy
                                  (fun h ↦ hx_not h.1) with hsub | hsub
                                · exfalso
                                  exact Set.disjoint_left.mp (disjoint_compSide hG hxy)
                                    (hsub ⟨hb₁, mem_compSide_self⟩) hb₁R.2
                                · exact hsub
                              have hnone : restrictEPT (compSide G x y) S₁ = none :=
                                restrictEPT_eq_none_of_disjoint (by
                                  rw [hS₁.leaves_eq hG]
                                  exact (disjoint_compSide hG hxy).symm.mono_left hS₁_sub)
                              simp only [splitSide_eq_getD, restrictEPT_node, hnone]
                              cases restrictEPT (compSide G x y) S₂ <;> rfl
                            have haug_sw_y : augEptSum w (splitSide G y x (.node s(b₁, b₂) S₁ S₂)) =
                                augEptSum w (splitSide G y x (.node s(b₂, b₁) S₂ S₁)) := by
                              simp only [splitSide_eq_getD, restrictEPT_node, Sym2.eq_swap]
                              cases restrictEPT (compSide G y x) S₁ with
                              | none =>
                                cases restrictEPT (compSide G y x) S₂ <;> simp
                              | some l' =>
                                cases restrictEPT (compSide G y x) S₂ with
                                | none => simp
                                | some r' =>
                                  simp only [Option.getD_some, augEptSum_node]
                                  rw [add_comm (l'.weight w) (r'.weight w),
                                    min_comm (l'.weight w) (r'.weight w)]
                                  ring
                            have hwt_sw_y : (splitSide G y x (.node s(b₁, b₂) S₁ S₂)).weight w =
                                (splitSide G y x (.node s(b₂, b₁) S₂ S₁)).weight w := by
                              have h1 := (splitSide_isEPTOn (v := x) hG
                                (IsEPTOn.node hb₁ hb₂ hb₁₂ hS₁ hS₂) hyM).weight_eq hG w
                              have h2 := (splitSide_isEPTOn (v := x) hG
                                (IsEPTOn.node hb₂ hb₁ hb₁₂.symm hS₂ hS₁) hyM).weight_eq hG w
                              exact h1.trans h2.symm
                            have hmain := hcase6_aux b₂ b₁ S₂ S₁ hb₂R hb₁R hb₁₂.symm hS₂ hS₁ hx2 hy2
                            dsimp only [Tx, Ty, TL, TR]
                            rw [hsw_x]
                            have hEqR : augEptSum w (.node s(p₁, p₂)
                                (.node s(a₁, a₂) TA (.node s(b₂, b₁) S₂ S₁)) Rp) =
                              augEptSum w (.node s(p₁, p₂)
                                (.node s(a₁, a₂) TA (.node s(b₁, b₂) S₁ S₂)) Rp) := by
                              simp only [augEptSum_node, FullEPT.weight_node,
                                add_comm (S₂.weight w) (S₁.weight w),
                                min_comm (S₂.weight w) (S₁.weight w)]
                              ring
                            rw [hEqR] at hmain
                            have hEqL : augEptSum w (FullEPT.node s(p₁, p₂)
                                (splitSide G y x (.node s(b₁, b₂) S₁ S₂)) Rp) =
                              augEptSum w (FullEPT.node s(p₁, p₂)
                                (splitSide G y x (.node s(b₂, b₁) S₂ S₁)) Rp) := by
                              simp only [augEptSum_node, haug_sw_y, hwt_sw_y]
                            simpa [hEqL] using hmain
                  -- Now handle **Case 7** (`a₂` and `p₁` on the same side of `s(u, v)`).
                  have hsame_side : ∀ (x y : V),
                      s(x, y) = s(u, v) → G.Adj x y → x ∈ M → y ∈ M →
                      a₂ ∈ M ∩ compSide G y x → p₁ ∈ M ∩ compSide G y x →
                      ∃ Tx Ty : FullEPT V,
                        IsEPTOn G (S ∩ compSide G x y) Tx ∧
                        IsEPTOn G (S ∩ compSide G y x) Ty ∧
                        setWeight w S + augEptSum w Tx + augEptSum w Ty ≤
                          augEptSum w (.node s(p₁, p₂) (.node s(a₁, a₂) TA TM) Rp) := by
                    intro x y hxy_eq hxy hxM hyM ha₂R hp₁R
                    let L := M ∩ compSide G x y
                    let R := M ∩ compSide G y x
                    have hbal_xy : IsBalancedEdgeOn G w S s(x, y) := hxy_eq.symm ▸ hbal
                    have hdisj_LR : Disjoint L R :=
                      (disjoint_compSide hG hxy).mono Set.inter_subset_right Set.inter_subset_right
                    have hunion_LR : L ∪ R = M := by
                      dsimp only [L, R]
                      rw [← Set.inter_union_distrib_left, union_compSide hG hxy, Set.inter_univ]
                    have hdisj_AR : Disjoint A R := hdisj_AM.mono_right Set.inter_subset_left
                    have hdisj_RB : Disjoint R B := hdisj_MB.mono_left Set.inter_subset_left
                    have hdisj_AR_B : Disjoint (A ∪ R) B := Disjoint.union_left hdisj_AB hdisj_RB
                    have hdisj_L_ARB : Disjoint L ((A ∪ R) ∪ B) := by
                      refine Disjoint.union_right
                        (Disjoint.union_right (hdisj_AM.symm.mono_left Set.inter_subset_left)
                          hdisj_LR)
                        (hdisj_MB.mono_left Set.inter_subset_left)
                    have hunion_LARB : L ∪ ((A ∪ R) ∪ B) = S := by
                      rw [← hunion_AMB, ← hunion_LR]
                      ext z; simp only [Set.mem_union]; tauto
                    have hTL : IsEPTOn G L (splitSide G x y TM) :=
                      splitSide_isEPTOn hG hTM hxM
                    have hTR : IsEPTOn G R (splitSide G y x TM) :=
                      splitSide_isEPTOn hG hTM hyM
                    have hTAR : IsEPTOn G (A ∪ R) (.node s(a₁, a₂) TA (splitSide G y x TM)) :=
                      hTA.glue hG hTR hdisj_AR ha₁₂ ⟨ha₁, mem_compSide_self⟩ ha₂R
                    have hTy : IsEPTOn G ((A ∪ R) ∪ B)
                        (.node s(p₁, p₂) (.node s(a₁, a₂) TA (splitSide G y x TM)) Rp) :=
                      hTAR.glue hG hRp hdisj_AR_B hp₁₂ (Or.inr hp₁R) ⟨hp₂, mem_compSide_self⟩
                    have hL_eq : S ∩ compSide G x y = L := by
                      obtain ⟨hsub1, hsub2⟩ := subset_compSide_of_disjoint_adj hG
                        (hTL.connected hG) (hTy.connected hG) hdisj_L_ARB hxy
                        ⟨hxM, mem_compSide_self⟩ (Or.inl (Or.inr ⟨hyM, mem_compSide_self⟩))
                      ext z
                      constructor
                      · rintro ⟨hzS, hzx⟩
                        rw [← hunion_LARB] at hzS
                        rcases hzS with hzL | hzRest
                        · exact hzL
                        · exact False.elim
                            (Set.disjoint_left.mp (disjoint_compSide hG hxy) hzx (hsub2 hzRest))
                      · intro hzL
                        exact ⟨hunion_LARB ▸ Or.inl hzL, hsub1 hzL⟩
                    have hRest_eq : S ∩ compSide G y x = (A ∪ R) ∪ B := by
                      obtain ⟨hsub1, hsub2⟩ := subset_compSide_of_disjoint_adj hG
                        (hTL.connected hG) (hTy.connected hG) hdisj_L_ARB hxy
                        ⟨hxM, mem_compSide_self⟩ (Or.inl (Or.inr ⟨hyM, mem_compSide_self⟩))
                      ext z
                      constructor
                      · rintro ⟨hzS, hzy⟩
                        rw [← hunion_LARB] at hzS
                        rcases hzS with hzL | hzRest
                        · exact False.elim
                            (Set.disjoint_left.mp (disjoint_compSide hG hxy) (hsub1 hzL) hzy)
                        · exact hzRest
                      · intro hzRest
                        exact ⟨hunion_LARB ▸ Or.inr hzRest, hsub2 hzRest⟩
                    refine ⟨splitSide G x y TM,
                      .node s(p₁, p₂) (.node s(a₁, a₂) TA (splitSide G y x TM)) Rp,
                      hL_eq.symm ▸ hTL, hRest_eq.symm ▸ hTy, ?_⟩
                    -- Balance inequalities: `w(A) ≤ w(L)` and `w(B) ≤ w(L)`.
                    have hB_le_L : setWeight w B ≤ setWeight w L := by
                      have hB_ss : S ∩ compSide G p₂ p₁ ⊂ S ∩ compSide G y x := by
                        rw [hRest_eq]
                        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_right, fun heq ↦ ?_⟩
                        have hp₁B : p₁ ∈ B := by
                          change p₁ ∈ S ∩ compSide G p₂ p₁
                          rw [heq]
                          exact Or.inl (Or.inr hp₁R)
                        exact not_mem_compSide_other hG hp₁₂.symm hp₁B.2
                      have hle := setWeight_le_of_balancedEdgeOn hG hw hxy.symm hp₁₂.symm
                        (by rwa [Sym2.eq_swap]) (isEdgeIn_mk_iff.mpr ⟨hp₂, hp₁, hp₁₂.symm⟩) hB_ss
                      rwa [hL_eq] at hle
                    have hA_le_L : setWeight w A ≤ setWeight w L := by
                      have hA_ss : S ∩ compSide G a₁ a₂ ⊂ S ∩ compSide G y x := by
                        rw [hA_eq, hRest_eq]
                        refine Set.ssubset_iff_subset_ne.mpr
                          ⟨Set.subset_union_left.trans Set.subset_union_left, fun heq ↦ ?_⟩
                        have ha₂A : a₂ ∈ A := heq ▸ Or.inl (Or.inr ha₂R)
                        exact not_mem_compSide_other hG ha₁₂ ha₂A.2
                      have hle := setWeight_le_of_balancedEdgeOn hG hw hxy.symm ha₁₂
                        (by rwa [Sym2.eq_swap]) (isEdgeIn_mk_iff.mpr ⟨ha₁.1, ha₂.1, ha₁₂⟩) hA_ss
                      rw [hA_eq, hL_eq] at hle
                      exact hle
                    -- Apply the Case 7 spine bound to `TM`!
                    have hM_sub_S : M ⊆ S := Set.inter_subset_left.trans Set.inter_subset_left
                    have hL_sub_M : S ∩ compSide G x y ⊆ M := by
                      rw [hL_eq]; exact Set.inter_subset_left
                    have hspine := case7_spine_bound hG hw hxy hbal_xy hM_sub_S hL_sub_M hxM hyM hTM
                    rw [hL_eq] at hspine
                    have hw_M : setWeight w M = setWeight w L + setWeight w R := by
                      rw [← hunion_LR, setWeight_union_of_disjoint w hdisj_LR]
                    have hw_TR : (splitSide G y x TM).weight w = setWeight w R :=
                      hTR.weight_eq hG w
                    have hmin_AM : min (setWeight w A) (setWeight w M) = setWeight w A :=
                      min_eq_left (by linarith [setWeight_nonneg hw0 R])
                    have h1 : min (setWeight w A + setWeight w R) (setWeight w B) ≤ setWeight w B :=
                      min_le_right _ _
                    have h2 : min (setWeight w A) (setWeight w R) ≤
                        min (setWeight w L) (setWeight w R) :=
                      min_le_min_right _ hA_le_L
                    simp only [augEptSum_node, FullEPT.weight_node, hw_TA, hw_TM,
                      hw_Rp, hw_TR, hmin_root, hmin_AM]
                    linarith
                  -- Now dispatch the 4 combinations of `(a₂, p₁) ∈ (L or R) × (L or R)`!
                  rcases mem_compSide_or_swap hG huv a₂ with ha₂u | ha₂v <;>
                    rcases mem_compSide_or_swap hG huv p₁ with hp₁u | hp₁v
                  · -- Both in `compSide G u v`: Case 7 with `(x, y) = (v, u)`
                    obtain ⟨Tv, Tu, hTv, hTu, hcost⟩ := hsame_side v u Sym2.eq_swap huv.symm
                      hvM huM ⟨⟨ha₂, mem_compSide_self⟩, ha₂u⟩ ⟨hp₁M, hp₁u⟩
                    exact ⟨Tu, Tv, hTu, hTv, by linarith⟩
                  · -- `a₂ ∈ u`-side, `p₁ ∈ v`-side: Cases 4–6 with `(x, y) = (u, v)`
                    exact hdiff_side u v rfl huv huM hvM ⟨⟨ha₂, mem_compSide_self⟩, ha₂u⟩ ⟨hp₁M,
                      hp₁v⟩
                  · -- `a₂ ∈ v`-side, `p₁ ∈ u`-side: Cases 4–6 with `(x, y) = (v, u)`
                    obtain ⟨Tv, Tu, hTv, hTu, hcost⟩ := hdiff_side v u Sym2.eq_swap huv.symm
                      hvM huM ⟨⟨ha₂, mem_compSide_self⟩, ha₂v⟩ ⟨hp₁M, hp₁u⟩
                    exact ⟨Tu, Tv, hTu, hTv, by linarith⟩
                  · -- Both in `compSide G v u`: Case 7 with `(x, y) = (u, v)`
                    exact hsame_side u v rfl huv huM hvM ⟨⟨ha₂, mem_compSide_self⟩, ha₂v⟩ ⟨hp₁M,
                      hp₁v⟩
            -- Dispatch orientation of `l = s(l₁, l₂)` depending on which side contains `p₁`:
            rcases mem_compSide_or_swap hG hl₁₂ p₁ with hp₁_1 | hp₁_2
            · -- `p₁ ∈ SL ∩ compSide G l₁ l₂`: swap children of `l`.
              have hdp_sw : (FullEPT.node s(p₁, p₂) (.node s(l₂, l₁) T_l2 T_l1) Rp).edgeDepth
                  s(u, v) = d := by
                have hdisj_l := disjoint_edges_of_node hG hl₁₂ hTl1 hTl2
                have hne_p : s(u, v) ≠ s(p₁, p₂) := by
                  intro hEq
                  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact not_mem_compSide_other hG hp₁₂ hvL.2
                  · exact not_mem_compSide_other hG hp₁₂ huL.2
                have he_in_1 : s(u, v) ∈ (FullEPT.node s(l₁, l₂) T_l1 T_l2).edges := by
                  rw [(IsEPTOn.node hl₁ hl₂ hl₁₂ hTl1 hTl2).edges_eq hG]
                  exact isEdgeIn_mk_iff.mpr ⟨huL, hvL, huv⟩
                have he_in_2 : s(u, v) ∈ (FullEPT.node s(l₂, l₁) T_l2 T_l1).edges := by
                  rw [(IsEPTOn.node hl₂ hl₁ hl₁₂.symm hTl2 hTl1).edges_eq hG]
                  exact isEdgeIn_mk_iff.mpr ⟨huL, hvL, huv⟩
                rw [FullEPT.edgeDepth_node_left hne_p he_in_2, ← hdp,
                  FullEPT.edgeDepth_node_left hne_p he_in_1,
                  Sym2.eq_swap (a := l₂) (b := l₁),
                  FullEPT.edgeDepth_swap_root _ _ T_l1 T_l2 hdisj_l]
              obtain ⟨T₁, T₂, hT₁, hT₂, hcost⟩ := hstep_l l₂ l₁ T_l2 T_l1 hl₂ hl₁ hl₁₂.symm
                hTl2 hTl1 ⟨⟨hp₁, mem_compSide_self⟩, hp₁_1⟩ hdp_sw
              refine ⟨T₁, T₂, hT₁, hT₂, ?_⟩
              have hEqAug : augEptSum w (.node s(p₁, p₂) (.node s(l₂, l₁) T_l2 T_l1) Rp) =
                  augEptSum w (.node s(p₁, p₂) (.node s(l₁, l₂) T_l1 T_l2) Rp) := by
                simp only [augEptSum_node, FullEPT.weight_node,
                  add_comm (T_l2.weight w) (T_l1.weight w),
                  min_comm (T_l2.weight w) (T_l1.weight w)]
                ring
              linarith
            · exact hstep_l l₁ l₂ T_l1 T_l2 hl₁ hl₂ hl₁₂ hTl1 hTl2
                ⟨⟨hp₁, mem_compSide_self⟩, hp₁_2⟩ hdp
        -- Dispatch orientation of root `s(v₁, v₂)` depending on which side contains `s(u, v)`.
        rcases mem_compSide_or_swap hG hv₁₂ u with hu1 | hu2
        · have hv1 : v ∈ compSide G v₁ v₂ := mem_compSide_of_adj hu1 huv (Ne.symm hcase1)
          exact hstep_oriented v₁ v₂ Lv Rv hv₁ hv₂ hv₁₂ hLv hRv ⟨hu, hu1⟩ ⟨hv, hv1⟩ hd
        · have hv2 : v ∈ compSide G v₂ v₁ :=
            mem_compSide_of_adj hu2 huv (fun h ↦ hcase1 (Sym2.eq_swap.trans h.symm))
          have hd_sw : (FullEPT.node s(v₂, v₁) Rv Lv).edgeDepth s(u, v) = d := by
            rw [Sym2.eq_swap (a := v₂) (b := v₁),
              FullEPT.edgeDepth_swap_root _ _ Lv Rv (disjoint_edges_of_node hG hv₁₂ hLv hRv), hd]
          obtain ⟨T₁, T₂, hT₁, hT₂, hcost⟩ := hstep_oriented v₂ v₁ Rv Lv hv₂ hv₁ hv₁₂.symm
            hRv hLv ⟨hu, hu2⟩ ⟨hv, hv2⟩ hd_sw
          refine ⟨T₁, T₂, hT₁, hT₂, ?_⟩
          rw [Sym2.eq_swap (a := v₂) (b := v₁), augEptSum_swap] at hcost
          exact hcost

/-- Core comparison theorem: for any finite tree `G` with strictly positive vertex weights `w`,
every `w`-balanced EPT `T'` and every EPT `T` of `G[S]` satisfy
`T'.eptSumWeighted w ≤ augEptSum w T`. -/
theorem eptSumWeighted_le_augEptSum_on {G : SimpleGraph V} (hG : G.IsTree) {w : V → ℝ}
    (hw : ∀ x, 0 < w x) {S : Set V} {T' T : FullEPT V}
    (hT' : IsBalancedEPTOn G w S T') (hT : IsEPTOn G S T) :
    T'.eptSumWeighted w ≤ augEptSum w T := by
  induction hT' generalizing T with
  | leaf x =>
    simp only [FullEPT.eptSumWeighted_leaf]
    generalize hSx : ({x} : Set V) = Sx at hT
    cases hT with
    | leaf _ => simp
    | @node _ a b _ _ ha hb hab _ _ =>
      rw [← hSx] at ha hb
      have ha' : a = x := ha
      have hb' : b = x := hb
      exact False.elim (hab.ne (ha'.trans hb'.symm))
  | @node S u v l' r' hu hv huv hbal hl' hr' ihl ihr =>
    obtain ⟨T₁, T₂, hT₁, hT₂, hroot⟩ := root_balance_augEptSum_le hG hw hu hv huv hbal hT
    have h1 := ihl hT₁
    have h2 := ihr hT₂
    rw [FullEPT.eptSumWeighted_node, hl'.isEPTOn.weight_eq hG w, hr'.isEPTOn.weight_eq hG w,
      setWeight_inter_compSide_add hG w S huv]
    linarith

/-- For any finite tree `G` with positive vertex weights `w`, every `w`-balanced EPT `T'` and
every EPT `T` of `G` satisfy `T'.eptSumWeighted w ≤ augEptSum w T`. -/
theorem eptSumWeighted_le_augEptSum {G : SimpleGraph V} (hG : G.IsTree) {w : V → ℝ}
    (hw : ∀ x, 0 < w x) {T' T : FullEPT V} (hT' : IsBalancedEPT G w T') (hT : IsEPT G T) :
    T'.eptSumWeighted w ≤ augEptSum w T :=
  eptSumWeighted_le_augEptSum_on hG hw (isBalancedEPT_iff.mp hT') (isEPT_iff.mp hT)

/-- **Corollary 1** (`cor:weights`, `main.tex:359-364`):
For any finite tree `G` with strictly positive vertex weights `w`, every balanced EPT `T'`
produced by the balanced cut algorithm achieves at most `3 / 2` times the optimal EPT-sum. -/
theorem balancedEPT_approx_weighted {G : SimpleGraph V} (hG : G.IsTree) {w : V → ℝ}
    (hw : ∀ x, 0 < w x) {T' : FullEPT V} (hT' : IsBalancedEPT G w T') :
    T'.eptSumWeighted w ≤ (3 / 2 : ℝ) * optEptSum G w := by
  obtain ⟨Topt, hTopt, hopt_eq⟩ := exists_optimal_isEPT hG w
  calc T'.eptSumWeighted w
      ≤ augEptSum w Topt := eptSumWeighted_le_augEptSum hG hw hT' hTopt
    _ ≤ (3 / 2 : ℝ) * Topt.eptSumWeighted w := eptSum_augTree_le Topt
    _ = (3 / 2 : ℝ) * optEptSum G w := by rw [hopt_eq]

/-- **Theorem 2** (`thm:approx`, `main.tex:230-357`):
The balanced cut algorithm gives a `1.5`-approximation of EPT-sum on unweighted trees. -/
theorem balancedEPT_approx_unweighted {G : SimpleGraph V} (hG : G.IsTree) {T' : FullEPT V}
    (hT' : IsUnweightedBalancedEPT G T') :
    (T'.eptSumUnweighted : ℝ) ≤ (3 / 2 : ℝ) * optEptSumUnweighted G := by
  rw [FullEPT.eptSumUnweighted_cast, optEptSumUnweighted_eq]
  exact balancedEPT_approx_weighted hG (fun _ ↦ one_pos) (isUnweightedBalancedEPT_iff.mp hT')

/-- Exact natural-number form of Theorem 2 (`thm:approx`): for every unweighted balanced EPT `T'`
and every EPT `T` of a finite tree `G`, `2 * EPT-sum(G, T') ≤ 3 * EPT-sum(G, T)`. -/
theorem balancedEPT_approx_unweighted_nat {G : SimpleGraph V} (hG : G.IsTree) {T' T : FullEPT V}
    (hT' : IsUnweightedBalancedEPT G T') (hT : IsEPT G T) :
    2 * T'.eptSumUnweighted ≤ 3 * T.eptSumUnweighted := by
  have h1 : (T'.eptSumUnweighted : ℝ) ≤ (3 / 2 : ℝ) * (T.eptSumUnweighted : ℝ) := by
    calc (T'.eptSumUnweighted : ℝ)
        = T'.eptSumWeighted (fun _ ↦ 1) := FullEPT.eptSumUnweighted_cast T'
      _ ≤ augEptSum (fun _ ↦ 1) T :=
          eptSumWeighted_le_augEptSum hG (fun _ ↦ one_pos) (isUnweightedBalancedEPT_iff.mp hT') hT
      _ ≤ (3 / 2 : ℝ) * (T.eptSumUnweighted : ℝ) := eptSum_augTree_le_unweighted T
  have h2 : ((2 * T'.eptSumUnweighted : ℕ) : ℝ) ≤ ((3 * T.eptSumUnweighted : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

/-- Perturbation extension for nonnegative weights (allowing zero-weight vertices): for any finite
tree `G` and any nonnegative weight function `w : V → ℝ`, there exists a `w`-balanced EPT `T'`
whose EPT-sum is at most `3 / 2` times `optEptSum G w`. -/
theorem exists_balancedEPT_approx_nonneg {G : SimpleGraph V} (hG : G.IsTree) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) :
    ∃ T' : FullEPT V, IsBalancedEPT G w T' ∧ T'.eptSumWeighted w ≤ (3 / 2 : ℝ) * optEptSum G w := by
  classical
  have hmax_close : ∀ (ε : ℝ) (hε : 0 ≤ ε) (S : Set V) (e : Sym2 V),
      edgeMaxWeight G w S e ≤ edgeMaxWeight G (fun x ↦ w x + ε) S e ∧
      edgeMaxWeight G (fun x ↦ w x + ε) S e ≤ edgeMaxWeight G w S e + ε * (Fintype.card V : ℝ) := by
    intro ε hε S e
    induction e with | h a b =>
    simp only [edgeMaxWeight_mk, setWeight_add_const]
    have hca : ((S ∩ compSide G a b).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
    have hcb : ((S ∩ compSide G b a).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
    have h1 : 0 ≤ ε * ((S ∩ compSide G a b).ncard : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
    have h2 : 0 ≤ ε * ((S ∩ compSide G b a).ncard : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
    have h3 : ε * ((S ∩ compSide G a b).ncard : ℝ) ≤ ε * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left hca hε
    have h4 : ε * ((S ∩ compSide G b a).ncard : ℝ) ≤ ε * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left hcb hε
    have hL : setWeight w (S ∩ compSide G a b) ≤
        max (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) :=
      le_max_left _ _
    have hR : setWeight w (S ∩ compSide G b a) ≤
        max (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) :=
      le_max_right _ _
    constructor
    · exact max_le_max (by linarith) (by linarith)
    · rw [max_le_iff]
      exact ⟨by linarith, by linarith⟩
  let gaps : Finset ℝ :=
    ((Finset.univ : Finset (Finset V)) ×ˢ ((Finset.univ : Finset (Sym2 V)) ×ˢ
      (Finset.univ : Finset (Sym2 V)))).image
      (fun t ↦ edgeMaxWeight G w (t.1 : Set V) t.2.1 - edgeMaxWeight G w (t.1 : Set V) t.2.2)
  let posGaps : Finset ℝ := gaps.filter (fun g ↦ 0 < g)
  have hδ : ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : Set V) (e₁ e₂ : Sym2 V),
        edgeMaxWeight G w S e₂ < edgeMaxWeight G w S e₁ →
        δ ≤ edgeMaxWeight G w S e₁ - edgeMaxWeight G w S e₂ := by
    by_cases hne : posGaps.Nonempty
    · obtain ⟨m, hm, hmin⟩ := posGaps.exists_min_image id hne
      refine ⟨m, (Finset.mem_filter.mp hm).2, fun S e₁ e₂ hlt ↦ ?_⟩
      let Sfs : Finset V := S.toFinset
      have hSfs : (Sfs : Set V) = S := Set.coe_toFinset S
      have hmem : edgeMaxWeight G w S e₁ - edgeMaxWeight G w S e₂ ∈ posGaps := by
        rw [Finset.mem_filter]
        refine ⟨?_, by linarith⟩
        rw [Finset.mem_image]
        exact ⟨(Sfs, (e₁, e₂)), Finset.mem_univ _, by simp [hSfs]⟩
      exact hmin _ hmem
    · refine ⟨1, one_pos, fun S e₁ e₂ hlt ↦ ?_⟩
      exfalso
      let Sfs : Finset V := S.toFinset
      have hSfs : (Sfs : Set V) = S := Set.coe_toFinset S
      have hmem : edgeMaxWeight G w S e₁ - edgeMaxWeight G w S e₂ ∈ posGaps := by
        rw [Finset.mem_filter]
        refine ⟨?_, by linarith⟩
        rw [Finset.mem_image]
        exact ⟨(Sfs, (e₁, e₂)), Finset.mem_univ _, by simp [hSfs]⟩
      exact hne ⟨_, hmem⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ
  have hbal_of_eps : ∀ (ε : ℝ), 0 < ε → ε * (Fintype.card V : ℝ) < δ →
      ∀ {S : Set V} {T : FullEPT V},
        IsBalancedEPTOn G (fun x ↦ w x + ε) S T → IsBalancedEPTOn G w S T := by
    intro ε hε hεδ S T hT
    induction hT with
    | leaf x => exact IsBalancedEPTOn.leaf x
    | @node S a b l r ha hb hab hbal _ _ ihl ihr =>
      refine IsBalancedEPTOn.node ha hb hab ?_ ihl ihr
      rw [isBalancedEdgeOn_iff]
      refine ⟨(isBalancedEdgeOn_iff.mp hbal).1, fun e' he' ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hgap := hδ_le S s(a, b) e' hlt
      have h1 := (hmax_close ε hε.le S s(a, b)).1
      have h2 := (hmax_close ε hε.le S e').2
      have h3 := (isBalancedEdgeOn_iff.mp hbal).2 e' he'
      linarith
  obtain ⟨Topt, hTopt, hopt_eq⟩ := exists_optimal_isEPT hG w
  let Bvals : Set ℝ := {c : ℝ | ∃ T' : FullEPT V, IsBalancedEPT G w T' ∧ T'.eptSumWeighted w = c}
  have hBfin : Bvals.Finite :=
    (finite_eptSumWeighted_range hG w Set.univ).subset fun c ⟨T', hT', hEq⟩ ↦
      ⟨T', isEPT_iff.mp hT'.isEPT, hEq⟩
  have hBne : Bvals.Nonempty := by
    obtain ⟨T', hT'⟩ := exists_isBalancedEPT hG w
    exact ⟨T'.eptSumWeighted w, T', hT', rfl⟩
  have hfs_ne : hBfin.toFinset.Nonempty := by
    obtain ⟨c, hc⟩ := hBne
    exact ⟨c, hBfin.mem_toFinset.mpr hc⟩
  obtain ⟨m, hm_fs, hm_min⟩ := Finset.exists_min_image hBfin.toFinset id hfs_ne
  obtain ⟨Tbest, hTbest, hTbest_eq⟩ := hBfin.mem_toFinset.mp hm_fs
  refine ⟨Tbest, hTbest, ?_⟩
  rw [hTbest_eq]
  by_contra hgt
  push Not at hgt
  let K : ℝ := (3 / 2 : ℝ) * (Topt.eptSumUnweighted : ℝ) + (Fintype.card V : ℝ) + 1
  have hK_pos : 0 < K := by
    have h1 : (0 : ℝ) ≤ (Topt.eptSumUnweighted : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    dsimp only [K]; linarith
  let ε : ℝ :=
    min (δ / (2 * ((Fintype.card V : ℝ) + 1))) ((m - (3 / 2 : ℝ) * optEptSum G w) / (2 * K))
  have hε_pos : 0 < ε := by
    apply lt_min
    · exact div_pos hδ_pos (by positivity)
    · exact div_pos (by linarith) (by positivity)
  have hε_δ : ε * (Fintype.card V : ℝ) < δ := by
    have hle : ε ≤ δ / (2 * ((Fintype.card V : ℝ) + 1)) := min_le_left _ _
    have hden : 0 < 2 * ((Fintype.card V : ℝ) + 1) := by positivity
    have h1 : ε * (2 * ((Fintype.card V : ℝ) + 1)) ≤ δ := (le_div_iff₀ hden).mp hle
    have h2 : (Fintype.card V : ℝ) < 2 * ((Fintype.card V : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      linarith
    calc ε * (Fintype.card V : ℝ)
        < ε * (2 * ((Fintype.card V : ℝ) + 1)) := mul_lt_mul_of_pos_left h2 hε_pos
      _ ≤ δ := h1
  obtain ⟨Tε, hTε⟩ := exists_isBalancedEPT hG (fun x ↦ w x + ε)
  have hTε_w : IsBalancedEPT G w Tε :=
    isBalancedEPT_iff.mpr (hbal_of_eps ε hε_pos hε_δ (isBalancedEPT_iff.mp hTε))
  have hm_le_Tε : m ≤ Tε.eptSumWeighted w :=
    hm_min (Tε.eptSumWeighted w) (hBfin.mem_toFinset.mpr ⟨Tε, hTε_w, rfl⟩)
  have hept_eps : ∀ T : FullEPT V,
      T.eptSumWeighted (fun x ↦ w x + ε) = T.eptSumWeighted w + ε * (T.eptSumUnweighted : ℝ) := by
    intro T
    have hwt : ∀ t : FullEPT V, t.weight (fun x ↦ w x + ε) =
      t.weight w + ε * (t.leafCount : ℝ) := by
      intro t
      induction t with
      | leaf x => simp
      | node _ l r ihl ihr =>
        simp only [FullEPT.weight_node, FullEPT.leafCount_node, Nat.cast_add, ihl, ihr]
        ring
    induction T with
    | leaf x => simp
    | node _ l r ihl ihr =>
      simp only [FullEPT.eptSumWeighted_node, FullEPT.eptSumUnweighted_node, Nat.cast_add,
        hwt, ihl, ihr]
      ring
  have happrox :=
    balancedEPT_approx_weighted hG (fun x ↦ add_pos_of_nonneg_of_pos (hw x) hε_pos) hTε
  have hopt_le : optEptSum G (fun x ↦ w x + ε) ≤ Topt.eptSumWeighted (fun x ↦ w x + ε) :=
    optEptSum_le hG (fun x ↦ w x + ε) hTopt
  have hTε_le : Tε.eptSumWeighted w ≤ Tε.eptSumWeighted (fun x ↦ w x + ε) := by
    rw [hept_eps]
    have : 0 ≤ ε * (Tε.eptSumUnweighted : ℝ) := mul_nonneg hε_pos.le (Nat.cast_nonneg _)
    linarith
  have hε_K : ε * ((3 / 2 : ℝ) * (Topt.eptSumUnweighted : ℝ)) <
      m - (3 / 2 : ℝ) * optEptSum G w := by
    have hle : ε ≤ (m - (3 / 2 : ℝ) * optEptSum G w) / (2 * K) := min_le_right _ _
    have h1 : ε * (2 * K) ≤ m - (3 / 2 : ℝ) * optEptSum G w :=
      (le_div_iff₀ (by positivity)).mp hle
    have h2 : (3 / 2 : ℝ) * (Topt.eptSumUnweighted : ℝ) < 2 * K := by
      have : (0 : ℝ) ≤ (Topt.eptSumUnweighted : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      dsimp only [K]; linarith
    calc ε * ((3 / 2 : ℝ) * (Topt.eptSumUnweighted : ℝ))
        < ε * (2 * K) := mul_lt_mul_of_pos_left h2 hε_pos
      _ ≤ m - (3 / 2 : ℝ) * optEptSum G w := h1
  rw [hept_eps, hopt_eq] at hopt_le
  linarith

end RootBalancing

section NonVacuityWitness

/-- Joint non-vacuity witness on a non-degenerate 4-vertex path tree `pathGraph 4` with distinct
positive vertex weights, witnessing that `IsTree`, positive vertex weights, `IsBalancedEPT`, and
`IsUnweightedBalancedEPT` are jointly inhabited and satisfy Theorem 2 and Corollary 1. -/
theorem nonvacuity_pathGraph_four :
    let G := SimpleGraph.pathGraph 4
    let w : Fin 4 → ℝ := fun i ↦ (i.val + 1 : ℝ)
    G.IsTree ∧ (∀ v, 0 < w v) ∧
    (∃ T' : FullEPT (Fin 4), IsUnweightedBalancedEPT G T' ∧
      (T'.eptSumUnweighted : ℝ) ≤ (3 / 2 : ℝ) * optEptSumUnweighted G) ∧
    (∃ T' : FullEPT (Fin 4), IsBalancedEPT G w T' ∧
      T'.eptSumWeighted w ≤ (3 / 2 : ℝ) * optEptSum G w) := by
  intro G w
  have hG : G.IsTree := SimpleGraph.isTree_pathGraph_add_one 3
  have hw : ∀ v : Fin 4, 0 < w v := fun v ↦ by
    dsimp only [w]; positivity
  obtain ⟨Tu, hTu⟩ := exists_isBalancedEPT hG (fun _ ↦ 1)
  have hTu' : IsUnweightedBalancedEPT G Tu := isUnweightedBalancedEPT_iff.mpr hTu
  obtain ⟨Tw, hTw⟩ := exists_isBalancedEPT hG w
  exact ⟨hG, hw, ⟨Tu, hTu', balancedEPT_approx_unweighted hG hTu'⟩,
    ⟨Tw, hTw, balancedEPT_approx_weighted hG hw hTw⟩⟩

end NonVacuityWitness

end Papers.arxiv_2402_05560
