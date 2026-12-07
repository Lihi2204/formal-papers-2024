module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Sun, Yihong Zhang, Haobin Ni,
   "E-Graphs as Circuits, and Optimal Extraction via Treewidth", arXiv:2408.17042,
   https://arxiv.org/abs/2408.17042. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17042.Circuit

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Set.Finite.Basic

/-!
# Structural Circuit Simplification Rules (Proposition 4.1, Rules 2–4)

This module formalizes the structural circuit simplification rules of Proposition 4.1
(`main.tex:325-329, 342-344`) of "E-Graphs as Circuits, and Optimal Extraction via Treewidth"
(`arXiv:2408.17042`):

* Rule 2: Contract indegree-one vertex (`contractInDegreeOne`, `rule2_contractInDegreeOne_equiv`).
* Rule 3: Contract adjacent gates of the same type (`contractSameGate`,
  `rule3_contractSameGate_equiv`).
* Rule 4: Delete a shortcut edge bypassed by a same-gate path (`deleteEdge`,
  `rule4_deleteShortcut_equiv`).

## Main definitions

* `Papers.arxiv_2408_17042.WeightedCircuit.deleteEdge`: edge deletion `(V, E \ {(v, u)})`.
* `Papers.arxiv_2408_17042.WeightedCircuit.contractInDegreeOne`: Rule 2 contraction of `(v, u)`.
* `Papers.arxiv_2408_17042.WeightedCircuit.contractSameGate`: Rule 3 contraction of `(v, u)`.

## Main results

* `Papers.arxiv_2408_17042.WeightedCircuit.rule2_contractInDegreeOne_equiv`
* `Papers.arxiv_2408_17042.WeightedCircuit.rule3_contractSameGate_equiv`
* `Papers.arxiv_2408_17042.WeightedCircuit.rule4_deleteShortcut_equiv`
-/

public section

namespace Papers.arxiv_2408_17042

namespace WeightedCircuit

variable {V : Type*}

/-- The circuit obtained from `G` by deleting a single directed edge `(v, u)`. -/
def deleteEdge (G : WeightedCircuit V) (v u : V) : WeightedCircuit V where
  graph := ⟨fun x y ↦ G.graph.Adj x y ∧ ¬ (x = v ∧ y = u)⟩
  outputs := G.outputs
  gate := G.gate
  cost := G.cost

theorem deleteEdge_adj (G : WeightedCircuit V) (v u x y : V) :
    (G.deleteEdge v u).graph.Adj x y ↔ G.graph.Adj x y ∧ ¬ (x = v ∧ y = u) :=
  by rfl

theorem deleteEdge_outputs (G : WeightedCircuit V) (v u : V) :
    (G.deleteEdge v u).outputs = G.outputs := by cases G; rfl

theorem deleteEdge_gate (G : WeightedCircuit V) (v u x : V) :
    (G.deleteEdge v u).gate x = G.gate x := by cases G; rfl

theorem deleteEdge_cost (G : WeightedCircuit V) (v u x : V) :
    (G.deleteEdge v u).cost x = G.cost x := by cases G; rfl

private theorem sum_subtype_eq_sum_filter [Fintype V] (P : V → Prop) [DecidablePred P]
    (f : V → ℝ) :
    (∑ x : {v : V // P v}, f x.1) = ∑ v : V, if P v then f v else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private theorem transGen_cases_head {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h using Relation.TransGen.head_induction_on with
  | single h1 => exact Or.inl h1
  | head h1 hrest _ => exact Or.inr ⟨_, h1, hrest⟩

private theorem transGen_inducedEdge_map {V₁ V₂ : Type*} {G₁ : WeightedCircuit V₁}
    {G₂ : WeightedCircuit V₂} {α₁ : V₁ → Bool} {α₂ : V₂ → Bool}
    (f : V₁ → V₂)
    (hf : ∀ x y, G₁.inducedEdge α₁ x y → Relation.TransGen (G₂.inducedEdge α₂) (f x) (f y))
    {x y : V₁} (h : Relation.TransGen (G₁.inducedEdge α₁) x y) :
    Relation.TransGen (G₂.inducedEdge α₂) (f x) (f y) := by
  induction h with
  | single h1 => exact hf _ _ h1
  | tail _ h1 ih => exact ih.trans (hf _ _ h1)

/-! ### Rule 2: Contract indegree-one vertex (`main.tex:325`) -/

/-- The circuit obtained from `G` by contracting an edge `(v, u)` where `u` has unique in-neighbor
`v` (`v ≠ u`), merging `u` into `v` (preserving any edge `(u, v)` as a self-loop on `v` and
forwarding `u ∈ G.outputs` to `v`). -/
def contractInDegreeOne (G : WeightedCircuit V) (v u : V) : WeightedCircuit {x : V // x ≠ u} where
  graph := ⟨fun x y ↦ G.graph.Adj x.1 y.1 ∨ (x.1 = v ∧ G.graph.Adj u y.1)⟩
  outputs := {x | x.1 ∈ G.outputs ∨ (x.1 = v ∧ u ∈ G.outputs)}
  gate := fun x ↦ G.gate x.1
  cost := fun x ↦ G.cost x.1

theorem contractInDegreeOne_adj (G : WeightedCircuit V) (v u : V) (x y : {z : V // z ≠ u}) :
    (G.contractInDegreeOne v u).graph.Adj x y ↔
      G.graph.Adj x.1 y.1 ∨ (x.1 = v ∧ G.graph.Adj u y.1) :=
  by rfl

theorem contractInDegreeOne_outputs (G : WeightedCircuit V) (v u : V) (x : {z : V // z ≠ u}) :
    x ∈ (G.contractInDegreeOne v u).outputs ↔
      x.1 ∈ G.outputs ∨ (x.1 = v ∧ u ∈ G.outputs) :=
  by rfl

theorem contractInDegreeOne_gate (G : WeightedCircuit V) (v u : V) (x : {z : V // z ≠ u}) :
    (G.contractInDegreeOne v u).gate x = G.gate x.1 := by cases G; rfl

theorem contractInDegreeOne_cost (G : WeightedCircuit V) (v u : V) (x : {z : V // z ≠ u}) :
    (G.contractInDegreeOne v u).cost x = G.cost x.1 := by cases G; rfl

/-- Recover an evaluation of `G` from one of `G.contractInDegreeOne v u` by giving `u` the value
of `v`. -/
noncomputable def liftContractInDegreeOne {v u : V} (hvu : v ≠ u)
    (α' : {x : V // x ≠ u} → Bool) : V → Bool := by
  classical
  exact fun x ↦ if hx : x = u then α' ⟨v, hvu⟩ else α' ⟨x, hx⟩

/-- **Proposition 4.1, Rule 2 (`main.tex:325`)**: if `u` has unique in-neighbor `v` (`v ≠ u`),
then contracting `(v, u)` into `v` gives an exact bijection between valid (and satisfying, minimal,
acyclic, optimal) evaluations of `G` and `G.contractInDegreeOne v u`, preserving exact cost. -/
theorem rule2_contractInDegreeOne_equiv (G : WeightedCircuit V) {v u : V}
    (hvu : v ≠ u) (hadj : G.graph.Adj v u) (huniq : ∀ w, G.graph.Adj w u → w = v) :
    let G' := G.contractInDegreeOne v u
    let fwd : (V → Bool) → ({x : V // x ≠ u} → Bool) := fun α x ↦ α x.1
    let bwd : ({x : V // x ≠ u} → Bool) → (V → Bool) := liftContractInDegreeOne hvu
    (∀ α, G.IsValidEval α → bwd (fwd α) = α) ∧
    (∀ α', fwd (bwd α') = α') ∧
    (∀ α, G.IsValidEval α → G'.IsValidEval (fwd α)) ∧
    (∀ α', G'.IsValidEval α' → G.IsValidEval (bwd α')) ∧
    (∀ α, G.IsValidEval α → (G.Satisfies α ↔ G'.Satisfies (fwd α))) ∧
    (∀ α, G.IsValidEval α → (G.IsAcyclicEval α ↔ G'.IsAcyclicEval (fwd α))) ∧
    (∀ α, G.IsMinimalSatisfyingEval α ↔ G'.IsMinimalSatisfyingEval (fwd α) ∧ G.IsValidAt α u) ∧
    (∀ [Fintype V] [DecidableEq V] (α : V → Bool), G.evalCost α = G'.evalCost (fwd α)) := by
  classical
  intro G' fwd bwd
  have hu_not_in : ¬ G.IsInput u := fun h ↦ (isInput_iff G).mp h v hadj
  have hin_iff : ∀ x : {y : V // y ≠ u}, G'.IsInput x ↔ G.IsInput x.1 := by
    intro x
    simp only [isInput_iff, G', contractInDegreeOne]
    constructor
    · intro h w hwx
      by_cases hwu : w = u
      · subst hwu; exact h ⟨v, hvu⟩ (Or.inr ⟨rfl, hwx⟩)
      · exact h ⟨w, hwu⟩ (Or.inl hwx)
    · rintro h w (hwx | ⟨_, hux⟩)
      · exact h w.1 hwx
      · exact h u hux
  have hval_u_eq : ∀ {α : V → Bool}, G.IsValidAt α u → α u = α v := by
    intro α hvu'
    have hv := (isValidAt_iff G α u).mp hvu' hu_not_in
    apply Bool.eq_iff_iff.mpr
    cases hg : G.gate u with
    | and =>
      rw [hg] at hv
      rw [hv]
      exact ⟨fun hall ↦ hall v hadj, fun hαv w hwu ↦ huniq w hwu ▸ hαv⟩
    | or =>
      rw [hg] at hv
      rw [hv]
      exact ⟨fun ⟨w, hwu, hαw⟩ ↦ huniq w hwu ▸ hαw, fun hαv ↦ ⟨v, hadj, hαv⟩⟩
  have hbwd_ne : ∀ (α' : {x : V // x ≠ u} → Bool) (x : V) (hx : x ≠ u),
      bwd α' x = α' ⟨x, hx⟩ := fun α' x hx ↦ by simp [bwd, liftContractInDegreeOne, hx]
  have hbwd_u : ∀ α', bwd α' u = α' ⟨v, hvu⟩ := fun α' ↦ by
    simp [bwd, liftContractInDegreeOne]
  have hfg : ∀ α, G.IsValidEval α → bwd (fwd α) = α := by
    intro α hval
    funext x
    by_cases hx : x = u
    · subst hx; rw [hbwd_u]; exact (hval_u_eq ((isValidEval_iff G α).mp hval x)).symm
    · rw [hbwd_ne _ x hx]
  have hgf : ∀ α', fwd (bwd α') = α' := by
    intro α'; funext x; exact hbwd_ne α' x.1 x.2
  have hval_iff : ∀ {α : V → Bool}, α u = α v → (G.IsValidEval α ↔ G'.IsValidEval (fwd α)) := by
    intro α heq
    constructor
    · intro hval
      rw [isValidEval_iff]
      intro x
      rw [isValidAt_iff]
      intro hx'
      have hx : ¬ G.IsInput x.1 := fun h ↦ hx' ((hin_iff x).mpr h)
      have hv := (isValidAt_iff G α x.1).mp ((isValidEval_iff G α).mp hval x.1) hx
      simp only [G', contractInDegreeOne, fwd] at hv ⊢
      cases hg : G.gate x.1 with
      | and =>
        rw [hg] at hv
        rw [hv]
        constructor
        · rintro hall w (hwx | ⟨rfl, hux⟩)
          · exact hall w.1 hwx
          · rw [← heq]; exact hall u hux
        · intro hall w hwx
          by_cases hwu : w = u
          · subst hwu; rw [heq]; exact hall ⟨v, hvu⟩ (Or.inr ⟨rfl, hwx⟩)
          · exact hall ⟨w, hwu⟩ (Or.inl hwx)
      | or =>
        rw [hg] at hv
        rw [hv]
        constructor
        · rintro ⟨w, hwx, hαw⟩
          by_cases hwu : w = u
          · subst hwu; exact ⟨⟨v, hvu⟩, Or.inr ⟨rfl, hwx⟩, heq ▸ hαw⟩
          · exact ⟨⟨w, hwu⟩, Or.inl hwx, hαw⟩
        · rintro ⟨w, hwx | ⟨rfl, hux⟩, hαw⟩
          · exact ⟨w.1, hwx, hαw⟩
          · exact ⟨u, hux, heq.symm ▸ hαw⟩
    · intro hval'
      rw [isValidEval_iff]
      intro x
      rw [isValidAt_iff]
      intro hx
      by_cases hxu : x = u
      · subst hxu
        cases hg : G.gate x with
        | and =>
          rw [heq]
          exact ⟨fun hαv w hwu ↦ huniq w hwu ▸ hαv, fun hall ↦ hall v hadj⟩
        | or =>
          rw [heq]
          exact ⟨fun hαv ↦ ⟨v, hadj, hαv⟩, fun ⟨w, hwu, hαw⟩ ↦ huniq w hwu ▸ hαw⟩
      · have hx' : ¬ G'.IsInput ⟨x, hxu⟩ := fun h ↦ hx ((hin_iff ⟨x, hxu⟩).mp h)
        have hv := (isValidAt_iff G' (fwd α) ⟨x, hxu⟩).mp
          ((isValidEval_iff G' (fwd α)).mp hval' ⟨x, hxu⟩) hx'
        simp only [G', contractInDegreeOne, fwd] at hv
        cases hg : G.gate x with
        | and =>
          rw [hg] at hv
          rw [hv]
          constructor
          · intro hall w hwx
            by_cases hwu : w = u
            · subst hwu; rw [heq]; exact hall ⟨v, hvu⟩ (Or.inr ⟨rfl, hwx⟩)
            · exact hall ⟨w, hwu⟩ (Or.inl hwx)
          · rintro hall w (hwx | ⟨rfl, hux⟩)
            · exact hall w.1 hwx
            · rw [← heq]; exact hall u hux
        | or =>
          rw [hg] at hv
          rw [hv]
          constructor
          · rintro ⟨w, hwx | ⟨rfl, hux⟩, hαw⟩
            · exact ⟨w.1, hwx, hαw⟩
            · exact ⟨u, hux, heq.symm ▸ hαw⟩
          · rintro ⟨w, hwx, hαw⟩
            by_cases hwu : w = u
            · subst hwu; exact ⟨⟨v, hvu⟩, Or.inr ⟨rfl, hwx⟩, heq ▸ hαw⟩
            · exact ⟨⟨w, hwu⟩, Or.inl hwx, hαw⟩
  have hsat_iff : ∀ {α : V → Bool}, α u = α v → (G.Satisfies α ↔ G'.Satisfies (fwd α)) := by
    intro α heq
    simp only [satisfies_iff, G', contractInDegreeOne, fwd]
    constructor
    · rintro h x (hx | ⟨rfl, huo⟩)
      · exact h x.1 hx
      · rw [← heq]; exact h u huo
    · intro h x hx
      by_cases hxu : x = u
      · subst hxu; rw [heq]; exact h ⟨v, hvu⟩ (Or.inr ⟨rfl, hx⟩)
      · exact h ⟨x, hxu⟩ (Or.inl hx)
  have hacyc_iff : ∀ {α : V → Bool}, α u = α v →
      (G.IsAcyclicEval α ↔ G'.IsAcyclicEval (fwd α)) := by
    intro α heq
    rw [isAcyclicEval_iff, isAcyclicEval_iff]
    constructor
    · intro hacyc x hx
      have hmap : ∀ a b : {y : V // y ≠ u}, G'.inducedEdge (fwd α) a b →
          Relation.TransGen (G.inducedEdge α) a.1 b.1 := by
        intro a b hab'
        rcases (inducedEdge_iff G' (fwd α)).mp hab' with ⟨hαa, hαb, hab | ⟨rfl, hub⟩⟩
        · exact Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨hαa, hαb, hab⟩)
        · exact Relation.TransGen.head
            ((inducedEdge_iff G α).mpr ⟨hαa, heq.symm ▸ hαa, hadj⟩)
            (Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨heq.symm ▸ hαa, hαb, hub⟩))
      exact hacyc x.1 (transGen_inducedEdge_map Subtype.val hmap hx)
    · intro hacyc' x hx
      let proj : V → {y : V // y ≠ u} := fun z ↦ if hz : z = u then ⟨v, hvu⟩ else ⟨z, hz⟩
      have hproj_ne : ∀ {z} (hz : z ≠ u), proj z = ⟨z, hz⟩ := fun hz ↦ by simp [proj, hz]
      have hproj_u : proj u = ⟨v, hvu⟩ := by simp [proj]
      have hstep : ∀ {a b}, G.inducedEdge α a b →
          (a = v ∧ b = u) ∨ G'.inducedEdge (fwd α) (proj a) (proj b) := by
        intro a b hab'
        rcases (inducedEdge_iff G α).mp hab' with ⟨hαa, hαb, hab⟩
        by_cases hbu : b = u
        · subst hbu; exact Or.inl ⟨huniq a hab, rfl⟩
        · right
          rw [hproj_ne hbu]
          by_cases hau : a = u
          · subst hau
            rw [hproj_u]
            exact (inducedEdge_iff G' (fwd α)).mpr
              ⟨show α v = true from heq ▸ hαa, hαb, Or.inr ⟨rfl, hab⟩⟩
          · rw [hproj_ne hau]
            exact (inducedEdge_iff G' (fwd α)).mpr ⟨hαa, hαb, Or.inl hab⟩
      have hwalk : ∀ {a b}, Relation.TransGen (G.inducedEdge α) a b →
          (a = v ∧ b = u) ∨ Relation.TransGen (G'.inducedEdge (fwd α)) (proj a) (proj b) := by
        intro a b h
        induction h with
        | single h1 =>
          rcases hstep h1 with hvu' | he'
          · exact Or.inl hvu'
          · exact Or.inr (Relation.TransGen.single he')
        | @tail c d hprev h1 ih =>
          rcases ih with ⟨rfl, rfl⟩ | htr
          · rcases hstep h1 with ⟨huv, _⟩ | he'
            · exact absurd huv.symm hvu
            · rw [hproj_u] at he'
              rw [hproj_ne hvu]
              exact Or.inr (Relation.TransGen.single he')
          · rcases hstep h1 with ⟨rfl, rfl⟩ | he'
            · rw [hproj_u, ← hproj_ne hvu]
              exact Or.inr htr
            · exact Or.inr (htr.tail he')
      rcases hwalk hx with ⟨rfl, heq'⟩ | htr
      · exact hvu heq'
      · exact hacyc' (proj x) htr
  refine ⟨hfg, hgf, fun α hval ↦ (hval_iff (hval_u_eq ((isValidEval_iff G α).mp hval u))).mp hval,
    fun α' hval' ↦ (hval_iff (hbwd_u α' ▸ (hbwd_ne α' v hvu).symm)).mpr (by rwa [hgf]),
    fun α hval ↦ hsat_iff (hval_u_eq ((isValidEval_iff G α).mp hval u)),
    fun α hval ↦ hacyc_iff (hval_u_eq ((isValidEval_iff G α).mp hval u)), ?_, ?_⟩
  · intro α
    constructor
    · intro hmin
      have hu_val : G.IsValidAt α u := (isValidEval_iff G α).mp hmin.satisfying.valid u
      have heq := hval_u_eq hu_val
      refine ⟨(isMinimalSatisfyingEval_iff G' (fwd α)).mpr
        ⟨(isSatisfyingEval_iff G' (fwd α)).mpr
          ⟨(hval_iff heq).mp hmin.satisfying.valid, (hsat_iff heq).mp hmin.satisfying.satisfies⟩,
        fun A' hA' hsat' ↦ ?_⟩, hu_val⟩
      let A : Set V := {x | (hx : x ≠ u) → ⟨x, hx⟩ ∈ A'} ∩
        {x | x = u → ⟨v, hvu⟩ ∈ A'}
      have hres_eq : bwd (evalRestrict (fwd α) A') = evalRestrict α A := by
        funext x
        by_cases hx : x = u
        · subst hx
          rw [hbwd_u]
          apply Bool.eq_iff_iff.mpr
          simp only [evalRestrict_eq_true_iff, fwd, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hvA, hαv⟩
            exact ⟨⟨fun h ↦ absurd rfl h, fun _ ↦ hvA⟩, heq.symm ▸ hαv⟩
          · rintro ⟨⟨_, hvA⟩, hαu⟩
            exact ⟨hvA trivial, heq ▸ hαu⟩
        · rw [hbwd_ne _ x hx]
          apply Bool.eq_iff_iff.mpr
          simp only [evalRestrict_eq_true_iff, fwd, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hxA, hαx⟩
            exact ⟨⟨fun _ ↦ hxA, fun h ↦ absurd h hx⟩, hαx⟩
          · rintro ⟨⟨hxA, _⟩, hαx⟩
            exact ⟨hxA hx, hαx⟩
      have hAsub : A ⊂ trueSet α := by
        refine ⟨fun x hxA ↦ ?_, fun hsub ↦ hA'.2 fun y hy ↦ ?_⟩
        · by_cases hxu : x = u
          · subst hxu
            have hvA := hxA.2 rfl
            have hvT : fwd α ⟨v, hvu⟩ = true := mem_trueSet_iff.mp (hA'.subset hvA)
            exact mem_trueSet_iff.mpr (heq.symm ▸ hvT)
          · have hxT : fwd α ⟨x, hxu⟩ = true := mem_trueSet_iff.mp (hA'.subset (hxA.1 hxu))
            exact mem_trueSet_iff.mpr hxT
        · have hyT : fwd α y = true := mem_trueSet_iff.mp hy
          have hyA := hsub (mem_trueSet_iff.mpr hyT)
          exact hyA.1 y.2
      have hβval : G.IsValidEval (evalRestrict α A) := by
        rw [← hres_eq]
        exact (hval_iff (hbwd_u _ ▸ (hbwd_ne _ v hvu).symm)).mpr (by rw [hgf]; exact hsat'.valid)
      have hβsat : G.Satisfies (evalRestrict α A) := by
        rw [← hres_eq]
        exact (hsat_iff (hbwd_u _ ▸ (hbwd_ne _ v hvu).symm)).mpr
          (by rw [hgf]; exact hsat'.satisfies)
      exact hmin.minimal hAsub ((isSatisfyingEval_iff G _).mpr ⟨hβval, hβsat⟩)
    · rintro ⟨hmin', hvu_valid⟩
      have heq := hval_u_eq hvu_valid
      refine (isMinimalSatisfyingEval_iff G α).mpr
        ⟨(isSatisfyingEval_iff G α).mpr
          ⟨(hval_iff heq).mpr hmin'.satisfying.valid,
           (hsat_iff heq).mpr hmin'.satisfying.satisfies⟩, fun A hA hAsat ↦ ?_⟩
      let A' : Set {x : V // x ≠ u} := {x | x.1 ∈ A}
      have hβeq : evalRestrict α A u = evalRestrict α A v :=
        hval_u_eq ((isValidEval_iff G _).mp hAsat.valid u)
      have hA'sub : A' ⊂ trueSet (fwd α) := by
        refine ⟨fun x hx ↦ ?_, fun hsub ↦ hA.2 fun x hx ↦ ?_⟩
        · have hxT : α x.1 = true := mem_trueSet_iff.mp (hA.subset hx)
          exact mem_trueSet_iff.mpr hxT
        · by_cases hxu : x = u
          · subst hxu
            have hvTrue : α v = true := heq ▸ (mem_trueSet_iff.mp hx)
            have hvT : ⟨v, hvu⟩ ∈ trueSet (fwd α) := mem_trueSet_iff.mpr hvTrue
            have hvA : v ∈ A := hsub hvT
            have hβv : evalRestrict α A v = true := evalRestrict_eq_true_iff.mpr ⟨hvA, hvTrue⟩
            exact (evalRestrict_eq_true_iff.mp (hβeq.trans hβv)).1
          · have hxT : α x = true := mem_trueSet_iff.mp hx
            exact hsub (show ⟨x, hxu⟩ ∈ trueSet (fwd α) from mem_trueSet_iff.mpr hxT)
      have hres_fwd : fwd (evalRestrict α A) = evalRestrict (fwd α) A' := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp [fwd, evalRestrict_eq_true_iff, A']
      exact hmin'.minimal hA'sub ((isSatisfyingEval_iff G' _).mpr
        ⟨hres_fwd ▸ (hval_iff hβeq).mp hAsat.valid,
         hres_fwd ▸ (hsat_iff hβeq).mp hAsat.satisfies⟩)
  · intro _ _ α
    rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
      ((sum_subtype_eq_sum_filter (fun y : V ↦ y ≠ u)
        (fun y ↦ if G.IsInput y ∧ α y = true then G.cost y else 0)).symm.trans
        (Finset.sum_congr rfl fun x _ ↦ ?_))
    · by_cases hx : x = u
      · subst hx; simp [hu_not_in]
      · simp [hx]
    · rw [hin_iff x]; rfl

/-! ### Rule 3: Contract same gate (`main.tex:327`) -/

/-- The circuit obtained from `G` by contracting an edge `(v, u)` where `v` has sole out-neighbor
`u` (`v ≠ u`), `v ∉ G.outputs`, `¬ G.IsInput v`, and `G.gate v = G.gate u`, merging `v` into `u`
(preserving any edge `(u, v)` as a self-loop on `u`). -/
def contractSameGate (G : WeightedCircuit V) (v u : V) : WeightedCircuit {x : V // x ≠ v} where
  graph := ⟨fun x y ↦ G.graph.Adj x.1 y.1 ∨ (y.1 = u ∧ G.graph.Adj x.1 v)⟩
  outputs := {x | x.1 ∈ G.outputs}
  gate := fun x ↦ G.gate x.1
  cost := fun x ↦ G.cost x.1

theorem contractSameGate_adj (G : WeightedCircuit V) (v u : V) (x y : {z : V // z ≠ v}) :
    (G.contractSameGate v u).graph.Adj x y ↔
      G.graph.Adj x.1 y.1 ∨ (y.1 = u ∧ G.graph.Adj x.1 v) :=
  by rfl

theorem contractSameGate_outputs (G : WeightedCircuit V) (v u : V) (x : {z : V // z ≠ v}) :
    x ∈ (G.contractSameGate v u).outputs ↔ x.1 ∈ G.outputs :=
  by rfl

theorem contractSameGate_gate (G : WeightedCircuit V) (v u : V) (x : {z : V // z ≠ v}) :
    (G.contractSameGate v u).gate x = G.gate x.1 := by cases G; rfl

theorem contractSameGate_cost (G : WeightedCircuit V) (v u : V) (x : {z : V // z ≠ v}) :
    (G.contractSameGate v u).cost x = G.cost x.1 := by cases G; rfl

/-- Recover an evaluation of `G` from one of `G.contractSameGate v u` by evaluating `v`'s gate
from its in-neighbors (all distinct from `v`). -/
noncomputable def liftContractSameGate (G : WeightedCircuit V) (v : V)
    (α' : {x : V // x ≠ v} → Bool) : V → Bool := by
  classical
  exact fun x ↦
    if hx : x = v then
      match G.gate v with
      | .and => decide (∀ w : {y : V // y ≠ v}, G.graph.Adj w.1 v → α' w = true)
      | .or => decide (∃ w : {y : V // y ≠ v}, G.graph.Adj w.1 v ∧ α' w = true)
    else α' ⟨x, hx⟩

/-- **Proposition 4.1, Rule 3 (`main.tex:327`)**: if `v ≠ u`, `v ∉ G.outputs`, `¬ G.IsInput v`,
`v` has sole out-neighbor `u`, and `G.gate v = G.gate u`, then contracting `(v, u)` into `u` gives
an exact cost- and acyclicity-preserving bijection on valid, satisfying, and minimal evaluations. -/
theorem rule3_contractSameGate_equiv (G : WeightedCircuit V) {v u : V}
    (hvu : v ≠ u) (hv_out : v ∉ G.outputs) (hv_not_in : ¬ G.IsInput v)
    (hadj : G.graph.Adj v u) (hsole : ∀ w, G.graph.Adj v w → w = u)
    (hgate : G.gate v = G.gate u) :
    let G' := G.contractSameGate v u
    let fwd : (V → Bool) → ({x : V // x ≠ v} → Bool) := fun α x ↦ α x.1
    let bwd : ({x : V // x ≠ v} → Bool) → (V → Bool) := G.liftContractSameGate v
    (∀ α, G.IsValidEval α → bwd (fwd α) = α) ∧
    (∀ α', fwd (bwd α') = α') ∧
    (∀ α, G.IsValidEval α → G'.IsValidEval (fwd α)) ∧
    (∀ α', G'.IsValidEval α' → G.IsValidEval (bwd α')) ∧
    (∀ α, G.Satisfies α ↔ G'.Satisfies (fwd α)) ∧
    (∀ α, G.IsValidEval α → (G.IsAcyclicEval α ↔ G'.IsAcyclicEval (fwd α))) ∧
    (∀ α, G.IsMinimalSatisfyingEval α ↔ G'.IsMinimalSatisfyingEval (fwd α) ∧ G.IsValidAt α v) ∧
    (∀ [Fintype V] [DecidableEq V] (α : V → Bool), G.evalCost α = G'.evalCost (fwd α)) := by
  classical
  intro G' fwd bwd
  have hno_loop : ¬ G.graph.Adj v v := fun h ↦ hvu (hsole v h)
  have hu_not_in : ¬ G.IsInput u := fun h ↦ (isInput_iff G).mp h v hadj
  have hin_iff : ∀ x : {y : V // y ≠ v}, G'.IsInput x ↔ G.IsInput x.1 := by
    intro x
    simp only [isInput_iff, G', contractSameGate]
    constructor
    · intro h w hwx
      by_cases hwv : w = v
      · rw [hwv] at hwx
        have hxu : x.1 = u := hsole x.1 hwx
        obtain ⟨z, hzv⟩ := (G.not_isInput_iff).mp hv_not_in
        have hzv_ne : z ≠ v := fun heq ↦ hno_loop (heq ▸ hzv)
        exact h ⟨z, hzv_ne⟩ (Or.inr ⟨hxu, hzv⟩)
      · exact h ⟨w, hwv⟩ (Or.inl hwx)
    · rintro h w (hwx | ⟨hx, hwv⟩)
      · exact h w.1 hwx
      · exact hu_not_in (hx ▸ (isInput_iff G).mpr h)
  have hbwd_ne : ∀ (α' : {x : V // x ≠ v} → Bool) (x : V) (hx : x ≠ v),
      bwd α' x = α' ⟨x, hx⟩ := fun α' x hx ↦ by simp [bwd, liftContractSameGate, hx]
  have hgf : ∀ α', fwd (bwd α') = α' := by
    intro α'; funext x; exact hbwd_ne α' x.1 x.2
  have hbwd_valid_v : ∀ α', G.IsValidAt (bwd α') v := by
    intro α'
    rw [isValidAt_iff]
    intro _
    have hbv : bwd α' v =
        match G.gate v with
        | .and => decide (∀ w : {y : V // y ≠ v}, G.graph.Adj w.1 v → α' w = true)
        | .or => decide (∃ w : {y : V // y ≠ v}, G.graph.Adj w.1 v ∧ α' w = true) := by
      simp [bwd, liftContractSameGate]
    rw [hbv]
    cases hg : G.gate v with
    | and =>
      simp only [decide_eq_true_eq]
      exact ⟨fun hall w hwv ↦ by
          have hne : w ≠ v := fun heq ↦ hno_loop (heq ▸ hwv)
          rw [hbwd_ne α' w hne]; exact hall ⟨w, hne⟩ hwv,
        fun hall w hwv ↦ by rw [← hbwd_ne α' w.1 w.2]; exact hall w.1 hwv⟩
    | or =>
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨w, hwv, hw⟩ ↦ ⟨w.1, hwv, by rw [hbwd_ne α' w.1 w.2]; exact hw⟩,
        fun ⟨w, hwv, hw⟩ ↦ by
          have hne : w ≠ v := fun heq ↦ hno_loop (heq ▸ hwv)
          exact ⟨⟨w, hne⟩, hwv, by rwa [← hbwd_ne α' w hne]⟩⟩
  have hfg : ∀ α, G.IsValidEval α → bwd (fwd α) = α := by
    intro α hval
    funext x
    by_cases hxv : x = v
    · subst hxv
      have hv1 := (isValidAt_iff G (bwd (fwd α)) x).mp (hbwd_valid_v (fwd α)) hv_not_in
      have hv2 := (isValidAt_iff G α x).mp ((isValidEval_iff G α).mp hval x) hv_not_in
      apply Bool.eq_iff_iff.mpr
      rw [hv1, hv2]
      cases G.gate x with
      | and =>
        exact ⟨fun hall w hwx ↦ by
            have hne : w ≠ x := fun heq ↦ hno_loop (heq ▸ hwx)
            simpa [hbwd_ne (fwd α) w hne, fwd] using hall w hwx,
          fun hall w hwx ↦ by
            have hne : w ≠ x := fun heq ↦ hno_loop (heq ▸ hwx)
            simpa [hbwd_ne (fwd α) w hne, fwd] using hall w hwx⟩
      | or =>
        exact ⟨fun ⟨w, hwx, hw⟩ ↦ by
            have hne : w ≠ x := fun heq ↦ hno_loop (heq ▸ hwx)
            exact ⟨w, hwx, by simpa [hbwd_ne (fwd α) w hne, fwd] using hw⟩,
          fun ⟨w, hwx, hw⟩ ↦ by
            have hne : w ≠ x := fun heq ↦ hno_loop (heq ▸ hwx)
            exact ⟨w, hwx, by simpa [hbwd_ne (fwd α) w hne, fwd] using hw⟩⟩
    · rw [hbwd_ne _ x hxv]
  have hval_iff : ∀ {α : V → Bool}, G.IsValidAt α v →
      (G.IsValidEval α ↔ G'.IsValidEval (fwd α)) := by
    intro α hvv
    have hvv' := (isValidAt_iff G α v).mp hvv hv_not_in
    constructor
    · intro hval
      rw [isValidEval_iff]
      intro x
      rw [isValidAt_iff]
      intro hx'
      have hx : ¬ G.IsInput x.1 := fun h ↦ hx' ((hin_iff x).mpr h)
      have hv := (isValidAt_iff G α x.1).mp ((isValidEval_iff G α).mp hval x.1) hx
      simp only [G', contractSameGate, fwd] at hv ⊢
      by_cases hxu : x.1 = u
      · subst hxu
        cases hg : G.gate x.1 with
        | and =>
          rw [hg] at hv
          rw [hgate, hg] at hvv'
          rw [hv]
          constructor
          · rintro hall w (hwx | ⟨_, hwv⟩)
            · exact hall w.1 hwx
            · exact (hvv'.mp (hall v hadj)) w.1 hwv
          · intro hall w hwx
            by_cases hwv : w = v
            · subst hwv
              exact hvv'.mpr fun z hzv ↦ by
                have hne : z ≠ w := fun heq ↦ hno_loop (heq ▸ hzv)
                exact hall ⟨z, hne⟩ (Or.inr ⟨rfl, hzv⟩)
            · exact hall ⟨w, hwv⟩ (Or.inl hwx)
        | or =>
          rw [hg] at hv
          rw [hgate, hg] at hvv'
          rw [hv]
          constructor
          · rintro ⟨w, hwx, hαw⟩
            by_cases hwv : w = v
            · subst hwv
              obtain ⟨z, hzv, hαz⟩ := hvv'.mp hαw
              have hne : z ≠ w := fun heq ↦ hno_loop (heq ▸ hzv)
              exact ⟨⟨z, hne⟩, Or.inr ⟨rfl, hzv⟩, hαz⟩
            · exact ⟨⟨w, hwv⟩, Or.inl hwx, hαw⟩
          · rintro ⟨w, hwx | ⟨_, hwv⟩, hαw⟩
            · exact ⟨w.1, hwx, hαw⟩
            · exact ⟨v, hadj, hvv'.mpr ⟨w.1, hwv, hαw⟩⟩
      · cases hg : G.gate x.1 with
        | and =>
          rw [hg] at hv
          rw [hv]
          constructor
          · rintro hall w (hwx | ⟨h, _⟩)
            · exact hall w.1 hwx
            · exact absurd h hxu
          · intro hall w hwx
            have hwv : w ≠ v := fun heq ↦ hxu (hsole x.1 (heq ▸ hwx))
            exact hall ⟨w, hwv⟩ (Or.inl hwx)
        | or =>
          rw [hg] at hv
          rw [hv]
          constructor
          · rintro ⟨w, hwx, hαw⟩
            have hwv : w ≠ v := fun heq ↦ hxu (hsole x.1 (heq ▸ hwx))
            exact ⟨⟨w, hwv⟩, Or.inl hwx, hαw⟩
          · rintro ⟨w, hwx | ⟨h, _⟩, hαw⟩
            · exact ⟨w.1, hwx, hαw⟩
            · exact absurd h hxu
    · intro hval'
      rw [isValidEval_iff]
      intro x
      by_cases hxv : x = v
      · subst hxv; exact hvv
      · rw [isValidAt_iff]
        intro hx
        have hx' : ¬ G'.IsInput ⟨x, hxv⟩ := fun h ↦ hx ((hin_iff ⟨x, hxv⟩).mp h)
        have hv := (isValidAt_iff G' (fwd α) ⟨x, hxv⟩).mp
          ((isValidEval_iff G' (fwd α)).mp hval' ⟨x, hxv⟩) hx'
        simp only [G', contractSameGate, fwd] at hv
        by_cases hxu : x = u
        · subst hxu
          cases hg : G.gate x with
          | and =>
            rw [hg] at hv
            rw [hgate, hg] at hvv'
            rw [hv]
            constructor
            · intro hall w hwx
              by_cases hwv : w = v
              · subst hwv
                exact hvv'.mpr fun z hzv ↦ by
                  have hne : z ≠ w := fun heq ↦ hno_loop (heq ▸ hzv)
                  exact hall ⟨z, hne⟩ (Or.inr ⟨rfl, hzv⟩)
              · exact hall ⟨w, hwv⟩ (Or.inl hwx)
            · rintro hall w (hwx | ⟨_, hwv⟩)
              · exact hall w.1 hwx
              · exact (hvv'.mp (hall v hadj)) w.1 hwv
          | or =>
            rw [hg] at hv
            rw [hgate, hg] at hvv'
            rw [hv]
            constructor
            · rintro ⟨w, hwx | ⟨_, hwv⟩, hαw⟩
              · exact ⟨w.1, hwx, hαw⟩
              · exact ⟨v, hadj, hvv'.mpr ⟨w.1, hwv, hαw⟩⟩
            · rintro ⟨w, hwx, hαw⟩
              by_cases hwv : w = v
              · subst hwv
                obtain ⟨z, hzv, hαz⟩ := hvv'.mp hαw
                have hne : z ≠ w := fun heq ↦ hno_loop (heq ▸ hzv)
                exact ⟨⟨z, hne⟩, Or.inr ⟨rfl, hzv⟩, hαz⟩
              · exact ⟨⟨w, hwv⟩, Or.inl hwx, hαw⟩
        · cases hg : G.gate x with
          | and =>
            rw [hg] at hv
            rw [hv]
            constructor
            · intro hall w hwx
              have hwv : w ≠ v := fun heq ↦ hxu (hsole x (heq ▸ hwx))
              exact hall ⟨w, hwv⟩ (Or.inl hwx)
            · rintro hall w (hwx | ⟨h, _⟩)
              · exact hall w.1 hwx
              · exact absurd h hxu
          | or =>
            rw [hg] at hv
            rw [hv]
            constructor
            · rintro ⟨w, hwx | ⟨h, _⟩, hαw⟩
              · exact ⟨w.1, hwx, hαw⟩
              · exact absurd h hxu
            · rintro ⟨w, hwx, hαw⟩
              have hwv : w ≠ v := fun heq ↦ hxu (hsole x (heq ▸ hwx))
              exact ⟨⟨w, hwv⟩, Or.inl hwx, hαw⟩
  have hsat_iff : ∀ α, G.Satisfies α ↔ G'.Satisfies (fwd α) := by
    intro α
    simp only [satisfies_iff, G', contractSameGate, fwd]
    exact ⟨fun h x hx ↦ h x.1 hx, fun h x hx ↦ h ⟨x, fun heq ↦ hv_out (heq ▸ hx)⟩ hx⟩
  refine ⟨hfg, hgf, fun α hval ↦ (hval_iff ((isValidEval_iff G α).mp hval v)).mp hval,
    fun α' hval' ↦ (hval_iff (hbwd_valid_v α')).mpr (by rwa [hgf]), hsat_iff, ?_, ?_, ?_⟩
  · intro α hval
    rw [isAcyclicEval_iff, isAcyclicEval_iff]
    constructor
    · intro hacyc x hx
      have hmap : ∀ a b : {y : V // y ≠ v}, G'.inducedEdge (fwd α) a b →
          Relation.TransGen (G.inducedEdge α) a.1 b.1 := by
        intro a b hab'
        rcases (inducedEdge_iff G' (fwd α)).mp hab' with ⟨hαa, hαb, hab | ⟨hbu, hav⟩⟩
        · exact Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨hαa, hαb, hab⟩)
        · have hαv : α v = true := by
            cases hg : G.gate u with
            | and => exact (hval.and_iff hu_not_in hg).mp (hbu ▸ hαb) v hadj
            | or => exact (hval.or_iff hv_not_in (hgate.trans hg)).mpr ⟨a.1, hav, hαa⟩
          exact Relation.TransGen.head
            ((inducedEdge_iff G α).mpr ⟨hαa, hαv, hav⟩)
            (Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨hαv, hαb, hbu ▸ hadj⟩))
      exact hacyc x.1 (transGen_inducedEdge_map Subtype.val hmap hx)
    · intro hacyc' x hx
      let proj : V → {y : V // y ≠ v} := fun z ↦ if hz : z = v then ⟨u, hvu.symm⟩ else ⟨z, hz⟩
      have hproj_ne : ∀ {z} (hz : z ≠ v), proj z = ⟨z, hz⟩ := fun hz ↦ by simp [proj, hz]
      have hproj_v : proj v = ⟨u, hvu.symm⟩ := by simp [proj]
      have hwalk : ∀ {a b}, Relation.TransGen (G.inducedEdge α) a b →
          (a = v ∧ b = u) ∨
          (∃ z : {y : V // y ≠ v}, b = v ∧ G.inducedEdge α z.1 v ∧
            (proj a = z ∨ Relation.TransGen (G'.inducedEdge (fwd α)) (proj a) z)) ∨
          (b ≠ v ∧ Relation.TransGen (G'.inducedEdge (fwd α)) (proj a) (proj b)) := by
        intro a b h
        induction h with
        | @single b' h1 =>
          have h1' := (inducedEdge_iff G α).mp h1
          by_cases hav : a = v
          · exact Or.inl ⟨hav, hsole b' (hav ▸ h1'.2.2)⟩
          · by_cases hbv : b' = v
            · exact Or.inr (Or.inl ⟨⟨a, hav⟩, hbv, hbv ▸ h1, Or.inl (hproj_ne hav)⟩)
            · exact Or.inr (Or.inr ⟨hbv, Relation.TransGen.single
                (by
                  rw [hproj_ne hav, hproj_ne hbv]
                  exact (inducedEdge_iff G' (fwd α)).mpr ⟨h1'.1, h1'.2.1, Or.inl h1'.2.2⟩)⟩)
        | @tail c d hprev h1 ih =>
          have h1' := (inducedEdge_iff G α).mp h1
          rcases ih with ⟨hav, hcu⟩ | ⟨z, hcv, hz, htr⟩ | ⟨hc, htr⟩
          · by_cases hdv : d = v
            · exact Or.inr (Or.inl ⟨⟨u, hvu.symm⟩, hdv, hcu ▸ hdv ▸ h1,
                Or.inl (hav ▸ hproj_v)⟩)
            · exact Or.inr (Or.inr ⟨hdv, Relation.TransGen.single
                (by
                  rw [hav, hproj_v, hproj_ne hdv]
                  exact (inducedEdge_iff G' (fwd α)).mpr
                    ⟨hcu ▸ h1'.1, h1'.2.1, Or.inl (hcu ▸ h1'.2.2)⟩)⟩)
          · have hdu : d = u := hsole d (hcv ▸ h1'.2.2)
            have hz' := (inducedEdge_iff G α).mp hz
            have he' : G'.inducedEdge (fwd α) z ⟨u, hvu.symm⟩ :=
              (inducedEdge_iff G' (fwd α)).mpr ⟨hz'.1, hdu ▸ h1'.2.1, Or.inr ⟨rfl, hz'.2.2⟩⟩
            refine Or.inr (Or.inr ⟨hdu ▸ hvu.symm, ?_⟩)
            rw [hdu, hproj_ne hvu.symm]
            rcases htr with rfl | htr'
            · exact Relation.TransGen.single he'
            · exact htr'.tail he'
          · by_cases hdv : d = v
            · exact Or.inr (Or.inl ⟨⟨c, hc⟩, hdv, hdv ▸ h1, Or.inr (hproj_ne hc ▸ htr)⟩)
            · exact Or.inr (Or.inr ⟨hdv, htr.tail
                (by
                  rw [hproj_ne hc, hproj_ne hdv]
                  exact (inducedEdge_iff G' (fwd α)).mpr ⟨h1'.1, h1'.2.1, Or.inl h1'.2.2⟩)⟩)
      rcases hwalk hx with ⟨hxv, hxu⟩ | ⟨z, hxv, hz, htr⟩ | ⟨_, htr⟩
      · exact hvu (hxv.symm.trans hxu)
      · have hαu : α u = true := by
          rcases transGen_cases_head hx with h0 | ⟨b, h0, _⟩
          · exact absurd ((inducedEdge_iff G α).mp (hxv ▸ h0)).2.2 hno_loop
          · have h0' := (inducedEdge_iff G α).mp h0
            exact (hsole b (hxv ▸ h0'.2.2)) ▸ h0'.2.1
        have hz' := (inducedEdge_iff G α).mp hz
        have he' : G'.inducedEdge (fwd α) z ⟨u, hvu.symm⟩ :=
          (inducedEdge_iff G' (fwd α)).mpr ⟨hz'.1, hαu, Or.inr ⟨rfl, hz'.2.2⟩⟩
        rw [hxv, hproj_v] at htr
        rcases htr with rfl | htr'
        · exact hacyc' ⟨u, hvu.symm⟩ (Relation.TransGen.single he')
        · exact hacyc' ⟨u, hvu.symm⟩ (htr'.tail he')
      · exact hacyc' (proj x) htr
  · intro α
    constructor
    · intro hmin
      have hv_val : G.IsValidAt α v := (isValidEval_iff G α).mp hmin.satisfying.valid v
      refine ⟨(isMinimalSatisfyingEval_iff G' (fwd α)).mpr
        ⟨(isSatisfyingEval_iff G' (fwd α)).mpr
          ⟨(hval_iff hv_val).mp hmin.satisfying.valid,
           (hsat_iff α).mp hmin.satisfying.satisfies⟩,
        fun A' hA' hsat' ↦ ?_⟩, hv_val⟩
      let β : V → Bool := bwd (evalRestrict (fwd α) A')
      have hβ_ne : ∀ (z : V) (hz : z ≠ v), β z = evalRestrict (fwd α) A' ⟨z, hz⟩ :=
        fun z hz ↦ hbwd_ne _ z hz
      have hβval : G.IsValidEval β :=
        (hval_iff (hbwd_valid_v _)).mpr (by rw [hgf]; exact hsat'.valid)
      have hβsat : G.Satisfies β := (hsat_iff β).mpr (by rw [hgf]; exact hsat'.satisfies)
      have hβ_le : ∀ x : V, β x = true → α x = true := by
        intro x hβx
        by_cases hxv : x = v
        · subst hxv
          have hv1 := (isValidAt_iff G β x).mp ((isValidEval_iff G β).mp hβval x) hv_not_in
          have hv2 := (isValidAt_iff G α x).mp hv_val hv_not_in
          cases hg : G.gate x with
          | and =>
            rw [hg] at hv1 hv2
            refine hv2.mpr fun w hwx ↦ ?_
            have hne : w ≠ x := fun heq ↦ hno_loop (heq ▸ hwx)
            have hβw : β w = true := hv1.mp hβx w hwx
            rw [hβ_ne w hne, evalRestrict_eq_true_iff] at hβw
            exact hβw.2
          | or =>
            rw [hg] at hv1 hv2
            obtain ⟨w, hwx, hβw⟩ := hv1.mp hβx
            have hne : w ≠ x := fun heq ↦ hno_loop (heq ▸ hwx)
            rw [hβ_ne w hne, evalRestrict_eq_true_iff] at hβw
            exact hv2.mpr ⟨w, hwx, hβw.2⟩
        · rw [hβ_ne x hxv, evalRestrict_eq_true_iff] at hβx
          exact hβx.2
      have hAsub : trueSet β ⊂ trueSet α := by
        refine ⟨fun x hx ↦ mem_trueSet_iff.mpr (hβ_le x (mem_trueSet_iff.mp hx)),
          fun hsub ↦ hA'.2 fun y hy ↦ ?_⟩
        have hyT : α y.1 = true := (@mem_trueSet_iff _ (fwd α) y).mp hy
        have hyB : β y.1 = true := mem_trueSet_iff.mp (hsub (mem_trueSet_iff.mpr hyT))
        rw [hβ_ne y.1 y.2, evalRestrict_eq_true_iff] at hyB
        exact hyB.1
      have hres_eq : evalRestrict α (trueSet β) = β := by
        funext x
        by_cases hx : β x = true
        · rw [evalRestrict_of_mem (mem_trueSet_iff.mpr hx), hβ_le x hx, hx]
        · rw [evalRestrict_of_notMem (fun hmem ↦ hx (mem_trueSet_iff.mp hmem))]
          cases hbx : β x <;> simp_all
      exact hmin.minimal hAsub (hres_eq.symm ▸ (isSatisfyingEval_iff G β).mpr ⟨hβval, hβsat⟩)
    · rintro ⟨hmin', hv_val⟩
      refine (isMinimalSatisfyingEval_iff G α).mpr
        ⟨(isSatisfyingEval_iff G α).mpr
          ⟨(hval_iff hv_val).mpr hmin'.satisfying.valid,
           (hsat_iff α).mpr hmin'.satisfying.satisfies⟩, fun A hA hAsat ↦ ?_⟩
      let A' : Set {x : V // x ≠ v} := {x | x.1 ∈ A}
      have hres_fwd : fwd (evalRestrict α A) = evalRestrict (fwd α) A' := by
        funext x; apply Bool.eq_iff_iff.mpr; simp [fwd, evalRestrict_eq_true_iff, A']
      have hA'sub_eq : A' ⊆ trueSet (fwd α) := fun x hx ↦
        (@mem_trueSet_iff _ (fwd α) x).mpr ((@mem_trueSet_iff _ α x.1).mp (hA.subset hx))
      by_cases hA'sub : trueSet (fwd α) ⊆ A'
      · obtain ⟨x₀, hx₀T, hx₀A⟩ := Set.not_subset.mp hA.2
        have hx₀v : x₀ = v := by
          by_contra hx₀ne
          exact hx₀A (hA'sub ((@mem_trueSet_iff _ (fwd α) ⟨x₀, hx₀ne⟩).mpr
            ((@mem_trueSet_iff _ α x₀).mp hx₀T)))
        subst hx₀v
        have hne_eq : ∀ w, G.graph.Adj w x₀ → evalRestrict α A w = α w := by
          intro w hwx
          have hwne : w ≠ x₀ := fun heq ↦ hno_loop (heq ▸ hwx)
          by_cases hαw : α w = true
          · have hwA : w ∈ A := hA'sub ((@mem_trueSet_iff _ (fwd α) ⟨w, hwne⟩).mpr hαw)
            rw [evalRestrict_of_mem hwA]
          · rw [evalRestrict_of_notMem (fun hwA ↦ hαw (mem_trueSet_iff.mp (hA.subset hwA))),
              Bool.eq_false_iff.mpr hαw]
        have hv1 := (isValidAt_iff G (evalRestrict α A) x₀).mp
          ((isValidEval_iff G _).mp hAsat.valid x₀) hv_not_in
        have hv2 := (isValidAt_iff G α x₀).mp hv_val hv_not_in
        have hβv : evalRestrict α A x₀ = true := by
          cases hg : G.gate x₀ with
          | and =>
            rw [hg] at hv1 hv2
            exact hv1.mpr fun w hwx ↦ by
              rw [hne_eq w hwx]
              exact hv2.mp (mem_trueSet_iff.mp hx₀T) w hwx
          | or =>
            rw [hg] at hv1 hv2
            obtain ⟨w, hwx, hαw⟩ := hv2.mp (mem_trueSet_iff.mp hx₀T)
            exact hv1.mpr ⟨w, hwx, by rw [hne_eq w hwx]; exact hαw⟩
        exact hx₀A (evalRestrict_eq_true_iff.mp hβv).1
      · exact hmin'.minimal ⟨hA'sub_eq, hA'sub⟩ ((isSatisfyingEval_iff G' _).mpr
          ⟨hres_fwd ▸ (hval_iff ((isValidEval_iff G _).mp hAsat.valid v)).mp hAsat.valid,
           hres_fwd ▸ (hsat_iff _).mp hAsat.satisfies⟩)
  · intro _ _ α
    rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
      ((sum_subtype_eq_sum_filter (fun y : V ↦ y ≠ v)
        (fun y ↦ if G.IsInput y ∧ α y = true then G.cost y else 0)).symm.trans
        (Finset.sum_congr rfl fun x _ ↦ ?_))
    · by_cases hx : x = v
      · subst hx; simp [hv_not_in]
      · simp [hx]
    · rw [hin_iff x]; rfl

/-! ### Rule 4: Same gate no shortcut (`main.tex:329`) -/

/-- **Proposition 4.1, Rule 4 (`main.tex:329`)**: if `(v, u) ∈ E` and there is a path
`v → w₁ → … → wₙ → u` (`n ≥ 1`) in `G \ {(v, u)}` whose internal vertices `w₁, …, wₙ` all have
gate type `G.gate u`, then deleting `(v, u)` preserves the exact same valid, satisfying, minimal,
acyclic, and optimal evaluations with identical cost. -/
theorem rule4_deleteShortcut_equiv (G : WeightedCircuit V) {v u : V}
    (hadj : G.graph.Adj v u)
    (hpath : ∃ w : V, (G.deleteEdge v u).graph.Adj v w ∧
      Relation.TransGen (fun a b ↦ (G.deleteEdge v u).graph.Adj a b ∧ G.gate a = G.gate u) w u) :
    let G' := G.deleteEdge v u
    (∀ α, G.IsValidEval α ↔ G'.IsValidEval α) ∧
    (∀ α, G.Satisfies α ↔ G'.Satisfies α) ∧
    (∀ α, G.IsMinimalSatisfyingEval α ↔ G'.IsMinimalSatisfyingEval α) ∧
    (∀ α, G.IsValidEval α → (G.IsAcyclicEval α ↔ G'.IsAcyclicEval α)) ∧
    (∀ [Fintype V] (α : V → Bool), G.evalCost α = G'.evalCost α) := by
  intro G'
  obtain ⟨w₀, hvw₀, htg⟩ := hpath
  have hnot_vw₀_u : w₀ ≠ u := fun heq ↦ hvw₀.2 ⟨rfl, heq⟩
  have hgw₀ : G.gate w₀ = G.gate u := by
    rcases transGen_cases_head htg with h1 | ⟨_, h1, _⟩
    · exact h1.2
    · exact h1.2
  have hu_not_in' : ¬ G'.IsInput u := by
    cases htg with
    | single h1 => exact fun h ↦ (isInput_iff G').mp h _ h1.1
    | tail _ h1 => exact fun h ↦ (isInput_iff G').mp h _ h1.1
  have hu_not_in : ¬ G.IsInput u := fun h ↦ (isInput_iff G).mp h v hadj
  have hin_iff : ∀ x : V, G'.IsInput x ↔ G.IsInput x := by
    intro x
    by_cases hxu : x = u
    · subst hxu; exact ⟨fun h ↦ absurd h hu_not_in', fun h ↦ absurd h hu_not_in⟩
    · simp only [isInput_iff, G', deleteEdge]
      exact ⟨fun h z hzx ↦ h z ⟨hzx, fun ⟨_, heq⟩ ↦ hxu heq⟩, fun h z hzx ↦ h z hzx.1⟩
  have hval_ne : ∀ {α : V → Bool} {x : V}, x ≠ u → (G.IsValidAt α x ↔ G'.IsValidAt α x) := by
    intro α x hxu
    have hedge : ∀ z, G'.graph.Adj z x ↔ G.graph.Adj z x := fun z ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨_, heq⟩ ↦ hxu heq⟩⟩
    rw [isValidAt_iff, isValidAt_iff, hin_iff x]
    have hg : G'.gate x = G.gate x := rfl
    rw [hg]
    cases G.gate x with
    | and => simp only [hedge]
    | or => simp only [hedge]
  have hand_chain : ∀ {α : V → Bool}, G.gate u = .and → (∀ x ≠ u, G.IsValidAt α x) →
      ∀ {a b}, Relation.TransGen (fun x y ↦ G'.graph.Adj x y ∧ G.gate x = .and) a b →
        G.gate b = .and → α b = true → α u = true ∨ α a = true := by
    intro α _ hval a b h
    induction h with
    | @single b' h1 =>
      intro hgb hαb
      by_cases hbu : b' = u
      · subst hbu; exact Or.inl hαb
      · right
        have hvb := (isValidAt_iff G' α b').mp ((hval_ne hbu).mp (hval b' hbu))
          (fun hi ↦ (isInput_iff G').mp hi a h1.1)
        rw [show G'.gate b' = .and from hgb] at hvb
        exact (hvb.mp hαb) a h1.1
    | @tail c d hprev h1 ih =>
      intro hgd hαd
      by_cases hdu : d = u
      · subst hdu; exact Or.inl hαd
      · have hvd := (isValidAt_iff G' α d).mp ((hval_ne hdu).mp (hval d hdu))
          (fun hi ↦ (isInput_iff G').mp hi c h1.1)
        rw [show G'.gate d = .and from hgd] at hvd
        exact ih h1.2 ((hvd.mp hαd) c h1.1)
  have hor_chain : ∀ {α : V → Bool}, G.gate u = .or → (∀ x ≠ u, G.IsValidAt α x) →
      ∀ {a}, Relation.TransGen (fun x y ↦ G'.graph.Adj x y ∧ G.gate x = .or) a u →
        α a = true → ∃ z, G'.graph.Adj z u ∧ α z = true := by
    intro α _ hval a h
    induction h using Relation.TransGen.head_induction_on with
    | single h1 => exact fun hαa ↦ ⟨_, h1.1, hαa⟩
    | @head c d h1 hrest ih =>
      intro hαc
      by_cases hdu : d = u
      · subst hdu; exact ⟨c, h1.1, hαc⟩
      · have hgd : G.gate d = .or := by
          rcases transGen_cases_head hrest with hs | ⟨_, hs, _⟩
          · exact hs.2
          · exact hs.2
        have hvd := (isValidAt_iff G' α d).mp ((hval_ne hdu).mp (hval d hdu))
          (fun hi ↦ (isInput_iff G').mp hi c h1.1)
        rw [show G'.gate d = .or from hgd] at hvd
        exact ih (hvd.mpr ⟨c, h1.1, hαc⟩)
  have hval_iff : ∀ α : V → Bool, G.IsValidEval α ↔ G'.IsValidEval α := by
    intro α
    constructor
    · intro hval
      rw [isValidEval_iff]
      intro x
      by_cases hxu : x = u
      · subst hxu
        rw [isValidAt_iff]
        intro _
        have hvu := (isValidAt_iff G α x).mp ((isValidEval_iff G α).mp hval x) hu_not_in
        cases hg : G.gate x with
        | and =>
          rw [hg] at hvu
          rw [show G'.gate x = .and from hg, hvu]
          refine ⟨fun hall z hz ↦ hall z hz.1, fun hall z hz ↦ ?_⟩
          by_cases hzv : z = v
          · subst hzv
            have htg' : Relation.TransGen (fun a b ↦ G'.graph.Adj a b ∧ G.gate a = .and) w₀ x := by
              rwa [hg] at htg
            have hαw₀ : α x = true ∨ α w₀ = true := by
              cases htg' with
              | single h1 => exact Or.inr (hall w₀ h1.1)
              | @tail c _ hprev h1 =>
                exact hand_chain hg (fun y _ ↦ (isValidEval_iff G α).mp hval y)
                  hprev h1.2 (hall c h1.1)
            rcases hαw₀ with hαx | hαw₀
            · exact (hvu.mp hαx) z hadj
            · have hvw := (isValidAt_iff G' α w₀).mp
                ((hval_ne hnot_vw₀_u).mp ((isValidEval_iff G α).mp hval w₀))
                (fun hi ↦ (isInput_iff G').mp hi z hvw₀)
              rw [show G'.gate w₀ = .and from hgw₀.trans hg] at hvw
              exact (hvw.mp hαw₀) z hvw₀
          · exact hall z ⟨hz, fun ⟨heq, _⟩ ↦ hzv heq⟩
        | or =>
          rw [hg] at hvu
          rw [show G'.gate x = .or from hg, hvu]
          refine ⟨fun ⟨z, hz, hαz⟩ ↦ ?_, fun ⟨z, hz, hαz⟩ ↦ ⟨z, hz.1, hαz⟩⟩
          by_cases hzv : z = v
          · subst hzv
            have htg' : Relation.TransGen (fun a b ↦ G'.graph.Adj a b ∧ G.gate a = .or) w₀ x := by
              rwa [hg] at htg
            have hvw := (isValidAt_iff G' α w₀).mp
              ((hval_ne hnot_vw₀_u).mp ((isValidEval_iff G α).mp hval w₀))
              (fun hi ↦ (isInput_iff G').mp hi z hvw₀)
            rw [show G'.gate w₀ = .or from hgw₀.trans hg] at hvw
            exact hor_chain hg (fun y _ ↦ (isValidEval_iff G α).mp hval y) htg'
              (hvw.mpr ⟨z, hvw₀, hαz⟩)
          · exact ⟨z, ⟨hz, fun ⟨heq, _⟩ ↦ hzv heq⟩, hαz⟩
      · exact (hval_ne hxu).mp ((isValidEval_iff G α).mp hval x)
    · intro hval'
      rw [isValidEval_iff]
      intro x
      by_cases hxu : x = u
      · subst hxu
        rw [isValidAt_iff]
        intro _
        have hvu' := (isValidAt_iff G' α x).mp ((isValidEval_iff G' α).mp hval' x) hu_not_in'
        cases hg : G.gate x with
        | and =>
          rw [show G'.gate x = .and from hg] at hvu'
          rw [hvu']
          refine ⟨fun hall z hz ↦ ?_, fun hall z hz ↦ hall z hz.1⟩
          by_cases hzv : z = v
          · subst hzv
            have htg' : Relation.TransGen (fun a b ↦ G'.graph.Adj a b ∧ G.gate a = .and) w₀ x := by
              rwa [hg] at htg
            have hb : ∀ {a b},
                Relation.TransGen (fun p q ↦ G'.graph.Adj p q ∧ G.gate p = .and) a b →
                G.gate b = .and → α b = true → α a = true := by
              intro a b hp
              induction hp with
              | @single b' hs =>
                intro hgb hαb
                have hvb := (isValidAt_iff G' α b').mp ((isValidEval_iff G' α).mp hval' b')
                  (fun hi ↦ (isInput_iff G').mp hi a hs.1)
                rw [show G'.gate b' = .and from hgb] at hvb
                exact (hvb.mp hαb) a hs.1
              | @tail p q hpr hs ihp =>
                intro hgq hαq
                have hvq := (isValidAt_iff G' α q).mp ((isValidEval_iff G' α).mp hval' q)
                  (fun hi ↦ (isInput_iff G').mp hi p hs.1)
                rw [show G'.gate q = .and from hgq] at hvq
                exact ihp hs.2 ((hvq.mp hαq) p hs.1)
            have hαw₀ : α w₀ = true := by
              cases htg' with
              | single h1 => exact hall w₀ h1.1
              | @tail c _ hprev h1 => exact hb hprev h1.2 (hall c h1.1)
            have hvw := (isValidAt_iff G' α w₀).mp ((isValidEval_iff G' α).mp hval' w₀)
              (fun hi ↦ (isInput_iff G').mp hi z hvw₀)
            rw [show G'.gate w₀ = .and from hgw₀.trans hg] at hvw
            exact (hvw.mp hαw₀) z hvw₀
          · exact hall z ⟨hz, fun ⟨heq, _⟩ ↦ hzv heq⟩
        | or =>
          rw [show G'.gate x = .or from hg] at hvu'
          rw [hvu']
          refine ⟨fun ⟨z, hz, hαz⟩ ↦ ⟨z, hz.1, hαz⟩, fun ⟨z, hz, hαz⟩ ↦ ?_⟩
          by_cases hzv : z = v
          · subst hzv
            have htg' : Relation.TransGen (fun a b ↦ G'.graph.Adj a b ∧ G.gate a = .or) w₀ x := by
              rwa [hg] at htg
            have hvw := (isValidAt_iff G' α w₀).mp ((isValidEval_iff G' α).mp hval' w₀)
              (fun hi ↦ (isInput_iff G').mp hi z hvw₀)
            rw [show G'.gate w₀ = .or from hgw₀.trans hg] at hvw
            exact hor_chain hg
              (fun y hy ↦ (hval_ne hy).mpr ((isValidEval_iff G' α).mp hval' y)) htg'
              (hvw.mpr ⟨z, hvw₀, hαz⟩)
          · exact ⟨z, ⟨hz, fun ⟨heq, _⟩ ↦ hzv heq⟩, hαz⟩
      · exact (hval_ne hxu).mpr ((isValidEval_iff G' α).mp hval' x)
  have hsat_iff : ∀ α : V → Bool, G.Satisfies α ↔ G'.Satisfies α := fun α ↦ by
    simp only [satisfies_iff, G', deleteEdge]
  refine ⟨hval_iff, hsat_iff, fun α ↦ ?_, fun α hval ↦ ?_, fun α ↦ ?_⟩
  · simp only [isMinimalSatisfyingEval_iff, isSatisfyingEval_iff, hval_iff, hsat_iff]
  · rw [isAcyclicEval_iff, isAcyclicEval_iff]
    constructor
    · intro hacyc x hx
      exact hacyc x (transGen_inducedEdge_map id
        (fun _ _ h ↦ by
          have h' := (inducedEdge_iff G' α).mp h
          exact Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨h'.1, h'.2.1, h'.2.2.1⟩)) hx)
    · intro hacyc' x hx
      have hval' := (hval_iff α).mp hval
      have hvu_path : α v = true → α u = true → Relation.TransGen (G'.inducedEdge α) v u := by
        intro hαv hαu
        cases hg : G.gate u with
        | and =>
          have htg' : Relation.TransGen (fun a b ↦ G'.graph.Adj a b ∧ G.gate a = .and) w₀ u := by
            rwa [hg] at htg
          have hwalk : ∀ {a b},
              Relation.TransGen (fun p q ↦ G'.graph.Adj p q ∧ G.gate p = .and) a b →
              G.gate b = .and → α b = true →
              α a = true ∧ Relation.TransGen (G'.inducedEdge α) a b := by
            intro a b hp
            induction hp with
            | @single b' hs =>
              intro hgb hαb
              have hvb := (isValidAt_iff G' α b').mp ((isValidEval_iff G' α).mp hval' b')
                (fun hi ↦ (isInput_iff G').mp hi a hs.1)
              rw [show G'.gate b' = .and from hgb] at hvb
              have hαa := (hvb.mp hαb) a hs.1
              exact ⟨hαa, Relation.TransGen.single ((inducedEdge_iff G' α).mpr ⟨hαa, hαb, hs.1⟩)⟩
            | @tail p q hpr hs ihp =>
              intro hgq hαq
              have hvq := (isValidAt_iff G' α q).mp ((isValidEval_iff G' α).mp hval' q)
                (fun hi ↦ (isInput_iff G').mp hi p hs.1)
              rw [show G'.gate q = .and from hgq] at hvq
              have hαp := (hvq.mp hαq) p hs.1
              obtain ⟨hαa, htr⟩ := ihp hs.2 hαp
              exact ⟨hαa, htr.tail ((inducedEdge_iff G' α).mpr ⟨hαp, hαq, hs.1⟩)⟩
          obtain ⟨hαw₀, htr⟩ := hwalk htg' hg hαu
          exact Relation.TransGen.head ((inducedEdge_iff G' α).mpr ⟨hαv, hαw₀, hvw₀⟩) htr
        | or =>
          have htg' : Relation.TransGen (fun a b ↦ G'.graph.Adj a b ∧ G.gate a = .or) w₀ u := by
            rwa [hg] at htg
          have hvw := (isValidAt_iff G' α w₀).mp ((isValidEval_iff G' α).mp hval' w₀)
            (fun hi ↦ (isInput_iff G').mp hi v hvw₀)
          rw [show G'.gate w₀ = .or from hgw₀.trans hg] at hvw
          have hαw₀ : α w₀ = true := hvw.mpr ⟨v, hvw₀, hαv⟩
          have hwalk : ∀ {a},
              Relation.TransGen (fun p q ↦ G'.graph.Adj p q ∧ G.gate p = .or) a u →
              α a = true → Relation.TransGen (G'.inducedEdge α) a u := by
            intro a hp
            induction hp using Relation.TransGen.head_induction_on with
            | single hs =>
              exact fun hαa ↦ Relation.TransGen.single
                ((inducedEdge_iff G' α).mpr ⟨hαa, hαu, hs.1⟩)
            | @head c d hs hrest ihp =>
              intro hαc
              have hgd : G.gate d = .or := by
                rcases transGen_cases_head hrest with h1 | ⟨_, h1, _⟩
                · exact h1.2
                · exact h1.2
              have hvd := (isValidAt_iff G' α d).mp ((isValidEval_iff G' α).mp hval' d)
                (fun hi ↦ (isInput_iff G').mp hi c hs.1)
              rw [show G'.gate d = .or from hgd] at hvd
              have hαd := hvd.mpr ⟨c, hs.1, hαc⟩
              exact Relation.TransGen.head
                ((inducedEdge_iff G' α).mpr ⟨hαc, hαd, hs.1⟩) (ihp hαd)
          exact Relation.TransGen.head
            ((inducedEdge_iff G' α).mpr ⟨hαv, hαw₀, hvw₀⟩) (hwalk htg' hαw₀)
      have hmap : ∀ a b, G.inducedEdge α a b → Relation.TransGen (G'.inducedEdge α) a b := by
        intro a b hab'
        rcases (inducedEdge_iff G α).mp hab' with ⟨hαa, hαb, hab⟩
        by_cases h : a = v ∧ b = u
        · rcases h with ⟨rfl, rfl⟩; exact hvu_path hαa hαb
        · exact Relation.TransGen.single ((inducedEdge_iff G' α).mpr ⟨hαa, hαb, ⟨hab, h⟩⟩)
      exact hacyc' x (transGen_inducedEdge_map id hmap hx)
  · classical
    rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hin_iff x]; rfl

end WeightedCircuit

end Papers.arxiv_2408_17042
