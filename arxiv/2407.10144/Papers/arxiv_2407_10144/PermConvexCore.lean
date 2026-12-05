module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Genis Mendoza, Pablo R.
   Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos, "A Coalitional Game for
   Demand-Side Management in a Low-Voltage Resistive Micro-Grid with Multiple Electricity
   Retailers", arXiv:2407.10144v1, https://arxiv.org/abs/2407.10144. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10144.Defs
public import Papers.arxiv_2407_10144.CoalitionAndStackelberg
public import Papers.arxiv_2407_10144.CostNetworkAndExample
public import PaperLib.Optimization.GameTheory.ShapleyValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutational Convexity, Cost Core, and Shapley Imputations (`arXiv:2407.10144` Section III)

This module formalizes the micro-grid coalitional cost-saving game, the permutational convexity
and core-nonemptiness theorems for retailer cost networks, the coalition-savings property,
Shapley-value subsidy imputations, Section III-B–D bridges for `retailerDerivedGraph` and
`microgridPairWeight`, and joint non-vacuity on Example 1 under standard Lean axioms.

## Source correspondence

* `root.tex`: Equation (3) (`p4eq:coalvalue`), Assumption 4
  (`assum:savings`), Shapley value and subsidies (`root.tex:288, 321`), Theorem 1
  (`thm:retailer_PC`), Theorem 2 (`root.tex:391-396`), Example 1 (`p4fig:examplegraph`).

## Formalization notes

None beyond the Assumption 2 index repair from `Defs.lean`.
-/

public section

namespace Papers.arxiv_2407_10144

open scoped BigOperators

section GraphHelpers

variable {N : Type*}

/-- Any vertex subset containing a root `r` adjacent to every other vertex in the subset induces a
connected subgraph. -/
theorem induce_connected_of_root_adj {G : SimpleGraph N} {U : Finset N} {r : N}
    (hr : r ∈ U) (hadj : ∀ b ∈ U, b ≠ r → G.Adj r b) :
    (G.induce (U : Set N)).Connected := by
  let r' : ↥(U : Set N) := ⟨r, Finset.mem_coe.mpr hr⟩
  have hreach : ∀ v : ↥(U : Set N), (G.induce (U : Set N)).Reachable r' v := by
    rintro ⟨v, hv⟩
    by_cases hvr : v = r
    · subst hvr; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hadj v (Finset.mem_coe.mp hv) hvr)
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨r'⟩ }

private lemma isSpanningTree_of_connected_of_card {W : Type*} [Fintype W]
    {H : SimpleGraph W} (T : Finset (Sym2 W)) (hTH : (T : Set (Sym2 W)) ⊆ H.edgeSet)
    (hconn : (SimpleGraph.fromEdgeSet (T : Set (Sym2 W))).Connected)
    (hcard : T.card + 1 = Fintype.card W) :
    H.IsSpanningTree (T : Set (Sym2 W)) := by
  classical
  let G_T := SimpleGraph.fromEdgeSet (T : Set (Sym2 W))
  let _ : Fintype G_T.edgeSet := inferInstance
  let e0 : Fin G_T.edgeFinset.card ≃ ↥G_T.edgeFinset := G_T.edgeFinset.equivFin.symm
  have hB : G_T.IsSpanningTree (G_T.kruskalFinset e0 : Set (Sym2 W)) :=
    hconn.isSpanningTree_kruskalFinset e0
  have hdj : Disjoint (T : Set (Sym2 W)) Sym2.diagSet :=
    Set.disjoint_left.mpr fun _ hx ↦ H.not_isDiag_of_mem_edgeSet (hTH hx)
  have hedge : G_T.edgeSet = (T : Set (Sym2 W)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj]
  have hBsub : G_T.kruskalFinset e0 ⊆ T := fun e he ↦ Finset.mem_coe.mp (hedge ▸ hB.1 he)
  have hBcard : (G_T.kruskalFinset e0).card = T.card := by
    have h1 := hB.card_add_one
    omega
  have hBeq : G_T.kruskalFinset e0 = T := Finset.eq_of_subset_of_card_le hBsub hBcard.ge
  exact ⟨hTH, hBeq ▸ hB.2⟩

private lemma isSpanningTree_map_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂)
    (T : Finset (Sym2 V₁)) (hT : H₁.IsSpanningTree (T : Set (Sym2 V₁))) :
    H₂.IsSpanningTree ((T.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ : Finset (Sym2 V₂)) :
      Set (Sym2 V₂)) := by
  classical
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  let emb : Sym2 V₁ ↪ Sym2 V₂ := ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  have hTH : ((T.map emb : Finset (Sym2 V₂)) : Set (Sym2 V₂)) ⊆ H₂.edgeSet := by
    intro e he
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with
    | _ x y => simpa [emb, Sym2.map_mk, φ.map_adj_iff] using hT.1 (Finset.mem_coe.mpr he0)
  have hconn :
      (SimpleGraph.fromEdgeSet ((T.map emb : Finset (Sym2 V₂)) : Set (Sym2 V₂))).Connected := by
    let hom : SimpleGraph.fromEdgeSet (T : Set (Sym2 V₁)) →g
        SimpleGraph.fromEdgeSet ((T.map emb : Finset (Sym2 V₂)) : Set (Sym2 V₂)) :=
      ⟨φ, fun {x y} hxy ↦ by
        rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
        exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨s(x, y), Finset.mem_coe.mp hxy.1, rfl⟩), fun h ↦ hxy.2 (φ.injective h)⟩⟩
    obtain ⟨v₀⟩ := hT.2.nonempty
    exact
      { preconnected := fun u v ↦ by
          obtain ⟨wk⟩ := hT.2.connected (φ.symm u) (φ.symm v)
          simpa [hom] using (wk.map hom).reachable
        nonempty := ⟨φ v₀⟩ }
  exact isSpanningTree_of_connected_of_card (T.map emb) hTH hconn
    (by rw [Finset.card_map, ← Fintype.card_congr φ.toEquiv]; exact hT.card_add_one)

private lemma mcstCost_induce_eq {G : SimpleGraph N} {w : Sym2 N → ℝ}
    (U : Finset N) (W : Finset ↥(U : Set N)) :
    (G.induce (U : Set N)).mcstCost (fun e ↦ w (e.map Subtype.val)) W =
      G.mcstCost w (W.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let W_N : Finset N := W.map ⟨Subtype.val, Subtype.val_injective⟩
  let e_vert : ↥(W : Set ↥(U : Set N)) ≃ ↥(W_N : Set N) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
      invFun := fun y ↦
        have hyU : y.1 ∈ U := by
          rcases Finset.mem_map.mp (Finset.mem_coe.mp y.2) with ⟨x, _, hxy⟩
          exact hxy ▸ Finset.mem_coe.mp x.2
        ⟨⟨y.1, Finset.mem_coe.mpr hyU⟩, Finset.mem_coe.mpr (by
          rcases Finset.mem_map.mp (Finset.mem_coe.mp y.2) with ⟨x, hxW, hxy⟩
          exact (Subtype.ext hxy : x = ⟨y.1, Finset.mem_coe.mpr hyU⟩) ▸ hxW)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let φ : ((G.induce (U : Set N)).induce (W : Set ↥(U : Set N))) ≃g
      (G.induce (W_N : Set N)) :=
    { toEquiv := e_vert, map_rel_iff' := by rfl }
  rw [SimpleGraph.mcstCost_def, SimpleGraph.mcstCost_def]
  congr 1; ext cost; constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩,
      isSpanningTree_map_iso φ T hT, ?_⟩
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ x y => simp [φ]; rfl
  · rintro ⟨T', hT', rfl⟩
    refine ⟨T'.map ⟨Sym2.map φ.symm, Sym2.map.injective φ.symm.injective⟩,
      isSpanningTree_map_iso φ.symm T' hT', ?_⟩
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ x y => simp [φ]; rfl

end GraphHelpers

section MicrogridGame

variable {N : Type*}

/-- Characteristic function `ν` of the micro-grid cooperative game: for a viable single-retailer
coalition `X` (`X ∩ R = {r}`), `ν(X) = ∑ b ∈ X \ {r}, ω(r, b) - c_r(X)`, where `c_r(X)` is the
MST cost of `G_net r` induced on `X`; for nonviable coalitions, `ν(X) = 0`. -/
noncomputable def microgridGame [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) : GameTheory.CooperativeGame N where
  val X :=
    let _ := Classical.propDecidable (IsViableCoalitionSubset R X)
    if h : IsViableCoalitionSubset R X then
      let r := (isViableCoalitionSubset_iff_exists_retailer.mp h).choose
      (∑ b ∈ X.erase r, ω r s(r, b)) - (G_net r).mcstCost (ω r) X
    else 0
  val_empty := by
    have hnot : ¬ IsViableCoalitionSubset R ∅ := by simp [isViableCoalitionSubset_iff]
    dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnot)]

lemma microgridGame_def [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) :
    microgridGame R G_net ω =
      ⟨fun X ↦
        let _ := Classical.propDecidable (IsViableCoalitionSubset R X)
        if h : IsViableCoalitionSubset R X then
          let r := (isViableCoalitionSubset_iff_exists_retailer.mp h).choose
          (∑ b ∈ X.erase r, ω r s(r, b)) - (G_net r).mcstCost (ω r) X
        else 0, by
        have hnot : ¬ IsViableCoalitionSubset R ∅ := by simp [isViableCoalitionSubset_iff]
        dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnot)]⟩ := by
  rfl

/-- Evaluation of `microgridGame` on a viable coalition `X` whose unique retailer is `r`. -/
theorem microgridGame_apply_of_viable [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {X : Finset N} {r : N}
    (hr : r ∈ R) (hXR : X ∩ R = {r}) :
    microgridGame R G_net ω X =
      (∑ b ∈ X.erase r, ω r s(r, b)) - (G_net r).mcstCost (ω r) X := by
  have hviable : IsViableCoalitionSubset R X :=
    isViableCoalitionSubset_iff_exists_retailer.mpr ⟨r, hr, hXR⟩
  rw [microgridGame_def, GameTheory.CooperativeGame.coe_mk]
  dsimp only; rw [dite_eq_left_of_eq_true (eq_true hviable)]
  have hspec := (isViableCoalitionSubset_iff_exists_retailer.mp hviable).choose_spec
  have hr_eq : (isViableCoalitionSubset_iff_exists_retailer.mp hviable).choose = r :=
    Finset.singleton_injective (hspec.2.symm.trans hXR)
  rw [hr_eq]

/-- Evaluation of `microgridGame` on any nonviable coalition `X` equals `0`. -/
theorem microgridGame_apply_of_not_viable [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {X : Finset N}
    (h : ¬ IsViableCoalitionSubset R X) :
    microgridGame R G_net ω X = 0 := by
  rw [microgridGame_def, GameTheory.CooperativeGame.coe_mk]
  dsimp only; rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Evaluation of `microgridGame` on a singleton retailer coalition `{r}` equals `0`. -/
@[simp]
theorem microgridGame_apply_singleton_retailer [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {r : N} (hr : r ∈ R) :
    microgridGame R G_net ω {r} = 0 := by
  have hXR : ({r} : Finset N) ∩ R = {r} := by ext x; simp [hr]
  rw [microgridGame_apply_of_viable R G_net ω hr hXR, Finset.erase_singleton, Finset.sum_empty,
    SimpleGraph.mcstCost_singleton, sub_self]

/-- Evaluation of `microgridGame` on a retailer-consumer pair `{r, b}` adjacent in `G_net r`
equals `0`. -/
@[simp]
theorem microgridGame_apply_pair [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {r b : N} (hr : r ∈ R) (hb : b ∉ R)
    (hadj : (G_net r).Adj r b) :
    microgridGame R G_net ω {r, b} = 0 := by
  have hXR : ({r, b} : Finset N) ∩ R = {r} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hxR⟩ ↦ hx.elim id (fun h ↦ absurd (h ▸ hxR) hb), fun h ↦ ⟨Or.inl h, h ▸ hr⟩⟩
  have herase : ({r, b} : Finset N).erase r = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hxr, hx⟩ ↦ hx.elim (fun h ↦ absurd h hxr) id,
      fun h ↦ ⟨h ▸ hadj.ne.symm, Or.inr h⟩⟩
  rw [microgridGame_apply_of_viable R G_net ω hr hXR, herase, Finset.sum_singleton,
    SimpleGraph.mcstCost_pair (G_net r) (ω r) hadj, sub_self]

/-- Nonnegativity of `microgridGame` on a viable coalition `X` whose retailer `r` is adjacent to
all other members of `X`. -/
theorem microgridGame_nonneg_of_viable [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {X : Finset N} {r : N}
    (hr : r ∈ R) (hXR : X ∩ R = {r}) (hadj : ∀ b ∈ X.erase r, (G_net r).Adj r b) :
    0 ≤ microgridGame R G_net ω X := by
  have hrX : r ∈ X := (Finset.mem_inter.mp (hXR ▸ Finset.mem_singleton_self r)).1
  rw [microgridGame_apply_of_viable R G_net ω hr hXR]
  have hstar := (G_net r).mcstCost_le_sum_star (ω r) r (X.erase r) (Finset.notMem_erase r X) hadj
  rw [Finset.insert_erase hrX] at hstar
  linarith

/-- Monotonicity of `microgridGame` between viable coalitions `X ⊆ Y` sharing retailer `r`, when
`r` is adjacent in `G_net r` to every consumer in `Y \ {r}`. -/
theorem microgridGame_mono_of_viable [DecidableEq N] (R : Finset N)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {X Y : Finset N} {r : N}
    (hXY : X ⊆ Y) (hr : r ∈ R) (hXR : X ∩ R = {r}) (hYR : Y ∩ R = {r})
    (hadj : ∀ b ∈ Y.erase r, (G_net r).Adj r b) :
    microgridGame R G_net ω X ≤ microgridGame R G_net ω Y := by
  have hrX : r ∈ X := (Finset.mem_inter.mp (hXR ▸ Finset.mem_singleton_self r)).1
  have hmcst_step : ∀ D : Finset N, Disjoint X D → (∀ b ∈ D, (G_net r).Adj r b) →
      (G_net r).mcstCost (ω r) (X ∪ D) ≤
        (G_net r).mcstCost (ω r) X + ∑ b ∈ D, ω r s(r, b) := by
    intro D; induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert b D' hbD' ih =>
      intro hdisj hDadj
      have hrb : (G_net r).Adj r b := hDadj b (Finset.mem_insert_self b D')
      have hb_not : b ∉ X ∪ D' := fun h ↦ (Finset.mem_union.mp h).elim
        (Finset.disjoint_right.mp hdisj (Finset.mem_insert_self b D')) hbD'
      have hconnXD' : ((G_net r).induce ((X ∪ D' : Finset N) : Set N)).Connected := by
        refine induce_connected_of_root_adj (Finset.mem_union_left D' hrX) fun u hu hur ↦ ?_
        exact (Finset.mem_union.mp hu).elim
          (fun hx ↦ hadj u (Finset.mem_erase.mpr ⟨hur, hXY hx⟩))
          (fun hd ↦ hDadj u (Finset.mem_insert_of_mem hd))
      have hadd := (G_net r).mcstCost_insert_le_add_of_adj (ω r)
        (Finset.mem_union_left D' hrX) hb_not hrb hconnXD'
      rw [← Finset.union_insert] at hadd
      rw [Finset.sum_insert hbD']
      linarith [ih (hdisj.mono_right (Finset.subset_insert b D'))
        fun x hx ↦ hDadj x (Finset.mem_insert_of_mem hx)]
  have hmcst_le := hmcst_step (Y \ X) disjoint_sdiff_self_right fun b hb ↦ by
    rcases Finset.mem_sdiff.mp hb with ⟨hbY, hbX⟩
    exact hadj b (Finset.mem_erase.mpr ⟨fun h ↦ hbX (h ▸ hrX), hbY⟩)
  rw [Finset.union_sdiff_of_subset hXY] at hmcst_le
  have herase_split : Y.erase r = X.erase r ∪ (Y \ X) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hxr, hxY⟩ ↦ if hxX : x ∈ X then Or.inl ⟨hxr, hxX⟩ else Or.inr ⟨hxY, hxX⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, hXY h2⟩) fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (h ▸ hrX), h1⟩⟩
  have hsum_split : ∑ b ∈ Y.erase r, ω r s(r, b) =
      (∑ b ∈ X.erase r, ω r s(r, b)) + ∑ b ∈ Y \ X, ω r s(r, b) := by
    rw [herase_split,
      Finset.sum_union (disjoint_sdiff_self_right.mono_left (Finset.erase_subset r X))]
  rw [microgridGame_apply_of_viable R G_net ω hr hXR,
    microgridGame_apply_of_viable R G_net ω hr hYR, hsum_split]
  linarith

end MicrogridGame

section PermutationallyConvexAndCore

variable {N : Type*}

/-- Induced cost network `G_r = (S_r, E_r)` associated to retailer `r` and coalition `S_r`. -/
def retailerCostNetwork (G_net : N → SimpleGraph N) (S : N → Finset N) (r : N) :
    SimpleGraph ↥(S r : Set N) :=
  (G_net r).induce (S r : Set N)

lemma retailerCostNetwork_def (G_net : N → SimpleGraph N) (S : N → Finset N) (r : N) :
    retailerCostNetwork G_net S r = (G_net r).induce (S r : Set N) := by rfl

@[simp]
lemma retailerCostNetwork_adj (G_net : N → SimpleGraph N) (S : N → Finset N) (r : N)
    (u v : ↥(S r : Set N)) :
    (retailerCostNetwork G_net S r).Adj u v ↔ (G_net r).Adj u.1 v.1 := by rfl

/-- Edge weight function on the induced coalition graph `retailerCostNetwork G_net S r`. -/
def retailerInducedWeight (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    Sym2 ↥(S r : Set N) → ℝ :=
  fun e ↦ ω r (e.map Subtype.val)

lemma retailerInducedWeight_def (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    retailerInducedWeight ω S r = fun e ↦ ω r (e.map Subtype.val) := by rfl

@[simp]
lemma retailerInducedWeight_apply (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (e : Sym2 ↥(S r : Set N)) :
    retailerInducedWeight ω S r e = ω r (e.map Subtype.val) := by rfl

/-- Under viable coalitions, if `r` is adjacent in `G_net r` to every other member of `S r`,
then `retailerCostNetwork G_net S r` is connected. -/
theorem retailerCostNetwork_connected [DecidableEq N] {R : Finset N} (G_net : N → SimpleGraph N)
    {S : N → Finset N} (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    (retailerCostNetwork G_net S r).Connected := by
  let r' : ↥(S r : Set N) := ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩
  have hreach : ∀ v : ↥(S r : Set N), (retailerCostNetwork G_net S r).Reachable r' v := by
    rintro ⟨v, hvS⟩
    by_cases hvr : v = r
    · subst hvr; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        ((retailerCostNetwork_adj G_net S r r' ⟨v, hvS⟩).mpr (hadj v (Finset.mem_coe.mp hvS) hvr))
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨r'⟩ }

/-- Every induced subgraph of `retailerCostNetwork G_net S r` containing the root `r` is
connected whenever `r` is adjacent in `G_net r` to every other member of `S r`. -/
theorem retailerCostNetwork_induce_connected [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) {S : N → Finset N} (hv : IsViableCoalitions R S) {r : N}
    (hr : r ∈ R) (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) (U : Finset ↥(S r : Set N))
    (hrU : (⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩ : ↥(S r : Set N)) ∈ U) :
    ((retailerCostNetwork G_net S r).induce (U : Set ↥(S r : Set N))).Connected :=
  induce_connected_of_root_adj hrU fun b _ hbr ↦
    (retailerCostNetwork_adj G_net S r _ _).mpr
      (hadj b.1 (Finset.mem_coe.mp b.2) (fun h ↦ hbr (Subtype.ext h)))

/-- Full-vertex rooted MCST cost game on `↥(S r : Set N)` is permutationally convex under
covering and viable coalitions and star adjacency from `r` in `G_net r`. -/
theorem retailerVertexMCST_isPermutationallyConvexCost [Fintype N] [DecidableEq N]
    {R : Finset N} (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (_hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    GameTheory.IsPermutationallyConvexCost
      ((retailerCostNetwork G_net S r).rootedVertexMcstCost
        (retailerInducedWeight ω S r) ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩) :=
  SimpleGraph.rootedVertexMcstCost_isPermutationallyConvexCost
    (retailerCostNetwork G_net S r) (retailerInducedWeight ω S r)
    ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩
    (retailerCostNetwork_connected G_net hv hr hadj)
    (retailerCostNetwork_induce_connected G_net hv hr hadj)

/-- Consumer-set rooted MCST cost game on `{v : ↥(S r : Set N) // v ≠ ⟨r, _⟩}` is
permutationally convex under covering and viable coalitions and star adjacency from `r` in
`G_net r`. -/
theorem retailerMCST_isPermutationallyConvexCost [Fintype N] [DecidableEq N]
    {R : Finset N} (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (_hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    GameTheory.IsPermutationallyConvexCost
      ((retailerCostNetwork G_net S r).rootedMcstCost
        (retailerInducedWeight ω S r) ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩) :=
  SimpleGraph.mcstCost_rooted_isPermutationallyConvexCost
    (retailerCostNetwork G_net S r) (retailerInducedWeight ω S r)
    ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩
    (retailerCostNetwork_connected G_net hv hr hadj)
    (retailerCostNetwork_induce_connected G_net hv hr hadj)

/-- Nonemptiness of the cost core for the full-vertex rooted MCST cost game on `↥(S r : Set N)`.
-/
theorem retailerVertexMCST_costCore_nonempty [Fintype N] [DecidableEq N]
    {R : Finset N} (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    (GameTheory.costCore
      ((retailerCostNetwork G_net S r).rootedVertexMcstCost
        (retailerInducedWeight ω S r) ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩)).Nonempty :=
  (retailerVertexMCST_isPermutationallyConvexCost G_net ω hcov hv hr hadj).costCore_nonempty
    ((retailerCostNetwork G_net S r).rootedVertexMcstCost_empty
      (retailerInducedWeight ω S r) ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩)

/-- Nonemptiness of the cost core for the consumer-set rooted MCST cost game on
`{v : ↥(S r : Set N) // v ≠ ⟨r, _⟩}`. -/
theorem retailerMCST_costCore_nonempty [Fintype N] [DecidableEq N]
    {R : Finset N} (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    (GameTheory.costCore
      ((retailerCostNetwork G_net S r).rootedMcstCost
        (retailerInducedWeight ω S r) ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩)).Nonempty :=
  (retailerMCST_isPermutationallyConvexCost G_net ω hcov hv hr hadj).costCore_nonempty
    ((retailerCostNetwork G_net S r).rootedMcstCost_empty
      (retailerInducedWeight ω S r) ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩)

end PermutationallyConvexAndCore

section SavingsAndShapley

variable {N : Type*}

private lemma isPermutationallyConvexCost_comp_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {c : Finset β → ℝ}
    (hpc : GameTheory.IsPermutationallyConvexCost c) :
    GameTheory.IsPermutationallyConvexCost (fun U : Finset α ↦ c (U.map e.toEmbedding)) := by
  rcases GameTheory.isPermutationallyConvexCost_iff.mp hpc with ⟨τ, hτ⟩
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  let σ : α ≃ Fin (Fintype.card α) := (e.trans τ).trans (finCongr hcard.symm)
  have hpref : ∀ m : ℕ,
      (GameTheory.prefixCoalition σ m).map e.toEmbedding = GameTheory.prefixCoalition τ m := by
    intro m; ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding,
      GameTheory.mem_prefixCoalition_iff]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by simpa [σ] using hx,
      fun hy ↦ ⟨e.symm y, by simpa [σ] using hy, e.apply_symm_apply y⟩⟩
  refine GameTheory.isPermutationallyConvexCost_iff.mpr
    ⟨σ, GameTheory.isPermutationallyConvexCostOn_iff.mpr fun j k hjk hk S hdisj ↦ ?_⟩
  have hdisj' : Disjoint (S.map e.toEmbedding) (GameTheory.prefixCoalition τ k) := by
    rw [← hpref k, Finset.disjoint_left]
    rintro y hyS hyP
    rcases Finset.mem_map.mp hyS with ⟨a, haS, rfl⟩
    rcases Finset.mem_map.mp hyP with ⟨b, hbP, hab⟩
    exact Finset.disjoint_left.mp hdisj haS (e.injective hab ▸ hbP)
  have hunion : ∀ m : ℕ, (GameTheory.prefixCoalition σ m ∪ S).map e.toEmbedding =
      GameTheory.prefixCoalition τ m ∪ S.map e.toEmbedding := fun m ↦ by
    rw [Finset.map_union, hpref m]
  rw [GameTheory.isPermutationallyConvexCostOn_iff] at hτ
  rw [hunion k, hunion j, hpref k, hpref j]
  exact hτ hjk (hk.trans hcard.le) (S.map e.toEmbedding) hdisj'

/-- Canonical equivalence identifying `{v : ↥(S r : Set N) // v.1 ≠ r}` with
`{v : ↥(S r : Set N) // v ≠ ⟨r, _⟩}`. -/
def retailerConsumerEquiv {S : N → Finset N} {r : N} (hrS : r ∈ S r) :
    {v : ↥(S r : Set N) // v.1 ≠ r} ≃
      {v : ↥(S r : Set N) // v ≠ ⟨r, Finset.mem_coe.mpr hrS⟩} where
  toFun v := ⟨v.1, fun h ↦ v.2 (congrArg Subtype.val h)⟩
  invFun v := ⟨v.1, fun h ↦ v.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma retailerConsumerEquiv_def {S : N → Finset N} {r : N} (hrS : r ∈ S r)
    (v : {v : ↥(S r : Set N) // v.1 ≠ r}) :
    retailerConsumerEquiv hrS v = ⟨v.1, fun h ↦ v.2 (congrArg Subtype.val h)⟩ := by rfl

lemma retailerConsumerEquiv_apply_val {S : N → Finset N} {r : N} (hrS : r ∈ S r)
    (v : {v : ↥(S r : Set N) // v.1 ≠ r}) :
    (retailerConsumerEquiv hrS v).1 = v.1 := by rfl

/-- Rooted MCST cost function on the consumer subtype `{v : ↥(S r : Set N) // v.1 ≠ r}`,
evaluating `(G_net r).mcstCost (ω r)` on `{r} ∪ U`. -/
noncomputable def retailerRootedCost [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (U : Finset {v : ↥(S r : Set N) // v.1 ≠ r}) : ℝ :=
  (G_net r).mcstCost (ω r)
    (insert r (U.map ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))))

lemma retailerRootedCost_def [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    retailerRootedCost G_net ω S r = fun U ↦ (G_net r).mcstCost (ω r)
      (insert r (U.map ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)))) :=
  by rfl

lemma retailerRootedCost_apply [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (U : Finset {v : ↥(S r : Set N) // v.1 ≠ r}) :
    retailerRootedCost G_net ω S r U = (G_net r).mcstCost (ω r)
      (insert r (U.map ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)))) :=
  by rfl

@[simp]
lemma retailerRootedCost_empty [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    retailerRootedCost G_net ω S r ∅ = 0 := by
  rw [retailerRootedCost_apply, Finset.map_empty]
  convert (G_net r).mcstCost_singleton (ω r) r; simp

/-- Identification between `retailerRootedCost` on `{v : ↥(S r : Set N) // v.1 ≠ r}` and
`SimpleGraph.rootedMcstCost` on `retailerCostNetwork G_net S r`. -/
theorem retailerRootedCost_eq_rootedMcstCost [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) {S : N → Finset N} {r : N} (hrS : r ∈ S r)
    (U : Finset {v : ↥(S r : Set N) // v.1 ≠ r}) :
    retailerRootedCost G_net ω S r U =
      (retailerCostNetwork G_net S r).rootedMcstCost (retailerInducedWeight ω S r)
        ⟨r, Finset.mem_coe.mpr hrS⟩ (U.map (retailerConsumerEquiv hrS).toEmbedding) := by
  rw [SimpleGraph.rootedMcstCost_def, retailerCostNetwork_def, retailerInducedWeight_def,
    mcstCost_induce_eq, retailerRootedCost_apply]
  congr 1; ext x
  simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_trans,
    Function.Embedding.coe_subtype, Function.comp_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro (rfl | ⟨b, hbU, rfl⟩)
    · exact ⟨⟨x, hrS⟩, Or.inl rfl, rfl⟩
    · exact ⟨b.1, Or.inr ⟨retailerConsumerEquiv hrS b, ⟨b, hbU, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨a, ha | ⟨c, ⟨b, hbU, rfl⟩, hca⟩, rfl⟩
    · exact Or.inl (congrArg Subtype.val ha)
    · exact Or.inr ⟨b, hbU, congrArg Subtype.val hca⟩

/-- Permutational convexity of `retailerRootedCost` on the consumer subtype
`{v : ↥(S r : Set N) // v.1 ≠ r}`. -/
theorem retailerRootedCost_isPermutationallyConvexCost [Fintype N] [DecidableEq N]
    {R : Finset N} (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    GameTheory.IsPermutationallyConvexCost (retailerRootedCost G_net ω S r) := by
  have htrans := isPermutationallyConvexCost_comp_equiv (retailerConsumerEquiv (hv.mem_self hr))
    (retailerMCST_isPermutationallyConvexCost G_net ω hcov hv hr hadj)
  have heq : (fun U : Finset {v : ↥(S r : Set N) // v.1 ≠ r} ↦
      (retailerCostNetwork G_net S r).rootedMcstCost (retailerInducedWeight ω S r)
        ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩
        (U.map (retailerConsumerEquiv (hv.mem_self hr)).toEmbedding)) =
      retailerRootedCost G_net ω S r :=
    funext fun U ↦ (retailerRootedCost_eq_rootedMcstCost G_net ω (hv.mem_self hr) U).symm
  rwa [← heq]

/-- Nonemptiness of the cost core of `retailerRootedCost` on `{v : ↥(S r : Set N) // v.1 ≠ r}`.
-/
theorem retailerRootedCost_costCore_nonempty [Fintype N] [DecidableEq N]
    {R : Finset N} (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    (GameTheory.costCore (retailerRootedCost G_net ω S r)).Nonempty :=
  (retailerRootedCost_isPermutationallyConvexCost G_net ω hcov hv hr hadj).costCore_nonempty
    (retailerRootedCost_empty G_net ω S r)

/-- Coalition cost-savings cooperative game on the consumer subtype
`{v : ↥(S r : Set N) // v.1 ≠ r}` with standalone direct-connection cost `d b := ω r s(r, b.1.1)`.
-/
noncomputable def retailerSavingsGame [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    GameTheory.CooperativeGame {v : ↥(S r : Set N) // v.1 ≠ r} :=
  GameTheory.CooperativeGame.ofCostSavings (retailerRootedCost G_net ω S r)
    (retailerRootedCost_empty G_net ω S r) (fun b ↦ ω r s(r, b.1.1))

lemma retailerSavingsGame_def [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    retailerSavingsGame G_net ω S r =
      GameTheory.CooperativeGame.ofCostSavings (retailerRootedCost G_net ω S r)
        (retailerRootedCost_empty G_net ω S r) (fun b ↦ ω r s(r, b.1.1)) := by rfl

@[simp]
lemma retailerSavingsGame_apply [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (U : Finset {v : ↥(S r : Set N) // v.1 ≠ r}) :
    retailerSavingsGame G_net ω S r U =
      (∑ b ∈ U, ω r s(r, b.1.1)) - retailerRootedCost G_net ω S r U := by
  rw [retailerSavingsGame_def, GameTheory.CooperativeGame.ofCostSavings_apply]

/-- Agreement between `retailerSavingsGame` on consumer subsets `U` of `S r \ {r}` and
`microgridGame` on `{r} ∪ U`. -/
theorem retailerSavingsGame_eq_microgridGame [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (U : Finset {v : ↥(S r : Set N) // v.1 ≠ r}) :
    retailerSavingsGame G_net ω S r U =
      microgridGame R G_net ω
        (insert r (U.map ((Function.Embedding.subtype _).trans
          (Function.Embedding.subtype _)))) := by
  let emb : {v : ↥(S r : Set N) // v.1 ≠ r} ↪ N :=
    (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  let X : Finset N := insert r (U.map emb)
  have hXsub : X ⊆ S r := fun x hx ↦ (Finset.mem_insert.mp hx).elim
    (fun h ↦ h.symm ▸ hv.mem_self hr) fun hxU ↦ by
      rcases Finset.mem_map.mp hxU with ⟨b, _, rfl⟩; exact Finset.mem_coe.mp b.1.2
  have hXR : X ∩ R = {r} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun ⟨hxX, hxR⟩ ↦ by
        have hxSr : x ∈ S r ∩ R := Finset.mem_inter.mpr ⟨hXsub hxX, hxR⟩
        rwa [(isViableCoalitions_iff.mp hv).1 r hr, Finset.mem_singleton] at hxSr,
      fun h ↦ h ▸ ⟨Finset.mem_insert_self _ _, hr⟩⟩
  have hr_not : r ∉ U.map emb := by
    rintro hmem; rcases Finset.mem_map.mp hmem with ⟨b, _, hb⟩; exact b.2 hb
  rw [microgridGame_apply_of_viable R G_net ω hr hXR, Finset.erase_insert hr_not, Finset.sum_map]
  simp only [retailerSavingsGame_apply, retailerRootedCost_apply]
  rfl

/-- On the grand coalition of consumers of `S r`, `retailerSavingsGame` equals
`microgridGame R G_net ω (S r)`. -/
theorem retailerSavingsGame_univ_eq_microgridGame [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) :
    retailerSavingsGame G_net ω S r Finset.univ = microgridGame R G_net ω (S r) := by
  rw [retailerSavingsGame_eq_microgridGame G_net ω hv hr Finset.univ]
  congr 1; ext x
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_trans,
    Function.Embedding.coe_subtype, Function.comp_apply, true_and, Subtype.exists, Finset.mem_coe]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.symm ▸ hv.mem_self hr) fun ⟨a, haS, _, h1⟩ ↦ h1 ▸ haS,
    fun hxS ↦ if hxr : x = r then Or.inl hxr else Or.inr ⟨x, hxS, hxr, rfl⟩⟩

/-- Nonemptiness of the core of `retailerSavingsGame`. -/
theorem retailerSavingsGame_core_nonempty [Fintype N] [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    (retailerSavingsGame G_net ω S r).core.Nonempty := by
  rw [retailerSavingsGame_def]
  exact (retailerRootedCost_isPermutationallyConvexCost G_net ω hcov hv hr
    hadj).ofCostSavings_core_nonempty (retailerRootedCost_empty G_net ω S r)
    (fun b ↦ ω r s(r, b.1.1))

/-- Balancedness of `retailerSavingsGame`. -/
theorem retailerSavingsGame_isBalanced [Fintype N] [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    (retailerSavingsGame G_net ω S r).IsBalanced := by
  rw [retailerSavingsGame_def]
  exact (retailerRootedCost_isPermutationallyConvexCost G_net ω hcov hv hr
    hadj).ofCostSavings_isBalanced (retailerRootedCost_empty G_net ω S r)
    (fun b ↦ ω r s(r, b.1.1))

/-- Coalition-savings inequality (`assum:savings`): every pair `{r, b}` inside a viable coalition
`S r` has value at most `microgridGame R G_net ω (S r)`. -/
theorem assumption4_coalition_savings [Fintype N] [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (_hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) :
    ∀ b ∈ S r, microgridGame R G_net ω {r, b} ≤ microgridGame R G_net ω (S r) := by
  intro b hb
  have hnonneg : 0 ≤ microgridGame R G_net ω (S r) :=
    microgridGame_nonneg_of_viable R G_net ω hr ((isViableCoalitions_iff.mp hv).1 r hr)
      fun u hu ↦ hadj u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
  by_cases hbr : b = r
  · subst hbr
    rw [Finset.pair_eq_singleton, microgridGame_apply_singleton_retailer R G_net ω hr]
    exact hnonneg
  · have hbR : b ∉ R := fun hbmem ↦ hbr ((hv.retailer_mem_iff hr hbmem).mp hb)
    rw [microgridGame_apply_pair R G_net ω hr hbR (hadj b hb hbr)]
    exact hnonneg

/-- Shapley-value subsidy `δ_b^r = Φ_b(v_r)` imputed to each consumer `b` of coalition `S r`
under `retailerSavingsGame`. -/
noncomputable def retailerShapleySubsidy [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (b : {v : ↥(S r : Set N) // v.1 ≠ r}) : ℝ :=
  CooperativeGame.shapleyValue (retailerSavingsGame G_net ω S r) b

lemma retailerShapleySubsidy_def [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    retailerShapleySubsidy G_net ω S r =
      CooperativeGame.shapleyValue (retailerSavingsGame G_net ω S r) := by rfl

@[simp]
lemma retailerShapleySubsidy_apply [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (b : {v : ↥(S r : Set N) // v.1 ≠ r}) :
    retailerShapleySubsidy G_net ω S r b =
      CooperativeGame.shapleyValue (retailerSavingsGame G_net ω S r) b := by rfl

/-- Nonnegativity of each consumer's Shapley-value subsidy `δ_b^r ≥ 0` when retailer `r` is
adjacent in `G_net r` to every consumer in `S r`. -/
theorem retailerShapleySubsidy_nonneg [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (hadj : ∀ u ∈ S r, u ≠ r → (G_net r).Adj r u)
    (b : {v : ↥(S r : Set N) // v.1 ≠ r}) :
    0 ≤ retailerShapleySubsidy G_net ω S r b := by
  classical
  rw [retailerShapleySubsidy_apply, CooperativeGame.shapleyValue_def]
  refine Finset.sum_nonneg fun U hU ↦ ?_
  rw [Finset.mem_powerset, Finset.subset_erase] at hU
  have hw : 0 ≤ CooperativeGame.shapleyWeight
      (Fintype.card {v : ↥(S r : Set N) // v.1 ≠ r}) U.card :=
    CooperativeGame.shapleyWeight_nonneg _ _
  let emb : {v : ↥(S r : Set N) // v.1 ≠ r} ↪ N :=
    (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  let X_U : Finset N := insert r (U.map emb)
  have hbX : b.1.1 ∉ X_U := by
    rw [Finset.mem_insert, Finset.mem_map]
    rintro (hb_eq | ⟨x, hxU, hxb⟩)
    · exact b.2 hb_eq
    · exact hU.2 ((Subtype.ext (Subtype.ext hxb) : x = b) ▸ hxU)
  have hconn : ((G_net r).induce (X_U : Set N)).Connected := by
    refine induce_connected_of_root_adj (Finset.mem_insert_self r _) fun u hu hur ↦ ?_
    rcases Finset.mem_insert.mp hu with rfl | huU
    · exact absurd rfl hur
    · rcases Finset.mem_map.mp huU with ⟨x, _, rfl⟩
      exact hadj x.1.1 (Finset.mem_coe.mp x.1.2) x.2
  have hstep := (G_net r).mcstCost_insert_le_add_of_adj (ω r) (Finset.mem_insert_self r _)
    hbX (hadj b.1.1 (Finset.mem_coe.mp b.1.2) b.2) hconn
  refine mul_nonneg hw ?_
  simp only [retailerSavingsGame_apply, retailerRootedCost_apply, Finset.sum_insert hU.2,
    Finset.map_insert]
  rw [Finset.insert_comm]
  change 0 ≤ ω r s(r, b.1.1) + (∑ x ∈ U, ω r s(r, x.1.1)) -
    (G_net r).mcstCost (ω r) (insert b.1.1 X_U) -
    ((∑ x ∈ U, ω r s(r, x.1.1)) - (G_net r).mcstCost (ω r) X_U)
  linarith

/-- Efficiency of `retailerShapleySubsidy`: consumer Shapley subsidies sum to the grand-coalition
savings worth `retailerSavingsGame G_net ω S r Finset.univ`. -/
theorem sum_retailerShapleySubsidy_eq_savings [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    ∑ b : {v : ↥(S r : Set N) // v.1 ≠ r}, retailerShapleySubsidy G_net ω S r b =
      retailerSavingsGame G_net ω S r Finset.univ := by
  simp only [retailerShapleySubsidy_apply]
  rw [CooperativeGame.sum_shapleyValue_eq, (retailerSavingsGame G_net ω S r).val_empty, sub_zero]

/-- Efficiency of `retailerShapleySubsidy` in terms of `microgridGame`: consumer Shapley
subsidies sum to `microgridGame R G_net ω (S r)`. -/
theorem sum_retailerShapleySubsidy [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) :
    ∑ b : {v : ↥(S r : Set N) // v.1 ≠ r}, retailerShapleySubsidy G_net ω S r b =
      microgridGame R G_net ω (S r) := by
  rw [sum_retailerShapleySubsidy_eq_savings,
    retailerSavingsGame_univ_eq_microgridGame G_net ω hv hr]

/-- Nonnegativity of the consumer utility subsidy term `κ_r * δ_b^r ≥ 0` when `κ_r ≥ 0`. -/
theorem retailerSubsidy_mul_nonneg [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) {κ_r : ℝ} (hκ : 0 ≤ κ_r)
    (hadj : ∀ u ∈ S r, u ≠ r → (G_net r).Adj r u)
    (b : {v : ↥(S r : Set N) // v.1 ≠ r}) :
    0 ≤ κ_r * retailerShapleySubsidy G_net ω S r b :=
  mul_nonneg hκ (retailerShapleySubsidy_nonneg G_net ω S r hadj b)

end SavingsAndShapley

section DerivedNetworkBridge

variable {N : Type*}

private lemma retailerDerivedGraph_adj_of_mem_coalition [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) {R B : Finset N} {S : N → Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hv : IsViableCoalitions R S)
    {r b : N} (hr : r ∈ R) (hbS : b ∈ S r) (hbr : b ≠ r) :
    (retailerDerivedGraph A R r).Adj r b :=
  retailerDerivedGraph_adj_of_notMem hr
    (Finset.disjoint_right.mp (isRetailerConsumerPartition_iff.mp hpart).2
      (Finset.mem_of_mem_insert_of_ne (hv.subset_insert_consumers hpart hr hbS) hbr))

/-- Nonnegativity of `microgridGame` on each viable retailer coalition `S r` under the derived
cost-network graph `retailerDerivedGraph` and symmetric conductance weights
`microgridPairWeight` (Section III-B to III-D). -/
theorem retailerDerivedGraph_microgridGame_nonneg [Fintype N] [DecidableEq N]
    {R B : Finset N} (A : Matrix N N ℝ) (hA : A.IsSymm) (γ β ξ : ℝ) {S : N → Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hv : IsViableCoalitions R S)
    {r : N} (hr : r ∈ R) :
    0 ≤ microgridGame R (fun r ↦ retailerDerivedGraph A R r)
      (fun _ ↦ microgridPairWeight A hA R γ β ξ) (S r) :=
  microgridGame_nonneg_of_viable R (fun r ↦ retailerDerivedGraph A R r)
    (fun _ ↦ microgridPairWeight A hA R γ β ξ) hr ((isViableCoalitions_iff.mp hv).1 r hr)
    fun _ hb ↦ retailerDerivedGraph_adj_of_mem_coalition A hpart hv hr
      (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)

/-- Permutational convexity of the consumer-set rooted MCST cost game on `retailerCostNetwork`
instantiated with `retailerDerivedGraph` and `microgridPairWeight` (Theorem 1 on the derived
cost network). -/
theorem retailerDerivedGraph_mcst_isPermutationallyConvexCost [Fintype N] [DecidableEq N]
    {R B : Finset N} (A : Matrix N N ℝ) (hA : A.IsSymm) (γ β ξ : ℝ) {S : N → Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hcov : IsCoalitionCovering R S)
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) :
    GameTheory.IsPermutationallyConvexCost
      ((retailerCostNetwork (fun r ↦ retailerDerivedGraph A R r) S r).rootedMcstCost
        (retailerInducedWeight (fun _ ↦ microgridPairWeight A hA R γ β ξ) S r)
        ⟨r, Finset.mem_coe.mpr (hv.mem_self hr)⟩) :=
  retailerMCST_isPermutationallyConvexCost (fun r ↦ retailerDerivedGraph A R r)
    (fun _ ↦ microgridPairWeight A hA R γ β ξ) hcov hv hr
    fun _ hb hbr ↦ retailerDerivedGraph_adj_of_mem_coalition A hpart hv hr hb hbr

/-- Nonemptiness of the core of `retailerSavingsGame` instantiated with `retailerDerivedGraph` and
`microgridPairWeight` (Theorem 2 on the derived cost network). -/
theorem retailerDerivedGraph_savingsGame_core_nonempty [Fintype N] [DecidableEq N]
    {R B : Finset N} (A : Matrix N N ℝ) (hA : A.IsSymm) (γ β ξ : ℝ) {S : N → Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hcov : IsCoalitionCovering R S)
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) :
    (retailerSavingsGame (fun r ↦ retailerDerivedGraph A R r)
      (fun _ ↦ microgridPairWeight A hA R γ β ξ) S r).core.Nonempty :=
  retailerSavingsGame_core_nonempty (fun r ↦ retailerDerivedGraph A R r)
    (fun _ ↦ microgridPairWeight A hA R γ β ξ) hcov hv hr
    fun _ hb hbr ↦ retailerDerivedGraph_adj_of_mem_coalition A hpart hv hr hb hbr

/-- Nonnegativity of each consumer's Shapley-value subsidy `δ_b^r ≥ 0` for the derived cost
network `retailerDerivedGraph` and pair weights `microgridPairWeight`. -/
theorem retailerDerivedGraph_shapleySubsidy_nonneg [Fintype N] [DecidableEq N]
    {R B : Finset N} (A : Matrix N N ℝ) (hA : A.IsSymm) (γ β ξ : ℝ) {S : N → Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hv : IsViableCoalitions R S)
    {r : N} (hr : r ∈ R) (b : {v : ↥(S r : Set N) // v.1 ≠ r}) :
    0 ≤ retailerShapleySubsidy (fun r ↦ retailerDerivedGraph A R r)
      (fun _ ↦ microgridPairWeight A hA R γ β ξ) S r b :=
  retailerShapleySubsidy_nonneg (fun r ↦ retailerDerivedGraph A R r)
    (fun _ ↦ microgridPairWeight A hA R γ β ξ) S r
    (fun _ hu hur ↦ retailerDerivedGraph_adj_of_mem_coalition A hpart hv hr hu hur) b

end DerivedNetworkBridge

section Example1Verification

private lemma example1_covering :
    IsCoalitionCovering ({0} : Finset (Fin 4)) (fun _ ↦ Finset.univ) :=
  isCoalitionCovering_iff.mpr (by decide)

private lemma example1_viable :
    IsViableCoalitions ({0} : Finset (Fin 4)) (fun _ ↦ Finset.univ) :=
  isViableCoalitions_iff.mpr ⟨fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; decide,
    fun r hr s hs hrs ↦ absurd ((Finset.mem_singleton.mp hr).trans
      (Finset.mem_singleton.mp hs).symm) hrs⟩

private lemma example1_root_adj :
    ∀ b ∈ (Finset.univ : Finset (Fin 4)), b ≠ 0 → example1Graph.Adj 0 b := fun b _ hb ↦
  (example1Graph_adj 0 b).mpr
    ⟨hb.symm, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)⟩

/-- Joint non-vacuity on the four-node micro-grid network: `{0}` and `{1, 2, 3}` partition
`Fin 4`, satisfy covering and viability, and yield `ν(Finset.univ) = 120`. -/
theorem example1_microgridGame_univ_eq_120 :
    IsRetailerConsumerPartition ({0} : Finset (Fin 4)) {1, 2, 3} ∧
      IsCoalitionCovering ({0} : Finset (Fin 4)) (fun _ ↦ Finset.univ) ∧
      IsViableCoalitions ({0} : Finset (Fin 4)) (fun _ ↦ Finset.univ) ∧
      microgridGame ({0} : Finset (Fin 4)) (fun _ ↦ example1Graph) (fun _ ↦ example1Weight)
        Finset.univ = 120 := by
  refine ⟨isRetailerConsumerPartition_iff.mpr ⟨by decide, by decide⟩,
    example1_covering, example1_viable, ?_⟩
  rw [microgridGame_apply_of_viable ({0} : Finset (Fin 4)) (fun _ ↦ example1Graph)
    (fun _ ↦ example1Weight) (Finset.mem_singleton_self 0) (by decide),
    show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide, example1_mcstCost_eq_150,
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
  simp only [example1Weight_apply]; norm_num

/-- Permutational convexity of the consumer-set rooted MCST cost game on the four-node example. -/
theorem example1_isPermutationallyConvexCost :
    GameTheory.IsPermutationallyConvexCost
      ((retailerCostNetwork (fun _ : Fin 4 ↦ example1Graph)
        (fun _ : Fin 4 ↦ Finset.univ) 0).rootedMcstCost
        (retailerInducedWeight (fun _ : Fin 4 ↦ example1Weight)
          (fun _ : Fin 4 ↦ Finset.univ) 0)
        ⟨0, Finset.mem_coe.mpr (Finset.mem_univ 0)⟩) :=
  retailerMCST_isPermutationallyConvexCost (fun _ ↦ example1Graph) (fun _ ↦ example1Weight)
    example1_covering example1_viable (Finset.mem_singleton_self 0) example1_root_adj

/-- Cost core nonemptiness for the consumer-set rooted MCST game on the four-node example. -/
theorem example1_costCore_nonempty :
    (GameTheory.costCore
      ((retailerCostNetwork (fun _ : Fin 4 ↦ example1Graph)
        (fun _ : Fin 4 ↦ Finset.univ) 0).rootedMcstCost
        (retailerInducedWeight (fun _ : Fin 4 ↦ example1Weight)
          (fun _ : Fin 4 ↦ Finset.univ) 0)
        ⟨0, Finset.mem_coe.mpr (Finset.mem_univ 0)⟩)).Nonempty :=
  retailerMCST_costCore_nonempty (fun _ ↦ example1Graph) (fun _ ↦ example1Weight)
    example1_covering example1_viable (Finset.mem_singleton_self 0) example1_root_adj

/-- Nonemptiness of the core of `retailerSavingsGame` on the four-node example. -/
theorem example1_savingsGame_core_nonempty :
    (retailerSavingsGame (fun _ : Fin 4 ↦ example1Graph)
      (fun _ : Fin 4 ↦ example1Weight) (fun _ : Fin 4 ↦ Finset.univ) 0).core.Nonempty :=
  retailerSavingsGame_core_nonempty (fun _ ↦ example1Graph) (fun _ ↦ example1Weight)
    example1_covering example1_viable (Finset.mem_singleton_self 0) example1_root_adj

/-- Nonnegativity and efficiency (`sum = 120`) of Shapley subsidies on the four-node example. -/
theorem example1_shapley_nonneg :
    (∀ b : {v : ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) // v.1 ≠ 0},
      0 ≤ retailerShapleySubsidy (fun _ : Fin 4 ↦ example1Graph)
        (fun _ : Fin 4 ↦ example1Weight) (fun _ : Fin 4 ↦ Finset.univ) 0 b) ∧
    (∑ b : {v : ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) // v.1 ≠ 0},
      retailerShapleySubsidy (fun _ : Fin 4 ↦ example1Graph)
        (fun _ : Fin 4 ↦ example1Weight) (fun _ : Fin 4 ↦ Finset.univ) 0 b) = 120 := by
  refine ⟨retailerShapleySubsidy_nonneg (fun _ ↦ example1Graph) (fun _ ↦ example1Weight)
    (fun _ ↦ Finset.univ) 0 example1_root_adj, ?_⟩
  rw [sum_retailerShapleySubsidy (fun _ ↦ example1Graph) (fun _ ↦ example1Weight)
    example1_viable (Finset.mem_singleton_self 0)]
  exact example1_microgridGame_univ_eq_120.2.2.2

end Example1Verification

end Papers.arxiv_2407_10144
