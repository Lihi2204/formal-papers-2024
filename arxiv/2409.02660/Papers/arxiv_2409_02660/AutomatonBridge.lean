module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.DomainAttraction
public import Papers.arxiv_2409_02660.GameGraph

import Mathlib.Probability.Independence.InfinitePi

/-!
# Bridge Between Turn-Based Game-Graphs and Alternating Cellular Automata

Formalizes the bridge theorems from Sections 1.3, 2.3, 2.5, and 2.7 of Cardona-Tobón–Sturm–Swart
(`arXiv:2409.02660`): optimal real-valued minimax payout (`\eqref{out}`, L659–663), genealogy
embeddings and deterministic CA representations, probabilistic representations (`\eqref{Pcell}`,
`\eqref{PU}`), column-map representations (`\eqref{PFi}`), and Bob-starts spin-flip duality
(L955, L1197).

## Main declarations

- `Papers.arxiv_2409_02660.GameGraph.evalExtendReal`,
  `Papers.arxiv_2409_02660.GameGraph.evalExtendReal_le_iff`,
  `Papers.arxiv_2409_02660.GameGraph.evalExtendReal_root_eq_sup_inf`
- `Papers.arxiv_2409_02660.binVal`, `Papers.arxiv_2409_02660.binVal_inj_of_length_eq`,
  `Papers.arxiv_2409_02660.leafToGridAB`, `Papers.arxiv_2409_02660.leafToGridAb`,
  `Papers.arxiv_2409_02660.leafToGridaB`, `Papers.arxiv_2409_02660.leafToGridab`
- `Papers.arxiv_2409_02660.caAB_eq_booleanFn`, `Papers.arxiv_2409_02660.caAb_eq_booleanFn`,
  `Papers.arxiv_2409_02660.caaB_eq_booleanFn`, `Papers.arxiv_2409_02660.caab_eq_booleanFn`
- `Papers.arxiv_2409_02660.caUAB_eq_evalExtendReal`,
  `Papers.arxiv_2409_02660.caUAb_eq_evalExtendReal`,
  `Papers.arxiv_2409_02660.caUaB_eq_evalExtendReal`,
  `Papers.arxiv_2409_02660.caUab_eq_evalExtendReal`
- `Papers.arxiv_2409_02660.probAB_eq_caAB`, `Papers.arxiv_2409_02660.probAb_eq_caAb`,
  `Papers.arxiv_2409_02660.probaB_eq_caaB`, `Papers.arxiv_2409_02660.probab_eq_caab`
- `Papers.arxiv_2409_02660.uniformIccProdMeasure`,
  `Papers.arxiv_2409_02660.map_threshold_uniformIccProdMeasure`,
  `Papers.arxiv_2409_02660.probAB_eq_caUAB`, `Papers.arxiv_2409_02660.probAb_eq_caUAb`,
  `Papers.arxiv_2409_02660.probaB_eq_caUaB`, `Papers.arxiv_2409_02660.probab_eq_caUab`
- `Papers.arxiv_2409_02660.probAb_eq_meanCol_iterate`,
  `Papers.arxiv_2409_02660.probaB_eq_one_sub_meanCol_iterate`
- `Papers.arxiv_2409_02660.ltimesSwapEquiv`,
  `Papers.arxiv_2409_02660.probaB_eq_aliceWinProbAb'`,
  `Papers.arxiv_2409_02660.probab_eq_aliceWinProbab'`

## Source correspondence

- `minmax.tex` §§1.3, 2.3, 2.5, 2.7 (`\eqref{Pcell}`,
  `\eqref{PU}`, `\eqref{out}`, `\eqref{PFi}`, L574–576, L626–629, L659–663, L955, L1197,
  L1372–1377).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open MeasureTheory ProbabilityTheory

/-! ### Optimal Minimax Payout (`\eqref{out}`, L659–663) -/

namespace GameGraph

section RealMinimax

variable {V : Type*} (G : GameGraph V)

/-- Every pure strategy space `G.Strategy p` is nonempty because every interior vertex has at
least one outgoing move. -/
instance instNonemptyStrategy (p : Player) : Nonempty (G.Strategy p) :=
  ⟨fun v ↦ ⟨Classical.choose v.2.1, Classical.choose_spec v.2.1⟩⟩

variable [hG : IsGameGraph G]

/-- Every pure strategy space `G.Strategy p` on a finite acyclic game-graph is finite. -/
instance instFintypeStrategy (p : Player) : Fintype (G.Strategy p) :=
  have := G.finite_strategy p
  Fintype.ofFinite (G.Strategy p)

/-- Real-valued backward-induction minimax evaluation on a game-graph `G`: at Alice nodes taking
the finite maximum (`Finset.sup'`) over outgoing neighbors, and at Bob nodes taking the finite
minimum (`Finset.inf'`) over outgoing neighbors. -/
def evalExtendReal (u : G.boundary → ℝ) : V → ℝ :=
  WellFounded.fix (wellFounded_flip G) fun v rec ↦ by
    classical
    exact if hv : v ∈ G.boundary then u ⟨v, hv⟩
    else
      have hvInt : v ∈ G.interior := (G.not_mem_boundary_iff_mem_interior).mp hv
      have : Finite {w : V // G.graph.Adj v w} := by
        have := hG.finite
        exact Subtype.finite
      let _ : Fintype {w : V // G.graph.Adj v w} := Fintype.ofFinite _
      have hNe : (Finset.univ : Finset {w : V // G.graph.Adj v w}).Nonempty := by
        obtain ⟨w, hw⟩ := hvInt
        exact ⟨⟨w, hw⟩, Finset.mem_univ _⟩
      match G.turn v with
      | .alice => Finset.univ.sup' hNe fun w ↦ rec w.1 w.2
      | .bob => Finset.univ.inf' hNe fun w ↦ rec w.1 w.2

@[simp] lemma evalExtendReal_boundary (u : G.boundary → ℝ) {v : V} (hv : v ∈ G.boundary) :
    G.evalExtendReal u v = u ⟨v, hv⟩ := by
  classical
  rw [evalExtendReal, WellFounded.fix_eq]
  simp [hv]

lemma evalExtendReal_alice_le_iff (u : G.boundary → ℝ) {v : V} (hv : v ∈ G.interior)
    (ht : G.turn v = .alice) (p : ℝ) :
    G.evalExtendReal u v ≤ p ↔ ∀ w, G.graph.Adj v w → G.evalExtendReal u w ≤ p := by
  classical
  have hnb : v ∉ G.boundary := (G.not_mem_boundary_iff_mem_interior).mpr hv
  rw [evalExtendReal, WellFounded.fix_eq]
  simp only [hnb, ↓reduceDIte, ht, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    Subtype.forall]

lemma evalExtendReal_bob_le_iff (u : G.boundary → ℝ) {v : V} (hv : v ∈ G.interior)
    (ht : G.turn v = .bob) (p : ℝ) :
    G.evalExtendReal u v ≤ p ↔ ∃ w, G.graph.Adj v w ∧ G.evalExtendReal u w ≤ p := by
  classical
  have hnb : v ∉ G.boundary := (G.not_mem_boundary_iff_mem_interior).mpr hv
  rw [evalExtendReal, WellFounded.fix_eq]
  simp only [hnb, ↓reduceDIte, ht, Finset.inf'_le_iff, Finset.mem_univ, true_and, Subtype.exists]
  simp_rw [exists_prop]

/-- Threshold characterization of `GameGraph.evalExtendReal`: `evalExtendReal u v ≤ p` holds iff
the Boolean minimax evaluation of the thresholded boundary assignment `w ↦ decide (u w ≤ p)` is
`true` at `v`. -/
theorem evalExtendReal_le_iff (u : G.boundary → ℝ) (v : V) (p : ℝ) :
    G.evalExtendReal u v ≤ p ↔ G.evalExtend (fun w ↦ decide (u w ≤ p)) v = true := by
  induction v using (wellFounded_flip G).induction with
  | h v ih =>
    by_cases hv : v ∈ G.boundary
    · rw [G.evalExtendReal_boundary u hv, G.evalExtend_boundary _ hv]
      simp
    · have hvInt : v ∈ G.interior := (G.not_mem_boundary_iff_mem_interior).mp hv
      cases ht : G.turn v
      · rw [G.evalExtendReal_alice_le_iff u hvInt ht p,
          G.evalExtend_alice_eq_true_iff _ hvInt ht]
        exact forall₂_congr fun w hvw ↦ ih w hvw
      · rw [G.evalExtendReal_bob_le_iff u hvInt ht p,
          G.evalExtend_bob_eq_true_iff _ hvInt ht]
        exact exists_congr fun w ↦ and_congr_right fun hvw ↦ ih w hvw

/-- **Optimal minimax payout** (`\eqref{out}`, `minmax.tex` L659–663): the backward-induction
evaluation at `G.root` equals $\sup_{\sigma_1 \in \Sigma_1} \inf_{\sigma_2 \in \Sigma_2}
u(o(\sigma_1, \sigma_2))$. -/
theorem evalExtendReal_root_eq_sup_inf (u : G.boundary → ℝ) :
    G.evalExtendReal u G.root =
      Finset.univ.sup' Finset.univ_nonempty fun σ₁ : G.AliceStrategy ↦
        Finset.univ.inf' Finset.univ_nonempty fun σ₂ : G.BobStrategy ↦
          u (G.outcome σ₁ σ₂) := by
  let rhs : ℝ := Finset.univ.sup' Finset.univ_nonempty fun σ₁ : G.AliceStrategy ↦
    Finset.univ.inf' Finset.univ_nonempty fun σ₂ : G.BobStrategy ↦ u (G.outcome σ₁ σ₂)
  have hLe : ∀ p : ℝ, G.evalExtendReal u G.root ≤ p ↔ rhs ≤ p := fun p ↦ by
    rw [G.evalExtendReal_le_iff u G.root p, ← G.booleanFn_def]
    have hDet := not_congr (G.alice_winning_iff_booleanFn_eq_false (fun w ↦ decide (u w ≤ p)))
    simp only [Bool.not_eq_false] at hDet
    rw [← hDet]
    simp only [rhs, Finset.sup'_le_iff, Finset.inf'_le_iff, Finset.mem_univ, true_and,
      forall_true_left, not_exists, not_forall, Bool.not_eq_false, decide_eq_true_eq]
  exact le_antisymm ((hLe rhs).mpr le_rfl) ((hLe (G.evalExtendReal u G.root)).mp le_rfl)

end RealMinimax

end GameGraph

/-! ### Genealogy Embeddings and Deterministic CA Identities -/

section Genealogy

/-- Big-endian binary value of a word over `Fin 2`. -/
def binVal : List (Fin 2) → ℕ :=
  List.foldl (fun acc b ↦ 2 * acc + b.1) 0

lemma binVal_def (w : List (Fin 2)) :
    binVal w = List.foldl (fun acc b ↦ 2 * acc + b.1) 0 w := rfl

@[simp] lemma binVal_nil : binVal [] = 0 := rfl

@[simp] lemma binVal_append_singleton (w : List (Fin 2)) (c : Fin 2) :
    binVal (w ++ [c]) = 2 * binVal w + c.1 := by
  simp [binVal_def, List.foldl_append]

/-- Binary representation `binVal` is injective on equal-length words over `Fin 2`. -/
theorem binVal_inj_of_length_eq :
    ∀ {u v : List (Fin 2)}, u.length = v.length → binVal u = binVal v → u = v := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v hLen _
    exact (List.length_eq_zero_iff.mp hLen.symm).symm
  | append_singleton u' c ih =>
    intro v hLen hVal
    induction v using List.reverseRecOn with
    | nil => simp at hLen
    | append_singleton v' d _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hLen
      simp only [binVal_append_singleton] at hVal
      have hc2 : c.1 < 2 := c.2
      have hd2 : d.1 < 2 := d.2
      have hValEq : binVal u' = binVal v' := by omega
      have hCEq : c = d := Fin.ext (by omega)
      rw [ih hLen hValEq, hCEq]

private lemma ltimes_boundary_depths {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] (n : ℕ)
    (v : ((D₁.ltimes D₂).truncateGraph (2 * n)).boundary) :
    D₁.depth v.1.1.1.1 = n ∧ D₂.depth v.1.1.1.2 = n := by
  have hD : (D₁.ltimes D₂).depth v.1.1 = 2 * n :=
    ((D₁.ltimes D₂).mem_boundary_truncateGraph_iff (2 * n) v.1).mp v.2
  rw [DecisionGraph.ltimes_depth] at hD
  rcases v.1.1.2 with hEq | hSucc <;> omega

private lemma grid_layer_inj {n : ℕ} {a b : ℕ × ℕ} (ha : gridGraph.depth a = n)
    (hb : gridGraph.depth b = n) (hSnd : a.2 = b.2) : a = b := by
  rw [gridGraph_depth] at ha hb
  exact Prod.ext (by omega) hSnd

/-- Injective genealogy embedding $\partial G_{2n}(\mathbb{T} \ltimes \mathbb{T}) \hookrightarrow
\mathbb{N}^2$. -/
def leafToGridAB (n : ℕ) : (gameAB n).boundary ↪ ℕ × ℕ where
  toFun v := (binVal v.1.1.1.1, binVal v.1.1.1.2)
  inj' v₁ v₂ h := by
    have h1 := ltimes_boundary_depths binTreeGraph binTreeGraph n v₁
    have h2 := ltimes_boundary_depths binTreeGraph binTreeGraph n v₂
    simp only [binTreeGraph_depth] at h1 h2
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext
      (binVal_inj_of_length_eq (h1.1.trans h2.1.symm) (Prod.ext_iff.mp h).1)
      (binVal_inj_of_length_eq (h1.2.trans h2.2.symm) (Prod.ext_iff.mp h).2))))

/-- Injective genealogy embedding $\partial G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2) \hookrightarrow
\mathbb{N}^2$. -/
def leafToGridAb (n : ℕ) : (gameAb n).boundary ↪ ℕ × ℕ where
  toFun v := (binVal v.1.1.1.1, v.1.1.1.2.2)
  inj' v₁ v₂ h := by
    have h1 := ltimes_boundary_depths binTreeGraph gridGraph n v₁
    have h2 := ltimes_boundary_depths binTreeGraph gridGraph n v₂
    simp only [binTreeGraph_depth] at h1 h2
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext
      (binVal_inj_of_length_eq (h1.1.trans h2.1.symm) (Prod.ext_iff.mp h).1)
      (grid_layer_inj h1.2 h2.2 (Prod.ext_iff.mp h).2))))

/-- Injective genealogy embedding $\partial G_{2n}(\mathbb{N}^2 \ltimes \mathbb{T}) \hookrightarrow
\mathbb{N}^2$. -/
def leafToGridaB (n : ℕ) : (gameaB n).boundary ↪ ℕ × ℕ where
  toFun v := (v.1.1.1.1.2, binVal v.1.1.1.2)
  inj' v₁ v₂ h := by
    have h1 := ltimes_boundary_depths gridGraph binTreeGraph n v₁
    have h2 := ltimes_boundary_depths gridGraph binTreeGraph n v₂
    simp only [binTreeGraph_depth] at h1 h2
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext
      (grid_layer_inj h1.1 h2.1 (Prod.ext_iff.mp h).1)
      (binVal_inj_of_length_eq (h1.2.trans h2.2.symm) (Prod.ext_iff.mp h).2))))

/-- Injective genealogy embedding
$\partial G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2) \hookrightarrow \mathbb{N}^2$. -/
def leafToGridab (n : ℕ) : (gameab n).boundary ↪ ℕ × ℕ where
  toFun v := (v.1.1.1.1.2, v.1.1.1.2.2)
  inj' v₁ v₂ h := by
    have h1 := ltimes_boundary_depths gridGraph gridGraph n v₁
    have h2 := ltimes_boundary_depths gridGraph gridGraph n v₂
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext
      (grid_layer_inj h1.1 h2.1 (Prod.ext_iff.mp h).1)
      (grid_layer_inj h1.2 h2.2 (Prod.ext_iff.mp h).2))))

@[simp] lemma leafToGridAB_apply (n : ℕ) (v : (gameAB n).boundary) :
    leafToGridAB n v = (binVal v.1.1.1.1, binVal v.1.1.1.2) := rfl

@[simp] lemma leafToGridAb_apply (n : ℕ) (v : (gameAb n).boundary) :
    leafToGridAb n v = (binVal v.1.1.1.1, v.1.1.1.2.2) := rfl

@[simp] lemma leafToGridaB_apply (n : ℕ) (v : (gameaB n).boundary) :
    leafToGridaB n v = (v.1.1.1.1.2, binVal v.1.1.1.2) := rfl

@[simp] lemma leafToGridab_apply (n : ℕ) (v : (gameab n).boundary) :
    leafToGridab n v = (v.1.1.1.1.2, v.1.1.1.2.2) := rfl

private def ltimesVertMk {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    (a : α) (b : β) (h : D₁.depth a = D₂.depth b ∨ D₁.depth a = D₂.depth b + 1) :
    DecisionGraph.LtimesVert D₁ D₂ := ⟨(a, b), h⟩

private lemma ltimesVertMk_depth {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] (a : α) (b : β)
    (h : D₁.depth a = D₂.depth b ∨ D₁.depth a = D₂.depth b + 1) :
    (D₁.ltimes D₂).depth (ltimesVertMk D₁ D₂ a b h) = D₁.depth a + D₂.depth b :=
  DecisionGraph.ltimes_depth D₁ D₂ _

private lemma truncateGraph_turn_eq_alice {α : Type*} (D : DecisionGraph α)
    [IsDecisionGraph D] {n : ℕ} (v : D.LeDepth n) (h : D.depth v.1 % 2 = 0) :
    (D.truncateGraph n).turn v = .alice := by
  rw [DecisionGraph.truncateGraph_turn, ite_eq_left_iff]
  exact fun hc ↦ absurd h hc

private lemma truncateGraph_turn_eq_bob {α : Type*} (D : DecisionGraph α)
    [IsDecisionGraph D] {n : ℕ} (v : D.LeDepth n) (h : D.depth v.1 % 2 ≠ 0) :
    (D.truncateGraph n).turn v = .bob := by
  rw [DecisionGraph.truncateGraph_turn, ite_eq_right_iff]
  exact fun hc ↦ absurd hc h

private lemma evalExtend_ltimes_bob_step {α β : Type*} (D₁ : DecisionGraph α)
    (D₂ : DecisionGraph β) [h₁ : IsDecisionGraph D₁] [h₂ : IsDecisionGraph D₂]
    {n m : ℕ} (hm : m < n) (x : ((D₁.ltimes D₂).truncateGraph (2 * n)).boundary → Bool)
    (v1 : (D₁.ltimes D₂).LeDepth (2 * n)) (ha' : D₁.depth v1.1.1.1 = m + 1)
    (hb : D₂.depth v1.1.1.2 = m) :
    ((D₁.ltimes D₂).truncateGraph (2 * n)).evalExtend x v1 = true ↔
      ∃ (b' : β) (hbb' : D₂.graph.Adj v1.1.1.2 b'),
        ((D₁.ltimes D₂).truncateGraph (2 * n)).evalExtend x
          ⟨ltimesVertMk D₁ D₂ v1.1.1.1 b'
              (Or.inl (by rw [ha', h₂.depth_adj hbb', hb])),
            by rw [ltimesVertMk_depth, ha', h₂.depth_adj hbb', hb]; omega⟩ = true := by
  let G := (D₁.ltimes D₂).truncateGraph (2 * n)
  have hv1NotB : v1 ∉ G.boundary := by
    rw [(D₁.ltimes D₂).mem_boundary_truncateGraph_iff (2 * n) v1, DecisionGraph.ltimes_depth,
      ha', hb]
    omega
  have hv1Int : v1 ∈ G.interior := (G.not_mem_boundary_iff_mem_interior).mp hv1NotB
  have hv1Turn : G.turn v1 = .bob := truncateGraph_turn_eq_bob _ v1 (by
    rw [DecisionGraph.ltimes_depth, ha', hb]; omega)
  rw [G.evalExtend_bob_eq_true_iff x hv1Int hv1Turn]
  constructor
  · rintro ⟨v2, hAdj2, hv2Eval⟩
    simp only [G, DecisionGraph.truncateGraph_adj, DecisionGraph.ltimes_adj] at hAdj2
    rcases hAdj2 with ⟨hEq, _, _⟩ | ⟨_, haEq, hbb'⟩
    · omega
    · refine ⟨v2.1.1.2, hbb', ?_⟩
      have hv2Eq : (⟨ltimesVertMk D₁ D₂ v1.1.1.1 v2.1.1.2
          (Or.inl (by rw [ha', h₂.depth_adj hbb', hb])),
          by rw [ltimesVertMk_depth, ha', h₂.depth_adj hbb', hb]; omega⟩ :
          (D₁.ltimes D₂).LeDepth (2 * n)) = v2 := by
        apply Subtype.ext; apply Subtype.ext; exact Prod.ext haEq rfl
      rwa [hv2Eq]
  · rintro ⟨b', hbb', hv2Eval⟩
    refine ⟨_, ?_, hv2Eval⟩
    simp only [G, DecisionGraph.truncateGraph_adj]
    exact (DecisionGraph.ltimes_adj D₁ D₂ v1 _).mpr (Or.inr ⟨by rw [ha', hb], rfl, hbb'⟩)

private lemma evalExtend_ltimes_two_step {α β : Type*} (D₁ : DecisionGraph α)
    (D₂ : DecisionGraph β) [h₁ : IsDecisionGraph D₁] [h₂ : IsDecisionGraph D₂]
    {n m : ℕ} (hm : m < n) (x : ((D₁.ltimes D₂).truncateGraph (2 * n)).boundary → Bool)
    (a : α) (b : β) (ha : D₁.depth a = m) (hb : D₂.depth b = m) :
    let G := (D₁.ltimes D₂).truncateGraph (2 * n)
    let v : (D₁.ltimes D₂).LeDepth (2 * n) :=
      ⟨ltimesVertMk D₁ D₂ a b (Or.inl (ha.trans hb.symm)),
        by rw [ltimesVertMk_depth, ha, hb]; omega⟩
    G.evalExtend x v = true ↔
      ∀ (a' : α) (haa' : D₁.graph.Adj a a'),
        ∃ (b' : β) (hbb' : D₂.graph.Adj b b'),
          G.evalExtend x
            ⟨ltimesVertMk D₁ D₂ a' b'
                (Or.inl (by rw [h₁.depth_adj haa', h₂.depth_adj hbb', ha, hb])),
              by rw [ltimesVertMk_depth, h₁.depth_adj haa', h₂.depth_adj hbb', ha, hb]
                 omega⟩ = true := by
  intro G v
  have hvNotB : v ∉ G.boundary := by
    rw [(D₁.ltimes D₂).mem_boundary_truncateGraph_iff (2 * n) v]
    change (D₁.ltimes D₂).depth (ltimesVertMk D₁ D₂ a b _) ≠ 2 * n
    rw [ltimesVertMk_depth, ha, hb]; omega
  have hvInt : v ∈ G.interior := (G.not_mem_boundary_iff_mem_interior).mp hvNotB
  have hvTurn : G.turn v = .alice := truncateGraph_turn_eq_alice _ v (by
    change (D₁.ltimes D₂).depth (ltimesVertMk D₁ D₂ a b _) % 2 = 0
    rw [ltimesVertMk_depth, ha, hb]; omega)
  rw [G.evalExtend_alice_eq_true_iff x hvInt hvTurn]
  constructor
  · intro hAll a' haa'
    have hD1 : D₁.depth a' = m + 1 := by rw [h₁.depth_adj haa', ha]
    let v1 : (D₁.ltimes D₂).LeDepth (2 * n) :=
      ⟨ltimesVertMk D₁ D₂ a' b (Or.inr (by rw [hD1, hb])),
        by rw [ltimesVertMk_depth, hD1, hb]; omega⟩
    have hAdj1 : G.graph.Adj v v1 := by
      simp only [G, DecisionGraph.truncateGraph_adj, DecisionGraph.ltimes_adj]
      exact Or.inl ⟨ha.trans hb.symm, haa', rfl⟩
    exact (evalExtend_ltimes_bob_step D₁ D₂ hm x v1 hD1 hb).mp (hAll v1 hAdj1)
  · intro hAll v1 hAdj1
    simp only [G, DecisionGraph.truncateGraph_adj, DecisionGraph.ltimes_adj] at hAdj1
    rcases hAdj1 with ⟨_, haa', hbEq⟩ | ⟨hS, _, _⟩
    · change D₁.graph.Adj a v1.1.1.1 at haa'
      change b = v1.1.1.2 at hbEq
      have hD1 : D₁.depth v1.1.1.1 = m + 1 := by rw [h₁.depth_adj haa', ha]
      refine (evalExtend_ltimes_bob_step D₁ D₂ hm x v1 hD1 (hbEq ▸ hb)).mpr ?_
      obtain ⟨b', hbb', hEval⟩ := hAll v1.1.1.1 haa'
      exact ⟨b', hbEq ▸ hbb', hEval⟩
    · change D₁.depth a = D₂.depth b + 1 at hS; omega

private lemma caEvol_ltimes_eq_evalExtend {α β : Type*} (D₁ : DecisionGraph α)
    (D₂ : DecisionGraph β) [h₁ : IsDecisionGraph D₁] [h₂ : IsDecisionGraph D₂]
    (c₁ : α → ℕ) (s₁ : ℕ → Fin 2 → ℕ) (mv₁ : α → Fin 2 → α)
    (hc1Root : c₁ D₁.root = 0)
    (hc1Step : ∀ a k, c₁ (mv₁ a k) = s₁ (c₁ a) k)
    (hAdj1 : ∀ a a', D₁.graph.Adj a a' ↔ ∃ k : Fin 2, a' = mv₁ a k)
    (c₂ : β → ℕ) (s₂ : ℕ → Fin 2 → ℕ) (mv₂ : β → Fin 2 → β)
    (hc2Root : c₂ D₂.root = 0)
    (hc2Step : ∀ b k, c₂ (mv₂ b k) = s₂ (c₂ b) k)
    (hAdj2 : ∀ b b', D₂.graph.Adj b b' ↔ ∃ k : Fin 2, b' = mv₂ b k)
    (ruleEven ruleOdd : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool))
    (hEven : ∀ y i j, ruleEven y (i, j) = (y (s₁ i 0, j) && y (s₁ i 1, j)))
    (hOdd : ∀ y i j, ruleOdd y (i, j) = (y (i, s₂ j 0) || y (i, s₂ j 1)))
    (n : ℕ) (emb : ((D₁.ltimes D₂).truncateGraph (2 * n)).boundary → ℕ × ℕ)
    (hEmb : ∀ v, emb v = (c₁ v.1.1.1.1, c₂ v.1.1.1.2))
    (x : ℕ × ℕ → Bool) :
    caEvol ruleEven ruleOdd (2 * n) x (0, 0) =
      ((D₁.ltimes D₂).truncateGraph (2 * n)).booleanFn (x ∘ emb) := by
  let G := (D₁.ltimes D₂).truncateGraph (2 * n)
  suffices hMain : ∀ (k : ℕ) (hk : k ≤ n) (a : α) (b : β)
      (ha : D₁.depth a = n - k) (hb : D₂.depth b = n - k),
      caEvol ruleEven ruleOdd (2 * k) x (c₁ a, c₂ b) =
        G.evalExtend (x ∘ emb)
          ⟨ltimesVertMk D₁ D₂ a b (Or.inl (ha.trans hb.symm)),
            by rw [ltimesVertMk_depth, ha, hb]; omega⟩ by
    have hRoot := hMain n le_rfl D₁.root D₂.root
      (by rw [h₁.depth_root, Nat.sub_self]) (by rw [h₂.depth_root, Nat.sub_self])
    rw [hc1Root, hc2Root] at hRoot
    have hRootEq : (⟨ltimesVertMk D₁ D₂ D₁.root D₂.root
        (Or.inl (by rw [h₁.depth_root, h₂.depth_root])),
        by rw [ltimesVertMk_depth, h₁.depth_root, h₂.depth_root]; exact Nat.zero_le _⟩ :
        (D₁.ltimes D₂).LeDepth (2 * n)) = G.root := by
      apply Subtype.ext; apply Subtype.ext; rfl
    rwa [hRootEq, ← GameGraph.booleanFn_def] at hRoot
  intro k
  induction k with
  | zero =>
    intro hk a b ha hb
    simp only [Nat.sub_zero] at ha hb
    have hvB : (⟨ltimesVertMk D₁ D₂ a b (Or.inl (ha.trans hb.symm)),
        by rw [ltimesVertMk_depth, ha, hb]; omega⟩ : (D₁.ltimes D₂).LeDepth (2 * n)) ∈
        G.boundary := by
      rw [(D₁.ltimes D₂).mem_boundary_truncateGraph_iff (2 * n)]
      rw [ltimesVertMk_depth, ha, hb]; omega
    rw [caEvol_zero, G.evalExtend_boundary (x ∘ emb) hvB]
    change x (c₁ a, c₂ b) = x (emb _)
    rw [hEmb]
    rfl
  | succ k ih =>
    intro hk a b ha hb
    have hlt : n - (k + 1) < n := by omega
    rw [Bool.eq_iff_iff]
    have hStep := evalExtend_ltimes_two_step D₁ D₂ hlt (x ∘ emb) a b ha hb
    dsimp only at hStep
    rw [hStep]
    have h2k1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2k2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      caEvol_succ_even _ _ (2 * k + 1) h2k2, caEvol_succ_odd _ _ (2 * k) h2k1,
      hEven, Bool.and_eq_true, hOdd, hOdd, Bool.or_eq_true, Bool.or_eq_true]
    have hLhs : (∀ k₁ : Fin 2, ∃ k₂ : Fin 2,
        caEvol ruleEven ruleOdd (2 * k) x (s₁ (c₁ a) k₁, s₂ (c₂ b) k₂) = true) ↔
        ((caEvol ruleEven ruleOdd (2 * k) x (s₁ (c₁ a) 0, s₂ (c₂ b) 0) = true ∨
          caEvol ruleEven ruleOdd (2 * k) x (s₁ (c₁ a) 0, s₂ (c₂ b) 1) = true) ∧
        (caEvol ruleEven ruleOdd (2 * k) x (s₁ (c₁ a) 1, s₂ (c₂ b) 0) = true ∨
          caEvol ruleEven ruleOdd (2 * k) x (s₁ (c₁ a) 1, s₂ (c₂ b) 1) = true)) := by
      simp only [Fin.forall_fin_two, Fin.exists_fin_two]
    rw [← hLhs]
    have hStepIH : ∀ (k₁ k₂ : Fin 2),
        caEvol ruleEven ruleOdd (2 * k) x (s₁ (c₁ a) k₁, s₂ (c₂ b) k₂) =
          G.evalExtend (x ∘ emb)
            ⟨ltimesVertMk D₁ D₂ (mv₁ a k₁) (mv₂ b k₂)
                (Or.inl (by
                  have hda := h₁.depth_adj ((hAdj1 a (mv₁ a k₁)).mpr ⟨k₁, rfl⟩)
                  have hdb := h₂.depth_adj ((hAdj2 b (mv₂ b k₂)).mpr ⟨k₂, rfl⟩)
                  omega)),
              by have hda := h₁.depth_adj ((hAdj1 a (mv₁ a k₁)).mpr ⟨k₁, rfl⟩)
                 have hdb := h₂.depth_adj ((hAdj2 b (mv₂ b k₂)).mpr ⟨k₂, rfl⟩)
                 rw [ltimesVertMk_depth]; omega⟩ := fun k₁ k₂ ↦ by
      have ha' : D₁.depth (mv₁ a k₁) = n - k := by
        rw [h₁.depth_adj ((hAdj1 a (mv₁ a k₁)).mpr ⟨k₁, rfl⟩), ha]; omega
      have hb' : D₂.depth (mv₂ b k₂) = n - k := by
        rw [h₂.depth_adj ((hAdj2 b (mv₂ b k₂)).mpr ⟨k₂, rfl⟩), hb]; omega
      have hIH := ih (by omega) (mv₁ a k₁) (mv₂ b k₂) ha' hb'
      rwa [hc1Step, hc2Step] at hIH
    constructor
    · intro h a' haa'
      obtain ⟨k₁, rfl⟩ := (hAdj1 a a').mp haa'
      obtain ⟨k₂, hk₂⟩ := h k₁
      exact ⟨mv₂ b k₂, (hAdj2 b (mv₂ b k₂)).mpr ⟨k₂, rfl⟩,
        by rw [← hStepIH k₁ k₂]; exact hk₂⟩
    · intro h k₁
      obtain ⟨b', hbb', hEval⟩ := h (mv₁ a k₁) ((hAdj1 a (mv₁ a k₁)).mpr ⟨k₁, rfl⟩)
      obtain ⟨k₂, rfl⟩ := (hAdj2 b b').mp hbb'
      exact ⟨k₂, by rw [hStepIH k₁ k₂]; exact hEval⟩

private lemma gridStep_snd_eq (p : ℕ × ℕ) (k : Fin 2) : (gridStep p k).2 = p.2 + k.1 := by
  rcases p with ⟨i, j⟩
  fin_cases k <;> simp

/-- Deterministic cellular-automaton representation of $L^{\rm AB}_{2n}$. -/
theorem caAB_eq_booleanFn (n : ℕ) (x : ℕ × ℕ → Bool) :
    caAB (2 * n) x (0, 0) = (gameAB n).booleanFn (x ∘ leafToGridAB n) :=
  caEvol_ltimes_eq_evalExtend binTreeGraph binTreeGraph
    binVal (fun i k ↦ 2 * i + k.1) (fun w k ↦ w ++ [k])
    binVal_nil binVal_append_singleton binTreeGraph_adj
    binVal (fun j k ↦ 2 * j + k.1) (fun w k ↦ w ++ [k])
    binVal_nil binVal_append_singleton binTreeGraph_adj
    stepA stepB
    (fun y i j ↦ stepA_def y i j) (fun y i j ↦ stepB_def y i j)
    n (leafToGridAB n) (fun _ ↦ rfl) x

/-- Deterministic cellular-automaton representation of $L^{\rm Ab}_{2n}$. -/
theorem caAb_eq_booleanFn (n : ℕ) (x : ℕ × ℕ → Bool) :
    caAb (2 * n) x (0, 0) = (gameAb n).booleanFn (x ∘ leafToGridAb n) :=
  caEvol_ltimes_eq_evalExtend binTreeGraph gridGraph
    binVal (fun i k ↦ 2 * i + k.1) (fun w k ↦ w ++ [k])
    binVal_nil binVal_append_singleton binTreeGraph_adj
    Prod.snd (fun j k ↦ j + k.1) gridStep
    rfl gridStep_snd_eq (fun _ _ ↦ gridGraph_adj_iff_exists_gridStep)
    stepA stepb
    (fun y i j ↦ stepA_def y i j) (fun y i j ↦ stepb_def y i j)
    n (leafToGridAb n) (fun _ ↦ rfl) x

/-- Deterministic cellular-automaton representation of $L^{\rm aB}_{2n}$. -/
theorem caaB_eq_booleanFn (n : ℕ) (x : ℕ × ℕ → Bool) :
    caaB (2 * n) x (0, 0) = (gameaB n).booleanFn (x ∘ leafToGridaB n) :=
  caEvol_ltimes_eq_evalExtend gridGraph binTreeGraph
    Prod.snd (fun i k ↦ i + k.1) gridStep
    rfl gridStep_snd_eq (fun _ _ ↦ gridGraph_adj_iff_exists_gridStep)
    binVal (fun j k ↦ 2 * j + k.1) (fun w k ↦ w ++ [k])
    binVal_nil binVal_append_singleton binTreeGraph_adj
    stepa stepB
    (fun y i j ↦ stepa_def y i j) (fun y i j ↦ stepB_def y i j)
    n (leafToGridaB n) (fun _ ↦ rfl) x

/-- Deterministic cellular-automaton representation of $L^{\rm ab}_{2n}$. -/
theorem caab_eq_booleanFn (n : ℕ) (x : ℕ × ℕ → Bool) :
    caab (2 * n) x (0, 0) = (gameab n).booleanFn (x ∘ leafToGridab n) :=
  caEvol_ltimes_eq_evalExtend gridGraph gridGraph
    Prod.snd (fun i k ↦ i + k.1) gridStep
    rfl gridStep_snd_eq (fun _ _ ↦ gridGraph_adj_iff_exists_gridStep)
    Prod.snd (fun j k ↦ j + k.1) gridStep
    rfl gridStep_snd_eq (fun _ _ ↦ gridGraph_adj_iff_exists_gridStep)
    stepa stepb
    (fun y i j ↦ stepa_def y i j) (fun y i j ↦ stepb_def y i j)
    n (leafToGridab n) (fun _ ↦ rfl) x

private lemma caU_eq_evalExtendReal_of_booleanFn {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (emb : G.boundary → ℕ × ℕ) (ca : (ℕ × ℕ → Bool) → Bool)
    (caU : (ℕ × ℕ → ℝ) → ℝ)
    (hThresh : ∀ (u : ℕ × ℕ → ℝ) (p : ℝ),
      caU u ≤ p ↔ ca (fun r ↦ decide (u r ≤ p)) = true)
    (hBool : ∀ (x : ℕ × ℕ → Bool), ca x = G.booleanFn (x ∘ emb))
    (u : ℕ × ℕ → ℝ) :
    caU u = G.evalExtendReal (u ∘ emb) G.root := by
  have hLe : ∀ p : ℝ, caU u ≤ p ↔ G.evalExtendReal (u ∘ emb) G.root ≤ p := fun p ↦ by
    rw [hThresh u p, hBool, G.evalExtendReal_le_iff (u ∘ emb) G.root p, GameGraph.booleanFn_def]
    rfl
  exact le_antisymm ((hLe (G.evalExtendReal (u ∘ emb) G.root)).mpr le_rfl)
    ((hLe (caU u)).mp le_rfl)

/-- Deterministic representation of the coupled cellular automaton `caUAB` as the real minimax
value of `gameAB`. -/
theorem caUAB_eq_evalExtendReal (n : ℕ) (u : ℕ × ℕ → ℝ) :
    caUAB (2 * n) u (0, 0) = (gameAB n).evalExtendReal (u ∘ leafToGridAB n) (gameAB n).root :=
  caU_eq_evalExtendReal_of_booleanFn (gameAB n) (leafToGridAB n) _ _
    (fun v p ↦ (decide_caU_le_eq (2 * n) v p _ (fun _ ↦ by simp) (0, 0)).1)
    (caAB_eq_booleanFn n) u

/-- Deterministic representation of the coupled cellular automaton `caUAb` as the real minimax
value of `gameAb`. -/
theorem caUAb_eq_evalExtendReal (n : ℕ) (u : ℕ × ℕ → ℝ) :
    caUAb (2 * n) u (0, 0) = (gameAb n).evalExtendReal (u ∘ leafToGridAb n) (gameAb n).root :=
  caU_eq_evalExtendReal_of_booleanFn (gameAb n) (leafToGridAb n) _ _
    (fun v p ↦ (decide_caU_le_eq (2 * n) v p _ (fun _ ↦ by simp) (0, 0)).2.1)
    (caAb_eq_booleanFn n) u

/-- Deterministic representation of the coupled cellular automaton `caUaB` as the real minimax
value of `gameaB`. -/
theorem caUaB_eq_evalExtendReal (n : ℕ) (u : ℕ × ℕ → ℝ) :
    caUaB (2 * n) u (0, 0) = (gameaB n).evalExtendReal (u ∘ leafToGridaB n) (gameaB n).root :=
  caU_eq_evalExtendReal_of_booleanFn (gameaB n) (leafToGridaB n) _ _
    (fun v p ↦ (decide_caU_le_eq (2 * n) v p _ (fun _ ↦ by simp) (0, 0)).2.2.1)
    (caaB_eq_booleanFn n) u

/-- Deterministic representation of the coupled cellular automaton `caUab` as the real minimax
value of `gameab`. -/
theorem caUab_eq_evalExtendReal (n : ℕ) (u : ℕ × ℕ → ℝ) :
    caUab (2 * n) u (0, 0) = (gameab n).evalExtendReal (u ∘ leafToGridab n) (gameab n).root :=
  caU_eq_evalExtendReal_of_booleanFn (gameab n) (leafToGridab n) _ _
    (fun v p ↦ (decide_caU_le_eq (2 * n) v p _ (fun _ ↦ by simp) (0, 0)).2.2.2)
    (caab_eq_booleanFn n) u

end Genealogy

/-! ### Probabilistic Representations `\eqref{Pcell}` and `\eqref{PU}` -/

section ProbabilisticBridge

private lemma prob_eq_ca_of_embed {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (e : G.boundary ↪ ℕ × ℕ) (ca : (ℕ × ℕ → Bool) → Bool)
    (hDet : ∀ x : ℕ × ℕ → Bool, ca x = G.booleanFn (x ∘ e)) (p : unitInterval) :
    (bernoulliHomMeasure G.boundary p).real {y | G.booleanFn y = true} =
      (bernoulliHomMeasure (ℕ × ℕ) p).real {x | ca x = true} := by
  have hFin : Finite G.boundary := G.finite_boundary
  have hMeasSet : MeasurableSet {y : G.boundary → Bool | G.booleanFn y = true} := by
    rw [measurableSpace_pi_bool_eq_top]
    exact trivial
  have hMeasPull : Measurable (fun (x : ℕ × ℕ → Bool) (v : G.boundary) ↦ x (e v)) :=
    Measurable.of_eval fun v ↦ measurable_pi_apply (e v)
  have hMap : (bernoulliHomMeasure (ℕ × ℕ) p).map (fun x v ↦ x (e v)) =
      bernoulliHomMeasure G.boundary p := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj e.injective
  have hPre : {x : ℕ × ℕ → Bool | ca x = true} =
      (fun x v ↦ x (e v)) ⁻¹' {y : G.boundary → Bool | G.booleanFn y = true} := by
    ext x
    simp [hDet x, Function.comp_def]
  rw [hPre]
  nth_rw 2 [MeasureTheory.measureReal_def]
  rw [← Measure.map_apply hMeasPull hMeasSet, hMap, ← MeasureTheory.measureReal_def]

/-- Exact cellular-automaton representation `\eqref{Pcell}` (`minmax.tex` L574–576) for
`probAB`. -/
theorem probAB_eq_caAB (n : ℕ) (p : unitInterval) :
    probAB n (p : ℝ) = (bernoulliHomMeasure (ℕ × ℕ) p).real {x | caAB (2 * n) x (0, 0) = true} := by
  rw [probAB_def, Set.projIcc_val]
  exact prob_eq_ca_of_embed (gameAB n) (leafToGridAB n) _ (caAB_eq_booleanFn n) p

/-- Exact cellular-automaton representation `\eqref{Pcell}` (`minmax.tex` L574–576) for
`probAb`. -/
theorem probAb_eq_caAb (n : ℕ) (p : unitInterval) :
    probAb n (p : ℝ) = (bernoulliHomMeasure (ℕ × ℕ) p).real {x | caAb (2 * n) x (0, 0) = true} := by
  rw [probAb_def, Set.projIcc_val]
  exact prob_eq_ca_of_embed (gameAb n) (leafToGridAb n) _ (caAb_eq_booleanFn n) p

/-- Exact cellular-automaton representation `\eqref{Pcell}` (`minmax.tex` L574–576) for
`probaB`. -/
theorem probaB_eq_caaB (n : ℕ) (p : unitInterval) :
    probaB n (p : ℝ) = (bernoulliHomMeasure (ℕ × ℕ) p).real {x | caaB (2 * n) x (0, 0) = true} := by
  rw [probaB_def, Set.projIcc_val]
  exact prob_eq_ca_of_embed (gameaB n) (leafToGridaB n) _ (caaB_eq_booleanFn n) p

/-- Exact cellular-automaton representation `\eqref{Pcell}` (`minmax.tex` L574–576) for
`probab`. -/
theorem probab_eq_caab (n : ℕ) (p : unitInterval) :
    probab n (p : ℝ) = (bernoulliHomMeasure (ℕ × ℕ) p).real {x | caab (2 * n) x (0, 0) = true} := by
  rw [probab_def, Set.projIcc_val]
  exact prob_eq_ca_of_embed (gameab n) (leafToGridab n) _ (caab_eq_booleanFn n) p

/-- Independent product of uniform distributions on `[0, 1]` indexed by `ι`. -/
def uniformIccProdMeasure (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ ↦ Measure.restrict volume (Set.Icc (0 : ℝ) 1))

lemma uniformIccProdMeasure_def (ι : Type*) :
    uniformIccProdMeasure ι =
      Measure.infinitePi (fun _ ↦ Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := rfl

private lemma isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- The uniform `[0, 1]` product measure `uniformIccProdMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureUniformIccProdMeasure (ι : Type*) :
    IsProbabilityMeasure (uniformIccProdMeasure ι) := by
  have := isProbabilityMeasure_restrict_Icc_zero_one
  rw [uniformIccProdMeasure_def]
  infer_instance

private lemma measurable_decide_le (c : ℝ) :
    Measurable (fun r : ℝ ↦ decide (r ≤ c)) := by
  have hEq : (fun r : ℝ ↦ decide (r ≤ c)) = fun r : ℝ ↦ if r ≤ c then true else false := by
    ext r; by_cases hr : r ≤ c <;> simp [hr]
  rw [hEq]
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma map_threshold_Icc (p : unitInterval) :
    (Measure.restrict volume (Set.Icc (0 : ℝ) 1)).map (fun r : ℝ ↦ decide (r ≤ (p : ℝ))) =
      bernoulliMeasure true false p := by
  have hProb : IsProbabilityMeasure (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Icc_zero_one
  have hMeas : Measurable (fun r : ℝ ↦ decide (r ≤ (p : ℝ))) := measurable_decide_le (p : ℝ)
  refine eq_bernoulliMeasure (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
      (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
  · have hUniv : s = Set.univ := Set.eq_univ_of_forall fun b ↦ by cases b <;> assumption
    rw [hUniv, Measure.map_apply hMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · obtain rfl : s = {true} := by ext b; cases b <;> simp [ht, hf]
    have hPre : (fun r : ℝ ↦ decide (r ≤ (p : ℝ))) ⁻¹' {true} = Set.Iic (p : ℝ) := by ext; simp
    have hInter : Set.Iic (p : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (p : ℝ) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans p.2.2⟩⟩
    rw [Measure.map_apply hMeas hs, hPre, Measure.restrict_apply measurableSet_Iic, hInter,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_coe_nnreal p.2.1]
    rfl
  · obtain rfl : s = {false} := by ext b; cases b <;> simp [ht, hf]
    have hPre : (fun r : ℝ ↦ decide (r ≤ (p : ℝ))) ⁻¹' {false} = Set.Ioi (p : ℝ) := by ext; simp
    have hInter : Set.Ioi (p : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (p : ℝ) 1 := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, p.2.1.trans h1.le, h2⟩⟩
    rw [Measure.map_apply hMeas hs, hPre, Measure.restrict_apply measurableSet_Ioi, hInter,
      Real.volume_Ioc, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
    rfl
  · obtain rfl : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    exact measure_empty

/-- Thresholding i.i.d. uniform `[0, 1]` coordinates at level `p` pushes `uniformIccProdMeasure ι`
forward to `bernoulliHomMeasure ι p`. -/
theorem map_threshold_uniformIccProdMeasure (ι : Type*) (p : unitInterval) :
    (uniformIccProdMeasure ι).map (fun u i ↦ decide (u i ≤ (p : ℝ))) =
      bernoulliHomMeasure ι p := by
  have := isProbabilityMeasure_restrict_Icc_zero_one
  rw [uniformIccProdMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_decide_le (p : ℝ))]
  exact congrArg Measure.infinitePi (funext fun _ ↦ map_threshold_Icc p)

private lemma caU_prob_eq_ca_prob (ca : (ℕ × ℕ → Bool) → Bool) (hMeas : Measurable ca)
    (caU : (ℕ × ℕ → ℝ) → ℝ)
    (hThresh : ∀ (u : ℕ × ℕ → ℝ) (r : ℝ), caU u ≤ r ↔ ca (fun q ↦ decide (u q ≤ r)) = true)
    (p : unitInterval) :
    (bernoulliHomMeasure (ℕ × ℕ) p).real {x | ca x = true} =
      (uniformIccProdMeasure (ℕ × ℕ)).real {u | caU u ≤ (p : ℝ)} := by
  have hMeasSet : MeasurableSet {x : ℕ × ℕ → Bool | ca x = true} :=
    (measurableSet_singleton true).preimage hMeas
  have hMeasMap : Measurable (fun (u : ℕ × ℕ → ℝ) (q : ℕ × ℕ) ↦ decide (u q ≤ (p : ℝ))) :=
    Measurable.of_eval fun q ↦ (measurable_decide_le (p : ℝ)).comp (measurable_pi_apply q)
  have hPre : {u : ℕ × ℕ → ℝ | caU u ≤ (p : ℝ)} =
      (fun u q ↦ decide (u q ≤ (p : ℝ))) ⁻¹' {x | ca x = true} := by
    ext u
    exact hThresh u (p : ℝ)
  rw [hPre]
  nth_rw 2 [MeasureTheory.measureReal_def]
  rw [← Measure.map_apply hMeasMap hMeasSet, map_threshold_uniformIccProdMeasure,
    ← MeasureTheory.measureReal_def]

/-- Coupled uniform `[0, 1]` cellular-automaton representation `\eqref{PU}` (`minmax.tex`
L626–629) for `probAB`. -/
theorem probAB_eq_caUAB (n : ℕ) (p : unitInterval) :
    probAB n (p : ℝ) =
      (uniformIccProdMeasure (ℕ × ℕ)).real {u | caUAB (2 * n) u (0, 0) ≤ (p : ℝ)} := by
  rw [probAB_eq_caAB]
  exact caU_prob_eq_ca_prob _ ((measurable_pi_apply (0, 0)).comp (measurable_caAB (2 * n))) _
    (fun u r ↦ (decide_caU_le_eq (2 * n) u r _ (fun _ ↦ by simp) (0, 0)).1) p

/-- Coupled uniform `[0, 1]` cellular-automaton representation `\eqref{PU}` (`minmax.tex`
L626–629) for `probAb`. -/
theorem probAb_eq_caUAb (n : ℕ) (p : unitInterval) :
    probAb n (p : ℝ) =
      (uniformIccProdMeasure (ℕ × ℕ)).real {u | caUAb (2 * n) u (0, 0) ≤ (p : ℝ)} := by
  rw [probAb_eq_caAb]
  exact caU_prob_eq_ca_prob _ ((measurable_pi_apply (0, 0)).comp (measurable_caAb (2 * n))) _
    (fun u r ↦ (decide_caU_le_eq (2 * n) u r _ (fun _ ↦ by simp) (0, 0)).2.1) p

/-- Coupled uniform `[0, 1]` cellular-automaton representation `\eqref{PU}` (`minmax.tex`
L626–629) for `probaB`. -/
theorem probaB_eq_caUaB (n : ℕ) (p : unitInterval) :
    probaB n (p : ℝ) =
      (uniformIccProdMeasure (ℕ × ℕ)).real {u | caUaB (2 * n) u (0, 0) ≤ (p : ℝ)} := by
  rw [probaB_eq_caaB]
  exact caU_prob_eq_ca_prob _ ((measurable_pi_apply (0, 0)).comp (measurable_caaB (2 * n))) _
    (fun u r ↦ (decide_caU_le_eq (2 * n) u r _ (fun _ ↦ by simp) (0, 0)).2.2.1) p

/-- Coupled uniform `[0, 1]` cellular-automaton representation `\eqref{PU}` (`minmax.tex`
L626–629) for `probab`. -/
theorem probab_eq_caUab (n : ℕ) (p : unitInterval) :
    probab n (p : ℝ) =
      (uniformIccProdMeasure (ℕ × ℕ)).real {u | caUab (2 * n) u (0, 0) ≤ (p : ℝ)} := by
  rw [probab_eq_caab]
  exact caU_prob_eq_ca_prob _ ((measurable_pi_apply (0, 0)).comp (measurable_caab (2 * n))) _
    (fun u r ↦ (decide_caU_le_eq (2 * n) u r _ (fun _ ↦ by simp) (0, 0)).2.2.2) p

end ProbabilisticBridge

/-! ### Column-Map Representation `\eqref{PFi}` -/

section ColumnMapBridge

private lemma bernoulliHomMeasure_cols_iIndepFun_and_hasLaw (p : unitInterval) :
    iIndepFun (fun i (x : ℕ × ℕ → Bool) j ↦ x (i, j)) (bernoulliHomMeasure (ℕ × ℕ) p) ∧
      ∀ i : ℕ, HasLaw (fun (x : ℕ × ℕ → Bool) j ↦ x (i, j)) (prodCol p : Measure (ℕ → Bool))
        (bernoulliHomMeasure (ℕ × ℕ) p) := by
  let Y : ℕ → (ℕ × ℕ → Bool) → (ℕ → Bool) := fun i x j ↦ x (i, j)
  have hMeasY : ∀ i : ℕ, Measurable (Y i) := fun i ↦
    Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
  have hLaw : ∀ i : ℕ, HasLaw (Y i) (prodCol p : Measure (ℕ → Bool))
      (bernoulliHomMeasure (ℕ × ℕ) p) := fun i ↦ by
    refine ⟨(hMeasY i).aemeasurable, ?_⟩
    change (bernoulliHomMeasure (ℕ × ℕ) p).map (fun x j ↦ x (i, j)) = _
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def, prodCol_def, ProbabilityMeasure.coe_mk,
      bernoulliHomMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2
  refine ⟨?_, hLaw⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hMeasY]
  have hCurry : (fun (x : ℕ × ℕ → Bool) i ↦ Y i x) =
      MeasurableEquiv.curry ℕ ℕ Bool := rfl
  rw [hCurry, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_map_curry (fun (_ _ : ℕ) ↦ bernoulliMeasure true false p)]
  exact congrArg Measure.infinitePi (funext fun i ↦ (hLaw i).map_eq.symm)

/-- Column-map representation `\eqref{PFi}` (`minmax.tex` L1372–1377) for `probAb`:
$P^{\rm Ab}_n(p) = \langle \mathcal{F}^n(\pi_p) \rangle$. -/
theorem probAb_eq_meanCol_iterate (n : ℕ) (p : unitInterval) :
    probAb n (p : ℝ) = meanCol (colMapF^[n] (prodCol p)) := by
  rw [probAb_eq_caAb]
  obtain ⟨hInd, hLaw⟩ := bernoulliHomMeasure_cols_iIndepFun_and_hasLaw p
  have hCol := (caAb_cols_iIndepFun_and_hasLaw hInd hLaw n).2 0
  have hMeasSet : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hPre : {x : ℕ × ℕ → Bool | caAb (2 * n) x (0, 0) = true} =
      (fun x j ↦ caAb (2 * n) x (0, j)) ⁻¹' {y : ℕ → Bool | y 0 = true} := rfl
  rw [hPre, MeasureTheory.measureReal_def,
    ← Measure.map_apply_of_aemeasurable hCol.aemeasurable hMeasSet, hCol.map_eq,
    ← MeasureTheory.measureReal_def, meanCol_def]

/-- Column-map representation `\eqref{PFi}` (`minmax.tex` L1372–1377) for `probaB`:
$P^{\rm aB}_n(p) = 1 - \langle \widehat{\mathcal{F}}^n(\pi_{1 - p}) \rangle$. -/
theorem probaB_eq_one_sub_meanCol_iterate (n : ℕ) (p : unitInterval) :
    probaB n (p : ℝ) = 1 - meanCol (colMapFHat^[n] (prodCol (unitInterval.symm p))) := by
  rw [probaB_eq_caaB]
  let T : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := fun x q ↦ !x (q.2, q.1)
  have hTMeas : Measurable T := Measurable.of_eval fun q ↦
    (measurable_of_countable Bool.not).comp (measurable_pi_apply (q.2, q.1))
  have hTMap : (bernoulliHomMeasure (ℕ × ℕ) p).map T =
      bernoulliHomMeasure (ℕ × ℕ) (unitInterval.symm p) := by
    have hComp : T = flipConfig ∘ (fun (x : ℕ × ℕ → Bool) (q : ℕ × ℕ) ↦ x (q.2, q.1)) := by
      ext x q; simp [T, flipConfig_apply]
    have hSwapMap : (bernoulliHomMeasure (ℕ × ℕ) p).map (fun x q ↦ x (q.2, q.1)) =
        bernoulliHomMeasure (ℕ × ℕ) p := by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj Prod.swap_injective
    rw [hComp, ← Measure.map_map measurable_flipConfig
      (Measurable.of_eval fun q ↦ measurable_pi_apply (q.2, q.1)), hSwapMap,
      map_flipConfig_bernoulliHomMeasure]
  have hPre : {x : ℕ × ℕ → Bool | caaB (2 * n) x (0, 0) = true} =
      T ⁻¹' ({y : ℕ × ℕ → Bool | caAbHat (2 * n) y (0, 0) = true}ᶜ) := by
    ext x; simp [caaB_eq_not_caAbHat_transpose (2 * n) x 0 0, T]
  have hMeasHat : MeasurableSet {y : ℕ × ℕ → Bool | caAbHat (2 * n) y (0, 0) = true} :=
    (measurableSet_singleton true).preimage
      ((measurable_pi_apply (0, 0)).comp (measurable_caAbHat (2 * n)))
  rw [hPre, MeasureTheory.measureReal_def, ← Measure.map_apply hTMeas hMeasHat.compl, hTMap,
    ← MeasureTheory.measureReal_def, probReal_compl_eq_one_sub₀ hMeasHat.nullMeasurableSet]
  obtain ⟨hInd, hLaw⟩ := bernoulliHomMeasure_cols_iIndepFun_and_hasLaw (unitInterval.symm p)
  have hCol := (caAbHat_cols_iIndepFun_and_hasLaw hInd hLaw n).2 0
  have hMeasZero : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hPreCol : {y : ℕ × ℕ → Bool | caAbHat (2 * n) y (0, 0) = true} =
      (fun y j ↦ caAbHat (2 * n) y (0, j)) ⁻¹' {z : ℕ → Bool | z 0 = true} := rfl
  rw [hPreCol, MeasureTheory.measureReal_def,
    ← Measure.map_apply_of_aemeasurable hCol.aemeasurable hMeasZero, hCol.map_eq,
    ← MeasureTheory.measureReal_def, meanCol_def]

end ColumnMapBridge

/-! ### Bob-Starts Spin-Flip Duality (`minmax.tex` L955, L1197) -/

section BobStartsDuality

/-- Coordinate-swap equivalence between the vertex sets of $D_1 \ltimes D_2$ and
$D_2 \rtimes D_1$. -/
def ltimesSwapEquiv {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β) :
    DecisionGraph.LtimesVert D₁ D₂ ≃ DecisionGraph.RtimesVert D₂ D₁ where
  toFun p := ⟨(p.1.2, p.1.1), p.2⟩
  invFun q := ⟨(q.1.2, q.1.1), q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma ltimesSwapEquiv_apply {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    (p : DecisionGraph.LtimesVert D₁ D₂) :
    (ltimesSwapEquiv D₁ D₂ p).1 = (p.1.2, p.1.1) := rfl

@[simp] lemma ltimesSwapEquiv_symm_apply {α β : Type*} (D₁ : DecisionGraph α)
    (D₂ : DecisionGraph β) (q : DecisionGraph.RtimesVert D₂ D₁) :
    ((ltimesSwapEquiv D₁ D₂).symm q).1 = (q.1.2, q.1.1) := rfl

private lemma evalExtend_turnFlip_iso {V₁ V₂ : Type*} (G₁ : GameGraph V₁) (G₂ : GameGraph V₂)
    [IsGameGraph G₁] [IsGameGraph G₂] (e : V₁ ≃ V₂)
    (hAdj : ∀ v w : V₁, G₂.graph.Adj (e v) (e w) ↔ G₁.graph.Adj v w)
    (hTurn : ∀ v : V₁, G₂.turn (e v) = (G₁.turn v).other)
    (eB : G₁.boundary ≃ G₂.boundary) (heB : ∀ b : G₁.boundary, (eB b).1 = e b.1)
    (y : G₂.boundary → Bool) :
    ∀ v : V₁, G₁.evalExtend (fun b ↦ !(y (eB b))) v = !(G₂.evalExtend y (e v)) := by
  intro v
  induction v using (GameGraph.wellFounded_flip G₁).induction with
  | h v ih =>
    by_cases hv : v ∈ G₁.boundary
    · have hev : e v ∈ G₂.boundary := (GameGraph.mem_boundary_iff _).mpr fun w' hw' ↦
        (GameGraph.mem_boundary_iff _).mp hv (e.symm w')
          ((hAdj v (e.symm w')).mp (by simpa using hw'))
      have heBEq : eB ⟨v, hv⟩ = ⟨e v, hev⟩ := Subtype.ext (heB ⟨v, hv⟩)
      rw [G₁.evalExtend_boundary _ hv, G₂.evalExtend_boundary _ hev, heBEq]
    · have hvInt : v ∈ G₁.interior := (G₁.not_mem_boundary_iff_mem_interior).mp hv
      have hevInt : e v ∈ G₂.interior :=
        let ⟨w, hw⟩ := hvInt; ⟨e w, (hAdj v w).mpr hw⟩
      rw [Bool.eq_iff_iff, Bool.not_eq_true']
      cases ht : G₁.turn v
      · have ht' : G₂.turn (e v) = .bob := by rw [hTurn v, ht, Player.other_alice]
        rw [G₁.evalExtend_alice_eq_true_iff _ hvInt ht,
          G₂.evalExtend_bob_eq_false_iff _ hevInt ht']
        refine ⟨fun hAll w' hw' ↦ ?_, fun hAll w hvw ↦ ?_⟩
        · have hvw := (hAdj v (e.symm w')).mp (by simpa using hw')
          simpa [ih (e.symm w') hvw] using hAll (e.symm w') hvw
        · rw [ih w hvw]; simp [hAll (e w) ((hAdj v w).mpr hvw)]
      · have ht' : G₂.turn (e v) = .alice := by rw [hTurn v, ht, Player.other_bob]
        rw [G₁.evalExtend_bob_eq_true_iff _ hvInt ht,
          G₂.evalExtend_alice_eq_false_iff _ hevInt ht']
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hvw, hw⟩
          rw [ih w hvw] at hw
          exact ⟨e w, (hAdj v w).mpr hvw, by simpa using hw⟩
        · rintro ⟨w', hw', hF⟩
          have hvw := (hAdj v (e.symm w')).mp (by simpa using hw')
          exact ⟨e.symm w', hvw, by rw [ih (e.symm w') hvw]; simpa using hF⟩

private lemma ltimes_truncate_rtimes_prob_eq {α β : Type*} (D₁ : DecisionGraph α)
    (D₂ : DecisionGraph β) [IsDecisionGraph D₁] [IsDecisionGraph D₂] (m : ℕ)
    (p : unitInterval) :
    (bernoulliHomMeasure ((D₁.ltimes D₂).truncateGraph m).boundary p).real
        {x | ((D₁.ltimes D₂).truncateGraph m).booleanFn x = true} =
      (bernoulliHomMeasure ((D₂.rtimes D₁).truncateGraph' m).boundary
          (unitInterval.symm p)).real
        {y | ((D₂.rtimes D₁).truncateGraph' m).booleanFn y = false} := by
  let G₁ := (D₁.ltimes D₂).truncateGraph m
  let G₂ := (D₂.rtimes D₁).truncateGraph' m
  have hDepth : ∀ p : DecisionGraph.LtimesVert D₁ D₂,
      (D₂.rtimes D₁).depth (ltimesSwapEquiv D₁ D₂ p) = (D₁.ltimes D₂).depth p := fun p ↦ by
    simp only [DecisionGraph.rtimes_depth, DecisionGraph.ltimes_depth, ltimesSwapEquiv_apply]
    exact Nat.add_comm _ _
  let e : (D₁.ltimes D₂).LeDepth m ≃ (D₂.rtimes D₁).LeDepth m :=
    { toFun v := ⟨ltimesSwapEquiv D₁ D₂ v.1, by rw [hDepth]; exact v.2⟩
      invFun w := ⟨(ltimesSwapEquiv D₁ D₂).symm w.1,
        by rw [← hDepth ((ltimesSwapEquiv D₁ D₂).symm w.1)]; simpa using w.2⟩
      left_inv v := Subtype.ext ((ltimesSwapEquiv D₁ D₂).left_inv v.1)
      right_inv w := Subtype.ext ((ltimesSwapEquiv D₁ D₂).right_inv w.1) }
  have heVal : ∀ v : (D₁.ltimes D₂).LeDepth m, (e v).1 = ltimesSwapEquiv D₁ D₂ v.1 := fun _ ↦ rfl
  have hAdj : ∀ v w : (D₁.ltimes D₂).LeDepth m, G₂.graph.Adj (e v) (e w) ↔ G₁.graph.Adj v w :=
    fun v w ↦ by
      simp only [G₁, G₂, DecisionGraph.truncateGraph_adj, DecisionGraph.truncateGraph'_adj,
        DecisionGraph.rtimes_adj, DecisionGraph.ltimes_adj, heVal, ltimesSwapEquiv_apply]
      tauto
  have hTurn : ∀ v : (D₁.ltimes D₂).LeDepth m, G₂.turn (e v) = (G₁.turn v).other := fun v ↦ by
    rw [DecisionGraph.truncateGraph_turn, DecisionGraph.truncateGraph'_turn, heVal, hDepth]
    split_ifs <;> simp
  let eB : G₁.boundary ≃ G₂.boundary :=
    { toFun b := ⟨e b.1, (GameGraph.mem_boundary_iff _).mpr fun w' hw' ↦
        (GameGraph.mem_boundary_iff _).mp b.2 (e.symm w')
          ((hAdj b.1 (e.symm w')).mp (by simpa using hw'))⟩
      invFun b' := ⟨e.symm b'.1, (GameGraph.mem_boundary_iff _).mpr fun w hw ↦
        (GameGraph.mem_boundary_iff _).mp b'.2 (e w)
          ((hAdj (e.symm b'.1) w).mpr (by simpa using hw))⟩
      left_inv b := Subtype.ext (e.left_inv b.1)
      right_inv b' := Subtype.ext (e.right_inv b'.1) }
  have hRoot : e G₁.root = G₂.root := by
    apply Subtype.ext; apply Subtype.ext
    rw [heVal, ltimesSwapEquiv_apply, DecisionGraph.truncateGraph_root_val,
      DecisionGraph.ltimes_root_val, DecisionGraph.truncateGraph'_root_val,
      DecisionGraph.rtimes_root_val]
  let Φ : (G₁.boundary → Bool) → (G₂.boundary → Bool) :=
    flipConfig ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eB
  have hPre : {x : G₁.boundary → Bool | G₁.booleanFn x = true} =
      Φ ⁻¹' {y : G₂.boundary → Bool | G₂.booleanFn y = false} := by
    ext x
    have hxEq : x = fun b ↦ !(Φ x (eB b)) := by
      ext b
      simp [Φ, flipConfig_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    have hEval := evalExtend_turnFlip_iso G₁ G₂ e hAdj hTurn eB (fun _ ↦ rfl) (Φ x) G₁.root
    rw [← hxEq, ← GameGraph.booleanFn_def, hRoot, ← GameGraph.booleanFn_def] at hEval
    simp [hEval]
  have hMap : (bernoulliHomMeasure G₁.boundary p).map Φ =
      bernoulliHomMeasure G₂.boundary (unitInterval.symm p) := by
    have hReidx : (bernoulliHomMeasure G₁.boundary p).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eB) = bernoulliHomMeasure G₂.boundary p := by
      rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
      exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) eB
    rw [← Measure.map_map measurable_flipConfig (MeasurableEquiv.measurable _), hReidx,
      map_flipConfig_bernoulliHomMeasure]
  have hFin2 : Finite G₂.boundary := G₂.finite_boundary
  have hMeas2 : MeasurableSet {y : G₂.boundary → Bool | G₂.booleanFn y = false} := by
    rw [measurableSpace_pi_bool_eq_top]; exact trivial
  rw [hPre, MeasureTheory.measureReal_def,
    ← Measure.map_apply (measurable_flipConfig.comp (MeasurableEquiv.measurable _)) hMeas2,
    hMap, ← MeasureTheory.measureReal_def]

/-- Bob-starts spin-flip duality (`minmax.tex` L955, L1197):
$P^{\rm aB}_n(p)$ equals the probability that Alice wins in ${\rm Ab}'_n(1 - p)$. -/
theorem probaB_eq_aliceWinProbAb' (n : ℕ) (p : unitInterval) :
    probaB n (p : ℝ) = aliceWinProbAb' n (1 - (p : ℝ)) := by
  rw [probaB_def, aliceWinProbAb'_def, Set.projIcc_val, ← unitInterval.coe_symm_eq p,
    Set.projIcc_val]
  exact ltimes_truncate_rtimes_prob_eq gridGraph binTreeGraph (2 * n) p

/-- Bob-starts spin-flip duality (`minmax.tex` L955, L1197):
$P^{\rm ab}_n(p)$ equals the probability that Alice wins in ${\rm ab}'_n(1 - p)$. -/
theorem probab_eq_aliceWinProbab' (n : ℕ) (p : unitInterval) :
    probab n (p : ℝ) = aliceWinProbab' n (1 - (p : ℝ)) := by
  rw [probab_def, aliceWinProbab'_def, Set.projIcc_val, ← unitInterval.coe_symm_eq p,
    Set.projIcc_val]
  exact ltimes_truncate_rtimes_prob_eq gridGraph gridGraph (2 * n) p

end BobStartsDuality

end Papers.arxiv_2409_02660
