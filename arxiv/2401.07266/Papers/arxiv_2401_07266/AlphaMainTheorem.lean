module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.AlphaSpectral
public import Papers.arxiv_2401_07266.MaximalUnion

/-!
# Alpha Spectral Extremal Graph Structure and Theorem 1.5

Final part of Section 3 (`\label{Section SPEX ALPHA SPEX}`, lines 757–780) and Theorem 1.5
(`\label{thm spex to alpha}`, lines 177–183) of Byrne, Desai, and Tait, *A general theorem in
spectral extremal graph theory* (`arXiv:2401.07266v1`, `main2.tex`):
- **Lemma 3.11 (`\label{alpha E is empty}`, lines 757–767)**: `E = S \ R = ∅`
  (`exists_sdiff_commonNeighbors_eq_empty`).
- **Lemma 3.12 (`\label{alpha left clique}`, lines 769–776)**: `L` induces a clique in `G`
  (`exists_isClique_filter_gt`).
- **Theorem 1.5 (`\label{thm spex to alpha}`, lines 177–183 & 778–779)**: for `α ∈ (0, 1)` and
  `k ≥ 1`, eventual membership of `K_k + \overline{K_{n - k}}` or
  `K_k + (K₂ ∪ \overline{K_{n - k - 2}})` in `SPEX(n, ℱ)` characterizes `SPEX_α(n, ℱ)` up to
  isomorphism (`spexAlphaFamily_eq_join_top_bot_eventually`,
  `spexAlphaFamily_eq_joinTopEdgeBot_eventually`, `spexAlphaFamily_eq_of_spex_eventually`).
- **Witness & `k = 0` sharpness**: `{M_{2k + 2}}` (`k ≥ 1`) satisfies both hypotheses
  (`matchingFamily_satisfies_alpha_hyp`), whereas at `k = 0` for `ℱ = {P₃}` uniqueness fails for
  all `n ≥ 4` (`not_spexAlpha_unique_zero_joinTopEdgeBot_p3`).

## Main declarations

- `Papers.«arxiv-2401.07266».exists_sdiff_commonNeighbors_eq_empty` (Lemma 3.11)
- `Papers.«arxiv-2401.07266».exists_isClique_filter_gt` (Lemma 3.12)
- `Papers.«arxiv-2401.07266».spexAlphaFamily_eq_join_top_bot_eventually` (Theorem 1.5(a))
- `Papers.«arxiv-2401.07266».spexAlphaFamily_eq_joinTopEdgeBot_eventually` (Theorem 1.5(b))
- `Papers.«arxiv-2401.07266».spexAlphaFamily_eq_of_spex_eventually` (Theorem 1.5 unified)
- `Papers.«arxiv-2401.07266».matchingFamily_satisfies_alpha_hyp` (matching witness)
- `Papers.«arxiv-2401.07266».not_spexAlpha_unique_zero_joinTopEdgeBot_p3` (`k = 0` sharpness)

## Source correspondence

`main2.tex`, Theorem 1.5 (`\label{thm spex to alpha}`,
lines 177–183) and Section 3 (`\label{Section SPEX ALPHA SPEX}`, lines 757–780).
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Partition-Equivalence, Real Bounds, and Perturbation Helpers -/

private def partitionEquiv {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ}
    (L : Finset V) (eqvL : L ≃ Fin k) (eqvS : (Finset.univ \ L : Finset V) ≃ Fin m) :
    V ≃ Fin k ⊕ Fin m where
  toFun v := if hv : v ∈ L then .inl (eqvL ⟨v, hv⟩)
    else .inr (eqvS ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩)
  invFun | .inl i => (eqvL.symm i).1 | .inr j => (eqvS.symm j).1
  left_inv v := by by_cases hv : v ∈ L <;> simp [hv]
  right_inv
    | .inl i => by simp [(eqvL.symm i).2]
    | .inr j => by simp [(mem_sdiff.mp (eqvS.symm j).2).2]

private lemma quad_edge_weight_le {α B a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha0 : 0 ≤ a) (haB : a ≤ B) (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    α * (a ^ 2 + b ^ 2) + 2 * (1 - α) * (a * b) ≤ 2 * B ^ 2 := by
  have ha2 : a ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) haB
  have hb2 : b ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) hbB
  have hab : a * b ≤ B ^ 2 := by nlinarith
  nlinarith

private lemma quad_edge_weight_ge_left {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha0 : 0 ≤ a) (hb : 1 - α ≤ b) :
    α * (1 - α) ^ 2 ≤ α * (a ^ 2 + b ^ 2) + 2 * (1 - α) * (a * b) := by
  have hb0 : 0 ≤ b := by linarith
  have h1 : α * (1 - α) ^ 2 ≤ α * (a ^ 2 + b ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg a, sq_le_sq' (by linarith) hb]) hα0
  have h2 : 0 ≤ 2 * (1 - α) * (a * b) := by positivity
  linarith

private lemma quad_edge_weight_ge_both {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha : 1 - α ≤ a) (hb : 1 - α ≤ b) :
    2 * (1 - α) ^ 2 ≤ α * (a ^ 2 + b ^ 2) + 2 * (1 - α) * (a * b) := by
  have h1 : (1 - α) ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) ha
  have h2 : (1 - α) ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hb
  have h3 : (1 - α) ^ 2 ≤ a * b := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left (show 2 * (1 - α) ^ 2 ≤ a ^ 2 + b ^ 2 by linarith) hα0
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (1 - α) by linarith)
  linarith

private lemma del_E_bound_lt {α m CS n Ecard : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm0 : 0 ≤ m) (hCS : 0 < CS) (hE : 0 < Ecard) (hn1 : 1 ≤ n)
    (hB : 2 * CS ^ 2 * (m + 1) / (α * (1 - α) ^ 2) + 2 ≤ n) :
    Ecard * (m + Real.sqrt n) * (2 * (CS / n) ^ 2) < Ecard * (α * (1 - α) ^ 2) := by
  have hn_pos : 0 < n := by linarith
  have hm_le : m + Real.sqrt n ≤ (m + 1) * n := by
    nlinarith [Real.sqrt_le_iff.mpr ⟨hn_pos.le, show n ≤ n ^ 2 by nlinarith⟩]
  have h1 : (m + Real.sqrt n) * (2 * (CS / n) ^ 2) ≤ 2 * CS ^ 2 * (m + 1) / n :=
    (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  have ha12 : 0 < α * (1 - α) ^ 2 := by positivity
  have h2 : 2 * CS ^ 2 * (m + 1) / n < α * (1 - α) ^ 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hlt : 2 * CS ^ 2 * (m + 1) / (α * (1 - α) ^ 2) < n := by linarith
    have h3 := mul_lt_mul_of_pos_right hlt ha12
    rw [div_mul_cancel₀ _ ha12.ne'] at h3; linarith
  rw [mul_assoc]; exact mul_lt_mul_of_pos_left (h1.trans_lt h2) hE

private lemma del_S_bound_lt {α m CS n : ℝ} (hα1 : α < 1) (hn_pos : 0 < n)
    (hB : 2 * m * CS ^ 2 / (2 * (1 - α) ^ 2) + 2 ≤ n) :
    n * m * (2 * (CS / n) ^ 2) < 2 * (1 - α) ^ 2 := by
  have heq : n * m * (2 * (CS / n) ^ 2) = 2 * m * CS ^ 2 / n := by field_simp [hn_pos.ne']
  rw [heq, div_lt_iff₀ hn_pos]
  have hpos : 0 < 2 * (1 - α) ^ 2 := by positivity
  have h3 := mul_lt_mul_of_pos_right (by linarith : 2 * m * CS ^ 2 / (2 * (1 - α) ^ 2) < n) hpos
  rw [div_mul_cancel₀ _ hpos.ne'] at h3; linarith

private noncomputable def alphaEdgeQuad {V : Type*} (α : ℝ) (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w ↦ α * (x u ^ 2 + x w ^ 2) + 2 * (1 - α) * (x u * x w), fun _ _ ↦ by ring⟩

@[simp]
private lemma alphaEdgeQuad_mk {V : Type*} (α : ℝ) (x : V → ℝ) (u w : V) :
    alphaEdgeQuad α x s(u, w) = α * (x u ^ 2 + x w ^ 2) + 2 * (1 - α) * (x u * x w) := rfl

private lemma alphaEdgeQuad_nonneg {V : Type*} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x : V → ℝ} (hx : ∀ u, 0 ≤ x u) (e : Sym2 V) : 0 ≤ alphaEdgeQuad α x e := by
  induction e using Sym2.ind with | _ u w =>
  rw [alphaEdgeQuad_mk]; have hu := hx u; have hw := hx w; positivity

private lemma dotProduct_alphaAdjMatrix_sub_eq_alphaEdgeQuad {V : Type*} [Fintype V]
    [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (α : ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((H.convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x) =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset, alphaEdgeQuad α x e) -
        ∑ e ∈ G.edgeFinset \ H.edgeFinset, alphaEdgeQuad α x e :=
  G.dotProduct_convexAdjMatrix_sub_mulVec_self H α x

private def splitJoinGraph {V : Type*} (L : Finset V) : SimpleGraph V where
  Adj u w := u ≠ w ∧ ¬ (u ∉ L ∧ w ∉ L)
  symm.symm _ _ := fun ⟨hne, h⟩ ↦ ⟨hne.symm, fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩⟩
  loopless.irrefl _ := fun ⟨hne, _⟩ ↦ hne rfl

@[simp]
private lemma splitJoinGraph_adj {V : Type*} {L : Finset V} {u w : V} :
    (splitJoinGraph L).Adj u w ↔ u ≠ w ∧ ¬ (u ∉ L ∧ w ∉ L) := Iff.rfl

private def moveEGraph {V : Type*} (G : SimpleGraph V) (L E : Finset V)
    (hdisj : Disjoint E L) : SimpleGraph V where
  Adj u w := (u ∈ E ∧ w ∈ L) ∨ (w ∈ E ∧ u ∈ L) ∨ (u ∉ E ∧ w ∉ E ∧ G.Adj u w)
  symm.symm _ _
    | .inl ⟨h1, h2⟩ => .inr (.inl ⟨h1, h2⟩)
    | .inr (.inl ⟨h1, h2⟩) => .inl ⟨h1, h2⟩
    | .inr (.inr ⟨h1, h2, h3⟩) => .inr (.inr ⟨h2, h1, h3.symm⟩)
  loopless.irrefl u
    | .inl ⟨h1, h2⟩ | .inr (.inl ⟨h1, h2⟩) => Finset.disjoint_left.mp hdisj h1 h2
    | .inr (.inr ⟨_, _, h3⟩) => G.loopless.irrefl u h3

@[simp]
private lemma moveEGraph_adj {V : Type*} {G : SimpleGraph V} {L E : Finset V}
    {hdisj : Disjoint E L} {u w : V} :
    (moveEGraph G L E hdisj).Adj u w ↔
      (u ∈ E ∧ w ∈ L) ∨ (w ∈ E ∧ u ∈ L) ∨ (u ∉ E ∧ w ∉ E ∧ G.Adj u w) := Iff.rfl

private lemma perm_fin_send_pair_to_zero_one {m : ℕ} (hm : 2 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin m), π a = ⟨0, by omega⟩ ∧ π b = ⟨1, by omega⟩ := by
  let z0 : Fin m := ⟨0, by omega⟩; let z1 : Fin m := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  let e₁ := Equiv.swap a z0; let e₂ := Equiv.swap (e₁ b) z1
  refine ⟨e₁.trans e₂, ?_, by dsimp only [Equiv.trans_apply, e₂]; exact Equiv.swap_apply_left _ _⟩
  have hne0 : e₁ b ≠ z0 := by
    rw [← Equiv.swap_apply_left a z0]; exact e₁.injective.ne hab.symm
  dsimp only [Equiv.trans_apply, e₁, e₂]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne0.symm h01]

private lemma joinTopBot_iso_splitJoinGraph {V : Type*} [Fintype V] {k : ℕ}
    (L : Finset V) (hL : L.card = k) :
    Nonempty (splitJoinGraph L ≃g
      (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))) := by
  classical
  have hS : (Finset.univ \ L).card = Fintype.card V - k := by
    have h := card_sdiff_add_card_eq_card (subset_univ L)
    rw [card_univ, hL] at h; exact Nat.eq_sub_of_add_eq h
  let eqvL : L ≃ Fin k := L.equivFin.trans (finCongr hL)
  let eqvS : (Finset.univ \ L : Finset V) ≃ Fin (Fintype.card V - k) :=
    (Finset.univ \ L).equivFin.trans (finCongr hS)
  refine ⟨⟨partitionEquiv L eqvL eqvS, fun {u w} ↦ ?_⟩⟩
  by_cases hu : u ∈ L <;> by_cases hw : w ∈ L <;>
    simp only [partitionEquiv, Equiv.coe_fn_mk, hu, hw, ↓reduceDIte] <;>
    simp only [join_adj_inl, join_adj_inl_inr, join_adj_inr_inl, join_adj_inr,
      top_adj, bot_adj, splitJoinGraph_adj]
  · exact ⟨fun hne ↦ ⟨fun huw ↦ hne (congrArg eqvL (Subtype.ext huw)), fun ⟨h, _⟩ ↦ h hu⟩,
      fun ⟨hne, _⟩ heq ↦ hne (congrArg Subtype.val (eqvL.injective heq))⟩
  · exact ⟨fun _ ↦ ⟨fun h ↦ hw (h ▸ hu), fun ⟨h, _⟩ ↦ h hu⟩, fun _ ↦ trivial⟩
  · exact ⟨fun _ ↦ ⟨fun h ↦ hu (h ▸ hw), fun ⟨_, h⟩ ↦ h hw⟩, fun _ ↦ trivial⟩
  · exact ⟨False.elim, fun ⟨_, h⟩ ↦ h ⟨hu, hw⟩⟩

private lemma sumElim_subtype_injective {V : Type*} {k r : ℕ} {L R : Finset V}
    (hdisj : Disjoint L R) (eqvL : L ≃ Fin k) (eqvR : R ≃ Fin r) :
    Function.Injective
      (Sum.elim (fun i : Fin k ↦ (eqvL.symm i).1) (fun j : Fin r ↦ (eqvR.symm j).1)) := by
  intro x y hxy
  rcases x with i | j <;> rcases y with i' | j' <;>
    dsimp only [Sum.elim_inl, Sum.elim_inr] at hxy
  · exact congrArg Sum.inl (eqvL.symm.injective (Subtype.ext hxy))
  · exact (Finset.disjoint_left.mp hdisj (eqvL.symm i).2
      (by rw [hxy]; exact (eqvR.symm j').2)).elim
  · exact (Finset.disjoint_left.mp hdisj (eqvL.symm i').2
      (by rw [← hxy]; exact (eqvR.symm j).2)).elim
  · exact congrArg Sum.inr (eqvR.symm.injective (Subtype.ext hxy))

private lemma card_neighborFinset_inter_lt_of_free {V : Type*} [Fintype V] [DecidableEq V]
    {k m : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {F' : Σ m : ℕ, SimpleGraph (Fin m)}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L T : Finset V}
    (hG_free : FamilyFree ℱ G) (hF'_mem : F' ∈ ℱ)
    (hF'_sub : F'.2 ⊑ completeBipartiteGraph (Fin (k + 1)) (Fin m))
    (hL_card : L.card = k) (hdisj_LT : Disjoint L T) (hLT : ∀ a ∈ L, ∀ b ∈ T, G.Adj a b)
    {v : V} (hv : v ∉ L) : (G.neighborFinset v ∩ T).card < m := by
  by_contra! hm_le
  have hA_card : (insert v L).card = k + 1 := by rw [card_insert_of_notMem hv, hL_card]
  have hdisj : Disjoint (insert v L) (G.neighborFinset v ∩ T) :=
    disjoint_left.mpr fun u huA huB ↦ by
      rcases mem_insert.mp huA with rfl | huL
      · exact G.notMem_neighborFinset_self u (mem_inter.mp huB).1
      · exact Finset.disjoint_left.mp hdisj_LT huL (mem_inter.mp huB).2
  exact hG_free F' hF'_mem (hF'_sub.trans (completeBipartite_isContained_of_commonNeighbors
    hA_card hm_le hdisj fun a ha b hb ↦ by
      rcases mem_insert.mp ha with rfl | haL
      · exact (SimpleGraph.mem_neighborFinset G a b).mp (mem_inter.mp hb).1
      · exact hLT a haL b (mem_inter.mp hb).2))

private lemma not_isClique_of_edges_in_R {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Finset V} (hG_free : FamilyFree ℱ G) (hL_card : L.card = k) (hdisj : Disjoint L R)
    (hLR : ∀ v ∈ L, ∀ u ∈ R, G.Adj v u)
    (hcase :
      (IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin R.card))) ∧
        1 ≤ (G.induce (R : Set V)).edgeFinset.card) ∨
      (IsGraphInSPEX ℱ (joinTopEdgeBot k R.card) ∧
        2 ≤ (G.induce (R : Set V)).edgeFinset.card)) :
    ¬ G.IsClique (L : Set V) := by
  classical
  intro hcliq
  let eqvL : L ≃ Fin k := L.equivFin.trans (finCongr hL_card)
  rcases hcase with ⟨hSPEX_a, he1⟩ | ⟨hSPEX_b, he2⟩
  · obtain ⟨e, he⟩ := card_pos.mp he1
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a.1 b.1 := (G.induce (R : Set V)).mem_edgeFinset.mp he
    let eqvR : R ≃ Fin R.card := R.equivFin
    let fwd := Sum.elim (fun i ↦ (eqvL.symm i).1) (fun j ↦ (eqvR.symm j).1)
    have hinj := sumElim_subtype_injective hdisj eqvL eqvR
    have hsat := isFamilySaturated_of_isGraphInSPEX hSPEX_a (connected_join_top hk _)
    refine hsat.not_familyFree_sup_edge (u := .inr (eqvR a)) (v := .inr (eqvR b))
      (fun h ↦ hab.ne (congrArg Subtype.val (eqvR.injective (Sum.inr.inj h)))) (by simp)
      fun F hF ⟨f⟩ ↦ hG_free F hF ⟨⟨⟨fwd ∘ f, fun {u w} huw ↦ ?_⟩, hinj.comp f.injective⟩⟩
    rcases f.toHom.map_adj huw with hH | hE
    · simp only [Copy.toHom_apply] at hH
      cases hfu : f u <;> cases hfw : f w <;>
        simp only [Function.comp_apply, hfu, hfw, fwd, Sum.elim_inl, Sum.elim_inr]
      · rw [hfu, hfw] at hH
        exact hcliq (eqvL.symm _).2 (eqvL.symm _).2
          fun h ↦ hH (eqvL.symm.injective (Subtype.ext h))
      · exact hLR _ (eqvL.symm _).2 _ (eqvR.symm _).2
      · exact (hLR _ (eqvL.symm _).2 _ (eqvR.symm _).2).symm
      · rw [hfu, hfw] at hH; exact hH.elim
    · simp only [Copy.toHom_apply] at hE; rw [SimpleGraph.edge_adj] at hE
      rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Function.comp_apply, h1, h2, fwd, Sum.elim_inr, Equiv.symm_apply_apply]
      exacts [hab, hab.symm]
  · obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp he2
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hab : G.Adj a.1 b.1 := (G.induce (R : Set V)).mem_edgeFinset.mp he₁
    have hcd : G.Adj c.1 d.1 := (G.induce (R : Set V)).mem_edgeFinset.mp he₂
    have hR2 : 2 ≤ R.card := by
      have : ({a, b} : Finset R).card ≤ R.card := (card_le_univ _).trans_eq (Fintype.card_coe R)
      rwa [card_pair (fun h ↦ hab.ne (congrArg Subtype.val h))] at this
    obtain ⟨π, hπa, hπb⟩ := perm_fin_send_pair_to_zero_one hR2
      (R.equivFin.injective.ne fun h ↦ hab.ne (congrArg Subtype.val h))
    let eqvR : R ≃ Fin R.card := R.equivFin.trans π
    let fwd := Sum.elim (fun i ↦ (eqvL.symm i).1) (fun j ↦ (eqvR.symm j).1)
    have hinj := sumElim_subtype_injective hdisj eqvL eqvR
    have hsat := isFamilySaturated_of_isGraphInSPEX hSPEX_b (connected_joinTopEdgeBot hk R.card)
    have hnadj_cd : ¬ (joinTopEdgeBot k R.card).Adj (.inr (eqvR c)) (.inr (eqvR d)) := by
      rw [joinTopEdgeBot_adj_inr]; rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
      · have hc : c = a := eqvR.injective (Fin.ext (by rw [h0]; simp [eqvR, hπa]))
        have hd : d = b := eqvR.injective (Fin.ext (by rw [h1]; simp [eqvR, hπb]))
        exact hne12 (by subst hc hd; rfl)
      · have hc : c = b := eqvR.injective (Fin.ext (by rw [h1]; simp [eqvR, hπb]))
        have hd : d = a := eqvR.injective (Fin.ext (by rw [h0]; simp [eqvR, hπa]))
        exact hne12 (by subst hc hd; exact Sym2.eq_swap)
    refine hsat.not_familyFree_sup_edge
      (fun h ↦ hcd.ne (congrArg Subtype.val (eqvR.injective (Sum.inr.inj h)))) hnadj_cd
      fun F hF ⟨f⟩ ↦ hG_free F hF ⟨⟨⟨fwd ∘ f, fun {u w} huw ↦ ?_⟩, hinj.comp f.injective⟩⟩
    rcases f.toHom.map_adj huw with hH | hE
    · simp only [Copy.toHom_apply] at hH
      cases hfu : f u <;> cases hfw : f w <;>
        simp only [Function.comp_apply, hfu, hfw, fwd, Sum.elim_inl, Sum.elim_inr]
      · rw [hfu, hfw] at hH
        exact hcliq (eqvL.symm _).2 (eqvL.symm _).2
          fun h ↦ (joinTopEdgeBot_adj_inl.mp hH) (eqvL.symm.injective (Subtype.ext h))
      · exact hLR _ (eqvL.symm _).2 _ (eqvR.symm _).2
      · exact (hLR _ (eqvL.symm _).2 _ (eqvR.symm _).2).symm
      · rw [hfu, hfw, joinTopEdgeBot_adj_inr] at hH
        rename_i p q; rcases hH with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [show p = eqvR a from Fin.ext (by rw [hp]; simp [eqvR, hπa]),
            show q = eqvR b from Fin.ext (by rw [hq]; simp [eqvR, hπb]),
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hab
        · rw [show p = eqvR b from Fin.ext (by rw [hp]; simp [eqvR, hπb]),
            show q = eqvR a from Fin.ext (by rw [hq]; simp [eqvR, hπa]),
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hab.symm
    · simp only [Copy.toHom_apply] at hE; rw [SimpleGraph.edge_adj] at hE
      rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Function.comp_apply, h1, h2, fwd, Sum.elim_inr, Equiv.symm_apply_apply]
      exacts [hcd, hcd.symm]

private lemma splitJoinGraph_quad_sub_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L : Finset V} [DecidableRel (splitJoinGraph L).Adj]
    {α C_S : ℝ} {m : ℕ} {x : V → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hn1 : 1 ≤ Fintype.card V)
    (hx_nn : ∀ u, 0 ≤ x u) (hL_x : ∀ v ∈ L, 1 - α ≤ x v)
    (hS_x : ∀ v ∈ Finset.univ \ L, x v ≤ C_S / (Fintype.card V : ℝ))
    (hmiss : ∃ u₀ ∈ L, ∃ v₀ ∈ L, u₀ ≠ v₀ ∧ ¬ H.Adj u₀ v₀)
    (hdS : ∀ u ∈ Finset.univ \ L, (H.neighborFinset u ∩ (Finset.univ \ L)).card ≤ m)
    (hB₂ : 2 * (m : ℝ) * C_S ^ 2 / (2 * (1 - α) ^ 2) + 2 ≤ (Fintype.card V : ℝ)) :
    0 < x ⬝ᵥ (((splitJoinGraph L).convexAdjMatrix α - H.convexAdjMatrix α) *ᵥ x) := by
  set n : ℕ := Fintype.card V; set S : Finset V := Finset.univ \ L
  obtain ⟨u₀, hu₀L, v₀, hv₀L, huv_ne, huv_nadj⟩ := hmiss
  have hadd : 2 * (1 - α) ^ 2 ≤
      ∑ e ∈ (splitJoinGraph L).edgeFinset \ H.edgeFinset, alphaEdgeQuad α x e := by
    have hmem : s(u₀, v₀) ∈ (splitJoinGraph L).edgeFinset \ H.edgeFinset :=
      mem_sdiff.mpr ⟨(splitJoinGraph L).mem_edgeFinset.mpr ⟨huv_ne, fun ⟨h, _⟩ ↦ h hu₀L⟩,
        fun h ↦ huv_nadj (H.mem_edgeFinset.mp h)⟩
    exact (quad_edge_weight_ge_both hα0 hα1.le (hL_x u₀ hu₀L) (hL_x v₀ hv₀L)).trans
      (single_le_sum (fun e _ ↦ alphaEdgeQuad_nonneg hα0 hα1.le hx_nn e) hmem)
  have hsub : H.edgeFinset \ (splitJoinGraph L).edgeFinset ⊆
      S.biUnion (fun u ↦ (H.neighborFinset u ∩ S).image fun w ↦ s(u, w)) := fun e he ↦ by
    induction e using Sym2.ind with | _ u w =>
    have huw : H.Adj u w := H.mem_edgeFinset.mp (mem_sdiff.mp he).1
    have hS_both : u ∉ L ∧ w ∉ L := by_contra fun h ↦
      (mem_sdiff.mp he).2 ((splitJoinGraph L).mem_edgeFinset.mpr ⟨huw.ne, h⟩)
    exact mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨mem_univ u, hS_both.1⟩, mem_image.mpr
      ⟨w, mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H u w).mpr huw,
        mem_sdiff.mpr ⟨mem_univ w, hS_both.2⟩⟩, rfl⟩⟩
  have hcard : ((H.edgeFinset \ (splitJoinGraph L).edgeFinset).card : ℝ) ≤ (n : ℝ) * (m : ℝ) :=
    calc ((H.edgeFinset \ (splitJoinGraph L).edgeFinset).card : ℝ)
        ≤ ((S.biUnion fun u ↦ (H.neighborFinset u ∩ S).image fun w ↦ s(u, w)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ u ∈ S, (((H.neighborFinset u ∩ S).image fun w ↦ s(u, w)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _u ∈ S, (m : ℝ) := sum_le_sum fun u huS ↦
          (Nat.cast_le.mpr card_image_le).trans (Nat.cast_le.mpr (hdS u huS))
      _ = (S.card : ℝ) * (m : ℝ) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) (Nat.cast_nonneg _)
  have hdel : ∑ e ∈ H.edgeFinset \ (splitJoinGraph L).edgeFinset, alphaEdgeQuad α x e ≤
      (n : ℝ) * (m : ℝ) * (2 * (C_S / (n : ℝ)) ^ 2) :=
    calc ∑ e ∈ H.edgeFinset \ (splitJoinGraph L).edgeFinset, alphaEdgeQuad α x e
        ≤ ∑ _e ∈ H.edgeFinset \ (splitJoinGraph L).edgeFinset, (2 * (C_S / (n : ℝ)) ^ 2) :=
          sum_le_sum fun e he ↦ by
            induction e using Sym2.ind with | _ u w =>
            have huw := H.mem_edgeFinset.mp (mem_sdiff.mp he).1
            have hS_both : u ∉ L ∧ w ∉ L := by_contra fun h ↦
              (mem_sdiff.mp he).2 ((splitJoinGraph L).mem_edgeFinset.mpr ⟨huw.ne, h⟩)
            exact quad_edge_weight_le hα0 hα1.le (hx_nn u)
              (hS_x u (mem_sdiff.mpr ⟨mem_univ u, hS_both.1⟩)) (hx_nn w)
              (hS_x w (mem_sdiff.mpr ⟨mem_univ w, hS_both.2⟩))
      _ = ((H.edgeFinset \ (splitJoinGraph L).edgeFinset).card : ℝ) *
            (2 * (C_S / (n : ℝ)) ^ 2) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (m : ℝ) * (2 * (C_S / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [dotProduct_alphaAdjMatrix_sub_eq_alphaEdgeQuad]
  have hlt := del_S_bound_lt hα1 (Nat.cast_pos.mpr (by omega : 0 < n)) hB₂
  linarith

private lemma moveEGraph_quad_sub_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L R E : Finset V}
    (hdisj_EL : Disjoint E L) [DecidableRel (moveEGraph G L E hdisj_EL).Adj]
    {α C_S : ℝ} {m : ℕ} {x : V → ℝ} {z : V}
    (hα0 : 0 < α) (hα1 : α < 1) (hCS : 0 < C_S) (hn1 : 1 ≤ Fintype.card V)
    (hR_def : R = Finset.univ.filter fun u : V ↦ ∀ w ∈ L, G.Adj w u)
    (hE_def : E = (Finset.univ \ L) \ R) (hE_ne : E.Nonempty)
    (hE_le : (E.card : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ))
    (hx_nn : ∀ u, 0 ≤ x u) (hL_x : ∀ v ∈ L, 1 - α ≤ x v)
    (hS_x : ∀ v ∈ Finset.univ \ L, x v ≤ C_S / (Fintype.card V : ℝ))
    (hdR_lt : ∀ v ∈ Finset.univ \ L, (G.neighborFinset v ∩ R).card ≤ m)
    (hB₁ : 2 * C_S ^ 2 * ((m : ℝ) + 1) / (α * (1 - α) ^ 2) + 2 ≤ (Fintype.card V : ℝ)) :
    0 < x ⬝ᵥ (((moveEGraph G L E hdisj_EL).convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x) := by
  set n : ℕ := Fintype.card V; set S : Finset V := Finset.univ \ L
  let G' := moveEGraph G L E hdisj_EL
  have hmiss_ex : ∀ v ∈ E, ∃ w ∈ L, ¬ G.Adj v w := fun v hvE ↦ by
    have hnot : ¬ ∀ w ∈ L, G.Adj w v := fun h ↦
      (mem_sdiff.mp (hE_def ▸ hvE)).2 (hR_def ▸ mem_filter.mpr ⟨mem_univ v, h⟩)
    push Not at hnot; obtain ⟨w, hwL, hnadj⟩ := hnot; exact ⟨w, hwL, fun h ↦ hnadj h.symm⟩
  let pickL : V → V := fun v ↦ if hv : v ∈ E then Classical.choose (hmiss_ex v hv) else z
  have hpickL_mem : ∀ v ∈ E, pickL v ∈ L ∧ ¬ G.Adj v (pickL v) := fun v hv ↦ by
    simp only [pickL, hv, ↓reduceDIte]; exact Classical.choose_spec (hmiss_ex v hv)
  have hadd_ge : (E.card : ℝ) * (α * (1 - α) ^ 2) ≤
      ∑ e ∈ G'.edgeFinset \ G.edgeFinset, alphaEdgeQuad α x e := by
    let embE : V → Sym2 V := fun v ↦ s(v, pickL v)
    have hinj : Set.InjOn embE (E : Set V) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact (Finset.disjoint_left.mp hdisj_EL hv₁
          (by rw [h1]; exact (hpickL_mem v₂ hv₂).1)).elim
    have hsub : E.image embE ⊆ G'.edgeFinset \ G.edgeFinset := fun e he ↦ by
      obtain ⟨v, hvE, rfl⟩ := mem_image.mp he
      exact mem_sdiff.mpr ⟨G'.mem_edgeFinset.mpr (Or.inl ⟨hvE, (hpickL_mem v hvE).1⟩),
        fun hG_e ↦ (hpickL_mem v hvE).2 (G.mem_edgeFinset.mp hG_e)⟩
    calc (E.card : ℝ) * (α * (1 - α) ^ 2)
        = ∑ _v ∈ E, (α * (1 - α) ^ 2) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ E, alphaEdgeQuad α x (embE v) := sum_le_sum fun v hvE ↦
          quad_edge_weight_ge_left hα0.le hα1.le (hx_nn v) (hL_x _ (hpickL_mem v hvE).1)
      _ = ∑ e ∈ E.image embE, alphaEdgeQuad α x e := (sum_image hinj).symm
      _ ≤ ∑ e ∈ G'.edgeFinset \ G.edgeFinset, alphaEdgeQuad α x e :=
          sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
            alphaEdgeQuad_nonneg hα0.le hα1.le hx_nn e
  have hsub : G.edgeFinset \ G'.edgeFinset ⊆
      E.biUnion (fun v ↦ (S ∩ G.neighborFinset v).image fun w ↦ s(v, w)) := fun e he ↦ by
    induction e using Sym2.ind with | _ u w =>
    have huw : G.Adj u w := G.mem_edgeFinset.mp (mem_sdiff.mp he).1
    have hnotG' : ¬ G'.Adj u w := fun h ↦ (mem_sdiff.mp he).2 (G'.mem_edgeFinset.mpr h)
    by_cases huE : u ∈ E
    · exact mem_biUnion.mpr ⟨u, huE, mem_image.mpr ⟨w, mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ w, fun hwL ↦ hnotG' (Or.inl ⟨huE, hwL⟩)⟩,
          (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩, rfl⟩⟩
    · have hwE : w ∈ E := by_contra fun hwE ↦ hnotG' (Or.inr (Or.inr ⟨huE, hwE, huw⟩))
      exact mem_biUnion.mpr ⟨w, hwE, mem_image.mpr ⟨u, mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ u, fun huL ↦ hnotG' (Or.inr (Or.inl ⟨hwE, huL⟩))⟩,
          (SimpleGraph.mem_neighborFinset G w u).mpr huw.symm⟩, Sym2.eq_swap⟩⟩
  have hcard_le : ((G.edgeFinset \ G'.edgeFinset).card : ℝ) ≤
      (E.card : ℝ) * ((m : ℝ) + Real.sqrt (n : ℝ)) :=
    calc ((G.edgeFinset \ G'.edgeFinset).card : ℝ)
        ≤ ((E.biUnion fun v ↦ (S ∩ G.neighborFinset v).image fun w ↦ s(v, w)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ v ∈ E, (((S ∩ G.neighborFinset v).image fun w ↦ s(v, w)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _v ∈ E, ((m : ℝ) + Real.sqrt (n : ℝ)) := sum_le_sum fun v hvE ↦ by
          have h1 : (((S ∩ G.neighborFinset v).image fun w ↦ s(v, w)).card : ℝ) ≤
              ((S ∩ G.neighborFinset v).card : ℝ) := Nat.cast_le.mpr card_image_le
          have hsub2 : S ∩ G.neighborFinset v ⊆ (G.neighborFinset v ∩ R) ∪ E := fun u hu ↦
            if huR : u ∈ R then mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hu).2, huR⟩)
            else mem_union_right _ (hE_def ▸ mem_sdiff.mpr ⟨(mem_inter.mp hu).1, huR⟩)
          have hcr2 : ((S ∩ G.neighborFinset v).card : ℝ) ≤
              ((G.neighborFinset v ∩ R).card : ℝ) + (E.card : ℝ) := by
            exact_mod_cast (card_le_card hsub2).trans (card_union_le _ _)
          have hmr : ((G.neighborFinset v ∩ R).card : ℝ) ≤ (m : ℝ) :=
            Nat.cast_le.mpr (hdR_lt v (mem_sdiff.mp (hE_def ▸ hvE)).1)
          linarith
      _ = (E.card : ℝ) * ((m : ℝ) + Real.sqrt (n : ℝ)) := by simp only [sum_const, nsmul_eq_mul]
  have hdel_le : ∑ e ∈ G.edgeFinset \ G'.edgeFinset, alphaEdgeQuad α x e ≤
      (E.card : ℝ) * ((m : ℝ) + Real.sqrt (n : ℝ)) * (2 * (C_S / (n : ℝ)) ^ 2) :=
    calc ∑ e ∈ G.edgeFinset \ G'.edgeFinset, alphaEdgeQuad α x e
        ≤ ∑ _e ∈ G.edgeFinset \ G'.edgeFinset, (2 * (C_S / (n : ℝ)) ^ 2) :=
          sum_le_sum fun e he ↦ by
            obtain ⟨v, hvE, hw_img⟩ := mem_biUnion.mp (hsub he)
            obtain ⟨w, hw_int, rfl⟩ := mem_image.mp hw_img
            exact quad_edge_weight_le hα0.le hα1.le (hx_nn v)
              (hS_x v (mem_sdiff.mp (hE_def ▸ hvE)).1) (hx_nn w) (hS_x w (mem_inter.mp hw_int).1)
      _ = ((G.edgeFinset \ G'.edgeFinset).card : ℝ) * (2 * (C_S / (n : ℝ)) ^ 2) := by
          simp only [sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * ((m : ℝ) + Real.sqrt (n : ℝ)) * (2 * (C_S / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
  rw [dotProduct_alphaAdjMatrix_sub_eq_alphaEdgeQuad]
  have hlt := del_E_bound_lt hα0 hα1 (Nat.cast_nonneg m) hCS
    (Nat.cast_pos.mpr hE_ne.card_pos) (Nat.one_le_cast.mpr hn1) hB₁
  linarith

/-! ### 2. Lemma 3.11: `E = S \ R = ∅` -/

/-- **Lemma 3.11 (`\label{alpha E is empty}`)** (`main2.tex`, lines 757–767): when `0 < σ`
satisfies `3 c σ < 1 - α` and `(3 c + 1) σ < α (1 - α)`, for `n = |V|` sufficiently large every
`G ∈ SPEX_α(n, ℱ)` has `E = S \ R = ∅`, so every vertex of `L` is adjacent to every vertex of
`S = univ \ L`. -/
theorem exists_sdiff_commonNeighbors_eq_empty.{u} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {σ : ℝ}, 0 < σ → 3 * c * σ < 1 - α →
      (3 * c + 1) * σ < α * (1 - α) →
      ∃ N : ℕ, k ≤ N ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (x : V → ℝ) (z : V),
        N ≤ Fintype.card V → IsGraphInSPEXAlpha α ℱ G →
        (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x →
        let L := Finset.univ.filter fun u : V ↦ σ < x u
        let R := Finset.univ.filter fun u : V ↦ ∀ w ∈ L, G.Adj w u
        (Finset.univ \ L) \ R = ∅ := by
  obtain ⟨c₁, hc₁, hlem38⟩ := exists_card_filter_gt_eq_k.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨c₂, _, hlem39⟩ := exists_one_sub_alpha_le_of_gt_threshold.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨c₃, _, hlem310⟩ := exists_eigenweight_le_div_of_le_threshold.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨-, F', hF'_mem, m, _, hF'_sub⟩ :=
    not_familyFree_completeBipartite_infinite_of_spex_hyp hk hSPEX
  obtain ⟨N_free, hN_free⟩ :=
    Filter.eventually_atTop.mp (eventually_familyFree_join_top_bot_of_spex_hyp hSPEX)
  have hN_spex_ex : ∃ N_sp : ℕ,
      (∀ n', N_sp ≤ n' →
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n' - k))))) ∨
      (∀ n', N_sp ≤ n' → IsGraphInSPEX ℱ (joinTopEdgeBot k (n' - k))) := by
    rcases hSPEX with ha | hb
    · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ha; exact ⟨N₀, Or.inl hN₀⟩
    · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hb; exact ⟨N₀, Or.inr hN₀⟩
  obtain ⟨N_sp, hN_sp⟩ := hN_spex_ex
  let c : ℝ := max (max c₁ c₂) c₃
  refine ⟨c, hc₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun {σ} hσ h3cσ h3c1σ ↦ ?_⟩
  obtain ⟨N_deg, _, hdeg⟩ := exists_degree_ge_of_gt_threshold.{u} hk hα0 hα1 hσ hℱ hSPEX
  obtain ⟨N₃₈, _, hcardL⟩ :=
    hlem38 hσ (by nlinarith [le_max_left c₁ c₂, le_max_left (max c₁ c₂) c₃])
  obtain ⟨N₃₉, _, hxL⟩ :=
    hlem39 hσ (by nlinarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) c₃])
      (by nlinarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) c₃])
  obtain ⟨C_S, N₃₁₀, hCS_pos, _, hxS⟩ := hlem310 hσ (by nlinarith [le_max_right (max c₁ c₂) c₃])
  let B₁ : ℝ := 2 * C_S ^ 2 * ((m : ℝ) + 1) / (α * (1 - α) ^ 2) + 2
  let B₂ : ℝ := 2 * (m : ℝ) * C_S ^ 2 / (2 * (1 - α) ^ 2) + 2
  let B₃ : ℝ := (2 * (N_sp : ℝ) + 2) ^ 2 + 4
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max B₁ B₂) B₃)
  refine ⟨max (max (max (max N_free N_sp) (max N_deg N₃₈)) (max N₃₉ N₃₁₀)) (max (k + 2) M),
    by omega, fun {V} _ _ G _ x z hn hG hx_nn hx_le1 hxz heig ↦ ?_⟩
  classical
  dsimp only
  set n : ℕ := Fintype.card V
  set L : Finset V := Finset.univ.filter fun u : V ↦ σ < x u
  set S : Finset V := Finset.univ \ L
  set R : Finset V := Finset.univ.filter fun u : V ↦ ∀ w ∈ L, G.Adj w u
  set E : Finset V := S \ R
  by_contra hE_ne
  have hE_nonempty : E.Nonempty := nonempty_iff_ne_empty.mpr hE_ne
  have hn_M : M ≤ n := by omega
  have hG_free : FamilyFree ℱ G := (isGraphInSPEXAlpha_iff.mp hG).1
  have hL_card : L.card = k := hcardL G x z (by omega) hG hx_nn hx_le1 hxz heig
  have hL_deg := hdeg G x (by omega) hG hx_nn hx_le1 heig
  have hL_x := hxL G x z (by omega) hG hx_nn hx_le1 hxz heig
  have hS_x := hxS G x z (by omega) hG hx_nn hx_le1 hxz heig
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hR_sub_S : R ⊆ S := fun u hu ↦
    mem_sdiff.mpr ⟨mem_univ u, fun huL ↦ G.loopless.irrefl u ((mem_filter.mp hu).2 u huL)⟩
  have hdisj_EL : Disjoint E L :=
    disjoint_left.mpr fun u huE huL ↦ (mem_sdiff.mp (mem_sdiff.mp huE).1).2 huL
  have hdisj_LR : Disjoint L R :=
    disjoint_left.mpr fun u huL huR ↦ (mem_sdiff.mp (hR_sub_S huR)).2 huL
  have hR_ge : (n : ℝ) - Real.sqrt (n : ℝ) ≤ (R.card : ℝ) := by
    have hn_div : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]
    have hdeg_sub : ∀ w ∈ L, (n : ℝ) - Real.sqrt (n : ℝ) / ((k : ℝ) + 1) ≤ (G.degree w : ℝ) := by
      intro w hw; have h1 := hL_deg w hw
      have h2 : (1 - 1 / (((k : ℝ) + 1) * Real.sqrt (n : ℝ))) * (n : ℝ) =
          (n : ℝ) - Real.sqrt (n : ℝ) / ((k : ℝ) + 1) := by
        rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, mul_comm ((k : ℝ) + 1), ← div_div,
          hn_div]
      linarith
    have hR := card_commonNeighbors_ge G L (Real.sqrt (n : ℝ) / ((k : ℝ) + 1)) hdeg_sub
    rw [hL_card] at hR
    have hk_le : (k : ℝ) * (Real.sqrt (n : ℝ) / ((k : ℝ) + 1)) ≤ Real.sqrt (n : ℝ) := by
      rw [mul_div_assoc', mul_comm (k : ℝ), mul_div_assoc]
      exact mul_le_of_le_one_right hsqrt_pos.le ((div_le_one (by positivity)).mpr (by linarith))
    linarith
  have hE_le : (E.card : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hES_r : (E.card : ℝ) + (R.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((card_sdiff_add_card_eq_card hR_sub_S).trans_le (card_le_univ S))
    linarith
  have hdR_lt : ∀ v ∈ S, (G.neighborFinset v ∩ R).card < m := fun v hvS ↦
    card_neighborFinset_inter_lt_of_free hG_free hF'_mem hF'_sub hL_card hdisj_LR
      (fun a ha b hb ↦ (mem_filter.mp hb).2 a ha) (mem_sdiff.mp hvS).2
  let G' := moveEGraph G L E hdisj_EL
  have hB₁_le : B₁ ≤ (n : ℝ) :=
    ((le_max_left B₁ B₂).trans (le_max_left _ _)).trans (hM.trans (Nat.cast_le.mpr hn_M))
  have hquad1 : 0 < x ⬝ᵥ ((G'.convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x) :=
    moveEGraph_quad_sub_pos G hdisj_EL (z := z) hα0 hα1 hCS_pos (by omega) rfl rfl hE_nonempty
      hE_le hx_nn hL_x hS_x (fun v hvS ↦ (hdR_lt v hvS).le) hB₁_le
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 z; rw [hxz] at this; norm_num at this
  have hG'_not_free : ¬ FamilyFree ℱ G' := fun hfree' ↦ by
    have hlt := G.convexAdjSpectralRadius_lt_of_quad_sub_pos hx_ne heig hquad1
    have hle := convexAdjSpectralRadius_le_spexAlphaFamily_of_fintype (α := α) hfree'
    rw [← (isGraphInSPEXAlpha_iff.mp hG).2] at hle; linarith
  have hN_sp_le_kR : N_sp ≤ k + R.card := by
    have hB₃ : B₃ ≤ (n : ℝ) := (le_max_right _ _).trans (hM.trans (Nat.cast_le.mpr hn_M))
    have hsq_ge : 2 * (N_sp : ℝ) + 2 ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by positivity) hn_pos.le).mpr (by dsimp only [B₃] at hB₃; linarith)
    exact_mod_cast (show (N_sp : ℝ) ≤ (k : ℝ) + (R.card : ℝ) by
      nlinarith [Real.sq_sqrt hn_pos.le, Nat.cast_nonneg (α := ℝ) k,
        Nat.cast_nonneg (α := ℝ) N_sp])
  have hnot_cliq : ¬ G.IsClique (L : Set V) := by
    refine not_isClique_of_edges_in_R hk hG_free hL_card hdisj_LR
      (fun v hv u hu ↦ (mem_filter.mp hu).2 v hv) ?_
    rcases hN_sp with hsp_a | hsp_b
    · have hSPEX_a := hsp_a (k + R.card) hN_sp_le_kR
      rw [Nat.add_sub_cancel_left] at hSPEX_a; refine Or.inl ⟨hSPEX_a, ?_⟩
      by_contra! hzero; obtain ⟨eH⟩ := joinTopBot_iso_splitJoinGraph L hL_card
      have hfree_H :
          FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) :=
        (isGraphInSPEX_iff.mp (hsp_a n (by omega))).1
      refine hG'_not_free (fun F hF ⟨f⟩ ↦ hfree_H F hF ⟨⟨⟨eH ∘ f, fun {u w} huw ↦ ?_⟩,
        eH.injective.comp f.injective⟩⟩)
      have h1 : G'.Adj (f u) (f w) := f.toHom.map_adj huw
      refine eH.map_rel_iff.mpr (splitJoinGraph_adj.mpr ⟨h1.ne, fun ⟨huL, hwL⟩ ↦ ?_⟩)
      rcases moveEGraph_adj.mp h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨huE, hwE, hG_adj⟩
      · exact hwL h
      · exact huL h
      · have huR : f u ∈ R :=
          by_contra fun h ↦ huE (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, huL⟩, h⟩)
        have hwR : f w ∈ R :=
          by_contra fun h ↦ hwE (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hwL⟩, h⟩)
        have hpos : 0 < (G.induce (R : Set V)).edgeFinset.card := card_pos.mpr
          ⟨s(⟨f u, huR⟩, ⟨f w, hwR⟩), (G.induce (R : Set V)).mem_edgeFinset.mpr hG_adj⟩
        omega
    · have hSPEX_b := hsp_b (k + R.card) hN_sp_le_kR
      rw [Nat.add_sub_cancel_left] at hSPEX_b; refine Or.inr ⟨hSPEX_b, ?_⟩
      by_contra! hle1
      have hfree_H : FamilyFree ℱ (joinTopEdgeBot k (n - k)) :=
        (isGraphInSPEX_iff.mp (hsp_b n (by omega))).1
      have hS_card : S.card = n - k := by
        have h := card_sdiff_add_card_eq_card (subset_univ L)
        rw [card_univ, hL_card] at h; exact Nat.eq_sub_of_add_eq h
      let eqvL : L ≃ Fin k := L.equivFin.trans (finCongr hL_card)
      have hG'_R : ∀ u w : S, G'.Adj u.1 w.1 →
          ∃ huR : u.1 ∈ R, ∃ hwR : w.1 ∈ R,
            s(⟨u.1, huR⟩, ⟨w.1, hwR⟩) ∈ (G.induce (R : Set V)).edgeFinset := fun u w huw ↦ by
        rcases moveEGraph_adj.mp huw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨huE, hwE, hG_adj⟩
        · exact ((mem_sdiff.mp w.2).2 h).elim
        · exact ((mem_sdiff.mp u.2).2 h).elim
        · exact ⟨by_contra fun h ↦ huE (mem_sdiff.mpr ⟨u.2, h⟩),
            by_contra fun h ↦ hwE (mem_sdiff.mpr ⟨w.2, h⟩),
            (G.induce (R : Set V)).mem_edgeFinset.mpr hG_adj⟩
      have hmap_S : ∃ eqvS : S ≃ Fin (n - k), ∀ u w : S, G'.Adj u.1 w.1 →
          (edgePlusBot (n - k)).Adj (eqvS u) (eqvS w) := by
        by_cases h0 : (G.induce (R : Set V)).edgeFinset.card = 0
        · refine ⟨S.equivFin.trans (finCongr hS_card), fun u w huw ↦ ?_⟩
          obtain ⟨_, _, hmem⟩ := hG'_R u w huw; have := card_pos.mpr ⟨_, hmem⟩; omega
        · obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < (G.induce (R : Set V)).edgeFinset.card)
          have huniq : ∀ e ∈ (G.induce (R : Set V)).edgeFinset, e = e₀ := fun e he ↦
            Finset.card_le_one.mp (Nat.lt_succ_iff.mp hle1) e he e₀ he₀
          induction e₀ using Sym2.ind with | _ a b =>
          have hab : G.Adj a.1 b.1 := (G.induce (R : Set V)).mem_edgeFinset.mp he₀
          let eqvS0 : S ≃ Fin (n - k) := S.equivFin.trans (finCongr hS_card)
          let aS : S := ⟨a.1, hR_sub_S a.2⟩; let bS : S := ⟨b.1, hR_sub_S b.2⟩
          obtain ⟨π, hπa, hπb⟩ := perm_fin_send_pair_to_zero_one (by omega : 2 ≤ n - k)
            (a := eqvS0 aS) (b := eqvS0 bS)
            (eqvS0.injective.ne fun h ↦ hab.ne (congrArg (Subtype.val : S → V) h))
          refine ⟨eqvS0.trans π, fun u w huw ↦ ?_⟩
          obtain ⟨_, _, hmem⟩ := hG'_R u w huw
          rw [edgePlusBot_adj]; simp only [Equiv.trans_apply]
          rcases Sym2.eq_iff.mp (huniq _ hmem) with ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩
          · rw [show u = aS from Subtype.ext (congrArg (Subtype.val : R → V) hu1),
              show w = bS from Subtype.ext (congrArg (Subtype.val : R → V) hw1), hπa, hπb]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [show u = bS from Subtype.ext (congrArg (Subtype.val : R → V) hu1),
              show w = aS from Subtype.ext (congrArg (Subtype.val : R → V) hw1), hπa, hπb]
            exact Or.inr ⟨rfl, rfl⟩
      obtain ⟨eqvS, heqvS⟩ := hmap_S
      let e : V ≃ Fin k ⊕ Fin (n - k) := partitionEquiv L eqvL eqvS
      refine hG'_not_free (fun F hF ⟨f⟩ ↦ hfree_H F hF ⟨⟨⟨e ∘ f, fun {u w} huw ↦ ?_⟩,
        e.injective.comp f.injective⟩⟩)
      have h1 : G'.Adj (f u) (f w) := f.toHom.map_adj huw
      simp only [Function.comp_apply, e, partitionEquiv, Equiv.coe_fn_mk]
      by_cases huL : f u ∈ L <;> by_cases hwL : f w ∈ L <;> simp only [huL, hwL, ↓reduceDIte]
      · exact joinTopEdgeBot_adj_inl.mpr fun h ↦ h1.ne (congrArg Subtype.val (eqvL.injective h))
      · exact joinTopEdgeBot_adj_inl_inr _ _
      · exact joinTopEdgeBot_adj_inr_inl _ _
      · rw [joinTopEdgeBot_def, join_adj_inr]
        exact heqvS ⟨f u, mem_sdiff.mpr ⟨mem_univ _, huL⟩⟩
          ⟨f w, mem_sdiff.mpr ⟨mem_univ _, hwL⟩⟩ h1
  have hmissL : ∃ u₀ ∈ L, ∃ v₀ ∈ L, u₀ ≠ v₀ ∧ ¬ G'.Adj u₀ v₀ := by
    unfold SimpleGraph.IsClique Set.Pairwise at hnot_cliq; push Not at hnot_cliq
    obtain ⟨u₀, hu₀L, v₀, hv₀L, hne, hnadj⟩ := hnot_cliq
    refine ⟨u₀, hu₀L, v₀, hv₀L, hne, fun hG' ↦ ?_⟩
    rcases moveEGraph_adj.mp hG' with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h3⟩
    exacts [Finset.disjoint_left.mp hdisj_EL h1 hu₀L,
      Finset.disjoint_left.mp hdisj_EL h1 hv₀L, hnadj h3]
  have hdG'_S : ∀ u ∈ S, (G'.neighborFinset u ∩ S).card ≤ m := fun u huS ↦ by
    have hsub : G'.neighborFinset u ∩ S ⊆ G.neighborFinset u ∩ R := fun w hw ↦ by
      have huw := (SimpleGraph.mem_neighborFinset G' u w).mp (mem_inter.mp hw).1
      have hwS := (mem_inter.mp hw).2
      rcases moveEGraph_adj.mp huw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hwE, hG_adj⟩
      · exact ((mem_sdiff.mp hwS).2 h).elim
      · exact ((mem_sdiff.mp huS).2 h).elim
      · exact mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hG_adj,
          by_contra fun h ↦ hwE (mem_sdiff.mpr ⟨hwS, h⟩)⟩
    exact (card_le_card hsub).trans (hdR_lt u huS).le
  have hB₂_le : B₂ ≤ (n : ℝ) :=
    ((le_max_right B₁ B₂).trans (le_max_left _ _)).trans (hM.trans (Nat.cast_le.mpr hn_M))
  have hquad2 : 0 < x ⬝ᵥ (((splitJoinGraph L).convexAdjMatrix α - G'.convexAdjMatrix α) *ᵥ x) :=
    splitJoinGraph_quad_sub_pos G' hα0.le hα1 (by omega) hx_nn hL_x hS_x hmissL hdG'_S hB₂_le
  have hquad_tot :
      0 < x ⬝ᵥ (((splitJoinGraph L).convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x) := by
    have hsplit : (splitJoinGraph L).convexAdjMatrix α - G.convexAdjMatrix α =
        ((splitJoinGraph L).convexAdjMatrix α - G'.convexAdjMatrix α) +
          (G'.convexAdjMatrix α - G.convexAdjMatrix α) := by abel
    rw [hsplit, Matrix.add_mulVec, dotProduct_add]; linarith
  have hlt := G.convexAdjSpectralRadius_lt_of_quad_sub_pos hx_ne heig hquad_tot
  obtain ⟨eH⟩ := joinTopBot_iso_splitJoinGraph L hL_card
  have hG''_free : FamilyFree ℱ (splitJoinGraph L) :=
    (eH.familyFree_iff).mpr (hN_free n (by omega))
  have hle := convexAdjSpectralRadius_le_spexAlphaFamily_of_fintype (α := α) hG''_free
  rw [← (isGraphInSPEXAlpha_iff.mp hG).2] at hle; linarith

/-! ### 3. Lemma 3.12: `L` Induces a Clique -/

/-- **Lemma 3.12 (`\label{alpha left clique}`)** (`main2.tex`, lines 769–776): when `0 < σ`
satisfies `3 c σ < 1 - α` and `(3 c + 1) σ < α (1 - α)`, for `n = |V|` sufficiently large every
`G ∈ SPEX_α(n, ℱ)` satisfies `G.IsClique (L : Set V)`. -/
theorem exists_isClique_filter_gt.{u} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {σ : ℝ}, 0 < σ → 3 * c * σ < 1 - α →
      (3 * c + 1) * σ < α * (1 - α) →
      ∃ N : ℕ, k ≤ N ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (x : V → ℝ) (z : V),
        N ≤ Fintype.card V → IsGraphInSPEXAlpha α ℱ G →
        (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x →
        G.IsClique ((Finset.univ.filter fun u : V ↦ σ < x u : Finset V) : Set V) := by
  obtain ⟨c₁, hc₁, hlem38⟩ := exists_card_filter_gt_eq_k.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨c₂, _, hlem39⟩ := exists_one_sub_alpha_le_of_gt_threshold.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨c₃, _, hlem310⟩ := exists_eigenweight_le_div_of_le_threshold.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨c₄, _, hlem311⟩ := exists_sdiff_commonNeighbors_eq_empty.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨-, F', hF'_mem, m, _, hF'_sub⟩ :=
    not_familyFree_completeBipartite_infinite_of_spex_hyp hk hSPEX
  obtain ⟨N_free, hN_free⟩ :=
    Filter.eventually_atTop.mp (eventually_familyFree_join_top_bot_of_spex_hyp hSPEX)
  let c : ℝ := max (max c₁ c₂) (max c₃ c₄)
  refine ⟨c, hc₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun {σ} hσ h3cσ h3c1σ ↦ ?_⟩
  obtain ⟨N₃₈, _, hcardL⟩ := hlem38 hσ
    (by nlinarith [le_max_left c₁ c₂, le_max_left (max c₁ c₂) (max c₃ c₄)])
  obtain ⟨N₃₉, _, hxL⟩ := hlem39 hσ
    (by nlinarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) (max c₃ c₄)])
    (by nlinarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) (max c₃ c₄)])
  obtain ⟨C_S, N₃₁₀, _, _, hxS⟩ := hlem310 hσ
    (by nlinarith [le_max_left c₃ c₄, le_max_right (max c₁ c₂) (max c₃ c₄)])
  obtain ⟨N₃₁₁, _, hE_emp⟩ := hlem311 hσ
    (by nlinarith [le_max_right c₃ c₄, le_max_right (max c₁ c₂) (max c₃ c₄)])
    (by nlinarith [le_max_right c₃ c₄, le_max_right (max c₁ c₂) (max c₃ c₄)])
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * (m : ℝ) * C_S ^ 2 / (2 * (1 - α) ^ 2) + 2)
  refine ⟨max (max (max N_free N₃₈) (max N₃₉ N₃₁₀)) (max N₃₁₁ (max k M)), by omega,
    fun {V} _ _ G _ x z hn hG hx_nn hx_le1 hxz heig ↦ ?_⟩
  classical
  by_contra hnot_cliq
  set n : ℕ := Fintype.card V; set L : Finset V := Finset.univ.filter fun u : V ↦ σ < x u
  set S : Finset V := Finset.univ \ L
  set R : Finset V := Finset.univ.filter fun u : V ↦ ∀ w ∈ L, G.Adj w u
  have hG_free : FamilyFree ℱ G := (isGraphInSPEXAlpha_iff.mp hG).1
  have hL_card : L.card = k := hcardL G x z (by omega) hG hx_nn hx_le1 hxz heig
  have hL_x := hxL G x z (by omega) hG hx_nn hx_le1 hxz heig
  have hS_x := hxS G x z (by omega) hG hx_nn hx_le1 hxz heig
  have hSR_emp : S \ R = ∅ := hE_emp G x z (by omega) hG hx_nn hx_le1 hxz heig
  have hS_sub_R : S ⊆ R := sdiff_eq_empty_iff_subset.mp hSR_emp
  have hdS_lt : ∀ v ∈ S, (G.neighborFinset v ∩ S).card < m := fun v hvS ↦
    card_neighborFinset_inter_lt_of_free hG_free hF'_mem hF'_sub hL_card disjoint_sdiff_self_right
      (fun a ha b hb ↦ (mem_filter.mp (hS_sub_R hb)).2 a ha) (mem_sdiff.mp hvS).2
  have hmiss : ∃ u₀ ∈ L, ∃ v₀ ∈ L, u₀ ≠ v₀ ∧ ¬ G.Adj u₀ v₀ := by
    unfold SimpleGraph.IsClique Set.Pairwise at hnot_cliq; push Not at hnot_cliq
    obtain ⟨u₀, hu₀, v₀, hv₀, hne, hnadj⟩ := hnot_cliq; exact ⟨u₀, hu₀, v₀, hv₀, hne, hnadj⟩
  have hB₂ : 2 * (m : ℝ) * C_S ^ 2 / (2 * (1 - α) ^ 2) + 2 ≤ (n : ℝ) :=
    hM.trans (Nat.cast_le.mpr (by omega))
  have hquad : 0 < x ⬝ᵥ (((splitJoinGraph L).convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x) :=
    splitJoinGraph_quad_sub_pos G hα0.le hα1 (by omega) hx_nn hL_x hS_x hmiss
      (fun u huS ↦ (hdS_lt u huS).le) hB₂
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 z; rw [hxz] at this; norm_num at this
  have hlt := G.convexAdjSpectralRadius_lt_of_quad_sub_pos hx_ne heig hquad
  obtain ⟨eH⟩ := joinTopBot_iso_splitJoinGraph L hL_card
  have hle := convexAdjSpectralRadius_le_spexAlphaFamily_of_fintype (α := α)
    ((eH.familyFree_iff).mpr (hN_free n (by omega)))
  rw [← (isGraphInSPEXAlpha_iff.mp hG).2] at hle; linarith

/-! ### 4. Theorem 1.5 (`\label{thm spex to alpha}`) -/

private lemma spexAlpha_contains_join_top_bot_eventually {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∀ᶠ n : ℕ in Filter.atTop, k + 2 ≤ n ∧ ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXAlphaFamily n α ℱ →
      ∃ e : Fin n ≃ Fin k ⊕ Fin (n - k),
        (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) ≤ G.comap e.symm := by
  classical
  obtain ⟨c₁, hc₁, hlem38⟩ := exists_card_filter_gt_eq_k.{0} hk hα0 hα1 hℱ hSPEX
  obtain ⟨c₂, _, hlem311⟩ := exists_sdiff_commonNeighbors_eq_empty.{0} hk hα0 hα1 hℱ hSPEX
  obtain ⟨c₃, _, hlem312⟩ := exists_isClique_filter_gt.{0} hk hα0 hα1 hℱ hSPEX
  let c : ℝ := max (max c₁ c₂) c₃
  have hc_ge1 : 1 ≤ c := hc₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  let σ : ℝ := min ((1 - α) / (6 * c)) (α * (1 - α) / (2 * (3 * c + 1)))
  have hσ_pos : 0 < σ := lt_min (by positivity) (by positivity)
  have h3cσ : 3 * c * σ < 1 - α := by
    have h2 : 3 * c * ((1 - α) / (6 * c)) = (1 - α) / 2 := by
      field_simp [show c ≠ 0 by linarith]; ring
    nlinarith [min_le_left ((1 - α) / (6 * c)) (α * (1 - α) / (2 * (3 * c + 1)))]
  have h3c1σ : (3 * c + 1) * σ < α * (1 - α) := by
    have h2 : (3 * c + 1) * (α * (1 - α) / (2 * (3 * c + 1))) = α * (1 - α) / 2 := by
      field_simp [show 3 * c + 1 ≠ 0 by linarith]
    nlinarith [min_le_right ((1 - α) / (6 * c)) (α * (1 - α) / (2 * (3 * c + 1))),
      mul_pos hα0 (sub_pos.mpr hα1)]
  obtain ⟨N₃₈, _, hcardL⟩ :=
    hlem38 hσ_pos (by nlinarith [le_max_left c₁ c₂, le_max_left (max c₁ c₂) c₃])
  obtain ⟨N₃₁₁, _, hE_emp⟩ := hlem311 hσ_pos
    (by nlinarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) c₃])
    (by nlinarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) c₃])
  obtain ⟨N₃₁₂, _, hcliqL⟩ := hlem312 hσ_pos (by nlinarith [le_max_right (max c₁ c₂) c₃])
    (by nlinarith [le_max_right (max c₁ c₂) c₃])
  refine Filter.eventually_atTop.mpr ⟨max (max N₃₈ N₃₁₁) (max N₃₁₂ (k + 2)), fun n hn ↦ ⟨by omega,
    fun G hG_mem ↦ ?_⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hG : IsGraphInSPEXAlpha α ℱ G := isGraphInSPEXAlpha_fin_iff.mpr hG_mem
  obtain ⟨x, z, hx_nn, hx_le1, hxz, heig⟩ :=
    exists_max_one_nonneg_eigenvector_alphaSpectralRadius G hα0.le hα1.le
  set L : Finset (Fin n) := Finset.univ.filter fun u ↦ σ < x u
  set S : Finset (Fin n) := Finset.univ \ L
  set R : Finset (Fin n) := Finset.univ.filter fun u ↦ ∀ w ∈ L, G.Adj w u
  have hL_card : L.card = k :=
    hcardL G x z (by rw [Fintype.card_fin]; omega) hG hx_nn hx_le1 hxz heig
  have hSR_emp : S \ R = ∅ := by
    convert hE_emp G x z (by rw [Fintype.card_fin]; omega) hG hx_nn hx_le1 hxz heig
  have hL_cliq : G.IsClique (L : Set (Fin n)) :=
    hcliqL G x z (by rw [Fintype.card_fin]; omega) hG hx_nn hx_le1 hxz heig
  have hS_sub_R : S ⊆ R := sdiff_eq_empty_iff_subset.mp hSR_emp
  have hS_card : S.card = n - k := by
    have h := card_sdiff_add_card_eq_card (subset_univ L)
    rw [card_univ, Fintype.card_fin, hL_card] at h; exact Nat.eq_sub_of_add_eq h
  let eqvL : L ≃ Fin k := L.equivFin.trans (finCongr hL_card)
  let eqvS : S ≃ Fin (n - k) := S.equivFin.trans (finCongr hS_card)
  refine ⟨partitionEquiv L eqvL eqvS, fun x y hxy ↦ ?_⟩
  rcases x with i | j <;> rcases y with i' | j'
  · exact hL_cliq (eqvL.symm i).2 (eqvL.symm i').2
      fun h ↦ (join_adj_inl.mp hxy) (eqvL.symm.injective (Subtype.ext h))
  · exact (mem_filter.mp (hS_sub_R (eqvS.symm j').2)).2 _ (eqvL.symm i).2
  · exact ((mem_filter.mp (hS_sub_R (eqvS.symm j).2)).2 _ (eqvL.symm i').2).symm
  · exact (join_adj_inr.mp hxy).elim

/-- **Theorem 1.5(a) (`\label{thm spex to alpha}`)** (`main2.tex`, lines 177–183 & 778–779):
under the forbidden-forest or `ex(n, ℱ) = O(n)` hypothesis, if `K_k + \overline{K_{n - k}}`
eventually lies in `SPEX(n, ℱ)` (`k ≥ 1`), then for every `α ∈ (0, 1)` and sufficiently large `n`,
`G ∈ SPEX_α(n, ℱ)` iff `G ≃g K_k + \overline{K_{n - k}}`. -/
theorem spexAlphaFamily_eq_join_top_bot_eventually {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX : ∀ᶠ n in Filter.atTop,
      IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXAlphaFamily n α ℱ ↔
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) := by
  classical
  have hcont := spexAlpha_contains_join_top_bot_eventually hk hα0 hα1 hℱ (Or.inl hSPEX)
  refine (hcont.and hSPEX).mono fun n ⟨⟨hn2, hsub⟩, hSPEX_n⟩ G ↦ ?_
  let H := (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))
  have hsat : IsFamilySaturated ℱ H :=
    isFamilySaturated_of_isGraphInSPEX hSPEX_n (connected_join_top hk _)
  have hfwd : ∀ K : SimpleGraph (Fin n), K ∈ SPEXAlphaFamily n α ℱ → Nonempty (K ≃g H) := by
    intro K hK_mem; obtain ⟨e, hle⟩ := hsub K hK_mem
    let K₀ := K.comap e.symm; let φ₀ : K₀ ≃g K := Iso.comap e.symm K
    have hK₀_free : FamilyFree ℱ K₀ := φ₀.familyFree_iff.mpr (mem_SPEXAlphaFamily_iff.mp hK_mem).1
    have heq : K₀ = H := by
      ext u w; refine ⟨fun huw ↦ ?_, fun huw ↦ hle huw⟩
      by_contra hnH
      refine hsat.not_familyFree_sup_edge huw.ne hnH
        (fun F hF ⟨f⟩ ↦ hK₀_free F hF ⟨(Copy.ofLE _ _ ?_).comp f⟩)
      refine sup_le hle ?_; intro a b hab; rw [SimpleGraph.edge_adj] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huw; exact huw.symm]
    exact ⟨φ₀.symm.trans (heq ▸ Iso.refl)⟩
  refine ⟨hfwd G, fun ⟨φ⟩ ↦ ?_⟩
  have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  let e0 : Fin k ⊕ Fin (n - k) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  obtain ⟨K, hK_mem⟩ := exists_mem_SPEXAlphaFamily (n := n) (α := α) (ℱ := ℱ)
    ⟨H.comap e0.symm, ((Iso.comap e0.symm H).familyFree_iff).mpr hsat.familyFree⟩
  obtain ⟨ψ⟩ := hfwd K hK_mem; exact mem_SPEXAlphaFamily_of_iso hK_mem (ψ.trans φ.symm)

/-- **Theorem 1.5(b) (`\label{thm spex to alpha}`)** (`main2.tex`, lines 177–183 & 778–779):
under the forbidden-forest or `ex(n, ℱ) = O(n)` hypothesis, if `joinTopEdgeBot k (n - k)`
eventually lies in `SPEX(n, ℱ)` (`k ≥ 1`), then for every `α ∈ (0, 1)` and sufficiently large `n`,
`G ∈ SPEX_α(n, ℱ)` iff `G ≃g joinTopEdgeBot k (n - k)`. -/
theorem spexAlphaFamily_eq_joinTopEdgeBot_eventually {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX : ∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXAlphaFamily n α ℱ ↔ Nonempty (G ≃g joinTopEdgeBot k (n - k)) := by
  classical
  have hcont := spexAlpha_contains_join_top_bot_eventually hk hα0 hα1 hℱ (Or.inr hSPEX)
  refine (hcont.and hSPEX).mono fun n ⟨⟨hn2, hsub⟩, hSPEX_n⟩ G ↦ ?_
  let H := joinTopEdgeBot k (n - k)
  have hsat : IsFamilySaturated ℱ H :=
    isFamilySaturated_of_isGraphInSPEX hSPEX_n (connected_joinTopEdgeBot hk (n - k))
  have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hfwd : ∀ K : SimpleGraph (Fin n), K ∈ SPEXAlphaFamily n α ℱ → Nonempty (K ≃g H) := by
    intro K hK_mem; obtain ⟨e, hle⟩ := hsub K hK_mem
    let K₀ := K.comap e.symm; let φ₀ : K₀ ≃g K := Iso.comap e.symm K
    have hK₀_free : FamilyFree ℱ K₀ := φ₀.familyFree_iff.mpr (mem_SPEXAlphaFamily_iff.mp hK_mem).1
    let X : SimpleGraph (Fin (n - k)) := K₀.comap Sum.inr
    have hX_pos : 1 ≤ X.edgeFinset.card := by
      by_contra! h0
      have hK₀_eq : K₀ = (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) := by
        ext (a | b) (a' | b')
        · exact ⟨fun h ↦ join_adj_inl.mpr fun heq ↦ h.ne (congrArg Sum.inl heq), fun h ↦ hle h⟩
        · exact ⟨fun _ ↦ trivial, fun h ↦ hle h⟩
        · exact ⟨fun _ ↦ trivial, fun h ↦ hle h⟩
        · refine ⟨fun h ↦ ?_, fun h ↦ h.elim⟩
          have hp := card_pos.mpr ⟨s(b, b'), X.mem_edgeFinset.mpr h⟩; omega
      have hlt_graph : K₀ < H := lt_of_le_of_ne (by
        rw [hK₀_eq]; rintro (a | b) (a' | b') h <;> simp_all [H, joinTopEdgeBot_def]) fun heq ↦ by
        have hadj : H.Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩) :=
          joinTopEdgeBot_adj_inr.mpr (Or.inl ⟨rfl, rfl⟩)
        rw [← heq, hK₀_eq] at hadj; exact hadj.elim
      have hlt_rad := (connected_joinTopEdgeBot hk (n - k)).convexAdjSpectralRadius_lt_of_lt_right
        hlt_graph hα0.le hα1
      have hK₀_rad : K₀.convexAdjSpectralRadius α = spexAlphaFamily n α ℱ := by
        rw [φ₀.convexAdjSpectralRadius_eq α]; exact (mem_SPEXAlphaFamily_iff.mp hK_mem).2
      have hH_le : H.convexAdjSpectralRadius α ≤ spexAlphaFamily n α ℱ := by
        simpa [hcard] using
          convexAdjSpectralRadius_le_spexAlphaFamily_of_fintype (α := α) hsat.familyFree
      linarith
    have hX_le1 : X.edgeFinset.card ≤ 1 := by
      by_contra! hge2
      obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp hge2
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      have hab : K₀.Adj (.inr a) (.inr b) := X.mem_edgeFinset.mp he₁
      have hcd : K₀.Adj (.inr c) (.inr d) := X.mem_edgeFinset.mp he₂
      obtain ⟨π, hπa, hπb⟩ := perm_fin_send_pair_to_zero_one (by omega : 2 ≤ n - k)
        (fun h ↦ hab.ne (congrArg Sum.inr h))
      let σe : Fin k ⊕ Fin (n - k) ≃ Fin k ⊕ Fin (n - k) := Equiv.sumCongr (Equiv.refl _) π
      let K₁ := K₀.comap σe.symm
      have hH_le_K₁ : H ≤ K₁ := by
        rintro (u | u) (w | w) huw
        · exact hle (join_adj_inl.mpr (joinTopEdgeBot_adj_inl.mp huw))
        · exact hle (join_adj_inl_inr _ _)
        · exact hle (join_adj_inr_inl _ _)
        · rw [joinTopEdgeBot_adj_inr] at huw
          change K₀.Adj (.inr (π.symm u)) (.inr (π.symm w))
          rcases huw with ⟨hu0, hw1⟩ | ⟨hu1, hw0⟩
          · rw [show π.symm u = a from π.injective (Fin.ext (by simp [hπa, hu0])),
              show π.symm w = b from π.injective (Fin.ext (by simp [hπb, hw1]))]; exact hab
          · rw [show π.symm u = b from π.injective (Fin.ext (by simp [hπb, hu1])),
              show π.symm w = a from π.injective (Fin.ext (by simp [hπa, hw0]))]; exact hab.symm
      have hnadj : ¬ H.Adj (.inr (π c)) (.inr (π d)) := by
        rw [joinTopEdgeBot_adj_inr]; rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
        · have hc : c = a := π.injective (Fin.ext (by rw [h0, hπa]))
          have hd : d = b := π.injective (Fin.ext (by rw [h1, hπb]))
          exact hne12 (by subst hc hd; rfl)
        · have hc : c = b := π.injective (Fin.ext (by rw [h1, hπb]))
          have hd : d = a := π.injective (Fin.ext (by rw [h0, hπa]))
          exact hne12 (by subst hc hd; exact Sym2.eq_swap)
      have hK₁_free : FamilyFree ℱ K₁ := ((Iso.comap σe.symm K₀).familyFree_iff).mpr hK₀_free
      refine hsat.not_familyFree_sup_edge
        (fun h ↦ hcd.ne (congrArg Sum.inr (π.injective (Sum.inr.inj h)))) hnadj
        (fun F hF ⟨f⟩ ↦ hK₁_free F hF ⟨(Copy.ofLE _ _ ?_).comp f⟩)
      refine sup_le hH_le_K₁ ?_; intro x y hxy; rw [SimpleGraph.edge_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change K₀.Adj (.inr (π.symm (π c))) (.inr (π.symm (π d))); simpa using hcd
      · change K₀.Adj (.inr (π.symm (π d))) (.inr (π.symm (π c))); simpa using hcd.symm
    obtain ⟨e₀, he₀⟩ := card_pos.mp hX_pos
    have huniq : ∀ e' ∈ X.edgeFinset, e' = e₀ := fun e' he' ↦
      Finset.card_le_one.mp hX_le1 e' he' e₀ he₀
    induction e₀ using Sym2.ind with | _ a b =>
    have hab : K₀.Adj (.inr a) (.inr b) := X.mem_edgeFinset.mp he₀
    obtain ⟨π, hπa, hπb⟩ := perm_fin_send_pair_to_zero_one (by omega : 2 ≤ n - k)
      (fun h ↦ hab.ne (congrArg Sum.inr h))
    let σe : Fin k ⊕ Fin (n - k) ≃ Fin k ⊕ Fin (n - k) := Equiv.sumCongr (Equiv.refl _) π
    refine ⟨φ₀.symm.trans ⟨σe, fun {x y} ↦ ?_⟩⟩
    rcases x with u | u <;> rcases y with w | w <;> simp only [σe, Equiv.sumCongr_apply,
      Equiv.refl_apply, Sum.map_inl, Sum.map_inr, joinTopEdgeBot_adj_inl,
      joinTopEdgeBot_adj_inl_inr, joinTopEdgeBot_adj_inr_inl, joinTopEdgeBot_adj_inr, H]
    · exact ⟨fun h ↦ hle h, fun h heq ↦ h.ne (congrArg Sum.inl heq)⟩
    · exact ⟨fun _ ↦ hle (join_adj_inl_inr _ _), fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ hle (join_adj_inr_inl _ _), fun _ ↦ trivial⟩
    · refine ⟨?_, fun huw ↦ ?_⟩
      · rintro (⟨hu0, hw1⟩ | ⟨hu1, hw0⟩)
        · rw [show u = a from π.injective (Fin.ext (by rw [hu0, hπa])),
            show w = b from π.injective (Fin.ext (by rw [hw1, hπb]))]; exact hab
        · rw [show u = b from π.injective (Fin.ext (by rw [hu1, hπb])),
            show w = a from π.injective (Fin.ext (by rw [hw0, hπa]))]; exact hab.symm
      · rcases Sym2.eq_iff.mp (huniq s(u, w) (X.mem_edgeFinset.mpr huw)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hπa, hπb]; exact Or.inl ⟨rfl, rfl⟩
        · rw [hπa, hπb]; exact Or.inr ⟨rfl, rfl⟩
  refine ⟨hfwd G, fun ⟨φ⟩ ↦ ?_⟩
  let e0 : Fin k ⊕ Fin (n - k) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  obtain ⟨K, hK_mem⟩ := exists_mem_SPEXAlphaFamily (n := n) (α := α) (ℱ := ℱ)
    ⟨H.comap e0.symm, ((Iso.comap e0.symm H).familyFree_iff).mpr hsat.familyFree⟩
  obtain ⟨ψ⟩ := hfwd K hK_mem; exact mem_SPEXAlphaFamily_of_iso hK_mem (ψ.trans φ.symm)

/-- **Theorem 1.5 (`\label{thm spex to alpha}`, unified)** (`main2.tex`, lines 177–183):
combines Cases (a) and (b) for any `1 ≤ k`, `α ∈ (0, 1)`, and forbidden family `ℱ` satisfying the
forbidden-forest or linear-Turán hypothesis. -/
theorem spexAlphaFamily_eq_of_spex_eventually {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))) :
    ((∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXAlphaFamily n α ℱ ↔
          Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∧
    ((∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k))) →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXAlphaFamily n α ℱ ↔ Nonempty (G ≃g joinTopEdgeBot k (n - k))) :=
  ⟨spexAlphaFamily_eq_join_top_bot_eventually hk hα0 hα1 hℱ,
    spexAlphaFamily_eq_joinTopEdgeBot_eventually hk hα0 hα1 hℱ⟩

/-! ### 5. Concrete Intended-Domain Witness and `k = 0` Sharpness -/

/-- **Intended-domain witness for Theorem 1.5**: for every `k ≥ 1`, the `(k + 1)`-edge matching
family `ℱ_k = {toFinGraphSigma (M_{2k + 2})}` satisfies BOTH hypotheses of Theorem 1.5:
1. It contains a bipartite graph `F` with a vertex `v₀` such that `F - v₀` is a forest.
2. Its Turán number satisfies `ex(n, ℱ_k) = O(n)`. -/
theorem matchingFamily_satisfies_alpha_hyp {k : ℕ} (hk : 1 ≤ k) :
    let M := sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))
    let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) := {toFinGraphSigma M}
    (∃ F ∈ ℱ, F.2.IsBipartite ∧
      ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∧
    ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  intro M ℱ
  let F := toFinGraphSigma M; let iso : F.2 ≃g M := toFinGraphSigmaIso M
  have hBipM : M.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun x ↦ x.2) fun {x y} hxy ↦ by
      rcases x with ⟨ix, jx⟩; rcases y with ⟨iy, jy⟩
      obtain ⟨rfl, hne⟩ :=
        (sigmaGraph_adj_mk (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2))) jx jy).mp hxy
      exact hne⟩
  have hAcycM : M.IsAcyclic := fun u c hc ↦ by
    match c with
    | .nil => exact hc.ne_nil rfl
    | .cons h1 .nil => exact M.loopless.irrefl _ h1
    | .cons h1 (.cons h2 rest) =>
      rename_i v w
      have hw : w = u := by
        rcases u with ⟨iu, ju⟩; rcases v with ⟨iv, jv⟩; rcases w with ⟨iw, jw⟩
        obtain ⟨rfl, n1⟩ :=
          (sigmaGraph_adj_mk (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2))) ju jv).mp h1
        obtain ⟨rfl, n2⟩ :=
          (sigmaGraph_adj_mk (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2))) jv jw).mp h2
        have hju := ju.isLt; have hjv := jv.isLt; have hjw := jw.isLt
        have hn1 : ju.val ≠ jv.val := fun h ↦ n1 (Fin.ext h)
        have hn2 : jv.val ≠ jw.val := fun h ↦ n2 (Fin.ext h)
        have hjw : jw = ju := Fin.ext (by omega)
        subst hjw; rfl
      subst hw
      have hnd := hc.edges_nodup
      simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inl Sym2.eq_swap)
  have hinj_hom : Function.Injective iso.toHom := iso.injective
  have hAcycF : F.2.IsAcyclic := fun u c hc ↦ hAcycM (c.map iso.toHom) (by
    have h3 : 3 ≤ c.length := hc.three_le_length
    rw [Walk.isCycle_def] at hc ⊢
    refine ⟨(Walk.isTrail_def _).mpr ?_, ?_, ?_⟩
    · rw [Walk.edges_map, List.nodup_map_iff (Sym2.map.injective hinj_hom)]
      exact (Walk.isTrail_def _).mp hc.1
    · intro hnil; have hlen : (c.map iso.toHom).length = 0 := by rw [hnil]; rfl
      rw [Walk.length_map] at hlen; omega
    · rw [Walk.support_map, ← List.map_tail, List.nodup_map_iff hinj_hom]; exact hc.2.2)
  have hF1_pos : 0 < F.1 := by
    change 0 < Fintype.card (Σ _ : Fin (k + 1), Fin 2); rw [Fintype.card_sigma]; simp
  refine ⟨⟨F, Set.mem_singleton F, ⟨(Classical.choice hBipM).comp iso.toHom⟩,
    ⟨0, hF1_pos⟩, hAcycF.induce _⟩, ?_⟩
  let C : ℝ := (k : ℝ) + (k.choose 2 : ℝ) + ((2 * k + 1).choose 2 : ℝ) + 1
  refine (isBigO_exFamily_iff ℱ).mpr ⟨C, by positivity, fun n ↦ ?_⟩
  rw [show exFamily n ℱ = extremalNumber n M from exFamily_singleton_toFinGraphSigma M]
  have hc1 := Nat.cast_nonneg (α := ℝ) (k.choose 2)
  have hc2 := Nat.cast_nonneg (α := ℝ) ((2 * k + 1).choose 2)
  by_cases hn : 2 * k + 1 ≤ n
  · rw [extremalNumber_matchingGraph_eq hn, Nat.cast_max, Nat.cast_add, Nat.cast_mul]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hr : (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n k)) (Nat.cast_nonneg k)
    exact max_le (by dsimp [C]; nlinarith) (by dsimp [C]; nlinarith)
  · have hch : extremalNumber n M ≤ n.choose 2 := by
      rw [← exFamily_singleton_toFinGraphSigma M]; exact exFamily_le_choose_two n ℱ
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hmul : n * (n - 1) ≤ 2 * (k * n) := by
      rw [← mul_assoc, mul_comm _ n]; exact Nat.mul_le_mul_left n (by omega)
    have hr : (extremalNumber n M : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      exact_mod_cast (hch.trans (Nat.le_of_mul_le_mul_left (h2.trans_le hmul) zero_lt_two))
    dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma familyFree_p3_iff_maxDegree_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    FamilyFree {toFinGraphSigma (pathGraph 3)} G ↔ G.maxDegree ≤ 1 := by
  classical
  rw [familyFree_singleton_toFinGraphSigma]
  refine ⟨fun hfree ↦ G.maxDegree_le_of_forall_degree_le 1 fun v ↦ ?_, fun hdeg ⟨f⟩ ↦ ?_⟩
  · by_contra! hgt
    rw [← card_neighborFinset_eq_degree] at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hva : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp ha
    have hvb : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).mp hb
    let g : Fin 3 → V := fun i ↦ if i.val = 0 then a else if i.val = 1 then v else b
    refine hfree ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, fun i j heq ↦ ?_⟩⟩
    · rw [pathGraph_adj] at hij; have hi := i.isLt; have hj := j.isLt
      rcases hij with h1 | h1 <;> dsimp only [g]
      · by_cases hi0 : i.val = 0
        · simp [hi0, show j.val = 1 by omega, hva.symm]
        · simp [show i.val = 1 by omega, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hvb]
      · by_cases hj0 : j.val = 0
        · simp [hj0, show i.val = 1 by omega, hva]
        · simp [show j.val = 1 by omega, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
            hvb.symm]
    · change g i = g j at heq; dsimp only [g] at heq; have hi := i.isLt; have hj := j.isLt
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        simp only [hi0, hi1, hj0, hj1, ↓reduceIte] at heq
      all_goals try exact Fin.ext (by omega)
      exacts [(hva.symm.ne heq).elim, (hab heq).elim, (hva.ne heq).elim,
        (hvb.ne heq).elim, (hab.symm heq).elim, (hvb.symm.ne heq).elim]
  · have h01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
    have h12 : (pathGraph 3).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
    have hpair : ({f 0, f 2} : Finset V) ⊆ G.neighborFinset (f 1) := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx2
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (f.toHom.map_adj h01).symm
      · exact (mem_singleton.mp hx2) ▸
          (SimpleGraph.mem_neighborFinset G _ _).mpr (f.toHom.map_adj h12)
    have hcard := (card_le_card hpair).trans
      ((card_neighborFinset_eq_degree G (f 1)).trans_le ((G.degree_le_maxDegree _).trans hdeg))
    have h02 : f (0 : Fin 3) ≠ f (2 : Fin 3) := f.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    rw [card_pair h02] at hcard; omega

private lemma one_le_alphaSpectralRadius_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : 1 ≤ G.convexAdjSpectralRadius α := by
  let c : V → ℝ := fun z ↦ if z = u ∨ z = v then 1 else 0
  have hc_ne : c ≠ 0 := fun h0 ↦ by have := congrFun h0 u; simp [c] at this
  have hfilt : (Finset.univ.filter fun z : V ↦ z = u ∨ z = v) = {u, v} := by ext z; simp
  have hcc : c ⬝ᵥ c = 2 := by
    calc c ⬝ᵥ c = ∑ z : V, (if z = u ∨ z = v then (1 : ℝ) else 0) :=
          sum_congr rfl fun z _ ↦ by dsimp only [c]; split_ifs <;> ring
      _ = ((Finset.univ.filter fun z : V ↦ z = u ∨ z = v).card : ℝ) := by
          rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul, mul_one]
      _ = 2 := by rw [hfilt, card_pair huv.ne]; norm_num
  refine G.le_convexAdjSpectralRadius_of_dotProduct_mulVec α hc_ne ?_
  rw [one_mul, hcc, G.dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset α c]
  have hval : (2 : ℝ) ≤ alphaEdgeQuad α c s(u, v) := by
    rw [alphaEdgeQuad_mk]; simp only [c, true_or, or_true, ↓reduceIte]; linarith
  exact hval.trans (single_le_sum (fun e _ ↦ alphaEdgeQuad_nonneg hα0 hα1
    (fun z ↦ by dsimp only [c]; split_ifs <;> norm_num) e) (G.mem_edgeFinset.mpr huv))

/-- **`k = 0` sharpness of Theorem 1.5(b)**: `1 ≤ k` cannot be relaxed to `k = 0`. For
`ℱ = {toFinGraphSigma (pathGraph 3)}`, `ℱ` satisfies the bipartite forest-after-deletion
hypothesis and `joinTopEdgeBot 0 n ∈ SPEX(n, ℱ)` for all `n ≥ 2`, yet for all `n ≥ 4`
(e.g. `n = 4`) and `α ∈ (0, 1)`, `maximalUnion (pathGraph 2) n ∈ SPEX_α(n, ℱ)` is
non-isomorphic to `joinTopEdgeBot 0 n`. -/
theorem not_spexAlpha_unique_zero_joinTopEdgeBot_p3 :
    let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) := {toFinGraphSigma (pathGraph 3)}
    (∃ F ∈ ℱ, F.2.IsBipartite ∧
      ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∧
    (∀ n : ℕ, 2 ≤ n → IsGraphInSPEX ℱ (joinTopEdgeBot 0 n)) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 →
      maximalUnion (pathGraph 2) 4 ∈ SPEXAlphaFamily 4 α ℱ ∧
        ¬ Nonempty (maximalUnion (pathGraph 2) 4 ≃g joinTopEdgeBot 0 4)) ∧
    (∀ {n : ℕ}, 4 ≤ n → ∀ {α : ℝ}, 0 < α → α < 1 →
      maximalUnion (pathGraph 2) n ∈ SPEXAlphaFamily n α ℱ ∧
        ¬ Nonempty (maximalUnion (pathGraph 2) n ≃g joinTopEdgeBot 0 n)) := by
  intro ℱ
  have hhyp : ∃ F ∈ ℱ, F.2.IsBipartite ∧
      ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic := by
    let F := toFinGraphSigma (pathGraph 3); let iso : F.2 ≃g pathGraph 3 := toFinGraphSigmaIso _
    have hBipP : (pathGraph 3).IsBipartite :=
      ⟨SimpleGraph.Coloring.mk (fun i : Fin 3 ↦ (⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2))
        fun {i j} hij ↦ by rw [pathGraph_adj] at hij; simp only [ne_eq, Fin.ext_iff]; omega⟩
    let v₀ : Fin F.1 := iso.symm 1
    have hnadj : ∀ x y : ({v₀}ᶜ : Set (Fin F.1)),
        ¬ (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).Adj x y := fun x y hxy ↦ by
      have hadj : (pathGraph 3).Adj (iso x.1) (iso y.1) := iso.map_rel_iff.mpr hxy
      have hx1 : (iso x.1).val ≠ 1 := fun h ↦
        x.2 (iso.injective (by rw [iso.apply_symm_apply]; exact Fin.ext h))
      have hy1 : (iso y.1).val ≠ 1 := fun h ↦
        y.2 (iso.injective (by rw [iso.apply_symm_apply]; exact Fin.ext h))
      rw [pathGraph_adj] at hadj; have := (iso x.1).isLt; have := (iso y.1).isLt; omega
    refine ⟨F, Set.mem_singleton F, ⟨(Classical.choice hBipP).comp iso.toHom⟩, v₀,
      fun u c hc ↦ ?_⟩
    cases c with | nil => exact hc.ne_nil rfl | cons h _ => exact (hnadj _ _ h).elim
  have hspex0 : ∀ n : ℕ, 2 ≤ n → IsGraphInSPEX ℱ (joinTopEdgeBot 0 n) := fun n hn ↦ by
    classical
    have hiso : joinTopEdgeBot 0 n ≃g edgePlusBot n :=
      ⟨⟨fun | .inl i => i.elim0 | .inr j => j, Sum.inr, fun | .inl i => i.elim0 | .inr _ => rfl,
        fun _ ↦ rfl⟩, fun {x y} ↦ by
          rcases x with i | j <;> rcases y with i' | j'
          exacts [i.elim0, i.elim0, i'.elim0, Iff.rfl]⟩
    have hfree : FamilyFree ℱ (joinTopEdgeBot 0 n) := (hiso.familyFree_iff).mpr
      (familyFree_p3_iff_maxDegree_le_one.mpr (maxDegree_edgePlusBot_le_one n))
    rw [isGraphInSPEX_iff_forall_le]; refine ⟨hfree, fun K _ hK ↦ ?_⟩
    have hK_le1 : K.adjSpectralRadius ≤ 1 := by
      rw [← K.convexAdjSpectralRadius_zero]
      exact (K.convexAdjSpectralRadius_le_maxDegree le_rfl zero_le_one).trans
        (by exact_mod_cast familyFree_p3_iff_maxDegree_le_one.mp hK)
    rw [← (joinTopEdgeBot 0 n).convexAdjSpectralRadius_zero]
    exact hK_le1.trans (one_le_alphaSpectralRadius_of_adj
      (joinTopEdgeBot_adj_inr.mpr (Or.inl ⟨rfl, rfl⟩) :
        (joinTopEdgeBot 0 n).Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩)) le_rfl zero_le_one)
  have hmain : ∀ {n : ℕ}, 4 ≤ n → ∀ {α : ℝ}, 0 < α → α < 1 →
      maximalUnion (pathGraph 2) n ∈ SPEXAlphaFamily n α ℱ ∧
        ¬ Nonempty (maximalUnion (pathGraph 2) n ≃g joinTopEdgeBot 0 n) := by
    intro n hn α hα0 hα1
    classical
    let G := maximalUnion (pathGraph 2) n
    have hp2_deg : (pathGraph 2).maxDegree ≤ 1 :=
      (pathGraph 2).maxDegree_le_of_forall_degree_le 1 fun i ↦ by
        have := (pathGraph 2).degree_lt_card_verts i; rw [Fintype.card_fin] at this; omega
    have hG_free : FamilyFree ℱ G := familyFree_p3_iff_maxDegree_le_one.mpr
      ((maxDegree_maximalUnion_le (pathGraph 2) n).trans hp2_deg)
    have hadj01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [maximalUnion_adj]; dsimp only
      refine ⟨by omega, by omega, by omega, ?_⟩; rw [pathGraph_adj]; left; rfl
    have hG_mem : G ∈ SPEXAlphaFamily n α ℱ := by
      rw [← isGraphInSPEXAlpha_fin_iff, isGraphInSPEXAlpha_iff_forall_le]
      refine ⟨hG_free, fun K _ hK ↦ ?_⟩
      exact ((K.convexAdjSpectralRadius_le_maxDegree hα0.le hα1.le).trans
        (by exact_mod_cast familyFree_p3_iff_maxDegree_le_one.mp hK)).trans
        (one_le_alphaSpectralRadius_of_adj hadj01 hα0.le hα1.le)
    refine ⟨hG_mem, fun ⟨φ⟩ ↦ ?_⟩
    have hcard_eq := φ.card_edgeFinset_eq
    have hp2_edges : (pathGraph 2).edgeFinset.card = 1 := by decide
    have hG_edges : G.edgeFinset.card = n / 2 := by
      rw [show G.edgeFinset = @edgeFinset _ G
          (@fintypeEdgeSet _ G _ (instDecidableRelMaximalUnionAdj _ n)) from rfl,
        card_edgeFinset_maximalUnion (by omega : 1 ≤ 2) (pathGraph 2) n, hp2_edges, mul_one]
    have hJ_edges : (joinTopEdgeBot 0 n).edgeFinset.card = 1 := by
      rw [show (joinTopEdgeBot 0 n).edgeFinset = @edgeFinset _ (joinTopEdgeBot 0 n)
          (@fintypeEdgeSet _ _ _ (instDecidableRelJoinTopEdgeBotAdj 0 n)) from rfl,
        card_edgeFinset_joinTopEdgeBot 0 n]; simp [show 2 ≤ n by omega]
    rw [hG_edges, hJ_edges] at hcard_eq; omega
  exact ⟨hhyp, hspex0, fun hα0 hα1 ↦ hmain (by decide) hα0 hα1, hmain⟩

end Papers.arxiv_2401_07266

