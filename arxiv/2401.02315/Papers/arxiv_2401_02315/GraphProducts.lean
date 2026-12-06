module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2401_02315.Defs

/-!
# Edge-Coloured Graph Products

Edge-colouring extensions to strong products $G \boxtimes H$, Cartesian products $G \square H$,
and indexed Cartesian products $\square_{i \in \iota} G_i$, together with degree and
closed-neighbourhood counting formulas (Lemma 2.1 `SPColourLemma` and Lemma 2.2
`CPColourLemma`) from Section 2.1 of `arXiv:2401.02315v3`, and injective colour-reindexing
lemmas for `compRight`. All declarations live inside `namespace Papers.arxiv_2401_02315`.

## Main declarations

- **Strong product colouring (Lemma 2.1 `SPColourLemma`)**: `strongProdLabeling`,
  `strongProdLabeling_get_fst_eq`, `strongProdLabeling_get_fst_ne`,
  `labelDegree_strongProdLabeling`, `closedNbhdColorCount_strongProdLabeling`.
- **Cartesian product colouring (Lemma 2.2 `CPColourLemma`)**: `boxProdLabeling`,
  `boxProdLabeling_get_fst_eq`, `boxProdLabeling_get_snd_eq`,
  `labelDegree_boxProdLabeling`, `closedNbhdColorCount_boxProdLabeling`.
- **Indexed Cartesian product colouring**: `piBoxProdLabeling`, `piBoxProdLabeling_get`,
  `labelDegree_piBoxProdLabeling`, `closedNbhdColorCount_piBoxProdLabeling`.
- **Injective colour-reindexing (`compRight`) API**: `labelDegree_compRight_injective`,
  `labelDegree_compRight_of_notMem_range`, `closedNbhdColorCount_compRight_injective`,
  `closedNbhdColorCount_compRight_of_notMem_range`.

## Source correspondence

Section 2.1 (`sections/section2.tex`) of `arXiv:2401.02315v3`:
- Coloured strong product and Lemma 2.1 (`SPColourLemma`, `sections/section2.tex:14`):
  `strongProdLabeling`, `labelDegree_strongProdLabeling`, `closedNbhdColorCount_strongProdLabeling`.
- Coloured Cartesian product and Lemma 2.2 (`CPColourLemma`, `sections/section2.tex:43`):
  `boxProdLabeling`, `labelDegree_boxProdLabeling`, `closedNbhdColorCount_boxProdLabeling`.
- Iterated Cartesian product extension used in Section 4 (on `SimpleGraph.piBoxProd`):
  `piBoxProdLabeling`, `labelDegree_piBoxProdLabeling`, `closedNbhdColorCount_piBoxProdLabeling`.
- Colour-reindexing support for Section 4 product constructions:
  `labelDegree_compRight_injective`, `labelDegree_compRight_of_notMem_range`,
  `closedNbhdColorCount_compRight_injective`, `closedNbhdColorCount_compRight_of_notMem_range`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph

section Helpers

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) :=
  Sym2.map.injective hf

private lemma set_ncard_bij_finset {α β : Type*}
    {S : Set α} {T : Set β} (f : α → β)
    (hf_mem : ∀ a ∈ S, f a ∈ T)
    (hf_inj : Set.InjOn f S)
    (hf_surj : ∀ b ∈ T, ∃ a ∈ S, f a = b) :
    S.ncard = T.ncard := by
  have himg : f '' S = T := by
    ext b
    exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ hf_mem a ha, fun hb ↦ hf_surj b hb⟩
  rw [← himg, hf_inj.ncard_image]

private lemma card_ordered_adj_pair_eq_two_mul_ncard_edges {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}.ncard =
      2 * {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}.ncard := by
  classical
  have hft : Fintype V := Fintype.ofFinite V
  let r : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A_lt : Set (V × V) := {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 ∧ r p.1 < r p.2}
  let A_gt : Set (V × V) := {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 ∧ r p.2 < r p.1}
  let E_S : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}
  have hunion : {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} = A_lt ∪ A_gt := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, A_lt, A_gt]
    constructor
    · rintro ⟨hu, hv, huv⟩
      rcases lt_trichotomy (r u) (r v) with hlt | heq | hgt
      · exact Or.inl ⟨hu, hv, huv, hlt⟩
      · exact absurd (r.injective heq) (G.ne_of_adj huv)
      · exact Or.inr ⟨hu, hv, huv, hgt⟩
    · rintro (⟨hu, hv, huv, _⟩ | ⟨hu, hv, huv, _⟩) <;> exact ⟨hu, hv, huv⟩
  have hdisj : Disjoint A_lt A_gt := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact lt_asymm h1.2.2.2 h2.2.2.2
  have hswap : A_lt.ncard = A_gt.ncard := by
    refine set_ncard_bij_finset (fun p : V × V ↦ (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ ⟨hu, hv, huv, hlt⟩
      exact ⟨hv, hu, huv.symm, hlt⟩
    · intro p _ q _ hpq
      rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩
      simp_all
    · rintro ⟨u, v⟩ ⟨hu, hv, huv, hgt⟩
      exact ⟨(v, u), ⟨hv, hu, huv.symm, hgt⟩, rfl⟩
  have hbij : A_lt.ncard = E_S.ncard := by
    refine set_ncard_bij_finset (fun p : V × V ↦ s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ ⟨hu, hv, huv, _⟩
      refine ⟨huv, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h₁.2.2.2 (lt_asymm h₂.2.2.2)
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases he with ⟨huv, hsub⟩
        have hu : u ∈ S := hsub u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := hsub v (Sym2.mem_mk_right u v)
        rcases lt_trichotomy (r u) (r v) with hlt | heq | hgt
        · exact ⟨(u, v), ⟨hu, hv, huv, hlt⟩, rfl⟩
        · exact absurd (r.injective heq) (G.ne_of_adj huv)
        · exact ⟨(v, u), ⟨hv, hu, huv.symm, hgt⟩, Sym2.eq_swap⟩
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← hswap, hbij,
    two_mul]

private lemma ncard_finset_biUnion_pairwiseDisjoint {α ι : Type*} [Finite α]
    (s : Finset ι) (f : ι → Set α) (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), ih]
    refine Set.disjoint_iUnion₂_right.mpr fun j hj ↦ ?_
    exact hdisj (ne_of_mem_of_not_mem hj ha).symm

end Helpers

/-! ### 1. Strong Product Colouring (Lemma 2.1 `SPColourLemma`) -/

section StrongProduct

variable {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma strongProd_adj_snd_of_fst_eq {p q : V × W} (hpq : (G ⊠ H).Adj p q)
    (hfst : p.1 = q.1) : H.Adj p.2 q.2 := by
  rcases strongProd_adj_iff_three_cases.mp hpq with ⟨_, hH⟩ | ⟨_, hG⟩ | ⟨hG, _⟩
  · exact hH
  · exact absurd hfst (G.ne_of_adj hG)
  · exact absurd hfst (G.ne_of_adj hG)

private lemma strongProd_adj_fst_of_fst_ne {p q : V × W} (hpq : (G ⊠ H).Adj p q)
    (hfst : p.1 ≠ q.1) : G.Adj p.1 q.1 := by
  rcases strongProd_adj_iff_three_cases.mp hpq with ⟨h, _⟩ | ⟨_, hG⟩ | ⟨hG, _⟩
  · exact absurd h hfst
  · exact hG
  · exact hG

private noncomputable def strongProdColorRaw (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    (p q : V × W) (hpq : (G ⊠ H).Adj p q) : K := by
  classical
  exact if h : p.1 = q.1 then
    C_H.get p.2 q.2 (strongProd_adj_snd_of_fst_eq hpq h)
  else
    C_G.get p.1 q.1 (strongProd_adj_fst_of_fst_ne hpq h)

private lemma strongProdColorRaw_symm (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    (p q : V × W) (hpq : (G ⊠ H).Adj p q) :
    strongProdColorRaw C_G C_H q p hpq.symm = strongProdColorRaw C_G C_H p q hpq := by
  classical
  unfold strongProdColorRaw
  by_cases h : p.1 = q.1
  · rw [dite_eq_left h, dite_eq_left h.symm]
    exact C_H.get_comm p.2 q.2 _
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h)]
    exact C_G.get_comm p.1 q.1 _

/-- The edge-colouring of the strong product $G \boxtimes H$ inherited from `C_G` and `C_H`:
edges `{(u, v), (u', v')}` with `u = u'` inherit `C_H {v, v'}`, and edges with `u ≠ u'` inherit
`C_G {u, u'}`. -/
@[nolint defsWithUnderscore]
noncomputable def strongProdLabeling (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) :
    (G ⊠ H).EdgeLabeling K :=
  EdgeLabeling.mk (strongProdColorRaw C_G C_H) (strongProdColorRaw_symm C_G C_H)

/-- Colour of an edge `{(u, v), (u', v')}` in `strongProdLabeling C_G C_H` when `u = u'`. -/
theorem strongProdLabeling_get_fst_eq (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    {p q : V × W} (hpq : (G ⊠ H).Adj p q) (h : p.1 = q.1) (hH : H.Adj p.2 q.2) :
    (strongProdLabeling C_G C_H).get p q hpq = C_H.get p.2 q.2 hH := by
  classical
  rw [strongProdLabeling, EdgeLabeling.get_mk]
  unfold strongProdColorRaw
  rw [dite_eq_left h]

/-- Colour of an edge `{(u, v), (u', v')}` in `strongProdLabeling C_G C_H` when `u ≠ u'`. -/
theorem strongProdLabeling_get_fst_ne (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    {p q : V × W} (hpq : (G ⊠ H).Adj p q) (h : p.1 ≠ q.1) (hG : G.Adj p.1 q.1) :
    (strongProdLabeling C_G C_H).get p q hpq = C_G.get p.1 q.1 hG := by
  classical
  rw [strongProdLabeling, EdgeLabeling.get_mk]
  unfold strongProdColorRaw
  rw [dite_eq_right h]

/-- Part (i) of Lemma 2.1 (`SPColourLemma`): in the coloured strong product $G \boxtimes H$, the
colour-`j` degree of `(u, v)` is $\deg_j^H(v) + \deg_j^G(u)(1 + \deg^H(v))$. -/
theorem labelDegree_strongProdLabeling [Finite V] [Finite W]
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) (j : K) (u : V) (v : W) :
    labelDegree (strongProdLabeling C_G C_H) j (u, v) =
      labelDegree C_H j v + labelDegree C_G j u * (1 + (H.neighborSet v).ncard) := by
  have hunion : ((strongProdLabeling C_G C_H).labelGraph j).neighborSet (u, v) =
      ({u} ×ˢ (C_H.labelGraph j).neighborSet v) ∪
        ((C_G.labelGraph j).neighborSet u ×ˢ H.closedNeighborSet v) := by
    ext ⟨u', v'⟩
    simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
      Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, mem_closedNeighborSet]
    constructor
    · rintro ⟨hadj, hcol⟩
      by_cases hu : u = u'
      · subst hu
        have hH := strongProd_adj_snd_of_fst_eq hadj rfl
        rw [strongProdLabeling_get_fst_eq C_G C_H hadj rfl hH] at hcol
        exact Or.inl ⟨rfl, hH, hcol⟩
      · have hG := strongProd_adj_fst_of_fst_ne hadj hu
        rw [strongProdLabeling_get_fst_ne C_G C_H hadj hu hG] at hcol
        have hv : v' = v ∨ H.Adj v v' := by
          rcases (strongProd_adj.mp hadj).2.2 with heq | hadjH
          · exact Or.inl heq.symm
          · exact Or.inr hadjH
        exact Or.inr ⟨⟨hG, hcol⟩, hv⟩
    · rintro (⟨hueq, hv', hcol⟩ | ⟨⟨hu', hcol⟩, hv'⟩)
      · rw [hueq]
        have hadj : (G ⊠ H).Adj (u, v) (u, v') :=
          strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hv'⟩)
        refine ⟨hadj, ?_⟩
        rw [strongProdLabeling_get_fst_eq C_G C_H hadj rfl hv']
        exact hcol
      · have hadj : (G ⊠ H).Adj (u, v) (u', v') := by
          rcases hv' with rfl | hv'
          · exact strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hu'⟩))
          · exact strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hu', hv'⟩))
        have hne : u ≠ u' := G.ne_of_adj hu'
        refine ⟨hadj, ?_⟩
        rw [strongProdLabeling_get_fst_ne C_G C_H hadj hne hu']
        exact hcol
  have hdisj : Disjoint ({u} ×ˢ (C_H.labelGraph j).neighborSet v)
      ((C_G.labelGraph j).neighborSet u ×ˢ H.closedNeighborSet v) := by
    rw [Set.disjoint_left]
    rintro ⟨u', v'⟩ ⟨hu', _⟩ ⟨huG, _⟩
    rw [Set.mem_singleton_iff] at hu'
    exact G.ne_of_adj (C_G.labelGraph_le huG) hu'.symm
  rw [labelDegree_def, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, one_mul,
    ← ncard_neighborSet_add_one_eq_ncard_closedNeighborSet H v,
    add_comm ((H.neighborSet v).ncard) 1, labelDegree_def, labelDegree_def]

/-- Part (ii) of Lemma 2.1 (`SPColourLemma`): in the coloured strong product $G \boxtimes H$, the
closed-neighbourhood colour-`j` count of `(u, v)` is
$e_j^H[v](1 + \deg^G(u)) + e_j^G[u](1 + \deg^H(v) + 2 \sum_{i} e_i^H[v])$. -/
theorem closedNbhdColorCount_strongProdLabeling [Finite V] [Finite W] [Fintype K]
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) (u : V) (v : W) (j : K) :
    closedNbhdColorCount (strongProdLabeling C_G C_H) (u, v) j =
      closedNbhdColorCount C_H v j * (1 + (G.neighborSet u).ncard) +
        closedNbhdColorCount C_G u j *
          (1 + (H.neighborSet v).ncard + 2 * ∑ i : K, closedNbhdColorCount C_H v i) := by
  classical
  let SG : Set V := G.closedNeighborSet u
  let SH : Set W := H.closedNeighborSet v
  let hftV : Fintype V := Fintype.ofFinite V
  let r : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E_all := colorInducedEdges (strongProdLabeling C_G C_H) ((G ⊠ H).closedNeighborSet (u, v)) j
  let E₁ : Set (Sym2 (V × W)) :=
    {e ∈ E_all | ∀ x y, e = s(x, y) → x.1 = y.1}
  let E₂ : Set (Sym2 (V × W)) :=
    {e ∈ E_all | ∃ x y, e = s(x, y) ∧ x.1 ≠ y.1 ∧ x.2 = y.2}
  let E₃ : Set (Sym2 (V × W)) :=
    {e ∈ E_all | ∃ x y, e = s(x, y) ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2}
  have he_mem_iff : ∀ p q : V × W,
      s(p, q) ∈ E_all ↔ p ∈ SG ×ˢ SH ∧ q ∈ SG ×ˢ SH ∧
        ((p.1 = q.1 ∧ (C_H.labelGraph j).Adj p.2 q.2) ∨
         (p.1 ≠ q.1 ∧ (C_G.labelGraph j).Adj p.1 q.1 ∧ (p.2 = q.2 ∨ H.Adj p.2 q.2))) := by
    intro p q
    simp only [E_all, mem_colorInducedEdges_iff, mem_edgeSet, EdgeLabeling.labelGraph_adj,
      ← EdgeLabeling.get_eq, closedNeighborSet_strongProd, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq, SG, SH]
    constructor
    · rintro ⟨⟨hadj, hcol⟩, hp, hq⟩
      refine ⟨hp, hq, ?_⟩
      by_cases h1 : p.1 = q.1
      · left
        have hH := strongProd_adj_snd_of_fst_eq hadj h1
        rw [strongProdLabeling_get_fst_eq C_G C_H hadj h1 hH] at hcol
        exact ⟨h1, hH, hcol⟩
      · right
        have hG := strongProd_adj_fst_of_fst_ne hadj h1
        rw [strongProdLabeling_get_fst_ne C_G C_H hadj h1 hG] at hcol
        exact ⟨h1, ⟨hG, hcol⟩, (strongProd_adj.mp hadj).2.2⟩
    · rintro ⟨hp, hq, hcase⟩
      refine ⟨?_, hp, hq⟩
      rcases hcase with ⟨h1, hadjH, hcolH⟩ | ⟨h1, ⟨hadjG, hcolG⟩, h2⟩
      · have hadj : (G ⊠ H).Adj p q :=
          strongProd_adj_iff_three_cases.mpr (Or.inl ⟨h1, hadjH⟩)
        refine ⟨hadj, ?_⟩
        rw [strongProdLabeling_get_fst_eq C_G C_H hadj h1 hadjH]
        exact hcolH
      · have hadj : (G ⊠ H).Adj p q := by
          rcases h2 with h2 | h2
          · exact strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨h2, hadjG⟩))
          · exact strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hadjG, h2⟩))
        refine ⟨hadj, ?_⟩
        rw [strongProdLabeling_get_fst_ne C_G C_H hadj h1 hadjG]
        exact hcolG
  have hunion : E_all = E₁ ∪ (E₂ ∪ E₃) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ p q =>
      simp only [Set.mem_union, E₁, E₂, E₃, Set.mem_ofPred_eq]
      constructor
      · intro he
        by_cases h1 : p.1 = q.1
        · left
          refine ⟨he, fun x y hxy ↦ ?_⟩
          rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1; exact h1.symm]
        · right
          by_cases h2 : p.2 = q.2
          · left; exact ⟨he, p, q, rfl, h1, h2⟩
          · right; exact ⟨he, p, q, rfl, h1, h2⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj123 : Disjoint E₁ (E₂ ∪ E₃) := by
    rw [Set.disjoint_left]
    rintro e ⟨_, hf⟩ (⟨_, x, y, rfl, h1, _⟩ | ⟨_, x, y, rfl, h1, _⟩)
    · exact h1 (hf x y rfl)
    · exact h1 (hf x y rfl)
  have hdisj23 : Disjoint E₂ E₃ := by
    rw [Set.disjoint_left]
    rintro e ⟨_, x₁, y₁, rfl, _, h2⟩ ⟨_, x₂, y₂, hxy, _, h2'⟩
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2' h2
    · exact h2' h2.symm
  have hcard1 : E₁.ncard = closedNbhdColorCount C_H v j * (1 + (G.neighborSet u).ncard) := by
    let T₁ := SG ×ˢ colorInducedEdges C_H SH j
    have hbij : T₁.ncard = E₁.ncard := by
      refine set_ncard_bij_finset
        (fun p : V × Sym2 W ↦ p.2.map (Prod.mk p.1)) ?_ ?_ ?_
      · rintro ⟨x, e⟩ ⟨hx, he⟩
        induction e using Sym2.inductionOn with
        | _ y₁ y₂ =>
          rw [mem_colorInducedEdges_iff, mem_edgeSet] at he
          rcases he with ⟨hC, hsub⟩
          have hy₁ : y₁ ∈ SH := hsub y₁ (Sym2.mem_mk_left y₁ y₂)
          have hy₂ : y₂ ∈ SH := hsub y₂ (Sym2.mem_mk_right y₁ y₂)
          refine ⟨(he_mem_iff (x, y₁) (x, y₂)).mpr ⟨⟨hx, hy₁⟩, ⟨hx, hy₂⟩, Or.inl ⟨rfl, hC⟩⟩, ?_⟩
          intro a b hab
          simp only [Sym2.map_mk, Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · rintro ⟨x₁, e₁⟩ _ ⟨x₂, e₂⟩ _ heq
        induction e₁ using Sym2.inductionOn with
        | _ y₁ z₁ =>
          induction e₂ using Sym2.inductionOn with
          | _ y₂ z₂ =>
            simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
            rcases heq with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
            · rfl
            · exact Prod.ext rfl Sym2.eq_swap
      · intro e he
        induction e using Sym2.inductionOn with
        | _ p q =>
          rcases he with ⟨he_all, hf⟩
          have h1 : p.1 = q.1 := hf p q rfl
          rcases (he_mem_iff p q).mp he_all with ⟨hp, hq, ⟨_, hC⟩ | ⟨h1', _⟩⟩
          · refine ⟨(p.1, s(p.2, q.2)), ⟨hp.1, ?_⟩, ?_⟩
            · rw [mem_colorInducedEdges_iff, mem_edgeSet]
              refine ⟨hC, fun w hw ↦ ?_⟩
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hp.2; exact hq.2]
            · simp only [Sym2.map_mk]
              have hq' : (p.1, q.2) = q := Prod.ext h1 rfl
              rw [hq']
          · exact absurd h1 h1'
    rw [← hbij, Set.ncard_prod, mul_comm,
      ← ncard_neighborSet_add_one_eq_ncard_closedNeighborSet G u,
      add_comm ((G.neighborSet u).ncard) 1, closedNbhdColorCount_def, inducedColorCount_def]
  let E_G : Set (V × V) :=
    {x : V × V | x.1 ∈ SG ∧ x.2 ∈ SG ∧ (C_G.labelGraph j).Adj x.1 x.2 ∧ r x.1 < r x.2}
  have hE_G_card : E_G.ncard = closedNbhdColorCount C_G u j := by
    rw [closedNbhdColorCount_def, inducedColorCount_def]
    refine set_ncard_bij_finset (fun x : V × V ↦ s(x.1, x.2)) ?_ ?_ ?_
    · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hadj, _⟩
      rw [mem_colorInducedEdges_iff, mem_edgeSet]
      refine ⟨hadj, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    · rintro ⟨x₁, x₂⟩ h₁ ⟨y₁, y₂⟩ h₂ hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h₁.2.2.2 (lt_asymm h₂.2.2.2)
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x₁ x₂ =>
        rw [mem_colorInducedEdges_iff, mem_edgeSet] at he
        rcases he with ⟨hadj, hsub⟩
        have hx₁ : x₁ ∈ SG := hsub x₁ (Sym2.mem_mk_left x₁ x₂)
        have hx₂ : x₂ ∈ SG := hsub x₂ (Sym2.mem_mk_right x₁ x₂)
        rcases lt_trichotomy (r x₁) (r x₂) with hlt | heq | hgt
        · exact ⟨(x₁, x₂), ⟨hx₁, hx₂, hadj, hlt⟩, rfl⟩
        · exact absurd (r.injective heq) ((C_G.labelGraph j).ne_of_adj hadj)
        · exact ⟨(x₂, x₁), ⟨hx₂, hx₁, hadj.symm, hgt⟩, Sym2.eq_swap⟩
  have hcard2 : E₂.ncard = closedNbhdColorCount C_G u j * (1 + (H.neighborSet v).ncard) := by
    let T₂ := E_G ×ˢ SH
    have hbij : T₂.ncard = E₂.ncard := by
      refine set_ncard_bij_finset
        (fun t : (V × V) × W ↦ s((t.1.1, t.2), (t.1.2, t.2))) ?_ ?_ ?_
      · rintro ⟨⟨x₁, x₂⟩, y⟩ ⟨⟨hx₁, hx₂, hadjG, _⟩, hy⟩
        have hne : x₁ ≠ x₂ := (C_G.labelGraph j).ne_of_adj hadjG
        refine ⟨(he_mem_iff (x₁, y) (x₂, y)).mpr ⟨⟨hx₁, hy⟩, ⟨hx₂, hy⟩,
          Or.inr ⟨hne, hadjG, Or.inl rfl⟩⟩, (x₁, y), (x₂, y), rfl, hne, rfl⟩
      · rintro ⟨⟨x₁, x₂⟩, y⟩ ⟨hx, _⟩ ⟨⟨x₁', x₂'⟩, y'⟩ ⟨hx', _⟩ heq
        simp only [Sym2.eq_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩
        · rfl
        · exact absurd hx.2.2.2 (lt_asymm hx'.2.2.2)
      · intro e he
        induction e using Sym2.inductionOn with
        | _ p q =>
          rcases he with ⟨he_all, x, y, hxy, hx1, hx2⟩
          rw [Sym2.eq_iff] at hxy
          have h1 : p.1 ≠ q.1 := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx1
            · exact Ne.symm hx1
          have h2 : p.2 = q.2 := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hx2; exact hx2.symm]
          rcases (he_mem_iff p q).mp he_all with ⟨hp, hq, ⟨h1', _⟩ | ⟨_, hadjG, _⟩⟩
          · exact absurd h1' h1
          · rcases lt_trichotomy (r p.1) (r q.1) with hlt | heq | hgt
            · refine ⟨((p.1, q.1), p.2), ⟨⟨hp.1, hq.1, hadjG, hlt⟩, hp.2⟩, ?_⟩
              have hq' : (q.1, p.2) = q := Prod.ext rfl h2
              rw [hq']
            · exact absurd (r.injective heq) h1
            · refine ⟨((q.1, p.1), p.2), ⟨⟨hq.1, hp.1, hadjG.symm, hgt⟩, hp.2⟩, ?_⟩
              have hq' : (q.1, p.2) = q := Prod.ext rfl h2
              rw [hq', Sym2.eq_swap]
    rw [← hbij, Set.ncard_prod, hE_G_card,
      ← ncard_neighborSet_add_one_eq_ncard_closedNeighborSet H v,
      add_comm ((H.neighborSet v).ncard) 1]
  have hcard3 :
      E₃.ncard = closedNbhdColorCount C_G u j * (2 * ∑ i : K, closedNbhdColorCount C_H v i) := by
    let A_H : Set (W × W) := {y : W × W | y.1 ∈ SH ∧ y.2 ∈ SH ∧ H.Adj y.1 y.2}
    let T₃ := E_G ×ˢ A_H
    have hbij : T₃.ncard = E₃.ncard := by
      refine set_ncard_bij_finset
        (fun t : (V × V) × (W × W) ↦ s((t.1.1, t.2.1), (t.1.2, t.2.2))) ?_ ?_ ?_
      · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨hx₁, hx₂, hadjG, _⟩, ⟨hy₁, hy₂, hadjH⟩⟩
        have hne1 : x₁ ≠ x₂ := (C_G.labelGraph j).ne_of_adj hadjG
        have hne2 : y₁ ≠ y₂ := H.ne_of_adj hadjH
        refine ⟨(he_mem_iff (x₁, y₁) (x₂, y₂)).mpr ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩,
          Or.inr ⟨hne1, hadjG, Or.inr hadjH⟩⟩, (x₁, y₁), (x₂, y₂), rfl, hne1, hne2⟩
      · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨hx, _⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩ ⟨hx', _⟩ heq
        simp only [Sym2.eq_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · rfl
        · exact absurd hx.2.2.2 (lt_asymm hx'.2.2.2)
      · intro e he
        induction e using Sym2.inductionOn with
        | _ p q =>
          rcases he with ⟨he_all, x, y, hxy, hx1, hx2⟩
          rw [Sym2.eq_iff] at hxy
          have h1 : p.1 ≠ q.1 := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx1
            · exact Ne.symm hx1
          have h2 : p.2 ≠ q.2 := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx2
            · exact Ne.symm hx2
          rcases (he_mem_iff p q).mp he_all with ⟨hp, hq, ⟨h1', _⟩ | ⟨_, hadjG, h2'⟩⟩
          · exact absurd h1' h1
          · have hadjH : H.Adj p.2 q.2 := h2'.resolve_left h2
            rcases lt_trichotomy (r p.1) (r q.1) with hlt | heq | hgt
            · exact ⟨((p.1, q.1), (p.2, q.2)),
                ⟨⟨hp.1, hq.1, hadjG, hlt⟩, ⟨hp.2, hq.2, hadjH⟩⟩, rfl⟩
            · exact absurd (r.injective heq) h1
            · refine ⟨((q.1, p.1), (q.2, p.2)),
                ⟨⟨hq.1, hp.1, hadjG.symm, hgt⟩, ⟨hq.2, hp.2, hadjH.symm⟩⟩, Sym2.eq_swap⟩
    have hA_H : A_H.ncard = 2 * ∑ i : K, closedNbhdColorCount C_H v i := by
      rw [card_ordered_adj_pair_eq_two_mul_ncard_edges H SH]
      congr 1
      have hunion_H : {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ SH} =
          ⋃ i ∈ (Finset.univ : Finset K), colorInducedEdges C_H SH i := by
        ext e
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
            Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_colorInducedEdges_iff,
            EdgeLabeling.labelGraph_adj]
          exact ⟨fun ⟨hab, ha, hb⟩ ↦ ⟨C_H ⟨s(a, b), hab⟩, ⟨hab, rfl⟩, ha, hb⟩,
            fun ⟨_, ⟨hab, _⟩, ha, hb⟩ ↦ ⟨hab, ha, hb⟩⟩
      rw [hunion_H, ncard_finset_biUnion_pairwiseDisjoint _ _
        (colorInducedEdges_pairwiseDisjoint C_H SH)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [closedNbhdColorCount_def, inducedColorCount_def]
    rw [← hbij, Set.ncard_prod, hE_G_card, hA_H]
  rw [closedNbhdColorCount_def, inducedColorCount_def]
  change E_all.ncard = _
  rw [hunion,
    Set.ncard_union_eq hdisj123 (Set.toFinite _) ((Set.toFinite _).union (Set.toFinite _)),
    Set.ncard_union_eq hdisj23 (Set.toFinite _) (Set.toFinite _), hcard1, hcard2, hcard3]
  ring

end StrongProduct

/-! ### 2. Cartesian Product Colouring (Lemma 2.2 (`CPColourLemma`)) -/

section CartesianProduct

variable {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma boxProd_adj_snd_of_fst_eq {p q : V × W} (hpq : (G □ H).Adj p q)
    (hfst : p.1 = q.1) : H.Adj p.2 q.2 := by
  rcases boxProd_adj.mp hpq with ⟨hG, _⟩ | ⟨hH, _⟩
  · exact absurd hfst (G.ne_of_adj hG)
  · exact hH

private lemma boxProd_adj_fst_of_fst_ne {p q : V × W} (hpq : (G □ H).Adj p q)
    (hfst : p.1 ≠ q.1) : G.Adj p.1 q.1 ∧ p.2 = q.2 := by
  rcases boxProd_adj.mp hpq with ⟨hG, heq⟩ | ⟨_, heq⟩
  · exact ⟨hG, heq⟩
  · exact absurd heq hfst

private noncomputable def boxProdColorRaw (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    (p q : V × W) (hpq : (G □ H).Adj p q) : K := by
  classical
  exact if h : p.1 = q.1 then
    C_H.get p.2 q.2 (boxProd_adj_snd_of_fst_eq hpq h)
  else
    C_G.get p.1 q.1 (boxProd_adj_fst_of_fst_ne hpq h).1

private lemma boxProdColorRaw_symm (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    (p q : V × W) (hpq : (G □ H).Adj p q) :
    boxProdColorRaw C_G C_H q p hpq.symm = boxProdColorRaw C_G C_H p q hpq := by
  classical
  unfold boxProdColorRaw
  by_cases h : p.1 = q.1
  · rw [dite_eq_left h, dite_eq_left h.symm]
    exact C_H.get_comm p.2 q.2 _
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h)]
    exact C_G.get_comm p.1 q.1 _

/-- The edge-colouring of the Cartesian product $G \square H$ inherited from `C_G` and `C_H`:
edges `{(u, v), (u', v')}` with `u = u'` inherit `C_H {v, v'}` and edges with `v = v'` inherit
`C_G {u, u'}`. -/
@[nolint defsWithUnderscore]
noncomputable def boxProdLabeling (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) :
    (G □ H).EdgeLabeling K :=
  EdgeLabeling.mk (boxProdColorRaw C_G C_H) (boxProdColorRaw_symm C_G C_H)

/-- Colour of an edge `{(u, v), (u', v')}` in `boxProdLabeling C_G C_H` when `u = u'`. -/
theorem boxProdLabeling_get_fst_eq (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    {p q : V × W} (hpq : (G □ H).Adj p q) (h : p.1 = q.1) (hH : H.Adj p.2 q.2) :
    (boxProdLabeling C_G C_H).get p q hpq = C_H.get p.2 q.2 hH := by
  classical
  rw [boxProdLabeling, EdgeLabeling.get_mk]
  unfold boxProdColorRaw
  rw [dite_eq_left h]

/-- Colour of an edge `{(u, v), (u', v')}` in `boxProdLabeling C_G C_H` when `v = v'`. -/
theorem boxProdLabeling_get_snd_eq (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    {p q : V × W} (hpq : (G □ H).Adj p q) (h : p.2 = q.2) (hG : G.Adj p.1 q.1) :
    (boxProdLabeling C_G C_H).get p q hpq = C_G.get p.1 q.1 hG := by
  classical
  have h1 : p.1 ≠ q.1 := fun h1 ↦ H.ne_of_adj (boxProd_adj_snd_of_fst_eq hpq h1) h
  rw [boxProdLabeling, EdgeLabeling.get_mk]
  unfold boxProdColorRaw
  rw [dite_eq_right h1]

/-- Part (i) of Lemma 2.2 (`CPColourLemma`): in the coloured Cartesian product $G \square H$, the
colour-`j` degree of `(u, v)` is $\deg_j^G(u) + \deg_j^H(v)$. -/
theorem labelDegree_boxProdLabeling [Finite V] [Finite W]
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) (j : K) (u : V) (v : W) :
    labelDegree (boxProdLabeling C_G C_H) j (u, v) =
      labelDegree C_G j u + labelDegree C_H j v := by
  have hunion : ((boxProdLabeling C_G C_H).labelGraph j).neighborSet (u, v) =
      ((C_G.labelGraph j).neighborSet u ×ˢ {v}) ∪
        ({u} ×ˢ (C_H.labelGraph j).neighborSet v) := by
    ext ⟨u', v'⟩
    simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
      Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hadj, hcol⟩
      by_cases hu : u = u'
      · subst hu
        have hH := boxProd_adj_snd_of_fst_eq hadj rfl
        rw [boxProdLabeling_get_fst_eq C_G C_H hadj rfl hH] at hcol
        exact Or.inr ⟨rfl, hH, hcol⟩
      · obtain ⟨hG, hv⟩ := boxProd_adj_fst_of_fst_ne hadj hu
        rw [boxProdLabeling_get_snd_eq C_G C_H hadj hv hG] at hcol
        exact Or.inl ⟨⟨hG, hcol⟩, hv.symm⟩
    · rintro (⟨⟨hu', hcol⟩, hveq⟩ | ⟨hueq, ⟨hv', hcol⟩⟩)
      · rw [hveq]
        have hadj : (G □ H).Adj (u, v) (u', v) := boxProd_adj_left.mpr hu'
        refine ⟨hadj, ?_⟩
        rw [boxProdLabeling_get_snd_eq C_G C_H hadj rfl hu']
        exact hcol
      · rw [hueq]
        have hadj : (G □ H).Adj (u, v) (u, v') := boxProd_adj_right.mpr hv'
        refine ⟨hadj, ?_⟩
        rw [boxProdLabeling_get_fst_eq C_G C_H hadj rfl hv']
        exact hcol
  have hdisj : Disjoint ((C_G.labelGraph j).neighborSet u ×ˢ {v})
      ({u} ×ˢ (C_H.labelGraph j).neighborSet v) := by
    rw [Set.disjoint_left]
    rintro ⟨u', v'⟩ ⟨hu', _⟩ ⟨hu'', _⟩
    rw [Set.mem_singleton_iff] at hu''
    exact G.ne_of_adj (C_G.labelGraph_le hu') hu''.symm
  rw [labelDegree_def, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton v, Set.ncard_singleton u, mul_one,
    one_mul, labelDegree_def, labelDegree_def]

/-- Part (ii) of Lemma 2.2 (`CPColourLemma`): in the coloured Cartesian product $G \square H$, the
closed-neighbourhood colour-`j` count of `(u, v)` is $e_j^G[u] + e_j^H[v]$. -/
theorem closedNbhdColorCount_boxProdLabeling [Finite V] [Finite W]
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) (u : V) (v : W) (j : K) :
    closedNbhdColorCount (boxProdLabeling C_G C_H) (u, v) j =
      closedNbhdColorCount C_G u j + closedNbhdColorCount C_H v j := by
  let fG : Sym2 V → Sym2 (V × W) := fun e ↦ e.map (fun x ↦ (x, v))
  let fH : Sym2 W → Sym2 (V × W) := fun e ↦ e.map (fun y ↦ (u, y))
  let E_G : Set (Sym2 (V × W)) := fG '' colorInducedEdges C_G (G.closedNeighborSet u) j
  let E_H : Set (Sym2 (V × W)) := fH '' colorInducedEdges C_H (H.closedNeighborSet v) j
  have hinjG : Function.Injective fG :=
    sym2_map_injective (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hinjH : Function.Injective fH :=
    sym2_map_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hmemG_or_H : ∀ {p q : V × W},
      p ∈ (G □ H).closedNeighborSet (u, v) →
      q ∈ (G □ H).closedNeighborSet (u, v) →
      (G □ H).Adj p q →
      (p.1 = q.1 ∧ p.1 = u ∧ q.1 = u ∧
          p.2 ∈ H.closedNeighborSet v ∧ q.2 ∈ H.closedNeighborSet v) ∨
        (p.2 = q.2 ∧ p.2 = v ∧ q.2 = v ∧
          p.1 ∈ G.closedNeighborSet u ∧ q.1 ∈ G.closedNeighborSet u) := by
    intro p q hp hq hadj
    simp only [mem_closedNeighborSet, boxProd_adj] at hp hq
    by_cases h1 : p.1 = q.1
    · left
      have hH := boxProd_adj_snd_of_fst_eq hadj h1
      have hpu : p.1 = u := by
        rcases hp with rfl | ⟨_, hp2⟩ | ⟨_, hp1⟩
        · rfl
        · rcases hq with hquv | ⟨_, hq2⟩ | ⟨_, hq1⟩
          · exact False.elim (H.ne_of_adj hH (by simpa [hquv] using hp2.symm))
          · exact False.elim (H.ne_of_adj hH (hp2.symm.trans hq2))
          · exact h1.trans hq1.symm
        · exact hp1.symm
      have hqu : q.1 = u := h1.symm.trans hpu
      have hpv : p.2 ∈ H.closedNeighborSet v := by
        rcases hp with rfl | ⟨hG, _⟩ | ⟨hH', _⟩
        · exact self_mem_closedNeighborSet _ _
        · exact absurd hpu (G.ne_of_adj hG).symm
        · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hH')
      have hqv : q.2 ∈ H.closedNeighborSet v := by
        rcases hq with rfl | ⟨hG, _⟩ | ⟨hH', _⟩
        · exact self_mem_closedNeighborSet _ _
        · exact absurd hqu (G.ne_of_adj hG).symm
        · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hH')
      exact ⟨h1, hpu, hqu, hpv, hqv⟩
    · right
      obtain ⟨hG, h2⟩ := boxProd_adj_fst_of_fst_ne hadj h1
      have hpv : p.2 = v := by
        rcases hp with rfl | ⟨_, hp2⟩ | ⟨_, hp1⟩
        · rfl
        · exact hp2.symm
        · rcases hq with hquv | ⟨_, hq2⟩ | ⟨_, hq1⟩
          · exact h2.trans (by simp [hquv])
          · exact h2.trans hq2.symm
          · exact absurd (hp1.symm.trans hq1) h1
      have hqv : q.2 = v := h2.symm.trans hpv
      have hpu : p.1 ∈ G.closedNeighborSet u := by
        rcases hp with rfl | ⟨hG', _⟩ | ⟨hH', _⟩
        · exact self_mem_closedNeighborSet _ _
        · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hG')
        · exact absurd hpv (H.ne_of_adj hH').symm
      have hqu : q.1 ∈ G.closedNeighborSet u := by
        rcases hq with rfl | ⟨hG', _⟩ | ⟨hH', _⟩
        · exact self_mem_closedNeighborSet _ _
        · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hG')
        · exact absurd hqv (H.ne_of_adj hH').symm
      exact ⟨h2, hpv, hqv, hpu, hqu⟩
  have hunion :
      colorInducedEdges (boxProdLabeling C_G C_H) ((G □ H).closedNeighborSet (u, v)) j =
        E_G ∪ E_H := by
    ext e
    induction e using Sym2.inductionOn with
    | _ p q =>
      simp only [mem_colorInducedEdges_iff, mem_edgeSet, EdgeLabeling.labelGraph_adj,
        ← EdgeLabeling.get_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Set.mem_union,
        Set.mem_image, E_G, E_H]
      constructor
      · rintro ⟨⟨hadj, hcol⟩, hp, hq⟩
        rcases hmemG_or_H hp hq hadj with
          ⟨h1, hpu, hqu, hpv, hqv⟩ | ⟨h2, hpv, hqv, hpu, hqu⟩
        · right
          have hH := boxProd_adj_snd_of_fst_eq hadj h1
          refine ⟨s(p.2, q.2), ?_, ?_⟩
          · simp only [mem_edgeSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq]
            refine ⟨⟨hH, ?_⟩, fun w hw ↦ ?_⟩
            · rwa [boxProdLabeling_get_fst_eq C_G C_H hadj h1 hH] at hcol
            · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · simp only [fH, Sym2.map_mk]
            rw [show (u, p.2) = p from Prod.ext hpu.symm rfl,
              show (u, q.2) = q from Prod.ext hqu.symm rfl]
        · left
          have h1 : p.1 ≠ q.1 := by
            intro h1
            exact H.ne_of_adj (boxProd_adj_snd_of_fst_eq hadj h1) h2
          have hG := (boxProd_adj_fst_of_fst_ne hadj h1).1
          refine ⟨s(p.1, q.1), ?_, ?_⟩
          · simp only [mem_edgeSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq]
            refine ⟨⟨hG, ?_⟩, fun w hw ↦ ?_⟩
            · rwa [boxProdLabeling_get_snd_eq C_G C_H hadj h2 hG] at hcol
            · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · simp only [fG, Sym2.map_mk]
            rw [show (p.1, v) = p from Prod.ext rfl hpv.symm,
              show (q.1, v) = q from Prod.ext rfl hqv.symm]
      · rintro (⟨e₀, he₀, heq⟩ | ⟨e₀, he₀, heq⟩)
        · induction e₀ using Sym2.inductionOn with
          | _ x₁ x₂ =>
            simp only [mem_edgeSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq] at he₀
            rcases he₀ with ⟨⟨hG, hcol⟩, hsub⟩
            have hadj : (G □ H).Adj (x₁, v) (x₂, v) := boxProd_adj_left.mpr hG
            have hp : (x₁, v) ∈ (G □ H).closedNeighborSet (u, v) := by
              rcases (mem_closedNeighborSet _ _ _).mp (hsub x₁ (Sym2.mem_mk_left x₁ x₂)) with
                rfl | hux
              · exact self_mem_closedNeighborSet _ _
              · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr (boxProd_adj_left.mpr hux))
            have hq : (x₂, v) ∈ (G □ H).closedNeighborSet (u, v) := by
              rcases (mem_closedNeighborSet _ _ _).mp (hsub x₂ (Sym2.mem_mk_right x₁ x₂)) with
                rfl | hux
              · exact self_mem_closedNeighborSet _ _
              · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr (boxProd_adj_left.mpr hux))
            have hcol' : (boxProdLabeling C_G C_H).get (x₁, v) (x₂, v) hadj = j := by
              rw [boxProdLabeling_get_snd_eq C_G C_H hadj rfl hG]
              exact hcol
            have he' : s((x₁, v), (x₂, v)) = s(p, q) := by simpa [fG] using heq
            rcases Sym2.eq_iff.mp he'.symm with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
            · rw [hp_eq, hq_eq]
              exact ⟨⟨hadj, hcol'⟩, hp, hq⟩
            · rw [hp_eq, hq_eq]
              refine ⟨⟨hadj.symm, ?_⟩, hq, hp⟩
              rw [EdgeLabeling.get_comm]
              exact hcol'
        · induction e₀ using Sym2.inductionOn with
          | _ y₁ y₂ =>
            simp only [mem_edgeSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq] at he₀
            rcases he₀ with ⟨⟨hH, hcol⟩, hsub⟩
            have hadj : (G □ H).Adj (u, y₁) (u, y₂) := boxProd_adj_right.mpr hH
            have hp : (u, y₁) ∈ (G □ H).closedNeighborSet (u, v) := by
              rcases (mem_closedNeighborSet _ _ _).mp (hsub y₁ (Sym2.mem_mk_left y₁ y₂)) with
                rfl | hvy
              · exact self_mem_closedNeighborSet _ _
              · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr (boxProd_adj_right.mpr hvy))
            have hq : (u, y₂) ∈ (G □ H).closedNeighborSet (u, v) := by
              rcases (mem_closedNeighborSet _ _ _).mp (hsub y₂ (Sym2.mem_mk_right y₁ y₂)) with
                rfl | hvy
              · exact self_mem_closedNeighborSet _ _
              · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr (boxProd_adj_right.mpr hvy))
            have hcol' : (boxProdLabeling C_G C_H).get (u, y₁) (u, y₂) hadj = j := by
              rw [boxProdLabeling_get_fst_eq C_G C_H hadj rfl hH]
              exact hcol
            have he' : s((u, y₁), (u, y₂)) = s(p, q) := by simpa [fH] using heq
            rcases Sym2.eq_iff.mp he'.symm with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
            · rw [hp_eq, hq_eq]
              exact ⟨⟨hadj, hcol'⟩, hp, hq⟩
            · rw [hp_eq, hq_eq]
              refine ⟨⟨hadj.symm, ?_⟩, hq, hp⟩
              rw [EdgeLabeling.get_comm]
              exact hcol'
  have hdisj : Disjoint E_G E_H := by
    rw [Set.disjoint_left]
    rintro e ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
    induction e₁ using Sym2.inductionOn with
    | _ x₁ x₂ =>
      induction e₂ using Sym2.inductionOn with
      | _ y₁ y₂ =>
        rw [mem_colorInducedEdges_iff, mem_edgeSet] at he₁
        have hne : x₁ ≠ x₂ := (C_G.labelGraph j).ne_of_adj he₁.1
        simp only [fG, fH, Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> exact hne rfl
  rw [closedNbhdColorCount_def, inducedColorCount_def, hunion,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hinjG, Set.ncard_image_of_injective _ hinjH,
    closedNbhdColorCount_def, closedNbhdColorCount_def, inducedColorCount_def,
    inducedColorCount_def]

end CartesianProduct

/-! ### 3. Indexed Cartesian Products of Edge-Coloured Graphs -/

section IndexedCartesianProduct

private noncomputable def piBoxProdDiffIdx {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {f g : ∀ i, V i} (h : (piBoxProd G).Adj f g) : ι :=
  Classical.choose (piBoxProd_adj.mp h)

private lemma piBoxProdDiffIdx_spec {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {f g : ∀ i, V i} (h : (piBoxProd G).Adj f g) :
    (G (piBoxProdDiffIdx h)).Adj (f (piBoxProdDiffIdx h)) (g (piBoxProdDiffIdx h)) ∧
      ∀ j, j ≠ piBoxProdDiffIdx h → f j = g j :=
  Classical.choose_spec (piBoxProd_adj.mp h)

private lemma piBoxProd_adj_unique_idx {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {f g : ∀ i, V i} (h : (piBoxProd G).Adj f g) {i : ι} (hi : (G i).Adj (f i) (g i)) :
    i = piBoxProdDiffIdx h := by
  by_contra hne
  exact (G i).ne_of_adj hi ((piBoxProdDiffIdx_spec h).2 i hne)

private noncomputable def piBoxProdColorRaw {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K)
    (f g : ∀ i, V i) (h : (piBoxProd G).Adj f g) : K :=
  (C (piBoxProdDiffIdx h)).get (f (piBoxProdDiffIdx h)) (g (piBoxProdDiffIdx h))
    (piBoxProdDiffIdx_spec h).1

private lemma piBoxProdColorRaw_symm {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K)
    (f g : ∀ i, V i) (h : (piBoxProd G).Adj f g) :
    piBoxProdColorRaw C g f h.symm = piBoxProdColorRaw C f g h := by
  unfold piBoxProdColorRaw
  have hidx : piBoxProdDiffIdx h.symm = piBoxProdDiffIdx h := by
    symm
    exact piBoxProd_adj_unique_idx h.symm (piBoxProdDiffIdx_spec h).1.symm
  have hcast : ∀ {i₁ i₂ : ι} (heq : i₁ = i₂) (h₁ : (G i₁).Adj (g i₁) (f i₁))
      (h₂ : (G i₂).Adj (f i₂) (g i₂)),
      (C i₁).get (g i₁) (f i₁) h₁ = (C i₂).get (f i₂) (g i₂) h₂ := by
    rintro i _ rfl h₁ h₂
    exact (C i).get_comm (f i) (g i) h₁
  exact hcast hidx (piBoxProdDiffIdx_spec h.symm).1 (piBoxProdDiffIdx_spec h).1

/-- The edge-colouring of `piBoxProd G` inherited from edge-colourings `C i` on each factor
`G i`. -/
@[nolint defsWithUnderscore]
noncomputable def piBoxProdLabeling {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K) :
    (piBoxProd G).EdgeLabeling K :=
  EdgeLabeling.mk (piBoxProdColorRaw C) (piBoxProdColorRaw_symm C)

/-- Colour of an edge `{f, g}` in `piBoxProdLabeling C` whose differing coordinate is `i`. -/
theorem piBoxProdLabeling_get {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K)
    {f g : ∀ i, V i} (h : (piBoxProd G).Adj f g) {i : ι} (hi : (G i).Adj (f i) (g i)) :
    (piBoxProdLabeling C).get f g h = (C i).get (f i) (g i) hi := by
  have hidx : piBoxProdDiffIdx h = i := (piBoxProd_adj_unique_idx h hi).symm
  rw [piBoxProdLabeling, EdgeLabeling.get_mk]
  unfold piBoxProdColorRaw
  have hcast : ∀ {i₁ i₂ : ι} (heq : i₁ = i₂) (h₁ : (G i₁).Adj (f i₁) (g i₁))
      (h₂ : (G i₂).Adj (f i₂) (g i₂)),
      (C i₁).get (f i₁) (g i₁) h₁ = (C i₂).get (f i₂) (g i₂) h₂ := by
    rintro k _ rfl _ _
    rfl
  exact hcast hidx (piBoxProdDiffIdx_spec h).1 hi

/-- Colour-`c` degree in the indexed Cartesian product `piBoxProd G` equals the sum of colour-`c`
degrees across the coordinates. -/
theorem labelDegree_piBoxProdLabeling {ι K : Type*} {V : ι → Type*} [Fintype ι]
    [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K)
    (c : K) (f : ∀ i, V i) :
    labelDegree (piBoxProdLabeling C) c f = ∑ i : ι, labelDegree (C i) c (f i) := by
  classical
  let fiber : ι → Set (∀ i, V i) := fun i ↦
    Function.update f i '' ((C i).labelGraph c).neighborSet (f i)
  have hunion : ((piBoxProdLabeling C).labelGraph c).neighborSet f =
      ⋃ i ∈ (Finset.univ : Finset ι), fiber i := by
    ext g
    simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
      Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_image, fiber]
    constructor
    · rintro ⟨hadj, hcol⟩
      let i := piBoxProdDiffIdx hadj
      obtain ⟨hi, heq⟩ := piBoxProdDiffIdx_spec hadj
      refine ⟨i, g i, ⟨hi, ?_⟩, ?_⟩
      · rwa [piBoxProdLabeling_get C hadj hi] at hcol
      · ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, heq j hj]
    · rintro ⟨i, y, ⟨hi, hcol⟩, rfl⟩
      have hadj : (piBoxProd G).Adj f (Function.update f i y) :=
        piBoxProd_adj.mpr ⟨i, by simpa using hi, fun j hj ↦ by simp [hj]⟩
      refine ⟨hadj, ?_⟩
      have hi' : (G i).Adj (f i) (Function.update f i y i) := by simpa using hi
      rw [piBoxProdLabeling_get C hadj hi']
      simpa using hcol
  have hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (fiber i₁) (fiber i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro g ⟨y₁, hy₁, rfl⟩ ⟨_, _, heq⟩
    have hval := congrFun heq i₁
    rw [Function.update_self, Function.update_of_ne hne] at hval
    exact (G i₁).ne_of_adj ((C i₁).labelGraph_le hy₁) hval
  have hcard : ∀ i : ι, (fiber i).ncard = labelDegree (C i) c (f i) := by
    intro i
    rw [labelDegree_def]
    exact Set.ncard_image_of_injective _ (Function.update_injective f i)
  rw [labelDegree_def, hunion,
    ncard_finset_biUnion_pairwiseDisjoint _ _ hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ hcard i

/-- Closed-neighbourhood colour-`c` count in the indexed Cartesian product `piBoxProd G` equals
the sum of closed-neighbourhood colour-`c` counts across the coordinates. -/
theorem closedNbhdColorCount_piBoxProdLabeling {ι K : Type*} {V : ι → Type*} [Fintype ι]
    [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)}
    (C : ∀ i, (G i).EdgeLabeling K) (f : ∀ i, V i) (c : K) :
    closedNbhdColorCount (piBoxProdLabeling C) f c =
      ∑ i : ι, closedNbhdColorCount (C i) (f i) c := by
  classical
  let liftEdge : ∀ i : ι, Sym2 (V i) → Sym2 (∀ j, V j) :=
    fun i e ↦ e.map (Function.update f i)
  let fiber : ι → Set (Sym2 (∀ j, V j)) :=
    fun i ↦ liftEdge i '' colorInducedEdges (C i) ((G i).closedNeighborSet (f i)) c
  have hclosed_eq : ∀ g ∈ (piBoxProd G).closedNeighborSet f,
      g = f ∨ ∃ i, (G i).Adj (f i) (g i) ∧ ∀ j, j ≠ i → f j = g j := by
    intro g hg
    rcases (mem_closedNeighborSet _ _ _).mp hg with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (piBoxProd_adj.mp hadj)
  have hunion :
      colorInducedEdges (piBoxProdLabeling C) ((piBoxProd G).closedNeighborSet f) c =
        ⋃ i ∈ (Finset.univ : Finset ι), fiber i := by
    ext e
    induction e using Sym2.inductionOn with
    | _ g₁ g₂ =>
      simp only [mem_colorInducedEdges_iff, mem_edgeSet, EdgeLabeling.labelGraph_adj,
        ← EdgeLabeling.get_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Set.mem_iUnion,
        Finset.mem_univ, exists_true_left, Set.mem_image, fiber]
      constructor
      · rintro ⟨⟨hadj, hcol⟩, hg₁, hg₂⟩
        let i := piBoxProdDiffIdx hadj
        obtain ⟨hi, heq⟩ := piBoxProdDiffIdx_spec hadj
        have hg₁_off : ∀ j, j ≠ i → g₁ j = f j := by
          intro j hj
          by_contra hne
          rcases hclosed_eq g₁ hg₁ with rfl | ⟨i₁, _, hrest₁⟩
          · exact hne rfl
          · have hij : i₁ = j := by
              by_contra hij'
              exact hne (hrest₁ j (Ne.symm hij')).symm
            subst hij
            have hg₁_i : g₁ i = f i := (hrest₁ i hj.symm).symm
            rcases hclosed_eq g₂ hg₂ with hgf | ⟨i₂, _, hrest₂⟩
            · have hg₂_i : g₂ i = f i := congrFun hgf i
              exact (G i).ne_of_adj hi (hg₁_i.trans hg₂_i.symm)
            · by_cases hi₂j : i₂ = i₁
              · subst hi₂j
                have hg₂_i : g₂ i = f i := (hrest₂ i hj.symm).symm
                exact (G i).ne_of_adj hi (hg₁_i.trans hg₂_i.symm)
              · have hg₂_j : g₂ i₁ = f i₁ := (hrest₂ i₁ (Ne.symm hi₂j)).symm
                exact hne ((heq i₁ hj).trans hg₂_j)
        have hg₂_off : ∀ j, j ≠ i → g₂ j = f j :=
          fun j hj ↦ (heq j hj).symm.trans (hg₁_off j hj)
        have hg₁_i : g₁ i ∈ (G i).closedNeighborSet (f i) := by
          rcases hclosed_eq g₁ hg₁ with rfl | ⟨i₁, hi₁, hrest₁⟩
          · exact self_mem_closedNeighborSet _ _
          · by_cases h1 : i₁ = i
            · subst h1; exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hi₁)
            · rw [← hrest₁ i (Ne.symm h1)]
              exact self_mem_closedNeighborSet _ _
        have hg₂_i : g₂ i ∈ (G i).closedNeighborSet (f i) := by
          rcases hclosed_eq g₂ hg₂ with rfl | ⟨i₂, hi₂, hrest₂⟩
          · exact self_mem_closedNeighborSet _ _
          · by_cases h2 : i₂ = i
            · subst h2; exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hi₂)
            · rw [← hrest₂ i (Ne.symm h2)]
              exact self_mem_closedNeighborSet _ _
        refine ⟨i, s(g₁ i, g₂ i), ?_, ?_⟩
        · simp only [mem_edgeSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq]
          refine ⟨⟨hi, ?_⟩, fun w hw ↦ ?_⟩
          · rwa [piBoxProdLabeling_get C hadj hi] at hcol
          · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · simp only [liftEdge, Sym2.map_mk]
          have hu₁ : Function.update f i (g₁ i) = g₁ := by
            ext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj, hg₁_off j hj]
          have hu₂ : Function.update f i (g₂ i) = g₂ := by
            ext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj, hg₂_off j hj]
          rw [hu₁, hu₂]
      · rintro ⟨i, e₀, he₀, heq⟩
        induction e₀ using Sym2.inductionOn with
        | _ x₁ x₂ =>
          simp only [mem_edgeSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq] at he₀
          rcases he₀ with ⟨⟨hi, hcol⟩, hsub⟩
          let u₁ := Function.update f i x₁
          let u₂ := Function.update f i x₂
          have hadj : (piBoxProd G).Adj u₁ u₂ :=
            piBoxProd_adj.mpr ⟨i, by simpa [u₁, u₂] using hi,
              fun j hj ↦ by simp [u₁, u₂, hj]⟩
          have hu₁ : u₁ ∈ (piBoxProd G).closedNeighborSet f := by
            rcases (mem_closedNeighborSet _ _ _).mp (hsub x₁ (Sym2.mem_mk_left x₁ x₂)) with
              rfl | hfx
            · rw [show u₁ = f from Function.update_eq_self i f]
              exact self_mem_closedNeighborSet _ _
            · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr
                (piBoxProd_adj.mpr ⟨i, by simpa [u₁] using hfx,
                  fun j hj ↦ by simp [u₁, hj]⟩))
          have hu₂ : u₂ ∈ (piBoxProd G).closedNeighborSet f := by
            rcases (mem_closedNeighborSet _ _ _).mp (hsub x₂ (Sym2.mem_mk_right x₁ x₂)) with
              rfl | hfx
            · rw [show u₂ = f from Function.update_eq_self i f]
              exact self_mem_closedNeighborSet _ _
            · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr
                (piBoxProd_adj.mpr ⟨i, by simpa [u₂] using hfx,
                  fun j hj ↦ by simp [u₂, hj]⟩))
          have hcol' : (piBoxProdLabeling C).get u₁ u₂ hadj = c := by
            have hi' : (G i).Adj (u₁ i) (u₂ i) := by simpa [u₁, u₂] using hi
            rw [piBoxProdLabeling_get C hadj hi']
            simpa [u₁, u₂] using hcol
          have he' : s(u₁, u₂) = s(g₁, g₂) := by simpa [liftEdge, u₁, u₂] using heq
          rcases Sym2.eq_iff.mp he'.symm with ⟨hg₁_eq, hg₂_eq⟩ | ⟨hg₁_eq, hg₂_eq⟩
          · rw [hg₁_eq, hg₂_eq]
            exact ⟨⟨hadj, hcol'⟩, hu₁, hu₂⟩
          · rw [hg₁_eq, hg₂_eq]
            refine ⟨⟨hadj.symm, ?_⟩, hu₂, hu₁⟩
            rw [EdgeLabeling.get_comm]
            exact hcol'
  have hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (fiber i₁) (fiber i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro e ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
    induction e₁ using Sym2.inductionOn with
    | _ x₁ x₂ =>
      induction e₂ using Sym2.inductionOn with
      | _ y₁ y₂ =>
        rw [mem_colorInducedEdges_iff, mem_edgeSet] at he₁
        have hne_x : x₁ ≠ x₂ := ((C i₁).labelGraph c).ne_of_adj he₁.1
        simp only [liftEdge, Sym2.map_mk, Sym2.eq_iff] at heq
        have hu : ∀ z, Function.update f i₁ x₁ = Function.update f i₂ z → x₁ = f i₁ := by
          intro z hz
          have := congrFun hz i₁
          rwa [Function.update_self, Function.update_of_ne hne] at this
        have hv : ∀ z, Function.update f i₁ x₂ = Function.update f i₂ z → x₂ = f i₁ := by
          intro z hz
          have := congrFun hz i₁
          rwa [Function.update_self, Function.update_of_ne hne] at this
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_x ((hu y₁ h1.symm).trans (hv y₂ h2.symm).symm)
        · exact hne_x ((hu y₂ h2.symm).trans (hv y₁ h1.symm).symm)
  have hcard : ∀ i : ι, (fiber i).ncard = closedNbhdColorCount (C i) (f i) c := by
    intro i
    rw [closedNbhdColorCount_def, inducedColorCount_def]
    exact Set.ncard_image_of_injective _ (sym2_map_injective (Function.update_injective f i))
  rw [closedNbhdColorCount_def, inducedColorCount_def, hunion,
    ncard_finset_biUnion_pairwiseDisjoint _ _ hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ hcard i

end IndexedCartesianProduct

/-! ### 4. Injective Colour-Reindexing API (`compRight`) -/

section CompRightAPI

variable {V K K' : Type*} {G : SimpleGraph V}

private lemma labelGraph_compRight_of_injective (C : G.EdgeLabeling K) {g : K → K'}
    (hg : Function.Injective g) (j : K) :
    (C.compRight g).labelGraph (g j) = C.labelGraph j := by
  ext x y
  simp [EdgeLabeling.labelGraph_adj, hg.eq_iff]

private lemma labelGraph_compRight_of_notMem_range (C : G.EdgeLabeling K) {g : K → K'}
    {j' : K'} (hj' : j' ∉ Set.range g) :
    (C.compRight g).labelGraph j' = ⊥ := by
  ext x y
  simp only [EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply, bot_adj, iff_false,
    not_exists]
  intro hadj hgj
  exact hj' ⟨C ⟨s(x, y), hadj⟩, hgj⟩

/-- Reindexing edge colours along an injective map `g : K → K'` preserves `labelDegree` at
`g j`. -/
theorem labelDegree_compRight_injective (C : G.EdgeLabeling K) {g : K → K'}
    (hg : Function.Injective g) (j : K) (v : V) :
    labelDegree (C.compRight g) (g j) v = labelDegree C j v := by
  rw [labelDegree_def, labelDegree_def, labelGraph_compRight_of_injective C hg j]

/-- Under colour reindexing `g : K → K'`, any colour `j'` outside `Set.range g` has `labelDegree`
equal to `0`. -/
theorem labelDegree_compRight_of_notMem_range (C : G.EdgeLabeling K) {g : K → K'}
    {j' : K'} (hj' : j' ∉ Set.range g) (v : V) :
    labelDegree (C.compRight g) j' v = 0 := by
  rw [labelDegree_def, labelGraph_compRight_of_notMem_range C hj', neighborSet_bot,
    Set.ncard_empty]

/-- Reindexing edge colours along an injective map `g : K → K'` preserves `closedNbhdColorCount`
at `g j`. -/
theorem closedNbhdColorCount_compRight_injective (C : G.EdgeLabeling K) {g : K → K'}
    (hg : Function.Injective g) (v : V) (j : K) :
    closedNbhdColorCount (C.compRight g) v (g j) = closedNbhdColorCount C v j := by
  simp only [closedNbhdColorCount_def, inducedColorCount_def, colorInducedEdges_def,
    labelGraph_compRight_of_injective C hg j]

/-- Under colour reindexing `g : K → K'`, any colour `j'` outside `Set.range g` has
`closedNbhdColorCount` equal to `0`. -/
theorem closedNbhdColorCount_compRight_of_notMem_range (C : G.EdgeLabeling K) {g : K → K'}
    {j' : K'} (hj' : j' ∉ Set.range g) (v : V) :
    closedNbhdColorCount (C.compRight g) v j' = 0 := by
  have hempty : colorInducedEdges (C.compRight g) (G.closedNeighborSet v) j' = ∅ := by
    rw [colorInducedEdges_def, labelGraph_compRight_of_notMem_range C hj']
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp
  rw [closedNbhdColorCount_def, inducedColorCount_def, hempty, Set.ncard_empty]

end CompRightAPI

end Papers.arxiv_2401_02315
