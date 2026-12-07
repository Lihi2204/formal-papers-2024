module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridDisentangle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Excluded Grid Theorem Helper: `GridStitch`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridStitch

variable {V : Type*}

/-! ### Section 1: Edge-counting, reachability sets, and path-append helpers -/

section Helpers

/-- Edges of `H` having at least one endpoint in `S`. -/
private def edgesTouching [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  S.biUnion fun v ↦ (H.neighborFinset v).image fun u ↦ s(v, u)

private lemma mem_edgesTouching_of_adj_left [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset V} {u v : V} (hadj : H.Adj u v) (hu : u ∈ S) :
    s(u, v) ∈ edgesTouching H S :=
  Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨v, (mem_neighborFinset H u v).mpr hadj, rfl⟩⟩

private lemma mem_edgesTouching_of_adj_right [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset V} {u v : V} (hadj : H.Adj u v) (hv : v ∈ S) :
    s(u, v) ∈ edgesTouching H S := by
  rw [Sym2.eq_swap]
  exact mem_edgesTouching_of_adj_left hadj.symm hv

private lemma card_edgesTouching_le [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {Δ : ℕ} (hdeg : ∀ v : V, #(H.neighborFinset v) ≤ Δ) (S : Finset V) :
    #(edgesTouching H S) ≤ Δ * #S := by
  calc #(edgesTouching H S)
      ≤ ∑ v ∈ S, #((H.neighborFinset v).image fun u ↦ s(v, u)) := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ S, #(H.neighborFinset v) := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _v ∈ S, Δ := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = Δ * #S := by simp [mul_comm]

/-- Vertices of `V_sub \ S` reachable from `A₀ ∩ (V_sub \ S)` via walks inside `V_sub \ S`. -/
private noncomputable def reachSet [DecidableEq V] (H : SimpleGraph V) (V_sub S A₀ : Finset V) :
    Finset V :=
  @Finset.filter V
    (fun v ↦ ∃ a ∈ A₀ ∩ (V_sub \ S), ∃ p : H.Walk a v, ∀ x ∈ p.support, x ∈ V_sub \ S)
    (Classical.decPred _) (V_sub \ S)

private lemma mem_reachSet [DecidableEq V] {H : SimpleGraph V} {V_sub S A₀ : Finset V} {v : V} :
    v ∈ reachSet H V_sub S A₀ ↔
      v ∈ V_sub \ S ∧ ∃ a ∈ A₀ ∩ (V_sub \ S), ∃ p : H.Walk a v, ∀ x ∈ p.support, x ∈ V_sub \ S :=
  by unfold reachSet; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

private lemma reachSet_subset [DecidableEq V] {H : SimpleGraph V} {V_sub S A₀ : Finset V} :
    reachSet H V_sub S A₀ ⊆ V_sub \ S := fun _ hv ↦ (mem_reachSet.mp hv).1

private lemma inter_sdiff_subset_reachSet [DecidableEq V] {H : SimpleGraph V}
    {V_sub S A₀ : Finset V} :
    A₀ ∩ (V_sub \ S) ⊆ reachSet H V_sub S A₀ := by
  intro v hv
  refine mem_reachSet.mpr ⟨(Finset.mem_inter.mp hv).2, v, hv, Walk.nil, ?_⟩
  intro x hx
  rw [Walk.support_nil, List.mem_singleton] at hx
  exact hx ▸ (Finset.mem_inter.mp hv).2

private lemma mem_reachSet_of_adj [DecidableEq V] {H : SimpleGraph V} {V_sub S A₀ : Finset V}
    {u v : V} (hu : u ∈ reachSet H V_sub S A₀) (hv : v ∈ V_sub \ S) (hadj : H.Adj u v) :
    v ∈ reachSet H V_sub S A₀ := by
  obtain ⟨-, a, ha, p, hp⟩ := mem_reachSet.mp hu
  refine mem_reachSet.mpr ⟨hv, a, ha, p.append (Walk.cons hadj Walk.nil), ?_⟩
  intro x hx
  rcases (Walk.mem_support_append_iff p _).mp hx with hx1 | hx2
  · exact hp x hx1
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx2
    rcases hx2 with hxu | hxv
    · rw [hxu]; exact hp u p.end_mem_support
    · rw [hxv]; exact hv

private lemma edgeBetween_reachSet_subset_edgesTouching [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {V_sub S A₀ C : Finset V} (hC : C ⊆ V_sub) :
    edgeBetween H (C ∩ reachSet H V_sub S A₀) (C \ reachSet H V_sub S A₀) ⊆
      edgesTouching H (C ∩ S) := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
      rw [mem_edgeBetween] at he
      obtain ⟨hadj, hor⟩ := he
      have haux : ∀ {a b : V}, H.Adj a b → a ∈ C ∩ reachSet H V_sub S A₀ →
          b ∈ C \ reachSet H V_sub S A₀ → s(a, b) ∈ edgesTouching H (C ∩ S) := by
        intro a b hab ha hb
        have haR : a ∈ reachSet H V_sub S A₀ := (Finset.mem_inter.mp ha).2
        have hbC : b ∈ C := (Finset.mem_sdiff.mp hb).1
        have hbnotR : b ∉ reachSet H V_sub S A₀ := (Finset.mem_sdiff.mp hb).2
        have hbS : b ∈ S := by
          by_contra hbnotS
          exact hbnotR (mem_reachSet_of_adj haR (Finset.mem_sdiff.mpr ⟨hC hbC, hbnotS⟩) hab)
        exact mem_edgesTouching_of_adj_right hab (Finset.mem_inter.mpr ⟨hbC, hbS⟩)
      rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact haux hadj hu hv
      · rw [Sym2.eq_swap]; exact haux hadj.symm hv hu

/-- Appending two simple paths whose supports meet only at the glue vertex yields a simple path. -/
private lemma isPath_append_of_inter_eq_end {H : SimpleGraph V} {u v w : V}
    {p : H.Walk u v} {q : H.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append]
  have hp_nd : p.support.Nodup := hp.support_nodup
  have hdl_sub : p.support.dropLast.Sublist p.support := List.dropLast_sublist _
  refine ⟨hp_nd.sublist hdl_sub, hq.support_nodup, fun x hx1 y hy2 hxy ↦ ?_⟩
  subst hxy
  have hx_eq : x = v := hinter x (hdl_sub.subset hx1) hy2
  subst hx_eq
  have hcat := p.dropLast_support_concat
  rw [← hcat, List.nodup_append] at hp_nd
  exact hp_nd.2.2 x hx1 x (List.mem_singleton_self x) rfl

private lemma getVert_inj_of_isPath {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have h1 : p.support[i]'(by omega) = p.getVert i := (Walk.getVert_eq_support_getElem p hi).symm
  have h2 : p.support[j]'(by omega) = p.getVert j := (Walk.getVert_eq_support_getElem p hj).symm
  have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
  have hfin : (⟨i, by omega⟩ : Fin p.support.length) = ⟨j, by omega⟩ :=
    hinj (h1.trans (heq.trans h2.symm))
  exact congrArg Fin.val hfin

/-- Every vertex of a nontrivial path (`length ≥ 1`) at its start has a neighbor in the path
distinct from the start, and similarly at its end. -/
private lemma exists_adj_ne_start_of_pos_length {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (hp : p.IsPath) (hlen : 0 < p.length) :
    ∃ w ∈ p.support, w ≠ u ∧ H.Adj u w := by
  cases p with
  | nil => simp at hlen
  | cons hadj p' =>
      rename_i x
      have hne : x ≠ u := hadj.ne'
      exact ⟨x, by simp, hne, hadj⟩

private lemma exists_adj_ne_end_of_pos_length {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (hp : p.IsPath) (hlen : 0 < p.length) :
    ∃ w ∈ p.support, w ≠ v ∧ H.Adj v w := by
  obtain ⟨w, hw, hne, hadj⟩ :=
    exists_adj_ne_start_of_pos_length p.reverse hp.reverse (by rwa [Walk.length_reverse])
  exact ⟨w, by rwa [Walk.support_reverse, List.mem_reverse] at hw, hne, hadj⟩

/-- Lifting a walk inside `V_sub` from `H` to `H.induce (V_sub : Set V)`. -/
private lemma lift_walk_induce {H : SimpleGraph V} {S : Set V} {u v : V}
    (p : H.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) :
    ∃ q : (H.induce S).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩,
      ∀ y ∈ q.support, y.1 ∈ p.support := by
  induction p with
  | nil =>
      refine ⟨Walk.nil, fun y hy ↦ ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hy
      rw [hy]; exact Walk.start_mem_support _
  | cons hadj p' ih =>
      rename_i u₁ v₁ w₁
      have hp' : ∀ x ∈ p'.support, x ∈ S := fun x hx ↦
        hp x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
      obtain ⟨q', hq'⟩ := ih hp'
      have hadj' : (H.induce S).Adj ⟨u₁, hp u₁ (by simp)⟩ ⟨v₁, hp' v₁ p'.start_mem_support⟩ := hadj
      refine ⟨Walk.cons hadj' q', fun y hy ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · simp
      · rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (hq' y hy')

/-- Floor-iteration sequence `M_seq c W r`: `⌊c * W⌋` at `r = 0`, `⌊c * M_seq r⌋` at `r + 1`. -/
private noncomputable def stitchCount (c W : ℝ) : ℕ → ℕ
  | 0 => Nat.floor (c * W)
  | r + 1 => Nat.floor (c * (stitchCount c W r : ℝ))

private lemma stitchCount_ge {c W : ℝ} (hc0 : 0 < c) (hc_half : c ≤ 1 / 2) :
    ∀ r : ℕ, c ^ (r + 1) * W - 2 ≤ (stitchCount c W r : ℝ) := by
  intro r
  induction r with
  | zero =>
      dsimp only [stitchCount]
      have h1 : c * W - 1 < (Nat.floor (c * W) : ℝ) := Nat.sub_one_lt_floor (c * W)
      rw [pow_one]
      linarith
  | succ r ih =>
      dsimp only [stitchCount]
      have h1 : c * (stitchCount c W r : ℝ) - 1 < (Nat.floor (c * (stitchCount c W r : ℝ)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2 : c * (c ^ (r + 1) * W - 2) ≤ c * (stitchCount c W r : ℝ) :=
        mul_le_mul_of_nonneg_left ih hc0.le
      have h3 : c ^ (r + 2) * W - 2 ≤ c * (c ^ (r + 1) * W - 2) - 1 := by
        have hpow : c ^ (r + 2) = c * c ^ (r + 1) := by rw [pow_succ']
        rw [hpow]
        linarith
      linarith

private lemma stitchCount_antitone {c W : ℝ} (hc1 : c ≤ 1) :
    ∀ r : ℕ, stitchCount c W (r + 1) ≤ stitchCount c W r := by
  intro r
  dsimp only [stitchCount]
  have hle : c * (stitchCount c W r : ℝ) ≤ (stitchCount c W r : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) hc1
  exact Nat.floor_le_of_le hle

private lemma stitchCount_le_zero {c W : ℝ} (hc1 : c ≤ 1) :
    ∀ r : ℕ, stitchCount c W r ≤ stitchCount c W 0 := by
  intro r
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (stitchCount_antitone hc1 r).trans ih

end Helpers

/-! ### Section 2: Single-step Menger conversion -/

section SingleStepMenger

/-- **Single-Step Menger**: a cluster flow `F` of value `≥ W` from `Q₁` to `Q₂` through
`α₀`-edge-well-linked internal clusters `U` yields `M` pairwise vertex-disjoint simple paths in `H`
from `Q₁` to `Q₂` with all internal vertices in `U.biUnion id`, whenever
`2 * Δ * M ≤ α₀ * W`. -/
theorem exists_vertexDisjointPaths_of_clusterFlow [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {π : Finset (Finset V)} {Q₁ Q₂ : Finset V} {U : Finset (Finset V)}
    {F : ClusterFlow (Finset V)} {α₀ W : ℝ} {Δ M : ℕ}
    (hπ : IsClusterPartition π)
    (hQ₁ : Q₁ ∈ π) (hQ₂ : Q₂ ∈ π) (hne : Q₁ ≠ Q₂)
    (hU : U ⊆ π) (hQ₁U : Q₁ ∉ U) (hQ₂U : Q₂ ∉ U)
    (hwl : ∀ C ∈ U, IsEdgeWellLinked H C α₀)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1)
    (hdeg : ∀ v : V, #(H.neighborFinset v) ≤ Δ) (hΔ : 1 ≤ Δ)
    (hnn : IsNonnegFlow F) (hW : W ≤ flowValue F) (hcap : RespectsCap (clusterCap H) F)
    (hF_walk : ∀ pw ∈ F,
      pw.1.head? = some Q₁ ∧ pw.1.getLast? = some Q₂ ∧
      (∀ c ∈ pw.1, c = Q₁ ∨ c = Q₂ ∨ c ∈ U))
    (hM : 2 * (Δ : ℝ) * (M : ℝ) ≤ α₀ * W) :
    ∃ (a b : Fin M → V) (P : ∀ i : Fin M, H.Walk (a i) (b i)),
      (∀ i, a i ∈ Q₁) ∧ (∀ i, b i ∈ Q₂) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∈ U.biUnion id) ∧
      (Pairwise fun i j : Fin M ↦ (P i).support.Disjoint (P j).support) := by
  classical
  let V_step : Finset V := Q₁ ∪ Q₂ ∪ U.biUnion id
  let G_step : SimpleGraph V_step := H.induce (V_step : Set V)
  let A_step : Finset V_step := Finset.univ.filter fun v : V_step ↦ v.1 ∈ Q₁
  let B_step : Finset V_step := Finset.univ.filter fun v : V_step ↦ v.1 ∈ Q₂
  have hQ₁_sub : Q₁ ⊆ V_step := fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hQ₂_sub : Q₂ ⊆ V_step := fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have hU_sub : ∀ C ∈ U, C ⊆ V_step := fun C hC v hv ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩)
  have hmenger : ∀ X : Finset V_step, #X < M →
      ∃ a ∈ A_step, ∃ b ∈ B_step, ∃ p : G_step.Walk a b, ∀ v ∈ p.support, v ∉ X := by
    intro X hXlt
    by_contra hno
    push Not at hno
    let S : Finset V := X.image Subtype.val
    have hS_card : #S = #X := Finset.card_image_of_injective _ Subtype.val_injective
    let A : Finset V := reachSet H V_step S Q₁
    have hA_sub : A ⊆ V_step \ S := reachSet_subset
    have hQ₂_disj_A : Disjoint Q₂ A := by
      rw [Finset.disjoint_left]
      intro b hbQ₂ hbA
      obtain ⟨-, a, ha, p, hp⟩ := mem_reachSet.mp hbA
      have haQ₁ : a ∈ Q₁ := (Finset.mem_inter.mp ha).1
      have hpV : ∀ x ∈ p.support, x ∈ (V_step : Set V) := fun x hx ↦
        (Finset.mem_sdiff.mp (hp x hx)).1
      obtain ⟨q, hq⟩ := lift_walk_induce p hpV
      have ha_mem : (⟨a, hpV a p.start_mem_support⟩ : V_step) ∈ A_step :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haQ₁⟩
      have hb_mem : (⟨b, hpV b p.end_mem_support⟩ : V_step) ∈ B_step :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbQ₂⟩
      obtain ⟨y, hyq, hyX⟩ := hno _ ha_mem _ hb_mem q
      have hy_notS : y.1 ∉ S := (Finset.mem_sdiff.mp (hp y.1 (hq y hyq))).2
      exact hy_notS (Finset.mem_image.mpr ⟨y, hyX, rfl⟩)
    -- Cluster cut: put `Q₁` on the left, `Q₂` on the right, and each `C ∈ U` by majority boundary.
    let All : Finset (Finset V) := {Q₁, Q₂} ∪ U
    let Left : Finset (Finset V) :=
      {Q₁} ∪ U.filter fun C ↦ #(edgeBetween H (C \ A) Cᶜ) ≤ #(edgeBetween H (C ∩ A) Cᶜ)
    let Right : Finset (Finset V) := All \ Left
    have hAll_sub : All ⊆ π := by
      intro C hC
      rcases Finset.mem_union.mp hC with h12 | hCU
      · rcases Finset.mem_insert.mp h12 with rfl | h2
        · exact hQ₁
        · rw [Finset.mem_singleton.mp h2]; exact hQ₂
      · exact hU hCU
    have hLeft_sub : Left ⊆ All := by
      intro C hC
      rcases Finset.mem_union.mp hC with h1 | hU'
      · rw [Finset.mem_singleton.mp h1]
        exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hU').1
    have hQ₁_L : Q₁ ∈ Left := Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hQ₂_notL : Q₂ ∉ Left := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | hU'
      · exact hne (Finset.mem_singleton.mp h1).symm
      · exact hQ₂U (Finset.mem_filter.mp hU').1
    let cutE : Finset (Sym2 (Finset V)) := (Left ×ˢ Right).image fun p ↦ s(p.1, p.2)
    have hflow_le : W ≤ ∑ e ∈ cutE, clusterCap H e := by
      refine hW.trans (flowValue_le_sum_cap_cut (S := Left) hnn hcap ?_ ?_)
      · intro pw hpw
        obtain ⟨hh, hl, -⟩ := hF_walk pw hpw
        exact ⟨Q₁, hQ₁_L, Q₂, hQ₂_notL, hh, hl⟩
      · intro pw hpw e he he1 he2
        obtain ⟨-, -, hmem⟩ := hF_walk pw hpw
        have he2_in : e.2 ∈ pw.1 := (BuildTree.mem_of_mem_pathEdges he).2
        have he2_All : e.2 ∈ All := by
          rcases hmem e.2 he2_in with rfl | rfl | hU2
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact Finset.mem_union_right _ hU2
        exact Finset.mem_image.mpr
          ⟨(e.1, e.2), Finset.mem_product.mpr ⟨he1, Finset.mem_sdiff.mpr ⟨he2_All, he2⟩⟩, rfl⟩
    -- Unroll `∑ e ∈ cutE, clusterCap H e` into `∑ p ∈ Left ×ˢ Right, #(edgeBetween H p.1 p.2)`.
    have hsum_cut : ∑ e ∈ cutE, clusterCap H e ≤
        ∑ p ∈ Left ×ˢ Right, (#(edgeBetween H p.1 p.2) : ℝ) := by
      calc ∑ e ∈ cutE, clusterCap H e
          ≤ ∑ p ∈ Left ×ˢ Right, clusterCap H s(p.1, p.2) :=
            Finset.sum_image_le_of_nonneg fun _ _ ↦ clusterCap_nonneg H _
        _ = ∑ p ∈ Left ×ˢ Right, (#(edgeBetween H p.1 p.2) : ℝ) := by
            refine Finset.sum_congr rfl fun p _ ↦ clusterCap_mk H p.1 p.2
    -- Split every crossing edge in `edgeBetween H C₁ C₂` into:
    -- (1) touching `S`, (2a) both endpoints in `A` (`C₂ ∈ U ∩ Right`), (2b) neither in `A`
    -- (`C₁ ∈ U ∩ Left`).
    let E_S : Finset V × Finset V → Finset (Sym2 V) := fun p ↦
      (edgeBetween H p.1 p.2).filter fun e ↦ e ∈ edgesTouching H S
    let E_2a : Finset V × Finset V → Finset (Sym2 V) := fun p ↦
      (edgeBetween H p.1 p.2).filter fun e ↦
        e ∉ edgesTouching H S ∧ ∀ x ∈ e, x ∈ A
    let E_2b : Finset V × Finset V → Finset (Sym2 V) := fun p ↦
      (edgeBetween H p.1 p.2).filter fun e ↦
        e ∉ edgesTouching H S ∧ ∀ x ∈ e, x ∉ A
    have hsplit_pair : ∀ p ∈ Left ×ˢ Right,
        #(edgeBetween H p.1 p.2) ≤ #(E_S p) + #(E_2a p) + #(E_2b p) := by
      intro p hp
      have hp1L : p.1 ∈ Left := (Finset.mem_product.mp hp).1
      have hp2R : p.2 ∈ Right := (Finset.mem_product.mp hp).2
      have hsub_all : ∀ C ∈ All, C ⊆ V_step := by
        intro C hC
        rcases Finset.mem_union.mp hC with h12 | hCU
        · rcases Finset.mem_insert.mp h12 with rfl | h2
          · exact hQ₁_sub
          · rw [Finset.mem_singleton.mp h2]; exact hQ₂_sub
        · exact hU_sub C hCU
      have hp1V : p.1 ⊆ V_step := hsub_all p.1 (hLeft_sub hp1L)
      have hp2V : p.2 ⊆ V_step := hsub_all p.2 (Finset.mem_sdiff.mp hp2R).1
      have hcov : edgeBetween H p.1 p.2 ⊆ E_S p ∪ E_2a p ∪ E_2b p := by
        intro e he
        by_cases hS : e ∈ edgesTouching H S
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hS⟩))
        · induction e using Sym2.ind with
          | _ u v =>
              rw [mem_edgeBetween] at he
              obtain ⟨hadj, hor⟩ := he
              have huV : u ∈ V_step := by
                rcases hor with ⟨hu1, _⟩ | ⟨hu2, _⟩
                · exact hp1V hu1
                · exact hp2V hu2
              have hvV : v ∈ V_step := by
                rcases hor with ⟨_, hv2⟩ | ⟨_, hv1⟩
                · exact hp2V hv2
                · exact hp1V hv1
              have hu_notS : u ∉ S := fun huS ↦ hS (mem_edgesTouching_of_adj_left hadj huS)
              have hv_notS : v ∉ S := fun hvS ↦ hS (mem_edgesTouching_of_adj_right hadj hvS)
              have hu_vs : u ∈ V_step \ S := Finset.mem_sdiff.mpr ⟨huV, hu_notS⟩
              have hv_vs : v ∈ V_step \ S := Finset.mem_sdiff.mpr ⟨hvV, hv_notS⟩
              by_cases huA : u ∈ A
              · have hvA : v ∈ A := mem_reachSet_of_adj huA hv_vs hadj
                refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                refine Finset.mem_filter.mpr ⟨(mem_edgeBetween).mpr ⟨hadj, hor⟩, hS, ?_⟩
                intro x hx
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact huA
                · exact hvA
              · have hvnotA : v ∉ A := fun hvA ↦ huA (mem_reachSet_of_adj hvA hu_vs hadj.symm)
                refine Finset.mem_union_right _ ?_
                refine Finset.mem_filter.mpr ⟨(mem_edgeBetween).mpr ⟨hadj, hor⟩, hS, ?_⟩
                intro x hx
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact huA
                · exact hvnotA
      calc #(edgeBetween H p.1 p.2)
          ≤ #(E_S p ∪ E_2a p ∪ E_2b p) := Finset.card_le_card hcov
        _ ≤ #(E_S p ∪ E_2a p) + #(E_2b p) := Finset.card_union_le _ _
        _ ≤ #(E_S p) + #(E_2a p) + #(E_2b p) :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    -- Disjointness of `edgeBetween H p.1 p.2` across distinct pairs `p ∈ Left ×ˢ Right`.
    have hdisj_pairs :
        ((Left ×ˢ Right : Finset (Finset V × Finset V)) :
          Set (Finset V × Finset V)).PairwiseDisjoint
          fun p ↦ edgeBetween H p.1 p.2 := by
      intro p₁ hp₁ p₂ hp₂ hne_p
      change Disjoint (edgeBetween H p₁.1 p₁.2) (edgeBetween H p₂.1 p₂.2)
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
          rw [mem_edgeBetween] at he1 he2
          have hmem_unique : ∀ {x : V} {C C' : Finset V}, C ∈ π → C' ∈ π →
              x ∈ C → x ∈ C' → C = C' := by
            intro x C C' hC hC' hxC hxC'
            by_contra hneC
            exact Finset.disjoint_left.mp (hπ.2.1 hC hC' hneC) hxC hxC'
          have hLπ : ∀ C ∈ Left, C ∈ π := fun C hC ↦ hAll_sub (hLeft_sub hC)
          have hRπ : ∀ C ∈ Right, C ∈ π := fun C hC ↦ hAll_sub (Finset.mem_sdiff.mp hC).1
          have hLR_ne : ∀ C ∈ Left, ∀ D ∈ Right, C ≠ D := fun C hC D hD heq ↦
            (Finset.mem_sdiff.mp hD).2 (heq ▸ hC)
          have hp1L := (Finset.mem_product.mp hp₁).1
          have hp1R := (Finset.mem_product.mp hp₁).2
          have hp2L := (Finset.mem_product.mp hp₂).1
          have hp2R := (Finset.mem_product.mp hp₂).2
          rcases he1.2 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases he2.2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
          · exact hne_p (Prod.ext (hmem_unique (hLπ _ hp1L) (hLπ _ hp2L) hu1 hu2)
              (hmem_unique (hRπ _ hp1R) (hRπ _ hp2R) hv1 hv2))
          · exact hLR_ne _ hp1L _ hp2R (hmem_unique (hLπ _ hp1L) (hRπ _ hp2R) hu1 hu2)
          · exact hLR_ne _ hp2L _ hp1R (hmem_unique (hLπ _ hp2L) (hRπ _ hp1R) hu2 hu1)
          · exact hne_p (Prod.ext (hmem_unique (hLπ _ hp1L) (hLπ _ hp2L) hv1 hv2)
              (hmem_unique (hRπ _ hp1R) (hRπ _ hp2R) hu1 hu2))
    -- Part 1 bound: `∑ p ∈ Left ×ˢ Right, #(E_S p) ≤ Δ * #S`.
    have hpart1 : ∑ p ∈ Left ×ˢ Right, #(E_S p) ≤ Δ * #S := by
      have hdisj1 :
          ((Left ×ˢ Right : Finset (Finset V × Finset V)) : Set _).PairwiseDisjoint E_S :=
        fun p₁ hp₁ p₂ hp₂ hne_p ↦
          (hdisj_pairs hp₁ hp₂ hne_p).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub1 : (Left ×ˢ Right).biUnion E_S ⊆ edgesTouching H S := by
        intro e he
        obtain ⟨p, -, hep⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp hep).2
      calc ∑ p ∈ Left ×ˢ Right, #(E_S p)
          = #((Left ×ˢ Right).biUnion E_S) := (Finset.card_biUnion hdisj1).symm
        _ ≤ #(edgesTouching H S) := Finset.card_le_card hsub1
        _ ≤ Δ * #S := card_edgesTouching_le hdeg S
    -- Part 2a bound: `α₀ * ∑ p, #(E_2a p) ≤ ∑ C ∈ U ∩ Right, #(edgeBetween H (C ∩ A) (C \ A))`.
    have hpart2a : α₀ * ((∑ p ∈ Left ×ˢ Right, #(E_2a p) : ℕ) : ℝ) ≤
        ∑ C ∈ U ∩ Right, (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ) := by
      have hsum_swap : ∑ p ∈ Left ×ˢ Right, #(E_2a p) =
          ∑ C₂ ∈ Right, ∑ C₁ ∈ Left, #(E_2a (C₁, C₂)) := by
        rw [Finset.sum_product_right]
      rw [hsum_swap]
      have hQ₂_zero : ∀ C₁ ∈ Left, E_2a (C₁, Q₂) = ∅ := by
        intro C₁ _
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heb, -, hallA⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
            rw [mem_edgeBetween] at heb
            rcases heb.2 with ⟨-, hvQ₂⟩ | ⟨huQ₂, -⟩
            · exact Finset.disjoint_left.mp hQ₂_disj_A hvQ₂ (hallA v (Sym2.mem_mk_right u v))
            · exact Finset.disjoint_left.mp hQ₂_disj_A huQ₂ (hallA u (Sym2.mem_mk_left u v))
      have hRight_eq : Right ⊆ {Q₂} ∪ (U ∩ Right) := by
        intro C hC
        have hCAll := (Finset.mem_sdiff.mp hC).1
        have hCnotL := (Finset.mem_sdiff.mp hC).2
        rcases Finset.mem_union.mp hCAll with h12 | hCU
        · rcases Finset.mem_insert.mp h12 with rfl | h2
          · exact (hCnotL hQ₁_L).elim
          · exact Finset.mem_union_left _ h2
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hCU, hC⟩)
      have hnat_le : ∑ C₂ ∈ Right, ∑ C₁ ∈ Left, #(E_2a (C₁, C₂)) ≤
          ∑ C₂ ∈ U ∩ Right, #(edgeBetween H (C₂ ∩ A) C₂ᶜ) := by
        have hrestrict : ∑ C₂ ∈ Right, ∑ C₁ ∈ Left, #(E_2a (C₁, C₂)) =
            ∑ C₂ ∈ U ∩ Right, ∑ C₁ ∈ Left, #(E_2a (C₁, C₂)) := by
          symm
          refine Finset.sum_subset (Finset.inter_subset_right) fun C₂ hC₂R hC₂not ↦ ?_
          have hC₂_eq : C₂ = Q₂ := by
            rcases Finset.mem_union.mp (hRight_eq hC₂R) with h2 | hUR
            · exact Finset.mem_singleton.mp h2
            · exact (hC₂not hUR).elim
          subst hC₂_eq
          exact Finset.sum_eq_zero fun C₁ hC₁ ↦ by rw [hQ₂_zero C₁ hC₁, Finset.card_empty]
        rw [hrestrict]
        refine Finset.sum_le_sum fun C₂ hC₂ ↦ ?_
        have hC₂U : C₂ ∈ U := (Finset.mem_inter.mp hC₂).1
        have hC₂R : C₂ ∈ Right := (Finset.mem_inter.mp hC₂).2
        have hdisjL : (Left : Set (Finset V)).PairwiseDisjoint fun C₁ ↦ E_2a (C₁, C₂) := by
          intro C₁ hC₁ C₁' hC₁' hneC
          have hp1 : (C₁, C₂) ∈ Left ×ˢ Right := Finset.mem_product.mpr ⟨hC₁, hC₂R⟩
          have hp2 : (C₁', C₂) ∈ Left ×ˢ Right := Finset.mem_product.mpr ⟨hC₁', hC₂R⟩
          exact (hdisj_pairs hp1 hp2 (fun h ↦ hneC (congrArg Prod.fst h))).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsub_bdy : Left.biUnion (fun C₁ ↦ E_2a (C₁, C₂)) ⊆ edgeBetween H (C₂ ∩ A) C₂ᶜ := by
          intro e he
          obtain ⟨C₁, hC₁L, he2a⟩ := Finset.mem_biUnion.mp he
          obtain ⟨heb, -, hallA⟩ := Finset.mem_filter.mp he2a
          have hne12 : C₁ ≠ C₂ := fun h ↦ (Finset.mem_sdiff.mp hC₂R).2 (h ▸ hC₁L)
          have hdisj12 : Disjoint C₁ C₂ :=
            hπ.2.1 (hAll_sub (hLeft_sub hC₁L)) (hU hC₂U) hne12
          induction e using Sym2.ind with
          | _ u v =>
              rw [mem_edgeBetween] at heb ⊢
              refine ⟨heb.1, ?_⟩
              rcases heb.2 with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
              · exact Or.inr ⟨Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj12 hu1),
                  Finset.mem_inter.mpr ⟨hv2, hallA v (Sym2.mem_mk_right u v)⟩⟩
              · exact Or.inl ⟨Finset.mem_inter.mpr ⟨hu2, hallA u (Sym2.mem_mk_left u v)⟩,
                  Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj12 hv1)⟩
        calc ∑ C₁ ∈ Left, #(E_2a (C₁, C₂))
            = #(Left.biUnion fun C₁ ↦ E_2a (C₁, C₂)) := (Finset.card_biUnion hdisjL).symm
          _ ≤ #(edgeBetween H (C₂ ∩ A) C₂ᶜ) := Finset.card_le_card hsub_bdy
      calc α₀ * ((∑ C₂ ∈ Right, ∑ C₁ ∈ Left, #(E_2a (C₁, C₂)) : ℕ) : ℝ)
          ≤ α₀ * ((∑ C₂ ∈ U ∩ Right, #(edgeBetween H (C₂ ∩ A) C₂ᶜ) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnat_le) hα₀_pos.le
        _ = ∑ C₂ ∈ U ∩ Right, α₀ * (#(edgeBetween H (C₂ ∩ A) C₂ᶜ) : ℝ) := by
            push_cast; rw [Finset.mul_sum]
        _ ≤ ∑ C₂ ∈ U ∩ Right, (#(edgeBetween H (C₂ ∩ A) (C₂ \ A)) : ℝ) := by
            refine Finset.sum_le_sum fun C₂ hC₂ ↦ ?_
            have hC₂U : C₂ ∈ U := (Finset.mem_inter.mp hC₂).1
            have hC₂notL : C₂ ∉ Left := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hC₂).2).2
            have hlt : #(edgeBetween H (C₂ ∩ A) C₂ᶜ) < #(edgeBetween H (C₂ \ A) C₂ᶜ) := by
              by_contra hge
              push Not at hge
              exact hC₂notL (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC₂U, hge⟩))
            have hmin : min #(edgeBetween H (C₂ ∩ A) C₂ᶜ) #(edgeBetween H (C₂ \ (C₂ ∩ A)) C₂ᶜ) =
                #(edgeBetween H (C₂ ∩ A) C₂ᶜ) := by
              have hsdiff : C₂ \ (C₂ ∩ A) = C₂ \ A := by ext x; simp
              rw [hsdiff]
              exact min_eq_left hlt.le
            have hwl2 := hwl C₂ hC₂U (C₂ ∩ A) Finset.inter_subset_left
            have hsdiff : C₂ \ (C₂ ∩ A) = C₂ \ A := by ext x; simp
            rw [hmin, hsdiff] at hwl2
            exact hwl2
    -- Part 2b bound: `α₀ * ∑ p, #(E_2b p) ≤ ∑ C ∈ U ∩ Left, #(edgeBetween H (C ∩ A) (C \ A))`.
    have hpart2b : α₀ * ((∑ p ∈ Left ×ˢ Right, #(E_2b p) : ℕ) : ℝ) ≤
        ∑ C ∈ U ∩ Left, (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ) := by
      rw [Finset.sum_product]
      have hQ₁_zero : ∀ C₂ ∈ Right, E_2b (Q₁, C₂) = ∅ := by
        intro C₂ _
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heb, hnotS, hnoneA⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
            rw [mem_edgeBetween] at heb
            rcases heb.2 with ⟨huQ₁, -⟩ | ⟨-, hvQ₁⟩
            · have hu_notS : u ∉ S := fun huS ↦ hnotS (mem_edgesTouching_of_adj_left heb.1 huS)
              have huA : u ∈ A := inter_sdiff_subset_reachSet
                (Finset.mem_inter.mpr ⟨huQ₁, Finset.mem_sdiff.mpr ⟨hQ₁_sub huQ₁, hu_notS⟩⟩)
              exact hnoneA u (Sym2.mem_mk_left u v) huA
            · have hv_notS : v ∉ S := fun hvS ↦ hnotS (mem_edgesTouching_of_adj_right heb.1 hvS)
              have hvA : v ∈ A := inter_sdiff_subset_reachSet
                (Finset.mem_inter.mpr ⟨hvQ₁, Finset.mem_sdiff.mpr ⟨hQ₁_sub hvQ₁, hv_notS⟩⟩)
              exact hnoneA v (Sym2.mem_mk_right u v) hvA
      have hLeft_eq : Left ⊆ {Q₁} ∪ (U ∩ Left) := by
        intro C hC
        rcases Finset.mem_union.mp hC with h1 | hU'
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hU').1, hC⟩)
      have hnat_le : ∑ C₁ ∈ Left, ∑ C₂ ∈ Right, #(E_2b (C₁, C₂)) ≤
          ∑ C₁ ∈ U ∩ Left, #(edgeBetween H (C₁ \ A) C₁ᶜ) := by
        have hrestrict : ∑ C₁ ∈ Left, ∑ C₂ ∈ Right, #(E_2b (C₁, C₂)) =
            ∑ C₁ ∈ U ∩ Left, ∑ C₂ ∈ Right, #(E_2b (C₁, C₂)) := by
          symm
          refine Finset.sum_subset Finset.inter_subset_right fun C₁ hC₁L hC₁not ↦ ?_
          have hC₁_eq : C₁ = Q₁ := by
            rcases Finset.mem_union.mp (hLeft_eq hC₁L) with h1 | hUL
            · exact Finset.mem_singleton.mp h1
            · exact (hC₁not hUL).elim
          subst hC₁_eq
          exact Finset.sum_eq_zero fun C₂ hC₂ ↦ by rw [hQ₁_zero C₂ hC₂, Finset.card_empty]
        rw [hrestrict]
        refine Finset.sum_le_sum fun C₁ hC₁ ↦ ?_
        have hC₁U : C₁ ∈ U := (Finset.mem_inter.mp hC₁).1
        have hC₁L : C₁ ∈ Left := (Finset.mem_inter.mp hC₁).2
        have hdisjR : (Right : Set (Finset V)).PairwiseDisjoint fun C₂ ↦ E_2b (C₁, C₂) := by
          intro C₂ hC₂ C₂' hC₂' hneC
          have hp1 : (C₁, C₂) ∈ Left ×ˢ Right := Finset.mem_product.mpr ⟨hC₁L, hC₂⟩
          have hp2 : (C₁, C₂') ∈ Left ×ˢ Right := Finset.mem_product.mpr ⟨hC₁L, hC₂'⟩
          exact (hdisj_pairs hp1 hp2 (fun h ↦ hneC (congrArg Prod.snd h))).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsub_bdy : Right.biUnion (fun C₂ ↦ E_2b (C₁, C₂)) ⊆ edgeBetween H (C₁ \ A) C₁ᶜ := by
          intro e he
          obtain ⟨C₂, hC₂R, he2b⟩ := Finset.mem_biUnion.mp he
          obtain ⟨heb, -, hnoneA⟩ := Finset.mem_filter.mp he2b
          have hne12 : C₁ ≠ C₂ := fun h ↦ (Finset.mem_sdiff.mp hC₂R).2 (h ▸ hC₁L)
          have hdisj12 : Disjoint C₁ C₂ :=
            hπ.2.1 (hU hC₁U) (hAll_sub (Finset.mem_sdiff.mp hC₂R).1) hne12
          induction e using Sym2.ind with
          | _ u v =>
              rw [mem_edgeBetween] at heb ⊢
              refine ⟨heb.1, ?_⟩
              rcases heb.2 with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
              · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu1, hnoneA u (Sym2.mem_mk_left u v)⟩,
                  Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj12 hv2)⟩
              · exact Or.inr ⟨Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj12 hu2),
                  Finset.mem_sdiff.mpr ⟨hv1, hnoneA v (Sym2.mem_mk_right u v)⟩⟩
        calc ∑ C₂ ∈ Right, #(E_2b (C₁, C₂))
            = #(Right.biUnion fun C₂ ↦ E_2b (C₁, C₂)) := (Finset.card_biUnion hdisjR).symm
          _ ≤ #(edgeBetween H (C₁ \ A) C₁ᶜ) := Finset.card_le_card hsub_bdy
      calc α₀ * ((∑ C₁ ∈ Left, ∑ C₂ ∈ Right, #(E_2b (C₁, C₂)) : ℕ) : ℝ)
          ≤ α₀ * ((∑ C₁ ∈ U ∩ Left, #(edgeBetween H (C₁ \ A) C₁ᶜ) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnat_le) hα₀_pos.le
        _ = ∑ C₁ ∈ U ∩ Left, α₀ * (#(edgeBetween H (C₁ \ A) C₁ᶜ) : ℝ) := by
            push_cast; rw [Finset.mul_sum]
        _ ≤ ∑ C₁ ∈ U ∩ Left, (#(edgeBetween H (C₁ ∩ A) (C₁ \ A)) : ℝ) := by
            refine Finset.sum_le_sum fun C₁ hC₁ ↦ ?_
            have hC₁U : C₁ ∈ U := (Finset.mem_inter.mp hC₁).1
            have hC₁L : C₁ ∈ Left := (Finset.mem_inter.mp hC₁).2
            have hle : #(edgeBetween H (C₁ \ A) C₁ᶜ) ≤ #(edgeBetween H (C₁ ∩ A) C₁ᶜ) := by
              rcases Finset.mem_union.mp hC₁L with h1 | hU'
              · exact (hQ₁U ((Finset.mem_singleton.mp h1) ▸ hC₁U)).elim
              · exact (Finset.mem_filter.mp hU').2
            have hmin : min #(edgeBetween H (C₁ ∩ A) C₁ᶜ) #(edgeBetween H (C₁ \ (C₁ ∩ A)) C₁ᶜ) =
                #(edgeBetween H (C₁ \ A) C₁ᶜ) := by
              have hsdiff : C₁ \ (C₁ ∩ A) = C₁ \ A := by ext x; simp
              rw [hsdiff]
              exact min_eq_right hle
            have hwl1 := hwl C₁ hC₁U (C₁ ∩ A) Finset.inter_subset_left
            have hsdiff : C₁ \ (C₁ ∩ A) = C₁ \ A := by ext x; simp
            rw [hmin, hsdiff] at hwl1
            exact hwl1
    -- Combine `(U ∩ Right)` and `(U ∩ Left)` sums via pairwise disjointness of `U` in `S`.
    have hsum_U : ∑ C ∈ U ∩ Right, (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ) +
        ∑ C ∈ U ∩ Left, (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ) ≤ (Δ : ℝ) * (#S : ℝ) := by
      have hdisj_RL : Disjoint (U ∩ Right) (U ∩ Left) := by
        rw [Finset.disjoint_left]
        intro C hCR hCL
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hCR).2).2 (Finset.mem_inter.mp hCL).2
      have hun_sub : (U ∩ Right) ∪ (U ∩ Left) ⊆ U :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hnat_U : ∑ C ∈ U, #(edgeBetween H (C ∩ A) (C \ A)) ≤ Δ * #S := by
        have hdisj_CS : (U : Set (Finset V)).PairwiseDisjoint fun C ↦ C ∩ S :=
          fun C₁ hC₁ C₂ hC₂ hneC ↦
            (hπ.2.1 (hU hC₁) (hU hC₂) hneC).mono Finset.inter_subset_left Finset.inter_subset_left
        have hbiU_sub : U.biUnion (fun C ↦ C ∩ S) ⊆ S := by
          intro v hv
          obtain ⟨C, -, hvCS⟩ := Finset.mem_biUnion.mp hv
          exact (Finset.mem_inter.mp hvCS).2
        calc ∑ C ∈ U, #(edgeBetween H (C ∩ A) (C \ A))
            ≤ ∑ C ∈ U, #(edgesTouching H (C ∩ S)) :=
              Finset.sum_le_sum fun C hC ↦
                Finset.card_le_card (edgeBetween_reachSet_subset_edgesTouching (hU_sub C hC))
          _ ≤ ∑ C ∈ U, Δ * #(C ∩ S) :=
              Finset.sum_le_sum fun C _ ↦ card_edgesTouching_le hdeg (C ∩ S)
          _ = Δ * ∑ C ∈ U, #(C ∩ S) := (Finset.mul_sum ..).symm
          _ = Δ * #(U.biUnion fun C ↦ C ∩ S) := by rw [Finset.card_biUnion hdisj_CS]
          _ ≤ Δ * #S := Nat.mul_le_mul_left Δ (Finset.card_le_card hbiU_sub)
      calc ∑ C ∈ U ∩ Right, (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ) +
              ∑ C ∈ U ∩ Left, (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ)
          = ∑ C ∈ (U ∩ Right) ∪ (U ∩ Left), (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ) :=
            (Finset.sum_union hdisj_RL).symm
        _ ≤ ∑ C ∈ U, (#(edgeBetween H (C ∩ A) (C \ A)) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hun_sub fun _ _ _ ↦ Nat.cast_nonneg _
        _ = ((∑ C ∈ U, #(edgeBetween H (C ∩ A) (C \ A)) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((Δ * #S : ℕ) : ℝ) := Nat.cast_le.mpr hnat_U
        _ = (Δ : ℝ) * (#S : ℝ) := by push_cast; rfl
    -- Final contradiction: `α₀ * W ≤ 2 * Δ * #S < 2 * Δ * M ≤ α₀ * W`.
    have hW_split : W ≤ ((∑ p ∈ Left ×ˢ Right, #(E_S p) : ℕ) : ℝ) +
        ((∑ p ∈ Left ×ˢ Right, #(E_2a p) : ℕ) : ℝ) +
        ((∑ p ∈ Left ×ˢ Right, #(E_2b p) : ℕ) : ℝ) := by
      have hsum_nat : ∑ p ∈ Left ×ˢ Right, #(edgeBetween H p.1 p.2) ≤
          ∑ p ∈ Left ×ˢ Right, #(E_S p) + ∑ p ∈ Left ×ˢ Right, #(E_2a p) +
            ∑ p ∈ Left ×ˢ Right, #(E_2b p) := by
        calc ∑ p ∈ Left ×ˢ Right, #(edgeBetween H p.1 p.2)
            ≤ ∑ p ∈ Left ×ˢ Right, (#(E_S p) + #(E_2a p) + #(E_2b p)) :=
              Finset.sum_le_sum fun p hp ↦ hsplit_pair p hp
          _ = _ := by simp only [Finset.sum_add_distrib]
      have hcast : ∑ p ∈ Left ×ˢ Right, (#(edgeBetween H p.1 p.2) : ℝ) ≤
          ((∑ p ∈ Left ×ˢ Right, #(E_S p) : ℕ) : ℝ) +
          ((∑ p ∈ Left ×ˢ Right, #(E_2a p) : ℕ) : ℝ) +
          ((∑ p ∈ Left ×ˢ Right, #(E_2b p) : ℕ) : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hsum_nat
        push_cast at this ⊢
        exact this
      linarith
    have hαW_le : α₀ * W ≤ 2 * (Δ : ℝ) * (#S : ℝ) := by
      have h1 : α₀ * ((∑ p ∈ Left ×ˢ Right, #(E_S p) : ℕ) : ℝ) ≤ (Δ : ℝ) * (#S : ℝ) := by
        have hp1r : ((∑ p ∈ Left ×ˢ Right, #(E_S p) : ℕ) : ℝ) ≤ (Δ : ℝ) * (#S : ℝ) := by
          exact_mod_cast hpart1
        have hle1 : α₀ * ((∑ p ∈ Left ×ˢ Right, #(E_S p) : ℕ) : ℝ) ≤
            1 * ((∑ p ∈ Left ×ˢ Right, #(E_S p) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hα₀_le (Nat.cast_nonneg _)
        linarith
      have hmul : α₀ * W ≤ α₀ * ((∑ p ∈ Left ×ˢ Right, #(E_S p) : ℕ) : ℝ) +
          α₀ * ((∑ p ∈ Left ×ˢ Right, #(E_2a p) : ℕ) : ℝ) +
          α₀ * ((∑ p ∈ Left ×ˢ Right, #(E_2b p) : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hW_split hα₀_pos.le
        linarith
      linarith
    have hS_lt_M : (#S : ℝ) < (M : ℝ) := by
      rw [hS_card]; exact_mod_cast hXlt
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hstrict : 2 * (Δ : ℝ) * (#S : ℝ) < 2 * (Δ : ℝ) * (M : ℝ) :=
      mul_lt_mul_of_pos_left hS_lt_M (by positivity)
    linarith
  obtain ⟨a_s, b_s, P_s, ha_s, hb_s, hP_path, hP_int, hP_disj⟩ :=
    (forall_exists_walk_iff_exists_paths (G := G_step) A_step B_step M).mp hmenger
  let emb : G_step →g H := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  refine ⟨fun i ↦ emb (a_s i), fun i ↦ emb (b_s i), fun i ↦ (P_s i).map emb,
    fun i ↦ (Finset.mem_filter.mp (ha_s i)).2,
    fun i ↦ (Finset.mem_filter.mp (hb_s i)).2,
    fun i ↦ ?_, fun i v hv hne_a hne_b ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only
    rw [Walk.isPath_def, Walk.support_map]
    exact (hP_path i).support_nodup.map Subtype.val_injective
  · dsimp only at hv hne_a hne_b
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨y, hy_supp, rfl⟩ := hv
    have hy_nea : y ≠ a_s i := fun h ↦ hne_a (congrArg Subtype.val h)
    have hy_neb : y ≠ b_s i := fun h ↦ hne_b (congrArg Subtype.val h)
    obtain ⟨hnotA, hnotB⟩ := hP_int i y hy_supp hy_nea hy_neb
    have hnotQ₁ : y.1 ∉ Q₁ := fun h ↦ hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hnotQ₂ : y.1 ∉ Q₂ := fun h ↦ hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases Finset.mem_union.mp y.2 with h12 | hU_mem
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (hnotQ₁ h1).elim
      · exact (hnotQ₂ h2).elim
    · exact hU_mem
  · refine List.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    dsimp only at hv1 hv2
    rw [Walk.support_map, List.mem_map] at hv1 hv2
    obtain ⟨y₁, hy₁, rfl⟩ := hv1
    obtain ⟨y₂, hy₂, heq⟩ := hv2
    have hy_eq : y₁ = y₂ := Subtype.ext heq.symm
    subst hy_eq
    exact List.disjoint_left.mp (hP_disj hij) hy₁ hy₂

end SingleStepMenger

/-! ### Section 3: Internal cluster Menger linking -/

section InternalClusterMenger

/-- **Internal Cluster Menger**: inside an `α₀`-edge-well-linked cluster `C`, any two boundary
subsets `A, B ⊆ C` of size `≥ M` can be linked by `M'` pairwise vertex-disjoint simple paths inside
`C`, whenever `2 * Δ * M' ≤ α₀ * M`. -/
theorem exists_internalPaths_of_isEdgeWellLinked [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {C A B : Finset V} {α₀ : ℝ} {Δ M M' : ℕ}
    (hwl : IsEdgeWellLinked H C α₀)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1)
    (hdeg : ∀ v : V, #(H.neighborFinset v) ≤ Δ) (hΔ : 1 ≤ Δ)
    (hAC : A ⊆ C) (hBC : B ⊆ C)
    (hAbdy : ∀ v ∈ A, ∃ w ∉ C, H.Adj v w)
    (hBbdy : ∀ v ∈ B, ∃ w ∉ C, H.Adj v w)
    (hAcard : M ≤ #A) (hBcard : M ≤ #B)
    (hM' : 2 * (Δ : ℝ) * (M' : ℝ) ≤ α₀ * (M : ℝ)) :
    ∃ (a b : Fin M' → V) (P : ∀ i : Fin M', H.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ∈ C) ∧
      (Pairwise fun i j : Fin M' ↦ (P i).support.Disjoint (P j).support) := by
  classical
  let G_C : SimpleGraph C := H.induce (C : Set V)
  let A_C : Finset C := Finset.univ.filter fun v : C ↦ v.1 ∈ A
  let B_C : Finset C := Finset.univ.filter fun v : C ↦ v.1 ∈ B
  -- Helper: any subset `D ⊆ C` whose vertices each have an outside neighbor contributes at least
  -- `#D` boundary edges in `edgeBetween H E Cᶜ` for any `E ⊇ D`.
  have hbdy_card : ∀ (D E : Finset V), D ⊆ E → E ⊆ C → (∀ v ∈ D, ∃ w ∉ C, H.Adj v w) →
      #D ≤ #(edgeBetween H E Cᶜ) := by
    intro D E hDE hEC hbdy
    have hch : ∀ v : V, ∃ w : V, v ∈ D → w ∉ C ∧ H.Adj v w := fun v ↦ by
      by_cases hv : v ∈ D
      · obtain ⟨w, hwC, hadj⟩ := hbdy v hv
        exact ⟨w, fun _ ↦ ⟨hwC, hadj⟩⟩
      · exact ⟨v, fun h ↦ (hv h).elim⟩
    choose out hout using hch
    let f : V → Sym2 V := fun v ↦ s(v, out v)
    have hsub_img : D.image f ⊆ edgeBetween H E Cᶜ := by
      intro e he
      obtain ⟨v, hvD, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hwC, hadj⟩ := hout v hvD
      exact mem_edgeBetween.mpr ⟨hadj, Or.inl ⟨hDE hvD, Finset.mem_compl.mpr hwC⟩⟩
    have hinj : Set.InjOn f D := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hw₁ := (hout v₁ hv₁).1
      have hv₂C : v₂ ∈ C := hEC (hDE hv₂)
      rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact h1
      · exact (hw₁ (h2.symm ▸ hv₂C)).elim
    calc #D = #(D.image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(edgeBetween H E Cᶜ) := Finset.card_le_card hsub_img
  have hmenger : ∀ X : Finset C, #X < M' →
      ∃ a ∈ A_C, ∃ b ∈ B_C, ∃ p : G_C.Walk a b, ∀ v ∈ p.support, v ∉ X := by
    intro X hXlt
    by_contra hno
    push Not at hno
    let S : Finset V := X.image Subtype.val
    have hS_card : #S = #X := Finset.card_image_of_injective _ Subtype.val_injective
    let L : Finset V := reachSet H C S A
    have hL_sub : L ⊆ C \ S := reachSet_subset
    have hLC : L ⊆ C := hL_sub.trans Finset.sdiff_subset
    have hA_sub_L : A \ S ⊆ L := by
      intro v hv
      have hvA := (Finset.mem_sdiff.mp hv).1
      have hvS := (Finset.mem_sdiff.mp hv).2
      exact inter_sdiff_subset_reachSet
        (Finset.mem_inter.mpr ⟨hvA, Finset.mem_sdiff.mpr ⟨hAC hvA, hvS⟩⟩)
    have hB_sub_CL : B \ S ⊆ C \ L := by
      intro b hb
      have hbB := (Finset.mem_sdiff.mp hb).1
      refine Finset.mem_sdiff.mpr ⟨hBC hbB, fun hbL ↦ ?_⟩
      obtain ⟨-, a, ha, p, hp⟩ := mem_reachSet.mp hbL
      have haA : a ∈ A := (Finset.mem_inter.mp ha).1
      have hpC : ∀ x ∈ p.support, x ∈ (C : Set V) := fun x hx ↦
        (Finset.mem_sdiff.mp (hp x hx)).1
      obtain ⟨q, hq⟩ := lift_walk_induce p hpC
      have ha_mem : (⟨a, hpC a p.start_mem_support⟩ : C) ∈ A_C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haA⟩
      have hb_mem : (⟨b, hpC b p.end_mem_support⟩ : C) ∈ B_C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩
      obtain ⟨y, hyq, hyX⟩ := hno _ ha_mem _ hb_mem q
      have hy_notS : y.1 ∉ S := (Finset.mem_sdiff.mp (hp y.1 (hq y hyq))).2
      exact hy_notS (Finset.mem_image.mpr ⟨y, hyX, rfl⟩)
    have hcard_AS : (M : ℝ) - (#S : ℝ) ≤ (#(edgeBetween H L Cᶜ) : ℝ) := by
      have h1 : M ≤ #(A \ S) + #S := by
        have := Finset.card_sdiff_add_card_inter A S
        have hi : #(A ∩ S) ≤ #S := Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : #(A \ S) ≤ #(edgeBetween H L Cᶜ) :=
        hbdy_card (A \ S) L hA_sub_L hLC fun v hv ↦ hAbdy v (Finset.mem_sdiff.mp hv).1
      have h1r : (M : ℝ) ≤ (#(A \ S) : ℝ) + (#S : ℝ) := by exact_mod_cast h1
      have h2r : (#(A \ S) : ℝ) ≤ (#(edgeBetween H L Cᶜ) : ℝ) := by exact_mod_cast h2
      linarith
    have hcard_BS : (M : ℝ) - (#S : ℝ) ≤ (#(edgeBetween H (C \ L) Cᶜ) : ℝ) := by
      have h1 : M ≤ #(B \ S) + #S := by
        have := Finset.card_sdiff_add_card_inter B S
        have hi : #(B ∩ S) ≤ #S := Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : #(B \ S) ≤ #(edgeBetween H (C \ L) Cᶜ) :=
        hbdy_card (B \ S) (C \ L) hB_sub_CL Finset.sdiff_subset
          fun v hv ↦ hBbdy v (Finset.mem_sdiff.mp hv).1
      have h1r : (M : ℝ) ≤ (#(B \ S) : ℝ) + (#S : ℝ) := by exact_mod_cast h1
      have h2r : (#(B \ S) : ℝ) ≤ (#(edgeBetween H (C \ L) Cᶜ) : ℝ) := by exact_mod_cast h2
      linarith
    have hmin_ge : (M : ℝ) - (#S : ℝ) ≤
        ((min #(edgeBetween H L Cᶜ) #(edgeBetween H (C \ L) Cᶜ) : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      exact le_min hcard_AS hcard_BS
    have hcut_le : #(edgeBetween H L (C \ L)) ≤ Δ * #S := by
      have hsub_t : edgeBetween H L (C \ L) ⊆ edgesTouching H (C ∩ S) := by
        have hCL_eq : edgeBetween H L (C \ L) = edgeBetween H (C ∩ L) (C \ L) := by
          rw [Finset.inter_eq_right.mpr hLC]
        rw [hCL_eq]
        exact edgeBetween_reachSet_subset_edgesTouching Finset.Subset.rfl
      calc #(edgeBetween H L (C \ L))
          ≤ #(edgesTouching H (C ∩ S)) := Finset.card_le_card hsub_t
        _ ≤ Δ * #(C ∩ S) := card_edgesTouching_le hdeg (C ∩ S)
        _ ≤ Δ * #S := Nat.mul_le_mul_left Δ (Finset.card_le_card Finset.inter_subset_right)
    have hwlL := hwl L hLC
    have hcut_r : (#(edgeBetween H L (C \ L)) : ℝ) ≤ (Δ : ℝ) * (#S : ℝ) := by
      exact_mod_cast hcut_le
    have hmul : α₀ * ((M : ℝ) - (#S : ℝ)) ≤ (Δ : ℝ) * (#S : ℝ) :=
      (mul_le_mul_of_nonneg_left hmin_ge hα₀_pos.le).trans (hwlL.trans hcut_r)
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hS_lt : (#S : ℝ) < (M' : ℝ) := by rw [hS_card]; exact_mod_cast hXlt
    have hαM_le : α₀ * (M : ℝ) ≤ 2 * (Δ : ℝ) * (#S : ℝ) := by nlinarith
    have hstrict : 2 * (Δ : ℝ) * (#S : ℝ) < 2 * (Δ : ℝ) * (M' : ℝ) :=
      mul_lt_mul_of_pos_left hS_lt (by positivity)
    linarith
  obtain ⟨a_c, b_c, P_c, ha_c, hb_c, hP_path, -, hP_disj⟩ :=
    (forall_exists_walk_iff_exists_paths (G := G_C) A_C B_C M').mp hmenger
  let emb : G_C →g H := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  refine ⟨fun i ↦ emb (a_c i), fun i ↦ emb (b_c i), fun i ↦ (P_c i).map emb,
    fun i ↦ (Finset.mem_filter.mp (ha_c i)).2,
    fun i ↦ (Finset.mem_filter.mp (hb_c i)).2,
    fun i ↦ ?_, fun i v hv ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only
    rw [Walk.isPath_def, Walk.support_map]
    exact (hP_path i).support_nodup.map Subtype.val_injective
  · dsimp only at hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨y, -, rfl⟩ := hv
    exact y.2
  · refine List.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    dsimp only at hv1 hv2
    rw [Walk.support_map, List.mem_map] at hv1 hv2
    obtain ⟨y₁, hy₁, rfl⟩ := hv1
    obtain ⟨y₂, hy₂, heq⟩ := hv2
    have hy_eq : y₁ = y₂ := Subtype.ext heq.symm
    subst hy_eq
    exact List.disjoint_left.mp (hP_disj hij) hy₁ hy₂

end InternalClusterMenger

/-! ### Section 4: Inductive path stitching across `Q₁, ..., Q_{ℓ-1}` -/

section InductiveStitching

/-- **Stage 4b Main Theorem**: given `ℓ ≥ 2` pairwise cluster-disjoint flows `F r` of value `≥ W`
from `Q r` to `Q (r + 1)` across `α₀`-edge-well-linked clusters of a connected graph `H` of max
degree `≤ Δ`, whenever `(R : ℝ) + 2 ≤ (α₀ / (2 * Δ)) ^ ℓ * W`, there exist `R` pairwise
vertex-disjoint simple paths in `H` visiting the `ℓ - 1` pairwise disjoint connected clusters
`C j = Q (j + 1)` in strict order with contiguous intersections. -/
theorem exists_orderedHorizontalPaths_of_disjointClusterFlows [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {π : Finset (Finset V)} {ℓ Δ R : ℕ} {α₀ W : ℝ}
    {Q : Fin (ℓ + 1) → Finset V} {U : Fin ℓ → Finset (Finset V)}
    {F : Fin ℓ → ClusterFlow (Finset V)}
    (hℓ : 2 ≤ ℓ) (hconn : H.Connected)
    (hπ : IsClusterPartition π)
    (hwl : ∀ C ∈ π, IsEdgeWellLinked H C α₀)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1)
    (hdeg : ∀ v : V, #(H.neighborFinset v) ≤ Δ) (hΔ : 1 ≤ Δ)
    (hW_pos : 0 < W)
    (hQ_inj : Function.Injective Q)
    (hQ_memπ : ∀ r : Fin (ℓ + 1), Q r ∈ π)
    (hU_sub : ∀ r : Fin ℓ, U r ⊆ π)
    (hU_disj : Pairwise fun r₁ r₂ : Fin ℓ ↦ Disjoint (U r₁) (U r₂))
    (hQU_disj : ∀ (r : Fin ℓ) (s : Fin (ℓ + 1)), Q s ∉ U r)
    (hF : ∀ r : Fin ℓ,
      IsNonnegFlow (F r) ∧
      W ≤ flowValue (F r) ∧
      RespectsCap (clusterCap H) (F r) ∧
      (∀ pw ∈ F r,
        pw.1.head? = some (Q r.castSucc) ∧
        pw.1.getLast? = some (Q r.succ) ∧
        (∀ c ∈ pw.1, c = Q r.castSucc ∨ c = Q r.succ ∨ c ∈ U r)))
    (hR : (R : ℝ) + 2 ≤ (α₀ / (2 * (Δ : ℝ))) ^ ℓ * W) :
    ∃ (C : Fin (ℓ - 1) → Finset V) (s t : Fin R → V) (P : ∀ i : Fin R, H.Walk (s i) (t i))
      (a b : Fin R → Fin (ℓ - 1) → ℕ),
      (Pairwise fun j₁ j₂ : Fin (ℓ - 1) ↦ Disjoint (C j₁) (C j₂)) ∧
      (∀ j : Fin (ℓ - 1), (H.induce (C j : Set V)).Connected) ∧
      (∀ i : Fin R, (P i).IsPath) ∧
      (Pairwise fun i₁ i₂ : Fin R ↦ (P i₁).support.Disjoint (P i₂).support) ∧
      (∀ (i : Fin R) (j : Fin (ℓ - 1)), a i j ≤ b i j ∧ b i j ≤ (P i).length) ∧
      (∀ (i : Fin R) (j : Fin (ℓ - 1)) (hj : j.1 + 1 < ℓ - 1), b i j < a i ⟨j.1 + 1, hj⟩) ∧
      (∀ (i : Fin R) (j : Fin (ℓ - 1)) (idx : ℕ), idx ≤ (P i).length →
        ((P i).getVert idx ∈ C j ↔ a i j ≤ idx ∧ idx ≤ b i j)) := by
  classical
  let c : ℝ := α₀ / (2 * (Δ : ℝ))
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hc_pos : 0 < c := div_pos hα₀_pos (by positivity)
  have hc_half : c ≤ 1 / 2 := by
    dsimp only [c]
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc_le1 : c ≤ 1 := hc_half.trans (by norm_num)
  let Mseq : ℕ → ℕ := stitchCount c W
  have hM0_bd : 2 * (Δ : ℝ) * (Mseq 0 : ℝ) ≤ α₀ * W := by
    have hfl : (Mseq 0 : ℝ) ≤ c * W := Nat.floor_le (mul_nonneg hc_pos.le hW_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hfl (show (0 : ℝ) ≤ 2 * (Δ : ℝ) by positivity)
    have heq : 2 * (Δ : ℝ) * (c * W) = α₀ * W := by
      dsimp only [c]; field_simp [hΔpos.ne']
    linarith
  have hMstep_bd : ∀ r : ℕ, 2 * (Δ : ℝ) * (Mseq (r + 1) : ℝ) ≤ α₀ * (Mseq r : ℝ) := by
    intro r
    have hfl : (Mseq (r + 1) : ℝ) ≤ c * (Mseq r : ℝ) :=
      Nat.floor_le (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hfl (show (0 : ℝ) ≤ 2 * (Δ : ℝ) by positivity)
    have heq : 2 * (Δ : ℝ) * (c * (Mseq r : ℝ)) = α₀ * (Mseq r : ℝ) := by
      dsimp only [c]; field_simp [hΔpos.ne']
    linarith
  -- Region `Past k` = all vertices in clusters `Q s` (`s < k`) and `U r` (`r < k`).
  let Past : ℕ → Finset V := fun k ↦
    (Finset.univ.filter fun s : Fin (ℓ + 1) ↦ s.1 < k).biUnion Q ∪
    (Finset.univ.filter fun r : Fin ℓ ↦ r.1 < k).biUnion fun r ↦ (U r).biUnion id
  -- Helper: distinct clusters in `π` are vertex-disjoint.
  have hdisj_Q : Pairwise fun s₁ s₂ : Fin (ℓ + 1) ↦ Disjoint (Q s₁) (Q s₂) :=
    fun s₁ s₂ hne ↦ hπ.2.1 (hQ_memπ s₁) (hQ_memπ s₂) (hQ_inj.ne hne)
  have hdisj_QU_vert : ∀ (s : Fin (ℓ + 1)) (r : Fin ℓ), Disjoint (Q s) ((U r).biUnion id) := by
    intro s r
    rw [Finset.disjoint_biUnion_right]
    intro C hC
    have hne : Q s ≠ C := fun heq ↦ hQU_disj r s (heq ▸ hC)
    exact hπ.2.1 (hQ_memπ s) (hU_sub r hC) hne
  have hdisj_UU_vert : Pairwise fun r₁ r₂ : Fin ℓ ↦
      Disjoint ((U r₁).biUnion id) ((U r₂).biUnion id) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_biUnion_left]
    intro C₁ hC₁
    rw [Finset.disjoint_biUnion_right]
    intro C₂ hC₂
    have hneC : C₁ ≠ C₂ := fun heq ↦ Finset.disjoint_left.mp (hU_disj hne) hC₁ (heq ▸ hC₂)
    exact hπ.2.1 (hU_sub r₁ hC₁) (hU_sub r₂ hC₂) hneC
  have hPast_disj_Q : ∀ (k : ℕ) (s : Fin (ℓ + 1)), k ≤ s.1 → Disjoint (Past k) (Q s) := by
    intro k s hks
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_biUnion_left]
      intro s' hs'
      have hlt : s'.1 < k := (Finset.mem_filter.mp hs').2
      exact hdisj_Q (fun heq ↦ by have := congrArg Fin.val heq; omega)
    · rw [Finset.disjoint_biUnion_left]
      intro r _
      exact (hdisj_QU_vert s r).symm
  have hPast_disj_U : ∀ (k : ℕ) (r : Fin ℓ), k ≤ r.1 → Disjoint (Past k) ((U r).biUnion id) := by
    intro k r hkr
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_biUnion_left]
      intro s' _
      exact hdisj_QU_vert s' r
    · rw [Finset.disjoint_biUnion_left]
      intro r' hr'
      have hlt : r'.1 < k := (Finset.mem_filter.mp hr').2
      exact hdisj_UU_vert (fun heq ↦ by have := congrArg Fin.val heq; omega)
  -- Helper: extract `m ≤ Mseq 0` vertex-disjoint paths for step `r : Fin ℓ`.
  have hstep_paths : ∀ (r : Fin ℓ) (m : ℕ), m ≤ Mseq 0 →
      ∃ (a b : Fin m → V) (P : ∀ i : Fin m, H.Walk (a i) (b i)),
        (∀ i, a i ∈ Q r.castSucc) ∧ (∀ i, b i ∈ Q r.succ) ∧
        (∀ i, (P i).IsPath) ∧
        (∀ i, 0 < (P i).length) ∧
        (∀ i, ∃ w ∉ Q r.castSucc, H.Adj (a i) w) ∧
        (∀ i, ∃ w ∉ Q r.succ, H.Adj (b i) w) ∧
        (∀ i idx, idx < (P i).length →
          (P i).getVert idx ∈ Q r.castSucc ∪ (U r).biUnion id) ∧
        (∀ i idx, 0 < idx → idx ≤ (P i).length →
          (P i).getVert idx ∈ (U r).biUnion id ∪ Q r.succ) ∧
        (Pairwise fun i j : Fin m ↦ (P i).support.Disjoint (P j).support) := by
    intro r m hm
    obtain ⟨hnn, hW_r, hcap_r, hwalk_r⟩ := hF r
    have hM_r : 2 * (Δ : ℝ) * (m : ℝ) ≤ α₀ * W := by
      have hmr : (m : ℝ) ≤ (Mseq 0 : ℝ) := by exact_mod_cast hm
      have := mul_le_mul_of_nonneg_left hmr (show (0 : ℝ) ≤ 2 * (Δ : ℝ) by positivity)
      linarith
    obtain ⟨a, b, P, ha, hb, hP_path, hP_int, hP_disj⟩ :=
      exists_vertexDisjointPaths_of_clusterFlow hπ (hQ_memπ r.castSucc) (hQ_memπ r.succ)
        (hQ_inj.ne (Fin.ne_of_lt Fin.castSucc_lt_succ))
        (hU_sub r) (hQU_disj r r.castSucc) (hQU_disj r r.succ)
        (fun C hC ↦ hwl C (hU_sub r hC)) hα₀_pos hα₀_le hdeg hΔ hnn hW_r hcap_r hwalk_r hM_r
    have hlen_pos : ∀ i, 0 < (P i).length := by
      intro i
      by_contra h0
      have hlen0 : (P i).length = 0 := by omega
      have heq_ab : a i = b i := by
        have h1 : (P i).getVert 0 = a i := Walk.getVert_zero (P i)
        have h2 : (P i).getVert (P i).length = b i := Walk.getVert_length (P i)
        rw [hlen0] at h2; exact h1.symm.trans h2
      exact Finset.disjoint_left.mp (hdisj_Q (Fin.ne_of_lt Fin.castSucc_lt_succ)) (ha i)
        (heq_ab ▸ hb i)
    refine ⟨a, b, P, ha, hb, hP_path, hlen_pos, ?_, ?_, ?_, ?_, hP_disj⟩
    · intro i
      obtain ⟨w, hw_supp, hw_nea, hadj⟩ :=
        exists_adj_ne_start_of_pos_length (P i) (hP_path i) (hlen_pos i)
      refine ⟨w, ?_, hadj⟩
      by_cases hwb : w = b i
      · rw [hwb]
        exact Finset.disjoint_right.mp (hdisj_Q (Fin.ne_of_lt Fin.castSucc_lt_succ)) (hb i)
      · exact Finset.disjoint_right.mp (hdisj_QU_vert r.castSucc r)
          (hP_int i w hw_supp hw_nea hwb)
    · intro i
      obtain ⟨w, hw_supp, hw_neb, hadj⟩ :=
        exists_adj_ne_end_of_pos_length (P i) (hP_path i) (hlen_pos i)
      refine ⟨w, ?_, hadj⟩
      by_cases hwa : w = a i
      · rw [hwa]
        exact Finset.disjoint_left.mp (hdisj_Q (Fin.ne_of_lt Fin.castSucc_lt_succ)) (ha i)
      · exact Finset.disjoint_right.mp (hdisj_QU_vert r.succ r)
          (hP_int i w hw_supp hwa hw_neb)
    · intro i idx hidx
      by_cases h0 : idx = 0
      · subst h0; rw [Walk.getVert_zero]; exact Finset.mem_union_left _ (ha i)
      · have hmem := Walk.getVert_mem_support (P i) idx
        have hne_a : (P i).getVert idx ≠ a i := fun heq ↦ h0 <|
          getVert_inj_of_isPath (hP_path i) hidx.le (Nat.zero_le _)
            (heq.trans (Walk.getVert_zero (P i)).symm)
        have hne_b : (P i).getVert idx ≠ b i := fun heq ↦ by
          have := getVert_inj_of_isPath (hP_path i) hidx.le le_rfl
            (heq.trans (Walk.getVert_length (P i)).symm)
          omega
        exact Finset.mem_union_right _ (hP_int i _ hmem hne_a hne_b)
    · intro i idx hpos hle
      by_cases hL : idx = (P i).length
      · subst hL; rw [Walk.getVert_length]; exact Finset.mem_union_right _ (hb i)
      · have hmem := Walk.getVert_mem_support (P i) idx
        have hne_a : (P i).getVert idx ≠ a i := fun heq ↦ by
          have := getVert_inj_of_isPath (hP_path i) hle (Nat.zero_le _)
            (heq.trans (Walk.getVert_zero (P i)).symm)
          omega
        have hne_b : (P i).getVert idx ≠ b i := fun heq ↦ hL <|
          getVert_inj_of_isPath (hP_path i) hle le_rfl
            (heq.trans (Walk.getVert_length (P i)).symm)
        exact Finset.mem_union_left _ (hP_int i _ hmem hne_a hne_b)
  -- Inductive stitching invariant for `k` (`1 ≤ k ≤ ℓ`): `Mseq (k - 1)` paths ending in `Q k`.
  have hstitch : ∀ (k : ℕ) (_hk1 : 1 ≤ k) (hkℓ : k ≤ ℓ),
      ∃ (s t : Fin (Mseq (k - 1)) → V) (P : ∀ i, H.Walk (s i) (t i))
        (a b : Fin (Mseq (k - 1)) → Fin (k - 1) → ℕ),
        (∀ i, (P i).IsPath) ∧
        (Pairwise fun i₁ i₂ ↦ (P i₁).support.Disjoint (P i₂).support) ∧
        (∀ i, t i ∈ Q ⟨k, by omega⟩) ∧
        (∀ i, ∃ w ∉ Q ⟨k, by omega⟩, H.Adj (t i) w) ∧
        (∀ i idx, idx < (P i).length → (P i).getVert idx ∈ Past k) ∧
        (∀ i (j : Fin (k - 1)), a i j ≤ b i j ∧ b i j < (P i).length) ∧
        (∀ i (j : Fin (k - 1)) (hj : j.1 + 1 < k - 1), b i j < a i ⟨j.1 + 1, hj⟩) ∧
        (∀ i (j : Fin (k - 1)) idx, idx ≤ (P i).length →
          ((P i).getVert idx ∈ Q ⟨j.1 + 1, by omega⟩ ↔ a i j ≤ idx ∧ idx ≤ b i j)) := by
    intro k hk1 hkℓ
    induction k with
    | zero => omega
    | succ k' ih =>
        by_cases hk0 : k' = 0
        · subst hk0
          obtain ⟨a0, b0, P0, -, hb0, hP0_path, -, -, hb0_bdy, hP0_pre, -, hP0_disj⟩ :=
            hstep_paths ⟨0, by omega⟩ (Mseq 0) le_rfl
          refine ⟨a0, b0, P0, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j,
            hP0_path, hP0_disj, hb0, hb0_bdy, ?_,
            fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
          intro i idx hidx
          rcases Finset.mem_union.mp (hP0_pre i idx hidx) with hQ0 | hU0
          · exact Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩, hQ0⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩, hU0⟩)
        · have hk'_pos : 1 ≤ k' := by omega
          obtain ⟨s_p, t_p, P_p, a_p, b_p, hPp_path, hPp_disj, htp_Q, htp_bdy,
            hPp_past, hab_p, hord_p, hmem_p⟩ := ih hk'_pos (by omega)
          let M_prev : ℕ := Mseq (k' - 1)
          let M_next : ℕ := Mseq k'
          have hMprev_le0 : M_prev ≤ Mseq 0 := stitchCount_le_zero hc_le1 (k' - 1)
          obtain ⟨a_r, b_r, R_s, har_Q, hbr_Q, hRs_path, hRs_pos, har_bdy, hbr_bdy,
            hRs_pre, hRs_post, hRs_disj⟩ :=
            hstep_paths ⟨k', by omega⟩ M_prev hMprev_le0
          -- Endpoints `A_k = image t_p ⊆ Q k'` and `B_k = image a_r ⊆ Q k'`, both of size `M_prev`.
          have htp_inj : Function.Injective t_p := fun i₁ i₂ heq ↦ by
            by_contra hne
            exact List.disjoint_left.mp (hPp_disj hne)
              (P_p i₁).end_mem_support (by rw [heq]; exact (P_p i₂).end_mem_support)
          have har_inj : Function.Injective a_r := fun i₁ i₂ heq ↦ by
            by_contra hne
            exact List.disjoint_left.mp (hRs_disj hne)
              (R_s i₁).start_mem_support (by rw [heq]; exact (R_s i₂).start_mem_support)
          let Qk : Finset V := Q ⟨k', by omega⟩
          let Ak : Finset V := Finset.univ.image t_p
          let Bk : Finset V := Finset.univ.image a_r
          have hAk_sub : Ak ⊆ Qk := fun v hv ↦ by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; exact htp_Q i
          have hBk_sub : Bk ⊆ Qk := fun v hv ↦ by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; exact har_Q i
          have hAk_card : M_prev ≤ #Ak := by
            rw [Finset.card_image_of_injective _ htp_inj, Finset.card_fin]
          have hBk_card : M_prev ≤ #Bk := by
            rw [Finset.card_image_of_injective _ har_inj, Finset.card_fin]
          have hAk_bdy : ∀ v ∈ Ak, ∃ w ∉ Qk, H.Adj v w := fun v hv ↦ by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; exact htp_bdy i
          have hBk_bdy : ∀ v ∈ Bk, ∃ w ∉ Qk, H.Adj v w := fun v hv ↦ by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; exact har_bdy i
          have hMnext_bd : 2 * (Δ : ℝ) * (M_next : ℝ) ≤ α₀ * (M_prev : ℝ) := by
            have hk_eq : k' = (k' - 1) + 1 := by omega
            dsimp only [M_next, M_prev]
            conv_lhs => rw [hk_eq]
            exact hMstep_bd (k' - 1)
          obtain ⟨x_z, y_z, Z, hx_Ak, hy_Bk, hZ_path, hZ_inQ, hZ_disj⟩ :=
            exists_internalPaths_of_isEdgeWellLinked (hwl Qk (hQ_memπ ⟨k', by omega⟩))
              hα₀_pos hα₀_le hdeg hΔ hAk_sub hBk_sub hAk_bdy hBk_bdy hAk_card hBk_card hMnext_bd
          -- Match each `Z q` to its unique incoming `P_p (idxP q)` and outgoing `R_s (idxR q)`.
          have hexP : ∀ q : Fin M_next, ∃ i : Fin M_prev, t_p i = x_z q := fun q ↦ by
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hx_Ak q); exact ⟨i, hi⟩
          have hexR : ∀ q : Fin M_next, ∃ p : Fin M_prev, a_r p = y_z q := fun q ↦ by
            obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (hy_Bk q); exact ⟨p, hp⟩
          choose idxP hidxP using hexP
          choose idxR hidxR using hexR
          have hidxP_inj : Function.Injective idxP := fun q₁ q₂ heq ↦ by
            by_contra hne
            have hxeq : x_z q₁ = x_z q₂ :=
              (hidxP q₁).symm.trans ((congrArg t_p heq).trans (hidxP q₂))
            exact List.disjoint_left.mp (hZ_disj hne)
              (Z q₁).start_mem_support (by rw [hxeq]; exact (Z q₂).start_mem_support)
          have hidxR_inj : Function.Injective idxR := fun q₁ q₂ heq ↦ by
            by_contra hne
            have hyeq : y_z q₁ = y_z q₂ :=
              (hidxR q₁).symm.trans ((congrArg a_r heq).trans (hidxR q₂))
            exact List.disjoint_left.mp (hZ_disj hne)
              (Z q₁).end_mem_support (by rw [hyeq]; exact (Z q₂).end_mem_support)
          -- Pairwise disjointness among `Past k'`, `Qk`, and `Future`.
          let Future : Finset V := (U ⟨k', by omega⟩).biUnion id ∪ Q ⟨k' + 1, by omega⟩
          have hPast_Q_disj : Disjoint (Past k') Qk := hPast_disj_Q k' ⟨k', by omega⟩ le_rfl
          have hPast_Fut_disj : Disjoint (Past k') Future :=
            Finset.disjoint_union_right.mpr
              ⟨hPast_disj_U k' ⟨k', by omega⟩ le_rfl,
                hPast_disj_Q k' ⟨k' + 1, by omega⟩ (Nat.le_succ k')⟩
          have hQ_Fut_disj : Disjoint Qk Future :=
            Finset.disjoint_union_right.mpr
              ⟨hdisj_QU_vert ⟨k', by omega⟩ ⟨k', by omega⟩,
                hdisj_Q (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)⟩
          -- Define the stitched walks `P_n q = P_p(idxP q) ++ Z q ++ R_s(idxR q)`.
          let P1 : ∀ q : Fin M_next, H.Walk (s_p (idxP q)) (x_z q) :=
            fun q ↦ (P_p (idxP q)).copy rfl (hidxP q)
          let R1 : ∀ q : Fin M_next, H.Walk (y_z q) (b_r (idxR q)) :=
            fun q ↦ (R_s (idxR q)).copy (hidxR q) rfl
          let P_n : ∀ q : Fin M_next, H.Walk (s_p (idxP q)) (b_r (idxR q)) :=
            fun q ↦ ((P1 q).append (Z q)).append (R1 q)
          have hP1_len : ∀ q, (P1 q).length = (P_p (idxP q)).length := fun q ↦ by
            simp [P1]
          have hR1_len : ∀ q, (R1 q).length = (R_s (idxR q)).length := fun q ↦ by
            simp [R1]
          have hPn_len : ∀ q, (P_n q).length =
              (P_p (idxP q)).length + (Z q).length + (R_s (idxR q)).length := fun q ↦ by
            simp only [P_n, Walk.length_append, hP1_len, hR1_len]
          have hP1_getVert : ∀ q idx, (P1 q).getVert idx = (P_p (idxP q)).getVert idx :=
            fun q idx ↦ by simp [P1]
          have hR1_getVert : ∀ q idx, (R1 q).getVert idx = (R_s (idxR q)).getVert idx :=
            fun q idx ↦ by simp [R1]
          have hP1_past : ∀ q v, v ∈ (P1 q).support → v ≠ x_z q → v ∈ Past k' := by
            intro q v hv hne
            rw [show (P1 q).support = (P_p (idxP q)).support by simp [P1]] at hv
            obtain ⟨idx, hget, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
            have hidx_lt : idx < (P_p (idxP q)).length := by
              by_contra hge
              have heq : idx = (P_p (idxP q)).length := by omega
              subst heq
              rw [Walk.getVert_length, hidxP q] at hget
              exact hne hget.symm
            exact hget ▸ hPp_past (idxP q) idx hidx_lt
          have hR1_fut : ∀ q v, v ∈ (R1 q).support → v ≠ y_z q → v ∈ Future := by
            intro q v hv hne
            rw [show (R1 q).support = (R_s (idxR q)).support by simp [R1]] at hv
            obtain ⟨idx, hget, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
            have hidx_pos : 0 < idx := by
              by_contra h0
              have heq : idx = 0 := by omega
              subst heq
              rw [Walk.getVert_zero, hidxR q] at hget
              exact hne hget.symm
            exact hget ▸ hRs_post (idxR q) idx hidx_pos hidx_le
          have hPn_path : ∀ q, (P_n q).IsPath := by
            intro q
            have hP1_path : (P1 q).IsPath := by
              rw [Walk.isPath_def]; simp [P1, (hPp_path (idxP q)).support_nodup]
            have hR1_path : (R1 q).IsPath := by
              rw [Walk.isPath_def]; simp [R1, (hRs_path (idxR q)).support_nodup]
            have hPZ : ((P1 q).append (Z q)).IsPath := by
              refine isPath_append_of_inter_eq_end hP1_path (hZ_path q) fun v hv1 hv2 ↦ ?_
              by_contra hne
              exact Finset.disjoint_left.mp hPast_Q_disj (hP1_past q v hv1 hne) (hZ_inQ q v hv2)
            refine isPath_append_of_inter_eq_end hPZ hR1_path fun v hv1 hv2 ↦ ?_
            by_contra hne
            have hvF : v ∈ Future := hR1_fut q v hv2 hne
            rcases (Walk.mem_support_append_iff (P1 q) (Z q)).mp hv1 with hvP1 | hvZ
            · by_cases hvx : v = x_z q
              · exact Finset.disjoint_left.mp hQ_Fut_disj (hvx ▸ hAk_sub (hx_Ak q)) hvF
              · exact Finset.disjoint_left.mp hPast_Fut_disj (hP1_past q v hvP1 hvx) hvF
            · exact Finset.disjoint_left.mp hQ_Fut_disj (hZ_inQ q v hvZ) hvF
          have hPn_disj : Pairwise fun q₁ q₂ : Fin M_next ↦
              (P_n q₁).support.Disjoint (P_n q₂).support := by
            intro q₁ q₂ hne
            refine List.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
            have hclass : ∀ q, v ∈ (P_n q).support →
                (v ∈ (P1 q).support ∧ v ∈ Past k') ∨
                (v ∈ (Z q).support ∧ v ∈ Qk) ∨
                (v ∈ (R1 q).support ∧ v ∈ Future) := by
              intro q hv
              rcases (Walk.mem_support_append_iff _ _).mp hv with hvPZ | hvR
              · rcases (Walk.mem_support_append_iff _ _).mp hvPZ with hvP | hvZ
                · by_cases hvx : v = x_z q
                  · exact Or.inr (Or.inl ⟨hvx ▸ (Z q).start_mem_support,
                      hZ_inQ q v (hvx ▸ (Z q).start_mem_support)⟩)
                  · exact Or.inl ⟨hvP, hP1_past q v hvP hvx⟩
                · exact Or.inr (Or.inl ⟨hvZ, hZ_inQ q v hvZ⟩)
              · by_cases hvy : v = y_z q
                · exact Or.inr (Or.inl ⟨hvy ▸ (Z q).end_mem_support,
                    hZ_inQ q v (hvy ▸ (Z q).end_mem_support)⟩)
                · exact Or.inr (Or.inr ⟨hvR, hR1_fut q v hvR hvy⟩)
            rcases hclass q₁ hv1 with ⟨hP1v, hPast1⟩ | ⟨hZ1v, hQ1v⟩ | ⟨hR1v, hFut1⟩ <;>
              rcases hclass q₂ hv2 with ⟨hP2v, hPast2⟩ | ⟨hZ2v, hQ2v⟩ | ⟨hR2v, hFut2⟩
            · rw [show (P1 q₁).support = (P_p (idxP q₁)).support by simp [P1]] at hP1v
              rw [show (P1 q₂).support = (P_p (idxP q₂)).support by simp [P1]] at hP2v
              exact List.disjoint_left.mp (hPp_disj (hidxP_inj.ne hne)) hP1v hP2v
            · exact Finset.disjoint_left.mp hPast_Q_disj hPast1 hQ2v
            · exact Finset.disjoint_left.mp hPast_Fut_disj hPast1 hFut2
            · exact Finset.disjoint_left.mp hPast_Q_disj hPast2 hQ1v
            · exact List.disjoint_left.mp (hZ_disj hne) hZ1v hZ2v
            · exact Finset.disjoint_left.mp hQ_Fut_disj hQ1v hFut2
            · exact Finset.disjoint_left.mp hPast_Fut_disj hPast2 hFut1
            · exact Finset.disjoint_left.mp hQ_Fut_disj hQ2v hFut1
            · rw [show (R1 q₁).support = (R_s (idxR q₁)).support by simp [R1]] at hR1v
              rw [show (R1 q₂).support = (R_s (idxR q₂)).support by simp [R1]] at hR2v
              exact List.disjoint_left.mp (hRs_disj (hidxR_inj.ne hne)) hR1v hR2v
          -- Explicit `getVert` piecewise evaluation for `P_n q`.
          have hPn_getVert : ∀ (q : Fin M_next) (idx : ℕ),
              (P_n q).getVert idx =
                if idx < (P_p (idxP q)).length then (P_p (idxP q)).getVert idx
                else if idx ≤ (P_p (idxP q)).length + (Z q).length then
                  (Z q).getVert (idx - (P_p (idxP q)).length)
                else (R_s (idxR q)).getVert (idx - ((P_p (idxP q)).length + (Z q).length)) := by
            intro q idx
            dsimp only [P_n]
            rw [Walk.getVert_append', Walk.length_append, hP1_len, hR1_getVert]
            by_cases h1 : idx < (P_p (idxP q)).length
            · have h2 : idx ≤ (P_p (idxP q)).length + (Z q).length := by omega
              simp only [h1, h2, ↓reduceIte]
              rw [Walk.getVert_append, hP1_len]
              simp only [h1, ↓reduceIte, hP1_getVert]
            · by_cases h2 : idx ≤ (P_p (idxP q)).length + (Z q).length
              · simp only [h1, h2, ↓reduceIte]
                rw [Walk.getVert_append, hP1_len]
                simp only [h1, ↓reduceIte]
              · simp only [h1, h2, ↓reduceIte]
          -- Define the updated index intervals `a_n, b_n : Fin M_next → Fin k' → ℕ`.
          let a_n : Fin M_next → Fin k' → ℕ := fun q j ↦
            if hj : j.1 < k' - 1 then a_p (idxP q) ⟨j.1, hj⟩ else (P_p (idxP q)).length
          let b_n : Fin M_next → Fin k' → ℕ := fun q j ↦
            if hj : j.1 < k' - 1 then b_p (idxP q) ⟨j.1, hj⟩
            else (P_p (idxP q)).length + (Z q).length
          have hPast_succ : ∀ v, v ∈ Past k' ∨ v ∈ Qk ∨ v ∈ (U ⟨k', by omega⟩).biUnion id →
              v ∈ Past (k' + 1) := by
            intro v hv
            rcases hv with hP | hQ | hU'
            · rcases Finset.mem_union.mp hP with hPQ | hPU
              · obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hPQ
                exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := (Finset.mem_filter.mp hs).2; omega⟩, hvs⟩)
              · obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp hPU
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := (Finset.mem_filter.mp hr).2; omega⟩, hvr⟩)
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨k', by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k'⟩, hQ⟩)
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨k', by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k'⟩, hU'⟩)
          refine ⟨fun q ↦ s_p (idxP q), fun q ↦ b_r (idxR q), P_n, a_n, b_n,
            hPn_path, hPn_disj, fun q ↦ hbr_Q (idxR q), fun q ↦ hbr_bdy (idxR q),
            ?_, ?_, ?_, ?_⟩
          · -- `idx < (P_n q).length → (P_n q).getVert idx ∈ Past (k' + 1)`.
            intro q idx hidx
            rw [hPn_len] at hidx
            rw [hPn_getVert]
            split_ifs with h1 h2
            · exact hPast_succ _ (Or.inl (hPp_past (idxP q) idx h1))
            · exact hPast_succ _ (Or.inr (Or.inl
                (hZ_inQ q _ (Walk.getVert_mem_support (Z q) _))))
            · have hsub_lt : idx - ((P_p (idxP q)).length + (Z q).length) < (R_s (idxR q)).length :=
                by omega
              rcases Finset.mem_union.mp (hRs_pre (idxR q) _ hsub_lt) with hQk_m | hUk_m
              · exact hPast_succ _ (Or.inr (Or.inl hQk_m))
              · exact hPast_succ _ (Or.inr (Or.inr hUk_m))
          · -- `a_n q j ≤ b_n q j ∧ b_n q j < (P_n q).length`.
            intro q j
            have hRpos := hRs_pos (idxR q)
            rw [hPn_len]
            dsimp only [a_n, b_n]
            split_ifs with hj
            · obtain ⟨h1, h2⟩ := hab_p (idxP q) ⟨j.1, hj⟩
              exact ⟨h1, by omega⟩
            · exact ⟨Nat.le_add_right _ _, by omega⟩
          · -- `b_n q j < a_n q ⟨j + 1, hj⟩`.
            intro q j hj
            dsimp only [a_n, b_n]
            by_cases h1 : j.1 + 1 < k' - 1
            · have h0 : j.1 < k' - 1 := by omega
              simp only [h0, h1, ↓reduceDIte]
              exact hord_p (idxP q) ⟨j.1, h0⟩ h1
            · have h0 : j.1 < k' - 1 := by omega
              simp only [h0, h1, ↓reduceDIte]
              exact (hab_p (idxP q) ⟨j.1, h0⟩).2
          · -- Exact membership `(P_n q).getVert idx ∈ Q (j + 1) ↔ a_n q j ≤ idx ≤ b_n q j`.
            intro q j idx hidx
            rw [hPn_len] at hidx
            rw [hPn_getVert]
            dsimp only [a_n, b_n]
            by_cases hj : j.1 < k' - 1
            · -- Old cluster `Q (j + 1) ⊆ Past k'`.
              simp only [hj, ↓reduceDIte]
              have hQj_past : Q ⟨j.1 + 1, by omega⟩ ⊆ Past k' := fun v hv ↦
                Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨j.1 + 1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, hv⟩)
              have hbp_lt : b_p (idxP q) ⟨j.1, hj⟩ < (P_p (idxP q)).length :=
                (hab_p (idxP q) ⟨j.1, hj⟩).2
              split_ifs with h1 h2
              · exact hmem_p (idxP q) ⟨j.1, hj⟩ idx (by omega)
              · constructor
                · intro hmem
                  exact (Finset.disjoint_left.mp hPast_Q_disj (hQj_past hmem)
                    (hZ_inQ q _ (Walk.getVert_mem_support (Z q) _))).elim
                · intro h; omega
              · constructor
                · intro hmem
                  have hpos : 0 < idx - ((P_p (idxP q)).length + (Z q).length) := by omega
                  have hleR : idx - ((P_p (idxP q)).length + (Z q).length) ≤
                      (R_s (idxR q)).length := by omega
                  exact (Finset.disjoint_left.mp hPast_Fut_disj (hQj_past hmem)
                    (hRs_post (idxR q) _ hpos hleR)).elim
                · intro h; omega
            · -- Newly stitched cluster `Q (j + 1) = Q k' = Qk`.
              simp only [hj, ↓reduceDIte]
              have hQeq : Q ⟨j.1 + 1, by omega⟩ = Qk := by
                congr 1; apply Fin.ext; dsimp only; omega
              rw [hQeq]
              split_ifs with h1 h2
              · constructor
                · intro hmem
                  exact (Finset.disjoint_left.mp hPast_Q_disj (hPp_past (idxP q) idx h1) hmem).elim
                · intro h; omega
              · constructor
                · intro _; omega
                · intro _
                  exact hZ_inQ q _ (Walk.getVert_mem_support (Z q) _)
              · constructor
                · intro hmem
                  have hpos : 0 < idx - ((P_p (idxP q)).length + (Z q).length) := by omega
                  have hleR : idx - ((P_p (idxP q)).length + (Z q).length) ≤
                      (R_s (idxR q)).length := by omega
                  exact (Finset.disjoint_left.mp hQ_Fut_disj hmem
                    (hRs_post (idxR q) _ hpos hleR)).elim
                · intro h; omega
  -- Specialize `hstitch` at `k = ℓ` and restrict from `Mseq (ℓ - 1)` paths to `R` paths.
  obtain ⟨s_f, t_f, P_f, a_f, b_f, hPf_path, hPf_disj, -, -, -, hab_f, hord_f, hmem_f⟩ :=
    hstitch ℓ (by omega) le_rfl
  have hR_le : R ≤ Mseq (ℓ - 1) := by
    have hge := stitchCount_ge (W := W) hc_pos hc_half (ℓ - 1)
    have hexp : ℓ - 1 + 1 = ℓ := by omega
    rw [hexp] at hge
    have hRr : (R : ℝ) ≤ (Mseq (ℓ - 1) : ℝ) := by
      dsimp only [Mseq, c] at hge ⊢
      linarith
    exact_mod_cast hRr
  let liftI : Fin R → Fin (Mseq (ℓ - 1)) := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hR_le⟩
  have hliftI_inj : Function.Injective liftI := fun i₁ i₂ h ↦
    Fin.ext (congrArg (fun x : Fin (Mseq (ℓ - 1)) ↦ x.1) h)
  let C : Fin (ℓ - 1) → Finset V := fun j ↦ Q ⟨j.1 + 1, by omega⟩
  refine ⟨C, fun i ↦ s_f (liftI i), fun i ↦ t_f (liftI i), fun i ↦ P_f (liftI i),
    fun i j ↦ a_f (liftI i) j, fun i j ↦ b_f (liftI i) j, ?_, ?_,
    fun i ↦ hPf_path (liftI i), fun i₁ i₂ hne ↦ hPf_disj (hliftI_inj.ne hne),
    fun i j ↦ ⟨(hab_f (liftI i) j).1, (hab_f (liftI i) j).2.le⟩,
    fun i j hj ↦ hord_f (liftI i) j hj,
    fun i j idx hidx ↦ hmem_f (liftI i) j idx hidx⟩
  · intro j₁ j₂ hne
    exact hdisj_Q (fun heq ↦ hne (Fin.ext (by
      have := congrArg Fin.val heq; dsimp only at this; omega)))
  · intro j
    have hCj_π : C j ∈ π := hQ_memπ ⟨j.1 + 1, by omega⟩
    have hCj_ne : (C j).Nonempty := hπ.1 (C j) hCj_π
    have hCj_proper : C j ≠ Finset.univ := by
      intro huniv
      obtain ⟨v0, hv0⟩ := hπ.1 (Q ⟨0, by omega⟩) (hQ_memπ ⟨0, by omega⟩)
      have hdisj0 := hdisj_Q (show (⟨0, by omega⟩ : Fin (ℓ + 1)) ≠ ⟨j.1 + 1, by omega⟩ from
        fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
      have hv0C : v0 ∈ C j := by rw [huniv]; exact Finset.mem_univ v0
      exact Finset.disjoint_left.mp hdisj0 hv0 hv0C
    exact connected_induce_of_isEdgeWellLinked hconn hα₀_pos hCj_ne hCj_proper (hwl (C j) hCj_π)

end InductiveStitching

end GridStitch

end Papers.arxiv_2407_07051.ExcludedGrid
