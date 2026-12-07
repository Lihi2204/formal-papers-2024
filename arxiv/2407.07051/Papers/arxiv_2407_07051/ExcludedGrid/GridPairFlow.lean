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

public import Papers.arxiv_2407_07051.ExcludedGrid.GridSuper

/-!
# Excluded Grid Theorem Helper: `GridPairFlow`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridPairFlow

variable {V : Type*}

/-! ### Case 1 and Case 2 bridge flows between disjoint super-clusters -/

section BridgeFlows

variable [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {π : Finset (Finset V)} {w : ℕ}

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- **Case 1 Bridge Flow**: direct edge-by-edge pairing of `sc₁.phi y₁` and `sc₂.phi y₂`
across every cluster pair `(y₁, y₂) ∈ sc₁.dom ×ˢ sc₂.dom` with `0 < #(edgeBetween H y₁ y₂)`. -/
@[expose] noncomputable def bridgeFlowCase1
    (sc₁ sc₂ : SuperCluster H π w) : ClusterFlow (Finset V) :=
  flowSum ((sc₁.dom ×ˢ sc₂.dom).filter fun p ↦ 0 < #(edgeBetween H p.1 p.2)) fun p ↦
    let e₁₂ : ℝ := (#(edgeBetween H p.1 p.2) : ℝ)
    flowPair e₁₂
      (flowScale (e₁₂ / (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1))
      (flowScale (e₁₂ / (sc₂.inCap p.2 : ℝ)) (sc₂.phi p.2))

theorem bridgeFlowCase1_props (hpart : IsClusterPartition π)
    (sc₁ sc₂ : SuperCluster H π w) (hdisj : Disjoint sc₁.dom sc₂.dom) :
    let F := bridgeFlowCase1 sc₁ sc₂
    IsNonnegFlow F ∧
    flowValue F = (wtBetween H sc₁.dom sc₂.dom : ℝ) ∧
    RespectsCap (clusterCap H) F ∧
    (∀ u ∈ sc₁.tree.verts, flowStartLoad F u =
      ∑ y₁ ∈ sc₁.dom, ((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
        flowStartLoad (sc₁.phi y₁) u) ∧
    (∀ pw ∈ F,
      (∃ u ∈ sc₁.tree.verts, pw.1.head? = some u) ∧
      (∃ v ∈ sc₂.tree.verts, pw.1.getLast? = some v) ∧
      pw.1.Nodup ∧
      (∀ c ∈ pw.1, pw.1.head? = some c ∨ pw.1.getLast? = some c ∨
        (c ∈ sc₁.dom \ sc₁.tree.verts ∧ BuildTree.IsSubtree (sc₁.owner c) sc₁.tree ∧
          ∃ u ∈ (sc₁.owner c).verts, pw.1.head? = some u) ∨
        (c ∈ sc₂.dom \ sc₂.tree.verts ∧ BuildTree.IsSubtree (sc₂.owner c) sc₂.tree ∧
          ∃ v ∈ (sc₂.owner c).verts, pw.1.getLast? = some v)) ∧
      (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty)) ∧
    (∀ k : ℕ, (3 : ℝ) ^ k * flowValue (F.filter fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1))
      ≤ (∑ u ∈ sc₁.tree.verts, (degM H u : ℝ)) + (∑ v ∈ sc₂.tree.verts, (degM H v : ℝ))) := by
  intro F
  let P_act := (sc₁.dom ×ˢ sc₂.dom).filter fun p ↦ 0 < #(edgeBetween H p.1 p.2)
  have hP_pos (p : Finset V × Finset V) (hp : p ∈ P_act) :
      p.1 ∈ sc₁.dom ∧ p.2 ∈ sc₂.dom ∧ (0 : ℝ) < (#(edgeBetween H p.1 p.2) : ℝ) := by
    rcases Finset.mem_filter.mp hp with ⟨hprod, hpos⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    exact ⟨h1, h2, by exact_mod_cast hpos⟩
  have hval_sc1 (p : Finset V × Finset V) (hp : p ∈ P_act) :
      flowValue (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ))
        (sc₁.phi p.1)) = (#(edgeBetween H p.1 p.2) : ℝ) := by
    obtain ⟨h1, -, -⟩ := hP_pos p hp
    have hc : (sc₁.inCap p.1 : ℝ) ≠ 0 := by exact_mod_cast (sc₁.inCap_pos p.1 h1).ne'
    rw [flowValue_scale, sc₁.phi_val p.1 h1]
    field_simp [hc]
  have hval_sc2 (p : Finset V × Finset V) (hp : p ∈ P_act) :
      flowValue (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
        (sc₂.phi p.2)) = (#(edgeBetween H p.1 p.2) : ℝ) := by
    obtain ⟨-, h2, -⟩ := hP_pos p hp
    have hc : (sc₂.inCap p.2 : ℝ) ≠ 0 := by exact_mod_cast (sc₂.inCap_pos p.2 h2).ne'
    rw [flowValue_scale, sc₂.phi_val p.2 h2]
    field_simp [hc]
  have hnn : IsNonnegFlow F := by
    refine isNonnegFlow_flowSum fun p hp ↦ ?_
    obtain ⟨h1, h2, hpos⟩ := hP_pos p hp
    exact isNonnegFlow_flowPair hpos
      (isNonnegFlow_scale (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sc₁.phi_nn p.1 h1))
      (isNonnegFlow_scale (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sc₂.phi_nn p.2 h2))
  have hval : flowValue F = (wtBetween H sc₁.dom sc₂.dom : ℝ) := by
    dsimp only [F, bridgeFlowCase1]
    rw [flowValue_flowSum]
    have hterm : ∀ p ∈ P_act,
        flowValue (flowPair (#(edgeBetween H p.1 p.2) : ℝ)
          (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1))
          (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) (sc₂.phi p.2))) =
        (#(edgeBetween H p.1 p.2) : ℝ) := by
      intro p hp
      obtain ⟨-, -, hpos⟩ := hP_pos p hp
      rw [flowValue_flowPair, hval_sc1 p hp, hval_sc2 p hp]
      field_simp [hpos.ne']
    rw [Finset.sum_congr rfl hterm]
    have hsub : ∑ p ∈ P_act, (#(edgeBetween H p.1 p.2) : ℝ) =
        ∑ p ∈ sc₁.dom ×ˢ sc₂.dom, (#(edgeBetween H p.1 p.2) : ℝ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have h0 : #(edgeBetween H p.1 p.2) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero hne⟩)
      simp [h0]
    rw [hsub, Finset.sum_product, wtBetween_eq_sum H hpart sc₁.dom_sub sc₂.dom_sub hdisj]
    push_cast; rfl
  have hcap : RespectsCap (clusterCap H) F := by
    intro e
    dsimp only [F, bridgeFlowCase1]
    rw [flowEdgeLoad_flowSum]
    have hterm : ∀ p ∈ P_act,
        flowEdgeLoad (flowPair (#(edgeBetween H p.1 p.2) : ℝ)
          (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1))
          (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) (sc₂.phi p.2))) e =
        ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) * flowEdgeLoad (sc₁.phi p.1) e +
        ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) * flowEdgeLoad (sc₂.phi p.2) e +
        (if s(p.1, p.2) = e then (#(edgeBetween H p.1 p.2) : ℝ) else 0) := by
      intro p hp
      obtain ⟨h1, h2, hpos⟩ := hP_pos p hp
      have hl1 : ∀ q ∈ flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ))
          (sc₁.phi p.1), q.1.getLast? = some p.1 := by
        intro q hq
        rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩
        exact (sc₁.phi_walk p.1 h1 r hr).2.1
      have hl2 : ∀ q ∈ flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
          (sc₂.phi p.2), q.1.getLast? = some p.2 := by
        intro q hq
        rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩
        exact (sc₂.phi_walk p.2 h2 r hr).2.1
      rw [flowEdgeLoad_flowPair hl1 hl2, flowEdgeLoad_scale, flowEdgeLoad_scale,
        hval_sc1 p hp, hval_sc2 p hp]
      split_ifs
      · field_simp [hpos.ne']
      · field_simp [hpos.ne']; ring
    rw [Finset.sum_congr rfl hterm]
    have hfull :
        ∑ p ∈ P_act,
            (((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
                flowEdgeLoad (sc₁.phi p.1) e +
              ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
                flowEdgeLoad (sc₂.phi p.2) e +
              (if s(p.1, p.2) = e then (#(edgeBetween H p.1 p.2) : ℝ) else 0)) =
          ∑ p ∈ sc₁.dom ×ˢ sc₂.dom,
            (((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
                flowEdgeLoad (sc₁.phi p.1) e +
              ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
                flowEdgeLoad (sc₂.phi p.2) e +
              (if s(p.1, p.2) = e then (#(edgeBetween H p.1 p.2) : ℝ) else 0)) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have h0 : #(edgeBetween H p.1 p.2) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero hne⟩)
      simp [h0]
    rw [hfull, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum1 :
        ∑ p ∈ sc₁.dom ×ˢ sc₂.dom,
            ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
              flowEdgeLoad (sc₁.phi p.1) e =
          ∑ y₁ ∈ sc₁.dom,
            ((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowEdgeLoad (sc₁.phi y₁) e := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, ← sum_div_eq, ← Nat.cast_sum,
        wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) sc₂.dom_sub
          (Finset.disjoint_left.mp hdisj hy₁)]
    have hsum2 :
        ∑ p ∈ sc₁.dom ×ˢ sc₂.dom,
            ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
              flowEdgeLoad (sc₂.phi p.2) e =
          ∑ y₂ ∈ sc₂.dom,
            ((wtBetween H {y₂} sc₁.dom : ℝ) / (sc₂.inCap y₂ : ℝ)) *
              flowEdgeLoad (sc₂.phi y₂) e := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y₂ hy₂ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, ← sum_div_eq]
      have hcomm :
          (∑ y₁ ∈ sc₁.dom, (#(edgeBetween H y₁ y₂) : ℝ)) = (wtBetween H {y₂} sc₁.dom : ℝ) := by
        rw [wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) sc₁.dom_sub
          (Finset.disjoint_right.mp hdisj hy₂), Nat.cast_sum]
        exact Finset.sum_congr rfl fun y₁ _ ↦ by rw [edgeBetween_comm]
      rw [hcomm]
    rw [hsum1, hsum2]
    by_cases h1 : ∃ a ∈ sc₁.dom, ∃ b ∈ sc₁.dom, s(a, b) = e
    · obtain ⟨a, ha1, b, hb1, rfl⟩ := h1
      have hz2 :
          ∑ y₂ ∈ sc₂.dom, ((wtBetween H {y₂} sc₁.dom : ℝ) / (sc₂.inCap y₂ : ℝ)) *
            flowEdgeLoad (sc₂.phi y₂) s(a, b) = 0 :=
        Finset.sum_eq_zero fun y₂ hy₂ ↦ by
          rw [sc₂.phi_edgeLoad_zero_of_not_inside hy₂ fun c hc d hd heq ↦ by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · exact Finset.disjoint_left.mp hdisj ha1 hc
            · exact Finset.disjoint_left.mp hdisj ha1 hd, mul_zero]
      have hz3 :
          (∑ p ∈ sc₁.dom ×ˢ sc₂.dom,
            if s(p.1, p.2) = s(a, b) then (#(edgeBetween H p.1 p.2) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, h⟩ | ⟨-, h⟩
          · exact Finset.disjoint_left.mp hdisj hb1 (h ▸ hp2)
          · exact Finset.disjoint_left.mp hdisj ha1 (h ▸ hp2)
      rw [hz2, hz3, add_zero, add_zero]
      refine (Finset.sum_le_sum fun y₁ hy₁ ↦ ?_).trans (sc₁.cap_bound s(a, b))
      refine mul_le_mul_of_nonneg_right ?_ (flowEdgeLoad_nonneg (sc₁.phi_nn y₁ hy₁) _)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hsub : sc₂.dom ⊆ π \ sc₁.dom :=
        Finset.subset_sdiff.mpr ⟨sc₂.dom_sub, hdisj.symm⟩
      rw [wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) sc₂.dom_sub
          (Finset.disjoint_left.mp hdisj hy₁),
        wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) Finset.sdiff_subset (by simp [hy₁])]
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    · by_cases h2 : ∃ a ∈ sc₂.dom, ∃ b ∈ sc₂.dom, s(a, b) = e
      · obtain ⟨a, ha2, b, hb2, rfl⟩ := h2
        have hz1 :
            ∑ y₁ ∈ sc₁.dom, ((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowEdgeLoad (sc₁.phi y₁) s(a, b) = 0 :=
          Finset.sum_eq_zero fun y₁ hy₁ ↦ by
            rw [sc₁.phi_edgeLoad_zero_of_not_inside hy₁ fun c hc d hd heq ↦
              h1 ⟨c, hc, d, hd, heq⟩, mul_zero]
        have hz3 :
            (∑ p ∈ sc₁.dom ×ˢ sc₂.dom,
              if s(p.1, p.2) = s(a, b) then (#(edgeBetween H p.1 p.2) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h, -⟩ | ⟨h, -⟩
            · exact Finset.disjoint_left.mp hdisj hp1 (h ▸ ha2)
            · exact Finset.disjoint_left.mp hdisj hp1 (h ▸ hb2)
        rw [hz1, zero_add, hz3, add_zero]
        refine (Finset.sum_le_sum fun y₂ hy₂ ↦ ?_).trans (sc₂.cap_bound s(a, b))
        refine mul_le_mul_of_nonneg_right ?_ (flowEdgeLoad_nonneg (sc₂.phi_nn y₂ hy₂) _)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hsub : sc₁.dom ⊆ π \ sc₂.dom :=
          Finset.subset_sdiff.mpr ⟨sc₁.dom_sub, hdisj⟩
        rw [wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) sc₁.dom_sub
            (Finset.disjoint_right.mp hdisj hy₂),
          wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) Finset.sdiff_subset (by simp [hy₂])]
        exact_mod_cast Finset.sum_le_sum_of_subset hsub
      · have hz1 :
            ∑ y₁ ∈ sc₁.dom, ((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowEdgeLoad (sc₁.phi y₁) e = 0 :=
          Finset.sum_eq_zero fun y₁ hy₁ ↦ by
            rw [sc₁.phi_edgeLoad_zero_of_not_inside hy₁ fun c hc d hd heq ↦
              h1 ⟨c, hc, d, hd, heq⟩, mul_zero]
        have hz2 :
            ∑ y₂ ∈ sc₂.dom, ((wtBetween H {y₂} sc₁.dom : ℝ) / (sc₂.inCap y₂ : ℝ)) *
              flowEdgeLoad (sc₂.phi y₂) e = 0 :=
          Finset.sum_eq_zero fun y₂ hy₂ ↦ by
            rw [sc₂.phi_edgeLoad_zero_of_not_inside hy₂ fun c hc d hd heq ↦
              h2 ⟨c, hc, d, hd, heq⟩, mul_zero]
        rw [hz1, hz2, zero_add, zero_add]
        by_cases hcross : ∃ a ∈ sc₁.dom, ∃ b ∈ sc₂.dom, s(a, b) = e
        · obtain ⟨a, ha1, b, hb2, rfl⟩ := hcross
          rw [Finset.sum_eq_single (a, b)]
          · simp [clusterCap_mk]
          · intro p hp hne
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            have hsn : s(p.1, p.2) ≠ s(a, b) := by
              intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hpa, hpb⟩ | ⟨hpb, hpa⟩
              · exact hne (Prod.ext hpa hpb)
              · exact Finset.disjoint_left.mp hdisj hp1 (hpb ▸ hb2)
            simp [hsn]
          · intro hnot; exact (hnot (Finset.mem_product.mpr ⟨ha1, hb2⟩)).elim
        · rw [Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            exact hcross ⟨p.1, hp1, p.2, hp2, heq⟩]
          exact clusterCap_nonneg H e
  have hstart : ∀ u ∈ sc₁.tree.verts, flowStartLoad F u =
      ∑ y₁ ∈ sc₁.dom, ((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
        flowStartLoad (sc₁.phi y₁) u := by
    intro u _
    dsimp only [F, bridgeFlowCase1]
    rw [flowStartLoad_flowSum]
    have hterm : ∀ p ∈ P_act,
        flowStartLoad (flowPair (#(edgeBetween H p.1 p.2) : ℝ)
          (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1))
          (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) (sc₂.phi p.2))) u =
        ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
          flowStartLoad (sc₁.phi p.1) u := by
      intro p hp
      obtain ⟨h1, -, hpos⟩ := hP_pos p hp
      have hne1 : ∀ q ∈ flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ))
          (sc₁.phi p.1), q.1 ≠ [] := by
        intro q hq
        rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩
        exact sc₁.phi_ne_nil h1 (pw := r) hr
      rw [flowStartLoad_flowPair _ hne1, flowStartLoad_scale, hval_sc2 p hp]
      field_simp [hpos.ne']
    rw [Finset.sum_congr rfl hterm]
    have hfull :
        ∑ p ∈ P_act, ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
            flowStartLoad (sc₁.phi p.1) u =
          ∑ p ∈ sc₁.dom ×ˢ sc₂.dom, ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
            flowStartLoad (sc₁.phi p.1) u := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have h0 : #(edgeBetween H p.1 p.2) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero hne⟩)
      simp [h0]
    rw [hfull, Finset.sum_product]
    refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, ← sum_div_eq, ← Nat.cast_sum,
      wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) sc₂.dom_sub
        (Finset.disjoint_left.mp hdisj hy₁)]
  have hwalk : ∀ pw ∈ F,
      (∃ u ∈ sc₁.tree.verts, pw.1.head? = some u) ∧
      (∃ v ∈ sc₂.tree.verts, pw.1.getLast? = some v) ∧
      pw.1.Nodup ∧
      (∀ c ∈ pw.1, pw.1.head? = some c ∨ pw.1.getLast? = some c ∨
        (c ∈ sc₁.dom \ sc₁.tree.verts ∧ BuildTree.IsSubtree (sc₁.owner c) sc₁.tree ∧
          ∃ u ∈ (sc₁.owner c).verts, pw.1.head? = some u) ∨
        (c ∈ sc₂.dom \ sc₂.tree.verts ∧ BuildTree.IsSubtree (sc₂.owner c) sc₂.tree ∧
          ∃ v ∈ (sc₂.owner c).verts, pw.1.getLast? = some v)) ∧
      (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty) := by
    intro pw hpw
    rcases mem_flowSum.mp hpw with ⟨p, hp, hmem⟩
    obtain ⟨h1, h2, hpos⟩ := hP_pos p hp
    rcases mem_flowPair.mp hmem with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    rcases mem_flowScale.mp hq₁ with ⟨r₁, hr₁, hq1eq⟩
    rcases mem_flowScale.mp hq₂ with ⟨r₂, hr₂, hq2eq⟩
    subst q₁; subst q₂
    obtain ⟨⟨u, hu1, hhd1⟩, hlast1, hnd1, hmem1, hedges1⟩ := sc₁.phi_walk p.1 h1 r₁ hr₁
    obtain ⟨⟨v, hv2, hhd2⟩, hlast2, hnd2, hmem2', hedges2⟩ := sc₂.phi_walk p.2 h2 r₂ hr₂
    have hr1_ne : r₁.1 ≠ [] := sc₁.phi_ne_nil h1 hr₁
    have hr2_ne : r₂.1 ≠ [] := sc₂.phi_ne_nil h2 hr₂
    have hr2_rev_ne : r₂.1.reverse ≠ [] := by simp [hr2_ne]
    have hhd' : (r₁.1 ++ r₂.1.reverse).head? = some u := by
      rw [List.head?_append_of_ne_nil _ hr1_ne, hhd1]
    have hlast' : (r₁.1 ++ r₂.1.reverse).getLast? = some v := by
      rw [List.getLast?_append_of_ne_nil _ hr2_rev_ne, List.getLast?_reverse, hhd2]
    refine ⟨⟨u, hu1, hhd'⟩, ⟨v, hv2, hlast'⟩, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd1, List.nodup_reverse.mpr hnd2, fun a ha b hb heq ↦
        Finset.disjoint_left.mp hdisj (hmem1 a ha).1
          (heq ▸ (hmem2' b (List.mem_reverse.mp hb)).1)⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · rcases (hmem1 c hc1).2 with hch | ⟨hcdiff, hsub, u', hu', hu'h⟩
        · exact Or.inl (by rwa [List.head?_append_of_ne_nil _ hr1_ne])
        · exact Or.inr (Or.inr (Or.inl ⟨hcdiff, hsub, u', hu',
            by rwa [List.head?_append_of_ne_nil _ hr1_ne]⟩))
      · rcases (hmem2' c (List.mem_reverse.mp hc2)).2 with hch | ⟨hcdiff, hsub, v', hv', hv'h⟩
        · exact Or.inr (Or.inl (by
            rw [List.getLast?_append_of_ne_nil _ hr2_rev_ne, List.getLast?_reverse]; exact hch))
        · exact Or.inr (Or.inr (Or.inr ⟨hcdiff, hsub, v', hv', by
            rw [List.getLast?_append_of_ne_nil _ hr2_rev_ne, List.getLast?_reverse]; exact hv'h⟩))
    · intro e he
      have hhd_rev : r₂.1.reverse.head? = some p.2 := by rwa [List.head?_reverse]
      rw [BuildTree.pathEdges_append hlast1 hhd_rev, BuildTree.pathEdges_reverse] at he
      rcases List.mem_append.mp he with he1 | he_r
      · exact hedges1 e he1
      · rcases List.mem_cons.mp he_r with rfl | he2
        · exact ⟨fun h ↦ by dsimp only at h; exact Finset.disjoint_left.mp hdisj h1 (h ▸ h2),
            Finset.card_pos.mp (Finset.mem_filter.mp hp).2⟩
        · rcases List.mem_map.mp he2 with ⟨e', he', rfl⟩
          obtain ⟨hne', hadj'⟩ := hedges2 e' (List.mem_reverse.mp he')
          exact ⟨hne'.symm, by rwa [edgeBetween_comm]⟩
  have hlong : ∀ k : ℕ,
      (3 : ℝ) ^ k * flowValue (F.filter fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
        (∑ u ∈ sc₁.tree.verts, (degM H u : ℝ)) + (∑ v ∈ sc₂.tree.verts, (degM H v : ℝ)) := by
    intro k
    dsimp only [F, bridgeFlowCase1]
    rw [flowValue_filter_flowSum]
    have hle_sum :
        ∑ p ∈ P_act, flowValue ((flowPair (#(edgeBetween H p.1 p.2) : ℝ)
            (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1))
            (flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) (sc₂.phi p.2))).filter
              fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
          ∑ p ∈ P_act,
            (((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
                flowValue ((sc₁.phi p.1).filter fun pw ↦ decide (k ≤ pw.1.length - 1)) +
              ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
                flowValue ((sc₂.phi p.2).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨h1, h2, hpos⟩ := hP_pos p hp
      have hnn1 := isNonnegFlow_scale
        (div_nonneg (Nat.cast_nonneg #(edgeBetween H p.1 p.2)) (Nat.cast_nonneg (sc₁.inCap p.1)))
        (sc₁.phi_nn p.1 h1)
      have hnn2 := isNonnegFlow_scale
        (div_nonneg (Nat.cast_nonneg #(edgeBetween H p.1 p.2)) (Nat.cast_nonneg (sc₂.inCap p.2)))
        (sc₂.phi_nn p.2 h2)
      have hne1 : ∀ q ∈ flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ))
          (sc₁.phi p.1), q.1 ≠ [] := by
        intro q hq
        rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩; exact sc₁.phi_ne_nil h1 (pw := r) hr
      have hne2 : ∀ q ∈ flowScale ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
          (sc₂.phi p.2), q.1 ≠ [] := by
        intro q hq
        rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩; exact sc₂.phi_ne_nil h2 (pw := r) hr
      have hbound := flowValue_filter_long_flowPair_le hpos hnn1 hnn2 hne1 hne2 k
      rw [hval_sc1 p hp, hval_sc2 p hp,
        flowValue_filter_scale _ _ (fun l ↦ decide (k ≤ l.length - 1)),
        flowValue_filter_scale _ _ (fun l ↦ decide (k ≤ l.length - 1))] at hbound
      refine hbound.trans_eq ?_
      field_simp [hpos.ne']
    have hfull :
        ∑ p ∈ P_act,
            (((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
                flowValue ((sc₁.phi p.1).filter fun pw ↦ decide (k ≤ pw.1.length - 1)) +
              ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
                flowValue ((sc₂.phi p.2).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) =
          ∑ p ∈ sc₁.dom ×ˢ sc₂.dom,
            (((#(edgeBetween H p.1 p.2) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
                flowValue ((sc₁.phi p.1).filter fun pw ↦ decide (k ≤ pw.1.length - 1)) +
              ((#(edgeBetween H p.1 p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
                flowValue ((sc₂.phi p.2).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have h0 : #(edgeBetween H p.1 p.2) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero hne⟩)
      simp [h0]
    have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
    calc (3 : ℝ) ^ k * ∑ p ∈ P_act, flowValue _
        ≤ (3 : ℝ) ^ k * ∑ p ∈ P_act, _ := mul_le_mul_of_nonneg_left hle_sum h3_nn
      _ = (3 : ℝ) ^ k *
            ((∑ y₁ ∈ sc₁.dom, ((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                flowValue ((sc₁.phi y₁).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) +
             (∑ y₂ ∈ sc₂.dom, ((wtBetween H {y₂} sc₁.dom : ℝ) / (sc₂.inCap y₂ : ℝ)) *
                flowValue ((sc₂.phi y₂).filter fun pw ↦ decide (k ≤ pw.1.length - 1)))) := by
          rw [hfull, Finset.sum_add_distrib]
          congr 2
          · rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
            dsimp only
            rw [← Finset.sum_mul, ← sum_div_eq, ← Nat.cast_sum,
              wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) sc₂.dom_sub
                (Finset.disjoint_left.mp hdisj hy₁)]
          · rw [Finset.sum_product_right]
            refine Finset.sum_congr rfl fun y₂ hy₂ ↦ ?_
            dsimp only
            rw [← Finset.sum_mul, ← sum_div_eq]
            have hcomm : (∑ y₁ ∈ sc₁.dom, (#(edgeBetween H y₁ y₂) : ℝ)) =
                (wtBetween H {y₂} sc₁.dom : ℝ) := by
              rw [wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) sc₁.dom_sub
                (Finset.disjoint_right.mp hdisj hy₂), Nat.cast_sum]
              exact Finset.sum_congr rfl fun y₁ _ ↦ by rw [edgeBetween_comm]
            rw [hcomm]
      _ ≤ (∑ y₁ ∈ sc₁.dom, ((wtBetween H {y₁} (π \ sc₁.dom) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowExpWeight (sc₁.phi y₁)) +
            (∑ y₂ ∈ sc₂.dom, ((wtBetween H {y₂} (π \ sc₂.dom) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
              flowExpWeight (sc₂.phi y₂)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          refine add_le_add (Finset.sum_le_sum fun y₁ hy₁ ↦ ?_) (Finset.sum_le_sum fun y₂ hy₂ ↦ ?_)
          · have h3le := three_pow_mul_flowValue_filter_le_flowExpWeight (sc₁.phi_nn y₁ hy₁) k
            have hsub : sc₂.dom ⊆ π \ sc₁.dom := Finset.subset_sdiff.mpr ⟨sc₂.dom_sub, hdisj.symm⟩
            have hwt : (wtBetween H {y₁} sc₂.dom : ℝ) ≤ (wtBetween H {y₁} (π \ sc₁.dom) : ℝ) := by
              rw [wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) sc₂.dom_sub
                  (Finset.disjoint_left.mp hdisj hy₁),
                wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) Finset.sdiff_subset
                  (by simp [hy₁])]
              exact_mod_cast Finset.sum_le_sum_of_subset hsub
            have hnn_f := flowValue_nonneg (isNonnegFlow_filter (sc₁.phi_nn y₁ hy₁)
              fun pw ↦ decide (k ≤ pw.1.length - 1))
            calc (3 : ℝ) ^ k * (((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                    flowValue ((sc₁.phi y₁).filter fun pw ↦ decide (k ≤ pw.1.length - 1)))
                = ((wtBetween H {y₁} sc₂.dom : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                    ((3 : ℝ) ^ k * flowValue ((sc₁.phi y₁).filter
                      fun pw ↦ decide (k ≤ pw.1.length - 1))) := by ring
              _ ≤ ((wtBetween H {y₁} (π \ sc₁.dom) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                    flowExpWeight (sc₁.phi y₁) :=
                  mul_le_mul (div_le_div_of_nonneg_right hwt (Nat.cast_nonneg _)) h3le
                    (mul_nonneg h3_nn hnn_f)
                    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          · have h3le := three_pow_mul_flowValue_filter_le_flowExpWeight (sc₂.phi_nn y₂ hy₂) k
            have hsub : sc₁.dom ⊆ π \ sc₂.dom := Finset.subset_sdiff.mpr ⟨sc₁.dom_sub, hdisj⟩
            have hwt : (wtBetween H {y₂} sc₁.dom : ℝ) ≤ (wtBetween H {y₂} (π \ sc₂.dom) : ℝ) := by
              rw [wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) sc₁.dom_sub
                  (Finset.disjoint_right.mp hdisj hy₂),
                wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) Finset.sdiff_subset
                  (by simp [hy₂])]
              exact_mod_cast Finset.sum_le_sum_of_subset hsub
            have hnn_f := flowValue_nonneg (isNonnegFlow_filter (sc₂.phi_nn y₂ hy₂)
              fun pw ↦ decide (k ≤ pw.1.length - 1))
            calc (3 : ℝ) ^ k * (((wtBetween H {y₂} sc₁.dom : ℝ) / (sc₂.inCap y₂ : ℝ)) *
                    flowValue ((sc₂.phi y₂).filter fun pw ↦ decide (k ≤ pw.1.length - 1)))
                = ((wtBetween H {y₂} sc₁.dom : ℝ) / (sc₂.inCap y₂ : ℝ)) *
                    ((3 : ℝ) ^ k * flowValue ((sc₂.phi y₂).filter
                      fun pw ↦ decide (k ≤ pw.1.length - 1))) := by ring
              _ ≤ ((wtBetween H {y₂} (π \ sc₂.dom) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
                    flowExpWeight (sc₂.phi y₂) :=
                  mul_le_mul (div_le_div_of_nonneg_right hwt (Nat.cast_nonneg _)) h3le
                    (mul_nonneg h3_nn hnn_f)
                    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ (∑ u ∈ sc₁.tree.verts, (degM H u : ℝ)) + (∑ v ∈ sc₂.tree.verts, (degM H v : ℝ)) :=
          add_le_add sc₁.exp_bound sc₂.exp_bound
  exact ⟨hnn, hval, hcap, hstart, hwalk, hlong⟩

/-- **Case 2 Bridge Flow**: bridge-by-bridge pairing through a subset `X ⊆ π \ (sc₁.dom ∪ sc₂.dom)`
using active subsets `A₁ x ⊆ sc₁.dom`, `A₂ x ⊆ sc₂.dom` (respecting frozen domains). -/
@[expose] noncomputable def bridgeFlowCase2
    (sc₁ sc₂ : SuperCluster H π w) (X : Finset (Finset V))
    (A₁ A₂ : Finset V → Finset (Finset V)) : ClusterFlow (Finset V) :=
  flowSum X fun x ↦
    let w₁ : ℝ := (wtBetween H {x} (A₁ x) : ℝ)
    let w₂ : ℝ := (wtBetween H {x} (A₂ x) : ℝ)
    let m : ℝ := min w₁ w₂
    flowSum ((A₁ x ×ˢ A₂ x).filter fun p ↦
        0 < #(edgeBetween H p.1 x) ∧ 0 < #(edgeBetween H x p.2)) fun p ↦
      flowPairVia x m
        (flowScale ((m / w₁) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1))
        (flowScale ((m / w₂) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) (sc₂.phi p.2))

@[simp]
theorem bridgeFlowCase2_empty (sc₁ sc₂ : SuperCluster H π w)
    (A₁ A₂ : Finset V → Finset (Finset V)) :
    bridgeFlowCase2 sc₁ sc₂ ∅ A₁ A₂ = [] := by
  unfold bridgeFlowCase2
  exact flowSum_empty _

theorem bridgeFlowCase2_props (hpart : IsClusterPartition π)
    (sc₁ sc₂ : SuperCluster H π w) (hdisj : Disjoint sc₁.dom sc₂.dom)
    {X : Finset (Finset V)} (hXπ : X ⊆ π)
    (hX1 : Disjoint X sc₁.dom) (hX2 : Disjoint X sc₂.dom)
    (A₁ A₂ : Finset V → Finset (Finset V))
    (hA₁ : ∀ x ∈ X, A₁ x ⊆ sc₁.dom) (hA₂ : ∀ x ∈ X, A₂ x ⊆ sc₂.dom)
    (hw₁_pos : ∀ x ∈ X, 0 < wtBetween H {x} (A₁ x))
    (hw₂_pos : ∀ x ∈ X, 0 < wtBetween H {x} (A₂ x)) :
    let F := bridgeFlowCase2 sc₁ sc₂ X A₁ A₂
    IsNonnegFlow F ∧
    flowValue F =
      ∑ x ∈ X, ((min (wtBetween H {x} (A₁ x)) (wtBetween H {x} (A₂ x)) : ℕ) : ℝ) ∧
    RespectsCap (clusterCap H) F ∧
    (∃ b₁ : Finset V → ℝ,
      (∀ y₁ ∈ sc₁.dom, 0 ≤ b₁ y₁ ∧ b₁ y₁ ≤ ∑ x ∈ X, (#(edgeBetween H y₁ x) : ℝ)) ∧
      (∀ u ∈ sc₁.tree.verts, flowStartLoad F u =
        ∑ y₁ ∈ sc₁.dom, (b₁ y₁ / (sc₁.inCap y₁ : ℝ)) * flowStartLoad (sc₁.phi y₁) u)) ∧
    (∀ pw ∈ F,
      (∃ u ∈ sc₁.tree.verts, pw.1.head? = some u) ∧
      (∃ v ∈ sc₂.tree.verts, pw.1.getLast? = some v) ∧
      pw.1.Nodup ∧
      (∀ c ∈ pw.1, pw.1.head? = some c ∨ pw.1.getLast? = some c ∨ c ∈ X ∨
        (c ∈ sc₁.dom \ sc₁.tree.verts ∧ BuildTree.IsSubtree (sc₁.owner c) sc₁.tree ∧
          ∃ u ∈ (sc₁.owner c).verts, pw.1.head? = some u) ∨
        (c ∈ sc₂.dom \ sc₂.tree.verts ∧ BuildTree.IsSubtree (sc₂.owner c) sc₂.tree ∧
          ∃ v ∈ (sc₂.owner c).verts, pw.1.getLast? = some v)) ∧
      (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty)) ∧
    (∀ k : ℕ, (3 : ℝ) ^ k * flowValue (F.filter fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1))
      ≤ (∑ u ∈ sc₁.tree.verts, (degM H u : ℝ)) + (∑ v ∈ sc₂.tree.verts, (degM H v : ℝ))) := by
  intro F
  let w1 (x : Finset V) : ℝ := (wtBetween H {x} (A₁ x) : ℝ)
  let w2 (x : Finset V) : ℝ := (wtBetween H {x} (A₂ x) : ℝ)
  let mx (x : Finset V) : ℝ := min (w1 x) (w2 x)
  let Px (x : Finset V) := (A₁ x ×ˢ A₂ x).filter fun p ↦
    0 < #(edgeBetween H p.1 x) ∧ 0 < #(edgeBetween H x p.2)
  have hpos_w1 (x : Finset V) (hx : x ∈ X) : 0 < w1 x := by
    dsimp only [w1]; exact_mod_cast hw₁_pos x hx
  have hpos_w2 (x : Finset V) (hx : x ∈ X) : 0 < w2 x := by
    dsimp only [w2]; exact_mod_cast hw₂_pos x hx
  have hpos_mx (x : Finset V) (hx : x ∈ X) : 0 < mx x := lt_min (hpos_w1 x hx) (hpos_w2 x hx)
  have hmx_le1 (x : Finset V) : mx x ≤ w1 x := min_le_left _ _
  have hmx_le2 (x : Finset V) : mx x ≤ w2 x := min_le_right _ _
  have hsum_A1 (x : Finset V) (hx : x ∈ X) :
      ∑ y₁ ∈ A₁ x, (#(edgeBetween H y₁ x) : ℝ) = w1 x := by
    dsimp only [w1]
    rw [wtBetween_singleton_left H hpart (hXπ hx) ((hA₁ x hx).trans sc₁.dom_sub)
      (fun h ↦ Finset.disjoint_left.mp hX1 hx (hA₁ x hx h)), Nat.cast_sum]
    exact Finset.sum_congr rfl fun y₁ _ ↦ by rw [edgeBetween_comm]
  have hsum_A2 (x : Finset V) (hx : x ∈ X) :
      ∑ y₂ ∈ A₂ x, (#(edgeBetween H x y₂) : ℝ) = w2 x := by
    dsimp only [w2]
    rw [wtBetween_singleton_left H hpart (hXπ hx) ((hA₂ x hx).trans sc₂.dom_sub)
      (fun h ↦ Finset.disjoint_left.mp hX2 hx (hA₂ x hx h)), Nat.cast_sum]
  have hval_F1 (x : Finset V) (hx : x ∈ X) (y₁ : Finset V) (hy₁ : y₁ ∈ A₁ x) :
      flowValue (flowScale ((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ))
        (sc₁.phi y₁)) = (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) := by
    have h1 : y₁ ∈ sc₁.dom := hA₁ x hx hy₁
    have hc : (sc₁.inCap y₁ : ℝ) ≠ 0 := by exact_mod_cast (sc₁.inCap_pos y₁ h1).ne'
    rw [flowValue_scale, sc₁.phi_val y₁ h1]
    field_simp [hc]
  have hval_F2 (x : Finset V) (hx : x ∈ X) (y₂ : Finset V) (hy₂ : y₂ ∈ A₂ x) :
      flowValue (flowScale ((mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) / (sc₂.inCap y₂ : ℝ))
        (sc₂.phi y₂)) = (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) := by
    have h2 : y₂ ∈ sc₂.dom := hA₂ x hx hy₂
    have hc : (sc₂.inCap y₂ : ℝ) ≠ 0 := by exact_mod_cast (sc₂.inCap_pos y₂ h2).ne'
    rw [flowValue_scale, sc₂.phi_val y₂ h2]
    field_simp [hc]
  have hnn : IsNonnegFlow F := by
    refine isNonnegFlow_flowSum fun x hx ↦ isNonnegFlow_flowSum fun p hp ↦ ?_
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    refine isNonnegFlow_flowPairVia x (hpos_mx x hx) ?_ ?_
    · exact isNonnegFlow_scale (div_nonneg (mul_nonneg
        (div_nonneg (hpos_mx x hx).le (hpos_w1 x hx).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (sc₁.phi_nn p.1 (hA₁ x hx hp1))
    · exact isNonnegFlow_scale (div_nonneg (mul_nonneg
        (div_nonneg (hpos_mx x hx).le (hpos_w2 x hx).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (sc₂.phi_nn p.2 (hA₂ x hx hp2))
  have hval : flowValue F =
      ∑ x ∈ X, ((min (wtBetween H {x} (A₁ x)) (wtBetween H {x} (A₂ x)) : ℕ) : ℝ) := by
    dsimp only [F, bridgeFlowCase2]
    rw [flowValue_flowSum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [flowValue_flowSum]
    have hterm : ∀ p ∈ Px x,
        flowValue (flowPairVia x (mx x)
          (flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ))
            (sc₁.phi p.1))
          (flowScale ((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
            (sc₂.phi p.2))) =
        mx x * ((#(edgeBetween H p.1 x) : ℝ) / w1 x) *
          ((#(edgeBetween H x p.2) : ℝ) / w2 x) := by
      intro p hp
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
      rw [flowValue_flowPairVia, hval_F1 x hx p.1 hp1, hval_F2 x hx p.2 hp2]
      have hm := (hpos_mx x hx).ne'
      have h1 := (hpos_w1 x hx).ne'
      have h2 := (hpos_w2 x hx).ne'
      field_simp [hm, h1, h2]
    rw [Finset.sum_congr rfl hterm]
    have hfull :
        ∑ p ∈ Px x, mx x * ((#(edgeBetween H p.1 x) : ℝ) / w1 x) *
            ((#(edgeBetween H x p.2) : ℝ) / w2 x) =
          ∑ p ∈ A₁ x ×ˢ A₂ x, mx x * ((#(edgeBetween H p.1 x) : ℝ) / w1 x) *
            ((#(edgeBetween H x p.2) : ℝ) / w2 x) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have hor : #(edgeBetween H p.1 x) = 0 ∨ #(edgeBetween H x p.2) = 0 := by
        by_contra hboth
        push Not at hboth
        exact hnot (Finset.mem_filter.mpr
          ⟨hp, Nat.pos_of_ne_zero hboth.1, Nat.pos_of_ne_zero hboth.2⟩)
      rcases hor with h0 | h0 <;> simp [h0]
    rw [hfull, Finset.sum_product]
    have hcalc :
        ∑ y₁ ∈ A₁ x, ∑ y₂ ∈ A₂ x, mx x * ((#(edgeBetween H y₁ x) : ℝ) / w1 x) *
            ((#(edgeBetween H x y₂) : ℝ) / w2 x) = mx x := by
      have h1 : ∀ y₁ ∈ A₁ x,
          ∑ y₂ ∈ A₂ x, mx x * ((#(edgeBetween H y₁ x) : ℝ) / w1 x) *
              ((#(edgeBetween H x y₂) : ℝ) / w2 x) =
            mx x * ((#(edgeBetween H y₁ x) : ℝ) / w1 x) := by
        intro y₁ _
        rw [← Finset.mul_sum, ← sum_div_eq, hsum_A2 x hx,
          div_self (hpos_w2 x hx).ne', mul_one]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← sum_div_eq, hsum_A1 x hx,
        div_self (hpos_w1 x hx).ne', mul_one]
    rw [hcalc]
    dsimp only [mx, w1, w2]
    exact (Nat.cast_min ..).symm
  let b1 (y₁ : Finset V) : ℝ :=
    ∑ x ∈ X, if y₁ ∈ A₁ x then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) else 0
  let b2 (y₂ : Finset V) : ℝ :=
    ∑ x ∈ X, if y₂ ∈ A₂ x then (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) else 0
  have hb1_bounds (y₁ : Finset V) :
      0 ≤ b1 y₁ ∧ b1 y₁ ≤ ∑ x ∈ X, (#(edgeBetween H y₁ x) : ℝ) := by
    refine ⟨Finset.sum_nonneg fun x hx ↦ ?_, Finset.sum_le_sum fun x hx ↦ ?_⟩
    · split_ifs
      · exact mul_nonneg (div_nonneg (hpos_mx x hx).le (hpos_w1 x hx).le) (Nat.cast_nonneg _)
      · exact le_rfl
    · split_ifs
      · have hle : mx x / w1 x ≤ 1 := (div_le_one (hpos_w1 x hx)).mpr (hmx_le1 x)
        nlinarith [Nat.cast_nonneg (α := ℝ) #(edgeBetween H y₁ x)]
      · exact Nat.cast_nonneg _
  have hb2_bounds (y₂ : Finset V) :
      0 ≤ b2 y₂ ∧ b2 y₂ ≤ ∑ x ∈ X, (#(edgeBetween H x y₂) : ℝ) := by
    refine ⟨Finset.sum_nonneg fun x hx ↦ ?_, Finset.sum_le_sum fun x hx ↦ ?_⟩
    · split_ifs
      · exact mul_nonneg (div_nonneg (hpos_mx x hx).le (hpos_w2 x hx).le) (Nat.cast_nonneg _)
      · exact le_rfl
    · split_ifs
      · have hle : mx x / w2 x ≤ 1 := (div_le_one (hpos_w2 x hx)).mpr (hmx_le2 x)
        nlinarith [Nat.cast_nonneg (α := ℝ) #(edgeBetween H x y₂)]
      · exact Nat.cast_nonneg _
  have hcap : RespectsCap (clusterCap H) F := by
    intro e
    dsimp only [F, bridgeFlowCase2]
    rw [flowEdgeLoad_flowSum]
    have hperX (x : Finset V) (hx : x ∈ X) :
        flowEdgeLoad (flowSum (Px x) fun p ↦
          flowPairVia x (mx x)
            (flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ))
              (sc₁.phi p.1))
            (flowScale ((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
              (sc₂.phi p.2))) e =
        (∑ y₁ ∈ A₁ x, ((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
            flowEdgeLoad (sc₁.phi y₁) e) +
        (∑ y₂ ∈ A₂ x, ((mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
            flowEdgeLoad (sc₂.phi y₂) e) +
        (∑ y₁ ∈ A₁ x, if s(y₁, x) = e then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) else 0) +
        (∑ y₂ ∈ A₂ x, if s(x, y₂) = e then (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) else 0) := by
      rw [flowEdgeLoad_flowSum]
      have hterm : ∀ p ∈ Px x,
          flowEdgeLoad (flowPairVia x (mx x)
            (flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ))
              (sc₁.phi p.1))
            (flowScale ((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
              (sc₂.phi p.2))) e =
          (((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
              flowEdgeLoad (sc₁.phi p.1) e) * ((#(edgeBetween H x p.2) : ℝ) / w2 x) +
          (((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
              flowEdgeLoad (sc₂.phi p.2) e) * ((#(edgeBetween H p.1 x) : ℝ) / w1 x) +
          (if s(p.1, x) = e then (mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) else 0) *
              ((#(edgeBetween H x p.2) : ℝ) / w2 x) +
          (if s(x, p.2) = e then (mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) else 0) *
              ((#(edgeBetween H p.1 x) : ℝ) / w1 x) := by
        intro p hp
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
        have hl1 : ∀ q ∈ flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) /
            (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1), q.1.getLast? = some p.1 := by
          intro q hq
          rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩
          exact (sc₁.phi_walk p.1 (hA₁ x hx hp1) r hr).2.1
        have hl2 : ∀ q ∈ flowScale ((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) /
            (sc₂.inCap p.2 : ℝ)) (sc₂.phi p.2), q.1.getLast? = some p.2 := by
          intro q hq
          rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩
          exact (sc₂.phi_walk p.2 (hA₂ x hx hp2) r hr).2.1
        rw [flowEdgeLoad_flowPairVia hl1 hl2, flowEdgeLoad_scale, flowEdgeLoad_scale,
          hval_F1 x hx p.1 hp1, hval_F2 x hx p.2 hp2]
        have hm := (hpos_mx x hx).ne'
        have h1 := (hpos_w1 x hx).ne'
        have h2 := (hpos_w2 x hx).ne'
        split_ifs <;> field_simp [hm, h1, h2] <;> ring
      rw [Finset.sum_congr rfl hterm]
      let g (p : Finset V × Finset V) : ℝ :=
        (((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
            flowEdgeLoad (sc₁.phi p.1) e) * ((#(edgeBetween H x p.2) : ℝ) / w2 x) +
        (((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
            flowEdgeLoad (sc₂.phi p.2) e) * ((#(edgeBetween H p.1 x) : ℝ) / w1 x) +
        (if s(p.1, x) = e then (mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) else 0) *
            ((#(edgeBetween H x p.2) : ℝ) / w2 x) +
        (if s(x, p.2) = e then (mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) else 0) *
            ((#(edgeBetween H p.1 x) : ℝ) / w1 x)
      have hfull : ∑ p ∈ Px x, g p = ∑ p ∈ A₁ x ×ˢ A₂ x, g p := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
        have hor : #(edgeBetween H p.1 x) = 0 ∨ #(edgeBetween H x p.2) = 0 := by
          by_contra hboth
          push Not at hboth
          exact hnot (Finset.mem_filter.mpr
            ⟨hp, Nat.pos_of_ne_zero hboth.1, Nat.pos_of_ne_zero hboth.2⟩)
        dsimp only [g]
        rcases hor with h0 | h0 <;> simp [h0]
      change ∑ p ∈ Px x, g p = _
      rw [hfull]
      dsimp only [g]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        dsimp only
        rw [← Finset.mul_sum, ← sum_div_eq, hsum_A2 x hx,
          div_self (hpos_w2 x hx).ne', mul_one]
      · rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        dsimp only
        rw [← Finset.mul_sum, ← sum_div_eq, hsum_A1 x hx,
          div_self (hpos_w1 x hx).ne', mul_one]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        dsimp only
        by_cases heq : s(y₁, x) = e
        · simp only [heq, ↓reduceIte]
          rw [← Finset.mul_sum, ← sum_div_eq, hsum_A2 x hx,
            div_self (hpos_w2 x hx).ne', mul_one]
        · simp [heq]
      · rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        dsimp only
        by_cases heq : s(x, y₂) = e
        · simp only [heq, ↓reduceIte]
          rw [← Finset.mul_sum, ← sum_div_eq, hsum_A1 x hx,
            div_self (hpos_w1 x hx).ne', mul_one]
        · simp [heq]
    rw [Finset.sum_congr rfl hperX, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hT1 :
        ∑ x ∈ X, ∑ y₁ ∈ A₁ x,
            ((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowEdgeLoad (sc₁.phi y₁) e =
          ∑ y₁ ∈ sc₁.dom, (b1 y₁ / (sc₁.inCap y₁ : ℝ)) * flowEdgeLoad (sc₁.phi y₁) e := by
      have hpad : ∀ x ∈ X,
          ∑ y₁ ∈ A₁ x, ((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowEdgeLoad (sc₁.phi y₁) e =
            ∑ y₁ ∈ sc₁.dom, (if y₁ ∈ A₁ x then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ)
              else 0) / (sc₁.inCap y₁ : ℝ) * flowEdgeLoad (sc₁.phi y₁) e := by
        intro x hx
        rw [← Finset.sum_subset (hA₁ x hx)]
        · exact Finset.sum_congr rfl fun y₁ hy₁ ↦ by simp [hy₁]
        · intro y₁ _ hnot; simp [hnot]
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [← Finset.sum_mul, ← sum_div_eq]
    have hT2 :
        ∑ x ∈ X, ∑ y₂ ∈ A₂ x,
            ((mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
              flowEdgeLoad (sc₂.phi y₂) e =
          ∑ y₂ ∈ sc₂.dom, (b2 y₂ / (sc₂.inCap y₂ : ℝ)) * flowEdgeLoad (sc₂.phi y₂) e := by
      have hpad : ∀ x ∈ X,
          ∑ y₂ ∈ A₂ x, ((mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
              flowEdgeLoad (sc₂.phi y₂) e =
            ∑ y₂ ∈ sc₂.dom, (if y₂ ∈ A₂ x then (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ)
              else 0) / (sc₂.inCap y₂ : ℝ) * flowEdgeLoad (sc₂.phi y₂) e := by
        intro x hx
        rw [← Finset.sum_subset (hA₂ x hx)]
        · exact Finset.sum_congr rfl fun y₂ hy₂ ↦ by simp [hy₂]
        · intro y₂ _ hnot; simp [hnot]
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [← Finset.sum_mul, ← sum_div_eq]
    rw [hT1, hT2]
    by_cases h1 : ∃ a ∈ sc₁.dom, ∃ b ∈ sc₁.dom, s(a, b) = e
    · obtain ⟨a, ha1, b, hb1, rfl⟩ := h1
      have hz2 : ∑ y₂ ∈ sc₂.dom, (b2 y₂ / (sc₂.inCap y₂ : ℝ)) *
          flowEdgeLoad (sc₂.phi y₂) s(a, b) = 0 :=
        Finset.sum_eq_zero fun y₂ hy₂ ↦ by
          rw [sc₂.phi_edgeLoad_zero_of_not_inside hy₂ fun c hc d hd heq ↦ by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · exact Finset.disjoint_left.mp hdisj ha1 hc
            · exact Finset.disjoint_left.mp hdisj ha1 hd, mul_zero]
      have hz3 : ∑ x ∈ X, ∑ y₁ ∈ A₁ x,
          (if s(y₁, x) = s(a, b) then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y₁ _ ↦
          ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, h⟩ | ⟨-, h⟩
          · exact Finset.disjoint_left.mp hX1 hx (h ▸ hb1)
          · exact Finset.disjoint_left.mp hX1 hx (h ▸ ha1)
      have hz4 : ∑ x ∈ X, ∑ y₂ ∈ A₂ x,
          (if s(x, y₂) = s(a, b) then (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y₂ _ ↦
          ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, -⟩ | ⟨h, -⟩
          · exact Finset.disjoint_left.mp hX1 hx (h ▸ ha1)
          · exact Finset.disjoint_left.mp hX1 hx (h ▸ hb1)
      rw [hz2, hz3, hz4, add_zero, add_zero, add_zero]
      refine (Finset.sum_le_sum fun y₁ hy₁ ↦ ?_).trans (sc₁.cap_bound s(a, b))
      refine mul_le_mul_of_nonneg_right ?_ (flowEdgeLoad_nonneg (sc₁.phi_nn y₁ hy₁) _)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hsub : X ⊆ π \ sc₁.dom := Finset.subset_sdiff.mpr ⟨hXπ, hX1⟩
      refine (hb1_bounds y₁).2.trans ?_
      rw [wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) Finset.sdiff_subset (by simp [hy₁]),
        ← Nat.cast_sum]
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    · by_cases h2 : ∃ a ∈ sc₂.dom, ∃ b ∈ sc₂.dom, s(a, b) = e
      · obtain ⟨a, ha2, b, hb2, rfl⟩ := h2
        have hz1 : ∑ y₁ ∈ sc₁.dom, (b1 y₁ / (sc₁.inCap y₁ : ℝ)) *
            flowEdgeLoad (sc₁.phi y₁) s(a, b) = 0 :=
          Finset.sum_eq_zero fun y₁ hy₁ ↦ by
            rw [sc₁.phi_edgeLoad_zero_of_not_inside hy₁ fun c hc d hd heq ↦
              h1 ⟨c, hc, d, hd, heq⟩, mul_zero]
        have hz3 : ∑ x ∈ X, ∑ y₁ ∈ A₁ x,
            (if s(y₁, x) = s(a, b) then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y₁ _ ↦
            ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨-, h⟩ | ⟨-, h⟩
            · exact Finset.disjoint_left.mp hX2 hx (h ▸ hb2)
            · exact Finset.disjoint_left.mp hX2 hx (h ▸ ha2)
        have hz4 : ∑ x ∈ X, ∑ y₂ ∈ A₂ x,
            (if s(x, y₂) = s(a, b) then (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y₂ _ ↦
            ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h, -⟩ | ⟨h, -⟩
            · exact Finset.disjoint_left.mp hX2 hx (h ▸ ha2)
            · exact Finset.disjoint_left.mp hX2 hx (h ▸ hb2)
        rw [hz1, hz3, hz4, zero_add, add_zero, add_zero]
        refine (Finset.sum_le_sum fun y₂ hy₂ ↦ ?_).trans (sc₂.cap_bound s(a, b))
        refine mul_le_mul_of_nonneg_right ?_ (flowEdgeLoad_nonneg (sc₂.phi_nn y₂ hy₂) _)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hsub : X ⊆ π \ sc₂.dom := Finset.subset_sdiff.mpr ⟨hXπ, hX2⟩
        refine (hb2_bounds y₂).2.trans ?_
        rw [wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) Finset.sdiff_subset (by simp [hy₂])]
        have hcomm : ∑ x ∈ X, (#(edgeBetween H x y₂) : ℝ) =
            ((∑ x ∈ X, #(edgeBetween H y₂ x) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [edgeBetween_comm]
        rw [hcomm]
        exact_mod_cast Finset.sum_le_sum_of_subset hsub
      · have hz1 : ∑ y₁ ∈ sc₁.dom, (b1 y₁ / (sc₁.inCap y₁ : ℝ)) *
            flowEdgeLoad (sc₁.phi y₁) e = 0 :=
          Finset.sum_eq_zero fun y₁ hy₁ ↦ by
            rw [sc₁.phi_edgeLoad_zero_of_not_inside hy₁ fun c hc d hd heq ↦
              h1 ⟨c, hc, d, hd, heq⟩, mul_zero]
        have hz2 : ∑ y₂ ∈ sc₂.dom, (b2 y₂ / (sc₂.inCap y₂ : ℝ)) *
            flowEdgeLoad (sc₂.phi y₂) e = 0 :=
          Finset.sum_eq_zero fun y₂ hy₂ ↦ by
            rw [sc₂.phi_edgeLoad_zero_of_not_inside hy₂ fun c hc d hd heq ↦
              h2 ⟨c, hc, d, hd, heq⟩, mul_zero]
        rw [hz1, hz2, zero_add, zero_add]
        by_cases hc1 : ∃ x₀ ∈ X, ∃ a ∈ A₁ x₀, s(a, x₀) = e
        · obtain ⟨x₀, hx₀, a, ha, rfl⟩ := hc1
          have hz4 : ∑ x ∈ X, ∑ y₂ ∈ A₂ x,
              (if s(x, y₂) = s(a, x₀) then (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) else 0) =
                0 :=
            Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y₂ hy₂ ↦
              ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
              · exact Finset.disjoint_left.mp hX1 hx (hA₁ x₀ hx₀ ha)
              · exact Finset.disjoint_left.mp hdisj (hA₁ x₀ hx₀ ha) (hA₂ x hx hy₂)
          rw [hz4, add_zero, Finset.sum_eq_single x₀]
          · rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte, clusterCap_mk]
              have hle : mx x₀ / w1 x₀ ≤ 1 := (div_le_one (hpos_w1 x₀ hx₀)).mpr (hmx_le1 x₀)
              nlinarith [Nat.cast_nonneg (α := ℝ) #(edgeBetween H a x₀)]
            · intro y₁ hy₁ hne
              have hsn : s(y₁, x₀) ≠ s(a, x₀) := by
                intro heq; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h, -⟩ | ⟨h, -⟩
                · exact hne h
                · exact Finset.disjoint_left.mp hX1 hx₀ (h ▸ hA₁ x₀ hx₀ hy₁)
              simp [hsn]
            · intro hnot; exact (hnot ha).elim
          · intro x hx hne
            refine Finset.sum_eq_zero fun y₁ hy₁ ↦
              ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨-, h⟩ | ⟨h, -⟩
            · exact hne h
            · exact Finset.disjoint_left.mp hX1 hx₀ (h ▸ hA₁ x hx hy₁)
          · intro hnot; exact (hnot hx₀).elim
        · have hz3 : ∑ x ∈ X, ∑ y₁ ∈ A₁ x,
              (if s(y₁, x) = e then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y₁ hy₁ ↦
              ite_eq_right_iff.mpr fun heq ↦ (hc1 ⟨x, hx, y₁, hy₁, heq⟩).elim
          rw [hz3, zero_add]
          by_cases hc2 : ∃ x₀ ∈ X, ∃ b ∈ A₂ x₀, s(x₀, b) = e
          · obtain ⟨x₀, hx₀, b, hb, rfl⟩ := hc2
            rw [Finset.sum_eq_single x₀]
            · rw [Finset.sum_eq_single b]
              · simp only [↓reduceIte, clusterCap_mk]
                have hle : mx x₀ / w2 x₀ ≤ 1 := (div_le_one (hpos_w2 x₀ hx₀)).mpr (hmx_le2 x₀)
                nlinarith [Nat.cast_nonneg (α := ℝ) #(edgeBetween H x₀ b)]
              · intro y₂ hy₂ hne
                have hsn : s(x₀, y₂) ≠ s(x₀, b) := by
                  intro heq; rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨-, h⟩ | ⟨h, -⟩
                  · exact hne h
                  · exact Finset.disjoint_left.mp hX2 hx₀ (h ▸ hA₂ x₀ hx₀ hb)
                simp [hsn]
              · intro hnot; exact (hnot hb).elim
            · intro x hx hne
              refine Finset.sum_eq_zero fun y₂ hy₂ ↦
                ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, -⟩ | ⟨h, -⟩
              · exact hne h
              · exact Finset.disjoint_left.mp hX2 hx (h ▸ hA₂ x₀ hx₀ hb)
            · intro hnot; exact (hnot hx₀).elim
          · rw [Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y₂ hy₂ ↦
              ite_eq_right_iff.mpr fun heq ↦ (hc2 ⟨x, hx, y₂, hy₂, heq⟩).elim]
            exact clusterCap_nonneg H e
  have hstart : ∃ b₁ : Finset V → ℝ,
      (∀ y₁ ∈ sc₁.dom, 0 ≤ b₁ y₁ ∧ b₁ y₁ ≤ ∑ x ∈ X, (#(edgeBetween H y₁ x) : ℝ)) ∧
      (∀ u ∈ sc₁.tree.verts, flowStartLoad F u =
        ∑ y₁ ∈ sc₁.dom, (b₁ y₁ / (sc₁.inCap y₁ : ℝ)) * flowStartLoad (sc₁.phi y₁) u) := by
    refine ⟨b1, fun y₁ _ ↦ hb1_bounds y₁, fun u _ ↦ ?_⟩
    dsimp only [F, bridgeFlowCase2]
    rw [flowStartLoad_flowSum]
    have hperX : ∀ x ∈ X,
        flowStartLoad (flowSum (Px x) fun p ↦
          flowPairVia x (mx x)
            (flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ))
              (sc₁.phi p.1))
            (flowScale ((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
              (sc₂.phi p.2))) u =
        ∑ y₁ ∈ sc₁.dom,
          (if y₁ ∈ A₁ x then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) else 0) /
            (sc₁.inCap y₁ : ℝ) * flowStartLoad (sc₁.phi y₁) u := by
      intro x hx
      rw [flowStartLoad_flowSum]
      have hterm : ∀ p ∈ Px x,
          flowStartLoad (flowPairVia x (mx x)
            (flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ))
              (sc₁.phi p.1))
            (flowScale ((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
              (sc₂.phi p.2))) u =
          (((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
              flowStartLoad (sc₁.phi p.1) u) * ((#(edgeBetween H x p.2) : ℝ) / w2 x) := by
        intro p hp
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
        have hne1 : ∀ q ∈ flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) /
            (sc₁.inCap p.1 : ℝ)) (sc₁.phi p.1), q.1 ≠ [] := by
          intro q hq
          rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩
          exact sc₁.phi_ne_nil (hA₁ x hx hp1) (pw := r) hr
        rw [flowStartLoad_flowPairVia _ _ hne1, flowStartLoad_scale, hval_F2 x hx p.2 hp2]
        have hm := (hpos_mx x hx).ne'
        have h2 := (hpos_w2 x hx).ne'
        field_simp [hm, h2]
      rw [Finset.sum_congr rfl hterm]
      let g (p : Finset V × Finset V) : ℝ :=
        (((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
            flowStartLoad (sc₁.phi p.1) u) * ((#(edgeBetween H x p.2) : ℝ) / w2 x)
      have hfull : ∑ p ∈ Px x, g p = ∑ p ∈ A₁ x ×ˢ A₂ x, g p := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
        have hor : #(edgeBetween H p.1 x) = 0 ∨ #(edgeBetween H x p.2) = 0 := by
          by_contra hboth
          push Not at hboth
          exact hnot (Finset.mem_filter.mpr
            ⟨hp, Nat.pos_of_ne_zero hboth.1, Nat.pos_of_ne_zero hboth.2⟩)
        dsimp only [g]
        rcases hor with h0 | h0 <;> simp [h0]
      change ∑ p ∈ Px x, g p = _
      rw [hfull, Finset.sum_product]
      dsimp only [g]
      have hA1_sum :
          ∑ y₁ ∈ A₁ x, ∑ y₂ ∈ A₂ x,
              (((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                  flowStartLoad (sc₁.phi y₁) u) * ((#(edgeBetween H x y₂) : ℝ) / w2 x) =
            ∑ y₁ ∈ A₁ x,
              ((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                flowStartLoad (sc₁.phi y₁) u := by
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [← Finset.mul_sum, ← sum_div_eq, hsum_A2 x hx,
          div_self (hpos_w2 x hx).ne', mul_one]
      rw [hA1_sum, ← Finset.sum_subset (hA₁ x hx)]
      · exact Finset.sum_congr rfl fun y₁ hy₁ ↦ by simp [hy₁]
      · intro y₁ _ hnot; simp [hnot]
    rw [Finset.sum_congr rfl hperX, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [← Finset.sum_mul, ← sum_div_eq]
  have hwalk : ∀ pw ∈ F,
      (∃ u ∈ sc₁.tree.verts, pw.1.head? = some u) ∧
      (∃ v ∈ sc₂.tree.verts, pw.1.getLast? = some v) ∧
      pw.1.Nodup ∧
      (∀ c ∈ pw.1, pw.1.head? = some c ∨ pw.1.getLast? = some c ∨ c ∈ X ∨
        (c ∈ sc₁.dom \ sc₁.tree.verts ∧ BuildTree.IsSubtree (sc₁.owner c) sc₁.tree ∧
          ∃ u ∈ (sc₁.owner c).verts, pw.1.head? = some u) ∨
        (c ∈ sc₂.dom \ sc₂.tree.verts ∧ BuildTree.IsSubtree (sc₂.owner c) sc₂.tree ∧
          ∃ v ∈ (sc₂.owner c).verts, pw.1.getLast? = some v)) ∧
      (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty) := by
    intro pw hpw
    rcases mem_flowSum.mp hpw with ⟨x, hx, hmem0⟩
    rcases mem_flowSum.mp hmem0 with ⟨p, hp, hmem⟩
    rcases Finset.mem_filter.mp hp with ⟨hprod, hpos1, hpos2⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    have h1 : p.1 ∈ sc₁.dom := hA₁ x hx hp1
    have h2 : p.2 ∈ sc₂.dom := hA₂ x hx hp2
    rcases mem_flowPairVia.mp hmem with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    rcases mem_flowScale.mp hq₁ with ⟨r₁, hr₁, hq1eq⟩
    rcases mem_flowScale.mp hq₂ with ⟨r₂, hr₂, hq2eq⟩
    subst q₁; subst q₂
    obtain ⟨⟨u, hu1, hhd1⟩, hlast1, hnd1, hmem1, hedges1⟩ := sc₁.phi_walk p.1 h1 r₁ hr₁
    obtain ⟨⟨v, hv2, hhd2⟩, hlast2, hnd2, hmem2', hedges2⟩ := sc₂.phi_walk p.2 h2 r₂ hr₂
    have hr1_ne : r₁.1 ≠ [] := sc₁.phi_ne_nil h1 hr₁
    have hr2_ne : r₂.1 ≠ [] := sc₂.phi_ne_nil h2 hr₂
    have hr2_rev_ne : r₂.1.reverse ≠ [] := by simp [hr2_ne]
    have hhd' : (r₁.1 ++ x :: r₂.1.reverse).head? = some u := by
      rw [List.head?_append_of_ne_nil _ hr1_ne, hhd1]
    have hlast' : (r₁.1 ++ x :: r₂.1.reverse).getLast? = some v := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_cons_of_ne_nil hr2_rev_ne, List.getLast?_reverse, hhd2]
    refine ⟨⟨u, hu1, hhd'⟩, ⟨v, hv2, hlast'⟩, ?_, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_cons]
      refine ⟨hnd1, ⟨fun hmemx ↦ Finset.disjoint_left.mp hX2 hx
        (hmem2' x (List.mem_reverse.mp hmemx)).1, List.nodup_reverse.mpr hnd2⟩,
        fun a ha b hb heq ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact Finset.disjoint_left.mp hX1 hx (heq ▸ (hmem1 a ha).1)
      · exact Finset.disjoint_left.mp hdisj (hmem1 a ha).1
          (heq ▸ (hmem2' b (List.mem_reverse.mp hb2)).1)
    · intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · rcases (hmem1 c hc1).2 with hch | ⟨hcdiff, hsub, u', hu', hu'h⟩
        · exact Or.inl (by rwa [List.head?_append_of_ne_nil _ hr1_ne])
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcdiff, hsub, u', hu',
            by rwa [List.head?_append_of_ne_nil _ hr1_ne]⟩)))
      · rcases List.mem_cons.mp hc2 with rfl | hc2'
        · exact Or.inr (Or.inr (Or.inl hx))
        · rcases (hmem2' c (List.mem_reverse.mp hc2')).2 with hch | ⟨hcdiff, hsub, v', hv', hv'h⟩
          · exact Or.inr (Or.inl (by
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_cons_of_ne_nil hr2_rev_ne, List.getLast?_reverse]; exact hch))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hcdiff, hsub, v', hv', by
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_cons_of_ne_nil hr2_rev_ne, List.getLast?_reverse]; exact hv'h⟩)))
    · intro e he
      have hhd_rev : r₂.1.reverse.head? = some p.2 := by rwa [List.head?_reverse]
      have hpe1 : BuildTree.pathEdges (r₁.1 ++ x :: r₂.1.reverse) =
          BuildTree.pathEdges r₁.1 ++ (p.1, x) :: BuildTree.pathEdges (x :: r₂.1.reverse) :=
        BuildTree.pathEdges_append hlast1 (rfl : (x :: r₂.1.reverse).head? = some x)
      have hpe2 : BuildTree.pathEdges (x :: r₂.1.reverse) =
          (x, p.2) :: BuildTree.pathEdges r₂.1.reverse := by
        cases hrv : r₂.1.reverse with
        | nil => exact (hr2_rev_ne hrv).elim
        | cons hd tl =>
            rw [hrv] at hhd_rev
            have : hd = p.2 := Option.some.inj hhd_rev
            subst hd
            exact BuildTree.pathEdges_cons_cons x p.2 tl
      rw [hpe1, hpe2, BuildTree.pathEdges_reverse] at he
      rcases List.mem_append.mp he with he1 | he_r
      · exact hedges1 e he1
      · rcases List.mem_cons.mp he_r with rfl | he_r2
        · exact ⟨fun h ↦ by dsimp only at h; exact Finset.disjoint_left.mp hX1 hx (h ▸ h1),
            Finset.card_pos.mp hpos1⟩
        · rcases List.mem_cons.mp he_r2 with rfl | he2
          · exact ⟨fun h ↦ by dsimp only at h; exact Finset.disjoint_left.mp hX2 hx (h ▸ h2),
              Finset.card_pos.mp hpos2⟩
          · rcases List.mem_map.mp he2 with ⟨e', he', rfl⟩
            obtain ⟨hne', hadj'⟩ := hedges2 e' (List.mem_reverse.mp he')
            exact ⟨hne'.symm, by rwa [edgeBetween_comm]⟩
  have hlong : ∀ k : ℕ,
      (3 : ℝ) ^ k * flowValue (F.filter fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
        (∑ u ∈ sc₁.tree.verts, (degM H u : ℝ)) + (∑ v ∈ sc₂.tree.verts, (degM H v : ℝ)) := by
    intro k
    dsimp only [F, bridgeFlowCase2]
    rw [flowValue_filter_flowSum]
    have hperX : ∀ x ∈ X,
        flowValue ((flowSum (Px x) fun p ↦
          flowPairVia x (mx x)
            (flowScale ((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ))
              (sc₁.phi p.1))
            (flowScale ((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ))
              (sc₂.phi p.2))).filter fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
        (∑ y₁ ∈ sc₁.dom,
          (if y₁ ∈ A₁ x then (mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) else 0) /
            (sc₁.inCap y₁ : ℝ) *
            flowValue ((sc₁.phi y₁).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) +
        (∑ y₂ ∈ sc₂.dom,
          (if y₂ ∈ A₂ x then (mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) else 0) /
            (sc₂.inCap y₂ : ℝ) *
            flowValue ((sc₂.phi y₂).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) := by
      intro x hx
      rw [flowValue_filter_flowSum]
      let F₁ : Finset V → ClusterFlow (Finset V) := fun y₁ ↦
        flowScale ((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ))
          (sc₁.phi y₁)
      let F₂ : Finset V → ClusterFlow (Finset V) := fun y₂ ↦
        flowScale ((mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) / (sc₂.inCap y₂ : ℝ))
          (sc₂.phi y₂)
      have hle_p :
          ∑ p ∈ Px x, flowValue ((flowPairVia x (mx x) (F₁ p.1) (F₂ p.2)).filter
              fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
            ∑ p ∈ Px x,
              ((((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
                  flowValue ((sc₁.phi p.1).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) *
                ((#(edgeBetween H x p.2) : ℝ) / w2 x) +
              (((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
                  flowValue ((sc₂.phi p.2).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) *
                ((#(edgeBetween H p.1 x) : ℝ) / w1 x)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
        have h1 := hA₁ x hx hp1
        have h2 := hA₂ x hx hp2
        have hnn1 : IsNonnegFlow (F₁ p.1) := isNonnegFlow_scale (div_nonneg (mul_nonneg
          (div_nonneg (hpos_mx x hx).le (hpos_w1 x hx).le) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (sc₁.phi_nn p.1 h1)
        have hnn2 : IsNonnegFlow (F₂ p.2) := isNonnegFlow_scale (div_nonneg (mul_nonneg
          (div_nonneg (hpos_mx x hx).le (hpos_w2 x hx).le) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (sc₂.phi_nn p.2 h2)
        have hne1 : ∀ q ∈ F₁ p.1, q.1 ≠ [] := by
          intro q hq
          rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩; exact sc₁.phi_ne_nil h1 (pw := r) hr
        have hne2 : ∀ q ∈ F₂ p.2, q.1 ≠ [] := by
          intro q hq
          rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩; exact sc₂.phi_ne_nil h2 (pw := r) hr
        have hbd := flowValue_filter_long_flowPairVia_le x (hpos_mx x hx) hnn1 hnn2 hne1 hne2 k
        dsimp only [F₁, F₂] at hbd
        rw [hval_F1 x hx p.1 hp1, hval_F2 x hx p.2 hp2,
          flowValue_filter_scale _ _ (fun l ↦ decide (k ≤ l.length - 1)),
          flowValue_filter_scale _ _ (fun l ↦ decide (k ≤ l.length - 1))] at hbd
        refine hbd.trans_eq ?_
        have hm := (hpos_mx x hx).ne'
        have hw1' := (hpos_w1 x hx).ne'
        have hw2' := (hpos_w2 x hx).ne'
        field_simp [hm, hw1', hw2']
      refine hle_p.trans_eq ?_
      let g (p : Finset V × Finset V) : ℝ :=
        (((mx x / w1 x) * (#(edgeBetween H p.1 x) : ℝ) / (sc₁.inCap p.1 : ℝ)) *
            flowValue ((sc₁.phi p.1).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) *
          ((#(edgeBetween H x p.2) : ℝ) / w2 x) +
        (((mx x / w2 x) * (#(edgeBetween H x p.2) : ℝ) / (sc₂.inCap p.2 : ℝ)) *
            flowValue ((sc₂.phi p.2).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) *
          ((#(edgeBetween H p.1 x) : ℝ) / w1 x)
      have hfull : ∑ p ∈ Px x, g p = ∑ p ∈ A₁ x ×ˢ A₂ x, g p := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
        have hor : #(edgeBetween H p.1 x) = 0 ∨ #(edgeBetween H x p.2) = 0 := by
          by_contra hboth
          push Not at hboth
          exact hnot (Finset.mem_filter.mpr
            ⟨hp, Nat.pos_of_ne_zero hboth.1, Nat.pos_of_ne_zero hboth.2⟩)
        dsimp only [g]
        rcases hor with h0 | h0 <;> simp [h0]
      change ∑ p ∈ Px x, g p = _
      rw [hfull]
      dsimp only [g]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_product]
        have h1 : ∀ y₁ ∈ A₁ x,
            ∑ y₂ ∈ A₂ x, (((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                flowValue ((sc₁.phi y₁).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) *
              ((#(edgeBetween H x y₂) : ℝ) / w2 x) =
            ((mx x / w1 x) * (#(edgeBetween H y₁ x) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowValue ((sc₁.phi y₁).filter fun pw ↦ decide (k ≤ pw.1.length - 1)) := by
          intro y₁ _
          rw [← Finset.mul_sum, ← sum_div_eq, hsum_A2 x hx,
            div_self (hpos_w2 x hx).ne', mul_one]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_subset (hA₁ x hx)]
        · exact Finset.sum_congr rfl fun y₁ hy₁ ↦ by simp [hy₁]
        · intro y₁ _ hnot; simp [hnot]
      · rw [Finset.sum_product_right]
        have h2 : ∀ y₂ ∈ A₂ x,
            ∑ y₁ ∈ A₁ x, (((mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
                flowValue ((sc₂.phi y₂).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) *
              ((#(edgeBetween H y₁ x) : ℝ) / w1 x) =
            ((mx x / w2 x) * (#(edgeBetween H x y₂) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
              flowValue ((sc₂.phi y₂).filter fun pw ↦ decide (k ≤ pw.1.length - 1)) := by
          intro y₂ _
          rw [← Finset.mul_sum, ← sum_div_eq, hsum_A1 x hx,
            div_self (hpos_w1 x hx).ne', mul_one]
        rw [Finset.sum_congr rfl h2, ← Finset.sum_subset (hA₂ x hx)]
        · exact Finset.sum_congr rfl fun y₂ hy₂ ↦ by simp [hy₂]
        · intro y₂ _ hnot; simp [hnot]
    have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
    calc (3 : ℝ) ^ k * ∑ x ∈ X, flowValue _
        ≤ (3 : ℝ) ^ k * ∑ x ∈ X, _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hperX) h3_nn
      _ = (3 : ℝ) ^ k *
            ((∑ y₁ ∈ sc₁.dom, (b1 y₁ / (sc₁.inCap y₁ : ℝ)) *
                flowValue ((sc₁.phi y₁).filter fun pw ↦ decide (k ≤ pw.1.length - 1))) +
             (∑ y₂ ∈ sc₂.dom, (b2 y₂ / (sc₂.inCap y₂ : ℝ)) *
                flowValue ((sc₂.phi y₂).filter fun pw ↦ decide (k ≤ pw.1.length - 1)))) := by
          rw [Finset.sum_add_distrib]
          congr 2
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            rw [← Finset.sum_mul, ← sum_div_eq]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [← Finset.sum_mul, ← sum_div_eq]
      _ ≤ (∑ y₁ ∈ sc₁.dom, ((wtBetween H {y₁} (π \ sc₁.dom) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
              flowExpWeight (sc₁.phi y₁)) +
            (∑ y₂ ∈ sc₂.dom, ((wtBetween H {y₂} (π \ sc₂.dom) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
              flowExpWeight (sc₂.phi y₂)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          refine add_le_add (Finset.sum_le_sum fun y₁ hy₁ ↦ ?_) (Finset.sum_le_sum fun y₂ hy₂ ↦ ?_)
          · have h3le := three_pow_mul_flowValue_filter_le_flowExpWeight (sc₁.phi_nn y₁ hy₁) k
            have hsub : X ⊆ π \ sc₁.dom := Finset.subset_sdiff.mpr ⟨hXπ, hX1⟩
            have hwt : b1 y₁ ≤ (wtBetween H {y₁} (π \ sc₁.dom) : ℝ) := by
              refine (hb1_bounds y₁).2.trans ?_
              rw [wtBetween_singleton_left H hpart (sc₁.dom_sub hy₁) Finset.sdiff_subset
                (by simp [hy₁]), ← Nat.cast_sum]
              exact_mod_cast Finset.sum_le_sum_of_subset hsub
            have hnn_f := flowValue_nonneg (isNonnegFlow_filter (sc₁.phi_nn y₁ hy₁)
              fun pw ↦ decide (k ≤ pw.1.length - 1))
            calc (3 : ℝ) ^ k * ((b1 y₁ / (sc₁.inCap y₁ : ℝ)) *
                    flowValue ((sc₁.phi y₁).filter fun pw ↦ decide (k ≤ pw.1.length - 1)))
                = (b1 y₁ / (sc₁.inCap y₁ : ℝ)) *
                    ((3 : ℝ) ^ k * flowValue ((sc₁.phi y₁).filter
                      fun pw ↦ decide (k ≤ pw.1.length - 1))) := by ring
              _ ≤ ((wtBetween H {y₁} (π \ sc₁.dom) : ℝ) / (sc₁.inCap y₁ : ℝ)) *
                    flowExpWeight (sc₁.phi y₁) :=
                  mul_le_mul (div_le_div_of_nonneg_right hwt (Nat.cast_nonneg _)) h3le
                    (mul_nonneg h3_nn hnn_f)
                    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          · have h3le := three_pow_mul_flowValue_filter_le_flowExpWeight (sc₂.phi_nn y₂ hy₂) k
            have hsub : X ⊆ π \ sc₂.dom := Finset.subset_sdiff.mpr ⟨hXπ, hX2⟩
            have hwt : b2 y₂ ≤ (wtBetween H {y₂} (π \ sc₂.dom) : ℝ) := by
              refine (hb2_bounds y₂).2.trans ?_
              rw [wtBetween_singleton_left H hpart (sc₂.dom_sub hy₂) Finset.sdiff_subset
                (by simp [hy₂])]
              have hcomm : ∑ x ∈ X, (#(edgeBetween H x y₂) : ℝ) =
                  ((∑ x ∈ X, #(edgeBetween H y₂ x) : ℕ) : ℝ) := by
                rw [Nat.cast_sum]
                exact Finset.sum_congr rfl fun x _ ↦ by rw [edgeBetween_comm]
              rw [hcomm]
              exact_mod_cast Finset.sum_le_sum_of_subset hsub
            have hnn_f := flowValue_nonneg (isNonnegFlow_filter (sc₂.phi_nn y₂ hy₂)
              fun pw ↦ decide (k ≤ pw.1.length - 1))
            calc (3 : ℝ) ^ k * ((b2 y₂ / (sc₂.inCap y₂ : ℝ)) *
                    flowValue ((sc₂.phi y₂).filter fun pw ↦ decide (k ≤ pw.1.length - 1)))
                = (b2 y₂ / (sc₂.inCap y₂ : ℝ)) *
                    ((3 : ℝ) ^ k * flowValue ((sc₂.phi y₂).filter
                      fun pw ↦ decide (k ≤ pw.1.length - 1))) := by ring
              _ ≤ ((wtBetween H {y₂} (π \ sc₂.dom) : ℝ) / (sc₂.inCap y₂ : ℝ)) *
                    flowExpWeight (sc₂.phi y₂) :=
                  mul_le_mul (div_le_div_of_nonneg_right hwt (Nat.cast_nonneg _)) h3le
                    (mul_nonneg h3_nn hnn_f)
                    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ (∑ u ∈ sc₁.tree.verts, (degM H u : ℝ)) + (∑ v ∈ sc₂.tree.verts, (degM H v : ℝ)) :=
          add_le_add sc₁.exp_bound sc₂.exp_bound
  exact ⟨hnn, hval, hcap, hstart, hwalk, hlong⟩

end BridgeFlows

end GridPairFlow

end Papers.arxiv_2407_07051.ExcludedGrid
