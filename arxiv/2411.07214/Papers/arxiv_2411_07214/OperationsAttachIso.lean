module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.OperationsAttachIdx

/-!
# Associated-Graph Isomorphisms for Edge Attachment (Section 8)

Constructs explicit graph isomorphisms for the associated graph `assocGraph (attachEdge H u v S)`
in both cases of Section 8 Theorem 8.3 of R. Vishnupriya and R. Rajkumar, "New matrices for
spectral hypergraph theory, I" (`arXiv:2411.07214v1`):

1. **Case (i)** (`{u, v} ∈ unifiedIndex H`):
   `assocGraph_attachEdge_iso_caseOne` establishes
   `pendantThree (assocGraph H) {u} {v} {u, v} ⊕g disjointK2Graph (attachK1Set u v S w₀) ≃g
    assocGraph (attachEdge H u v S)`.
2. **Case (ii)** (`{u, v} ∉ unifiedIndex H`):
   `assocGraph_attachEdge_iso_caseTwo` establishes
   `pendantTwo (assocGraph H) {u} {v} ⊕g disjointK2Graph (attachK2Set u v S w₀) ≃g
    assocGraph (attachEdge H u v S)`.

All results are proved under standard Lean axioms.

## Main declarations

- `assocGraph_attachEdge_iso_caseOne`, `assocGraph_attachEdge_iso_caseTwo`.
- Re-exported from `OperationsAttachIdx`: `disjointK2Graph`, `charpoly_disjointK2Graph`,
  `attachK1Set`, `attachK2Set`, `card_attachK1Set`, `card_attachK2Set`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 8 (`\label{sec8}`,
  lines 799--864): associated-graph decompositions `G_{H'} ≃ G_H^{(3)} ⊔ α₁ K_2` and
  `G_{H'} ≃ G_H^{(2)} ⊔ α₂ K_2`.

## Formalization Notes

None in the graph isomorphisms themselves; Theorem 8.3(i)--(ii) errata are proved in
`OperationsAttach.lean`.
-/

public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section8AttachIso

/-! ### 1. Disjointness Tagging on Subset Cases -/

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def attachTag {V W : Type*} (u v : V) (S : Finset W) (w₀ : W)
    [DecidableEq (V ⊕ W)] (Z : Finset (V ⊕ W)) : ℕ :=
  let _ := Classical.dec (∃ w : W, (.inr w : V ⊕ W) ∈ Z)
  if ¬ ∃ w : W, (.inr w : V ⊕ W) ∈ Z then 0
  else if (.inr w₀ : V ⊕ W) ∉ Z then 1
  else if Z = attachErase u v S u then 2
  else if Z = attachErase u v S v then 3
  else if Z = attachP₃ V S then 4
  else 5

private lemma attachTag_eq_zero {V W : Type*} (u v : V) (S : Finset W) (w₀ : W)
    [DecidableEq (V ⊕ W)] {Z : Finset (V ⊕ W)}
    (h : ¬ ∃ w : W, (.inr w : V ⊕ W) ∈ Z) :
    attachTag u v S w₀ Z = 0 := by
  dsimp only [attachTag]
  split_ifs
  rfl

private lemma attachTag_eq_one {V W : Type*} (u v : V) (S : Finset W) (w₀ : W)
    [DecidableEq (V ⊕ W)] {Z : Finset (V ⊕ W)}
    (h1 : ∃ w : W, (.inr w : V ⊕ W) ∈ Z) (h2 : (.inr w₀ : V ⊕ W) ∉ Z) :
    attachTag u v S w₀ Z = 1 := by
  dsimp only [attachTag]
  split_ifs
  rfl

private lemma attachTag_eq_two {V W : Type*} (u v : V) (S : Finset W) (w₀ : W)
    [DecidableEq (V ⊕ W)] {Z : Finset (V ⊕ W)}
    (h2 : (.inr w₀ : V ⊕ W) ∈ Z) (h3 : Z = attachErase u v S u) :
    attachTag u v S w₀ Z = 2 := by
  have _ : ∃ w : W, (.inr w : V ⊕ W) ∈ Z := ⟨w₀, h2⟩
  dsimp only [attachTag]
  split_ifs
  rfl

private lemma attachTag_eq_three {V W : Type*} (u v : V) (S : Finset W) (w₀ : W)
    [DecidableEq (V ⊕ W)] {Z : Finset (V ⊕ W)}
    (h2 : (.inr w₀ : V ⊕ W) ∈ Z) (h3 : Z ≠ attachErase u v S u)
    (h4 : Z = attachErase u v S v) :
    attachTag u v S w₀ Z = 3 := by
  have _ : ∃ w : W, (.inr w : V ⊕ W) ∈ Z := ⟨w₀, h2⟩
  dsimp only [attachTag]
  split_ifs
  rfl

private lemma attachTag_eq_four {V W : Type*} (u v : V) (S : Finset W) (w₀ : W)
    [DecidableEq (V ⊕ W)] {Z : Finset (V ⊕ W)}
    (h2 : (.inr w₀ : V ⊕ W) ∈ Z) (h3 : Z ≠ attachErase u v S u)
    (h4 : Z ≠ attachErase u v S v) (h5 : Z = attachP₃ V S) :
    attachTag u v S w₀ Z = 4 := by
  have _ : ∃ w : W, (.inr w : V ⊕ W) ∈ Z := ⟨w₀, h2⟩
  dsimp only [attachTag]
  split_ifs
  rfl

private lemma attachTag_eq_five {V W : Type*} (u v : V) (S : Finset W) (w₀ : W)
    [DecidableEq (V ⊕ W)] {Z : Finset (V ⊕ W)}
    (h2 : (.inr w₀ : V ⊕ W) ∈ Z) (h3 : Z ≠ attachErase u v S u)
    (h4 : Z ≠ attachErase u v S v) (h5 : Z ≠ attachP₃ V S) :
    attachTag u v S w₀ Z = 5 := by
  have _ : ∃ w : W, (.inr w : V ⊕ W) ∈ Z := ⟨w₀, h2⟩
  dsimp only [attachTag]
  split_ifs
  rfl

/-! ### 2. Case (i) Associated-Graph Isomorphism (`{u, v} ∈ unifiedIndex H`) -/

private noncomputable def attachCaseOneMap {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} {S : Finset W} {w₀ : W} (hw₀ : w₀ ∈ S) :
    (((unifiedIndex H ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ (attachK1Set u v S w₀ × Fin 2) →
      unifiedIndex (attachEdge H u v S)
  | .inl (.inl (.inl (.inl A))) =>
      ⟨A.1.map (attachInl V W), mem_unifiedIndex_attachEdge_inl H u v S A.2⟩
  | .inl (.inl (.inl (.inr ()))) =>
      ⟨attachErase u v S u, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        ⟨.inr w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩
        (attachErase_ssubset (inl_u_mem_attachX u v S))⟩
  | .inl (.inl (.inr ())) =>
      ⟨attachErase u v S v, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        ⟨.inr w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩
        (attachErase_ssubset (inl_v_mem_attachX u v S))⟩
  | .inl (.inr ()) =>
      ⟨attachP₃ V S, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        ⟨.inr w₀, mem_attachP₃_iff.mpr ⟨w₀, hw₀, rfl⟩⟩ (attachP₃_ssubset u v S)⟩
  | .inr (T, 0) =>
      ⟨T.1, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        ⟨.inr w₀, (mem_attachK1Set_iff.mp T.2).2.1⟩ (mem_attachK1Set_iff.mp T.2).1⟩
  | .inr (T, 1) =>
      ⟨attachCompl u v S T.1, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        (attachCompl_of_mem_k2 (mem_attachK2Set_of_mem_attachK1Set T.2)).1
        (attachCompl_of_mem_k2 (mem_attachK2Set_of_mem_attachK1Set T.2)).2.1⟩

private noncomputable def attachCaseOnePartner {V E W : Type*} (H : MultiHypergraph V E)
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) {S : Finset W} {w₀ : W}
    (hp : let _ := Classical.decEq V; ({u, v} : Finset V) ∈ unifiedIndex H) :
    (((unifiedIndex H ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ (attachK1Set u v S w₀ × Fin 2) →
      (((unifiedIndex H ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ (attachK1Set u v S w₀ × Fin 2)
  | .inl (.inl (.inl (.inl A))) => .inl (.inl (.inl (.inl A)))
  | .inl (.inl (.inl (.inr ()))) => .inl (.inl (.inl (.inl (singletonIndex H u hu))))
  | .inl (.inl (.inr ())) => .inl (.inl (.inl (.inl (singletonIndex H v hv))))
  | .inl (.inr ()) => .inl (.inl (.inl (.inl ⟨let _ := Classical.decEq V; {u, v}, hp⟩)))
  | .inr (T, 0) => .inr (T, 1)
  | .inr (T, 1) => .inr (T, 0)

private lemma attachCaseOneMap_injective {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} (huv : u ≠ v) {S : Finset W} {w₀ : W} (hw₀ : w₀ ∈ S) :
    Function.Injective (attachCaseOneMap (H := H) (u := u) (v := v) hw₀) := by
  classical
  have htag : ∀ x, attachTag u v S w₀
      ((attachCaseOneMap (H := H) (u := u) (v := v) hw₀ x).1) = match x with
      | .inl (.inl (.inl (.inl _))) => 0
      | .inr (_, 1) => 1
      | .inl (.inl (.inl (.inr ()))) => 2
      | .inl (.inl (.inr ())) => 3
      | .inl (.inr ()) => 4
      | .inr (_, 0) => 5 := by
    rintro ((((A | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨T, j⟩)
    · dsimp only [attachCaseOneMap]
      refine attachTag_eq_zero _ _ _ _ fun ⟨w, hw⟩ ↦ ?_
      rcases Finset.mem_map.mp hw with ⟨_, _, hcon⟩
      rw [attachInl_apply] at hcon
      exact Sum.inl_ne_inr hcon
    · exact attachTag_eq_two _ _ _ _
        (mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩) rfl
    · exact attachTag_eq_three _ _ _ _
        (mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩)
        (attachErase_ne_of_ne huv (inl_v_mem_attachX u v S)).symm rfl
    · exact attachTag_eq_four _ _ _ _ (mem_attachP₃_iff.mpr ⟨w₀, hw₀, rfl⟩)
        (attachErase_ne_attachP₃ huv (inl_v_mem_attachX u v S)).symm
        (attachErase_ne_attachP₃ huv.symm (inl_u_mem_attachX u v S)).symm rfl
    · rcases fin2_cases j with rfl | rfl
      · obtain ⟨_, hw0T, h1, h2, h3⟩ := mem_attachK1Set_iff.mp T.2
        exact attachTag_eq_five _ _ _ _ hw0T h1 h2 h3
      · obtain ⟨w, _, hwC⟩ := exists_inr_attachCompl_of_mem_k1 T.2
        exact attachTag_eq_one _ _ _ _ ⟨w, hwC⟩
          (attachCompl_of_mem_k2 (mem_attachK2Set_of_mem_attachK1Set T.2)).2.2
  rintro x y h
  have ht := congrArg (attachTag u v S w₀ ∘ Subtype.val) h
  dsimp only [Function.comp_def] at ht
  rw [htag x, htag y] at ht
  rcases x with ((((A₁ | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨T₁, j₁⟩) <;>
      rcases y with ((((A₂ | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨T₂, j₂⟩)
  · exact congrArg (fun A ↦ Sum.inl (Sum.inl (Sum.inl (Sum.inl A))))
      (Subtype.ext ((Finset.map_inj (f := attachInl V W)).mp (congrArg Subtype.val h)))
  · cases ht
  · cases ht
  · cases ht
  · rcases fin2_cases j₂ with rfl | rfl <;> cases ht
  · cases ht
  · rfl
  · cases ht
  · cases ht
  · rcases fin2_cases j₂ with rfl | rfl <;> cases ht
  · cases ht
  · cases ht
  · rfl
  · cases ht
  · rcases fin2_cases j₂ with rfl | rfl <;> cases ht
  · cases ht
  · cases ht
  · cases ht
  · rfl
  · rcases fin2_cases j₂ with rfl | rfl <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl <;>
        rcases fin2_cases j₂ with rfl | rfl
    · have h0 : T₁.1 = T₂.1 :=
        congrArg (fun Z : unifiedIndex (attachEdge H u v S) ↦ Z.1) h
      exact congrArg (fun T ↦ Sum.inr (T, 0)) (Subtype.ext h0)
    · cases ht
    · cases ht
    · have h0 : attachCompl u v S T₁.1 = attachCompl u v S T₂.1 := congrArg Subtype.val h
      have h2 := congrArg (attachCompl u v S) h0
      rw [attachCompl_attachCompl (mem_attachK1Set_iff.mp T₁.2).1.subset,
        attachCompl_attachCompl (mem_attachK1Set_iff.mp T₂.2).1.subset] at h2
      exact congrArg (fun T ↦ Sum.inr (T, 1)) (Subtype.ext h2)

private lemma attachCaseOneMap_surjective {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) {S : Finset W} {w₀ : W} (hw₀ : w₀ ∈ S)
    (hp : let _ := Classical.decEq V; ({u, v} : Finset V) ∈ unifiedIndex H) :
    Function.Surjective (attachCaseOneMap (H := H) (u := u) (v := v) hw₀) := by
  classical
  intro Z
  rcases unifiedIndex_attachEdge_mem_cases hu hv Z.2 with
      ⟨A, hA, hZ⟩ | hZpair | ⟨⟨w, hw, hwZ⟩, hZssub⟩
  · exact ⟨.inl (.inl (.inl (.inl ⟨A, hA⟩))), Subtype.ext hZ.symm⟩
  · rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hp hZpair
    exact ⟨.inl (.inl (.inl (.inl ⟨{u, v}, hp⟩))), Subtype.ext hZpair.symm⟩
  · by_cases h1 : Z.1 = attachErase u v S u
    · exact ⟨.inl (.inl (.inl (.inr ()))), Subtype.ext h1.symm⟩
    · by_cases h2 : Z.1 = attachErase u v S v
      · exact ⟨.inl (.inl (.inr ())), Subtype.ext h2.symm⟩
      · by_cases h3 : Z.1 = attachP₃ V S
        · exact ⟨.inl (.inr ()), Subtype.ext h3.symm⟩
        · by_cases hw0Z : (.inr w₀ : V ⊕ W) ∈ Z.1
          · exact ⟨.inr (⟨Z.1, mem_attachK1Set_iff.mpr ⟨hZssub, hw0Z, h1, h2, h3⟩⟩, 0), rfl⟩
          · have hC_ssub : attachCompl u v S Z.1 ⊂ attachX u v S := by
              rw [attachCompl_eq, Finset.ssubset_iff_subset_ne]
              exact ⟨Finset.sdiff_subset, fun heq ↦
                (Finset.mem_sdiff.mp (heq ▸ inr_mem_attachX u v hw)).2 hwZ⟩
            have hC_w0 : (.inr w₀ : V ⊕ W) ∈ attachCompl u v S Z.1 := by
              rw [attachCompl_eq, Finset.mem_sdiff]
              exact ⟨inr_mem_attachX u v hw₀, hw0Z⟩
            refine ⟨.inr (⟨attachCompl u v S Z.1, mem_attachK1Set_iff.mpr ⟨hC_ssub, hC_w0,
              fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩⟩, 1),
              Subtype.ext (attachCompl_attachCompl hZssub.subset)⟩
            · have hZ_eq : Z.1 = ({u} : Finset V).map (attachInl V W) := by
                rw [← attachCompl_attachCompl hZssub.subset, hc,
                  attachCompl_attachErase_eq_map (inl_u_mem_attachX u v S)]
              rcases Finset.mem_map.mp (hZ_eq ▸ hwZ) with ⟨_, _, hcon⟩
              rw [attachInl_apply] at hcon
              exact Sum.inl_ne_inr hcon
            · have hZ_eq : Z.1 = ({v} : Finset V).map (attachInl V W) := by
                rw [← attachCompl_attachCompl hZssub.subset, hc,
                  attachCompl_attachErase_eq_map (inl_v_mem_attachX u v S)]
              rcases Finset.mem_map.mp (hZ_eq ▸ hwZ) with ⟨_, _, hcon⟩
              rw [attachInl_apply] at hcon
              exact Sum.inl_ne_inr hcon
            · have hZ_eq : Z.1 = ({u, v} : Finset V).map (attachInl V W) := by
                rw [← attachCompl_attachCompl hZssub.subset, hc, attachCompl_attachP₃]
              rcases Finset.mem_map.mp (hZ_eq ▸ hwZ) with ⟨_, _, hcon⟩
              rw [attachInl_apply] at hcon
              exact Sum.inl_ne_inr hcon

/-- Associated-graph isomorphism for `attachEdge H u v S` when `{u, v} ∈ unifiedIndex H`:
`pendantThree (assocGraph H) {u} {v} {u, v} ⊕g disjointK2Graph (attachK1Set u v S w₀) ≃g
assocGraph (attachEdge H u v S)`. -/
noncomputable def assocGraph_attachEdge_iso_caseOne {V E W : Type*}
    (H : MultiHypergraph V E) {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    {S : Finset W} {w₀ : W} (hw₀ : w₀ ∈ S)
    (hp : let _ := Classical.decEq V; ({u, v} : Finset V) ∈ unifiedIndex H) :
    pendantThree (assocGraph H) (singletonIndex H u hu) (singletonIndex H v hv)
        ⟨let _ := Classical.decEq V; {u, v}, hp⟩ ⊕g
      disjointK2Graph (attachK1Set u v S w₀) ≃g assocGraph (attachEdge H u v S) where
  toEquiv := Equiv.ofBijective (attachCaseOneMap hw₀)
    ⟨attachCaseOneMap_injective huv hw₀, attachCaseOneMap_surjective hu hv hw₀ hp⟩
  map_rel_iff' {x y} := by
    classical
    let f := attachCaseOneMap (H := H) (u := u) (v := v) hw₀
    let G₁ := pendantThree (assocGraph H) (singletonIndex H u hu) (singletonIndex H v hv)
        ⟨let _ := Classical.decEq V; {u, v}, hp⟩ ⊕g disjointK2Graph (attachK1Set u v S w₀)
    let partner := attachCaseOnePartner H hu hv (S := S) (w₀ := w₀) hp
    change (assocGraph (attachEdge H u v S)).Adj (f x) (f y) ↔ G₁.Adj x y
    have hnon_old : ∀ z, (¬ ∃ A : unifiedIndex H, z = .inl (.inl (.inl (.inl A)))) →
        (∃ w : W, (.inr w : V ⊕ W) ∈ (f z).1) ∧ (f z).1 ⊆ attachX u v S ∧
          attachCompl u v S (f z).1 = (f (partner z)).1 ∧ ∀ y', G₁.Adj z y' ↔ y' = partner z := by
      rintro ((((A | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨T, j⟩) hnot
      · exact absurd ⟨A, rfl⟩ hnot
      · refine ⟨⟨w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩,
          (attachErase_ssubset (inl_u_mem_attachX u v S)).subset, ?_, ?_⟩
        · dsimp only [f, partner, attachCaseOneMap, attachCaseOnePartner]
          rw [attachCompl_attachErase_eq_map (inl_u_mem_attachX u v S), coe_singletonIndex]
        · intro y'
          rcases y' with y'' | ⟨T', j'⟩
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [SimpleGraph.sum_adj_inl, pendantThree_adj_inl_inl_inr_iff, Sum.inl.injEq,
              eq_comm]
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
            exact Sum.inl_ne_inr.symm
      · refine ⟨⟨w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩,
          (attachErase_ssubset (inl_v_mem_attachX u v S)).subset, ?_, ?_⟩
        · dsimp only [f, partner, attachCaseOneMap, attachCaseOnePartner]
          rw [attachCompl_attachErase_eq_map (inl_v_mem_attachX u v S), coe_singletonIndex]
        · intro y'
          rcases y' with y'' | ⟨T', j'⟩
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [SimpleGraph.sum_adj_inl, pendantThree_adj_inl_inr_iff, Sum.inl.injEq, eq_comm]
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
            exact Sum.inl_ne_inr.symm
      · refine ⟨⟨w₀, mem_attachP₃_iff.mpr ⟨w₀, hw₀, rfl⟩⟩,
          (attachP₃_ssubset u v S).subset, ?_, ?_⟩
        · dsimp only [f, partner, attachCaseOneMap, attachCaseOnePartner]
          rw [attachCompl_attachP₃, Subsingleton.elim (Classical.decEq V) inferInstance]
        · intro y'
          rcases y' with y'' | ⟨T', j'⟩
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [SimpleGraph.sum_adj_inl, pendantThree_adj_inr_iff, Sum.inl.injEq, eq_comm]
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
            exact Sum.inl_ne_inr.symm
      · rcases fin2_cases j with rfl | rfl
        · refine ⟨⟨w₀, (mem_attachK1Set_iff.mp T.2).2.1⟩, (mem_attachK1Set_iff.mp T.2).1.subset,
            rfl, ?_⟩
          intro y'
          rcases y' with y'' | ⟨T', j'⟩
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [SimpleGraph.adj_comm G₁,
              iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
            exact Sum.inr_ne_inl.symm
          · dsimp only [G₁, partner, attachCaseOnePartner]
            rw [SimpleGraph.sum_adj_inr, disjointK2Graph_adj_iff]
            rcases fin2_cases j' with rfl | rfl <;> simp [eq_comm]
        · obtain ⟨w, _, hw⟩ := exists_inr_attachCompl_of_mem_k1 T.2
          refine ⟨⟨w, hw⟩,
            (attachCompl_of_mem_k2 (mem_attachK2Set_of_mem_attachK1Set T.2)).2.1.subset, ?_, ?_⟩
          · dsimp only [f, partner, attachCaseOneMap, attachCaseOnePartner]
            exact attachCompl_attachCompl (mem_attachK1Set_iff.mp T.2).1.subset
          · intro y'
            rcases y' with y'' | ⟨T', j'⟩
            · dsimp only [G₁, partner, attachCaseOnePartner]
              rw [SimpleGraph.adj_comm G₁,
                iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
              exact Sum.inr_ne_inl.symm
            · dsimp only [G₁, partner, attachCaseOnePartner]
              rw [SimpleGraph.sum_adj_inr, disjointK2Graph_adj_iff]
              rcases fin2_cases j' with rfl | rfl <;> simp [eq_comm]
    have hstep : ∀ z (hz : ¬ ∃ A : unifiedIndex H, z = .inl (.inl (.inl (.inl A)))) w,
        (assocGraph (attachEdge H u v S)).Adj (f z) (f w) ↔ G₁.Adj z w := fun z hz w ↦ by
      obtain ⟨hwinr, hsub, hcomp, hG1⟩ := hnon_old z hz
      rw [assocGraph_adj_iff, partAdj_attachEdge_of_not_old u v (f z).2 (f w).2 hsub
        (Or.inl hwinr), hcomp, ← Subtype.ext_iff, (attachCaseOneMap_injective huv hw₀).eq_iff,
        hG1]
    by_cases hx : ∃ A : unifiedIndex H, x = .inl (.inl (.inl (.inl A)))
    · obtain ⟨A, rfl⟩ := hx
      by_cases hy : ∃ B : unifiedIndex H, y = .inl (.inl (.inl (.inl B)))
      · obtain ⟨B, rfl⟩ := hy
        dsimp only [f, G₁, attachCaseOneMap]
        rw [assocGraph_adj_iff, SimpleGraph.sum_adj_inl, pendantThree_adj_inl_inl,
          pendantTwo_adj_inl_inl, pendantOne_adj_inl_inl, assocGraph_adj_iff]
        exact partAdj_attachEdge_inl_inl u v ⟨w₀, hw₀⟩
      · rw [SimpleGraph.adj_comm (assocGraph _), SimpleGraph.adj_comm G₁]
        exact hstep y hy _
    · exact hstep x hx y

/-! ### 3. Case (ii) Associated-Graph Isomorphism (`{u, v} ∉ unifiedIndex H`) -/

private noncomputable def attachCaseTwoMap {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} {S : Finset W} {w₀ : W} (hw₀ : w₀ ∈ S) :
    ((unifiedIndex H ⊕ Unit) ⊕ Unit) ⊕ (attachK2Set u v S w₀ × Fin 2) →
      unifiedIndex (attachEdge H u v S)
  | .inl (.inl (.inl A)) =>
      ⟨A.1.map (attachInl V W), mem_unifiedIndex_attachEdge_inl H u v S A.2⟩
  | .inl (.inl (.inr ())) =>
      ⟨attachErase u v S u, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        ⟨.inr w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩
        (attachErase_ssubset (inl_u_mem_attachX u v S))⟩
  | .inl (.inr ()) =>
      ⟨attachErase u v S v, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        ⟨.inr w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩
        (attachErase_ssubset (inl_v_mem_attachX u v S))⟩
  | .inr (T, 0) =>
      ⟨T.1, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        ⟨.inr w₀, (mem_attachK2Set_iff.mp T.2).2.1⟩ (mem_attachK2Set_iff.mp T.2).1⟩
  | .inr (T, 1) =>
      ⟨attachCompl u v S T.1, mem_unifiedIndex_attachEdge_of_ssubset H u v S
        (attachCompl_of_mem_k2 T.2).1 (attachCompl_of_mem_k2 T.2).2.1⟩

private noncomputable def attachCaseTwoPartner {V E W : Type*} (H : MultiHypergraph V E)
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) {S : Finset W} {w₀ : W} :
    ((unifiedIndex H ⊕ Unit) ⊕ Unit) ⊕ (attachK2Set u v S w₀ × Fin 2) →
      ((unifiedIndex H ⊕ Unit) ⊕ Unit) ⊕ (attachK2Set u v S w₀ × Fin 2)
  | .inl (.inl (.inl A)) => .inl (.inl (.inl A))
  | .inl (.inl (.inr ())) => .inl (.inl (.inl (singletonIndex H u hu)))
  | .inl (.inr ()) => .inl (.inl (.inl (singletonIndex H v hv)))
  | .inr (T, 0) => .inr (T, 1)
  | .inr (T, 1) => .inr (T, 0)

private lemma attachCaseTwoMap_injective {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} (huv : u ≠ v) {S : Finset W} {w₀ : W} (hw₀ : w₀ ∈ S)
    (hnp : let _ := Classical.decEq V; ({u, v} : Finset V) ∉ unifiedIndex H) :
    Function.Injective (attachCaseTwoMap (H := H) (u := u) (v := v) hw₀) := by
  classical
  have htag : ∀ x, attachTag u v S w₀
      ((attachCaseTwoMap (H := H) (u := u) (v := v) hw₀ x).1) = match x with
      | .inl (.inl (.inl _)) => 0
      | .inr (T, 1) => if T.1 = attachP₃ V S then 0 else 1
      | .inl (.inl (.inr ())) => 2
      | .inl (.inr ()) => 3
      | .inr (T, 0) => if T.1 = attachP₃ V S then 4 else 5 := by
    rintro (((A | ⟨⟩) | ⟨⟩) | ⟨T, j⟩)
    · dsimp only [attachCaseTwoMap]
      refine attachTag_eq_zero _ _ _ _ fun ⟨w, hw⟩ ↦ ?_
      rcases Finset.mem_map.mp hw with ⟨_, _, hcon⟩
      rw [attachInl_apply] at hcon
      exact Sum.inl_ne_inr hcon
    · exact attachTag_eq_two _ _ _ _
        (mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩) rfl
    · exact attachTag_eq_three _ _ _ _
        (mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩)
        (attachErase_ne_of_ne huv (inl_v_mem_attachX u v S)).symm rfl
    · rcases fin2_cases j with rfl | rfl
      · obtain ⟨_, hw0T, h1, h2⟩ := mem_attachK2Set_iff.mp T.2
        dsimp only [attachCaseTwoMap]
        by_cases h3 : T.1 = attachP₃ V S
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
          exact attachTag_eq_four _ _ _ _ hw0T h1 h2 h3
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
          exact attachTag_eq_five _ _ _ _ hw0T h1 h2 h3
      · dsimp only [attachCaseTwoMap]
        by_cases h3 : T.1 = attachP₃ V S
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h, h3, attachCompl_attachP₃]
          refine attachTag_eq_zero _ _ _ _ fun ⟨w, hw⟩ ↦ ?_
          rcases Finset.mem_map.mp hw with ⟨_, _, hcon⟩
          rw [attachInl_apply] at hcon
          exact Sum.inl_ne_inr hcon
        · have hT1 : T.1 ∈ attachK1Set u v S w₀ :=
            mem_attachK1Set_iff_ne_and_mem_attachK2Set.mpr ⟨h3, T.2⟩
          obtain ⟨w, _, hwC⟩ := exists_inr_attachCompl_of_mem_k1 hT1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
          exact attachTag_eq_one _ _ _ _ ⟨w, hwC⟩ (attachCompl_of_mem_k2 T.2).2.2
  rintro x y h
  have ht := congrArg (attachTag u v S w₀ ∘ Subtype.val) h
  dsimp only [Function.comp_def] at ht
  rw [htag x, htag y] at ht
  rcases x with (((A₁ | ⟨⟩) | ⟨⟩) | ⟨T₁, j₁⟩) <;>
      rcases y with (((A₂ | ⟨⟩) | ⟨⟩) | ⟨T₂, j₂⟩)
  · exact congrArg (fun A ↦ Sum.inl (Sum.inl (Sum.inl A)))
      (Subtype.ext ((Finset.map_inj (f := attachInl V W)).mp (congrArg Subtype.val h)))
  · cases ht
  · cases ht
  · rcases fin2_cases j₂ with rfl | rfl
    · by_cases h3 : T₂.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
    · exact absurd (congrArg Subtype.val h).symm (attachK2_not_mem_inl_of_notMem S hnp T₂.2 A₁)
  · cases ht
  · rfl
  · cases ht
  · rcases fin2_cases j₂ with rfl | rfl
    · by_cases h3 : T₂.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
    · by_cases h3 : T₂.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
  · cases ht
  · cases ht
  · rfl
  · rcases fin2_cases j₂ with rfl | rfl
    · by_cases h3 : T₂.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
    · by_cases h3 : T₂.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl
    · by_cases h3 : T₁.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
    · exact absurd (congrArg Subtype.val h) (attachK2_not_mem_inl_of_notMem S hnp T₁.2 A₂)
  · rcases fin2_cases j₁ with rfl | rfl
    · by_cases h3 : T₁.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
    · by_cases h3 : T₁.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl
    · by_cases h3 : T₁.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
    · by_cases h3 : T₁.1 = attachP₃ V S <;> simp only [h3, ↓reduceIte] at ht <;> cases ht
  · rcases fin2_cases j₁ with rfl | rfl <;>
        rcases fin2_cases j₂ with rfl | rfl
    · have h0 : T₁.1 = T₂.1 :=
        congrArg (fun Z : unifiedIndex (attachEdge H u v S) ↦ Z.1) h
      exact congrArg (fun T ↦ Sum.inr (T, 0)) (Subtype.ext h0)
    · by_cases h1 : T₁.1 = attachP₃ V S <;> by_cases h2 : T₂.1 = attachP₃ V S <;>
        simp only [h1, h2, ↓reduceIte] at ht <;> cases ht
    · by_cases h1 : T₁.1 = attachP₃ V S <;> by_cases h2 : T₂.1 = attachP₃ V S <;>
        simp only [h1, h2, ↓reduceIte] at ht <;> cases ht
    · have h0 : attachCompl u v S T₁.1 = attachCompl u v S T₂.1 := congrArg Subtype.val h
      have h2 := congrArg (attachCompl u v S) h0
      rw [attachCompl_attachCompl (mem_attachK2Set_iff.mp T₁.2).1.subset,
        attachCompl_attachCompl (mem_attachK2Set_iff.mp T₂.2).1.subset] at h2
      exact congrArg (fun T ↦ Sum.inr (T, 1)) (Subtype.ext h2)

private lemma attachCaseTwoMap_surjective {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts) {S : Finset W}
    {w₀ : W} (hw₀ : w₀ ∈ S) :
    Function.Surjective (attachCaseTwoMap (H := H) (u := u) (v := v) hw₀) := by
  classical
  intro Z
  rcases unifiedIndex_attachEdge_mem_cases hu hv Z.2 with
      ⟨A, hA, hZ⟩ | hZpair | ⟨⟨w, hw, hwZ⟩, hZssub⟩
  · exact ⟨.inl (.inl (.inl ⟨A, hA⟩)), Subtype.ext hZ.symm⟩
  · rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hZpair
    refine ⟨.inr (⟨attachP₃ V S, attachP₃_mem_attachK2Set huv hw₀⟩, 1), Subtype.ext ?_⟩
    dsimp only [attachCaseTwoMap]
    rw [attachCompl_attachP₃, hZpair]
  · by_cases h1 : Z.1 = attachErase u v S u
    · exact ⟨.inl (.inl (.inr ())), Subtype.ext h1.symm⟩
    · by_cases h2 : Z.1 = attachErase u v S v
      · exact ⟨.inl (.inr ()), Subtype.ext h2.symm⟩
      · by_cases hw0Z : (.inr w₀ : V ⊕ W) ∈ Z.1
        · exact ⟨.inr (⟨Z.1, mem_attachK2Set_iff.mpr ⟨hZssub, hw0Z, h1, h2⟩⟩, 0), rfl⟩
        · have hC_ssub : attachCompl u v S Z.1 ⊂ attachX u v S := by
            rw [attachCompl_eq, Finset.ssubset_iff_subset_ne]
            exact ⟨Finset.sdiff_subset, fun heq ↦
              (Finset.mem_sdiff.mp (heq ▸ inr_mem_attachX u v hw)).2 hwZ⟩
          have hC_w0 : (.inr w₀ : V ⊕ W) ∈ attachCompl u v S Z.1 := by
            rw [attachCompl_eq, Finset.mem_sdiff]
            exact ⟨inr_mem_attachX u v hw₀, hw0Z⟩
          refine ⟨.inr (⟨attachCompl u v S Z.1, mem_attachK2Set_iff.mpr ⟨hC_ssub, hC_w0,
            fun hc ↦ ?_, fun hc ↦ ?_⟩⟩, 1),
            Subtype.ext (attachCompl_attachCompl hZssub.subset)⟩
          · have hZ_eq : Z.1 = ({u} : Finset V).map (attachInl V W) := by
              rw [← attachCompl_attachCompl hZssub.subset, hc,
                attachCompl_attachErase_eq_map (inl_u_mem_attachX u v S)]
            rcases Finset.mem_map.mp (hZ_eq ▸ hwZ) with ⟨_, _, hcon⟩
            rw [attachInl_apply] at hcon
            exact Sum.inl_ne_inr hcon
          · have hZ_eq : Z.1 = ({v} : Finset V).map (attachInl V W) := by
              rw [← attachCompl_attachCompl hZssub.subset, hc,
                attachCompl_attachErase_eq_map (inl_v_mem_attachX u v S)]
            rcases Finset.mem_map.mp (hZ_eq ▸ hwZ) with ⟨_, _, hcon⟩
            rw [attachInl_apply] at hcon
            exact Sum.inl_ne_inr hcon

/-- Associated-graph isomorphism for `attachEdge H u v S` when `{u, v} ∉ unifiedIndex H`:
`pendantTwo (assocGraph H) {u} {v} ⊕g disjointK2Graph (attachK2Set u v S w₀) ≃g
assocGraph (attachEdge H u v S)`. -/
noncomputable def assocGraph_attachEdge_iso_caseTwo {V E W : Type*}
    (H : MultiHypergraph V E) {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    {S : Finset W} {w₀ : W} (hw₀ : w₀ ∈ S)
    (hnp : let _ := Classical.decEq V; ({u, v} : Finset V) ∉ unifiedIndex H) :
    pendantTwo (assocGraph H) (singletonIndex H u hu) (singletonIndex H v hv) ⊕g
      disjointK2Graph (attachK2Set u v S w₀) ≃g assocGraph (attachEdge H u v S) where
  toEquiv := Equiv.ofBijective (attachCaseTwoMap hw₀)
    ⟨attachCaseTwoMap_injective huv hw₀ hnp, attachCaseTwoMap_surjective huv hu hv hw₀⟩
  map_rel_iff' {x y} := by
    classical
    let f := attachCaseTwoMap (H := H) (u := u) (v := v) hw₀
    let G₁ := pendantTwo (assocGraph H) (singletonIndex H u hu) (singletonIndex H v hv) ⊕g
      disjointK2Graph (attachK2Set u v S w₀)
    let partner := attachCaseTwoPartner H hu hv (S := S) (w₀ := w₀)
    change (assocGraph (attachEdge H u v S)).Adj (f x) (f y) ↔ G₁.Adj x y
    have hnon_old : ∀ z, (¬ ∃ A : unifiedIndex H, z = .inl (.inl (.inl A))) →
        ((∃ w : W, (.inr w : V ⊕ W) ∈ (f z).1) ∨
          (let _ := Classical.decEq V
           (f z).1 = ({u, v} : Finset V).map (attachInl V W) ∧
            ({u, v} : Finset V) ∉ unifiedIndex H)) ∧ (f z).1 ⊆ attachX u v S ∧
          attachCompl u v S (f z).1 = (f (partner z)).1 ∧ ∀ y', G₁.Adj z y' ↔ y' = partner z := by
      rintro (((A | ⟨⟩) | ⟨⟩) | ⟨T, j⟩) hnot
      · exact absurd ⟨A, rfl⟩ hnot
      · refine ⟨Or.inl ⟨w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩,
          (attachErase_ssubset (inl_u_mem_attachX u v S)).subset, ?_, ?_⟩
        · dsimp only [f, partner, attachCaseTwoMap, attachCaseTwoPartner]
          rw [attachCompl_attachErase_eq_map (inl_u_mem_attachX u v S), coe_singletonIndex]
        · intro y'
          rcases y' with y'' | ⟨T', j'⟩
          · dsimp only [G₁, partner, attachCaseTwoPartner]
            rw [SimpleGraph.sum_adj_inl, pendantTwo_adj_inl_inr_iff, Sum.inl.injEq, eq_comm]
          · dsimp only [G₁, partner, attachCaseTwoPartner]
            rw [iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
            exact Sum.inl_ne_inr.symm
      · refine ⟨Or.inl ⟨w₀, mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩,
          (attachErase_ssubset (inl_v_mem_attachX u v S)).subset, ?_, ?_⟩
        · dsimp only [f, partner, attachCaseTwoMap, attachCaseTwoPartner]
          rw [attachCompl_attachErase_eq_map (inl_v_mem_attachX u v S), coe_singletonIndex]
        · intro y'
          rcases y' with y'' | ⟨T', j'⟩
          · dsimp only [G₁, partner, attachCaseTwoPartner]
            rw [SimpleGraph.sum_adj_inl, pendantTwo_adj_inr_iff, Sum.inl.injEq, eq_comm]
          · dsimp only [G₁, partner, attachCaseTwoPartner]
            rw [iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
            exact Sum.inl_ne_inr.symm
      · rcases fin2_cases j with rfl | rfl
        · refine ⟨Or.inl ⟨w₀, (mem_attachK2Set_iff.mp T.2).2.1⟩,
            (mem_attachK2Set_iff.mp T.2).1.subset, rfl, ?_⟩
          intro y'
          rcases y' with y'' | ⟨T', j'⟩
          · dsimp only [G₁, partner, attachCaseTwoPartner]
            rw [SimpleGraph.adj_comm G₁,
              iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
            exact Sum.inr_ne_inl.symm
          · dsimp only [G₁, partner, attachCaseTwoPartner]
            rw [SimpleGraph.sum_adj_inr, disjointK2Graph_adj_iff]
            rcases fin2_cases j' with rfl | rfl <;> simp [eq_comm]
        · refine ⟨?_, (attachCompl_of_mem_k2 T.2).2.1.subset, ?_, ?_⟩
          · by_cases h3 : T.1 = attachP₃ V S
            · refine Or.inr ⟨?_, hnp⟩
              dsimp only [f, attachCaseTwoMap]
              rw [h3, attachCompl_attachP₃, Subsingleton.elim (Classical.decEq V) inferInstance]
            · have hT1 : T.1 ∈ attachK1Set u v S w₀ :=
                mem_attachK1Set_iff_ne_and_mem_attachK2Set.mpr ⟨h3, T.2⟩
              obtain ⟨w, _, hw⟩ := exists_inr_attachCompl_of_mem_k1 hT1
              exact Or.inl ⟨w, hw⟩
          · dsimp only [f, partner, attachCaseTwoMap, attachCaseTwoPartner]
            exact attachCompl_attachCompl (mem_attachK2Set_iff.mp T.2).1.subset
          · intro y'
            rcases y' with y'' | ⟨T', j'⟩
            · dsimp only [G₁, partner, attachCaseTwoPartner]
              rw [SimpleGraph.adj_comm G₁,
                iff_false_intro (SimpleGraph.not_adj_sum_inl_inr _ _), false_iff]
              exact Sum.inr_ne_inl.symm
            · dsimp only [G₁, partner, attachCaseTwoPartner]
              rw [SimpleGraph.sum_adj_inr, disjointK2Graph_adj_iff]
              rcases fin2_cases j' with rfl | rfl <;> simp [eq_comm]
    have hstep : ∀ z (hz : ¬ ∃ A : unifiedIndex H, z = .inl (.inl (.inl A))) w,
        (assocGraph (attachEdge H u v S)).Adj (f z) (f w) ↔ G₁.Adj z w := fun z hz w ↦ by
      obtain ⟨hcond, hsub, hcomp, hG1⟩ := hnon_old z hz
      rw [assocGraph_adj_iff, partAdj_attachEdge_of_not_old u v (f z).2 (f w).2 hsub hcond,
        hcomp, ← Subtype.ext_iff, (attachCaseTwoMap_injective huv hw₀ hnp).eq_iff, hG1]
    by_cases hx : ∃ A : unifiedIndex H, x = .inl (.inl (.inl A))
    · obtain ⟨A, rfl⟩ := hx
      by_cases hy : ∃ B : unifiedIndex H, y = .inl (.inl (.inl B))
      · obtain ⟨B, rfl⟩ := hy
        dsimp only [f, G₁, attachCaseTwoMap]
        rw [assocGraph_adj_iff, SimpleGraph.sum_adj_inl, pendantTwo_adj_inl_inl,
          pendantOne_adj_inl_inl, assocGraph_adj_iff]
        exact partAdj_attachEdge_inl_inl u v ⟨w₀, hw₀⟩
      · rw [SimpleGraph.adj_comm (assocGraph _), SimpleGraph.adj_comm G₁]
        exact hstep y hy _
    · exact hstep x hx y

end Section8AttachIso

end Papers.arxiv_2411_07214
