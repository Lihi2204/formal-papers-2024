module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Kenneth Langedal,
   Christian Schulz, "Accelerating Reductions Using Graph Neural Networks and a New Concurrent
   Local Search for the Maximum Weight Independent Set Problem", arXiv:2412.14198 (v2),
   https://arxiv.org/abs/2412.14198v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14198.Defs

/-!
# Twin and Almost-Twin Data Reductions for MWIS (`arXiv:2412.14198v2`)

Section 4.1 twin-based MWIS reductions (`41_reduction_rules.tex`, lines 19–27, 66–120;
`tikz/extendedTwin.tex`), proved on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Degree-3 Twin (`red:twin`) & Extended Twin Cases 1 & 3 (`red:e_twin`)**:
  `exists_isMaxWeightIndepSet_subset_pair_of_twin`, `maxIndepWeight_eq_extendedTwinInclude_add`,
  `isMaxWeightIndepSet_extendedTwinInclude`, `maxIndepWeight_eq_twinDegreeThreeInclude_add`,
  `isMaxWeightIndepSet_twinDegreeThreeInclude`, `maxIndepWeight_eq_twinDegreeThreeFold_add`,
  `twinPairFoldGraph`, `twinPairFoldWeight`, `twinPairFoldReconstruct`,
  `maxIndepWeight_eq_twinPairFoldGraph`, `isMaxWeightIndepSet_twinPairFoldReconstruct`.
- **Extended Twin Case 2 repair, agreement & counterexample (`red:e_twin`)**:
  `extendedTwinFoldGraph`, `extendedTwinFoldWeight`, `hasPositiveWeights_extendedTwinFoldWeight`,
  `extendedTwinFoldReconstruct`, `maxIndepWeight_eq_extendedTwinFoldGraph_add`,
  `isMaxWeightIndepSet_extendedTwinFoldReconstruct`, `extendedTwinLiteralFoldGraph`,
  `extendedTwinFoldGraph_adj_iff_externalNeighborSet_of_eq`,
  `extendedTwinFoldGraph_eq_literal_of_coe_eq_neighborSet`, `twinCase2CounterexampleGraph`,
  `twinCase2CounterexampleWeight`, `twinCase2Counterexample_discrepancy`.
- **Almost Twin (`red:a_twin`), Remark & Figure 1 (`tikz/extendedTwin.tex`)**:
  `maxIndepWeight_induce_le_iff`, `exists_isMaxWeightIndepSet_mem_of_almostTwinInduce`,
  `maxIndepWeight_eq_almostTwinInduce_add`, `isMaxWeightIndepSet_almostTwinInduce`,
  `maxIndepWeight_eq_almostTwin_add`, `isMaxWeightIndepSet_almostTwin`, `almostTwinFig1Graph`,
  `almostTwinFig1Weight`, `almostTwinFig1_verification`.

## Source correspondence

- `tex_subfiles/41_reduction_rules.tex`: Reduction `red:twin`
  (lines 19–27), Reduction `red:e_twin` (lines 68–96), Reduction `red:a_twin` and Remarks
  (lines 98–120), plus `tikz/extendedTwin.tex`.

## Formalization notes

- In `red:e_twin` Case 2 (`41_reduction_rules.tex`, lines 73–74 & proof lines 83–95), literal
  $N(v') = N(N[\{u, v\}])$ can over-constrain $v'$ when $\mathcal{I}_{N(v)} \subsetneq N(v)$
  (`twinCase2Counterexample_discrepancy`); joining $v'$ to neighbors of $\mathcal{I}_{N(v)}$
  (`extendedTwinFoldGraph`) is exact and agrees with literal $N(N[\{u, v\}])$ when
  $\mathcal{I}_{N(v)} = N(v)$ (`extendedTwinFoldGraph_eq_literal_of_coe_eq_neighborSet`).
-/

public section
namespace Papers.arxiv_2412_14198
open SimpleGraph
variable {V : Type*}

/-! ### 1. Shared Folding Helpers and Extended Twin Case 1 (Inclusion) -/

/-- Residual vertices outside `G.setClosedNeighborSet {u, v}`. -/
abbrev TwinClosedResidual (G : SimpleGraph V) (u v : V) : Type _ :=
  {x : V // x ∉ G.setClosedNeighborSet ({u, v} : Set V)}
/-- Residual vertices distinct from both `u` and `v`. -/
abbrev TwinPairResidual (V : Type*) (u v : V) : Type _ := {x : V // x ≠ u ∧ x ≠ v}
private def optionFoldGraph {P : V → Prop} (G : SimpleGraph V) (adjNone : {x : V // P x} → Prop) :
    SimpleGraph (Option {x : V // P x}) where
  Adj | none, none => False | none, some x | some x, none => adjNone x
      | some x, some y => G.Adj x.1 y.1
  symm.symm | none, none, h | none, some _, h | some _, none, h => h | some _, some _, h => h.symm
  loopless.irrefl | none, h => h | some x, h => G.loopless.irrefl x.1 h
/-- Residual `V`-vertices belonging to a finset `I'` in a folded `Option` graph. -/
def optionResiduals {P : V → Prop} (I' : Finset (Option {x : V // P x})) : Finset V :=
  I'.filterMap (Option.map Subtype.val) fun a₁ a₂ _ h₁ h₂ ↦ by
    rcases a₁ with _ | x₁ <;> rcases a₂ with _ | x₂ <;> simp at h₁ h₂
    exact congrArg some (Subtype.ext (h₁.trans h₂.symm))
@[simp] lemma mem_optionResiduals {P : V → Prop} {I' : Finset (Option {x : V // P x})} {y : V} :
    y ∈ optionResiduals I' ↔ ∃ x : {x : V // P x}, some x ∈ I' ∧ x.1 = y := by
  simp only [optionResiduals, Finset.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, ha, x, hox, hxy⟩ ↦ ⟨x, hox ▸ ha, hxy⟩, fun ⟨x, hx, e⟩ ↦ ⟨some x, hx, x, rfl, e⟩⟩
private lemma isIndepSet_optionResiduals {P : V → Prop} {G : SimpleGraph V}
    {adjNone : {x : V // P x} → Prop} {I' : Finset (Option {x : V // P x})}
    (hI' : (optionFoldGraph G adjNone).IsIndepSet (I' : Set _)) :
    G.IsIndepSet (optionResiduals I' : Set V) := fun _ ha _ hb hab hadj ↦ by
  obtain ⟨x, hx, rfl⟩ := mem_optionResiduals.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_optionResiduals.mp hb
  exact hI' hx hy (fun h ↦ hab (by cases h; rfl)) hadj
private lemma vertexWeight_optionResiduals_of_none_notMem {P : V → Prop} (ω : V → ℝ) (c : ℝ)
    {I' : Finset (Option {x : V // P x})} (hno : none ∉ I') :
    vertexSetWeight (fun o : Option {x : V // P x} ↦ o.elim c (fun x ↦ ω x.1)) I' =
      vertexSetWeight ω (optionResiduals I') := by
  classical
  let f : {x : V // P x} ↪ Option {x : V // P x} := ⟨some, Option.some_injective _⟩
  have hI' : I' = (I'.preimage f f.injective.injOn).map f :=
    Finset.ext fun | none => by simp [f, hno] | some _ => by simp [f]
  nth_rw 1 [hI']; rw [show optionResiduals I' = (I'.preimage f f.injective.injOn).map
    ⟨Subtype.val, Subtype.val_injective⟩ by ext; simp [f], vertexSetWeight_map, vertexSetWeight_map]
  rfl
private lemma vertexWeight_optionResiduals_of_none_mem {P : V → Prop} (ω : V → ℝ) (c : ℝ)
    {I' : Finset (Option {x : V // P x})} (hmem : none ∈ I') :
    vertexSetWeight (fun o : Option {x : V // P x} ↦ o.elim c (fun x ↦ ω x.1)) I' =
      c + vertexSetWeight ω (optionResiduals I') := by
  classical
  rw [← add_vertexSetWeight_erase _ hmem, vertexWeight_optionResiduals_of_none_notMem ω c
    (Finset.notMem_erase _ _), show optionResiduals (I'.erase none) = optionResiduals I' from
      Finset.ext fun _ ↦ by simp]; rfl
private lemma optionFoldGraph_maxIndepWeight_add [Fintype V] {P : V → Prop}
    [Fintype {x : V // P x}] [DecidablePred P] {G : SimpleGraph V}
    (adjNone : {x : V // P x} → Prop) (ω : V → ℝ) (c d : ℝ)
    (hup : ∀ I : Finset V, G.IsIndepSet (I : Set V) → vertexSetWeight ω (I.filter fun x ↦ ¬ P x) ≤ d
      ∨ ((∀ x : {x : V // P x}, x.1 ∈ I → ¬ adjNone x) ∧
        vertexSetWeight ω (I.filter fun x ↦ ¬ P x) ≤ c + d))
    (hlow : ∀ I' : Finset (Option {x : V // P x}), (optionFoldGraph G adjNone).IsIndepSet
      (I' : Set _) → ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
        vertexSetWeight ω I = vertexSetWeight (fun o ↦ o.elim c (fun x ↦ ω x.1)) I' + d) :
    G.maxIndepWeight ω = (optionFoldGraph G adjNone).maxIndepWeight
      (fun o ↦ o.elim c (fun x ↦ ω x.1)) + d := by
  classical
  let w' : Option {x : V // P x} → ℝ := fun o ↦ o.elim c (fun x ↦ ω x.1); refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hImax⟩ := G.exists_isMaxWeightIndepSet ω; rw [← hImax]
    let I'R : Finset (Option {x : V // P x}) := (@Finset.filter {x : V // P x} (fun x ↦ x.1 ∈ I)
      (Classical.decPred _) Finset.univ).map ⟨some, Option.some_injective _⟩
    have hmem (x : {x : V // P x}) : some x ∈ I'R ↔ x.1 ∈ I := by simp [I'R]
    have hno : none ∉ I'R := by simp [I'R]
    have hind : (optionFoldGraph G adjNone).IsIndepSet (I'R : Set _) := fun
      | none, ha, _, _, _, _ => (hno ha).elim | some _, _, none, hb, _, _ => (hno hb).elim
      | some x, ha, some y, hb, hab, hadj => hI.isIndepSet ((hmem x).mp ha) ((hmem y).mp hb)
          (fun e ↦ hab (congrArg some (Subtype.ext e))) hadj
    have hwt : vertexSetWeight w' I'R = vertexSetWeight ω (I.filter P) := by
      rw [vertexWeight_optionResiduals_of_none_notMem ω c hno]; congr 1; ext z; simp [hmem]
    have hsplit : vertexSetWeight ω (I.filter P) + vertexSetWeight ω (I.filter fun x ↦ ¬ P x) =
        vertexSetWeight ω I := by
      simp only [vertexSetWeight_def]; exact Finset.sum_filter_add_sum_filter_not I P ω
    rcases hup I hI.isIndepSet with hle | ⟨hnadj, hle⟩
    · have ha := vertexSetWeight_le_maxIndepWeight hind (ω := w'); dsimp only [w'] at ha; linarith
    · have hind' : (optionFoldGraph G adjNone).IsIndepSet
          ((insert none I'R : Finset _) : Set _) := by
        rw [Finset.coe_insert]
        exact (((optionFoldGraph G adjNone).isFreeVertex_iff_not_mem_and_not_adj hind none).mpr
          ⟨hno, fun | none, _, h => h | some x, ho, h => hnadj x ((hmem x).mp ho) h⟩).2
      have hb := vertexSetWeight_le_maxIndepWeight hind' (ω := w')
      rw [vertexSetWeight_insert _ hno, show w' none = c from rfl, hwt] at hb; dsimp only [w'] at hb
      linarith
  · obtain ⟨I', hI', hI'max⟩ := (optionFoldGraph G adjNone).exists_isMaxWeightIndepSet w'
    obtain ⟨I, hI, hwt⟩ := hlow I' hI'.isIndepSet; rw [← hI'max, ← hwt]
    exact vertexSetWeight_le_maxIndepWeight hI
private lemma vertexWeight_pair {a b : V} [DecidableEq V] (ω : V → ℝ) (hab : a ≠ b) :
    vertexSetWeight ω ({a, b} : Finset V) = ω a + ω b := by
  rw [vertexSetWeight_insert _ (Finset.notMem_singleton.mpr hab), vertexSetWeight_singleton]
private lemma isIndepSet_pair {G : SimpleGraph V} {a b : V} [DecidableEq V] (hn : ¬ G.Adj a b) :
    G.IsIndepSet (({a, b} : Finset V) : Set V) := fun _ ha _ hb hab h ↦ by
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact hab rfl | exact hn h | exact hn h.symm
private lemma isIndepSet_union [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : G.IsIndepSet ((A ∪ B : Finset V) : Set V) :=
  fun x hx y hy hxy hadj ↦ by
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    exacts [hA hx hy hxy hadj, hAB x hx y hy hadj, hAB y hy x hx hadj.symm, hB hx hy hxy hadj]
private lemma optionResiduals_union_spec [DecidableEq V] {P : V → Prop} {G : SimpleGraph V}
    {adjNone : {x : V // P x} → Prop} {ω : V → ℝ} {I' : Finset (Option {x : V // P x})}
    (hI' : (optionFoldGraph G adjNone).IsIndepSet (I' : Set _)) {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hdisj : ∀ z ∈ A, ¬ P z)
    (hnadj : ∀ x : {x : V // P x}, some x ∈ I' → ∀ b ∈ A, ¬ G.Adj x.1 b) :
    G.IsIndepSet ((optionResiduals I' ∪ A : Finset V) : Set V) ∧ vertexSetWeight ω
      (optionResiduals I' ∪ A) = vertexSetWeight ω (optionResiduals I') + vertexSetWeight ω A :=
  ⟨isIndepSet_union (isIndepSet_optionResiduals hI') hA fun _ ha b hb hadj ↦
      let ⟨x, hx, e⟩ := mem_optionResiduals.mp ha; hnadj x hx b hb (e ▸ hadj),
    vertexSetWeight_union_disjoint ω (Finset.disjoint_right.mpr fun z hzA hzR ↦
      let ⟨x, _, e⟩ := mem_optionResiduals.mp hzR; hdisj z hzA (e ▸ x.2))⟩
private lemma mem_setClosedNeighborSet_pair_of_neighborSet_eq {G : SimpleGraph V} {u v x : V}
    (hN : G.neighborSet u = G.neighborSet v) : x ∈ G.setClosedNeighborSet ({u, v} : Set V) ↔
      x = u ∨ x = v ∨ G.Adj v x := by
  simp only [mem_setClosedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, show G.Adj u x ↔ G.Adj v x from Set.ext_iff.mp hN x]; tauto
/-- Bounding `(G.induce S).maxIndepWeight` via independent finsets of `G` in `S`. -/
theorem maxIndepWeight_induce_le_iff {G : SimpleGraph V} {ω : V → ℝ} {S : Set V} [Fintype S]
    {C : ℝ} : (G.induce S).maxIndepWeight (ω ∘ Subtype.val) ≤ C ↔
      ∀ K : Finset V, (K : Set V) ⊆ S → G.IsIndepSet (K : Set V) → vertexSetWeight ω K ≤ C := by
  classical
  refine ⟨fun hle K hKS hKind ↦ ?_, fun hbound ↦ ?_⟩
  · let K' : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ K
    have hmap : K'.map ⟨Subtype.val, Subtype.val_injective⟩ = K :=
      Finset.ext fun x ↦ by simpa [K'] using fun hx ↦ hKS hx
    rw [← hmap, vertexSetWeight_map]
    exact (vertexSetWeight_le_maxIndepWeight fun a ha b hb hab hadj ↦ hKind
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (hab ∘ Subtype.ext) hadj).trans hle
  · obtain ⟨K', hK', hmax⟩ := (G.induce S).exists_isMaxWeightIndepSet (ω ∘ Subtype.val)
    rw [← hmax, show vertexSetWeight (ω ∘ Subtype.val) K' = vertexSetWeight ω
      (K'.map ⟨Subtype.val, Subtype.val_injective⟩) by rw [vertexSetWeight_map]; rfl]
    exact hbound _ (by rw [Finset.coe_map]; rintro _ ⟨a, _, rfl⟩; exact a.2) <| by
      rw [Finset.coe_map]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hK'.isIndepSet ha hb (hab ∘ congrArg Subtype.val) hadj
private lemma insert_free_mwis [DecidableEq V] {G : SimpleGraph V} {ω : V → ℝ} {w : V}
    {I : Finset V} (hI : G.IsMaxWeightIndepSet ω I) (hw : w ∉ I) (hωw : 0 ≤ ω w)
    (hnadj : ∀ z ∈ I, ¬ G.Adj w z) : G.IsMaxWeightIndepSet ω (insert w I) :=
  ⟨Finset.coe_insert w I ▸ ((G.isFreeVertex_iff_not_mem_and_not_adj hI.isIndepSet w).mpr
    ⟨hw, hnadj⟩).2,
    fun L hL ↦ (hI.maximum L hL).trans (by rw [vertexSetWeight_insert ω hw]; linarith)⟩
/-- **Almost Twin — Remark existence** (`41_reduction_rules.tex`, lines 105–111). -/
theorem exists_isMaxWeightIndepSet_mem_of_almostTwinInduce [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} [Fintype (G.neighborSet v)] (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hle : (G.induce (G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) ≤ ω u + ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ u ∈ I := by
  classical
  have : Fintype V := Fintype.ofFinite _; obtain ⟨I, hI, _⟩ := G.exists_isMaxWeightIndepSet ω
  by_cases huI : u ∈ I; · exact ⟨I, hI, huI⟩
  by_cases hvI : v ∈ I; · exact ⟨insert u I, insert_free_mwis hI huI (hω u)
    (fun z hz hadj ↦ hI.isIndepSet hvI hz (fun e ↦ hnadj (e ▸ hadj)) (hsub hadj)), by simp⟩
  let K : Finset V := I.filter (G.Adj v)
  have hKwt := (maxIndepWeight_induce_le_iff.mp hle) K (fun z hz ↦ (Finset.mem_filter.mp
    (Finset.mem_coe.mp hz)).2) (hI.isIndepSet.mono (Finset.coe_subset.mpr <| by simp [K]))
  have hJind : G.IsIndepSet (((I \ K) ∪ {u, v} : Finset V) : Set V) :=
    isIndepSet_union (hI.isIndepSet.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
      (isIndepSet_pair hnadj) fun _ ha b hb hadj ↦ (Finset.mem_sdiff.mp ha).2 <|
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, (Finset.mem_insert.mp hb).elim
          (fun e ↦ hsub (e ▸ hadj.symm)) (fun e ↦ Finset.mem_singleton.mp e ▸ hadj.symm)⟩
  refine ⟨(I \ K) ∪ {u, v}, ⟨hJind, fun L hL ↦ (hI.maximum L hL).trans ?_⟩, by simp⟩
  rw [vertexSetWeight_union_disjoint ω (Finset.disjoint_right.mpr fun z hz hzIK ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;>
        [exact huI (Finset.mem_sdiff.mp hzIK).1; exact hvI (Finset.mem_sdiff.mp hzIK).1]),
    vertexSetWeight_sdiff ω (Finset.filter_subset _ _), vertexWeight_pair ω huv]; linarith
/-- **Extended Twin — Case 1 existence** (`41_reduction_rules.tex`, lines 71–72, 81). -/
theorem exists_isMaxWeightIndepSet_subset_pair_of_twin [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} [Fintype (G.neighborSet v)] (huv : u ≠ v)
    (hN : G.neighborSet u = G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hle : (G.induce (G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) ≤ ω u + ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ ({u, v} : Finset V) ⊆ I := by
  obtain ⟨I, hI, huI⟩ := exists_isMaxWeightIndepSet_mem_of_almostTwinInduce huv
    (not_adj_of_neighborSet_eq hN) hN.le hω hle
  by_cases hvI : v ∈ I; · exact ⟨I, hI, by simp [Finset.insert_subset_iff, huI, hvI]⟩
  refine ⟨insert v I, insert_free_mwis hI hvI (hω v) fun z hz hadj ↦ hI.isIndepSet huI hz
    (G.ne_of_adj ((Set.ext_iff.mp hN z).mpr hadj)) ((Set.ext_iff.mp hN z).mpr hadj),
    by simp [Finset.insert_subset_iff, huI]⟩
/-- **Extended Twin — Case 1 offset** (`red:e_twin`, `41_reduction_rules.tex`, lines 71–72). -/
theorem maxIndepWeight_eq_extendedTwinInclude_add [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} [Fintype (G.neighborSet v)] [Fintype (TwinClosedResidual G u v)] (huv : u ≠ v)
    (hN : G.neighborSet u = G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hle : (G.induce (G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) ≤ ω u + ω v) :
    G.maxIndepWeight ω = (G.induceCompl (G.setClosedNeighborSet
      ({u, v} : Set V))).maxIndepWeight (ω ∘ Subtype.val) + ω u + ω v := by
  classical
  have : Fintype {x : V // x ∉ G.setClosedNeighborSet (({u, v} : Finset V) : Set V)} :=
    Fintype.ofFinite _
  let hiso : G.induceCompl (G.setClosedNeighborSet (({u, v} : Finset V) : Set V)) ≃g
      G.induceCompl (G.setClosedNeighborSet ({u, v} : Set V)) :=
    ⟨Equiv.subtypeEquivRight (by simp), Iff.rfl⟩
  rw [maxIndepWeight_eq_deleteSetClosedNeighborhood_add_of_exists_subset
      (isIndepSet_pair (not_adj_of_neighborSet_eq hN))
      (exists_isMaxWeightIndepSet_subset_pair_of_twin huv hN hω hle),
    ← show (ω ∘ Subtype.val) ∘ hiso = ω ∘ Subtype.val from rfl,
    ← hiso.maxIndepWeight_eq (ω ∘ Subtype.val), vertexWeight_pair ω huv]; ring
/-- **Extended Twin — Case 1 reconstruction** (`red:e_twin`, `41_reduction_rules.tex`, 72). -/
theorem isMaxWeightIndepSet_extendedTwinInclude [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} [Fintype (G.neighborSet v)] (huv : u ≠ v)
    (hN : G.neighborSet u = G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hle : (G.induce (G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) ≤ ω u + ω v)
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (({u, v} : Finset V) : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet
      (({u, v} : Finset V) : Set V))).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeFinset {u, v} I') :=
  isMaxWeightIndepSet_reconstructIncludeFinset_of_exists_subset
    (isIndepSet_pair (not_adj_of_neighborSet_eq hN))
    (exists_isMaxWeightIndepSet_subset_pair_of_twin huv hN hω hle) hI'

/-! ### 2. Extended Twin Case 2: Repaired Neighborhood Folding, Agreement & Counterexample -/

/-- Repaired reduced graph for **Extended Twin — Case 2** (`red:e_twin`, lines 73–74). -/
def extendedTwinFoldGraph (G : SimpleGraph V) (u v : V) (I_Nv : Finset V) : SimpleGraph
    (Option (TwinClosedResidual G u v)) := optionFoldGraph G fun x ↦ ∃ w ∈ I_Nv, G.Adj x.1 w
@[simp] lemma extendedTwinFoldGraph_adj_none_some (G : SimpleGraph V) (u v : V) (I_Nv : Finset V)
    (x : TwinClosedResidual G u v) :
    (extendedTwinFoldGraph G u v I_Nv).Adj none (some x) ↔ ∃ w ∈ I_Nv, G.Adj x.1 w := by rfl
@[simp] lemma extendedTwinFoldGraph_adj_some_none (G : SimpleGraph V) (u v : V) (I_Nv : Finset V)
    (x : TwinClosedResidual G u v) :
    (extendedTwinFoldGraph G u v I_Nv).Adj (some x) none ↔ ∃ w ∈ I_Nv, G.Adj x.1 w := by rfl
@[simp] lemma extendedTwinFoldGraph_adj_some_some (G : SimpleGraph V) (u v : V) (I_Nv : Finset V)
    (x y : TwinClosedResidual G u v) :
    (extendedTwinFoldGraph G u v I_Nv).Adj (some x) (some y) ↔ G.Adj x.1 y.1 := by rfl
/-- Vertex weights on `extendedTwinFoldGraph`: `ω(I_Nv) - ω u - ω v` on `none`, `ω x.1` else. -/
def extendedTwinFoldWeight {G : SimpleGraph V} (ω : V → ℝ) (u v : V) (I_Nv : Finset V)
    (o : Option (TwinClosedResidual G u v)) : ℝ :=
  o.elim (vertexSetWeight ω I_Nv - ω u - ω v) (fun x ↦ ω x.1)
lemma extendedTwinFoldWeight_def {G : SimpleGraph V} (ω : V → ℝ) (u v : V) (I_Nv : Finset V)
    (o : Option (TwinClosedResidual G u v)) : extendedTwinFoldWeight ω u v I_Nv o =
      o.elim (vertexSetWeight ω I_Nv - ω u - ω v) (fun x ↦ ω x.1) := by rfl
@[simp] lemma extendedTwinFoldWeight_none {G : SimpleGraph V} (ω : V → ℝ) (u v : V)
    (I_Nv : Finset V) :
    extendedTwinFoldWeight ω u v I_Nv (G := G) none = vertexSetWeight ω I_Nv - ω u - ω v := by rfl
@[simp] lemma extendedTwinFoldWeight_some {G : SimpleGraph V} (ω : V → ℝ) (u v : V)
    (I_Nv : Finset V) (x : TwinClosedResidual G u v) :
    extendedTwinFoldWeight ω u v I_Nv (some x) = ω x.1 := by rfl
/-- Under `HasPositiveWeights ω` and `ω u + ω v < ω(I_Nv)`, folded weights remain positive. -/
theorem hasPositiveWeights_extendedTwinFoldWeight {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    {I_Nv : Finset V} (hω : HasPositiveWeights ω) (hlt : ω u + ω v < vertexSetWeight ω I_Nv) :
    HasPositiveWeights (extendedTwinFoldWeight ω u v I_Nv (G := G)) :=
  (hasPositiveWeights_iff _).mpr fun
    | none => by simp; linarith | some x => (hasPositiveWeights_iff _).mp hω x.1
/-- Reconstruction map for **Extended Twin — Case 2** (`41_reduction_rules.tex`, line 74). -/
def extendedTwinFoldReconstruct [DecidableEq V] {G : SimpleGraph V} (u v : V) (I_Nv : Finset V)
    (I' : Finset (Option (TwinClosedResidual G u v))) : Finset V :=
  if none ∈ I' then optionResiduals I' ∪ I_Nv else optionResiduals I' ∪ {u, v}
lemma extendedTwinFoldReconstruct_def [DecidableEq V] {G : SimpleGraph V} (u v : V)
    (I_Nv : Finset V) (I' : Finset (Option (TwinClosedResidual G u v))) :
    extendedTwinFoldReconstruct u v I_Nv I' =
      if none ∈ I' then optionResiduals I' ∪ I_Nv else optionResiduals I' ∪ {u, v} := by rfl
private lemma extendedTwinFoldReconstruct_spec [DecidableEq V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} {I_Nv : Finset V} (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v)
    (hsub : (I_Nv : Set V) ⊆ G.neighborSet v) (hind : G.IsIndepSet (I_Nv : Set V))
    {I' : Finset (Option (TwinClosedResidual G u v))}
    (hI' : (extendedTwinFoldGraph G u v I_Nv).IsIndepSet (I' : Set _)) :
    G.IsIndepSet (extendedTwinFoldReconstruct u v I_Nv I' : Set V) ∧ vertexSetWeight ω
      (extendedTwinFoldReconstruct u v I_Nv I') =
        vertexSetWeight (extendedTwinFoldWeight ω u v I_Nv) I' + ω u + ω v := by
  by_cases hmem : none ∈ I' <;> simp only [extendedTwinFoldReconstruct, hmem, ↓reduceIte]
  · obtain ⟨hi, hw⟩ := optionResiduals_union_spec (ω := ω) hI' hind (fun z hz hp ↦ hp
      ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨v, by simp, hsub hz⟩)))
      (fun x hx b hb hadj ↦ hI' hx hmem (by simp) ⟨b, hb, hadj⟩)
    rw [hw]; unfold extendedTwinFoldWeight
    rw [vertexWeight_optionResiduals_of_none_mem ω _ hmem]; exact ⟨hi, by ring⟩
  · obtain ⟨hi, hw⟩ := optionResiduals_union_spec (ω := ω) hI' (isIndepSet_pair
      (not_adj_of_neighborSet_eq hN)) (fun z hz hp ↦ hp ((G.mem_setClosedNeighborSet _ _).mpr
      (Or.inl (by simpa using hz)))) fun x _ b hb hadj ↦ x.2 ((G.mem_setClosedNeighborSet _ _).mpr
        (Or.inr ⟨b, by simpa using hb, hadj.symm⟩))
    rw [hw, vertexWeight_pair ω huv]; unfold extendedTwinFoldWeight
    rw [vertexWeight_optionResiduals_of_none_notMem ω _ hmem]; exact ⟨hi, by ring⟩
/-- **Extended Twin — Case 2 repaired offset** (`red:e_twin`, `41_reduction_rules.tex`, 73–74). -/
theorem maxIndepWeight_eq_extendedTwinFoldGraph_add [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} {I_Nv : Finset V} [Fintype (TwinClosedResidual G u v)] (huv : u ≠ v)
    (hN : G.neighborSet u = G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hI_Nv : ∀ K : Finset V, ((K : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (K : Set V) ∧
      ω u + ω v < vertexSetWeight ω K) ↔ K = I_Nv) :
    G.maxIndepWeight ω = (extendedTwinFoldGraph G u v I_Nv).maxIndepWeight
      (extendedTwinFoldWeight ω u v I_Nv) + ω u + ω v := by
  classical
  obtain ⟨hsub, hind, _⟩ := (hI_Nv I_Nv).mpr rfl
  let P (x : V) := x ∉ G.setClosedNeighborSet ({u, v} : Set V)
  unfold extendedTwinFoldGraph extendedTwinFoldWeight
  simpa only [← add_assoc] using optionFoldGraph_maxIndepWeight_add (P := P)
    (fun x ↦ ∃ w ∈ I_Nv, G.Adj x.1 w) ω (vertexSetWeight ω I_Nv - ω u - ω v) (ω u + ω v)
    (fun I hI ↦ by
      set IC := I.filter fun x ↦ ¬ P x; let K := I.filter (G.Adj v); by_cases hKne : K.Nonempty
      · obtain ⟨w, hw⟩ := hKne; obtain ⟨hwI, hadjvw⟩ := Finset.mem_filter.mp hw
        have hadjuw : G.Adj u w := (Set.ext_iff.mp hN w).mpr hadjvw
        have hIC : IC = K := Finset.ext fun z ↦ by
          simp only [IC, K, P, not_not, Finset.mem_filter,
            mem_setClosedNeighborSet_pair_of_neighborSet_eq hN]
          exact ⟨fun ⟨hzI, h⟩ ↦ ⟨hzI, h.elim (fun e ↦ (hI hwI (e ▸ hzI)
            (G.ne_of_adj hadjuw).symm hadjuw.symm).elim) fun h' ↦ h'.elim (fun e ↦ (hI hwI
              (e ▸ hzI) (G.ne_of_adj hadjvw).symm hadjvw.symm).elim) id⟩,
            fun ⟨hzI, hadj⟩ ↦ ⟨hzI, Or.inr (Or.inr hadj)⟩⟩
        by_cases hKgt : ω u + ω v < vertexSetWeight ω K
        · have hKeq : K = I_Nv := (hI_Nv K).mp ⟨fun x hx ↦ (Finset.mem_filter.mp
            (Finset.mem_coe.mp hx)).2, hI.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
            hKgt⟩; exact Or.inr ⟨fun x hx ⟨z, hzI, hadjxz⟩ ↦ hI hx (Finset.mem_filter.mp
            (hKeq.symm ▸ hzI)).1 (fun e ↦ x.2 (e ▸ (G.mem_setClosedNeighborSet _ _).mpr
              (Or.inr ⟨v, by simp, hsub hzI⟩))) hadjxz, by rw [hIC, hKeq]; linarith⟩
        · exact Or.inl (by rw [hIC]; linarith)
      · refine Or.inl ((vertexSetWeight_mono hω fun z hz ↦ ?_).trans_eq (vertexWeight_pair ω huv))
        simp only [IC, P, not_not, Finset.mem_filter,
          mem_setClosedNeighborSet_pair_of_neighborSet_eq hN] at hz
        exact hz.2.elim (by rintro rfl; simp) fun h ↦ h.elim (by rintro rfl; simp) fun hadj ↦
          (Finset.notMem_empty z (Finset.not_nonempty_iff_eq_empty.mp hKne ▸
            Finset.mem_filter.mpr ⟨hz.1, hadj⟩)).elim)
    fun I' hI' ↦ let ⟨hi, hw⟩ := extendedTwinFoldReconstruct_spec (ω := ω) huv hN hsub hind hI'
      ⟨_, hi, by unfold extendedTwinFoldWeight at hw; linarith⟩
/-- **Extended Twin — Case 2 repaired reconstruction** (`red:e_twin`, line 74). -/
theorem isMaxWeightIndepSet_extendedTwinFoldReconstruct [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} {I_Nv : Finset V} (huv : u ≠ v)
    (hN : G.neighborSet u = G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hI_Nv : ∀ K : Finset V, ((K : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (K : Set V) ∧
      ω u + ω v < vertexSetWeight ω K) ↔ K = I_Nv)
    {I' : Finset (Option (TwinClosedResidual G u v))}
    (hI' : (extendedTwinFoldGraph G u v I_Nv).IsMaxWeightIndepSet
      (extendedTwinFoldWeight ω u v I_Nv) I') :
    G.IsMaxWeightIndepSet ω (extendedTwinFoldReconstruct u v I_Nv I') := by
  have : Fintype V := Fintype.ofFinite _; have : Fintype (TwinClosedResidual G u v) :=
    Fintype.ofFinite _; obtain ⟨hsub, hind, _⟩ := (hI_Nv I_Nv).mpr rfl
  obtain ⟨hi, hw⟩ := extendedTwinFoldReconstruct_spec huv hN hsub hind hI'.isIndepSet
  exact (G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq _ _).mpr ⟨hi, by
    rw [hw, hI'.vertexSetWeight_eq_maxIndepWeight,
      ← maxIndepWeight_eq_extendedTwinFoldGraph_add huv hN hω hI_Nv]⟩
/-- Literal neighborhood folding graph in `41_reduction_rules.tex` (line 74). -/
def extendedTwinLiteralFoldGraph (G : SimpleGraph V) (u v : V) : SimpleGraph
    (Option (TwinClosedResidual G u v)) := optionFoldGraph G fun x ↦ x.1 ∈ G.externalNeighborSet
      (G.setClosedNeighborSet ({u, v} : Set V))
@[simp] lemma extendedTwinLiteralFoldGraph_adj_none_some (G : SimpleGraph V) (u v : V)
    (x : TwinClosedResidual G u v) : (extendedTwinLiteralFoldGraph G u v).Adj none (some x) ↔
      x.1 ∈ G.externalNeighborSet (G.setClosedNeighborSet ({u, v} : Set V)) := by rfl
@[simp] lemma extendedTwinLiteralFoldGraph_adj_some_none (G : SimpleGraph V) (u v : V)
    (x : TwinClosedResidual G u v) : (extendedTwinLiteralFoldGraph G u v).Adj (some x) none ↔
      x.1 ∈ G.externalNeighborSet (G.setClosedNeighborSet ({u, v} : Set V)) := by rfl
@[simp] lemma extendedTwinLiteralFoldGraph_adj_some_some (G : SimpleGraph V) (u v : V)
    (x y : TwinClosedResidual G u v) :
    (extendedTwinLiteralFoldGraph G u v).Adj (some x) (some y) ↔ G.Adj x.1 y.1 := by rfl
/-- **Neighborhood agreement**: when `(I_Nv : Set V) = G.neighborSet v`, `x` has a neighbor in
`I_Nv` iff `x.1 ∈ G.externalNeighborSet (G.setClosedNeighborSet {u, v})`. -/
theorem extendedTwinFoldGraph_adj_iff_externalNeighborSet_of_eq {G : SimpleGraph V} {u v : V}
    {I_Nv : Finset V} (hN : G.neighborSet u = G.neighborSet v)
    (hIeq : (I_Nv : Set V) = G.neighborSet v) (x : TwinClosedResidual G u v) : (∃ w ∈ I_Nv,
      G.Adj x.1 w) ↔ x.1 ∈ G.externalNeighborSet (G.setClosedNeighborSet ({u, v} : Set V)) := by
  rw [mem_externalNeighborSet_iff]; refine ⟨fun ⟨w, hw, hadj⟩ ↦ ⟨x.2, w, ?_, hadj.symm⟩, ?_⟩
  · exact (G.mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨v, by simp, show w ∈ G.neighborSet v by rw [← hIeq]; exact hw⟩)
  · rintro ⟨_, w, hw, hadj⟩
    refine (mem_setClosedNeighborSet_pair_of_neighborSet_eq hN).mp hw |>.elim (fun e ↦ ?_)
      (fun h ↦ h.elim (fun e ↦ ?_) fun hadjvw ↦
        ⟨w, Finset.mem_coe.mp (show w ∈ (I_Nv : Set V) by rw [hIeq]; exact hadjvw), hadj.symm⟩)
    all_goals exact (x.2 ((G.mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨w, by simp [e], hadj⟩))).elim
/-- **Graph agreement corollary**: when `(I_Nv : Set V) = G.neighborSet v`,
`extendedTwinFoldGraph` coincides with `extendedTwinLiteralFoldGraph`. -/
theorem extendedTwinFoldGraph_eq_literal_of_coe_eq_neighborSet {G : SimpleGraph V} {u v : V}
    {I_Nv : Finset V} (hN : G.neighborSet u = G.neighborSet v)
    (hIeq : (I_Nv : Set V) = G.neighborSet v) :
    extendedTwinFoldGraph G u v I_Nv = extendedTwinLiteralFoldGraph G u v := by
  let e := extendedTwinFoldGraph_adj_iff_externalNeighborSet_of_eq hN hIeq
  ext (_ | x) (_ | y); exacts [Iff.rfl, e y, e x, Iff.rfl]
/-- Five-vertex counterexample graph on `Fin 5` (`0 = u, 1 = v, 2 = p, 3 = q, 4 = z`). -/
def twinCase2CounterexampleGraph : SimpleGraph (Fin 5) where
  Adj x y := s(x, y) ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(3, 4)} : Finset _)
  symm.symm _ _ h := by simpa [Sym2.eq_swap] using h
  loopless.irrefl x h := by fin_cases x <;> simp at h
/-- Decidability of adjacency in `twinCase2CounterexampleGraph`. -/
instance instDecidableRelTwinCase2CounterexampleGraphAdj :
    DecidableRel twinCase2CounterexampleGraph.Adj := fun x y ↦ inferInstanceAs <| Decidable
      (s(x, y) ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(3, 4)} : Finset _))
/-- Decidability of membership in `twinCase2CounterexampleGraph.setClosedNeighborSet {0, 1}`. -/
instance instDecidableMemTwinCounterClosed (x : Fin 5) :
    Decidable (x ∈ twinCase2CounterexampleGraph.setClosedNeighborSet ({0, 1} : Set (Fin 5))) := by
  rw [SimpleGraph.mem_setClosedNeighborSet]; simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]; infer_instance
/-- Strictly positive vertex weights `![2, 2, 5, 1, 10]` for `twinCase2CounterexampleGraph`. -/
def twinCase2CounterexampleWeight : Fin 5 → ℝ := ![2, 2, 5, 1, 10]
lemma twinCase2CounterexampleWeight_def :
    twinCase2CounterexampleWeight = (![2, 2, 5, 1, 10] : Fin 5 → ℝ) := by rfl
private lemma isMaxWeightIndepSet_two_adj {W : Type*} {H : SimpleGraph W} {w : W → ℝ} {a b : W}
    (hab : a ≠ b) (hadj : H.Adj a b) (hval : ∀ y : W, y = a ∨ y = b) (ha : 0 ≤ w a)
    (hab_wt : w a ≤ w b) : H.IsMaxWeightIndepSet w {b} := by
  classical
  have hnn : ∀ y, 0 ≤ w y := fun y ↦ (hval y).elim (· ▸ ha) (· ▸ ha.trans hab_wt)
  refine ⟨by simp [IsIndepSet], fun J hJ ↦ ?_⟩; rw [vertexSetWeight_singleton]
  by_cases hmem : a ∈ J
  · exact ((vertexSetWeight_mono hnn fun y hy ↦ (hval y).elim (by rintro rfl; simp) (fun e ↦
      (hJ hmem (e ▸ hy) hab hadj).elim)).trans_eq (vertexSetWeight_singleton w a)).trans hab_wt
  · exact (vertexSetWeight_mono hnn fun y hy ↦ (hval y).elim (fun e ↦ (hmem (e ▸ hy)).elim)
      (by rintro rfl; simp)).trans_eq (vertexSetWeight_singleton w b)
/-- Compiling verification of the `red:e_twin` Case 2 neighborhood discrepancy on `Fin 5`. -/
theorem twinCase2Counterexample_discrepancy :
    HasPositiveWeights twinCase2CounterexampleWeight ∧ (0 : Fin 5) ≠ 1 ∧
      twinCase2CounterexampleGraph.neighborSet 0 = twinCase2CounterexampleGraph.neighborSet 1 ∧
      (∀ K : Finset (Fin 5), ((K : Set (Fin 5)) ⊆ twinCase2CounterexampleGraph.neighborSet 1 ∧
        twinCase2CounterexampleGraph.IsIndepSet (K : Set (Fin 5)) ∧
        twinCase2CounterexampleWeight 0 + twinCase2CounterexampleWeight 1 <
          vertexSetWeight twinCase2CounterexampleWeight K) ↔ K = {2}) ∧
      twinCase2CounterexampleGraph.maxIndepWeight twinCase2CounterexampleWeight = 15 ∧
      (extendedTwinLiteralFoldGraph twinCase2CounterexampleGraph 0 1).maxIndepWeight
          (extendedTwinFoldWeight twinCase2CounterexampleWeight 0 1 {2}) +
        twinCase2CounterexampleWeight 0 + twinCase2CounterexampleWeight 1 = 14 ∧
      ∃ I' : Finset (Option (TwinClosedResidual twinCase2CounterexampleGraph 0 1)),
        (extendedTwinLiteralFoldGraph twinCase2CounterexampleGraph 0 1).IsMaxWeightIndepSet
          (extendedTwinFoldWeight twinCase2CounterexampleWeight 0 1 {2}) I' ∧
        ¬ twinCase2CounterexampleGraph.IsMaxWeightIndepSet twinCase2CounterexampleWeight
          (extendedTwinFoldReconstruct 0 1 {2} I') := by
  let G := twinCase2CounterexampleGraph; let ω := twinCase2CounterexampleWeight
  let w' := extendedTwinFoldWeight (G := G) ω 0 1 ({2} : Finset (Fin 5))
  have hω : ω = ![2, 2, 5, 1, 10] := rfl
  have hpos : HasPositiveWeights ω := (hasPositiveWeights_iff _).mpr fun x ↦ by
    fin_cases x <;> norm_num [hω]
  have hN1 : G.neighborSet 1 = ({2, 3} : Set (Fin 5)) := by ext x; fin_cases x <;> decide
  have hN01 : G.neighborSet 0 = G.neighborSet 1 := by ext x; fin_cases x <;> decide
  let z4 : TwinClosedResidual G 0 1 :=
    ⟨4, by rw [mem_setClosedNeighborSet_pair_of_neighborSet_eq hN01]; decide⟩
  have hval_opt (o : Option (TwinClosedResidual G 0 1)) : o = none ∨ o = some z4 :=
    o.casesOn (Or.inl rfl) fun ⟨x, hx⟩ ↦ Or.inr <| congrArg some <| by
      rw [mem_setClosedNeighborSet_pair_of_neighborSet_eq hN01] at hx
      fin_cases x <;> simp_all [G, twinCase2CounterexampleGraph, z4]
  have huniq_iff (K : Finset (Fin 5)) : ((K : Set (Fin 5)) ⊆ G.neighborSet 1 ∧
      G.IsIndepSet (K : Set (Fin 5)) ∧ ω 0 + ω 1 < vertexSetWeight ω K) ↔ K = {2} := by
    refine ⟨fun ⟨hsub, hind, _⟩ ↦ ?_, fun hK ↦ by subst hK; simp [hN1, IsIndepSet, hω]; norm_num⟩
    have h23 (x : Fin 5) (hx : x ∈ K) : x = 2 ∨ x = 3 := by simpa [hN1] using hsub hx
    by_cases h2K : (2 : Fin 5) ∈ K
    · exact Finset.Subset.antisymm (fun x hx ↦ Finset.mem_singleton.mpr <| (h23 x hx
        ).resolve_right (by rintro rfl; exact hind h2K hx (by decide) (by decide))) (by simpa)
    · linarith [(vertexSetWeight_mono hpos.nonneg fun x hx ↦ Finset.mem_singleton.mpr <| (h23 x hx
        ).resolve_left (by rintro rfl; exact h2K hx)).trans_eq (vertexSetWeight_singleton ω 3),
        show ω 3 ≤ ω 0 + ω 1 by norm_num [hω]]
  have h2 := (huniq_iff {2}).mpr rfl
  have hnn := (hasPositiveWeights_extendedTwinFoldWeight (G := G) hpos h2.2.2).nonneg
  have hmaxG : G.maxIndepWeight ω = 15 := by
    rw [maxIndepWeight_eq_extendedTwinFoldGraph_add (by decide) hN01 hpos.nonneg huniq_iff,
      ← (⟨isIndepSet_pair (by simp [z4, (show ¬ G.Adj 4 2 by decide)]), fun J _ ↦
        vertexSetWeight_mono hnn fun o _ ↦ (hval_opt o).elim (· ▸ by simp) (· ▸ by simp)⟩ :
        (extendedTwinFoldGraph G 0 1 {2}).IsMaxWeightIndepSet w'
          {none, some z4}).vertexSetWeight_eq_maxIndepWeight, vertexWeight_pair _ (by simp)]
    simp only [w', extendedTwinFoldWeight_none, extendedTwinFoldWeight_some,
      vertexSetWeight_singleton]
    norm_num [z4, hω]
  have hI'mwis : (extendedTwinLiteralFoldGraph G 0 1).IsMaxWeightIndepSet w' {some z4} :=
    isMaxWeightIndepSet_two_adj (a := none) (b := some z4) (by simp)
      ((extendedTwinLiteralFoldGraph_adj_none_some G 0 1 z4).mpr
        (G.mem_externalNeighborSet_iff.mpr ⟨z4.2, 3, (G.mem_setClosedNeighborSet _ _).mpr
          (Or.inr ⟨1, by simp, show G.Adj 1 3 by decide⟩), show G.Adj 3 4 by decide⟩))
      hval_opt (hnn none) (by simp [w', z4, hω]; norm_num)
  refine ⟨hpos, by decide, hN01, huniq_iff, hmaxG, ?_, ⟨{some z4}, hI'mwis, fun hmwis ↦ ?_⟩⟩
  · rw [← hI'mwis.vertexSetWeight_eq_maxIndepWeight, vertexSetWeight_singleton]
    change ω 4 + ω 0 + ω 1 = 14; norm_num [hω]
  · have hwt := hmwis.vertexSetWeight_eq_maxIndepWeight
    rw [(extendedTwinFoldReconstruct_spec (ω := ω) (by decide) hN01 h2.1 h2.2.1
      (I' := {some z4}) (by simp [IsIndepSet])).2, vertexSetWeight_singleton, hmaxG] at hwt
    norm_num [w', z4, hω] at hwt
/-! ### 3. Extended Twin Case 3: General Pair Folding -/
/-- Reduced graph for **Extended Twin — Case 3** (`red:e_twin`, lines 75–76). -/
def twinPairFoldGraph (G : SimpleGraph V) (u v : V) :
    SimpleGraph (Option (TwinPairResidual V u v)) := optionFoldGraph G fun x ↦ G.Adj v x.1
@[simp] lemma twinPairFoldGraph_adj_none_some (G : SimpleGraph V) (u v : V)
    (x : TwinPairResidual V u v) : (twinPairFoldGraph G u v).Adj none (some x) ↔ G.Adj v x.1 :=
  by rfl
@[simp] lemma twinPairFoldGraph_adj_some_none (G : SimpleGraph V) (u v : V)
    (x : TwinPairResidual V u v) : (twinPairFoldGraph G u v).Adj (some x) none ↔ G.Adj v x.1 :=
  by rfl
@[simp] lemma twinPairFoldGraph_adj_some_some (G : SimpleGraph V) (u v : V)
    (x y : TwinPairResidual V u v) :
    (twinPairFoldGraph G u v).Adj (some x) (some y) ↔ G.Adj x.1 y.1 := by rfl
/-- Vertex weights on `twinPairFoldGraph G u v`: `ω v + ω u` on `none`, `ω x.1` on `some x`. -/
def twinPairFoldWeight (ω : V → ℝ) (u v : V) (o : Option (TwinPairResidual V u v)) : ℝ :=
  o.elim (ω v + ω u) (fun x ↦ ω x.1)
lemma twinPairFoldWeight_def (ω : V → ℝ) (u v : V) (o : Option (TwinPairResidual V u v)) :
    twinPairFoldWeight ω u v o = o.elim (ω v + ω u) (fun x ↦ ω x.1) := by rfl
@[simp] lemma twinPairFoldWeight_none (ω : V → ℝ) (u v : V) :
    twinPairFoldWeight ω u v none = ω v + ω u := by rfl
@[simp] lemma twinPairFoldWeight_some (ω : V → ℝ) (u v : V) (x : TwinPairResidual V u v) :
    twinPairFoldWeight ω u v (some x) = ω x.1 := by rfl
/-- Reconstruction map for **Extended Twin — Case 3** (`41_reduction_rules.tex`, line 76). -/
def twinPairFoldReconstruct [DecidableEq V] (u v : V)
    (I' : Finset (Option (TwinPairResidual V u v))) : Finset V :=
  if none ∈ I' then optionResiduals I' ∪ {u, v} else optionResiduals I'
lemma twinPairFoldReconstruct_def [DecidableEq V] (u v : V)
    (I' : Finset (Option (TwinPairResidual V u v))) : twinPairFoldReconstruct u v I' =
      if none ∈ I' then optionResiduals I' ∪ {u, v} else optionResiduals I' := by rfl
private lemma twinPairFoldReconstruct_spec [DecidableEq V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v)
    {I' : Finset (Option (TwinPairResidual V u v))}
    (hI' : (twinPairFoldGraph G u v).IsIndepSet (I' : Set _)) :
    G.IsIndepSet (twinPairFoldReconstruct u v I' : Set V) ∧ vertexSetWeight ω
      (twinPairFoldReconstruct u v I') = vertexSetWeight (twinPairFoldWeight ω u v) I' := by
  by_cases hmem : none ∈ I' <;> simp only [twinPairFoldReconstruct, hmem, ↓reduceIte]
  · obtain ⟨hi, hw⟩ := optionResiduals_union_spec (ω := ω) hI' (isIndepSet_pair
      (not_adj_of_neighborSet_eq hN)) (fun z hz hp ↦ (Finset.mem_insert.mp hz).elim hp.1
        (hp.2 ∘ Finset.mem_singleton.mp)) fun x hx b hb hadj ↦ hI' hx hmem (by simp) <|
        (Finset.mem_insert.mp hb).elim (fun e ↦ (Set.ext_iff.mp hN x.1).mp (e ▸ hadj.symm))
          (fun e ↦ Finset.mem_singleton.mp e ▸ hadj.symm)
    rw [hw, vertexWeight_pair ω huv]; unfold twinPairFoldWeight
    rw [vertexWeight_optionResiduals_of_none_mem ω _ hmem]; exact ⟨hi, by ring⟩
  · exact ⟨isIndepSet_optionResiduals hI',
      (vertexWeight_optionResiduals_of_none_notMem ω _ hmem).symm⟩
/-- **Extended Twin — Case 3 offset** (`red:e_twin`, `41_reduction_rules.tex`, 75–76, 80). -/
theorem maxIndepWeight_eq_twinPairFoldGraph [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    [Fintype (TwinPairResidual V u v)] (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v)
    (hωu : 0 ≤ ω u) (hωv : 0 ≤ ω v) : G.maxIndepWeight ω =
      (twinPairFoldGraph G u v).maxIndepWeight (twinPairFoldWeight ω u v) := by
  classical
  let P (x : V) := x ≠ u ∧ x ≠ v; unfold twinPairFoldGraph twinPairFoldWeight
  simpa only [add_zero] using optionFoldGraph_maxIndepWeight_add (P := P) (fun x ↦ G.Adj v x.1) ω
    (ω v + ω u) 0 (fun I hI ↦ by
      set UV := I.filter fun x ↦ ¬ P x
      by_cases hex : ∃ x : TwinPairResidual V u v, x.1 ∈ I ∧ G.Adj v x.1
      · obtain ⟨x, hxI, hadjvx⟩ := hex; have hadjux := (Set.ext_iff.mp hN x.1).mpr hadjvx
        have hemp : UV = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
          let ⟨hzI, hnot⟩ := Finset.mem_filter.mp hz
          (not_and_or.mp hnot).elim (fun h ↦ hI (not_not.mp h ▸ hzI) hxI (G.ne_of_adj hadjux)
            hadjux) fun h ↦ hI (not_not.mp h ▸ hzI) hxI (G.ne_of_adj hadjvx) hadjvx
        exact Or.inl (by rw [hemp, vertexSetWeight_empty])
      · push Not at hex; refine Or.inr ⟨hex, ?_⟩
        have hle : vertexSetWeight ω UV ≤ vertexSetWeight ω {u, v} :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ by
            have h := (Finset.mem_filter.mp hz).2; simp only [P, not_and_or, not_not] at h; simpa)
            fun x hx _ ↦ (Finset.mem_insert.mp hx).elim (· ▸ hωu)
              (fun h ↦ Finset.mem_singleton.mp h ▸ hωv)
        rw [vertexWeight_pair ω huv] at hle; linarith)
    fun I' hI' ↦ let ⟨hi, hw⟩ := twinPairFoldReconstruct_spec (ω := ω) huv hN hI'
      ⟨_, hi, by unfold twinPairFoldWeight at hw; linarith⟩
/-- **Extended Twin — Case 3 reconstruction** (`red:e_twin`, `41_reduction_rules.tex`, 76). -/
theorem isMaxWeightIndepSet_twinPairFoldReconstruct [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v)
    (hωu : 0 ≤ ω u) (hωv : 0 ≤ ω v) {I' : Finset (Option (TwinPairResidual V u v))}
    (hI' : (twinPairFoldGraph G u v).IsMaxWeightIndepSet (twinPairFoldWeight ω u v) I') :
    G.IsMaxWeightIndepSet ω (twinPairFoldReconstruct u v I') := by
  have : Fintype V := Fintype.ofFinite _; have : Fintype (TwinPairResidual V u v) :=
    Fintype.ofFinite _; obtain ⟨hi, hw⟩ := twinPairFoldReconstruct_spec huv hN hI'.isIndepSet
  exact (G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq _ _).mpr ⟨hi, by
    rw [hw, hI'.vertexSetWeight_eq_maxIndepWeight, ← maxIndepWeight_eq_twinPairFoldGraph huv hN
      hωu hωv]⟩
/-! ### 4. Degree-3 Independent Twin (`red:twin`) and Almost Twin (`red:a_twin` + Figure 1) -/
private lemma vertexWeight_triple [DecidableEq V] (ω : V → ℝ) {p q r : V} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : vertexSetWeight ω ({p, q, r} : Finset V) = ω p + ω q + ω r := by
  rw [vertexSetWeight_insert ω (by simp [hpq, hpr]), vertexWeight_pair ω hqr, add_assoc]
/-- **Degree-3 Independent Twin — Bullet 1** (`red:twin`, `41_reduction_rules.tex`, 19–23). -/
theorem maxIndepWeight_eq_twinDegreeThreeInclude_add [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v p q r : V} [Fintype (TwinClosedResidual G u v)] (huv : u ≠ v) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hNu : G.neighborSet u = ({p, q, r} : Set V))
    (hNv : G.neighborSet v = ({p, q, r} : Set V)) (hω : HasPositiveWeights ω)
    (hle : ω p + ω q + ω r ≤ ω u + ω v) : G.maxIndepWeight ω =
      (G.induceCompl (G.setClosedNeighborSet ({u, v} : Set V))).maxIndepWeight
        (ω ∘ Subtype.val) + ω u + ω v := by
  classical
  have : Fintype (G.neighborSet v) := Fintype.ofFinite _
  refine maxIndepWeight_eq_extendedTwinInclude_add huv (hNu.trans hNv.symm) hω.nonneg
    (maxIndepWeight_induce_le_iff.mpr fun K hKsub _ ↦ (vertexSetWeight_mono hω.nonneg ?_).trans
      ((vertexWeight_triple ω hpq hpr hqr).trans_le hle))
  rwa [← Finset.coe_subset, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, ← hNv]
/-- **Degree-3 Independent Twin — Bullet 1 reconstruction** (`red:twin`, line 23). -/
theorem isMaxWeightIndepSet_twinDegreeThreeInclude [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v p q r : V} (huv : u ≠ v) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hNu : G.neighborSet u = ({p, q, r} : Set V))
    (hNv : G.neighborSet v = ({p, q, r} : Set V)) (hω : HasPositiveWeights ω)
    (hle : ω p + ω q + ω r ≤ ω u + ω v)
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (({u, v} : Finset V) : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet
      (({u, v} : Finset V) : Set V))).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeFinset {u, v} I') := by
  classical
  have : Fintype V := Fintype.ofFinite _
  have : Fintype (G.neighborSet v) := Fintype.ofFinite _
  refine isMaxWeightIndepSet_extendedTwinInclude huv (hNu.trans hNv.symm) hω.nonneg
    (maxIndepWeight_induce_le_iff.mpr fun K hKsub _ ↦ (vertexSetWeight_mono hω.nonneg ?_).trans
      ((vertexWeight_triple ω hpq hpr hqr).trans_le hle)) hI'
  rwa [← Finset.coe_subset, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, ← hNv]
/-- **Degree-3 Independent Twin — Bullet 2** (`red:twin`, `41_reduction_rules.tex`, 24–26). -/
theorem maxIndepWeight_eq_twinDegreeThreeFold_add [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v p q r : V} [Fintype (TwinClosedResidual G u v)]
    (huv : u ≠ v) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hNu : G.neighborSet u = ({p, q, r} : Set V)) (hNv : G.neighborSet v = ({p, q, r} : Set V))
    (hind : G.IsIndepSet ({p, q, r} : Set V)) (hω : HasPositiveWeights ω)
    (hlt_up : ω u + ω v < ω p + ω q + ω r)
    (hlt_low : ω p + ω q + ω r - min (ω p) (min (ω q) (ω r)) < ω u + ω v) :
    HasPositiveWeights (extendedTwinFoldWeight ω u v {p, q, r} (G := G)) ∧ G.maxIndepWeight ω =
      (extendedTwinLiteralFoldGraph G u v).maxIndepWeight (extendedTwinFoldWeight ω u v {p, q, r})
        + ω u + ω v ∧ ∀ I' : Finset (Option (TwinClosedResidual G u v)),
      (extendedTwinLiteralFoldGraph G u v).IsMaxWeightIndepSet
        (extendedTwinFoldWeight ω u v {p, q, r}) I' →
      G.IsMaxWeightIndepSet ω (extendedTwinFoldReconstruct u v {p, q, r} I') := by
  have hN := hNu.trans hNv.symm; have hcoe : (({p, q, r} : Finset V) : Set V) = {p, q, r} := by simp
  have hIeq : (({p, q, r} : Finset V) : Set V) = G.neighborSet v := hcoe.trans hNv.symm
  have hwt3 := vertexWeight_triple ω hpq hpr hqr
  have huniq (K : Finset V) : ((K : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (K : Set V) ∧
      ω u + ω v < vertexSetWeight ω K) ↔ K = {p, q, r} := by
    refine ⟨fun ⟨hKsub, _, _⟩ ↦ ?_, fun hK ↦ hK ▸ ⟨hIeq.le, hcoe.symm ▸ hind, hwt3.symm ▸ hlt_up⟩⟩
    have hKf : K ⊆ ({p, q, r} : Finset V) := by rw [← Finset.coe_subset, hIeq]; exact hKsub
    by_contra hne; obtain ⟨x, hx3, hxK⟩ : ∃ x ∈ ({p, q, r} : Finset V), x ∉ K := by
      by_contra hall; push Not at hall; exact hne (Finset.Subset.antisymm hKf hall)
    have hle_er := (vertexSetWeight_mono hω.nonneg fun z hz ↦ Finset.mem_erase.mpr
      ⟨by rintro rfl; exact hxK hz, hKf hz⟩).trans_eq (by rw [vertexSetWeight_erase ω hx3, hwt3])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
    rcases hx3 with h | h | h <;> rw [h] at hle_er <;> linarith [min_le_left (ω p)
      (min (ω q) (ω r)), min_le_right (ω p) (min (ω q) (ω r)), min_le_left (ω q) (ω r),
      min_le_right (ω q) (ω r)]
  have heqG := extendedTwinFoldGraph_eq_literal_of_coe_eq_neighborSet hN hIeq
  exact ⟨hasPositiveWeights_extendedTwinFoldWeight hω (hwt3.symm ▸ hlt_up),
    heqG ▸ maxIndepWeight_eq_extendedTwinFoldGraph_add huv hN hω.nonneg huniq, fun _ hI' ↦
      isMaxWeightIndepSet_extendedTwinFoldReconstruct huv hN hω.nonneg huniq (heqG ▸ hI')⟩
/-- **Almost Twin — Remark offset** (`41_reduction_rules.tex`, lines 109–111). -/
theorem maxIndepWeight_eq_almostTwinInduce_add [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} [Fintype (G.neighborSet v)] [Fintype {x : V // x ∉ G.closedNeighborSet u}]
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (hsub : G.neighborSet u ⊆ G.neighborSet v)
    (hω : ∀ x, 0 ≤ ω x)
    (hle : (G.induce (G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) ≤ ω u + ω v) :
    G.maxIndepWeight ω = (G.deleteClosedNeighborhood u).maxIndepWeight (ω ∘ Subtype.val) + ω u :=
  maxIndepWeight_eq_deleteClosedNeighborhood_add_of_exists_mem
    (exists_isMaxWeightIndepSet_mem_of_almostTwinInduce huv hnadj hsub hω hle)
/-- **Almost Twin — Remark reconstruction** (`41_reduction_rules.tex`, lines 109–111). -/
theorem isMaxWeightIndepSet_almostTwinInduce [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} [Fintype (G.neighborSet v)] (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hle : (G.induce (G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) ≤ ω u + ω v)
    {I' : Finset {x : V // x ∉ G.closedNeighborSet u}}
    (hI' : (G.deleteClosedNeighborhood u).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeVertex u I') :=
  isMaxWeightIndepSet_reconstructIncludeVertex_of_exists_mem
    (exists_isMaxWeightIndepSet_mem_of_almostTwinInduce huv hnadj hsub hω hle) hI'
private lemma induce_neighborSet_le_externalNeighborFinset [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} [Fintype (G.neighborSet v)] (hω : ∀ x, 0 ≤ ω x) :
    (G.induce (G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) ≤
      vertexSetWeight ω (G.externalNeighborFinset {v}) :=
  maxIndepWeight_induce_le_iff.mpr fun _ hKsub _ ↦ vertexSetWeight_mono hω <| by
    rwa [← Finset.coe_subset, coe_externalNeighborFinset, Finset.coe_singleton,
      externalNeighborSet_singleton_eq]
/-- **Almost Twin — Reduction `red:a_twin` offset** (`41_reduction_rules.tex`, lines 100–103). -/
theorem maxIndepWeight_eq_almostTwin_add [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    [Fintype {x : V // x ∉ G.closedNeighborSet u}] (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) ≤ ω u + ω v) :
    G.maxIndepWeight ω = (G.deleteClosedNeighborhood u).maxIndepWeight (ω ∘ Subtype.val) + ω u :=
  let _ : Fintype (G.neighborSet v) := Fintype.ofFinite _
  maxIndepWeight_eq_almostTwinInduce_add huv hnadj hsub hω
    ((induce_neighborSet_le_externalNeighborFinset hω).trans hle)
/-- **Almost Twin — Reduction `red:a_twin` reconstruction** (`41_reduction_rules.tex`, 102). -/
theorem isMaxWeightIndepSet_almostTwin [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) ≤ ω u + ω v)
    {I' : Finset {x : V // x ∉ G.closedNeighborSet u}}
    (hI' : (G.deleteClosedNeighborhood u).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeVertex u I') :=
  let _ : Fintype (G.neighborSet v) := Fintype.ofFinite _
  isMaxWeightIndepSet_almostTwinInduce huv hnadj hsub hω
    ((induce_neighborSet_le_externalNeighborFinset hω).trans hle) hI'
/-- Six-vertex Figure 1 graph from `tikz/extendedTwin.tex` (`0 = u, 1 = v, 2 = x..5 = w`). -/
def almostTwinFig1Graph : SimpleGraph (Fin 6) where
  Adj a b := s(a, b) ∈
    ({s(5, 1), s(1, 2), s(1, 3), s(1, 4), s(0, 2), s(0, 3), s(0, 4), s(3, 4)} : Finset _)
  symm.symm _ _ h := by simpa [Sym2.eq_swap] using h
  loopless.irrefl a h := by fin_cases a <;> simp at h
/-- Decidability of adjacency in `almostTwinFig1Graph`. -/
instance instDecidableRelAlmostTwinFig1GraphAdj : DecidableRel almostTwinFig1Graph.Adj :=
  fun a b ↦ inferInstanceAs <| Decidable (s(a, b) ∈ ({s(5, 1), s(1, 2), s(1, 3), s(1, 4), s(0, 2),
    s(0, 3), s(0, 4), s(3, 4)} : Finset (Sym2 (Fin 6))))
/-- Decidability of membership in `almostTwinFig1Graph.closedNeighborSet 0`. -/
instance instDecidableMemAlmostTwinFig1Closed (x : Fin 6) :
    Decidable (x ∈ almostTwinFig1Graph.closedNeighborSet 0) := by
  rw [SimpleGraph.mem_closedNeighborSet]; infer_instance
/-- Vertex weights `![8, 4, 2, 4, 3, 2]` from `tikz/extendedTwin.tex` (lines 27–32). -/
def almostTwinFig1Weight : Fin 6 → ℝ := ![8, 4, 2, 4, 3, 2]
lemma almostTwinFig1Weight_def :
    almostTwinFig1Weight = (![8, 4, 2, 4, 3, 2] : Fin 6 → ℝ) := by rfl
/-- Concrete verification of Figure 1 (`tikz/extendedTwin.tex`): `N(u) ⊆ N(v)`,
`ω(N(v)) = 11 ≤ 12 = ω u + ω v`, `(G - N[u]).maxIndepWeight = 4`, and `G.maxIndepWeight = 12`. -/
theorem almostTwinFig1_verification :
    HasPositiveWeights almostTwinFig1Weight ∧
      almostTwinFig1Graph.neighborSet 0 ⊆ almostTwinFig1Graph.neighborSet 1 ∧
      vertexSetWeight almostTwinFig1Weight (almostTwinFig1Graph.externalNeighborFinset {1}) = 11 ∧
      almostTwinFig1Weight 0 + almostTwinFig1Weight 1 = 12 ∧
      (almostTwinFig1Graph.deleteClosedNeighborhood 0).maxIndepWeight
          (almostTwinFig1Weight ∘ Subtype.val) = 4 ∧
      almostTwinFig1Graph.maxIndepWeight almostTwinFig1Weight = 12 := by
  let G := almostTwinFig1Graph; let ω := almostTwinFig1Weight
  have hω : ω = ![8, 4, 2, 4, 3, 2] := rfl
  have hpos : HasPositiveWeights ω := (hasPositiveWeights_iff _).mpr fun a ↦ by
    fin_cases a <;> norm_num [hω]
  have hsub : G.neighborSet 0 ⊆ G.neighborSet 1 := fun a ha ↦ by
    fin_cases a <;> revert ha <;> decide
  have hwtNv : vertexSetWeight ω (G.externalNeighborFinset {1}) = 11 := by
    rw [show G.externalNeighborFinset {1} = ({2, 3, 4, 5} : Finset (Fin 6)) by
      ext a; rw [mem_externalNeighborFinset_iff]; fin_cases a <;> decide, vertexSetWeight_def]
    norm_num [hω]
  let v1 : {x : Fin 6 // x ∉ G.closedNeighborSet 0} := ⟨1, by rw [mem_closedNeighborSet]; decide⟩
  let v5 : {x : Fin 6 // x ∉ G.closedNeighborSet 0} := ⟨5, by rw [mem_closedNeighborSet]; decide⟩
  have hmax_red : (G.deleteClosedNeighborhood 0).maxIndepWeight (ω ∘ Subtype.val) = 4 := by
    rw [← (isMaxWeightIndepSet_two_adj (a := v5) (b := v1) (by decide)
      (show (G.deleteClosedNeighborhood 0).Adj v5 v1 by decide) (fun ⟨a, ha⟩ ↦ by
        rw [G.mem_closedNeighborSet] at ha; fin_cases a <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact (ha (by decide)).elim)
      (hpos.nonneg 5) (by norm_num [v5, v1, hω])).vertexSetWeight_eq_maxIndepWeight,
      vertexSetWeight_singleton]; norm_num [v1, hω]
  refine ⟨hpos, hsub, hwtNv, by norm_num [almostTwinFig1Weight_def], hmax_red, ?_⟩
  rw [maxIndepWeight_eq_almostTwin_add (by decide) (by decide) hsub hpos.nonneg
    (by rw [hwtNv]; norm_num [hω]), hmax_red]; norm_num [hω]
end Papers.arxiv_2412_14198
