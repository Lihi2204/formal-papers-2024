module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.InteractionDIrreq

/-!
# Catalog of Figure 2 Five-State Interactions (`fig:irreq`, `irrq.tex`)

Defines the remaining 18 five-state interactions `interactionA`–`interactionC` and
`interactionE`–`interactionS` from Figure 2 (`irrq.tex`,
`main.tex:682-685, 729-734`), alongside `interactionD` from `Appendix.lean`, assembles the complete
19-element catalog `figIrreqList`, and proves site-swap symmetry, exchangeability, and separability
for each entry.

## Main declarations

- `Papers.arxiv_2410_11292.interactionA` .. `Papers.arxiv_2410_11292.interactionS`: the 19
  five-state interactions of Figure 2 (`irrq.tex:1-1006`).
- `Papers.arxiv_2410_11292.figIrreqList`: complete 19-element list `[interactionA, ...,
  interactionS]` (`main.tex:682-685, 729-734`).
- `interaction<X>_isSwapSymmetric`, `interaction<X>_isExchangeable`, `interaction<X>_isSeparable`
  for every `X ∈ {A, ..., S}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Relation

/-! ### 1. Fast Path-Certificate Verification for `Fin 5` Arc Lists -/

private def checkSwapSymmArcs (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  L.all fun e ↦
    L.elem ((e.1.2, e.1.1), (e.2.2, e.2.1)) || L.elem ((e.2.2, e.2.1), (e.1.2, e.1.1))

private lemma isSwapSymmetric_of_checkSwapSymmArcs {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : checkSwapSymmArcs L = true) : (ofArcList n L).IsSwapSymmetric := by
  rw [Interaction.isSwapSymmetric_iff]
  intro s t s' t' hadj
  rw [ofArcList_adj] at hadj ⊢
  refine ⟨fun hEq ↦ hadj.1 (Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1), ?_⟩
  rcases hadj.2 with hm | hm
  · have h1 := List.all_eq_true.mp h _ hm
    simpa [Bool.or_eq_true, List.elem_eq_mem] using h1
  · have h1 := List.all_eq_true.mp h _ hm
    have h2 : ((t'.1, s'.1), (t.1, s.1)) ∈ L ∨ ((t.1, s.1), (t'.1, s'.1)) ∈ L := by
      simpa [Bool.or_eq_true, List.elem_eq_mem] using h1
    exact h2.symm

private def adjBool5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (u v : ℕ × ℕ) : Bool :=
  decide (v.1 < 5 ∧ v.2 < 5) && (u != v) && (L.elem (u, v) || L.elem (v, u))

private def validPath5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : (ℕ × ℕ) → (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | cur, dst, [] => cur == dst
  | cur, dst, nxt :: rest => adjBool5 L cur nxt && validPath5 L nxt dst rest

private lemma reflTransGen_of_validPath5 {L : List ((ℕ × ℕ) × (ℕ × ℕ))} :
    ∀ (u v : Fin 5 × Fin 5) (p : List (ℕ × ℕ)),
      validPath5 L (u.1.1, u.2.1) (v.1.1, v.2.1) p = true →
      ReflTransGen (ofArcList 5 L).phi.Adj u v
  | u, v, [], h => by
    simp only [validPath5, beq_iff_eq, Prod.mk.injEq] at h
    have huv : u = v := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    exact huv ▸ .refl
  | u, v, nxt :: rest, h => by
    simp only [validPath5, adjBool5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      Bool.or_eq_true, List.elem_eq_mem] at h
    obtain ⟨⟨⟨hn1, hn2⟩, hne⟩, hmem⟩ := h.1
    let w : Fin 5 × Fin 5 := (⟨nxt.1, hn1⟩, ⟨nxt.2, hn2⟩)
    have hadj : (ofArcList 5 L).phi.Adj u w := by
      rw [ofArcList_adj]
      refine ⟨fun heq ↦ hne ?_, hmem⟩
      exact Prod.ext (congrArg Fin.val (Prod.mk.inj heq).1)
        (congrArg Fin.val (Prod.mk.inj heq).2)
    exact Relation.ReflTransGen.head hadj (reflTransGen_of_validPath5 w v rest h.2)

private def checkExchPaths5 (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (paths : List ((ℕ × ℕ) × List (ℕ × ℕ))) : Bool :=
  ((List.range 5).product (List.range 5)).all fun p ↦
    decide (p.2 ≤ p.1) || paths.any fun q ↦ q.1 == p && validPath5 L p (p.2, p.1) q.2

private lemma isExchangeable_of_checkExchPaths5 {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {paths : List ((ℕ × ℕ) × List (ℕ × ℕ))} (h : checkExchPaths5 L paths = true) :
    (ofArcList 5 L).IsExchangeable := by
  have hlt : ∀ s t : Fin 5, s.1 < t.1 → ReflTransGen (ofArcList 5 L).phi.Adj (s, t) (t, s) := by
    intro s t hst
    simp only [checkExchPaths5, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have hp : (s.1, t.1) ∈ (List.range 5).product (List.range 5) := by
      simp only [List.product, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨s.1, s.2, t.1, t.2, rfl⟩
    rcases h _ hp with hle | ⟨q, _, _, hvp⟩
    · omega
    · exact reflTransGen_of_validPath5 (s, t) (t, s) q.2 hvp
  have hsymm : ∀ u v : Fin 5 × Fin 5,
      ReflTransGen (ofArcList 5 L).phi.Adj u v → ReflTransGen (ofArcList 5 L).phi.Adj v u := by
    intro u v huv
    induction huv with
    | refl => exact .refl
    | tail _ hbc ih => exact .head ((ofArcList 5 L).symm hbc) ih
  rw [Interaction.isExchangeable_iff]
  intro s t
  rcases lt_trichotomy s.1 t.1 with h1 | h2 | h3
  · exact hlt s t h1
  · exact (Fin.ext h2 : s = t) ▸ .refl
  · exact hsymm (t, s) (s, t) (hlt t s h3)

private def checkSepVec5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (w : List ℤ) : Bool :=
  (L.all fun e ↦ decide (w.getD e.1.1 0 + w.getD e.1.2 0 = w.getD e.2.1 0 + w.getD e.2.2 0)) &&
    ((List.range 5).product (List.range 5)).all fun p ↦
      p.1 == p.2 || decide (w.getD p.1 0 ≠ w.getD p.2 0)

private lemma isSeparable_of_checkSepVec5 {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {w : List ℤ}
    (h : checkSepVec5 L w = true) : (ofArcList 5 L).IsSeparable := by
  simp only [checkSepVec5, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  have hmem : (fun s : Fin 5 ↦ ((w.getD s.1 0 : ℤ) : ℝ)) ∈ (ofArcList 5 L).mapPhi := by
    rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]
    intro a b c d hadj
    rcases ((ofArcList_adj 5 L (a, b) (c, d)).mp hadj).2 with hm | hm
    · exact_mod_cast h.1 _ hm
    · exact_mod_cast (h.1 _ hm).symm
  rw [Interaction.isSeparable_iff]
  intro s t hst
  have hpair : (s.1, t.1) ∈ (List.range 5).product (List.range 5) := by
    simp only [List.product, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨s.1, s.2, t.1, t.2, rfl⟩
  rcases h.2 _ hpair with heq | hne
  · exact Fin.ext heq
  · exact absurd (Int.cast_injective (hst ⟨_, hmem⟩)) hne

/-! ### 2. Figure 2 Interactions `(A)`–`(C)` and `(E)`–`(S)` (`irrq.tex`) -/

/-- Arc list of Figure 2 (A) (`irrq.tex:3-51`). -/
def interactionAArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (1, 0)), ((0, 2), (2, 0)), ((0, 3), (3, 0)), ((0, 4), (4, 0)),
   ((1, 2), (2, 1)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 3), (3, 2)),
   ((2, 4), (4, 2)), ((3, 4), (4, 3))]
lemma interactionAArcs_def :
    interactionAArcs =
      [((0, 1), (1, 0)), ((0, 2), (2, 0)), ((0, 3), (3, 0)), ((0, 4), (4, 0)),
       ((1, 2), (2, 1)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 3), (3, 2)),
       ((2, 4), (4, 2)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (A) from Figure 2 (`irrq.tex:3-51`). -/
def interactionA : Interaction (Fin 5) := ofArcList 5 interactionAArcs
lemma interactionA_def : interactionA = ofArcList 5 interactionAArcs := rfl

/-- `interactionA` is site-swap symmetric (`irrq.tex:3-51`). -/
theorem interactionA_isSwapSymmetric : interactionA.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionA` is exchangeable (`irrq.tex:3-51`). -/
theorem interactionA_isExchangeable : interactionA.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]), ((2, 4), [(4, 2)]),
     ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionA` is separable (`irrq.tex:3-51`). -/
theorem interactionA_isSeparable : interactionA.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, 2, 3, 5]) (by decide)

/-- Arc list of Figure 2 (B) (`irrq.tex:53-102`). -/
def interactionBArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)),
   ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 4), (4, 3))]
lemma interactionBArcs_def :
    interactionBArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)),
       ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (B) from Figure 2 (`irrq.tex:53-102`). -/
def interactionB : Interaction (Fin 5) := ofArcList 5 interactionBArcs
lemma interactionB_def : interactionB = ofArcList 5 interactionBArcs := rfl

/-- `interactionB` is site-swap symmetric (`irrq.tex:53-102`). -/
theorem interactionB_isSwapSymmetric : interactionB.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionB` is exchangeable (`irrq.tex:53-102`). -/
theorem interactionB_isExchangeable : interactionB.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]), ((2, 4), [(4, 2)]),
     ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionB` is separable (`irrq.tex:53-102`). -/
theorem interactionB_isSeparable : interactionB.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 2, 3]) (by decide)

/-- Arc list of Figure 2 (C) (`irrq.tex:104-154`). -/
def interactionCArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 2), (3, 4)), ((1, 3), (3, 1)),
   ((1, 4), (4, 1)), ((2, 1), (4, 3)), ((2, 3), (3, 2)), ((2, 4), (4, 2))]
lemma interactionCArcs_def :
    interactionCArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 2), (3, 4)), ((1, 3), (3, 1)),
       ((1, 4), (4, 1)), ((2, 1), (4, 3)), ((2, 3), (3, 2)), ((2, 4), (4, 2))] := rfl

/-- Five-state interaction (C) from Figure 2 (`irrq.tex:104-154`). -/
def interactionC : Interaction (Fin 5) := ofArcList 5 interactionCArcs
lemma interactionC_def : interactionC = ofArcList 5 interactionCArcs := rfl

/-- `interactionC` is site-swap symmetric (`irrq.tex:104-154`). -/
theorem interactionC_isSwapSymmetric : interactionC.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionC` is exchangeable (`irrq.tex:104-154`). -/
theorem interactionC_isExchangeable : interactionC.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]), ((2, 4), [(4, 2)]),
     ((3, 4), [(1, 2), (0, 0), (2, 1), (4, 3)])]) (by decide)

/-- `interactionC` is separable (`irrq.tex:104-154`). -/
theorem interactionC_isSeparable : interactionC.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 2, -2]) (by decide)

/-- Arc list of Figure 2 (E) (`irrq.tex:213-265`). -/
def interactionEArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 1), (2, 3)), ((1, 1), (3, 2)),
   ((1, 2), (3, 4)), ((1, 3), (3, 1)), ((1, 4), (2, 2)), ((2, 1), (4, 3)),
   ((2, 2), (4, 1)), ((2, 4), (4, 2))]
lemma interactionEArcs_def :
    interactionEArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 1), (2, 3)), ((1, 1), (3, 2)),
       ((1, 2), (3, 4)), ((1, 3), (3, 1)), ((1, 4), (2, 2)), ((2, 1), (4, 3)),
       ((2, 2), (4, 1)), ((2, 4), (4, 2))] := rfl

/-- Five-state interaction (E) from Figure 2 (`irrq.tex:213-265`). -/
def interactionE : Interaction (Fin 5) := ofArcList 5 interactionEArcs
lemma interactionE_def : interactionE = ofArcList 5 interactionEArcs := rfl

/-- `interactionE` is site-swap symmetric (`irrq.tex:213-265`). -/
theorem interactionE_isSwapSymmetric : interactionE.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionE` is exchangeable (`irrq.tex:213-265`). -/
theorem interactionE_isExchangeable : interactionE.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(2, 2), (4, 1)]), ((2, 3), [(1, 1), (3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(1, 2), (0, 0), (2, 1), (4, 3)])]) (by decide)

/-- `interactionE` is separable (`irrq.tex:213-265`). -/
theorem interactionE_isSeparable : interactionE.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 3, -3]) (by decide)

/-- Arc list of Figure 2 (F) (`irrq.tex:267-318`). -/
def interactionFArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
   ((0, 2), (2, 0)), ((0, 3), (1, 1)), ((0, 4), (4, 0)), ((1, 0), (3, 2)),
   ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 4), (4, 2)),
   ((3, 4), (4, 3))]
lemma interactionFArcs_def :
    interactionFArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
       ((0, 2), (2, 0)), ((0, 3), (1, 1)), ((0, 4), (4, 0)), ((1, 0), (3, 2)),
       ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 4), (4, 2)),
       ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (F) from Figure 2 (`irrq.tex:267-318`). -/
def interactionF : Interaction (Fin 5) := ofArcList 5 interactionFArcs
lemma interactionF_def : interactionF = ofArcList 5 interactionFArcs := rfl

/-- `interactionF` is site-swap symmetric (`irrq.tex:267-318`). -/
theorem interactionF_isSwapSymmetric : interactionF.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionF` is exchangeable (`irrq.tex:267-318`). -/
theorem interactionF_isExchangeable : interactionF.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(1, 1), (3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(0, 1), (1, 0), (3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionF` is separable (`irrq.tex:267-318`). -/
theorem interactionF_isSeparable : interactionF.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 2, 3]) (by decide)

/-- Arc list of Figure 2 (G) (`irrq.tex:320-373`). -/
def interactionGArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
   ((0, 2), (2, 0)), ((0, 2), (3, 4)), ((0, 3), (1, 1)), ((0, 4), (4, 0)),
   ((1, 0), (3, 2)), ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (2, 2)),
   ((2, 0), (4, 3)), ((2, 2), (4, 1)), ((2, 4), (4, 2))]
lemma interactionGArcs_def :
    interactionGArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
       ((0, 2), (2, 0)), ((0, 2), (3, 4)), ((0, 3), (1, 1)), ((0, 4), (4, 0)),
       ((1, 0), (3, 2)), ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (2, 2)),
       ((2, 0), (4, 3)), ((2, 2), (4, 1)), ((2, 4), (4, 2))] := rfl

/-- Five-state interaction (G) from Figure 2 (`irrq.tex:320-373`). -/
def interactionG : Interaction (Fin 5) := ofArcList 5 interactionGArcs
lemma interactionG_def : interactionG = ofArcList 5 interactionGArcs := rfl

/-- `interactionG` is site-swap symmetric (`irrq.tex:320-373`). -/
theorem interactionG_isSwapSymmetric : interactionG.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionG` is exchangeable (`irrq.tex:320-373`). -/
theorem interactionG_isExchangeable : interactionG.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(1, 1), (3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(2, 2), (4, 1)]), ((2, 3), [(0, 1), (1, 0), (3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(0, 2), (2, 0), (4, 3)])]) (by decide)

/-- `interactionG` is separable (`irrq.tex:320-373`). -/
theorem interactionG_isSeparable : interactionG.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 2, -3]) (by decide)

/-- Arc list of Figure 2 (H) (`irrq.tex:375-427`). -/
def interactionHArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
   ((0, 2), (4, 4)), ((0, 3), (1, 1)), ((0, 4), (4, 0)), ((1, 0), (3, 2)),
   ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 0), (4, 4)),
   ((2, 4), (4, 2)), ((3, 4), (4, 3))]
lemma interactionHArcs_def :
    interactionHArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
       ((0, 2), (4, 4)), ((0, 3), (1, 1)), ((0, 4), (4, 0)), ((1, 0), (3, 2)),
       ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 0), (4, 4)),
       ((2, 4), (4, 2)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (H) from Figure 2 (`irrq.tex:375-427`). -/
def interactionH : Interaction (Fin 5) := ofArcList 5 interactionHArcs
lemma interactionH_def : interactionH = ofArcList 5 interactionHArcs := rfl

/-- `interactionH` is site-swap symmetric (`irrq.tex:375-427`). -/
theorem interactionH_isSwapSymmetric : interactionH.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionH` is exchangeable (`irrq.tex:375-427`). -/
theorem interactionH_isExchangeable : interactionH.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(4, 4), (2, 0)]),
     ((0, 3), [(1, 1), (3, 0)]), ((0, 4), [(4, 0)]),
     ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]), ((1, 4), [(4, 1)]),
     ((2, 3), [(0, 1), (1, 0), (3, 2)]), ((2, 4), [(4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionH` is separable (`irrq.tex:375-427`). -/
theorem interactionH_isSeparable : interactionH.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 2, -2, 4, -1]) (by decide)

/-- Arc list of Figure 2 (I) (`irrq.tex:429-481`). -/
def interactionIArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
   ((0, 2), (2, 0)), ((0, 3), (1, 1)), ((0, 4), (4, 0)), ((1, 0), (3, 2)),
   ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 2), (3, 4)),
   ((2, 2), (4, 3)), ((2, 4), (4, 2))]
lemma interactionIArcs_def :
    interactionIArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (2, 3)),
       ((0, 2), (2, 0)), ((0, 3), (1, 1)), ((0, 4), (4, 0)), ((1, 0), (3, 2)),
       ((1, 1), (3, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 2), (3, 4)),
       ((2, 2), (4, 3)), ((2, 4), (4, 2))] := rfl

/-- Five-state interaction (I) from Figure 2 (`irrq.tex:429-481`). -/
def interactionI : Interaction (Fin 5) := ofArcList 5 interactionIArcs
lemma interactionI_def : interactionI = ofArcList 5 interactionIArcs := rfl

/-- `interactionI` is site-swap symmetric (`irrq.tex:429-481`). -/
theorem interactionI_isSwapSymmetric : interactionI.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionI` is exchangeable (`irrq.tex:429-481`). -/
theorem interactionI_isExchangeable : interactionI.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(1, 1), (3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(0, 1), (1, 0), (3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(2, 2), (4, 3)])]) (by decide)

/-- `interactionI` is separable (`irrq.tex:429-481`). -/
theorem interactionI_isSeparable : interactionI.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 2, -4]) (by decide)

/-- Arc list of Figure 2 (J) (`irrq.tex:483-533`). -/
def interactionJArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (3, 1)),
   ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 4), (4, 3))]
lemma interactionJArcs_def :
    interactionJArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (3, 1)),
       ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (J) from Figure 2 (`irrq.tex:483-533`). -/
def interactionJ : Interaction (Fin 5) := ofArcList 5 interactionJArcs
lemma interactionJ_def : interactionJ = ofArcList 5 interactionJArcs := rfl

/-- `interactionJ` is site-swap symmetric (`irrq.tex:483-533`). -/
theorem interactionJ_isSwapSymmetric : interactionJ.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionJ` is exchangeable (`irrq.tex:483-533`). -/
theorem interactionJ_isExchangeable : interactionJ.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(3, 3), (1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]), ((2, 4), [(4, 2)]),
     ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionJ` is separable (`irrq.tex:483-533`). -/
theorem interactionJ_isSeparable : interactionJ.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 2, -2, 1, 4]) (by decide)

/-- Arc list of Figure 2 (K) (`irrq.tex:535-586`). -/
def interactionKArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
   ((0, 3), (4, 4)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (3, 1)),
   ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 0), (4, 4)),
   ((3, 4), (4, 3))]
lemma interactionKArcs_def :
    interactionKArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
       ((0, 3), (4, 4)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (3, 1)),
       ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 0), (4, 4)),
       ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (K) from Figure 2 (`irrq.tex:535-586`). -/
def interactionK : Interaction (Fin 5) := ofArcList 5 interactionKArcs
lemma interactionK_def : interactionK = ofArcList 5 interactionKArcs := rfl

/-- `interactionK` is site-swap symmetric (`irrq.tex:535-586`). -/
theorem interactionK_isSwapSymmetric : interactionK.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionK` is exchangeable (`irrq.tex:535-586`). -/
theorem interactionK_isExchangeable : interactionK.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(3, 3), (1, 0)]), ((0, 2), [(2, 0)]),
     ((0, 3), [(4, 4), (3, 0)]), ((0, 4), [(4, 0)]),
     ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]), ((1, 4), [(4, 1)]),
     ((2, 3), [(3, 2)]), ((2, 4), [(4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionK` is separable (`irrq.tex:535-586`). -/
theorem interactionK_isSeparable : interactionK.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 4, -4, 2, 1]) (by decide)

/-- Arc list of Figure 2 (L) (`irrq.tex:588-639`). -/
def interactionLArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (4, 4)),
   ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 1), (4, 4)),
   ((3, 4), (4, 3))]
lemma interactionLArcs_def :
    interactionLArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (4, 4)),
       ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 1), (4, 4)),
       ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (L) from Figure 2 (`irrq.tex:588-639`). -/
def interactionL : Interaction (Fin 5) := ofArcList 5 interactionLArcs
lemma interactionL_def : interactionL = ofArcList 5 interactionLArcs := rfl

/-- `interactionL` is site-swap symmetric (`irrq.tex:588-639`). -/
theorem interactionL_isSwapSymmetric : interactionL.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionL` is exchangeable (`irrq.tex:588-639`). -/
theorem interactionL_isExchangeable : interactionL.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(3, 3), (1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]),
     ((1, 3), [(4, 4), (3, 1)]), ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionL` is separable (`irrq.tex:588-639`). -/
theorem interactionL_isSeparable : interactionL.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 4, -4, 2, 3]) (by decide)

/-- Arc list of Figure 2 (M) (`irrq.tex:641-692`). -/
def interactionMArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (3, 1)),
   ((1, 4), (4, 1)), ((2, 3), (4, 4)), ((2, 4), (4, 2)), ((3, 2), (4, 4)),
   ((3, 4), (4, 3))]
lemma interactionMArcs_def :
    interactionMArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (3, 3)), ((1, 3), (3, 1)),
       ((1, 4), (4, 1)), ((2, 3), (4, 4)), ((2, 4), (4, 2)), ((3, 2), (4, 4)),
       ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (M) from Figure 2 (`irrq.tex:641-692`). -/
def interactionM : Interaction (Fin 5) := ofArcList 5 interactionMArcs
lemma interactionM_def : interactionM = ofArcList 5 interactionMArcs := rfl

/-- `interactionM` is site-swap symmetric (`irrq.tex:641-692`). -/
theorem interactionM_isSwapSymmetric : interactionM.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionM` is exchangeable (`irrq.tex:641-692`). -/
theorem interactionM_isExchangeable : interactionM.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(3, 3), (1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(4, 4), (3, 2)]), ((2, 4), [(4, 2)]),
     ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionM` is separable (`irrq.tex:641-692`). -/
theorem interactionM_isSeparable : interactionM.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 4, -4, 2, -1]) (by decide)

/-- Arc list of Figure 2 (N) (`irrq.tex:694-744`). -/
def interactionNArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (3, 4)),
   ((0, 2), (2, 0)), ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (4, 3)),
   ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2))]
lemma interactionNArcs_def :
    interactionNArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 1), (3, 4)),
       ((0, 2), (2, 0)), ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 0), (4, 3)),
       ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2))] := rfl

/-- Five-state interaction (N) from Figure 2 (`irrq.tex:694-744`). -/
def interactionN : Interaction (Fin 5) := ofArcList 5 interactionNArcs
lemma interactionN_def : interactionN = ofArcList 5 interactionNArcs := rfl

/-- `interactionN` is site-swap symmetric (`irrq.tex:694-744`). -/
theorem interactionN_isSwapSymmetric : interactionN.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionN` is exchangeable (`irrq.tex:694-744`). -/
theorem interactionN_isExchangeable : interactionN.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]), ((2, 4), [(4, 2)]),
     ((3, 4), [(0, 1), (1, 0), (4, 3)])]) (by decide)

/-- `interactionN` is separable (`irrq.tex:694-744`). -/
theorem interactionN_isSeparable : interactionN.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 3, -2]) (by decide)

/-- Arc list of Figure 2 (O) (`irrq.tex:746-797`). -/
def interactionOArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
   ((0, 3), (1, 4)), ((0, 3), (3, 0)), ((0, 4), (2, 3)), ((0, 4), (4, 0)),
   ((1, 3), (3, 1)), ((2, 4), (4, 2)), ((3, 0), (4, 1)), ((3, 2), (4, 0)),
   ((3, 4), (4, 3))]
lemma interactionOArcs_def :
    interactionOArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
       ((0, 3), (1, 4)), ((0, 3), (3, 0)), ((0, 4), (2, 3)), ((0, 4), (4, 0)),
       ((1, 3), (3, 1)), ((2, 4), (4, 2)), ((3, 0), (4, 1)), ((3, 2), (4, 0)),
       ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (O) from Figure 2 (`irrq.tex:746-797`). -/
def interactionO : Interaction (Fin 5) := ofArcList 5 interactionOArcs
lemma interactionO_def : interactionO = ofArcList 5 interactionOArcs := rfl

/-- `interactionO` is site-swap symmetric (`irrq.tex:746-797`). -/
theorem interactionO_isSwapSymmetric : interactionO.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionO` is exchangeable (`irrq.tex:746-797`). -/
theorem interactionO_isExchangeable : interactionO.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(0, 3), (3, 0), (4, 1)]), ((2, 3), [(0, 4), (4, 0), (3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionO` is separable (`irrq.tex:746-797`). -/
theorem interactionO_isSeparable : interactionO.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 3, 2]) (by decide)

/-- Arc list of Figure 2 (P) (`irrq.tex:799-849`). -/
def interactionPArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
   ((0, 3), (4, 4)), ((0, 4), (4, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)),
   ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 0), (4, 4)), ((3, 4), (4, 3))]
lemma interactionPArcs_def :
    interactionPArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
       ((0, 3), (4, 4)), ((0, 4), (4, 0)), ((1, 3), (3, 1)), ((1, 4), (4, 1)),
       ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 0), (4, 4)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (P) from Figure 2 (`irrq.tex:799-849`). -/
def interactionP : Interaction (Fin 5) := ofArcList 5 interactionPArcs
lemma interactionP_def : interactionP = ofArcList 5 interactionPArcs := rfl

/-- `interactionP` is site-swap symmetric (`irrq.tex:799-849`). -/
theorem interactionP_isSwapSymmetric : interactionP.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionP` is exchangeable (`irrq.tex:799-849`). -/
theorem interactionP_isExchangeable : interactionP.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(4, 4), (3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]), ((2, 4), [(4, 2)]),
     ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionP` is separable (`irrq.tex:799-849`). -/
theorem interactionP_isSeparable : interactionP.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 4, 2]) (by decide)

/-- Arc list of Figure 2 (Q) (`irrq.tex:851-901`). -/
def interactionQArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 3), (2, 4)), ((1, 3), (3, 1)),
   ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((3, 1), (4, 2)), ((3, 4), (4, 3))]
lemma interactionQArcs_def :
    interactionQArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 3), (2, 4)), ((1, 3), (3, 1)),
       ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((3, 1), (4, 2)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (Q) from Figure 2 (`irrq.tex:851-901`). -/
def interactionQ : Interaction (Fin 5) := ofArcList 5 interactionQArcs
lemma interactionQ_def : interactionQ = ofArcList 5 interactionQArcs := rfl

/-- `interactionQ` is site-swap symmetric (`irrq.tex:851-901`). -/
theorem interactionQ_isSwapSymmetric : interactionQ.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionQ` is exchangeable (`irrq.tex:851-901`). -/
theorem interactionQ_isExchangeable : interactionQ.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]),
     ((2, 4), [(1, 3), (3, 1), (4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionQ` is separable (`irrq.tex:851-901`). -/
theorem interactionQ_isSeparable : interactionQ.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, -1, 2, 4]) (by decide)

/-- Arc list of Figure 2 (R) (`irrq.tex:903-953`). -/
def interactionRArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
   ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 3), (4, 4)), ((1, 4), (4, 1)),
   ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 1), (4, 4)), ((3, 4), (4, 3))]
lemma interactionRArcs_def :
    interactionRArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (1, 0)), ((0, 2), (2, 0)),
       ((0, 3), (3, 0)), ((0, 4), (4, 0)), ((1, 3), (4, 4)), ((1, 4), (4, 1)),
       ((2, 3), (3, 2)), ((2, 4), (4, 2)), ((3, 1), (4, 4)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (R) from Figure 2 (`irrq.tex:903-953`). -/
def interactionR : Interaction (Fin 5) := ofArcList 5 interactionRArcs
lemma interactionR_def : interactionR = ofArcList 5 interactionRArcs := rfl

/-- `interactionR` is site-swap symmetric (`irrq.tex:903-953`). -/
theorem interactionR_isSwapSymmetric : interactionR.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionR` is exchangeable (`irrq.tex:903-953`). -/
theorem interactionR_isExchangeable : interactionR.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(0, 0), (2, 1)]),
     ((1, 3), [(4, 4), (3, 1)]), ((1, 4), [(4, 1)]), ((2, 3), [(3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionR` is separable (`irrq.tex:903-953`). -/
theorem interactionR_isSeparable : interactionR.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 2, -2, 4, 3]) (by decide)

/-- Arc list of Figure 2 (S) (`irrq.tex:955-1004`). -/
def interactionSArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (1, 0)), ((0, 1), (2, 3)), ((0, 2), (2, 0)), ((0, 3), (3, 0)),
   ((0, 4), (4, 0)), ((1, 0), (3, 2)), ((1, 2), (2, 1)), ((1, 3), (3, 1)),
   ((1, 4), (4, 1)), ((2, 4), (4, 2)), ((3, 4), (4, 3))]
lemma interactionSArcs_def :
    interactionSArcs =
      [((0, 1), (1, 0)), ((0, 1), (2, 3)), ((0, 2), (2, 0)), ((0, 3), (3, 0)),
       ((0, 4), (4, 0)), ((1, 0), (3, 2)), ((1, 2), (2, 1)), ((1, 3), (3, 1)),
       ((1, 4), (4, 1)), ((2, 4), (4, 2)), ((3, 4), (4, 3))] := rfl

/-- Five-state interaction (S) from Figure 2 (`irrq.tex:955-1004`). -/
def interactionS : Interaction (Fin 5) := ofArcList 5 interactionSArcs
lemma interactionS_def : interactionS = ofArcList 5 interactionSArcs := rfl

/-- `interactionS` is site-swap symmetric (`irrq.tex:955-1004`). -/
theorem interactionS_isSwapSymmetric : interactionS.IsSwapSymmetric :=
  isSwapSymmetric_of_checkSwapSymmArcs (by decide)

/-- `interactionS` is exchangeable (`irrq.tex:955-1004`). -/
theorem interactionS_isExchangeable : interactionS.IsExchangeable :=
  isExchangeable_of_checkExchPaths5 (paths :=
    [((0, 1), [(1, 0)]), ((0, 2), [(2, 0)]), ((0, 3), [(3, 0)]),
     ((0, 4), [(4, 0)]), ((1, 2), [(2, 1)]), ((1, 3), [(3, 1)]),
     ((1, 4), [(4, 1)]), ((2, 3), [(0, 1), (1, 0), (3, 2)]),
     ((2, 4), [(4, 2)]), ((3, 4), [(4, 3)])]) (by decide)

/-- `interactionS` is separable (`irrq.tex:955-1004`). -/
theorem interactionS_isSeparable : interactionS.IsSeparable :=
  isSeparable_of_checkSepVec5 (w := [0, 1, 2, -1, 3]) (by decide)

/-! ### 3. Complete 19-Element Catalog `figIrreqList` (`main.tex:682-685, 729-734`) -/

/-- The complete list of 19 representative irreducibly quantified five-state interactions
`(A)`–`(S)` from Figure 2 (`irrq.tex:1-1006`, `main.tex:682-685, 729-734`). -/
def figIrreqList : List (Interaction (Fin 5)) :=
  [interactionA, interactionB, interactionC, interactionD, interactionE,
   interactionF, interactionG, interactionH, interactionI, interactionJ,
   interactionK, interactionL, interactionM, interactionN, interactionO,
   interactionP, interactionQ, interactionR, interactionS]

/-- Definitional unfolding of `figIrreqList`. -/
lemma figIrreqList_def :
    figIrreqList =
      [interactionA, interactionB, interactionC, interactionD, interactionE,
       interactionF, interactionG, interactionH, interactionI, interactionJ,
       interactionK, interactionL, interactionM, interactionN, interactionO,
       interactionP, interactionQ, interactionR, interactionS] := rfl

/-- `figIrreqList` contains 19 interactions. -/
@[simp]
lemma figIrreqList_length : figIrreqList.length = 19 := rfl

/-- Every interaction in `figIrreqList` is exchangeable. -/
theorem forall_mem_figIrreqList_isExchangeable :
    ∀ J ∈ figIrreqList, J.IsExchangeable := by
  intro J hJ
  simp only [figIrreqList_def, List.mem_cons, List.not_mem_nil, or_false] at hJ
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [interactionA_isExchangeable, interactionB_isExchangeable, interactionC_isExchangeable,
    interactionD_isExchangeable, interactionE_isExchangeable, interactionF_isExchangeable,
    interactionG_isExchangeable, interactionH_isExchangeable, interactionI_isExchangeable,
    interactionJ_isExchangeable, interactionK_isExchangeable, interactionL_isExchangeable,
    interactionM_isExchangeable, interactionN_isExchangeable, interactionO_isExchangeable,
    interactionP_isExchangeable, interactionQ_isExchangeable, interactionR_isExchangeable,
    interactionS_isExchangeable]

/-- Every interaction in `figIrreqList` is separable. -/
theorem forall_mem_figIrreqList_isSeparable :
    ∀ J ∈ figIrreqList, J.IsSeparable := by
  intro J hJ
  simp only [figIrreqList_def, List.mem_cons, List.not_mem_nil, or_false] at hJ
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [interactionA_isSeparable, interactionB_isSeparable, interactionC_isSeparable,
    interactionD_isSeparable, interactionE_isSeparable, interactionF_isSeparable,
    interactionG_isSeparable, interactionH_isSeparable, interactionI_isSeparable,
    interactionJ_isSeparable, interactionK_isSeparable, interactionL_isSeparable,
    interactionM_isSeparable, interactionN_isSeparable, interactionO_isSeparable,
    interactionP_isSeparable, interactionQ_isSeparable, interactionR_isSeparable,
    interactionS_isSeparable]

end Papers.arxiv_2410_11292
