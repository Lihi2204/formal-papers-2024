module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subramanian Arumugam, Suresh Manjanath
   Hegde, Shashanka Kulamarva, "An improved upper bound for the domination number of a graph",
   arXiv:2401.02765v2, https://arxiv.org/abs/2401.02765v2, DOI:
   https://doi.org/10.1007/s12044-025-00850-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02765.Characterization
public import Papers.arxiv_2401_02765.Preliminaries

/-!
# Characterization Witnesses and Condition `(C)` Counterexamples

Concrete positive/negative witnesses for `Papers.arxiv_2401_02765.IsSqrtDomFamily` ($P_4$,
$C_5$, $K_4$, $K_{1,4}$, and the $k = 3$ specialization `figureOneExampleGraph` of Figure 1
with nonempty $V_{k+1}$) and compiling counterexamples (`literalErratumGraph` and
`converseProofGapGraph`) documenting the statement discrepancies in Condition `(C)` of
Definition 2.2 in `Domination.tex` (`arXiv:2401.02765v2`).

## Main declarations

- **Membership, Figure 1, and non-membership witnesses**:
  `Papers.arxiv_2401_02765.isSqrtDomFamily_pathGraph_four`,
  `Papers.arxiv_2401_02765.isSqrtDomFamily_cycleGraph_five`,
  `Papers.arxiv_2401_02765.not_isSqrtDomFamily_top_fin_four`,
  `Papers.arxiv_2401_02765.not_isSqrtDomFamily_starGraph_fin_five`,
  `Papers.arxiv_2401_02765.figureOneExamplePart`,
  `Papers.arxiv_2401_02765.figureOneExampleCross`,
  `Papers.arxiv_2401_02765.instDecidableFigureOneExampleCross`,
  `Papers.arxiv_2401_02765.figureOneExampleGraph`,
  `Papers.arxiv_2401_02765.figureOneExampleGraph_connected`,
  `Papers.arxiv_2401_02765.figureOneExampleGraph_isSqrtDomConstruction`,
  `Papers.arxiv_2401_02765.figureOneExampleGraph_isSqrtDomFamily`,
  `Papers.arxiv_2401_02765.figureOneExampleGraph_dominationNumber`.
- **Literal Condition `(C)` counterexample**:
  `Papers.arxiv_2401_02765.literalErratumPart`,
  `Papers.arxiv_2401_02765.literalErratumH2`,
  `Papers.arxiv_2401_02765.instDecidableRelLiteralErratumH2Adj`,
  `Papers.arxiv_2401_02765.literalErratumGraph`,
  `Papers.arxiv_2401_02765.literalErratumGraph_connected`,
  `Papers.arxiv_2401_02765.literalErratumGraph_isLiteralSqrtDomFamily`,
  `Papers.arxiv_2401_02765.literalErratumGraph_dominationNumber`,
  `Papers.arxiv_2401_02765.not_dominationNumber_eq_sqrt_literalErratumGraph`,
  `Papers.arxiv_2401_02765.not_isSqrtDomFamily_literalErratumGraph`.
- **Converse restriction witness**:
  `Papers.arxiv_2401_02765.converseProofGapH1`,
  `Papers.arxiv_2401_02765.instDecidableRelConverseProofGapH1Adj`,
  `Papers.arxiv_2401_02765.converseProofGapGraph`,
  `Papers.arxiv_2401_02765.converseProofGapGraph_connected`,
  `Papers.arxiv_2401_02765.converseProofGapGraph_dominationNumber`,
  `Papers.arxiv_2401_02765.converseProofGapGraph_isSqrtDomFamily`,
  `Papers.arxiv_2401_02765.converseProofGapGraph_gap_witness`.

## Source correspondence

Corresponds to `Domination.tex` (`arXiv:2401.02765v2`), Definition 2.2, Figure 1
(lines 163–217), and Theorem 2.3 (lines 127–277). See `README.md` (`## Formalization Notes`)
for full discussion of the Condition `(C)` witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2401_02765

open SimpleGraph

/-! ### 1. Concrete Witnesses and Source-Erratum Counterexamples -/

section Witnesses

/-- Positive witness: `pathGraph 4` ($P_4$) has $\gamma = 2 = \lfloor\sqrt{4}\rfloor$ and belongs to
`Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem isSqrtDomFamily_pathGraph_four : IsSqrtDomFamily (pathGraph 4) := by
  refine (connected_dominationNumber_eq_sqrt_iff (connected_pathGraph.mpr (by decide))
    (by decide)).mp ?_
  rw [SimpleGraph.dominationNumber_pathGraph_four.1, Fintype.card_fin]
  exact (Nat.sqrt_eq 2).symm

/-- Positive witness: `cycleGraph 5` ($C_5$) has $\gamma = 2 = \lfloor\sqrt{5}\rfloor$ and belongs
to `Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem isSqrtDomFamily_cycleGraph_five : IsSqrtDomFamily (cycleGraph 5) := by
  refine (connected_dominationNumber_eq_sqrt_iff (connected_cycleGraph (by decide))
    (by decide)).mp ?_
  rw [cycleGraphFive_dominationNumber, Fintype.card_fin]
  exact (Nat.sqrt_add_eq 2 (by decide : 1 ≤ 2 + 2)).symm

/-- Negative witness: `⊤` on `Fin 4` ($K_4$) has $\gamma = 1 \ne 2 = \lfloor\sqrt{4}\rfloor$ and
does not belong to `Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem not_isSqrtDomFamily_top_fin_four : ¬ IsSqrtDomFamily (⊤ : SimpleGraph (Fin 4)) := by
  intro hfam
  have heq := (connected_dominationNumber_eq_sqrt_iff connected_top (by decide)).mpr hfam
  rw [Fintype.card_fin, Nat.sqrt_eq 2] at heq
  have hle : (⊤ : SimpleGraph (Fin 4)).dominationNumber ≤ 1 :=
    ((⊤ : SimpleGraph (Fin 4)).dominationNumber_le_of_isDominatingSet (S := {0}) fun v hv ↦
      ⟨0, by simp, by simpa [eq_comm] using hv⟩).trans_eq (Finset.card_singleton 0)
  rw [heq] at hle
  omega

/-- Negative witness: `starGraph (0 : Fin 5)` ($K_{1,4}$) has
$\gamma = 1 \ne 2 = \lfloor\sqrt{5}\rfloor$ and does not belong to
`Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem not_isSqrtDomFamily_starGraph_fin_five :
    ¬ IsSqrtDomFamily (starGraph (0 : Fin 5)) := by
  intro hfam
  have heq := (connected_dominationNumber_eq_sqrt_iff (connected_starGraph 0)
    (by decide)).mpr hfam
  rw [Fintype.card_fin, Nat.sqrt_add_eq 2 (by decide : 1 ≤ 2 + 2)] at heq
  have hle : (starGraph (0 : Fin 5)).dominationNumber ≤ 1 :=
    ((starGraph (0 : Fin 5)).dominationNumber_le_of_isDominatingSet (S := {0}) fun v hv ↦
      ⟨0, by simp, (isUniversal_starGraph_self (by simpa [eq_comm] using hv)).symm⟩).trans_eq
      (Finset.card_singleton 0)
  omega

/-- Partition map `Fin 9 → Option (Fin 3)` for Figure 1 ($k = 3$):
`{0, 1} ↦ some 0` ($V_1 = \{v_1^1, v_1^2\}$), `{2, 3} ↦ some 1` ($V_2 = \{v_2^1, v_2^2\}$),
`{4, 5} ↦ some 2` ($V_3 = \{v_3^1, v_3^2\}$), and `{6, 7, 8} ↦ none`
($V_4 = \{v_4^1, v_4^2, v_4^3\}$). -/
def figureOneExamplePart (w : Fin 9) : Option (Fin 3) :=
  if h : w.1 < 6 then some ⟨w.1 / 2, by omega⟩ else none

/-- Cross-adjacency from $V_4 = \{6, 7, 8\}$ to $H_1 = P_3$ in Figure 1
(`Domination.tex:203-208`): vertices `6` ($v_4^1$) and `7` ($v_4^2$) are adjacent to `{0, 1}`
($\{v_1, v_2\}$), and vertex `8` ($v_4^3$) is adjacent to `{1, 2}` ($\{v_2, v_3\}$). -/
def figureOneExampleCross (w : Fin 9) (i : Fin 3) : Prop :=
  ((w.1 = 6 ∨ w.1 = 7) ∧ (i = 0 ∨ i = 1)) ∨ (w.1 = 8 ∧ (i = 1 ∨ i = 2))

/-- Decidability of `Papers.arxiv_2401_02765.figureOneExampleCross`. -/
instance instDecidableFigureOneExampleCross (w : Fin 9) (i : Fin 3) :
    Decidable (figureOneExampleCross w i) :=
  inferInstanceAs
    (Decidable (((w.1 = 6 ∨ w.1 = 7) ∧ (i = 0 ∨ i = 1)) ∨ (w.1 = 8 ∧ (i = 1 ∨ i = 2))))

/-- Concrete 12-vertex graph ($k = 3$) instantiating Figure 1
(`Domination.tex:163-217`) with $H_1 = P_3$, edgeless $H_2$ on `Fin 9`, $|V_1| = |V_2| = |V_3| = 2$,
and nonempty $|V_4| = 3$. -/
def figureOneExampleGraph : SimpleGraph (Fin 3 ⊕ Fin 9) :=
  sqrtDomGlue (pathGraph 3) (⊥ : SimpleGraph (Fin 9)) figureOneExamplePart figureOneExampleCross

/-- `Papers.arxiv_2401_02765.figureOneExampleGraph` is connected. -/
theorem figureOneExampleGraph_connected : figureOneExampleGraph.Connected := by
  refine (connected_iff figureOneExampleGraph).mpr ⟨fun x y ↦ ?_, ⟨.inl 0⟩⟩
  have h01 : figureOneExampleGraph.Adj (.inl 0) (.inl 1) := by
    simp [figureOneExampleGraph, pathGraph_adj]
  have h12 : figureOneExampleGraph.Adj (.inl 1) (.inl 2) := by
    simp [figureOneExampleGraph, pathGraph_adj]
  have h0inl : ∀ i : Fin 3, figureOneExampleGraph.Reachable (.inl 0) (.inl i) := fun i ↦ by
    fin_cases i
    · rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  have hto : ∀ z : Fin 3 ⊕ Fin 9, figureOneExampleGraph.Reachable (.inl 0) z := fun z ↦ by
    rcases z with i | w
    · exact h0inl i
    · fin_cases w
      · exact Adj.reachable (by simp [figureOneExampleGraph, figureOneExamplePart])
      · exact Adj.reachable (by simp [figureOneExampleGraph, figureOneExamplePart])
      · exact h01.reachable.trans
          (Adj.reachable (by simp [figureOneExampleGraph, figureOneExamplePart]))
      · exact h01.reachable.trans
          (Adj.reachable (by simp [figureOneExampleGraph, figureOneExamplePart]))
      · exact (h01.reachable.trans h12.reachable).trans
          (Adj.reachable (by simp [figureOneExampleGraph, figureOneExamplePart]))
      · exact (h01.reachable.trans h12.reachable).trans
          (Adj.reachable (by simp [figureOneExampleGraph, figureOneExamplePart]))
      · exact Adj.reachable
          (by simp [figureOneExampleGraph, figureOneExamplePart, figureOneExampleCross])
      · exact Adj.reachable
          (by simp [figureOneExampleGraph, figureOneExamplePart, figureOneExampleCross])
      · exact h01.reachable.trans (Adj.reachable
          (by simp [figureOneExampleGraph, figureOneExamplePart, figureOneExampleCross]))
  exact (hto x).symm.trans (hto y)

private lemma card_sqrtDomH2SubVerts_figureOne (I : Finset (Fin 3)) :
    2 * I.card ≤ (sqrtDomH2SubVerts figureOneExamplePart figureOneExampleCross I).card := by
  let f₀ : Fin 3 → Fin 9 := fun i ↦ ⟨2 * i.1, by omega⟩
  let f₁ : Fin 3 → Fin 9 := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  have hf₀ : Function.Injective f₀ := fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [f₀] at hv; omega)
  have hf₁ : Function.Injective f₁ := fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [f₁] at hv; omega)
  have hdisj : Disjoint (I.image f₀) (I.image f₁) := by
    rw [Finset.disjoint_left]; rintro _ hw₀ hw₁
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw₀
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hw₁
    have hv := congrArg Fin.val hb; dsimp [f₀, f₁] at hv; omega
  have hsub : I.image f₀ ∪ I.image f₁ ⊆
      sqrtDomH2SubVerts figureOneExamplePart figureOneExampleCross I := by
    intro w hw; rw [mem_sqrtDomH2SubVerts]
    rcases Finset.mem_union.mp hw with hw₀ | hw₁
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw₀
      have hpa : figureOneExamplePart (f₀ a) = some a := by
        have hlt : (f₀ a).1 < 6 := by dsimp [f₀]; omega
        simp only [figureOneExamplePart, hlt, ↓reduceDIte, Option.some.injEq]
        ext; dsimp [f₀]; omega
      simpa [hpa] using ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw₁
      have hpa : figureOneExamplePart (f₁ a) = some a := by
        have hlt : (f₁ a).1 < 6 := by dsimp [f₁]; omega
        simp only [figureOneExamplePart, hlt, ↓reduceDIte, Option.some.injEq]
        ext; dsimp [f₁]; omega
      simpa [hpa] using ha
  calc 2 * I.card
      = (I.image f₀).card + (I.image f₁).card := by
        rw [Finset.card_image_of_injective _ hf₀, Finset.card_image_of_injective _ hf₁]; ring
    _ = (I.image f₀ ∪ I.image f₁).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (sqrtDomH2SubVerts figureOneExamplePart figureOneExampleCross I).card :=
        Finset.card_le_card hsub

/-- The Figure 1 data (`pathGraph 3`, `⊥ : SimpleGraph (Fin 9)`, `figureOneExamplePart`,
`figureOneExampleCross`) satisfies `Papers.arxiv_2401_02765.IsSqrtDomConstruction` with a
3-element nonempty $V_{k+1}$ block (`{6, 7, 8}`). -/
theorem figureOneExampleGraph_isSqrtDomConstruction :
    IsSqrtDomConstruction (pathGraph 3) (⊥ : SimpleGraph (Fin 9))
      figureOneExamplePart figureOneExampleCross := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i _
    refine ⟨⟨2 * i.1, by omega⟩, ?_⟩
    have hlt : 2 * i.1 < 6 := by omega
    simp only [figureOneExamplePart, hlt, ↓reduceDIte, Option.some.injEq]
    ext; simp
  · decide
  · intro I S hdom hScard
    have hsub : sqrtDomH2SubVerts figureOneExamplePart figureOneExampleCross I ⊆ S := by
      intro v hv
      by_contra hvS
      obtain ⟨_, _, hadj⟩ := hdom v hv hvS
      exact hadj
    have hle := (card_sqrtDomH2SubVerts_figureOne I).trans (Finset.card_le_card hsub)
    omega

/-- `Papers.arxiv_2401_02765.figureOneExampleGraph` belongs to
`Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem figureOneExampleGraph_isSqrtDomFamily : IsSqrtDomFamily figureOneExampleGraph :=
  sqrtDomGlue_isSqrtDomFamily figureOneExampleGraph_isSqrtDomConstruction

/-- `Papers.arxiv_2401_02765.figureOneExampleGraph` has domination number
`3 = \lfloor\sqrt{12}\rfloor`. -/
theorem figureOneExampleGraph_dominationNumber : figureOneExampleGraph.dominationNumber = 3 := by
  have heq := sqrtDomGlue_dominationNumber_eq_sqrt figureOneExampleGraph_isSqrtDomConstruction
  have hsq : Nat.sqrt (Fintype.card (Fin 3 ⊕ Fin 9)) = 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.sqrt_add_eq 3 (a := 3) (by decide)
  exact heq.trans hsq

/-- Partition map `Fin 6 → Option (Fin 3)` sending `{0, 1} ↦ some 0`, `{2, 3} ↦ some 1`, and
`{4, 5} ↦ some 2` (with `V₄ = ∅`). -/
def literalErratumPart (w : Fin 6) : Option (Fin 3) := some ⟨w.1 / 2, by omega⟩

/-- Graph `H₂` on `Fin 6` for the literal Condition `(C)` counterexample: vertex `0` is adjacent
to `{2, 3, 4, 5}`, and `1` is isolated. -/
def literalErratumH2 : SimpleGraph (Fin 6) where
  Adj u v := (u = 0 ∧ 2 ≤ v.1) ∨ (v = 0 ∧ 2 ≤ u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

/-- Decidable adjacency for `Papers.arxiv_2401_02765.literalErratumH2`. -/
instance instDecidableRelLiteralErratumH2Adj : DecidableRel literalErratumH2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ 2 ≤ v.1) ∨ (v = 0 ∧ 2 ≤ u.1)))

/-- A 9-vertex connected graph satisfying the literal compiled Condition `(C)` of
`Papers.arxiv_2401_02765.IsLiteralSqrtDomFamily` while having
$\gamma = 2 \ne 3 = \lfloor\sqrt{9}\rfloor$. -/
def literalErratumGraph : SimpleGraph (Fin 3 ⊕ Fin 6) :=
  sqrtDomGlue (⊤ : SimpleGraph (Fin 3)) literalErratumH2 literalErratumPart (fun _ _ ↦ False)

/-- `Papers.arxiv_2401_02765.literalErratumGraph` is connected. -/
theorem literalErratumGraph_connected : literalErratumGraph.Connected := by
  refine (connected_iff literalErratumGraph).mpr ⟨fun x y ↦ ?_, ⟨.inl 0⟩⟩
  have h0inl : ∀ i : Fin 3, literalErratumGraph.Reachable (.inl 0) (.inl i) := fun i ↦ by
    rcases eq_or_ne 0 i with rfl | hne
    · rfl
    · exact Adj.reachable (by simpa [literalErratumGraph] using hne)
  have hto : ∀ z : Fin 3 ⊕ Fin 6, literalErratumGraph.Reachable (.inl 0) z := fun z ↦ by
    rcases z with i | w
    · exact h0inl i
    · exact (h0inl ⟨w.1 / 2, by omega⟩).trans
        (Adj.reachable (by simp [literalErratumGraph, literalErratumPart]))
  exact (hto x).symm.trans (hto y)

private lemma card_sqrtDomH2SubVerts_literalErratum (I : Finset (Fin 3)) :
    2 * I.card ≤ (sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I).card := by
  let f₀ : Fin 3 → Fin 6 := fun i ↦ ⟨2 * i.1, by omega⟩
  let f₁ : Fin 3 → Fin 6 := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  have hf₀ : Function.Injective f₀ := fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [f₀] at hv; omega)
  have hf₁ : Function.Injective f₁ := fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [f₁] at hv; omega)
  have hdisj : Disjoint (I.image f₀) (I.image f₁) := by
    rw [Finset.disjoint_left]; rintro _ hw₀ hw₁
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw₀
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hw₁
    have hv := congrArg Fin.val hb; dsimp [f₀, f₁] at hv; omega
  have hsub : I.image f₀ ∪ I.image f₁ ⊆
      sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I := by
    intro w hw; rw [mem_sqrtDomH2SubVerts]
    rcases Finset.mem_union.mp hw with hw₀ | hw₁
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw₀
      simpa [show literalErratumPart (f₀ a) = some a by simp [literalErratumPart, f₀]] using ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw₁
      have hpa : literalErratumPart (f₁ a) = some a := by
        simp only [literalErratumPart, f₁, Option.some.injEq]; ext; simp; omega
      simpa [hpa] using ha
  calc 2 * I.card
      = (I.image f₀).card + (I.image f₁).card := by
        rw [Finset.card_image_of_injective _ hf₀, Finset.card_image_of_injective _ hf₁]; ring
    _ = (I.image f₀ ∪ I.image f₁).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I).card :=
        Finset.card_le_card hsub

/-- `Papers.arxiv_2401_02765.literalErratumGraph` satisfies the literal compiled Condition `(C)`
and belongs to `Papers.arxiv_2401_02765.IsLiteralSqrtDomFamily`. -/
theorem literalErratumGraph_isLiteralSqrtDomFamily :
    IsLiteralSqrtDomFamily literalErratumGraph := by
  refine ⟨3, Fin 6, inferInstance, ⊤, literalErratumH2, literalErratumPart,
    (fun _ _ ↦ False), ⟨by decide, ?_, ?_, ?_⟩, ⟨Iso.refl⟩⟩
  · intro i _; exact ⟨⟨2 * i.1, by omega⟩, by simp [literalErratumPart]⟩
  · intro w hw; simp [literalErratumPart] at hw
  · intro I S hSsub hSdom hScard
    have hdom := (isDominatingSet_sqrtDomH2Sub_iff literalErratumH2 literalErratumPart
      (fun _ _ ↦ False) I hSsub).mp hSdom
    have h2I := card_sqrtDomH2SubVerts_literalErratum I
    have hIpos : 0 < I.card := Nat.zero_lt_of_lt hScard
    by_cases h0I : (0 : Fin 3) ∈ I
    · by_cases h0S : (0 : Fin 6) ∈ S
      · have h1V :
            (1 : Fin 6) ∈ sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I := by
          rw [mem_sqrtDomH2SubVerts]; simpa [literalErratumPart] using h0I
        have h1S : (1 : Fin 6) ∈ S := by
          by_contra h1_not
          obtain ⟨u, _, hadj⟩ := hdom 1 h1V h1_not
          rcases hadj with ⟨h10, _⟩ | ⟨_, h12⟩
          · exact absurd h10 (by decide)
          · simp at h12
        have h01S : ({0, 1} : Finset (Fin 6)) ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨h0S, Finset.singleton_subset_iff.mpr h1S⟩
        have h2le : 2 ≤ S.card :=
          (by decide : ({0, 1} : Finset (Fin 6)).card = 2) ▸ Finset.card_le_card h01S
        have hI3 : I.card = 3 := by
          have hle3 : I.card ≤ 3 := by simpa using I.card_le_univ
          omega
        have hS2 : S.card = 2 := by omega
        have hSeq : S = {0, 1} := (Finset.eq_of_subset_of_card_le h01S (by rw [hS2]; decide)).symm
        have hIeq : I = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ I)
          (by rw [hI3, Finset.card_univ]; simp)
        have hsub0 :
            sqrtDomSetNbrInH1 literalErratumPart (fun _ _ ↦ False) S ⊆ {(0 : Fin 3)} := by
          intro i hi
          obtain ⟨w, hwS, hmatch⟩ := (mem_sqrtDomSetNbrInH1 _ _ _ _).mp hi
          rw [hSeq] at hwS
          rcases Finset.mem_insert.mp hwS with rfl | hw1
          · simp_all [literalErratumPart]
          · rw [Finset.mem_singleton.mp hw1] at hmatch; simp_all [literalErratumPart]
        have hcompl0 : sqrtDomComplNbrInH1 (⊤ : SimpleGraph (Fin 3)) I = ∅ := by
          ext j; simp [hIeq]
        rw [hcompl0, Finset.union_empty]
        exact lt_of_le_of_lt (Finset.card_le_card hsub0) (by rw [hI3]; decide)
      · have hsub :
            (sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I).erase 0 ⊆ S := by
          intro v hv
          by_contra hvS
          obtain ⟨u, huS, hadj⟩ := hdom v (Finset.mem_erase.mp hv).2 hvS
          rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (Finset.mem_erase.mp hv).1 rfl
          · exact h0S huS
        have hcard_le :
            (sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I).card - 1 ≤ S.card :=
          Finset.pred_card_le_card_erase.trans (Finset.card_le_card hsub)
        omega
    · have h0V :
          (0 : Fin 6) ∉ sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I := by
        rw [mem_sqrtDomH2SubVerts]; simpa [literalErratumPart] using h0I
      have hsub : sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I ⊆ S := by
        intro v hv
        by_contra hvS
        obtain ⟨u, huS, hadj⟩ := hdom v hv hvS
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h0V hv
        · exact h0V (hSsub huS)
      have hle := Finset.card_le_card hsub
      omega

/-- `Papers.arxiv_2401_02765.literalErratumGraph` has domination number `2`, witnessed by
`{.inl 0, .inr 0}`. -/
theorem literalErratumGraph_dominationNumber : literalErratumGraph.dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · refine (literalErratumGraph.dominationNumber_le_of_isDominatingSet
        (S := {.inl 0, .inr 0}) ?_).trans_eq (by decide)
    intro x hx
    rcases x with i | w
    · rcases eq_or_ne i 0 with rfl | hne
      · exact False.elim (hx (by simp))
      · exact ⟨.inl 0, by simp, by simp [literalErratumGraph, hne]⟩
    · rcases eq_or_ne w 0 with rfl | h0
      · exact False.elim (hx (by simp))
      · rcases eq_or_ne w 1 with rfl | h1
        · exact ⟨.inl 0, by simp, by simp [literalErratumGraph, literalErratumPart]⟩
        · have hw2 : 2 ≤ w.1 := by
            have h0' : w.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have h1' : w.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
            omega
          exact ⟨.inr 0, by simp, Or.inr ⟨rfl, hw2⟩⟩
  · by_contra hlt
    obtain ⟨D, hD, hDcard⟩ := literalErratumGraph.exists_isDominatingSet_card_eq_dominationNumber
    have hle1 : D.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨x, hx⟩
    have hDx : literalErratumGraph.IsDominatingSet
        (({x} : Finset (Fin 3 ⊕ Fin 6)) : Set (Fin 3 ⊕ Fin 6)) :=
      hD.mono (Finset.coe_subset.mpr hx)
    cases x with
    | inl i =>
      let w : Fin 6 := ⟨2 * (i + 1).1, by omega⟩
      obtain ⟨y, hy, hadj⟩ := hDx (.inr w) (by simp)
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy; subst hy
      rw [literalErratumGraph, sqrtDomGlue_adj_inr_inl] at hadj
      simp only [literalErratumPart] at hadj
      have hne : i + 1 ≠ i := by fin_cases i <;> decide
      exact hne (Fin.ext (by have hv := congrArg Fin.val hadj; dsimp [w] at hv; omega))
    | inr w =>
      let i : Fin 3 := ⟨w.1 / 2, by omega⟩ + 1
      obtain ⟨y, hy, hadj⟩ := hDx (.inl i) (by simp)
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy; subst hy
      rw [literalErratumGraph, sqrtDomGlue_adj_inl_inr] at hadj
      simp only [literalErratumPart] at hadj
      have hne : (⟨w.1 / 2, by omega⟩ : Fin 3) + 1 ≠ ⟨w.1 / 2, by omega⟩ := by
        generalize (⟨w.1 / 2, by omega⟩ : Fin 3) = a; fin_cases a <;> decide
      exact hne (by simp [i] at hadj)

/-- `Papers.arxiv_2401_02765.literalErratumGraph` fails $\gamma(G) = \lfloor\sqrt{n}\rfloor$
(`2 ≠ 3`). -/
theorem not_dominationNumber_eq_sqrt_literalErratumGraph :
    literalErratumGraph.dominationNumber ≠ Nat.sqrt (Fintype.card (Fin 3 ⊕ Fin 6)) := by
  rw [literalErratumGraph_dominationNumber, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Nat.sqrt_eq 3]
  decide

/-- `Papers.arxiv_2401_02765.literalErratumGraph` does not belong to the repaired family
`Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem not_isSqrtDomFamily_literalErratumGraph : ¬ IsSqrtDomFamily literalErratumGraph := by
  intro hfam
  have heq :=
    (connected_dominationNumber_eq_sqrt_iff literalErratumGraph_connected (by decide)).mpr hfam
  exact not_dominationNumber_eq_sqrt_literalErratumGraph heq

/-- Graph `H₁` on `Fin 3` having only the single edge `0 - 1` (vertex `2` is isolated). -/
def converseProofGapH1 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

/-- Decidable adjacency for `Papers.arxiv_2401_02765.converseProofGapH1`. -/
instance instDecidableRelConverseProofGapH1Adj : DecidableRel converseProofGapH1.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))

/-- A 9-vertex connected graph with $\gamma = 3 = \lfloor\sqrt{9}\rfloor$ demonstrating why
`N_{H₁}(S)` must be intersected with `I` in the repaired Condition `(C)` for the converse proof. -/
def converseProofGapGraph : SimpleGraph (Fin 3 ⊕ Fin 6) :=
  sqrtDomGlue converseProofGapH1 literalErratumH2 literalErratumPart (fun _ _ ↦ False)

/-- `Papers.arxiv_2401_02765.converseProofGapGraph` is connected. -/
theorem converseProofGapGraph_connected : converseProofGapGraph.Connected := by
  refine (connected_iff converseProofGapGraph).mpr ⟨fun x y ↦ ?_, ⟨.inr 0⟩⟩
  have h0inl0 : converseProofGapGraph.Adj (.inr 0) (.inl 0) := by
    simp [converseProofGapGraph, literalErratumPart]
  have h0inr2 : converseProofGapGraph.Adj (.inr 0) (.inr 2) := by
    simp [converseProofGapGraph, literalErratumH2]
  have h0inr4 : converseProofGapGraph.Adj (.inr 0) (.inr 4) := by
    simp [converseProofGapGraph, literalErratumH2]
  have hto : ∀ z : Fin 3 ⊕ Fin 6, converseProofGapGraph.Reachable (.inr 0) z := fun z ↦ by
    rcases z with i | w
    · fin_cases i
      · exact h0inl0.reachable
      · exact h0inr2.reachable.trans (Adj.reachable (by
          simp [converseProofGapGraph, literalErratumPart]))
      · exact h0inr4.reachable.trans (Adj.reachable (by
          simp [converseProofGapGraph, literalErratumPart]))
    · rcases eq_or_ne w 0 with rfl | h0
      · rfl
      · rcases eq_or_ne w 1 with rfl | h1
        · exact h0inl0.reachable.trans (Adj.reachable (by
            simp [converseProofGapGraph, literalErratumPart]))
        · have hw2 : 2 ≤ w.1 := by
            have h0' : w.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have h1' : w.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
            omega
          exact Adj.reachable (Or.inl ⟨rfl, hw2⟩)
  exact (hto x).symm.trans (hto y)

/-- `Papers.arxiv_2401_02765.converseProofGapGraph` has domination number
`3 = \lfloor\sqrt{9}\rfloor`. -/
theorem converseProofGapGraph_dominationNumber : converseProofGapGraph.dominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hdom : converseProofGapGraph.IsDominatingSet
        (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 6)) :=
      isDominatingSet_inl_sqrtDomGlue converseProofGapH1 literalErratumH2 literalErratumPart
        (fun _ _ ↦ False) (fun w hw ↦ by simp [literalErratumPart] at hw)
    let D₀ : Finset (Fin 3 ⊕ Fin 6) := Finset.univ.image Sum.inl
    have hD₀ : converseProofGapGraph.IsDominatingSet (D₀ : Set (Fin 3 ⊕ Fin 6)) := by
      simpa [D₀] using hdom
    exact (converseProofGapGraph.dominationNumber_le_of_isDominatingSet hD₀).trans_eq (by decide)
  · obtain ⟨D, hD, hDcard⟩ :=
      converseProofGapGraph.exists_isDominatingSet_card_eq_dominationNumber
    have hcov : ∀ v : Fin 3 ⊕ Fin 6,
        ∃ u ∈ D, u = v ∨ converseProofGapGraph.Adj v u := fun v ↦ by
      by_cases hmem : v ∈ (D : Set (Fin 3 ⊕ Fin 6))
      · exact ⟨v, Finset.mem_coe.mp hmem, Or.inl rfl⟩
      · obtain ⟨u, hu, hadj⟩ := hD v hmem
        exact ⟨u, Finset.mem_coe.mp hu, Or.inr hadj⟩
    obtain ⟨a, haD, ha⟩ := hcov (.inr 1)
    obtain ⟨b, hbD, hb⟩ := hcov (.inl 2)
    obtain ⟨c, hcD, hc⟩ := hcov (.inr 2)
    have haA : a ∈ ({.inl 0, .inr 1} : Finset (Fin 3 ⊕ Fin 6)) := by
      rcases a with i | w
      · fin_cases i <;> simp_all [converseProofGapGraph, literalErratumPart]
      · fin_cases w <;> simp_all [converseProofGapGraph, literalErratumH2]
    have hbB : b ∈ ({.inl 2, .inr 4, .inr 5} : Finset (Fin 3 ⊕ Fin 6)) := by
      rcases b with i | w
      · fin_cases i <;> simp_all [converseProofGapGraph, converseProofGapH1]
      · fin_cases w <;> simp_all [converseProofGapGraph, literalErratumPart]
    have hcC : c ∈ ({.inl 1, .inr 0, .inr 2} : Finset (Fin 3 ⊕ Fin 6)) := by
      rcases c with i | w
      · fin_cases i <;> simp_all [converseProofGapGraph, literalErratumPart]
      · fin_cases w <;> simp_all [converseProofGapGraph, literalErratumH2]
    have hab : a ≠ b := by
      rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton] at haA hbB
      rcases haA with rfl | rfl <;> simp at hbB
    have hac : a ≠ c := by
      rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton] at haA hcC
      rcases haA with rfl | rfl <;> simp at hcC
    have hbc : b ≠ c := by
      rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton] at hbB hcC
      rcases hbB with rfl | rfl | rfl <;> simp at hcC
    have hsub : ({a, b, c} : Finset (Fin 3 ⊕ Fin 6)) ⊆ D :=
      Finset.insert_subset_iff.mpr ⟨haD, Finset.insert_subset_iff.mpr ⟨hbD,
        Finset.singleton_subset_iff.mpr hcD⟩⟩
    have h3 : ({a, b, c} : Finset (Fin 3 ⊕ Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    rw [← hDcard]
    exact h3.symm.le.trans (Finset.card_le_card hsub)

/-- `Papers.arxiv_2401_02765.converseProofGapGraph` belongs to
`Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem converseProofGapGraph_isSqrtDomFamily : IsSqrtDomFamily converseProofGapGraph := by
  refine (connected_dominationNumber_eq_sqrt_iff converseProofGapGraph_connected
    (by decide)).mp ?_
  rw [converseProofGapGraph_dominationNumber, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Nat.sqrt_eq 3]

/-- On `Papers.arxiv_2401_02765.converseProofGapGraph`, taking $I = \{1, 2\}$ and $S = \{0\}$
shows that `S` dominates $V(H_2^I)$ inside $H_2$ with $|S| < |I|$, yet
$|N_{H_1}(S) \cup N_{H_1^I}(\overline{I})| \ge |I|$ when `N_{H₁}(S)` is not intersected with `I`,
whereas intersecting `N_{H₁}(S)` with `I` satisfies `< |I|`. -/
theorem converseProofGapGraph_gap_witness :
    let I : Finset (Fin 3) := {1, 2}
    let S : Finset (Fin 6) := {0}
    (∀ v ∈ sqrtDomH2SubVerts literalErratumPart (fun _ _ ↦ False) I, v ∉ S →
      ∃ u ∈ S, literalErratumH2.Adj v u) ∧
    S.card < I.card ∧
    I.card ≤ (sqrtDomSetNbrInH1 literalErratumPart (fun _ _ ↦ False) S ∪
      sqrtDomComplNbrInH1 converseProofGapH1 I).card ∧
    ((sqrtDomSetNbrInH1 literalErratumPart (fun _ _ ↦ False) S ∩ I) ∪
      sqrtDomComplNbrInH1 converseProofGapH1 I).card < I.card := by
  classical
  dsimp only
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro v hv _
    rw [mem_sqrtDomH2SubVerts] at hv
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    fin_cases v <;> simp_all [literalErratumPart, literalErratumH2]
  · have h0 : (0 : Fin 3) ∈ sqrtDomSetNbrInH1 literalErratumPart (fun _ _ ↦ False) {0} :=
      (mem_sqrtDomSetNbrInH1 _ _ _ _).mpr ⟨0, Finset.mem_singleton_self 0,
        by simp [literalErratumPart]⟩
    have h1 : (1 : Fin 3) ∈ sqrtDomComplNbrInH1 converseProofGapH1 {1, 2} :=
      (mem_sqrtDomComplNbrInH1 _ _ _).mpr ⟨by simp, 0, by decide, by simp [converseProofGapH1]⟩
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆
        sqrtDomSetNbrInH1 literalErratumPart (fun _ _ ↦ False) {0} ∪
          sqrtDomComplNbrInH1 converseProofGapH1 {1, 2} :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ h0,
        Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ h1)⟩
    exact le_trans (by decide) (Finset.card_le_card hsub)
  · have hinter :
        sqrtDomSetNbrInH1 literalErratumPart (fun _ _ ↦ False) {0} ∩ {1, 2} = ∅ := by
      ext i
      simp only [Finset.mem_inter, mem_sqrtDomSetNbrInH1, Finset.mem_singleton,
        exists_eq_left, Finset.notMem_empty, iff_false, not_and]
      intro hmatch hi
      fin_cases i <;> simp_all [literalErratumPart]
    have hcompl : sqrtDomComplNbrInH1 converseProofGapH1 {1, 2} ⊆ {1} := by
      intro j hj
      rcases (mem_sqrtDomComplNbrInH1 _ _ _).mp hj with ⟨hjI, i, hiI, hadj⟩
      fin_cases j <;> fin_cases i <;> simp_all [converseProofGapH1]
    rw [hinter, Finset.empty_union]
    exact lt_of_le_of_lt (Finset.card_le_card hcompl) (by decide)

end Witnesses

end Papers.arxiv_2401_02765
