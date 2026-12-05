module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.ComparisonTheorem
public import Papers.arxiv_2410_01000.CausalGraphs

import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Directed Global Markov Bridge and Benchmark DAG Applications (Examples 1 and 2)

Transfer of Theorem 4.3 (`ComparisonTheorem.lean`) across the directed global Markov property to the
two longitudinal causal DAG benchmarks of `arXiv:2410.01000v2`:
- Example 1 (`ex1DAG`, Table 1 Set 5 vs Set 14): `ex1_theorem43_set5_vs_set14`
- Example 2 (`ex2DAG`, Table 2 Set 8 vs Set 24 and Set 1 vs Set 24):
  `ex2_theorem43_set8_vs_set24`, `ex2_theorem43_set1_vs_set24`

## Main declarations

- `Papers.«arxiv-2410.01000».ex1_theorem43_set5_vs_set14`
- `Papers.«arxiv-2410.01000».ex2_theorem43_set8_vs_set24`
- `Papers.«arxiv-2410.01000».ex2_theorem43_set1_vs_set24`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Section 4:
- Example 1 (`\label{ex:1d}`, Table 1 Set 5 vs Set 14): `ex1_theorem43_set5_vs_set14`.
- Example 2 (`\label{ex:2}`, Table 2 Set 8 vs Set 24 and Set 1 vs Set 24):
  `ex2_theorem43_set8_vs_set24`, `ex2_theorem43_set1_vs_set24`.
  In `Main.tex`, Example 1 Set 14 and Example 2 Set 24 are non-nested adjustment sets, and in
  Example 2 Set 1 vs Set 24 the union `(Set 1, Set 24)` is itself non-nested. The formalization
  applies Theorem 4.3 to the true nonparametric EIF (`trueEIF`) and supplies all required
  history-independence conditions from `IsDirectedGlobalMarkov ex2DAG (blockCondIndep X P)`.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

section GraphDSep

private lemma dSeparated_congr {V : Type*} {D : Digraph V} {A B B' C C' : Set V}
    (hB : B' = B) (hC : C' = C) (h : D.DSeparated A B C) : D.DSeparated A B' C' :=
  hB ▸ hC ▸ h

private lemma dSeparated_of_sdiff_right {V : Type*} {D : Digraph V} {A B C : Set V}
    (h : D.DSeparated A (B \ C) C) : D.DSeparated A B C := by
  rw [Digraph.dSeparated_iff] at h ⊢
  intro a ha b hb p hp
  exact h ha ⟨hb, hp.isActiveWalk.end_notMem⟩ p hp

private lemma ex1_set5_isAdjSetNode : IsAdjSetNode ex1Trt .y ![{.c02}, {.c12, .a0, .c02}] := by
  rw [isAdjSetNode_iff]; constructor
  · intro k; fin_cases k <;> simp
  · intro k j hkj; fin_cases k <;> fin_cases j <;> simp_all

private lemma ex1_set14_isAdjSetNode : IsAdjSetNode ex1Trt .y ![{.c02}, {.c12, .a0}] := by
  rw [isAdjSetNode_iff]; constructor
  · intro k; fin_cases k <;> simp
  · intro k j hkj; fin_cases k <;> fin_cases j <;> simp_all

private lemma ex2_set1_isAdjSetNode : IsAdjSetNode ex2Trt .y ![∅, {.a0, .q}] := by
  rw [isAdjSetNode_iff]; constructor
  · intro k; fin_cases k <;> simp
  · intro k j hkj; fin_cases k <;> fin_cases j <;> simp_all

private lemma ex2_set8_isAdjSetNode : IsAdjSetNode ex2Trt .y ![{.h}, {.a0, .q, .h}] := by
  rw [isAdjSetNode_iff]; constructor
  · intro k; fin_cases k <;> simp
  · intro k j hkj; fin_cases k <;> fin_cases j <;> simp_all

private lemma ex2_set24_isAdjSetNode : IsAdjSetNode ex2Trt .y ![{.h}, {.q}] := by
  rw [isAdjSetNode_iff]; constructor
  · intro k; fin_cases k <;> simp
  · intro k j hkj; fin_cases k <;> fin_cases j <;> simp_all

private lemma ex1_dSep_y_Z5_1 :
    ex1DAG.DSeparated {.y} {.c12, .a0, .c02} {.a1, .c12, .a0} := by
  refine dSeparated_of_sdiff_right ?_
  exact ex1_dSep_y_c02.mono_right (by intro v hv; simp at hv ⊢; tauto)

private lemma ex2_dSep_y_Z8_1 : ex2DAG.DSeparated {.y} {.a0, .q, .h} {.q, .a1} := by
  refine dSeparated_of_sdiff_right ?_
  exact ex2_dSep_y_a0_h_given_q_a1.mono_right (by intro v hv; simp at hv ⊢; tauto)

private lemma ex2_dSep_y_Z1_1 : ex2DAG.DSeparated {.y} {.a0, .q} {.q, .a1} := by
  refine dSeparated_of_sdiff_right ?_
  exact ex2_dSep_y_a0_given_q_a1.mono_right (by intro v hv; simp at hv ⊢; tauto)

private lemma ex2_dSep_y_a0h_given_a1a0q :
    ex2DAG.DSeparated {.y} {.a0, .h} {.a1, .a0, .q} := by
  refine dSeparated_of_sdiff_right ?_
  have hcut : ex2DAG.DSeparated {.y} {.h} {.a1, .a0, .q} :=
    dSeparated_of_moral_cut_subset isAcyclic_ex2DAG {.q, .a1} {.y}
      (by intro x hx; simp at hx ⊢; tauto) (by simp) (by simp) (by decide)
  exact hcut.mono_right (by intro v hv; simp at hv ⊢; tauto)

end GraphDSep

section CausalGraphApplications

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ} {𝒳 : V → Type*} [∀ v, MeasurableSpace (𝒳 v)]

private lemma subsigmaCondIndep_of_dSeparated {D : Digraph V} {X : ∀ v : V, Ω → 𝒳 v}
    (hX : ∀ v, Measurable (X v)) (hGM : IsDirectedGlobalMarkov D (blockCondIndep X P))
    {A B C : Set V} (hsep : D.DSeparated A B C) :
    SubsigmaCondIndep (blockSigma X C) (blockSigma X A) (blockSigma X B) P :=
  (isDirectedGlobalMarkov_blockCondIndep_iff_forall_dSeparated hX D).mp hGM hsep

omit [IsProbabilityMeasure P] in
private lemma covarSigmaOfNodeSet_le {X : ∀ v : V, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (trtNodes : Fin (p + 1) → V) (Z : Fin (p + 1) → Set V) (k : Fin (p + 1)) :
    covarSigmaOfNodeSet X trtNodes Z k ≤ mΩ := by
  rw [covarSigmaOfNodeSet_def]; exact blockSigma_le _ fun v _ ↦ hX v

omit [IsProbabilityMeasure P] in
private lemma blockSigma_nodeSet_isNestedAdjSet (X : ∀ v : V, Ω → 𝒳 v)
    (trtNodes : Fin (p + 1) → V) {Z : Fin (p + 1) → Set V}
    (hstep_mono : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 ≤ p),
      Z k ⊆ Z ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ ∧
        trtNodes k ∈ Z ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩) :
    IsNestedAdjSet (covarSigmaOfNodeSet X trtNodes Z) (pastTrtOfNodeSet trtNodes Z) := by
  rw [isNestedAdjSet_iff]
  intro k hk
  obtain ⟨hsub, hmem⟩ := hstep_mono k hk
  refine ⟨?_, fun j hj ↦ ?_, ?_⟩
  · rw [covarSigmaOfNodeSet_def, covarSigmaOfNodeSet_def]
    exact blockSigma_mono (Set.sdiff_subset_sdiff_left hsub)
  · rw [mem_pastTrtOfNodeSet_iff] at hj ⊢
    exact ⟨lt_trans hj.1 (Fin.lt_def.mpr (Nat.lt_succ_self k.1)), hsub hj.2⟩
  · rw [mem_pastTrtOfNodeSet_iff]
    exact ⟨Fin.lt_def.mpr (Nat.lt_succ_self k.1), hmem⟩

omit [IsProbabilityMeasure P] in
private lemma sup_lt_stepSigma_nodeSet_eq_blockSigma (X : ∀ v : V, Ω → 𝒳 v)
    {trtNodes : Fin (p + 1) → V} {outNode : V} {Z : Fin (p + 1) → Set V}
    (hZ : IsAdjSetNode trtNodes outNode Z) (k : Fin (p + 1)) :
    (⨆ (r : Fin (p + 1)) (_ : r < k), stepSigma (fun j ↦ X (trtNodes j))
      (covarSigmaOfNodeSet X trtNodes Z) (pastTrtOfNodeSet trtNodes Z) r) =
      blockSigma X (⋃ (r : Fin (p + 1)) (_ : r < k), insert (trtNodes r) (Z r)) := by
  simp_rw [stepSigma_nodeSet_eq_blockSigma X hZ, blockSigma_def, iSup_iUnion]

omit [IsProbabilityMeasure P] [∀ v, MeasurableSpace (𝒳 v)] in
private lemma union_isAdjSetNode {trtNodes : Fin (p + 1) → V} {outNode : V}
    {Z₁ Z₂ : Fin (p + 1) → Set V} (hZ₁ : IsAdjSetNode trtNodes outNode Z₁)
    (hZ₂ : IsAdjSetNode trtNodes outNode Z₂) :
    IsAdjSetNode trtNodes outNode (fun j ↦ Z₂ j ∪ Z₁ j) := by
  rw [isAdjSetNode_iff] at hZ₁ hZ₂ ⊢
  exact ⟨fun k hk ↦ hk.elim (hZ₂.1 k) (hZ₁.1 k),
    fun k j hkj hk ↦ hk.elim (hZ₂.2 k j hkj) (hZ₁.2 k j hkj)⟩

/-- **Example 1, Set 5 (`({C_{0,2}}, {C_{1,2}, A_0, C_{0,2}})` ) vs Set 14
(`({C_{0,2}}, {C_{1,2}, A_0})`) via Theorem 4.3**: on any probability space globally Markov to
`ex1DAG` with `blockSigma X {.y}`-measurable $L^2$ outcome `Y` and strict overlap `δ > 0` on Set 5,
Set 14 preserves $g$-formula sufficiency and satisfies
`Var(contrastEIF (trueEIF Set 14)) ≤ Var(contrastEIF (trueEIF Set 5))`. -/
theorem ex1_theorem43_set5_vs_set14 {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {𝒳 : Ex1Node → Type*} [∀ v, MeasurableSpace (𝒳 v)]
    [∀ k : Fin 2, DiscreteMeasurableSpace (𝒳 (ex1Trt k))]
    {X : ∀ v : Ex1Node, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (hGM : IsDirectedGlobalMarkov ex1DAG (blockCondIndep X P))
    {Y : Ω → ℝ} (hY_node : Measurable[blockSigma X {.y}] Y) (hY_Lp : MemLp Y 2 P)
    (Ycf : (∀ k : Fin 2, 𝒳 (ex1Trt k)) → Ω → ℝ)
    (a : ι → (∀ k : Fin 2, 𝒳 (ex1Trt k))) (chi : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let Z₅ : Fin 2 → Set Ex1Node := ![{.c02}, {.c12, .a0, .c02}]
    let Z₁₄ : Fin 2 → Set Ex1Node := ![{.c02}, {.c12, .a0}]
    let A := fun j : Fin 2 ↦ X (ex1Trt j)
    let m₅ := covarSigmaOfNodeSet X ex1Trt Z₅
    let S₅ := pastTrtOfNodeSet ex1Trt Z₅
    let m₁₄ := covarSigmaOfNodeSet X ex1Trt Z₁₄
    let S₁₄ := pastTrtOfNodeSet ex1Trt Z₁₄
    (∀ b : ∀ k : Fin 2, 𝒳 (ex1Trt k), ∀ k : Fin 2, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S₅ b k).indicator (fun _ ↦ (1 : ℝ)) | m₅ k] ω) →
    (IsSufficientDfn2GFormula P A Y Ycf m₅ S₅ → IsSufficientDfn2GFormula P A Y Ycf m₁₄ S₁₄) ∧
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y m₁₄ S₁₄ (a i) (chi i)) ≤
        asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y m₅ S₅ (a i) (chi i)) := by
  intro Z₅ Z₁₄ A m₅ S₅ m₁₄ S₁₄ hover₅
  have hZ₅ := ex1_set5_isAdjSetNode
  have hZ₁₄ := ex1_set14_isAdjSetNode
  have hA : ∀ k, Measurable (A k) := fun k ↦ hX (ex1Trt k)
  have hm₅ : ∀ k, m₅ k ≤ mΩ := fun k ↦ covarSigmaOfNodeSet_le hX ex1Trt Z₅ k
  have hm₁₄ : ∀ k, m₁₄ k ≤ mΩ := fun k ↦ covarSigmaOfNodeSet_le hX ex1Trt Z₁₄ k
  have hY_meas : Measurable Y := hY_node.mono (blockSigma_le {.y} fun v _ ↦ hX v) le_rfl
  have hnest₅ : IsNestedAdjSet m₅ S₅ :=
    blockSigma_nodeSet_isNestedAdjSet X ex1Trt fun k hk ↦ by
      fin_cases k
      · simp [Z₅]
      · simp at hk
  have hZ_union : (fun j ↦ Z₁₄ j ∪ Z₅ j) = Z₅ := by
    ext j v; fin_cases j <;> simp [Z₅, Z₁₄]
  have hm_eq : (fun j ↦ m₁₄ j ⊔ m₅ j) = m₅ := by
    ext j : 1; simp only [m₁₄, m₅, ← covarSigmaOfNodeSet_union, hZ_union]
  have hS_eq : (fun j ↦ S₁₄ j ∪ S₅ j) = S₅ := by
    ext j : 1; simp only [S₁₄, S₅, ← pastTrtOfNodeSet_union, hZ_union]
  have hnest₁₂ : IsNestedAdjSet (fun j ↦ m₁₄ j ⊔ m₅ j) (fun j ↦ S₁₄ j ∪ S₅ j) := by
    rw [hm_eq, hS_eq]; exact hnest₅
  have hCI_incl : ∀ k : Fin 2, SubsigmaCondIndep (adjSigma A m₅ S₅ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A m₁₄ S₁₄ k) P := fun k ↦ by
    have hsing : MeasurableSpace.comap (A k) inferInstance = blockSigma X {ex1Trt k} := by
      simp [blockSigma_def, A]
    rw [adjSigma_nodeSet_eq_blockSigma X hZ₅ k, adjSigma_nodeSet_eq_blockSigma X hZ₁₄ k, hsing]
    refine subsigmaCondIndep_of_dSeparated hX hGM ?_
    fin_cases k
    · exact ex1DAG.dSeparated_of_subset_right (by simp)
    · exact ex1DAG.dSeparated_of_subset_right (by intro v hv; simp at hv ⊢; tauto)
  have hCI_Y : SubsigmaCondIndep (stepSigma A m₁₄ S₁₄ 1)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A m₅ S₅ 1) P := by
    rw [stepSigma_nodeSet_eq_blockSigma X hZ₁₄ 1, adjSigma_nodeSet_eq_blockSigma X hZ₅ 1]
    refine (subsigmaCondIndep_of_dSeparated hX hGM ?_).mono_left hY_node.comap_le
    exact dSeparated_congr (by ext v; simp) (by ext v; simp)
      ex1_dSep_y_Z5_1
  have hCI_step : ∀ (k : Fin 2) (hk : k.1 + 1 < 2),
      SubsigmaCondIndep (stepSigma A m₁₄ S₁₄ k) (adjSigma A m₁₄ S₁₄ ⟨k.1 + 1, hk⟩)
        (adjSigma A m₅ S₅ k) P := fun k hk ↦ by
    obtain rfl : k = 0 := Fin.ext (by omega)
    have hk1 : (⟨(0 : Fin 2).1 + 1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1, stepSigma_nodeSet_eq_blockSigma X hZ₁₄ 0, adjSigma_nodeSet_eq_blockSigma X hZ₁₄ 1,
      adjSigma_nodeSet_eq_blockSigma X hZ₅ 0]
    exact subsigmaCondIndep_of_dSeparated hX hGM (ex1DAG.dSeparated_of_subset_right (by simp))
  have hover₁₂ : ∀ b k, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ S₁₄ j ∪ S₅ j) b k).indicator (fun _ ↦ (1 : ℝ)) |
        m₁₄ k ⊔ m₅ k] ω := by
    intro b k
    change ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ S₁₄ j ∪ S₅ j) b k).indicator (fun _ ↦ (1 : ℝ)) |
        (fun j ↦ m₁₄ j ⊔ m₅ j) k] ω
    rw [hm_eq, hS_eq]; exact hover₅ b k
  refine ⟨fun hSuff₅ ↦ isSufficientDfn2GFormula_of_theorem43 hA hY_meas hY_Lp Ycf hm₅ hm₁₄
      hnest₅ hCI_incl hCI_Y hCI_step hSuff₅ hδ hover₁₂,
    theorem4_3_trueEIF_contrast_variance_of_nested_of_strictOverlap c hA hY_meas hY_Lp hm₅ hm₁₄
      hnest₅ hnest₁₂ hCI_incl hCI_Y hCI_step a chi hδ (fun i ↦ hover₁₂ (a i))⟩

/-- **Example 2, Set 8 (`({H}, {A_0, Q, H})` ) vs Set 24 (`({H}, {Q})`) via Theorem 4.3**:
on any probability space globally Markov to `ex2DAG` with `blockSigma X {.y}`-measurable $L^2$
outcome `Y` and strict overlap `δ > 0` on Set 8, Set 24 preserves $g$-formula sufficiency and
satisfies `Var(contrastEIF (trueEIF Set 24)) ≤ Var(contrastEIF (trueEIF Set 8))`. -/
theorem ex2_theorem43_set8_vs_set24 {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {𝒳 : Ex2Node → Type*} [∀ v, MeasurableSpace (𝒳 v)]
    [∀ k : Fin 2, DiscreteMeasurableSpace (𝒳 (ex2Trt k))]
    {X : ∀ v : Ex2Node, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (hGM : IsDirectedGlobalMarkov ex2DAG (blockCondIndep X P))
    {Y : Ω → ℝ} (hY_node : Measurable[blockSigma X {.y}] Y) (hY_Lp : MemLp Y 2 P)
    (Ycf : (∀ k : Fin 2, 𝒳 (ex2Trt k)) → Ω → ℝ)
    (a : ι → (∀ k : Fin 2, 𝒳 (ex2Trt k))) (chi : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let Z₈ : Fin 2 → Set Ex2Node := ![{.h}, {.a0, .q, .h}]
    let Z₂₄ : Fin 2 → Set Ex2Node := ![{.h}, {.q}]
    let A := fun j : Fin 2 ↦ X (ex2Trt j)
    let m₈ := covarSigmaOfNodeSet X ex2Trt Z₈
    let S₈ := pastTrtOfNodeSet ex2Trt Z₈
    let m₂₄ := covarSigmaOfNodeSet X ex2Trt Z₂₄
    let S₂₄ := pastTrtOfNodeSet ex2Trt Z₂₄
    (∀ b : ∀ k : Fin 2, 𝒳 (ex2Trt k), ∀ k : Fin 2, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S₈ b k).indicator (fun _ ↦ (1 : ℝ)) | m₈ k] ω) →
    (IsSufficientDfn2GFormula P A Y Ycf m₈ S₈ → IsSufficientDfn2GFormula P A Y Ycf m₂₄ S₂₄) ∧
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y m₂₄ S₂₄ (a i) (chi i)) ≤
        asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y m₈ S₈ (a i) (chi i)) := by
  intro Z₈ Z₂₄ A m₈ S₈ m₂₄ S₂₄ hover₈
  have hZ₈ := ex2_set8_isAdjSetNode
  have hZ₂₄ := ex2_set24_isAdjSetNode
  have hA : ∀ k, Measurable (A k) := fun k ↦ hX (ex2Trt k)
  have hm₈ : ∀ k, m₈ k ≤ mΩ := fun k ↦ covarSigmaOfNodeSet_le hX ex2Trt Z₈ k
  have hm₂₄ : ∀ k, m₂₄ k ≤ mΩ := fun k ↦ covarSigmaOfNodeSet_le hX ex2Trt Z₂₄ k
  have hY_meas : Measurable Y := hY_node.mono (blockSigma_le {.y} fun v _ ↦ hX v) le_rfl
  have hnest₈ : IsNestedAdjSet m₈ S₈ :=
    blockSigma_nodeSet_isNestedAdjSet X ex2Trt fun k hk ↦ by
      fin_cases k
      · simp [Z₈]
      · simp at hk
  have hZ_union : (fun j ↦ Z₂₄ j ∪ Z₈ j) = Z₈ := by
    ext j v; fin_cases j <;> simp [Z₈, Z₂₄]
  have hm_eq : (fun j ↦ m₂₄ j ⊔ m₈ j) = m₈ := by
    ext j : 1; simp only [m₂₄, m₈, ← covarSigmaOfNodeSet_union, hZ_union]
  have hS_eq : (fun j ↦ S₂₄ j ∪ S₈ j) = S₈ := by
    ext j : 1; simp only [S₂₄, S₈, ← pastTrtOfNodeSet_union, hZ_union]
  have hnest₁₂ : IsNestedAdjSet (fun j ↦ m₂₄ j ⊔ m₈ j) (fun j ↦ S₂₄ j ∪ S₈ j) := by
    rw [hm_eq, hS_eq]; exact hnest₈
  have hCI_incl : ∀ k : Fin 2, SubsigmaCondIndep (adjSigma A m₈ S₈ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A m₂₄ S₂₄ k) P := fun k ↦ by
    have hsing : MeasurableSpace.comap (A k) inferInstance = blockSigma X {ex2Trt k} := by
      simp [blockSigma_def, A]
    rw [adjSigma_nodeSet_eq_blockSigma X hZ₈ k, adjSigma_nodeSet_eq_blockSigma X hZ₂₄ k, hsing]
    refine subsigmaCondIndep_of_dSeparated hX hGM ?_
    fin_cases k
    · exact ex2DAG.dSeparated_of_subset_right (by simp)
    · exact ex2DAG.dSeparated_of_subset_right (by intro v hv; simp at hv ⊢; tauto)
  have hCI_Y : SubsigmaCondIndep (stepSigma A m₂₄ S₂₄ 1)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A m₈ S₈ 1) P := by
    rw [stepSigma_nodeSet_eq_blockSigma X hZ₂₄ 1, adjSigma_nodeSet_eq_blockSigma X hZ₈ 1]
    refine (subsigmaCondIndep_of_dSeparated hX hGM ?_).mono_left hY_node.comap_le
    exact dSeparated_congr (by ext v; simp) (by ext v; simp; tauto)
      ex2_dSep_y_Z8_1
  have hCI_step : ∀ (k : Fin 2) (hk : k.1 + 1 < 2),
      SubsigmaCondIndep (stepSigma A m₂₄ S₂₄ k) (adjSigma A m₂₄ S₂₄ ⟨k.1 + 1, hk⟩)
        (adjSigma A m₈ S₈ k) P := fun k hk ↦ by
    obtain rfl : k = 0 := Fin.ext (by omega)
    have hk1 : (⟨(0 : Fin 2).1 + 1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1, stepSigma_nodeSet_eq_blockSigma X hZ₂₄ 0, adjSigma_nodeSet_eq_blockSigma X hZ₂₄ 1,
      adjSigma_nodeSet_eq_blockSigma X hZ₈ 0]
    exact subsigmaCondIndep_of_dSeparated hX hGM (ex2DAG.dSeparated_of_subset_right (by simp))
  have hover₁₂ : ∀ b k, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ S₂₄ j ∪ S₈ j) b k).indicator (fun _ ↦ (1 : ℝ)) |
        m₂₄ k ⊔ m₈ k] ω := by
    intro b k
    change ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ S₂₄ j ∪ S₈ j) b k).indicator (fun _ ↦ (1 : ℝ)) |
        (fun j ↦ m₂₄ j ⊔ m₈ j) k] ω
    rw [hm_eq, hS_eq]; exact hover₈ b k
  refine ⟨fun hSuff₈ ↦ isSufficientDfn2GFormula_of_theorem43 hA hY_meas hY_Lp Ycf hm₈ hm₂₄
      hnest₈ hCI_incl hCI_Y hCI_step hSuff₈ hδ hover₁₂,
    theorem4_3_trueEIF_contrast_variance_of_nested_of_strictOverlap c hA hY_meas hY_Lp hm₈ hm₂₄
      hnest₈ hnest₁₂ hCI_incl hCI_Y hCI_step a chi hδ (fun i ↦ hover₁₂ (a i))⟩

/-- **Example 2, Set 1 (`(∅, {A_0, Q})` ) vs Set 24 (`({H}, {Q})`) via Theorem 4.3**:
even though `(Set 1, Set 24) = ({H}, {A_0, Q})` is non-nested while `Set 1` is nested, on any
probability space globally Markov to `ex2DAG` with `blockSigma X {.y}`-measurable $L^2$ outcome
`Y` and strict overlap `δ > 0` on Set 1, Set 24 preserves $g$-formula sufficiency and satisfies
`Var(contrastEIF (trueEIF Set 24)) ≤ Var(contrastEIF (trueEIF Set 1))`. -/
theorem ex2_theorem43_set1_vs_set24 {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {𝒳 : Ex2Node → Type*} [∀ v, MeasurableSpace (𝒳 v)]
    [∀ k : Fin 2, DiscreteMeasurableSpace (𝒳 (ex2Trt k))]
    {X : ∀ v : Ex2Node, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (hGM : IsDirectedGlobalMarkov ex2DAG (blockCondIndep X P))
    {Y : Ω → ℝ} (hY_node : Measurable[blockSigma X {.y}] Y) (hY_Lp : MemLp Y 2 P)
    (Ycf : (∀ k : Fin 2, 𝒳 (ex2Trt k)) → Ω → ℝ)
    (a : ι → (∀ k : Fin 2, 𝒳 (ex2Trt k))) (chi : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let Z₁ : Fin 2 → Set Ex2Node := ![∅, {.a0, .q}]
    let Z₂₄ : Fin 2 → Set Ex2Node := ![{.h}, {.q}]
    let A := fun j : Fin 2 ↦ X (ex2Trt j)
    let m₁ := covarSigmaOfNodeSet X ex2Trt Z₁
    let S₁ := pastTrtOfNodeSet ex2Trt Z₁
    let m₂₄ := covarSigmaOfNodeSet X ex2Trt Z₂₄
    let S₂₄ := pastTrtOfNodeSet ex2Trt Z₂₄
    (∀ b : ∀ k : Fin 2, 𝒳 (ex2Trt k), ∀ k : Fin 2, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S₁ b k).indicator (fun _ ↦ (1 : ℝ)) | m₁ k] ω) →
    (IsSufficientDfn2GFormula P A Y Ycf m₁ S₁ → IsSufficientDfn2GFormula P A Y Ycf m₂₄ S₂₄) ∧
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y m₂₄ S₂₄ (a i) (chi i)) ≤
        asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y m₁ S₁ (a i) (chi i)) := by
  intro Z₁ Z₂₄ A m₁ S₁ m₂₄ S₂₄ hover₁
  have hZ₁ := ex2_set1_isAdjSetNode
  have hZ₂₄ := ex2_set24_isAdjSetNode
  let Z₁₂ : Fin 2 → Set Ex2Node := fun j ↦ Z₂₄ j ∪ Z₁ j
  have hZ₁₂ := union_isAdjSetNode hZ₁ hZ₂₄
  have hA : ∀ k, Measurable (A k) := fun k ↦ hX (ex2Trt k)
  have hm₁ : ∀ k, m₁ k ≤ mΩ := fun k ↦ covarSigmaOfNodeSet_le hX ex2Trt Z₁ k
  have hm₂₄ : ∀ k, m₂₄ k ≤ mΩ := fun k ↦ covarSigmaOfNodeSet_le hX ex2Trt Z₂₄ k
  have hY_meas : Measurable Y := hY_node.mono (blockSigma_le {.y} fun v _ ↦ hX v) le_rfl
  have hnest₁ : IsNestedAdjSet m₁ S₁ :=
    blockSigma_nodeSet_isNestedAdjSet X ex2Trt fun k hk ↦ by
      fin_cases k
      · simp [Z₁]
      · simp at hk
  have hm₁₂_eq : (fun j ↦ m₂₄ j ⊔ m₁ j) = covarSigmaOfNodeSet X ex2Trt Z₁₂ := by
    ext j : 1; rw [← covarSigmaOfNodeSet_union]
  have hS₁₂_eq : (fun j ↦ S₂₄ j ∪ S₁ j) = pastTrtOfNodeSet ex2Trt Z₁₂ := by
    ext j : 1; rw [← pastTrtOfNodeSet_union]
  have hZ₁₂_1 : Z₁₂ 1 = Z₁ 1 := by ext v; simp [Z₁₂, Z₁, Z₂₄]
  have hZ₁₂_0 : Z₁₂ 0 = {.h} := by ext v; simp [Z₁₂, Z₁, Z₂₄]
  have hCI_incl : ∀ k : Fin 2, SubsigmaCondIndep (adjSigma A m₁ S₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A m₂₄ S₂₄ k) P := fun k ↦ by
    have hsing : MeasurableSpace.comap (A k) inferInstance = blockSigma X {ex2Trt k} := by
      simp [blockSigma_def, A]
    rw [adjSigma_nodeSet_eq_blockSigma X hZ₁ k, adjSigma_nodeSet_eq_blockSigma X hZ₂₄ k, hsing]
    refine subsigmaCondIndep_of_dSeparated hX hGM ?_
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · simpa using ex2_dSep_a0_h_empty
    · exact ex2DAG.dSeparated_of_subset_right (by intro v hv; simp at hv ⊢; tauto)
  have hCI_Y : SubsigmaCondIndep (stepSigma A m₂₄ S₂₄ 1)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A m₁ S₁ 1) P := by
    rw [stepSigma_nodeSet_eq_blockSigma X hZ₂₄ 1, adjSigma_nodeSet_eq_blockSigma X hZ₁ 1]
    refine (subsigmaCondIndep_of_dSeparated hX hGM ?_).mono_left hY_node.comap_le
    exact dSeparated_congr (by ext v; simp) (by ext v; simp; tauto)
      ex2_dSep_y_Z1_1
  have hCI_step : ∀ (k : Fin 2) (hk : k.1 + 1 < 2),
      SubsigmaCondIndep (stepSigma A m₂₄ S₂₄ k) (adjSigma A m₂₄ S₂₄ ⟨k.1 + 1, hk⟩)
        (adjSigma A m₁ S₁ k) P := fun k hk ↦ by
    obtain rfl : k = 0 := Fin.ext (by omega)
    have hk1 : (⟨(0 : Fin 2).1 + 1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1, stepSigma_nodeSet_eq_blockSigma X hZ₂₄ 0, adjSigma_nodeSet_eq_blockSigma X hZ₂₄ 1,
      adjSigma_nodeSet_eq_blockSigma X hZ₁ 0]
    exact subsigmaCondIndep_of_dSeparated hX hGM (by simp)
  have hCI_Y12_hist : SubsigmaCondIndep
      (stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) 1)
      (MeasurableSpace.comap Y inferInstance)
      (⨆ (r : Fin 2) (_ : r < (1 : Fin 2)),
        stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) r) P := by
    rw [hm₁₂_eq, hS₁₂_eq, stepSigma_nodeSet_eq_blockSigma X hZ₁₂ 1,
      sup_lt_stepSigma_nodeSet_eq_blockSigma X hZ₁₂ 1]
    refine (subsigmaCondIndep_of_dSeparated hX hGM ?_).mono_left hY_node.comap_le
    refine dSeparated_congr ?_ ?_ ex2_dSep_y_a0h_given_a1a0q
    · ext v; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hr, hr'⟩; fin_cases r
        · simpa [Z₁₂, Z₁, Z₂₄] using hr'
        · exact absurd hr (lt_irrefl _)
      · intro hv
        refine ⟨0, by decide, ?_⟩
        simpa using hv
    · ext v; simp
  have hCI_b12_hist : ∀ (k : Fin 2) (hk : k.1 + 1 < 2), SubsigmaCondIndep
      (stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) k)
      (m₂₄ ⟨k.1 + 1, hk⟩ ⊔ m₁ ⟨k.1 + 1, hk⟩) (⨆ (r : Fin 2) (_ : r < k),
        stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) r) P := fun k hk ↦ by
    obtain rfl : k = 0 := Fin.ext (by omega)
    have hbot : (⨆ (r : Fin 2) (_ : r < (0 : Fin 2)),
        stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) r) = ⊥ := by simp
    rw [hbot]
    exact subsigmaCondIndep_bot_right _ _
      (stepSigma_le hA (fun j ↦ sup_le (hm₂₄ j) (hm₁ j)) _ 0)
  have hCI_Y2_hist : SubsigmaCondIndep (stepSigma A m₂₄ S₂₄ 1)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A m₁ S₁ 1 ⊔
        ⨆ (r : Fin 2) (_ : r < (1 : Fin 2)),
          stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) r) P := by
    rw [hm₁₂_eq, hS₁₂_eq, stepSigma_nodeSet_eq_blockSigma X hZ₂₄ 1,
      adjSigma_nodeSet_eq_blockSigma X hZ₁ 1, sup_lt_stepSigma_nodeSet_eq_blockSigma X hZ₁₂ 1,
      ← blockSigma_union]
    refine (subsigmaCondIndep_of_dSeparated hX hGM ?_).mono_left hY_node.comap_le
    refine dSeparated_congr ?_ ?_ ex2_dSep_y_Z8_1
    · ext v; simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hv1 | ⟨r, hr, hr'⟩)
        · simp at hv1; tauto
        · fin_cases r
          · simp at hr'; tauto
          · exact absurd hr (lt_irrefl _)
      · rintro (rfl | rfl | rfl)
        · exact .inl (by simp)
        · exact .inl (by simp)
        · exact .inr ⟨0, by decide, by simp⟩
    · ext v; simp; tauto
  have hCI_step2_hist : ∀ (k : Fin 2) (hk : k.1 + 1 < 2),
      SubsigmaCondIndep (stepSigma A m₂₄ S₂₄ k) (adjSigma A m₂₄ S₂₄ ⟨k.1 + 1, hk⟩)
        (adjSigma A m₁ S₁ k ⊔ ⨆ (r : Fin 2) (_ : r < k),
          stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) r) P := fun k hk ↦ by
    obtain rfl : k = 0 := Fin.ext (by omega)
    have hadj0 : adjSigma A m₁ S₁ 0 = ⊥ := by
      rw [adjSigma_nodeSet_eq_blockSigma X hZ₁ 0]; simp
    have hbot : (⨆ (r : Fin 2) (_ : r < (0 : Fin 2)),
        stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) r) = ⊥ := by simp
    rw [hadj0, hbot, sup_bot_eq]
    exact subsigmaCondIndep_bot_right _ _ (stepSigma_le hA hm₂₄ S₂₄ 0)
  have hstep_incl : ∀ i : ι, ∀ k : Fin 2,
      (bSeq P A Y (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) (a i) k.1 =ᵐ[P]
        bSeq P A Y m₁ S₁ (a i) k.1) ∨
      SubsigmaCondIndep (adjSigma A m₁ S₁ k) (MeasurableSpace.comap (A k) inferInstance)
        (adjSigma A m₂₄ S₂₄ k ⊔ ⨆ (j : Fin 2) (_ : j < k),
          stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) j) P := fun i k ↦ by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · right
      have hbot : (⨆ (j : Fin 2) (_ : j < (0 : Fin 2)),
          stepSigma A (fun j ↦ m₂₄ j ⊔ m₁ j) (fun j ↦ S₂₄ j ∪ S₁ j) j) = ⊥ := by simp
      rw [hbot, sup_bot_eq]
      exact hCI_incl 0
    · left
      have hS1 : S₂₄ 1 ∪ S₁ 1 = S₁ 1 := by
        dsimp only [S₂₄, S₁]
        rw [← pastTrtOfNodeSet_union (trtNodes := ex2Trt) (Z₁ := Z₂₄) (Z₂ := Z₁) 1]
        ext j; simp only [mem_pastTrtOfNodeSet_iff, show Z₂₄ 1 ∪ Z₁ 1 = Z₁ 1 from hZ₁₂_1]
      have hm1 : m₂₄ 1 ⊔ m₁ 1 = m₁ 1 := by
        dsimp only [m₂₄, m₁]
        rw [← covarSigmaOfNodeSet_union, covarSigmaOfNodeSet_def, covarSigmaOfNodeSet_def,
          show Z₂₄ 1 ∪ Z₁ 1 = Z₁ 1 from hZ₁₂_1]
      have hact1 : activeStepEvent A (fun j ↦ S₂₄ j ∪ S₁ j) (a i) 1 =
          activeStepEvent A S₁ (a i) 1 := by
        rw [activeStepEvent_def, activeStepEvent_def, activePastEvent_def, activePastEvent_def]
        exact congrArg (fun E ↦ {ω | A 1 ω = a i 1} ∩ E)
          (by ext ω; simp only [Set.mem_ofPred_eq, hS1])
      rw [Fin.val_one, bSeq_p_eq, bSeq_p_eq]
      exact .of_eq (by
        change condExpOnEvent P (m₂₄ 1 ⊔ m₁ 1)
            (activeStepEvent A (fun j ↦ S₂₄ j ∪ S₁ j) (a i) 1) Y =
          condExpOnEvent P (m₁ 1) (activeStepEvent A S₁ (a i) 1) Y
        rw [hm1, hact1])
  have hover₁₂ : ∀ b k, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ S₂₄ j ∪ S₁ j) b k).indicator (fun _ ↦ (1 : ℝ)) |
        m₂₄ k ⊔ m₁ k] ω := by
    intro b k
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have hdiff : ({.h} : Set Ex2Node) \ Set.range ex2Trt = {.h} := by
        ext v; simp only [Set.mem_sdiff, Set.mem_singleton_iff, range_ex2Trt, Set.mem_insert_iff]
        refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
        subst hv; simp
      have hm0 : m₂₄ 0 ⊔ m₁ 0 = blockSigma X {.h} := by
        dsimp only [m₂₄, m₁]
        rw [← covarSigmaOfNodeSet_union, covarSigmaOfNodeSet_def,
          show Z₂₄ 0 ∪ Z₁ 0 = {.h} from hZ₁₂_0, hdiff]
      have hm10 : m₁ 0 = ⊥ := by dsimp only [m₁, Z₁]; rw [covarSigmaOfNodeSet_def]; simp
      have hS0 : activeStepEvent A (fun j ↦ S₂₄ j ∪ S₁ j) b 0 = {ω | A 0 ω = b 0} := by
        ext ω; simp [activeStepEvent_def]
      have hS10 : activeStepEvent A S₁ b 0 = {ω | A 0 ω = b 0} := by
        ext ω; simp [activeStepEvent_def]
      have hCI0 : SubsigmaCondIndep (⊥ : MeasurableSpace Ω)
          (MeasurableSpace.comap (A 0) inferInstance) (blockSigma X {.h}) P := by
        have hsing : MeasurableSpace.comap (A 0) inferInstance = blockSigma X {ex2Trt 0} := by
          simp only [blockSigma_def, Set.mem_singleton_iff, iSup_iSup_eq_left, A]
        rw [← blockSigma_empty (Z := X), hsing, ex2Trt_zero]
        exact subsigmaCondIndep_of_dSeparated hX hGM ex2_dSep_a0_h_empty
      have hdrop : P[(activeStepEvent A S₁ b 0).indicator (fun _ ↦ (1 : ℝ)) |
            m₂₄ 0 ⊔ m₁ 0] =ᵐ[P]
          P[(activeStepEvent A S₁ b 0).indicator (fun _ ↦ (1 : ℝ)) | m₁ 0] := by
        rw [hm0, hm10]
        have hdrop' := condExp_ae_eq_of_subsigmaCondIndep bot_le (hA 0).comap_le
          (blockSigma_le {.h} fun v _ ↦ hX v) hCI0
          (stronglyMeasurable_const.indicator
            (hS10 ▸ ⟨{b 0}, measurableSet_singleton _, rfl⟩))
          ((integrable_const (1 : ℝ)).indicator (measurableSet_activeStepEvent hA S₁ b 0))
        simpa only [sup_bot_eq] using hdrop'
      have hact_eq : activeStepEvent A (fun j ↦ S₂₄ j ∪ S₁ j) b 0 =
          activeStepEvent A S₁ b 0 := by rw [hS0, hS10]
      filter_upwards [hover₁ b 0, hdrop] with ω hω1 hω2
      rw [hact_eq, hω2]; exact hω1
    · have hS1 : S₂₄ 1 ∪ S₁ 1 = S₁ 1 := by
        dsimp only [S₂₄, S₁]
        rw [← pastTrtOfNodeSet_union (trtNodes := ex2Trt) (Z₁ := Z₂₄) (Z₂ := Z₁) 1]
        ext j; simp only [mem_pastTrtOfNodeSet_iff, show Z₂₄ 1 ∪ Z₁ 1 = Z₁ 1 from hZ₁₂_1]
      have hm1 : m₂₄ 1 ⊔ m₁ 1 = m₁ 1 := by
        dsimp only [m₂₄, m₁]
        rw [← covarSigmaOfNodeSet_union, covarSigmaOfNodeSet_def, covarSigmaOfNodeSet_def,
          show Z₂₄ 1 ∪ Z₁ 1 = Z₁ 1 from hZ₁₂_1]
      have hact1 : activeStepEvent A (fun j ↦ S₂₄ j ∪ S₁ j) b 1 =
          activeStepEvent A S₁ b 1 := by
        rw [activeStepEvent_def, activeStepEvent_def, activePastEvent_def, activePastEvent_def]
        exact congrArg (fun E ↦ {ω | A 1 ω = b 1} ∩ E)
          (by ext ω; simp only [Set.mem_ofPred_eq, hS1])
      rw [hact1, hm1]
      exact hover₁ b 1
  refine ⟨fun hSuff₁ ↦ isSufficientDfn2GFormula_of_theorem43 hA hY_meas hY_Lp Ycf hm₁ hm₂₄
      hnest₁ hCI_incl hCI_Y hCI_step hSuff₁ hδ hover₁₂,
    theorem4_3_trueEIF_contrast_variance_of_nestedB_histIndep_overlap c hA hY_meas hY_Lp hm₁
      hm₂₄ hnest₁ hCI_incl hCI_Y12_hist hCI_b12_hist hCI_Y2_hist hCI_step2_hist a chi hstep_incl
      hδ (fun i ↦ hover₁₂ (a i))⟩

end CausalGraphApplications

end Papers.arxiv_2410_01000
