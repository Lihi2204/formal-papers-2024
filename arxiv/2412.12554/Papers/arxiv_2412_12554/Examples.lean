module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Saravanakumar, M. Arun, "Towards a
   Unified Framework for Bioperations on $e^\star$-Open Sets in Topological Spaces",
   arXiv:2412.12554, https://arxiv.org/abs/2412.12554. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12554.Functions
import Mathlib.Tactic.FinCases

/-!
# Examples and Counterexamples for Bioperations on $e^\star$-Open Sets

This module formalizes all finite topological examples and counterexamples from Sections 3 and 4 of
Saravanakumar and Arun, *Towards a Unified Framework for Bioperations on $e^\star$-Open Sets in
Topological Spaces* (`arXiv:2412.12554`), together with concrete counterexamples demonstrating the
necessity of binary intersection closure of $e^\star$-open sets for the unqualified set equalities
asserted in Section 3.

## Main declarations

- `Papers.arxiv_2412_12554.example3_1_inter_not_isEStarBiopen`: Example 3.1
  showing that the intersection of two $e^\star_{[\gamma,\gamma']}$-open sets need not be
  $e^\star_{[\gamma,\gamma']}$-open, and that $e^\star$-open sets need not be
  $e^\star_{[\gamma,\gamma']}$-open (Example 3.2 following Proposition 3.4).
- `Papers.arxiv_2412_12554.remark_strict_union_preClosure`: Remark 3.8 following Theorem 3.4
  showing strict inclusion $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(\{w_1\}) \subsetneq
  e^\star\mathrm{Cl}_\gamma(\{w_1\}) \cup e^\star\mathrm{Cl}_{\gamma'}(\{w_1\})$.
- `Papers.arxiv_2412_12554.example3_3_independent_open`: Example 3.3 showing
  independence of openness and $e^\star_{[\gamma,\gamma']}$-openness.
- `Papers.arxiv_2412_12554.example_isEStarBiopen_not_isBiopen`: Example 3.4 showing an
  $e^\star_{[\gamma,\gamma']}$-open set that is not $[\gamma,\gamma']$-open.
- `Papers.arxiv_2412_12554.example_isEStarBiopen_not_isEStarOpOpen`: Example 3.5 showing an
  $e^\star_{[\gamma,\gamma']}$-open set that is not $e^\star_\gamma$-open.
- `Papers.arxiv_2412_12554.example_non_open_op_preClosure_not_idem`: Witness for Remark 3.7 and
  Example 3.6 following Theorem 3.3 showing failure of $e^\star\mathrm{Cl}_{[\gamma,\gamma']} =
  e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}$ and idempotence when $\gamma$ is not
  $e^\star$-open.
- `example4_1_not_isEStarBiContinuous`: Witness for Example 4.1 showing condition (4) of Theorem
  4.1 does not imply $(1)$ in general.
- `Papers.arxiv_2412_12554.example_continuous_induced_not_isEStarBiContinuous`: Witness for
  Remark 4.4 and Example 4.2 following Remark 4.3 showing continuity for the induced topologies
  does not imply $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuity.
- `Papers.arxiv_2412_12554.errata_isEStarBiopen_idOp_not_isEStarOpen`,
  `Papers.arxiv_2412_12554.errata_eStarClosure_and_preClosure_not_closed`: counterexamples on a
  three-point space where binary intersections of $e^\star$-open sets fail to be $e^\star$-open.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2412.12554`, Sections 3–4).
- Example 3.1 and Example 3.2 (following Proposition 3.4): `example3_1_inter_not_isEStarBiopen`.
- Remark 3.8 (following Theorem 3.4): `remark_strict_union_preClosure`.
- Example 3.3: `example3_3_independent_open`.
- Example 3.4 (following Proposition 3.5): `example_isEStarBiopen_not_isBiopen`.
- Example 3.5 (following Proposition 3.7): `example_isEStarBiopen_not_isEStarOpOpen`.
- Example 3.6 (following Theorem 3.3 and Remark 3.7): `example_non_open_op_preClosure_not_idem`.
- Example 4.1: `example4_1_not_isEStarBiContinuous`.
- Example 4.2 (following Remarks 4.3–4.4): `example_continuous_induced_not_isEStarBiContinuous`.

## Formalization Notes

- On the three-point space `WithTopology (Fin 3) topEx41` with topology
  $\{\emptyset, X, \{0\}, \{1\}, \{0, 1\}\}$, $\{0, 2\}$ and $\{1, 2\}$ are $e^\star$-open while
  their intersection $\{2\}$ is not $e^\star$-open. Consequently, for $\gamma = \gamma' =
  \mathrm{id}$, $\{2\}$ is $e^\star_{[\mathrm{id},\mathrm{id}]}$-open without being $e^\star$-open,
  $e^\star\mathrm{Cl}(\{0, 1\}) = X \not\subseteq \{0, 1\} =
  e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(\{0, 1\})$, and
  $e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(\{0, 1\}) = \{0, 1\}$ is not $e^\star$-closed.
- In Example 3.6 (line 268), Example 4.1 (line 374), and Example 4.2 (line 383) on `topEx41`,
  taking $\beta = \mathrm{closureOp}$ leaves $\{0, 2\}$ and $\{1, 2\}$
  $e^\star_{[\beta, X]}$-open because $\{0, 2\}$ and $\{1, 2\}$ are $e^\star$-open and closed;
  replacing $\mathrm{closureOp}$ on `topEx41` with `opEx41Witness` realizes all three counterexample
  behaviors on the same space. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_12554

open Set TopologicalSpace
open scoped _root_.Papers.arxiv_2412_12554

section Helpers

private lemma fin3_set_ext {t : TopologicalSpace (Fin 3)}
    {A B : Set (WithTopology (Fin 3) t)}
    (h : ∀ i : Fin 3, WithTopology.toTopology t i ∈ A ↔ WithTopology.toTopology t i ∈ B) :
    A = B := by
  ext x
  obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective t) x
  exact h i

end Helpers

section Example31

/-- Topology on `Fin 3` from Example 3.1, with open sets
`∅, univ, {1}, {2}, {0, 1}, {1, 2}` (equivalently `0 ∈ U → 1 ∈ U`). -/
@[instance_reducible]
def topEx31 : TopologicalSpace (Fin 3) where
  IsOpen U := (0 : Fin 3) ∈ U → (1 : Fin 3) ∈ U
  isOpen_univ _ := trivial
  isOpen_inter _ _ hU hV h0 := ⟨hU h0.1, hV h0.2⟩
  isOpen_sUnion _ hS := fun ⟨U, hUS, h0U⟩ ↦ ⟨U, hUS, hS U hUS h0U⟩

/-- Canonical points of `WithTopology (Fin 3) topEx31`. -/
noncomputable def pt31 (i : Fin 3) : WithTopology (Fin 3) topEx31 :=
  WithTopology.toTopology topEx31 i

@[simp]
private lemma pt31_eq_iff {i j : Fin 3} : pt31 i = pt31 j ↔ i = j :=
  ⟨fun h ↦ WithTopology.toTopology_injective topEx31 h, congrArg pt31⟩

private lemma isOpen_topEx31_iff {U : Set (WithTopology (Fin 3) topEx31)} :
    IsOpen U ↔ (pt31 0 ∈ U → pt31 1 ∈ U) := by
  rw [WithTopology.isOpen_iff]
  rfl

private lemma isClosed_topEx31_iff {F : Set (WithTopology (Fin 3) topEx31)} :
    IsClosed F ↔ (pt31 1 ∈ F → pt31 0 ∈ F) := by
  rw [← isOpen_compl_iff, isOpen_topEx31_iff]
  simp only [mem_compl_iff]
  exact not_imp_not

private lemma closure_topEx31 (S : Set (WithTopology (Fin 3) topEx31)) :
    closure S = @ite _ (pt31 1 ∈ S) (Classical.propDecidable _) (insert (pt31 0) S) S := by
  split_ifs with h1
  · refine Subset.antisymm (closure_minimal (subset_insert _ _) ?_) ?_
    · rw [isClosed_topEx31_iff]
      intro _
      exact mem_insert _ _
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hxS
      · by_contra h0
        have hcl : IsClosed (closure S) := isClosed_closure
        rw [isClosed_topEx31_iff] at hcl
        exact h0 (hcl (subset_closure h1))
      · exact subset_closure hxS
  · exact IsClosed.closure_eq (isClosed_topEx31_iff.mpr fun h1' ↦ False.elim (h1 h1'))

private lemma isEStarOpen_topEx31 (S : Set (WithTopology (Fin 3) topEx31)) :
    IsEStarOpen S := by
  have h01_sub : ∀ {U : Set (WithTopology (Fin 3) topEx31)}, IsRegularOpen U →
      ∀ {y : WithTopology (Fin 3) topEx31}, y ∈ ({pt31 0, pt31 1} : Set _) → y ∈ U →
      ({pt31 0, pt31 1} : Set (WithTopology (Fin 3) topEx31)) ⊆ U := by
    intro U hU y hy hyU
    have h1U : pt31 1 ∈ U := by
      rcases hy with rfl | hy1
      · exact (isOpen_topEx31_iff.mp hU.isOpen) hyU
      · rw [mem_singleton_iff] at hy1; exact hy1 ▸ hyU
    have hclU : closure U = insert (pt31 0) U := by
      rw [closure_topEx31]; simp only [h1U, ↓reduceIte]
    have hsubCl : ({pt31 0, pt31 1} : Set (WithTopology (Fin 3) topEx31)) ⊆ closure U := by
      rw [hclU]
      intro z hz
      rcases hz with rfl | hz1
      · exact mem_insert _ _
      · rw [mem_singleton_iff] at hz1; exact mem_insert_of_mem _ (hz1 ▸ h1U)
    have hint := interior_maximal hsubCl (isOpen_topEx31_iff.mpr fun _ ↦ by simp)
    rwa [hU.interior_closure] at hint
  rw [isEStarOpen_iff]
  intro x hxS
  obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx31) x
  change pt31 i ∈ S at hxS
  refine subset_closure ?_
  rw [mem_interior]
  fin_cases i
  · refine ⟨{pt31 0, pt31 1}, fun y hy ↦ ?_, isOpen_topEx31_iff.mpr fun _ ↦ by simp, by simp [pt31]⟩
    exact mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hyU ↦
      ⟨pt31 0, h01_sub hU hy hyU (by simp), hxS⟩
  · refine ⟨{pt31 0, pt31 1}, fun y hy ↦ ?_, isOpen_topEx31_iff.mpr fun _ ↦ by simp, by simp [pt31]⟩
    exact mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hyU ↦
      ⟨pt31 1, h01_sub hU hy hyU (by simp), hxS⟩
  · refine ⟨{pt31 2}, fun y hy ↦ ?_, isOpen_topEx31_iff.mpr fun h ↦ by simp at h, by simp [pt31]⟩
    rw [mem_singleton_iff.mp hy]
    exact subset_deltaClosure hxS

/-- First operation $\gamma$ in Example 3.1. -/
noncomputable def opEx31Left : EStarOperation (WithTopology (Fin 3) topEx31) where
  toFun A := @ite _ (pt31 2 ∈ A) (Classical.propDecidable _) (closure A) Set.univ
  subset_apply _ _ := by
    split_ifs
    · exact subset_closure
    · exact subset_univ _

@[simp]
private lemma opEx31Left_apply (A : Set (WithTopology (Fin 3) topEx31)) :
    opEx31Left A = @ite _ (pt31 2 ∈ A) (Classical.propDecidable _) (closure A) Set.univ :=
  rfl

/-- Second operation $\gamma'$ in Example 3.1. -/
noncomputable def opEx31Right : EStarOperation (WithTopology (Fin 3) topEx31) where
  toFun A := @ite _ (A = ({pt31 1} : Set (WithTopology (Fin 3) topEx31)))
    (Classical.propDecidable _) Set.univ A
  subset_apply _ _ := by
    split_ifs
    · exact subset_univ _
    · exact Subset.rfl

@[simp]
private lemma opEx31Right_apply (A : Set (WithTopology (Fin 3) topEx31)) :
    opEx31Right A = @ite _ (A = ({pt31 1} : Set (WithTopology (Fin 3) topEx31)))
      (Classical.propDecidable _) Set.univ A :=
  rfl

/-- Example 3.1 and Example 3.2 (following Proposition 3.4): On
`WithTopology (Fin 3) topEx31` with `opEx31Left` and `opEx31Right`, both `{w₁, w₂}` and `{w₂, w₃}`
are $e^\star_{[\gamma,\gamma']}$-open, whereas their intersection `{w₂}` is $e^\star$-open but not
$e^\star_{[\gamma,\gamma']}$-open. -/
theorem example3_1_inter_not_isEStarBiopen :
    IsEStarBiopen opEx31Left opEx31Right ({pt31 0, pt31 1} : Set (WithTopology (Fin 3) topEx31)) ∧
    IsEStarBiopen opEx31Left opEx31Right ({pt31 1, pt31 2} : Set (WithTopology (Fin 3) topEx31)) ∧
    IsEStarOpen ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) ∧
    ¬ IsEStarBiopen opEx31Left opEx31Right ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) := by
  refine ⟨?_, ?_, isEStarOpen_topEx31 _, ?_⟩
  · intro x hx
    refine ⟨Set.univ, {pt31 0, pt31 1}, isEStarOpen_univ, isEStarOpen_topEx31 _,
      mem_univ x, hx, ?_⟩
    have hne : ({pt31 0, pt31 1} : Set (WithTopology (Fin 3) topEx31)) ≠ {pt31 1} := by
      intro heq
      have : pt31 0 ∈ ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) := heq ▸ by simp
      simp at this
    simp [hne]
  · intro x hx
    rcases hx with rfl | hx2
    · refine ⟨{pt31 1, pt31 2}, {pt31 1, pt31 2},
        isEStarOpen_topEx31 _, isEStarOpen_topEx31 _, by simp, by simp, ?_⟩
      have hne : ({pt31 1, pt31 2} : Set (WithTopology (Fin 3) topEx31)) ≠ {pt31 1} := by
        intro heq
        have : pt31 2 ∈ ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) := heq ▸ by simp
        simp at this
      simp [hne]
    · rw [mem_singleton_iff] at hx2
      subst hx2
      refine ⟨{pt31 2}, {pt31 1, pt31 2},
        isEStarOpen_topEx31 _, isEStarOpen_topEx31 _, rfl, by simp, ?_⟩
      have hcl : closure ({pt31 2} : Set (WithTopology (Fin 3) topEx31)) = {pt31 2} := by
        rw [closure_topEx31]
        have h1not : pt31 1 ∉ ({pt31 2} : Set (WithTopology (Fin 3) topEx31)) := by simp
        simp only [h1not, ↓reduceIte]
      simp only [opEx31Left_apply, mem_singleton_iff, ↓reduceIte, hcl]
      exact inter_subset_left.trans (singleton_subset_iff.mpr (by simp))
  · intro hbi
    obtain ⟨U, V, _, _, h1U, h1V, hsub⟩ := hbi (pt31 1) rfl
    have hleft : opEx31Left U = Set.univ := by
      simp only [opEx31Left_apply]
      split_ifs with h2U
      · rw [closure_topEx31]
        simp only [h1U, ↓reduceIte]
        refine fin3_set_ext fun j ↦ ?_
        change pt31 j ∈ insert (pt31 0) U ↔ pt31 j ∈ Set.univ
        fin_cases j <;> simp [h1U, h2U]
      · rfl
    rw [hleft, univ_inter, opEx31Right_apply] at hsub
    split_ifs at hsub with hVeq
    · have : pt31 0 ∈ ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) := hsub (mem_univ _)
      simp at this
    · have h02 : pt31 0 ∈ V ∨ pt31 2 ∈ V := by
        by_contra hnot
        push Not at hnot
        apply hVeq
        refine fin3_set_ext fun j ↦ ?_
        change pt31 j ∈ V ↔ pt31 j = pt31 1
        fin_cases j <;> simp [h1V, hnot.1, hnot.2]
      rcases h02 with h0V | h2V
      · have : pt31 0 ∈ ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) := hsub h0V
        simp at this
      · have : pt31 2 ∈ ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) := hsub h2V
        simp at this

/-- Remark 3.8 (following Theorem 3.4): On `WithTopology (Fin 3) topEx31`,
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(\{w_1\}) = \{w_1\} \subsetneq \{w_1, w_2\} =
e^\star\mathrm{Cl}_\gamma(\{w_1\}) \cup e^\star\mathrm{Cl}_{\gamma'}(\{w_1\})$. -/
theorem remark_strict_union_preClosure :
    eStarBiPreClosure opEx31Left opEx31Right ({pt31 0} : Set (WithTopology (Fin 3) topEx31)) ⊂
      eStarOpPreClosure opEx31Left ({pt31 0} : Set (WithTopology (Fin 3) topEx31)) ∪
        eStarOpPreClosure opEx31Right ({pt31 0} : Set (WithTopology (Fin 3) topEx31)) := by
  have h1mem :
      pt31 1 ∈ eStarOpPreClosure opEx31Left ({pt31 0} : Set (WithTopology (Fin 3) topEx31)) := by
    intro U _ h1U
    have hleft : opEx31Left U = Set.univ := by
      simp only [opEx31Left_apply]
      split_ifs with h2U
      · rw [closure_topEx31]
        simp only [h1U, ↓reduceIte]
        refine fin3_set_ext fun j ↦ ?_
        change pt31 j ∈ insert (pt31 0) U ↔ pt31 j ∈ Set.univ
        fin_cases j <;> simp [h1U, h2U]
      · rfl
    rw [hleft, univ_inter]
    exact singleton_nonempty _
  refine ⟨?_, ?_⟩
  · intro x hx
    exact Or.inl fun U hU hxU ↦
      (hx U Set.univ hU isEStarOpen_univ hxU (mem_univ x)).mono
        (inter_subset_inter_left _ inter_subset_left)
  · intro hsup
    have h1pre := hsup (Or.inl h1mem)
    have hne : ({pt31 1, pt31 2} : Set (WithTopology (Fin 3) topEx31)) ≠ {pt31 1} := by
      intro heq
      have : pt31 2 ∈ ({pt31 1} : Set (WithTopology (Fin 3) topEx31)) := heq ▸ by simp
      simp at this
    obtain ⟨y, hyUW, hy0⟩ := mem_eStarBiPreClosure_iff.mp h1pre
      {pt31 1} {pt31 1, pt31 2} (isEStarOpen_topEx31 _) (isEStarOpen_topEx31 _) rfl (by simp)
    rw [mem_singleton_iff] at hy0
    subst hy0
    have hyR : pt31 0 ∈ opEx31Right {pt31 1, pt31 2} := hyUW.2
    simp [hne] at hyR

end Example31

section Example33AndBiopen

/-- Topology on `Fin 3` from Example 3.3, with open sets `∅, {0}, univ`. -/
@[instance_reducible]
def topEx33 : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = {(0 : Fin 3)} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl <;> simp
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · exact Or.inr (Or.inr (Subset.antisymm (subset_univ _) (subset_sUnion_of_mem huniv)))
    · by_cases h0 : ({(0 : Fin 3)} : Set (Fin 3)) ∈ S
      · refine Or.inr (Or.inl (Subset.antisymm (sUnion_subset fun U hUS ↦ ?_)
          (subset_sUnion_of_mem h0)))
        rcases hS U hUS with rfl | rfl | rfl
        · exact empty_subset _
        · exact Subset.rfl
        · exact False.elim (huniv hUS)
      · refine Or.inl (sUnion_eq_empty.mpr fun U hUS ↦ ?_)
        rcases hS U hUS with rfl | rfl | rfl
        · rfl
        · exact False.elim (h0 hUS)
        · exact False.elim (huniv hUS)

/-- Canonical points of `WithTopology (Fin 3) topEx33`. -/
noncomputable def pt33 (i : Fin 3) : WithTopology (Fin 3) topEx33 :=
  WithTopology.toTopology topEx33 i

@[simp]
private lemma pt33_eq_iff {i j : Fin 3} : pt33 i = pt33 j ↔ i = j :=
  ⟨fun h ↦ WithTopology.toTopology_injective topEx33 h, congrArg pt33⟩

private lemma isEStarOpen_topEx33 (S : Set (WithTopology (Fin 3) topEx33)) :
    IsEStarOpen S := by
  rw [isEStarOpen_iff]
  intro x hxS
  have hdc : deltaClosure S = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦
      mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hyU ↦ ?_
    have hUopen := hU.isOpen
    rw [WithTopology.isOpen_iff] at hUopen
    rcases hUopen with hemp | h0 | huniv
    · have : y.ofTopology ∈ WithTopology.toTopology topEx33 ⁻¹' U := by
        simpa [WithTopology.toTopology_ofTopology] using hyU
      rw [hemp] at this; exact False.elim this
    · exfalso
      have hUeq : U = {pt33 0} := fin3_set_ext fun i ↦ by
        have hi :
            i ∈ WithTopology.toTopology topEx33 ⁻¹' U ↔ i ∈ ({(0 : Fin 3)} : Set (Fin 3)) := by
          rw [h0]
        simpa [pt33] using hi
      have hcl : closure ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) = Set.univ := by
        refine eq_univ_iff_forall.mpr fun z ↦ mem_closure_iff.mpr fun W hW hzW ↦ ?_
        rw [WithTopology.isOpen_iff] at hW
        rcases hW with hemp | hW0 | hWuniv
        · have : z.ofTopology ∈ WithTopology.toTopology topEx33 ⁻¹' W := by
            simpa [WithTopology.toTopology_ofTopology] using hzW
          rw [hemp] at this; exact False.elim this
        · refine ⟨pt33 0, ?_, rfl⟩
          have : (0 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹' W := by rw [hW0]; rfl
          exact this
        · refine ⟨pt33 0, ?_, rfl⟩
          have : (0 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹' W := by rw [hWuniv]; trivial
          exact this
      have heq := hU.interior_closure
      rw [hUeq, hcl, interior_univ] at heq
      have : pt33 1 ∈ ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) := heq ▸ mem_univ _
      simp at this
    · refine ⟨x, ?_, hxS⟩
      have : x.ofTopology ∈ WithTopology.toTopology topEx33 ⁻¹' U := by rw [huniv]; trivial
      simpa [WithTopology.toTopology_ofTopology] using this
  rw [hdc, interior_univ, closure_univ]
  exact mem_univ x

/-- Operation $\gamma'$ in Example 3.3. -/
noncomputable def opEx33Right : EStarOperation (WithTopology (Fin 3) topEx33) where
  toFun A := @ite _ (A = ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)))
    (Classical.propDecidable _) {pt33 0, pt33 1} Set.univ
  subset_apply _ _ := by
    split_ifs with h
    · rw [h]
    · exact subset_univ _

@[simp]
private lemma opEx33Right_apply (A : Set (WithTopology (Fin 3) topEx33)) :
    opEx33Right A = @ite _ (A = ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)))
      (Classical.propDecidable _) {pt33 0, pt33 1} Set.univ :=
  rfl

/-- Example 3.3: On `WithTopology (Fin 3) topEx33`, `{u₁, u₂}` is
$e^\star_{[\gamma,\gamma']}$-open without being open, whereas `{u₁}` is open without being
$e^\star_{[\gamma,\gamma']}$-open. -/
theorem example3_3_independent_open :
    IsEStarBiopen EStarOperation.univOp opEx33Right
      ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) ∧
    ¬ IsOpen ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) ∧
    IsOpen ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) ∧
    ¬ IsEStarBiopen EStarOperation.univOp opEx33Right
      ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨Set.univ, {pt33 0, pt33 1}, isEStarOpen_univ, isEStarOpen_topEx33 _,
      mem_univ x, hx, ?_⟩
    simp
  · intro hopen
    rw [WithTopology.isOpen_iff] at hopen
    rcases hopen with hemp | h0 | huniv
    · have : (0 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹'
        ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) := by simp [pt33]
      rw [hemp] at this; exact False.elim this
    · have : (1 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹'
        ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) := by simp [pt33]
      rw [h0] at this; simp at this
    · have : (2 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹'
        ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) := by rw [huniv]; trivial
      simp [pt33] at this
  · rw [WithTopology.isOpen_iff]
    refine Or.inr (Or.inl (ext fun i ↦ ?_))
    fin_cases i <;> simp [pt33]
  · intro hbi
    obtain ⟨_, V, _, _, _, _, hsub⟩ := hbi (pt33 0) rfl
    simp only [EStarOperation.univOp_apply, univ_inter, opEx33Right_apply] at hsub
    split_ifs at hsub
    · have : pt33 1 ∈ ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) := hsub (by simp)
      simp at this
    · have : pt33 1 ∈ ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) := hsub (mem_univ _)
      simp at this

/-- Example 3.4 (following Proposition 3.5) showing an $e^\star_{[\gamma,\gamma']}$-open set
that is not $[\gamma,\gamma']$-open (`IsBiopen`). -/
theorem example_isEStarBiopen_not_isBiopen :
    IsEStarBiopen EStarOperation.idOp EStarOperation.idOp
      ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) ∧
    ¬ IsBiopen EStarOperation.idOp EStarOperation.idOp
      ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) := by
  refine ⟨IsEStarOpen.isEStarBiopen_idOp (isEStarOpen_topEx33 _), fun hbi ↦ ?_⟩
  obtain ⟨U, V, hU, hV, h1U, h1V, hsub⟩ := hbi (pt33 1) (by simp)
  have hUuniv : U = Set.univ := by
    rw [WithTopology.isOpen_iff] at hU
    rcases hU with hemp | h0 | huniv
    · have : (1 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹' U := h1U
      rw [hemp] at this; exact False.elim this
    · have : (1 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹' U := h1U
      rw [h0] at this; simp at this
    · exact fin3_set_ext fun i ↦ by
        have : i ∈ WithTopology.toTopology topEx33 ⁻¹' U := by rw [huniv]; trivial
        simpa [pt33] using this
  have hVuniv : V = Set.univ := by
    rw [WithTopology.isOpen_iff] at hV
    rcases hV with hemp | h0 | huniv
    · have : (1 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹' V := h1V
      rw [hemp] at this; exact False.elim this
    · have : (1 : Fin 3) ∈ WithTopology.toTopology topEx33 ⁻¹' V := h1V
      rw [h0] at this; simp at this
    · exact fin3_set_ext fun i ↦ by
        have : i ∈ WithTopology.toTopology topEx33 ⁻¹' V := by rw [huniv]; trivial
        simpa [pt33] using this
  rw [hUuniv, hVuniv] at hsub
  have : pt33 2 ∈ ({pt33 0, pt33 1} : Set (WithTopology (Fin 3) topEx33)) :=
    hsub ⟨mem_univ _, mem_univ _⟩
  simp at this

/-- Operation on discrete `Fin 3` from Example 3.5 (following Proposition 3.7). -/
noncomputable def opExDisc : EStarOperation (Fin 3) where
  toFun A := @ite _ (A = {(0 : Fin 3), 1} ∨ A = {(1 : Fin 3), 2})
    (Classical.propDecidable _) A Set.univ
  subset_apply _ _ := by
    split_ifs
    · exact Subset.rfl
    · exact subset_univ _

@[simp]
private lemma opExDisc_apply (A : Set (Fin 3)) :
    opExDisc A = @ite _ (A = {(0 : Fin 3), 1} ∨ A = {(1 : Fin 3), 2})
      (Classical.propDecidable _) A Set.univ :=
  rfl

/-- Example 3.5 (following Proposition 3.7): On discrete `Fin 3`, `{1}` is
$e^\star_{[\gamma,\gamma']}$-open without being $e^\star_\gamma$-open. -/
theorem example_isEStarBiopen_not_isEStarOpOpen :
    IsEStarBiopen opExDisc opExDisc ({(1 : Fin 3)} : Set (Fin 3)) ∧
    ¬ IsEStarOpOpen opExDisc ({(1 : Fin 3)} : Set (Fin 3)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨{(0 : Fin 3), 1}, {(1 : Fin 3), 2},
      isEStarOpen_of_discreteTopology _, isEStarOpen_of_discreteTopology _,
      by simp, by simp, ?_⟩
    simp only [opExDisc_apply, true_or, or_true, ↓reduceIte]
    intro y hy
    fin_cases y <;> simp at hy ⊢
  · intro hop
    obtain ⟨U, _, h1U, hsub⟩ := hop 1 rfl
    simp only [opExDisc_apply] at hsub
    split_ifs at hsub with hor
    · rcases hor with rfl | rfl
      · have : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := hsub (by simp)
        simp at this
      · have : (2 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := hsub (by simp)
        simp at this
    · have : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := hsub (mem_univ _)
      simp at this

end Example33AndBiopen

section Example41AndErrata

/-- Topology on `Fin 3` with open sets `∅, {0}, {1}, {0, 1}, univ`. -/
@[instance_reducible]
def topEx41 : TopologicalSpace (Fin 3) where
  IsOpen U := (2 : Fin 3) ∉ U ∨ U = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter U V hU hV := by
    rcases hU with h2U | rfl
    · exact Or.inl fun h ↦ h2U h.1
    · simpa only [univ_inter] using hV
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · exact Or.inr (Subset.antisymm (subset_univ _) (subset_sUnion_of_mem huniv))
    · refine Or.inl fun ⟨U, hUS, h2U⟩ ↦ ?_
      rcases hS U hUS with h2n | rfl
      · exact h2n h2U
      · exact huniv hUS

/-- Canonical points of `WithTopology (Fin 3) topEx41`. -/
noncomputable def pt41 (i : Fin 3) : WithTopology (Fin 3) topEx41 :=
  WithTopology.toTopology topEx41 i

@[simp]
private lemma pt41_eq_iff {i j : Fin 3} : pt41 i = pt41 j ↔ i = j :=
  ⟨fun h ↦ WithTopology.toTopology_injective topEx41 h, congrArg pt41⟩

private lemma isOpen_topEx41_iff {U : Set (WithTopology (Fin 3) topEx41)} :
    IsOpen U ↔ pt41 2 ∉ U ∨ U = Set.univ := by
  rw [WithTopology.isOpen_iff]
  refine or_congr Iff.rfl ⟨fun h ↦ fin3_set_ext fun i ↦ ?_, fun h ↦ ?_⟩
  · have : i ∈ WithTopology.toTopology topEx41 ⁻¹' U := by rw [h]; trivial
    simpa [pt41] using this
  · rw [h]; rfl

private lemma isClosed_topEx41_iff {F : Set (WithTopology (Fin 3) topEx41)} :
    IsClosed F ↔ pt41 2 ∈ F ∨ F = ∅ := by
  rw [← isOpen_compl_iff, isOpen_topEx41_iff, mem_compl_iff, not_not]
  exact or_congr Iff.rfl
    ⟨fun h ↦ compl_compl F ▸ by rw [h, compl_univ], fun h ↦ by rw [h, compl_empty]⟩

private lemma closure_topEx41 (S : Set (WithTopology (Fin 3) topEx41)) :
    closure S = if S = ∅ then ∅ else insert (pt41 2) S := by
  split_ifs with hemp
  · subst hemp; exact closure_empty
  · refine Subset.antisymm
      (closure_minimal (subset_insert _ _) (isClosed_topEx41_iff.mpr (Or.inl (mem_insert _ _)))) ?_
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hxS
    · have hcl := isClosed_topEx41_iff.mp (isClosed_closure (s := S))
      rcases hcl with h2 | hclemp
      · exact h2
      · exfalso
        apply hemp
        exact eq_empty_of_subset_empty (hclemp ▸ subset_closure)
    · exact subset_closure hxS

private lemma closure_pt41_zero :
    closure ({pt41 0} : Set (WithTopology (Fin 3) topEx41)) = {pt41 2, pt41 0} := by
  rw [closure_topEx41]
  have hne : ({pt41 0} : Set (WithTopology (Fin 3) topEx41)) ≠ ∅ := singleton_ne_empty _
  simp only [hne, ↓reduceIte]

private lemma closure_pt41_one :
    closure ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) = {pt41 2, pt41 1} := by
  rw [closure_topEx41]
  have hne : ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) ≠ ∅ := singleton_ne_empty _
  simp only [hne, ↓reduceIte]

private lemma isEStarOpen_topEx41_iff {S : Set (WithTopology (Fin 3) topEx41)} :
    IsEStarOpen S ↔ S ≠ {pt41 2} := by
  have hro0 : IsRegularOpen ({pt41 0} : Set (WithTopology (Fin 3) topEx41)) := by
    rw [isRegularOpen_iff, closure_pt41_zero]
    have hopen0 : IsOpen ({pt41 0} : Set (WithTopology (Fin 3) topEx41)) :=
      isOpen_topEx41_iff.mpr (Or.inl (by simp))
    refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal (subset_insert _ _) hopen0)
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_interior.mp hx
    rcases isOpen_topEx41_iff.mp hUopen with h2U | rfl
    · rcases mem_insert_iff.mp (hUsub hxU) with rfl | hx0
      · exact False.elim (h2U hxU)
      · exact hx0
    · have : pt41 1 ∈ ({pt41 2, pt41 0} : Set (WithTopology (Fin 3) topEx41)) :=
        hUsub (mem_univ _)
      simp at this
  have hro1 : IsRegularOpen ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) := by
    rw [isRegularOpen_iff, closure_pt41_one]
    have hopen1 : IsOpen ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) :=
      isOpen_topEx41_iff.mpr (Or.inl (by simp))
    refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal (subset_insert _ _) hopen1)
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_interior.mp hx
    rcases isOpen_topEx41_iff.mp hUopen with h2U | rfl
    · rcases mem_insert_iff.mp (hUsub hxU) with rfl | hx1
      · exact False.elim (h2U hxU)
      · exact hx1
    · have : pt41 0 ∈ ({pt41 2, pt41 1} : Set (WithTopology (Fin 3) topEx41)) :=
        hUsub (mem_univ _)
      simp at this
  constructor
  · intro hS heq
    subst heq
    have hdc : deltaClosure ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) = {pt41 2} := by
      refine Subset.antisymm (fun x hx ↦ ?_) subset_deltaClosure
      obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
      change pt41 i ∈ {pt41 2}
      fin_cases i
      · obtain ⟨y, hy0, hy2⟩ := mem_deltaClosure_iff_forall_isRegularOpen.mp hx _ hro0 rfl
        have h02 : pt41 0 = pt41 2 :=
          (mem_singleton_iff.mp hy0).symm.trans (mem_singleton_iff.mp hy2)
        simp at h02
      · obtain ⟨y, hy1, hy2⟩ := mem_deltaClosure_iff_forall_isRegularOpen.mp hx _ hro1 rfl
        have h12 : pt41 1 = pt41 2 :=
          (mem_singleton_iff.mp hy1).symm.trans (mem_singleton_iff.mp hy2)
        simp at h12
      · rfl
    have hsub := isEStarOpen_iff.mp hS rfl
    rw [hdc] at hsub
    have hint : interior ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_interior.mp hx
      rcases isOpen_topEx41_iff.mp hUopen with h2U | rfl
      · have hx' := hUsub hxU
        rw [mem_singleton_iff] at hx'
        subst hx'
        exact h2U hxU
      · have : pt41 0 ∈ ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) := hUsub (mem_univ _)
        simp at this
    rw [hint, closure_empty] at hsub
    exact hsub
  · intro hne
    rw [isEStarOpen_iff]
    intro x hxS
    have h01 : pt41 0 ∈ S ∨ pt41 1 ∈ S := by
      by_contra hnot
      push Not at hnot
      apply hne
      refine fin3_set_ext fun i ↦ ?_
      change pt41 i ∈ S ↔ pt41 i = pt41 2
      fin_cases i
      · exact iff_of_false hnot.1 (by simp)
      · exact iff_of_false hnot.2 (by simp)
      · obtain ⟨j, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
        change pt41 j ∈ S at hxS
        fin_cases j
        · exact False.elim (hnot.1 hxS)
        · exact False.elim (hnot.2 hxS)
        · exact iff_of_true hxS rfl
    rcases h01 with h0S | h1S
    · have hsub : ({pt41 2, pt41 0} : Set (WithTopology (Fin 3) topEx41)) ⊆
          closure (interior (deltaClosure S)) := by
        rw [← closure_pt41_zero]
        refine closure_mono (interior_maximal (singleton_subset_iff.mpr (subset_deltaClosure h0S))
          (isOpen_topEx41_iff.mpr (Or.inl (by simp))))
      obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
      change pt41 i ∈ closure (interior (deltaClosure S))
      fin_cases i
      · exact hsub (by simp)
      · have hsub1 : ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) ⊆
            closure (interior (deltaClosure S)) :=
          subset_closure.trans (closure_mono (interior_maximal
            (singleton_subset_iff.mpr (subset_deltaClosure hxS))
            (isOpen_topEx41_iff.mpr (Or.inl (by simp)))))
        exact hsub1 rfl
      · exact hsub (by simp)
    · have hsub : ({pt41 2, pt41 1} : Set (WithTopology (Fin 3) topEx41)) ⊆
          closure (interior (deltaClosure S)) := by
        rw [← closure_pt41_one]
        refine closure_mono (interior_maximal (singleton_subset_iff.mpr (subset_deltaClosure h1S))
          (isOpen_topEx41_iff.mpr (Or.inl (by simp))))
      obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
      change pt41 i ∈ closure (interior (deltaClosure S))
      fin_cases i
      · have hsub0 : ({pt41 0} : Set (WithTopology (Fin 3) topEx41)) ⊆
            closure (interior (deltaClosure S)) :=
          subset_closure.trans (closure_mono (interior_maximal
            (singleton_subset_iff.mpr (subset_deltaClosure hxS))
            (isOpen_topEx41_iff.mpr (Or.inl (by simp)))))
        exact hsub0 rfl
      · exact hsub (by simp)
      · exact hsub (by simp)

private lemma isEStarOpen_pt41_zero :
    IsEStarOpen ({pt41 0} : Set (WithTopology (Fin 3) topEx41)) := by
  rw [isEStarOpen_topEx41_iff]
  intro heq
  have : pt41 0 ∈ ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) := heq ▸ rfl
  simp at this

/-- Section 3 erratum counterexample (1): On `WithTopology (Fin 3) topEx41`, `{2}` is
$e^\star_{[\mathrm{id},\mathrm{id}]}$-open (as the intersection of the $e^\star$-open sets
`{0, 2}` and `{1, 2}`), yet `{2}` is not $e^\star$-open. -/
theorem errata_isEStarBiopen_idOp_not_isEStarOpen :
    IsEStarBiopen EStarOperation.idOp EStarOperation.idOp
      ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) ∧
    ¬ IsEStarOpen ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) := by
  have h02 : IsEStarOpen ({pt41 0, pt41 2} : Set (WithTopology (Fin 3) topEx41)) := by
    rw [isEStarOpen_topEx41_iff]
    intro heq
    have : pt41 0 ∈ ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) := heq ▸ by simp
    simp at this
  have h12 : IsEStarOpen ({pt41 1, pt41 2} : Set (WithTopology (Fin 3) topEx41)) := by
    rw [isEStarOpen_topEx41_iff]
    intro heq
    have : pt41 1 ∈ ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) := heq ▸ by simp
    simp at this
  refine ⟨fun x hx ↦ ?_, fun h2 ↦ isEStarOpen_topEx41_iff.mp h2 rfl⟩
  rw [mem_singleton_iff] at hx
  subst hx
  refine ⟨{pt41 0, pt41 2}, {pt41 1, pt41 2}, h02, h12, by simp, by simp, ?_⟩
  simp only [EStarOperation.idOp_apply]
  intro y hy
  obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx41) y
  change pt41 i ∈ ({pt41 2} : Set (WithTopology (Fin 3) topEx41))
  fin_cases i
  · exfalso; simp [pt41] at hy
  · exfalso; simp [pt41] at hy
  · rfl

/-- Section 3 erratum counterexamples (2) and (3): On `WithTopology (Fin 3) topEx41`,
$e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(\{0, 1\}) = \{0, 1\}$, whereas
$e^\star\mathrm{Cl}(\{0, 1\}) = X$ (so $e^\star\mathrm{Cl}(A) \not\subseteq
e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$) and $\{0, 1\}$ is not $e^\star$-closed. -/
theorem errata_eStarClosure_and_preClosure_not_closed :
    eStarBiPreClosure EStarOperation.idOp EStarOperation.idOp
      ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41)) = {pt41 0, pt41 1} ∧
    eStarClosure ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41)) = Set.univ ∧
    ¬ IsEStarClosed
      (eStarBiPreClosure EStarOperation.idOp EStarOperation.idOp
        ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41))) := by
  have h02 : IsEStarOpen ({pt41 0, pt41 2} : Set (WithTopology (Fin 3) topEx41)) := by
    rw [isEStarOpen_topEx41_iff]
    intro heq
    have : pt41 0 ∈ ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) := heq ▸ by simp
    simp at this
  have h12 : IsEStarOpen ({pt41 1, pt41 2} : Set (WithTopology (Fin 3) topEx41)) := by
    rw [isEStarOpen_topEx41_iff]
    intro heq
    have : pt41 1 ∈ ({pt41 2} : Set (WithTopology (Fin 3) topEx41)) := heq ▸ by simp
    simp at this
  have hpre : eStarBiPreClosure EStarOperation.idOp EStarOperation.idOp
      ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41)) = {pt41 0, pt41 1} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_eStarBiPreClosure _ _ _)
    obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
    change pt41 i ∈ {pt41 0, pt41 1}
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      change pt41 2 ∈ eStarBiPreClosure EStarOperation.idOp EStarOperation.idOp
        {pt41 0, pt41 1} at hx
      obtain ⟨y, hyUW, hy01⟩ := mem_eStarBiPreClosure_iff.mp hx
        {pt41 0, pt41 2} {pt41 1, pt41 2} h02 h12 (by simp) (by simp)
      simp only [EStarOperation.idOp_apply] at hyUW
      obtain ⟨j, rfl⟩ := (WithTopology.toTopology_surjective topEx41) y
      change pt41 j ∈ _ at hyUW hy01
      fin_cases j <;> simp at hyUW hy01
  refine ⟨hpre, ?_, ?_⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ mem_eStarClosure_iff.mpr fun U hU hxU ↦ ?_
    have hne : U ≠ {pt41 2} := isEStarOpen_topEx41_iff.mp hU
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    apply hne
    refine fin3_set_ext fun i ↦ ?_
    change pt41 i ∈ U ↔ pt41 i = pt41 2
    fin_cases i
    · refine iff_of_false (fun h0U ↦ ?_) (by simp)
      have : pt41 0 ∈ U ∩ ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41)) := ⟨h0U, by simp⟩
      rw [hdisj] at this; exact this
    · refine iff_of_false (fun h1U ↦ ?_) (by simp)
      have : pt41 1 ∈ U ∩ ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41)) := ⟨h1U, by simp⟩
      rw [hdisj] at this; exact this
    · obtain ⟨k, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
      change pt41 k ∈ U at hxU
      fin_cases k
      · have : pt41 0 ∈ U ∩ ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41)) :=
          ⟨hxU, by simp⟩
        rw [hdisj] at this; exact False.elim this
      · have : pt41 1 ∈ U ∩ ({pt41 0, pt41 1} : Set (WithTopology (Fin 3) topEx41)) :=
          ⟨hxU, by simp⟩
        rw [hdisj] at this; exact False.elim this
      · exact iff_of_true hxU rfl
  · rw [hpre, isEStarClosed_iff, isEStarOpen_topEx41_iff, not_not]
    exact fin3_set_ext fun i ↦ by fin_cases i <;> simp [pt41]

/-- Non-$e^\star$-open operation on `WithTopology (Fin 3) topEx41` mapping `{0} ↦ {0, 2}` and all
other subsets to `univ`. -/
noncomputable def opEx41Witness : EStarOperation (WithTopology (Fin 3) topEx41) where
  toFun A := @ite _ (A = ({pt41 0} : Set (WithTopology (Fin 3) topEx41)))
    (Classical.propDecidable _) {pt41 0, pt41 2} Set.univ
  subset_apply _ _ := by
    split_ifs with h0
    · rw [h0]; exact singleton_subset_iff.mpr (by simp)
    · exact subset_univ _

@[simp]
private lemma opEx41Witness_apply (A : Set (WithTopology (Fin 3) topEx41)) :
    opEx41Witness A = @ite _ (A = ({pt41 0} : Set (WithTopology (Fin 3) topEx41)))
      (Classical.propDecidable _) {pt41 0, pt41 2} Set.univ :=
  rfl

private lemma isEStarBiopen_opEx41Witness_iff
    {A : Set (WithTopology (Fin 3) topEx41)} :
    IsEStarBiopen opEx41Witness EStarOperation.univOp A ↔ A = ∅ ∨ A = Set.univ := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases eq_empty_or_nonempty A with hemp | ⟨x, hxA⟩
    · exact Or.inl hemp
    · refine Or.inr (eq_univ_iff_forall.mpr fun z ↦ ?_)
      obtain ⟨U, _, _, _, hxU, _, hsub⟩ := hA x hxA
      simp only [EStarOperation.univOp_apply, inter_univ, opEx41Witness_apply] at hsub
      split_ifs at hsub with hU0
      · rw [hU0] at hxU
        rw [mem_singleton_iff] at hxU
        subst hxU
        obtain ⟨U2, _, _, _, h2U2, _, hsub2⟩ := hA (pt41 2) (hsub (by simp))
        simp only [EStarOperation.univOp_apply, inter_univ, opEx41Witness_apply] at hsub2
        have hne2 : U2 ≠ {pt41 0} := by
          intro heq; rw [heq] at h2U2; simp at h2U2
        simp only [hne2, ↓reduceIte] at hsub2
        exact hsub2 (mem_univ z)
      · exact hsub (mem_univ z)
  · rintro (rfl | rfl)
    · exact isEStarBiopen_empty _ _
    · exact isEStarBiopen_univ _ _

/-- Witness for Example 3.6 (following Theorem 3.3 and Remark 3.7): On
`WithTopology (Fin 3) topEx41` with $\gamma = \mathrm{opEx41Witness}$ and
$\gamma' = \mathrm{univOp}$, $\gamma$ is not $e^\star$-open,
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(\{1\}) = \{1, 2\} \subsetneq X =
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(\{1\})$, and $e^\star\mathrm{Cl}_{[\gamma,\gamma']}$
is not idempotent. -/
theorem example_non_open_op_preClosure_not_idem :
    ¬ IsEStarOpenOp opEx41Witness ∧
    eStarBiPreClosure opEx41Witness EStarOperation.univOp
      ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) = {pt41 1, pt41 2} ∧
    eStarBiclosure opEx41Witness EStarOperation.univOp
      ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) = Set.univ ∧
    eStarBiPreClosure opEx41Witness EStarOperation.univOp
      (eStarBiPreClosure opEx41Witness EStarOperation.univOp
        ({pt41 1} : Set (WithTopology (Fin 3) topEx41))) = Set.univ := by
  have hpre1 : eStarBiPreClosure opEx41Witness EStarOperation.univOp
      ({pt41 1} : Set (WithTopology (Fin 3) topEx41)) = {pt41 1, pt41 2} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
      change pt41 i ∈ {pt41 1, pt41 2}
      fin_cases i
      · exfalso
        obtain ⟨y, hyUW, hy1⟩ := mem_eStarBiPreClosure_iff.mp hx
          {pt41 0} Set.univ isEStarOpen_pt41_zero isEStarOpen_univ rfl (mem_univ _)
        rw [mem_singleton_iff] at hy1
        subst hy1
        have hyL : pt41 1 ∈ opEx41Witness {pt41 0} := hyUW.1
        simp at hyL
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [mem_eStarBiPreClosure_iff]
      intro U _ _ _ hxU _
      simp only [EStarOperation.univOp_apply, inter_univ, opEx41Witness_apply]
      have hne0 : U ≠ {pt41 0} := by
        intro heq; rw [heq] at hxU
        rcases hx with rfl | hx2
        · simp at hxU
        · rw [mem_singleton_iff] at hx2; subst hx2; simp at hxU
      simp only [hne0, ↓reduceIte]
      exact ⟨pt41 1, mem_univ _, rfl⟩
  refine ⟨fun hop ↦ ?_, hpre1, ?_, ?_⟩
  · obtain ⟨V, hVop, h0V, hVsub⟩ := hop (pt41 0) {pt41 0} isEStarOpen_pt41_zero rfl
    have hVbi : IsEStarBiopen opEx41Witness EStarOperation.univOp V :=
      hVop.isEStarBiopen EStarOperation.univOp
    rcases isEStarBiopen_opEx41Witness_iff.mp hVbi with rfl | rfl
    · exact h0V
    · have h1in : pt41 1 ∈ opEx41Witness {pt41 0} := hVsub (mem_univ (pt41 1))
      simp only [opEx41Witness_apply, ↓reduceIte] at h1in
      simp at h1in
  · refine eq_univ_iff_forall.mpr fun x ↦ mem_eStarBiclosure_iff.mpr fun V hV hxV ↦ ?_
    rcases isEStarBiopen_opEx41Witness_iff.mp hV with rfl | rfl
    · exact False.elim hxV
    · exact ⟨pt41 1, mem_univ _, rfl⟩
  · rw [hpre1]
    refine eq_univ_iff_forall.mpr fun _ ↦ ?_
    rw [mem_eStarBiPreClosure_iff]
    intro U _ _ _ _ _
    simp only [EStarOperation.univOp_apply, inter_univ, opEx41Witness_apply]
    split_ifs
    · exact ⟨pt41 2, by simp, by simp⟩
    · exact ⟨pt41 1, mem_univ _, by simp⟩

/-- Witness for Example 4.1: On `WithTopology (Fin 3) topEx41`, for
$f = \mathrm{id}$, $\gamma = \gamma' = \beta' = \mathrm{univOp}$, and
$\beta = \mathrm{opEx41Witness}$, preimages of $e^\star_{[\beta,\beta']}$-closed sets are
$e^\star_{[\gamma,\gamma']}$-closed (condition (4) of Theorem 4.1), yet $f$ is not
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous. -/
theorem example4_1_not_isEStarBiContinuous :
    (∀ B : Set (WithTopology (Fin 3) topEx41),
      IsEStarBiclosed opEx41Witness EStarOperation.univOp B →
      IsEStarBiclosed EStarOperation.univOp EStarOperation.univOp (id ⁻¹' B)) ∧
    ¬ IsEStarBiContinuous EStarOperation.univOp EStarOperation.univOp
      opEx41Witness EStarOperation.univOp
      (id : WithTopology (Fin 3) topEx41 → WithTopology (Fin 3) topEx41) := by
  refine ⟨fun B hB ↦ ?_, fun hcont ↦ ?_⟩
  · rw [isEStarBiclosed_iff] at hB ⊢
    rw [preimage_id]
    rcases isEStarBiopen_opEx41Witness_iff.mp hB with hBc | hBc
    · rw [hBc]; exact isEStarBiopen_empty _ _
    · rw [hBc]; exact isEStarBiopen_univ _ _
  · obtain ⟨U, V, _, _, _, _, hsub⟩ :=
      hcont (pt41 0) {pt41 0} Set.univ isEStarOpen_pt41_zero isEStarOpen_univ rfl (mem_univ _)
    simp only [EStarOperation.univOp_apply, inter_self, image_id, inter_univ,
      opEx41Witness_apply, ↓reduceIte] at hsub
    have : pt41 1 ∈ ({pt41 0, pt41 2} : Set (WithTopology (Fin 3) topEx41)) := hsub (mem_univ _)
    simp at this

/-- Cyclic rotation $s_1 \mapsto s_2 \mapsto s_3 \mapsto s_1$ on `WithTopology (Fin 3) topEx41`
from Example 4.2 (following Remarks 4.3–4.4). -/
noncomputable def rot41 :
    WithTopology (Fin 3) topEx41 → WithTopology (Fin 3) topEx41 :=
  fun x ↦ WithTopology.toTopology topEx41 (x.ofTopology + 1)

/-- `opEx41Witness` is an $e^\star$-regular operation on `WithTopology (Fin 3) topEx41`. -/
theorem isEStarRegularOp_opEx41Witness :
    IsEStarRegularOp opEx41Witness := by
  intro x U V _ _ hxU hxV
  obtain ⟨i, rfl⟩ := (WithTopology.toTopology_surjective topEx41) x
  change pt41 i ∈ U at hxU
  change pt41 i ∈ V at hxV
  fin_cases i
  · refine ⟨{pt41 0}, isEStarOpen_pt41_zero, rfl, ?_⟩
    simp only [opEx41Witness_apply, ↓reduceIte]
    split_ifs <;> simp
  · refine ⟨Set.univ, isEStarOpen_univ, mem_univ _, ?_⟩
    have hU : U ≠ {pt41 0} := by intro h; rw [h] at hxU; simp [pt41] at hxU
    have hV : V ≠ {pt41 0} := by intro h; rw [h] at hxV; simp [pt41] at hxV
    simp [hU, hV]
  · refine ⟨Set.univ, isEStarOpen_univ, mem_univ _, ?_⟩
    have hU : U ≠ {pt41 0} := by intro h; rw [h] at hxU; simp [pt41] at hxU
    have hV : V ≠ {pt41 0} := by intro h; rw [h] at hxV; simp [pt41] at hxV
    simp [hU, hV]

/-- `EStarOperation.univOp` is an $e^\star$-regular operation. -/
theorem isEStarRegularOp_univOp :
    IsEStarRegularOp (EStarOperation.univOp :
      EStarOperation (WithTopology (Fin 3) topEx41)) := by
  intro x _ _ _ _ hxU _
  refine ⟨Set.univ, isEStarOpen_univ, mem_univ x, ?_⟩
  simp only [EStarOperation.univOp_apply, inter_self, Subset.rfl]

/-- Witness for Example 4.2 (following Remarks 4.3–4.4): On
`WithTopology (Fin 3) topEx41` with $\gamma = \beta = \mathrm{opEx41Witness}$ and
$\gamma' = \beta' = \mathrm{univOp}$, the cyclic rotation `rot41` is continuous with respect to the
induced $e^\star_{[\gamma, X]}$-open topology yet fails to be
$(e^\star_{[\gamma, X]}, e^\star_{[\gamma, X]})$-continuous. -/
theorem example_continuous_induced_not_isEStarBiContinuous :
    @Continuous _ _
      (eStarBiopenTopology isEStarRegularOp_opEx41Witness isEStarRegularOp_univOp)
      (eStarBiopenTopology isEStarRegularOp_opEx41Witness isEStarRegularOp_univOp)
      rot41 ∧
    ¬ IsEStarBiContinuous opEx41Witness EStarOperation.univOp
      opEx41Witness EStarOperation.univOp rot41 := by
  refine ⟨?_, fun hcont ↦ ?_⟩
  · rw [continuous_def]
    intro V hV
    rw [isOpen_eStarBiopenTopology_iff] at hV ⊢
    rcases isEStarBiopen_opEx41Witness_iff.mp hV with rfl | rfl
    · rw [preimage_empty]; exact isEStarBiopen_empty _ _
    · rw [preimage_univ]; exact isEStarBiopen_univ _ _
  · have hrot2 : rot41 (pt41 2) = pt41 0 := by
      simp [rot41, pt41, WithTopology.ofTopology_toTopology]
    obtain ⟨U, _, _, _, h2U, _, hsub⟩ :=
      hcont (pt41 2) {pt41 0} Set.univ isEStarOpen_pt41_zero isEStarOpen_univ
        (hrot2 ▸ rfl) (mem_univ _)
    have hUne : U ≠ {pt41 0} := by intro h; rw [h] at h2U; simp at h2U
    simp only [EStarOperation.univOp_apply, inter_univ, opEx41Witness_apply,
      hUne, ↓reduceIte, image_univ] at hsub
    have hrot0 : rot41 (pt41 0) = pt41 1 := by
      simp [rot41, pt41, WithTopology.ofTopology_toTopology]
    have : pt41 1 ∈ ({pt41 0, pt41 2} : Set (WithTopology (Fin 3) topEx41)) :=
      hsub ⟨pt41 0, hrot0⟩
    simp at this

end Example41AndErrata

section NonVacuity

/-- Non-vacuity witness: `WithTopology (Fin 3) topEx31` is $e^\star_{\mathrm{id}}$-regular. -/
theorem example_isEStarOpRegularSpace_idOp :
    IsEStarOpRegularSpace
      (EStarOperation.idOp : EStarOperation (WithTopology (Fin 3) topEx31)) :=
  fun _ V hV hxV ↦ ⟨V, hV, hxV, Subset.rfl⟩

/-- Non-vacuity witness: `WithTopology (Fin 3) topEx31` satisfies binary intersection closure of
$e^\star$-open sets and $e^\star_{[\mathrm{id},\mathrm{id}]}$-regularity simultaneously. -/
theorem example_isEStarBiRegularSpace_and_inter_closed :
    (∀ U V : Set (WithTopology (Fin 3) topEx31),
      IsEStarOpen U → IsEStarOpen V → IsEStarOpen (U ∩ V)) ∧
    IsEStarBiRegularSpace
      (EStarOperation.idOp : EStarOperation (WithTopology (Fin 3) topEx31))
      EStarOperation.idOp :=
  ⟨fun _ _ _ _ ↦ isEStarOpen_topEx31 _,
    fun _ U hU hxU ↦ ⟨U, U, hU, hU, hxU, hxU, by simp⟩⟩

/-- Non-vacuity witness: on `WithTopology (Fin 3) topEx33`, `{u₁}` is
$[\mathrm{id},\mathrm{id}]$-open (`IsBiopen`). -/
theorem example_isBiopen_pt33_zero :
    IsBiopen (EStarOperation.idOp : EStarOperation (WithTopology (Fin 3) topEx33))
      EStarOperation.idOp ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) := by
  have h0 : IsOpen ({pt33 0} : Set (WithTopology (Fin 3) topEx33)) := by
    rw [WithTopology.isOpen_iff]
    refine Or.inr (Or.inl (ext fun i ↦ ?_))
    fin_cases i <;> simp [pt33]
  exact fun _ hx ↦ ⟨{pt33 0}, {pt33 0}, h0, h0, hx, hx, by simp⟩

/-- Non-vacuity witness: the identity map on `WithTopology (Fin 3) topEx31` is
$(e^\star_{[\mathrm{id},\mathrm{id}]}, e^\star_{[\mathrm{id},\mathrm{id}]})$-continuous. -/
theorem example_isEStarBiContinuous_id_topEx31 :
    IsEStarBiContinuous
      (EStarOperation.idOp : EStarOperation (WithTopology (Fin 3) topEx31))
      EStarOperation.idOp EStarOperation.idOp EStarOperation.idOp id :=
  fun _ W S hW hS hfxW hfxS ↦ ⟨W, S, hW, hS, hfxW, hfxS, by simp⟩

/-- Non-vacuity witness: the identity map on `WithTopology (Fin 3) topEx31` is
$(e^\star_{[\mathrm{id},\mathrm{id}]}, e^\star_{[\mathrm{id},\mathrm{id}]})$-closed. -/
theorem example_isEStarBiClosedMap_id_topEx31 :
    IsEStarBiClosedMap
      (EStarOperation.idOp : EStarOperation (WithTopology (Fin 3) topEx31))
      EStarOperation.idOp EStarOperation.idOp EStarOperation.idOp id :=
  fun _ hA ↦ by simpa only [image_id] using hA

end NonVacuity

end Papers.arxiv_2412_12554
