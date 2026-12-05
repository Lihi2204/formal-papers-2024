module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, Pavel Pták, "Quantum
   Logics that are Symmetric-difference-closed", arXiv:2401.13651,
   https://arxiv.org/abs/2401.13651v1, DOI: https://doi.org/10.1007/s10773-021-04950-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2401_13651.EnrichedQuantumLogic

/-!
# States, Z₂-States, and Example 2.6 on Enriched Quantum Logics

This module formalizes states, the topology and convexity of state spaces, subadditive vs.
non-subadditive states, `ZMod 2`-valued states and their extension theorem, and the lattice EQL
counterexample (Example 2.6) of `main.tex` (lines 182–397):

1. **States (`IsState`, `stateSpace`, `diracState`)**: Definition 2.2,
   equivalence with `OrthomodularPoset.IsState`, `apply_bot`, `apply_compl`, `mono`, and
   `diracState_mem_stateSpace`.
2. **Metric, convex, compact, and Boolean-extension theorems (`Theorem 2.3`)**:
   `|s A - s B| ≤ s (Δ.symmDiff A B)` and `s B = 0 → s A = s (Δ.symmDiff A B)`; convexity,
   closedness, compactness of `Δ.stateSpace`, and `exists_state_extension_of_isBoolean`;
   `IsSubadditiveState`, `IsSubadditiveState.isState`, and `exists_state_not_isSubadditiveState`.
3. **`ZMod 2`-states (`Definition 2.4`, `Theorem 2.5`) and `Example 2.6`**:
   `IsZ2State`, `IsTwoValuedState`, `exists_z2State_extension`, and the 32-element non-Boolean
   lattice `example26EQL` with `example26State_not_extends_top`,
   `example26State_not_extends_top_twoValued`, `example26Z2State_extends_top`, and the
   explicit-extension discrepancy witness `example26PaperV_not_isZ2State`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2401_13651`:

- `EnrichedQuantumLogic.IsState`, `EnrichedQuantumLogic.stateSpace`,
  `EnrichedQuantumLogic.IsState.toOMPState`, `EnrichedQuantumLogic.diracState`,
  `EnrichedQuantumLogic.diracState_mem_stateSpace`
- `EnrichedQuantumLogic.IsState.abs_sub_le_symmDiff`,
  `EnrichedQuantumLogic.IsState.apply_eq_apply_symmDiff_of_eq_zero`
- `EnrichedQuantumLogic.convex_stateSpace`, `EnrichedQuantumLogic.isClosed_stateSpace`,
  `EnrichedQuantumLogic.isCompact_stateSpace`,
  `EnrichedQuantumLogic.exists_state_extension_of_isBoolean`
- `EnrichedQuantumLogic.IsSubadditiveState`, `EnrichedQuantumLogic.IsSubadditiveState.isState`,
  `EnrichedQuantumLogic.exists_state_not_isSubadditiveState`
- `EnrichedQuantumLogic.IsZ2State`, `EnrichedQuantumLogic.IsTwoValuedState`,
  `EnrichedQuantumLogic.exists_z2State_extension`
- `EnrichedQuantumLogic.example26EQL`, `EnrichedQuantumLogic.example26EQL_card`,
  `EnrichedQuantumLogic.example26EQL_isLattice`, `EnrichedQuantumLogic.example26EQL_not_isBoolean`,
  `EnrichedQuantumLogic.example26State`, `EnrichedQuantumLogic.example26Z2State`,
  `EnrichedQuantumLogic.example26State_eq_z2State`,
  `EnrichedQuantumLogic.example26State_isTwoValuedState`,
  `EnrichedQuantumLogic.example26Z2State_isZ2State`,
  `EnrichedQuantumLogic.example26State_not_extends_top`,
  `EnrichedQuantumLogic.example26State_not_extends_top_twoValued`,
  `EnrichedQuantumLogic.example26Z2State_extends_top`,
  `EnrichedQuantumLogic.example26PaperV`, `EnrichedQuantumLogic.example26PaperV_not_isZ2State`

## Source correspondence

Corresponds to Section 2 (`\label{def:2.2}` through `\label{ex:2.6}`) of
`main.tex` (`arXiv:2401.13651`, lines 182–397).

## Formalization Notes

See `README.md#formalization-notes`. Every definition, theorem, and example statement in
`main.tex` holds as stated; in the proof illustration for `\label{ex:2.6}` (`main.tex` lines
391–396), the explicit map `v` assigning `1` only to `{4, 5, 6, 9}` has even parity `v(S) = 0 ≠ 1`
(`example26PaperV_not_isZ2State`), whereas also setting `v({10}) = 1` restores `v(S) = 1` while
agreeing with `s` on all 32 elements (`example26Z2State_extends_top`).
-/

public section

namespace Papers.arxiv_2401_13651

open PaperLib

namespace EnrichedQuantumLogic

section StateDefinition
variable {S : Type*} [Nonempty S]

/-- A **state** on an EQL `Δ` is a `[0, 1]`-valued map `s : Δ → ℝ` satisfying `s ⊤ = 1`, finite
additivity on disjoint sets, and `symmDiff`-subadditivity `s (Δ.symmDiff A B) ≤ s A + s B`. -/
def IsState (Δ : EnrichedQuantumLogic S) (s : Δ → ℝ) : Prop :=
  (∀ A : Δ, s A ∈ Set.Icc (0 : ℝ) 1) ∧
    s ⊤ = 1 ∧
    (∀ ⦃A B : Δ⦄ (hd : Disjoint (A : Set S) (B : Set S)),
      s ⟨(A : Set S) ∪ (B : Set S), Δ.union_mem_of_disjoint hd A.2 B.2⟩ = s A + s B) ∧
    ∀ A B : Δ, s (Δ.symmDiff A B) ≤ s A + s B

lemma isState_def (Δ : EnrichedQuantumLogic S) (s : Δ → ℝ) :
    Δ.IsState s =
      ((∀ A : Δ, s A ∈ Set.Icc (0 : ℝ) 1) ∧
        s ⊤ = 1 ∧
        (∀ ⦃A B : Δ⦄ (hd : Disjoint (A : Set S) (B : Set S)),
          s ⟨(A : Set S) ∪ (B : Set S), Δ.union_mem_of_disjoint hd A.2 B.2⟩ = s A + s B) ∧
        ∀ A B : Δ, s (Δ.symmDiff A B) ≤ s A + s B) := by
  dsimp only [IsState]

/-- The **state space** `S(Δ)` of an EQL `Δ`, viewed as a subset of `Δ → ℝ`. -/
def stateSpace (Δ : EnrichedQuantumLogic S) : Set (Δ → ℝ) := {s | Δ.IsState s}

lemma stateSpace_def (Δ : EnrichedQuantumLogic S) :
    Δ.stateSpace = {s | Δ.IsState s} := by
  dsimp only [stateSpace]

@[simp, grind =] theorem mem_stateSpace_iff {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} :
    s ∈ Δ.stateSpace ↔ Δ.IsState s := by
  dsimp only [stateSpace]; exact Iff.rfl

private lemma isOMPState_of_conditions {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ}
    (hnonneg : ∀ A : Δ, 0 ≤ s A) (htop : s ⊤ = 1)
    (hadd : ∀ ⦃A B : Δ⦄ (hd : Disjoint (A : Set S) (B : Set S)),
      s ⟨(A : Set S) ∪ (B : Set S), Δ.union_mem_of_disjoint hd A.2 B.2⟩ = s A + s B) :
    OrthomodularPoset.IsState s := by
  rw [OrthomodularPoset.isState_def]
  refine ⟨hnonneg, htop, fun A B hAB C hC ↦ ?_⟩
  have hCeq : C = OrthomodularPoset.orthJoin hAB :=
    OrthomodularPoset.eq_orthJoin_of_isLUB hAB hC
  have hd : Disjoint (A : Set S) B :=
    (orthogonal_iff_disjoint (A := A) (B := B)).mp hAB
  have hCval : C = ⟨(A : Set S) ∪ B, Δ.union_mem_of_disjoint hd A.2 B.2⟩ :=
    Subtype.ext (by rw [hCeq, coe_orthJoin hAB])
  rw [hCval]
  exact hadd hd

namespace IsState

/-- Every EQL state `s` on `Δ` is a state on the induced orthomodular poset `Δ`. -/
theorem toOMPState {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) :
    OrthomodularPoset.IsState s :=
  isOMPState_of_conditions (fun A ↦ (hs.1 A).1) hs.2.1 hs.2.2.1

/-- Every EQL state takes values in `[0, 1]`. -/
theorem mem_Icc {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) (A : Δ) :
    s A ∈ Set.Icc (0 : ℝ) 1 := hs.1 A

/-- Every EQL state is nonnegative. -/
theorem nonneg {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) (A : Δ) :
    0 ≤ s A := (hs.1 A).1

/-- Every EQL state is bounded above by `1`. -/
theorem le_one {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) (A : Δ) :
    s A ≤ 1 := (hs.1 A).2

/-- Every EQL state maps `⊤` to `1`. -/
theorem apply_top {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) :
    s ⊤ = 1 := hs.2.1

/-- Every EQL state is additive on disjoint unions. -/
theorem apply_disjoint_union {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s)
    {A B : Δ} (hd : Disjoint (A : Set S) B) :
    s ⟨(A : Set S) ∪ B, Δ.union_mem_of_disjoint hd A.2 B.2⟩ = s A + s B := hs.2.2.1 hd

/-- Every EQL state is subadditive under symmetric difference. -/
theorem symmDiff_le {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) (A B : Δ) :
    s (Δ.symmDiff A B) ≤ s A + s B := hs.2.2.2 A B

/-- Every EQL state maps `⊥` to `0`. -/
theorem apply_bot {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) :
    s ⊥ = 0 := hs.toOMPState.apply_bot

/-- Every EQL state satisfies `s Aᶜ = 1 - s A`. -/
theorem apply_compl {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) (A : Δ) :
    s Aᶜ = 1 - s A := hs.toOMPState.apply_compl A

/-- Every EQL state is monotone with respect to inclusion. -/
theorem mono {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s) {A B : Δ}
    (hAB : A ≤ B) : s A ≤ s B := hs.toOMPState.mono hAB

end IsState

/-- The **Dirac state** concentrated at `x : S`: `1` on sets containing `x`, `0` otherwise. -/
noncomputable def diracState (Δ : EnrichedQuantumLogic S) (x : S) : Δ → ℝ :=
  by classical exact fun A ↦ if x ∈ (A : Set S) then 1 else 0

@[simp, grind =] theorem diracState_apply (Δ : EnrichedQuantumLogic S) (x : S) (A : Δ) :
    Δ.diracState x A = by classical exact if x ∈ (A : Set S) then 1 else 0 := by
  dsimp only [diracState]

/-- Every Dirac state is a state on `Δ`. -/
theorem diracState_isState (Δ : EnrichedQuantumLogic S) (x : S) : Δ.IsState (Δ.diracState x) := by
  classical
  refine ⟨fun A ↦ ?_, ?_, fun A B hd ↦ ?_, fun A B ↦ ?_⟩
  · by_cases hx : x ∈ (A : Set S) <;> simp [hx]
  · simp
  · by_cases hxA : x ∈ (A : Set S) <;> by_cases hxB : x ∈ (B : Set S)
    · exact False.elim ((Set.disjoint_left.mp hd hxA) hxB)
    · simp [hxA, hxB]
    · simp [hxA, hxB]
    · simp [hxA, hxB]
  · by_cases hxA : x ∈ (A : Set S) <;> by_cases hxB : x ∈ (B : Set S) <;>
      simp [hxA, hxB, Set.mem_symmDiff]

/-- Every Dirac state belongs to `Δ.stateSpace`. -/
theorem diracState_mem_stateSpace (Δ : EnrichedQuantumLogic S) (x : S) :
    Δ.diracState x ∈ Δ.stateSpace := Δ.diracState_isState x

end StateDefinition

section Theorem2_3
variable {S : Type*} [Nonempty S]

private lemma symmDiff_compl_right (Δ : EnrichedQuantumLogic S) (A B : Δ) :
    Δ.symmDiff A Bᶜ = (Δ.symmDiff A B)ᶜ := by
  apply Subtype.ext
  ext x
  simp only [coe_symmDiff, coe_compl, Set.mem_symmDiff, Set.mem_compl_iff]
  tauto

private lemma symmDiff_symmDiff_cancel_left (Δ : EnrichedQuantumLogic S) (A B : Δ) :
    Δ.symmDiff A (Δ.symmDiff A B) = B := by
  apply Subtype.ext
  ext x
  simp only [coe_symmDiff, Set.mem_symmDiff]
  tauto

private lemma sub_le_symmDiff {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s)
    (A B : Δ) : s B - s A ≤ s (Δ.symmDiff A B) := by
  have h1 : s (Δ.symmDiff A Bᶜ) ≤ s A + s Bᶜ := hs.symmDiff_le A Bᶜ
  rw [symmDiff_compl_right, hs.apply_compl, hs.apply_compl] at h1
  linarith

/-- For every state `s` on `Δ` and `A, B : Δ`, `|s A - s B| ≤ s (Δ.symmDiff A B)`. -/
theorem IsState.abs_sub_le_symmDiff {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} (hs : Δ.IsState s)
    (A B : Δ) : |s A - s B| ≤ s (Δ.symmDiff A B) := by
  refine abs_sub_le_iff.mpr ⟨?_, sub_le_symmDiff hs A B⟩
  have hba : Δ.symmDiff B A = Δ.symmDiff A B :=
    Subtype.ext (by rw [coe_symmDiff, coe_symmDiff, _root_.symmDiff_comm])
  simpa only [hba] using sub_le_symmDiff hs B A

/-- If `s B = 0` for a state `s` on `Δ`, then `s A = s (Δ.symmDiff A B)` for every `A : Δ`. -/
theorem IsState.apply_eq_apply_symmDiff_of_eq_zero {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ}
    (hs : Δ.IsState s) {B : Δ} (hB : s B = 0) (A : Δ) : s A = s (Δ.symmDiff A B) := by
  have h := hs.abs_sub_le_symmDiff A (Δ.symmDiff A B)
  rw [symmDiff_symmDiff_cancel_left, hB] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- The state space `Δ.stateSpace` is a convex subset of `Δ → ℝ`. -/
theorem convex_stateSpace (Δ : EnrichedQuantumLogic S) : Convex ℝ Δ.stateSpace := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  have hOMP : OrthomodularPoset.IsState (a • s₁ + b • s₂) :=
    OrthomodularPoset.mem_stateSpace_iff.mp
      (OrthomodularPoset.convex_stateSpace Δ
        (OrthomodularPoset.mem_stateSpace_iff.mpr hs₁.toOMPState)
        (OrthomodularPoset.mem_stateSpace_iff.mpr hs₂.toOMPState) ha hb hab)
  refine ⟨fun A ↦ hOMP.mem_Icc A, hOMP.apply_top, fun A B hd ↦ ?_, fun A B ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs₁.apply_disjoint_union hd,
      hs₂.apply_disjoint_union hd]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hs₁.symmDiff_le A B, hs₂.symmDiff_le A B]

/-- The state space `Δ.stateSpace` is a closed subset of `Δ → ℝ`. -/
theorem isClosed_stateSpace (Δ : EnrichedQuantumLogic S) : IsClosed Δ.stateSpace := by
  have hset : Δ.stateSpace =
      OrthomodularPoset.stateSpace Δ ∩
        ⋂ A : Δ, ⋂ B : Δ, {s : Δ → ℝ | s (Δ.symmDiff A B) ≤ s A + s B} := by
    ext s
    simp only [mem_stateSpace_iff, Set.mem_inter_iff, OrthomodularPoset.mem_stateSpace_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hs; exact ⟨hs.toOMPState, fun A B ↦ hs.symmDiff_le A B⟩
    · rintro ⟨hOMP, hsd⟩
      refine ⟨fun A ↦ hOMP.mem_Icc A, hOMP.apply_top, fun A B hd ↦ ?_, hsd⟩
      have hAB : Orthoposet.Orthogonal A B :=
        (orthogonal_iff_disjoint (A := A) (B := B)).mpr hd
      have hC := OrthomodularPoset.isLUB_orthJoin hAB
      have hjoin : (⟨(A : Set S) ∪ B, Δ.union_mem_of_disjoint hd A.2 B.2⟩ : Δ) =
          OrthomodularPoset.orthJoin hAB := Subtype.ext (coe_orthJoin hAB).symm
      rw [hjoin]
      exact hOMP.apply_isLUB hAB hC
  rw [hset]
  exact (OrthomodularPoset.isClosed_stateSpace Δ).inter
    (isClosed_iInter fun A ↦ isClosed_iInter fun B ↦
      isClosed_le (continuous_apply _) ((continuous_apply A).add (continuous_apply B)))

/-- The state space `Δ.stateSpace` is a compact subset of `Δ → ℝ`. -/
theorem isCompact_stateSpace (Δ : EnrichedQuantumLogic S) : IsCompact Δ.stateSpace :=
  (OrthomodularPoset.isCompact_stateSpace Δ).of_isClosed_subset
    Δ.isClosed_stateSpace fun _ hs ↦ OrthomodularPoset.mem_stateSpace_iff.mpr hs.toOMPState

private def boolMinterm {Δ : EnrichedQuantumLogic S} (G : Finset Δ) (ε : ↥G → Bool) : Set S :=
  ⋂ X : ↥G, if ε X then (X.1 : Set S) else (X.1 : Set S)ᶜ

private lemma boolMinterm_mem {Δ : EnrichedQuantumLogic S} (hB : Δ.IsBoolean) (G : Finset Δ)
    (ε : ↥G → Bool) : boolMinterm G ε ∈ Δ := by
  have hinter : ∀ T : Finset ↥G,
      (⋂ X ∈ T, if ε X then (X.1 : Set S) else (X.1 : Set S)ᶜ) ∈ Δ := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => simpa using Δ.univ_mem
    | insert X T hXT ih =>
      rw [Finset.set_biInter_insert]
      refine (Δ.isBoolean_iff_inter_mem.mp hB) ?_ ih
      cases ε X
      · simp [Δ.compl_mem X.1.2]
      · simp [X.1.2]
  simpa [boolMinterm] using hinter Finset.univ

private lemma boolMinterm_pairwise_disjoint {Δ : EnrichedQuantumLogic S} (G : Finset Δ) :
    Pairwise fun ε₁ ε₂ : ↥G → Bool ↦ Disjoint (boolMinterm G ε₁) (boolMinterm G ε₂) := by
  intro ε₁ ε₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hdiff : ∃ X : ↥G, ε₁ X ≠ ε₂ X := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨X, hX⟩ := hdiff
  have hx₁X := Set.mem_iInter.mp hx₁ X
  have hx₂X := Set.mem_iInter.mp hx₂ X
  cases h₁ : ε₁ X <;> cases h₂ : ε₂ X <;> simp_all

private lemma boolMinterm_isLUB_univ {Δ : EnrichedQuantumLogic S} (hB : Δ.IsBoolean)
    (G : Finset Δ) :
    IsLUB ((fun ε ↦ (⟨boolMinterm G ε, boolMinterm_mem hB G ε⟩ : Δ)) '' Set.univ) ⊤ := by
  refine ⟨fun _ _ ↦ le_top, fun u hu x _ ↦ ?_⟩
  let ε₀ : ↥G → Bool := fun X ↦ by classical exact decide (x ∈ (X.1 : Set S))
  have hx0 : x ∈ boolMinterm G ε₀ := Set.mem_iInter.mpr fun X ↦ by
    classical
    by_cases h : x ∈ (X.1 : Set S) <;> simp [ε₀, h]
  exact hu (Set.mem_image_of_mem _ (Set.mem_univ ε₀)) hx0

private lemma boolMinterm_isLUB_mem {Δ : EnrichedQuantumLogic S} (hB : Δ.IsBoolean)
    (G : Finset Δ) (X₀ : ↥G) :
    IsLUB ((fun ε ↦ (⟨boolMinterm G ε, boolMinterm_mem hB G ε⟩ : Δ)) ''
      ((Finset.univ.filter fun ε : ↥G → Bool ↦ ε X₀ = true) : Set (↥G → Bool))) X₀.1 := by
  classical
  refine ⟨?_, fun u hu x hx ↦ ?_⟩
  · rintro _ ⟨ε, hε, rfl⟩
    have hεX : ε X₀ = true := (Finset.mem_filter.mp hε).2
    intro y hy
    simpa [hεX] using Set.mem_iInter.mp hy X₀
  · let ε₀ : ↥G → Bool := fun X ↦ decide (x ∈ (X.1 : Set S))
    have hε₀ : ε₀ ∈ Finset.univ.filter fun ε : ↥G → Bool ↦ ε X₀ = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ε₀, hx]⟩
    have hx0 : x ∈ boolMinterm G ε₀ := Set.mem_iInter.mpr fun X ↦ by
      by_cases h : x ∈ (X.1 : Set S) <;> simp [ε₀, h]
    exact hu (Set.mem_image_of_mem _ hε₀) hx0

/-- Every state `s` on a Boolean sub-EQL `Δ ≤ Δ'` extends to a state `t` on `Δ'`. -/
theorem exists_state_extension_of_isBoolean {Δ Δ' : EnrichedQuantumLogic S} (hle : Δ ≤ Δ')
    (hB : Δ.IsBoolean) {s : Δ → ℝ} (hs : Δ.IsState s) :
    ∃ t : Δ' → ℝ, Δ'.IsState t ∧ ∀ (A : Set S) (hA : A ∈ Δ), t ⟨A, hle hA⟩ = s ⟨A, hA⟩ := by
  classical
  let K : Δ → Set (Δ' → ℝ) := fun A ↦ {t : Δ' → ℝ | t ⟨A.1, hle A.2⟩ = s A}
  have hK_closed : ∀ A : Δ, IsClosed (K A) := fun A ↦
    isClosed_eq (continuous_apply (⟨A.1, hle A.2⟩ : Δ')) continuous_const
  suffices hfin : ∀ G : Finset Δ,
      (Δ'.stateSpace ∩ ⋂ A ∈ G, K A).Nonempty by
    obtain ⟨t, htΔ, htK⟩ := Δ'.isCompact_stateSpace.inter_iInter_nonempty K hK_closed hfin
    refine ⟨t, htΔ, fun A hA ↦ ?_⟩
    exact Set.mem_iInter.mp htK ⟨A, hA⟩
  intro G
  let f : (↥G → Bool) → Δ := fun ε ↦ ⟨boolMinterm G ε, boolMinterm_mem hB G ε⟩
  have horth : ∀ t : Finset (↥G → Bool),
      (t : Set (↥G → Bool)).Pairwise fun ε₁ ε₂ ↦ Orthoposet.Orthogonal (f ε₁) (f ε₂) :=
    fun t ε₁ _ ε₂ _ hne ↦
      (orthogonal_iff_disjoint (A := f ε₁) (B := f ε₂)).mpr (boolMinterm_pairwise_disjoint G hne)
  have hsum_univ : ∑ ε : ↥G → Bool, s (f ε) = 1 := by
    rw [← hs.toOMPState.finset_orth_lub_sum Finset.univ f (horth Finset.univ)
      (by simpa using boolMinterm_isLUB_univ hB G), hs.apply_top]
  let T : Finset (↥G → Bool) := Finset.univ.filter fun ε ↦ (boolMinterm G ε).Nonempty
  have hzero : ∀ ε ∉ T, s (f ε) = 0 := fun ε hε ↦ by
    have hnot : ¬ (boolMinterm G ε).Nonempty := fun h ↦
      hε (Finset.mem_filter.mpr ⟨Finset.mem_univ ε, h⟩)
    have hfbot : f ε = ⊥ := Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hnot)
    rw [hfbot, hs.apply_bot]
  have hsum_T : ∑ ε ∈ T, s (f ε) = 1 := by
    rw [← hsum_univ]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun ε _ hε ↦ hzero ε hε
  let a : (↥G → Bool) → S := fun ε ↦
    if h : (boolMinterm G ε).Nonempty then Classical.choose h else Classical.arbitrary S
  have ha_mem : ∀ ε ∈ T, a ε ∈ boolMinterm G ε := fun ε hε ↦ by
    have hne : (boolMinterm G ε).Nonempty := (Finset.mem_filter.mp hε).2
    simpa [a, hne] using Classical.choose_spec hne
  let t : Δ' → ℝ := ∑ ε ∈ T, s (f ε) • Δ'.diracState (a ε)
  refine ⟨t, Δ'.convex_stateSpace.sum_mem (fun ε _ ↦ hs.nonneg (f ε)) hsum_T
    (fun ε _ ↦ Δ'.diracState_mem_stateSpace (a ε)), ?_⟩
  rw [Set.mem_iInter₂]
  intro A hAG
  let X₀ : ↥G := ⟨A, hAG⟩
  let F_X : Finset (↥G → Bool) := Finset.univ.filter fun ε ↦ ε X₀ = true
  have hsA : s A = ∑ ε ∈ F_X, s (f ε) :=
    hs.toOMPState.finset_orth_lub_sum F_X f (horth F_X) (boolMinterm_isLUB_mem hB G X₀)
  change (∑ ε ∈ T, s (f ε) • Δ'.diracState (a ε)) ⟨A.1, hle A.2⟩ = s A
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diracState_apply]
  have hterm : ∀ ε ∈ T,
      s (f ε) * (if a ε ∈ (A : Set S) then (1 : ℝ) else 0) =
        if ε ∈ F_X then s (f ε) else 0 := by
    intro ε hε
    have ha_min := Set.mem_iInter.mp (ha_mem ε hε) X₀
    by_cases hεX : ε X₀ = true
    · have haA : a ε ∈ (A : Set S) := by simpa [hεX, X₀] using ha_min
      have hmem : ε ∈ F_X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hεX⟩
      simp [haA, hmem]
    · have haA : a ε ∉ (A : Set S) := by
        have hfalse : ε X₀ = false := Bool.eq_false_iff.mpr hεX
        simpa [hfalse, X₀] using ha_min
      have hmem : ε ∉ F_X := fun h ↦ hεX (Finset.mem_filter.mp h).2
      simp [haA, hmem]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, hsA]
  exact Finset.sum_subset (Finset.inter_subset_right (s₁ := T) (s₂ := F_X)) fun ε hεF hnot ↦
    hzero ε fun hεT ↦ hnot (Finset.mem_inter.mpr ⟨hεT, hεF⟩)

/-- A **subadditive state** on `Δ` is a normalized `[0, 1]`-valued map additive on disjoint sets
such that any `A, B : Δ` admit an upper bound `C : Δ` with `A ∪ B ⊆ C` and `s C ≤ s A + s B`. -/
def IsSubadditiveState (Δ : EnrichedQuantumLogic S) (s : Δ → ℝ) : Prop :=
  (∀ A : Δ, s A ∈ Set.Icc (0 : ℝ) 1) ∧
    s ⊤ = 1 ∧
    (∀ ⦃A B : Δ⦄ (hd : Disjoint (A : Set S) (B : Set S)),
      s ⟨(A : Set S) ∪ (B : Set S), Δ.union_mem_of_disjoint hd A.2 B.2⟩ = s A + s B) ∧
    ∀ A B : Δ, ∃ C : Δ, (A : Set S) ∪ (B : Set S) ⊆ (C : Set S) ∧ s C ≤ s A + s B

lemma isSubadditiveState_def (Δ : EnrichedQuantumLogic S) (s : Δ → ℝ) :
    Δ.IsSubadditiveState s =
      ((∀ A : Δ, s A ∈ Set.Icc (0 : ℝ) 1) ∧
        s ⊤ = 1 ∧
        (∀ ⦃A B : Δ⦄ (hd : Disjoint (A : Set S) (B : Set S)),
          s ⟨(A : Set S) ∪ (B : Set S), Δ.union_mem_of_disjoint hd A.2 B.2⟩ = s A + s B) ∧
        ∀ A B : Δ, ∃ C : Δ, (A : Set S) ∪ (B : Set S) ⊆ (C : Set S) ∧ s C ≤ s A + s B) := by
  dsimp only [IsSubadditiveState]

/-- Every subadditive state on `Δ` is a state on `Δ`. -/
theorem IsSubadditiveState.isState {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ}
    (hs : Δ.IsSubadditiveState s) : Δ.IsState s := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, fun A B ↦ ?_⟩
  obtain ⟨C, hABC, hC⟩ := hs.2.2.2 A B
  have hOMP := isOMPState_of_conditions (fun X ↦ (hs.1 X).1) hs.2.1 hs.2.2.1
  have hsdC : Δ.symmDiff A B ≤ C := fun _ h ↦ hABC <| by
    rw [coe_symmDiff, Set.mem_symmDiff] at h
    exact h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  exact (hOMP.mono hsdC).trans hC

/-- On a countable (finite or countably infinite) base set `S`, every non-Boolean EQL admits a
state that is not a subadditive state. -/
theorem exists_state_not_isSubadditiveState [Countable S]
    {Δ : EnrichedQuantumLogic S} (hNB : ¬ Δ.IsBoolean) :
    ∃ s : Δ → ℝ, Δ.IsState s ∧ ¬ Δ.IsSubadditiveState s := by
  classical
  have hnot_union : ∃ A ∈ Δ, ∃ B ∈ Δ, A ∪ B ∉ Δ := by
    by_contra h
    push Not at h
    exact hNB ((Δ.isBoolean_iff).mpr fun A B hA hB ↦ h A hA B hB)
  obtain ⟨A, hA, B, hB, hAB⟩ := hnot_union
  let U : Set S := (A ∪ B)ᶜ
  have hUne : Nonempty U := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hUempty : U = ∅ := Set.eq_empty_of_isEmpty U
    have huniv : A ∪ B = Set.univ := by
      simpa [U] using congrArg compl hUempty
    exact hAB (huniv ▸ Δ.univ_mem)
  obtain ⟨g, hg⟩ := exists_surjective_nat U
  let w : ℕ → ℝ := fun n ↦ (1 : ℝ) / 2 / 2 ^ n
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by positivity
  have hw_sum : Summable w := summable_geometric_two' 1
  let s : Δ → ℝ := fun X ↦ ∑' n : ℕ, if (g n : S) ∈ (X : Set S) then w n else 0
  have hs_summ : ∀ X : Δ, Summable fun n : ℕ ↦ if (g n : S) ∈ (X : Set S) then w n else 0 :=
    fun X ↦ Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact hw_nonneg n; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact hw_nonneg n]) hw_sum
  have hs_state : Δ.IsState s := by
    refine ⟨fun X ↦ ⟨tsum_nonneg fun n ↦ by split_ifs <;> [exact hw_nonneg n; exact le_rfl], ?_⟩,
      ?_, fun X Y hd ↦ ?_, fun X Y ↦ ?_⟩
    · calc s X ≤ ∑' n : ℕ, w n := (hs_summ X).tsum_le_tsum
            (fun n ↦ by split_ifs <;> [exact le_rfl; exact hw_nonneg n]) hw_sum
        _ = 1 := tsum_geometric_two' 1
    · simpa [s, w] using tsum_geometric_two' 1
    · have hpt : ∀ n : ℕ,
          (if (g n : S) ∈ (X : Set S) ∪ Y then w n else 0) =
            (if (g n : S) ∈ (X : Set S) then w n else 0) +
              (if (g n : S) ∈ (Y : Set S) then w n else 0) := fun n ↦ by
        by_cases hx : (g n : S) ∈ (X : Set S) <;> by_cases hy : (g n : S) ∈ (Y : Set S)
        · exact False.elim ((Set.disjoint_left.mp hd hx) hy)
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
      refine (tsum_congr fun n ↦ ?_).trans ((hs_summ X).tsum_add (hs_summ Y))
      convert hpt n
    · have hpt : ∀ n : ℕ,
          (if (g n : S) ∈ _root_.symmDiff (X : Set S) Y then w n else 0) ≤
            (if (g n : S) ∈ (X : Set S) then w n else 0) +
              (if (g n : S) ∈ (Y : Set S) then w n else 0) := fun n ↦ by
        by_cases hx : (g n : S) ∈ (X : Set S) <;> by_cases hy : (g n : S) ∈ (Y : Set S) <;>
          simp [hx, hy, Set.mem_symmDiff, hw_nonneg n]
      calc s (Δ.symmDiff X Y) ≤
            ∑' n : ℕ, ((if (g n : S) ∈ (X : Set S) then w n else 0) +
              (if (g n : S) ∈ (Y : Set S) then w n else 0)) :=
          (hs_summ (Δ.symmDiff X Y)).tsum_le_tsum (fun n ↦ by rw [coe_symmDiff]; exact hpt n)
            ((hs_summ X).add (hs_summ Y))
        _ = s X + s Y := (hs_summ X).tsum_add (hs_summ Y)
  refine ⟨s, hs_state, fun hsub ↦ ?_⟩
  obtain ⟨C, hABC, hC⟩ := hsub.2.2.2 ⟨A, hA⟩ ⟨B, hB⟩
  have hgnU : ∀ n : ℕ, (g n : S) ∉ A ∧ (g n : S) ∉ B := fun n ↦
    not_or.mp (by simpa [U] using (g n).2)
  have hsA : s ⟨A, hA⟩ = 0 := by simp [s, fun n ↦ (hgnU n).1]
  have hsB : s ⟨B, hB⟩ = 0 := by simp [s, fun n ↦ (hgnU n).2]
  have hne : (C : Set S) ≠ A ∪ B := fun h ↦ hAB (h ▸ C.2)
  have hmemU : ∃ x ∈ (C : Set S), x ∈ U := by
    by_contra h
    push Not at h
    apply hne
    refine subset_antisymm (fun x hxC ↦ by_contra fun hxAB ↦ h x hxC hxAB) hABC
  obtain ⟨x, hxC, hxU⟩ := hmemU
  obtain ⟨n₀, hn₀⟩ := hg ⟨x, hxU⟩
  have hgn₀C : (g n₀ : S) ∈ (C : Set S) := (congrArg Subtype.val hn₀).symm ▸ hxC
  have hpos : 0 < w n₀ := by positivity
  have hle : w n₀ ≤ s C := by
    have h1 := (hs_summ C).le_tsum n₀ fun k _ ↦ by
      split_ifs <;> [exact hw_nonneg k; exact le_rfl]
    simpa [s, hgn₀C] using h1
  linarith

end Theorem2_3

section Z2StatesTheorem2_5
variable {S : Type*} [Nonempty S]

/-- A **`ZMod 2`-state** on an EQL `Δ` is a map `s : Δ → ZMod 2` satisfying `s ⊤ = 1` and
`s (Δ.symmDiff A B) = s A + s B`. -/
def IsZ2State (Δ : EnrichedQuantumLogic S) (s : Δ → ZMod 2) : Prop :=
  s ⊤ = 1 ∧ ∀ A B : Δ, s (Δ.symmDiff A B) = s A + s B

lemma isZ2State_def (Δ : EnrichedQuantumLogic S) (s : Δ → ZMod 2) :
    Δ.IsZ2State s = (s ⊤ = 1 ∧ ∀ A B : Δ, s (Δ.symmDiff A B) = s A + s B) := by
  dsimp only [IsZ2State]

/-- A real state `s : Δ → ℝ` is **two-valued** if `s A ∈ {0, 1}` for all `A : Δ`. -/
def IsTwoValuedState (Δ : EnrichedQuantumLogic S) (s : Δ → ℝ) : Prop :=
  Δ.IsState s ∧ ∀ A : Δ, s A = 0 ∨ s A = 1

lemma isTwoValuedState_def (Δ : EnrichedQuantumLogic S) (s : Δ → ℝ) :
    Δ.IsTwoValuedState s = (Δ.IsState s ∧ ∀ A : Δ, s A = 0 ∨ s A = 1) := by
  dsimp only [IsTwoValuedState]

private noncomputable def z2Char {S : Type*} (A : Set S) : S → ZMod 2 :=
  by classical exact fun x ↦ if x ∈ A then 1 else 0

private lemma z2Char_empty {S : Type*} : z2Char (∅ : Set S) = 0 := by
  ext x; simp [z2Char]

private lemma z2Char_symmDiff {S : Type*} (A B : Set S) :
    z2Char (_root_.symmDiff A B) = z2Char A + z2Char B := by
  classical
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp [z2Char, hxA, hxB, Set.mem_symmDiff, h11]

private lemma z2Char_injective {S : Type*} : Function.Injective (z2Char (S := S)) := by
  classical
  intro A B h
  ext x
  have hx := congrFun h x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp_all [z2Char]

/-- Every `ZMod 2`-state `s` on a sub-EQL `Δ' ≤ Δ` extends to a `ZMod 2`-state `t` on `Δ`. -/
theorem exists_z2State_extension {Δ' Δ : EnrichedQuantumLogic S} (hle : Δ' ≤ Δ)
    {s : Δ' → ZMod 2} (hs : Δ'.IsZ2State s) :
    ∃ t : Δ → ZMod 2, Δ.IsZ2State t ∧ ∀ (A : Set S) (hA : A ∈ Δ'), t ⟨A, hle hA⟩ = s ⟨A, hA⟩ := by
  classical
  have hz2_01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> [left; right] <;> rfl
  let V : Submodule (ZMod 2) (S → ZMod 2) :=
    { carrier := z2Char '' (Δ' : Set (Set S))
      zero_mem' := ⟨∅, Δ'.empty_mem, z2Char_empty⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨_root_.symmDiff A B, Δ'.symmDiff_mem hA hB, z2Char_symmDiff A B⟩
      smul_mem' := fun c v hv ↦ by
        rcases hz2_01 c with rfl | rfl
        · simpa only [zero_smul] using ⟨∅, Δ'.empty_mem, z2Char_empty⟩
        · simpa only [one_smul] using hv }
  let valV : V → ZMod 2 := fun v ↦
    s ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
  have hvalV : ∀ (A : Set S) (hA : A ∈ Δ'), valV ⟨z2Char A, ⟨A, hA, rfl⟩⟩ = s ⟨A, hA⟩ := by
    intro A hA
    have hv : z2Char A ∈ V := ⟨A, hA, rfl⟩
    have hch : z2Char (Classical.choose hv) = z2Char A := (Classical.choose_spec hv).2
    exact congrArg s (Subtype.ext (z2Char_injective hch))
  let f' : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := valV
      map_add' := by
        rintro ⟨_, A, hA, rfl⟩ ⟨_, B, hB, rfl⟩
        have hsum : (⟨z2Char A, ⟨A, hA, rfl⟩⟩ : V) + ⟨z2Char B, ⟨B, hB, rfl⟩⟩ =
            ⟨z2Char (_root_.symmDiff A B), ⟨_root_.symmDiff A B, Δ'.symmDiff_mem hA hB, rfl⟩⟩ :=
          Subtype.ext (z2Char_symmDiff A B).symm
        have hsd_eq : (⟨_root_.symmDiff A B, Δ'.symmDiff_mem hA hB⟩ : Δ') =
            Δ'.symmDiff ⟨A, hA⟩ ⟨B, hB⟩ := Subtype.ext (coe_symmDiff Δ' ⟨A, hA⟩ ⟨B, hB⟩).symm
        rw [hsum, hvalV (_root_.symmDiff A B) (Δ'.symmDiff_mem hA hB), hvalV A hA, hvalV B hB,
          hsd_eq]
        exact hs.2 ⟨A, hA⟩ ⟨B, hB⟩
      map_smul' := fun c u ↦ by
        rcases u with ⟨_, A, hA, rfl⟩
        rcases hz2_01 c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          have h0 : (0 : V) = ⟨z2Char ∅, ⟨∅, Δ'.empty_mem, rfl⟩⟩ := Subtype.ext z2Char_empty.symm
          rw [h0, hvalV ∅ Δ'.empty_mem]
          have hbot : (⊥ : Δ') = Δ'.symmDiff ⊤ ⊤ :=
            Subtype.ext (by rw [coe_bot, coe_symmDiff, coe_top, symmDiff_self]; rfl)
          have hbot_val := hs.2 ⊤ ⊤
          rw [← hbot, hs.1] at hbot_val
          rw [show (⟨∅, Δ'.empty_mem⟩ : Δ') = ⊥ from rfl, hbot_val]
          decide
        · simp }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f'
  let t : Δ → ZMod 2 := fun A ↦ g (z2Char A.1)
  refine ⟨t, ⟨?_, fun A B ↦ ?_⟩, fun A hA ↦ ?_⟩
  · change g (z2Char Set.univ) = 1
    have h1 := LinearMap.congr_fun hg ⟨z2Char Set.univ, ⟨Set.univ, Δ'.univ_mem, rfl⟩⟩
    change g (z2Char Set.univ) = valV ⟨z2Char Set.univ, ⟨Set.univ, Δ'.univ_mem, rfl⟩⟩ at h1
    rw [h1, hvalV Set.univ Δ'.univ_mem, show (⟨Set.univ, Δ'.univ_mem⟩ : Δ') = ⊤ from rfl, hs.1]
  · change g (z2Char ((Δ.symmDiff A B : Δ) : Set S)) = g (z2Char A.1) + g (z2Char B.1)
    rw [coe_symmDiff, z2Char_symmDiff, map_add]
  · change g (z2Char A) = s ⟨A, hA⟩
    have h1 := LinearMap.congr_fun hg ⟨z2Char A, ⟨A, hA, rfl⟩⟩
    change g (z2Char A) = valV ⟨z2Char A, ⟨A, hA, rfl⟩⟩ at h1
    rw [h1, hvalV A hA]

end Z2StatesTheorem2_5

section Example2_6

/-- First 4-element generator `{1, 2, 3, 4}` (1-indexed `{2, 3, 4, 5}`) on `Fin 10`. -/
def example26A : Set (Fin 10) := {x | x ∈ ({1, 2, 3, 4} : Finset (Fin 10))}
/-- Second 4-element generator `{3, 5, 7, 8}` (1-indexed `{4, 6, 8, 9}`) on `Fin 10`. -/
def example26B : Set (Fin 10) := {x | x ∈ ({3, 5, 7, 8} : Finset (Fin 10))}
/-- Third 4-element generator `{0, 1, 3, 7}` (1-indexed `{1, 2, 4, 8}`) on `Fin 10`. -/
def example26C : Set (Fin 10) := {x | x ∈ ({0, 1, 3, 7} : Finset (Fin 10))}
/-- Fourth 4-element generator `{3, 4, 5, 6}` (1-indexed `{4, 5, 6, 7}`) on `Fin 10`. -/
def example26D : Set (Fin 10) := {x | x ∈ ({3, 4, 5, 6} : Finset (Fin 10))}

private def example26GenFun (c : Fin 5 → Bool) (x : Fin 10) : Bool :=
  xor (if c 0 then decide (x ∈ ({1, 2, 3, 4} : Finset (Fin 10))) else false)
    (xor (if c 1 then decide (x ∈ ({3, 5, 7, 8} : Finset (Fin 10))) else false)
      (xor (if c 2 then decide (x ∈ ({0, 1, 3, 7} : Finset (Fin 10))) else false)
        (xor (if c 3 then decide (x ∈ ({3, 4, 5, 6} : Finset (Fin 10))) else false)
          (c 4))))

private def example26Gen (c : Fin 5 → Bool) : Set (Fin 10) :=
  {x | example26GenFun c x = true}

private lemma bool_if_xor (b₁ b₂ p : Bool) :
    (if xor b₁ b₂ then p else false) = xor (if b₁ then p else false) (if b₂ then p else false) := by
  cases b₁ <;> cases b₂ <;> cases p <;> rfl

private lemma example26Gen_xor (c₁ c₂ : Fin 5 → Bool) :
    example26Gen (fun i ↦ xor (c₁ i) (c₂ i)) =
      _root_.symmDiff (example26Gen c₁) (example26Gen c₂) := by
  ext x
  simp only [example26Gen, example26GenFun, Set.mem_ofPred_eq, Set.mem_symmDiff, bool_if_xor]
  have hmem : ∀ a b : Bool, (a ^^ b) = true ↔ (a = true ∧ ¬b = true) ∨ (b = true ∧ ¬a = true) := by
    intro a b; cases a <;> cases b <;> decide
  rw [← hmem]
  have hxor4 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Bool,
      ((a₁ ^^ a₂) ^^ ((b₁ ^^ b₂) ^^ ((c₁ ^^ c₂) ^^ (d₁ ^^ d₂)))) =
        ((a₁ ^^ (b₁ ^^ (c₁ ^^ d₁))) ^^ (a₂ ^^ (b₂ ^^ (c₂ ^^ d₂)))) := by decide
  have hxor2 : ∀ x₁ x₂ y₁ y₂ : Bool,
      ((x₁ ^^ x₂) ^^ (y₁ ^^ y₂)) = ((x₁ ^^ y₁) ^^ (x₂ ^^ y₂)) := by decide
  have hxor : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : Bool,
      ((a₁ ^^ a₂) ^^ ((b₁ ^^ b₂) ^^ ((c₁ ^^ c₂) ^^ ((d₁ ^^ d₂) ^^ (e₁ ^^ e₂))))) =
        ((a₁ ^^ (b₁ ^^ (c₁ ^^ (d₁ ^^ e₁)))) ^^ (a₂ ^^ (b₂ ^^ (c₂ ^^ (d₂ ^^ e₂))))) :=
    fun a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ ↦
      (by rw [hxor2 d₁ d₂ e₁ e₂]; exact hxor4 a₁ a₂ b₁ b₂ c₁ c₂ (d₁ ^^ e₁) (d₂ ^^ e₂))
  rw [hxor]

private lemma example26Gen_univ :
    example26Gen (fun i : Fin 5 ↦ decide (i = 4)) = Set.univ := by
  ext x; simp [example26Gen, example26GenFun]

private lemma example26Gen_injective : Function.Injective example26Gen := by
  intro c₁ c₂ h
  have hmem : ∀ x : Fin 10, example26GenFun c₁ x = example26GenFun c₂ x := fun x ↦ by
    have hx := Set.ext_iff.mp h x
    simp only [example26Gen, Set.mem_ofPred_eq] at hx
    cases h1 : example26GenFun c₁ x <;> cases h2 : example26GenFun c₂ x <;> simp_all
  have hc4 : c₁ 4 = c₂ 4 := by
    have h9 := hmem 9
    simpa [example26GenFun] using h9
  have hpair : ∀ a b e : Bool, (a ^^ e) = (b ^^ e) → a = b := by
    intro a b e h; cases a <;> cases b <;> cases e <;> simp_all
  have hc0 : c₁ 0 = c₂ 0 := hpair (c₁ 0) (c₂ 0) (c₂ 4) (by
    have h2 := hmem 2; simpa [example26GenFun, hc4] using h2)
  have hc1 : c₁ 1 = c₂ 1 := hpair (c₁ 1) (c₂ 1) (c₂ 4) (by
    have h8 := hmem 8; simpa [example26GenFun, hc4] using h8)
  have hc2 : c₁ 2 = c₂ 2 := hpair (c₁ 2) (c₂ 2) (c₂ 4) (by
    have h0 := hmem 0; simpa [example26GenFun, hc4] using h0)
  have hc3 : c₁ 3 = c₂ 3 := hpair (c₁ 3) (c₂ 3) (c₂ 4) (by
    have h6 := hmem 6; simpa [example26GenFun, hc4] using h6)
  ext i; fin_cases i <;> assumption

/-- The 32-element sub-EQL of `Set (Fin 10)` generated by `example26A`, `example26B`, `example26C`,
and `example26D`. -/
def example26EQL : EnrichedQuantumLogic (Fin 10) :=
  EnrichedQuantumLogic.closure {example26A, example26B, example26C, example26D}

private lemma mem_example26EQL_iff {X : Set (Fin 10)} :
    X ∈ example26EQL ↔ ∃ c : Fin 5 → Bool, example26Gen c = X := by
  let Δ₀ : EnrichedQuantumLogic (Fin 10) :=
    { carrier := Set.range example26Gen
      univ_mem' := ⟨_, example26Gen_univ⟩
      symmDiff_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨fun i ↦ xor (c₁ i) (c₂ i), example26Gen_xor c₁ c₂⟩ }
  have hΔ₀ : example26EQL = Δ₀ := by
    refine le_antisymm ?_ ?_
    · refine closure_le.mpr ?_
      rintro X (rfl | rfl | rfl | rfl)
      · exact ⟨![true, false, false, false, false], by
          ext x; simp [example26Gen, example26GenFun, example26A]⟩
      · exact ⟨![false, true, false, false, false], by
          ext x; simp [example26Gen, example26GenFun, example26B]⟩
      · exact ⟨![false, false, true, false, false], by
          ext x; simp [example26Gen, example26GenFun, example26C]⟩
      · exact ⟨![false, false, false, true, false], by
          ext x; simp [example26Gen, example26GenFun, example26D]⟩
    · rintro _ ⟨c, rfl⟩
      have hgen_mem : ∀ c : Fin 5 → Bool, example26Gen c ∈ example26EQL := fun c ↦ by
        have hstep : ∀ k : Fin 5 → Bool,
            example26Gen k =
              _root_.symmDiff (if k 0 then example26A else ∅)
                (_root_.symmDiff (if k 1 then example26B else ∅)
                  (_root_.symmDiff (if k 2 then example26C else ∅)
                    (_root_.symmDiff (if k 3 then example26D else ∅)
                      (if k 4 then Set.univ else ∅)))) := fun k ↦ by
          classical
          ext x
          have hsd : ∀ U V : Set (Fin 10),
              decide (x ∈ _root_.symmDiff U V) = (decide (x ∈ U) ^^ decide (x ∈ V)) :=
            fun U V ↦ by
              by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;>
                simp [hxU, hxV, Set.mem_symmDiff]
          have hif : ∀ (b : Bool) (U : Set (Fin 10)),
              decide (x ∈ (if b then U else ∅)) = if b then decide (x ∈ U) else false :=
            fun b U ↦ by cases b <;> simp
          have hU4 : decide (x ∈ (if k 4 then (Set.univ : Set (Fin 10)) else ∅)) = k 4 := by
            cases k 4 <;> simp
          simp only [example26Gen, Set.mem_ofPred_eq]
          rw [← decide_eq_true_iff (p := x ∈ _root_.symmDiff (if k 0 then example26A else ∅)
            (_root_.symmDiff (if k 1 then example26B else ∅)
              (_root_.symmDiff (if k 2 then example26C else ∅)
                (_root_.symmDiff (if k 3 then example26D else ∅)
                  (if k 4 then Set.univ else ∅)))))]
          rw [hsd, hsd, hsd, hsd, hif, hif, hif, hif, hU4]
          simp only [example26GenFun, example26A, example26B, example26C, example26D,
            Set.mem_ofPred_eq]
          simp
        rw [hstep c]
        have hA : (if c 0 then example26A else ∅) ∈ example26EQL := by
          cases c 0 <;> [exact example26EQL.empty_mem; exact subset_closure (by simp)]
        have hB : (if c 1 then example26B else ∅) ∈ example26EQL := by
          cases c 1 <;> [exact example26EQL.empty_mem; exact subset_closure (by simp)]
        have hC : (if c 2 then example26C else ∅) ∈ example26EQL := by
          cases c 2 <;> [exact example26EQL.empty_mem; exact subset_closure (by simp)]
        have hD : (if c 3 then example26D else ∅) ∈ example26EQL := by
          cases c 3 <;> [exact example26EQL.empty_mem; exact subset_closure (by simp)]
        have hU : (if c 4 then (Set.univ : Set (Fin 10)) else ∅) ∈ example26EQL := by
          cases c 4 <;> [exact example26EQL.empty_mem; exact example26EQL.univ_mem]
        exact example26EQL.symmDiff_mem hA (example26EQL.symmDiff_mem hB
          (example26EQL.symmDiff_mem hC (example26EQL.symmDiff_mem hD hU)))
      exact hgen_mem c
  rw [hΔ₀]
  exact Iff.rfl

/-- `example26EQL` has cardinality `32`. -/
theorem example26EQL_card : Nat.card example26EQL = 32 := by
  let e : (Fin 5 → Bool) ≃ example26EQL :=
    { toFun := fun c ↦ ⟨example26Gen c, mem_example26EQL_iff.mpr ⟨c, rfl⟩⟩
      invFun := fun X ↦ Classical.choose (mem_example26EQL_iff.mp X.2)
      left_inv := fun c ↦ example26Gen_injective
        (Classical.choose_spec (mem_example26EQL_iff.mp
          (mem_example26EQL_iff.mpr ⟨c, rfl⟩)))
      right_inv := fun X ↦ Subtype.ext
        (Classical.choose_spec (mem_example26EQL_iff.mp X.2)) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  norm_num

private lemma example26Gen_ncard_cases (c : Fin 5 → Bool) :
    (example26Gen c).ncard = 0 ∨ (example26Gen c).ncard = 4 ∨
      (example26Gen c).ncard = 6 ∨ (example26Gen c).ncard = 10 := by
  have hset : ∀ k : Fin 5 → Bool, (example26Gen k).ncard =
      (Finset.univ.filter fun x : Fin 10 ↦ example26GenFun k x = true).card := by
    intro k
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [example26Gen]
  rw [hset]
  have h16 : ∀ b0 b1 b2 b3 : Bool,
      (Finset.univ.filter fun x : Fin 10 ↦
        example26GenFun ![b0, b1, b2, b3, false] x = true).card = 0 ∨
      (Finset.univ.filter fun x : Fin 10 ↦
        example26GenFun ![b0, b1, b2, b3, false] x = true).card = 4 ∨
      (Finset.univ.filter fun x : Fin 10 ↦
        example26GenFun ![b0, b1, b2, b3, false] x = true).card = 6 := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hc_vec : c = ![c 0, c 1, c 2, c 3, c 4] := by ext i; fin_cases i <;> rfl
  rw [hc_vec]
  cases hc4 : c 4
  · rcases h16 (c 0) (c 1) (c 2) (c 3) with h | h | h <;> simp [h]
  · have hcomp :
        (Finset.univ.filter fun x : Fin 10 ↦
            example26GenFun ![c 0, c 1, c 2, c 3, true] x = true) =
          (Finset.univ.filter fun x : Fin 10 ↦
            example26GenFun ![c 0, c 1, c 2, c 3, false] x = true)ᶜ := by
      ext x
      have hnot : example26GenFun ![c 0, c 1, c 2, c 3, true] x =
          !(example26GenFun ![c 0, c 1, c 2, c 3, false] x) := by
        have hxt : ∀ a b c d : Bool,
            (a ^^ (b ^^ (c ^^ (d ^^ true)))) = !(a ^^ (b ^^ (c ^^ (d ^^ false)))) := by decide
        exact hxt _ _ _ _
      simp [Finset.mem_filter, hnot]
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
    rcases h16 (c 0) (c 1) (c 2) (c 3) with h | h | h <;> omega

private lemma mem_example26EQL_ncard {X : Set (Fin 10)} (hX : X ∈ example26EQL) :
    X.ncard = 0 ∨ X.ncard = 4 ∨ X.ncard = 6 ∨ X.ncard = 10 := by
  obtain ⟨c, rfl⟩ := mem_example26EQL_iff.mp hX
  exact example26Gen_ncard_cases c

/-- `example26EQL` is a lattice EQL (`∀ X Y, ∃ Z, IsLUB {X, Y} Z`). -/
theorem example26EQL_isLattice : ∀ X Y : example26EQL, ∃ Z : example26EQL, IsLUB {X, Y} Z := by
  intro X Y
  by_cases hXY : X ≤ Y
  · refine ⟨Y, ⟨fun u hu ↦ ?_, fun u hu ↦ hu (Set.mem_insert_of_mem X (Set.mem_singleton Y))⟩⟩
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hXY
    · rw [Set.mem_singleton_iff.mp hu]
  by_cases hYX : Y ≤ X
  · refine ⟨X, ⟨fun u hu ↦ ?_, fun u hu ↦ hu (Set.mem_insert X _)⟩⟩
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · rfl
    · rw [Set.mem_singleton_iff.mp hu]; exact hYX
  have hXge4 : 4 ≤ (X : Set (Fin 10)).ncard := by
    rcases mem_example26EQL_ncard X.2 with h | h | h | h <;> try omega
    exfalso; apply hXY; change (X : Set (Fin 10)) ⊆ Y
    rw [(Set.ncard_eq_zero (Set.toFinite (X : Set (Fin 10)))).mp h]; exact Set.empty_subset _
  have hYge4 : 4 ≤ (Y : Set (Fin 10)).ncard := by
    rcases mem_example26EQL_ncard Y.2 with h | h | h | h <;> try omega
    exfalso; apply hYX; change (Y : Set (Fin 10)) ⊆ X
    rw [(Set.ncard_eq_zero (Set.toFinite (Y : Set (Fin 10)))).mp h]; exact Set.empty_subset _
  have hUge5 : 5 ≤ ((X : Set (Fin 10)) ∪ Y).ncard := by
    have hss : (X : Set (Fin 10)) ⊂ (X : Set (Fin 10)) ∪ Y :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, fun h ↦
        hYX (Set.subset_union_right.trans_eq h.symm)⟩
    have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
    omega
  by_cases hex6 : ∃ Z : example26EQL,
      (X : Set (Fin 10)) ∪ Y ⊆ (Z : Set (Fin 10)) ∧ (Z : Set (Fin 10)).ncard = 6
  · obtain ⟨Z, hZsub, hZ6⟩ := hex6
    refine ⟨Z, ⟨fun u hu ↦ ?_, fun W hW ↦ ?_⟩⟩
    · rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact Set.subset_union_left.trans hZsub
      · rw [Set.mem_singleton_iff.mp hu]; exact Set.subset_union_right.trans hZsub
    · have hWsub : (X : Set (Fin 10)) ∪ Y ⊆ (W : Set (Fin 10)) :=
        Set.union_subset (hW (Set.mem_insert X _))
          (hW (Set.mem_insert_of_mem X (Set.mem_singleton Y)))
      have hWge5 : 5 ≤ (W : Set (Fin 10)).ncard := hUge5.trans (Set.ncard_le_ncard hWsub)
      rcases mem_example26EQL_ncard W.2 with hW0 | hW4 | hW6 | hW10
      · omega
      · omega
      · have hZW_le : 2 * ((Z : Set (Fin 10)) ∩ W).ncard +
            ((_root_.symmDiff (Z : Set (Fin 10)) W)).ncard = 6 + 6 := by
          have hs := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Z : Set (Fin 10)) W
          have ht := Set.ncard_inter_add_ncard_sdiff_eq_ncard (W : Set (Fin 10)) Z
          have hdisj : Disjoint ((Z : Set (Fin 10)) \ W) (W \ Z) :=
            disjoint_sdiff_self_right.mono_left Set.sdiff_subset
          have hsd : (_root_.symmDiff (Z : Set (Fin 10)) W).ncard =
              ((Z : Set (Fin 10)) \ W).ncard + ((W : Set (Fin 10)) \ Z).ncard := by
            rw [Set.symmDiff_def]; exact Set.ncard_union_eq hdisj
          rw [Set.inter_comm] at ht
          rw [hZ6] at hs; rw [hW6] at ht
          linarith
        have hinter5 : 5 ≤ ((Z : Set (Fin 10)) ∩ W).ncard :=
          hUge5.trans (Set.ncard_le_ncard (Set.subset_inter hZsub hWsub))
        have hsd_le2 : (_root_.symmDiff (Z : Set (Fin 10)) W).ncard ≤ 2 := by omega
        have hsd_mem := example26EQL.symmDiff_mem Z.2 W.2
        have hsd0 : (_root_.symmDiff (Z : Set (Fin 10)) W).ncard = 0 := by
          rcases mem_example26EQL_ncard hsd_mem with h | h | h | h <;> omega
        have hsd_empty : _root_.symmDiff (Z : Set (Fin 10)) W = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp hsd0
        have heq : (Z : Set (Fin 10)) = W := symmDiff_eq_bot.mp hsd_empty
        exact heq.subset
      · have hWuniv : (W : Set (Fin 10)) = Set.univ :=
          Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hW10])
        exact (coe_le_coe (A := Z) (B := W)).mp (hWuniv ▸ Set.subset_univ _)
  · refine ⟨⊤, ⟨fun _ _ ↦ le_top, fun W hW ↦ ?_⟩⟩
    have hWsub : (X : Set (Fin 10)) ∪ Y ⊆ (W : Set (Fin 10)) :=
      Set.union_subset (hW (Set.mem_insert X _))
        (hW (Set.mem_insert_of_mem X (Set.mem_singleton Y)))
    have hWge5 : 5 ≤ (W : Set (Fin 10)).ncard := hUge5.trans (Set.ncard_le_ncard hWsub)
    rcases mem_example26EQL_ncard W.2 with hW0 | hW4 | hW6 | hW10
    · omega
    · omega
    · exact False.elim (hex6 ⟨W, hWsub, hW6⟩)
    · have hWuniv : (W : Set (Fin 10)) = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hW10])
      exact (coe_le_coe (A := ⊤) (B := W)).mp hWuniv.symm.subset

/-- `example26EQL` is not Boolean (`example26A ∪ example26B ∉ example26EQL`). -/
theorem example26EQL_not_isBoolean : ¬ example26EQL.IsBoolean := by
  intro hB
  have hA : example26A ∈ example26EQL := by
    dsimp only [example26EQL]; exact subset_closure (by simp)
  have hBm : example26B ∈ example26EQL := by
    dsimp only [example26EQL]; exact subset_closure (by simp)
  have hun : example26A ∪ example26B ∈ example26EQL := (example26EQL.isBoolean_iff.mp hB) hA hBm
  have hcard7 : (example26A ∪ example26B).ncard = 7 := by
    have h1 : (example26A ∪ example26B : Set (Fin 10)) =
        (({1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) : Set (Fin 10)) := by
      ext x; simp only [Set.mem_union, Finset.mem_coe, example26A, example26B, Set.mem_ofPred_eq]
      fin_cases x <;> decide
    rw [h1, Set.ncard_coe_finset]
    decide
  rcases mem_example26EQL_ncard hun with h | h | h | h <;> omega

private def example26Support : Finset (Fin 10) := {3, 4, 5, 8, 9}

private noncomputable def example26Z2Ambient (X : Set (Fin 10)) : ZMod 2 :=
  by classical exact ∑ x ∈ example26Support, if x ∈ X then 1 else 0

private lemma example26Z2Ambient_univ : example26Z2Ambient Set.univ = 1 := by
  classical
  have hsum : (∑ _x ∈ example26Support, (1 : ZMod 2)) = 1 := by decide
  simp [example26Z2Ambient, hsum]

private lemma example26Z2Ambient_symmDiff (X Y : Set (Fin 10)) :
    example26Z2Ambient (_root_.symmDiff X Y) = example26Z2Ambient X + example26Z2Ambient Y := by
  classical
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [example26Z2Ambient, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxX : x ∈ X <;> by_cases hxY : x ∈ Y <;>
    simp [hxX, hxY, Set.mem_symmDiff, h11]

/-- Explicit `ZMod 2`-state on `example26EQL` (`s A = 0`, `s B = s C = s D = 1`). -/
noncomputable def example26Z2State (X : example26EQL) : ZMod 2 := by
  classical
  exact ∑ x ∈ ({3, 4, 5, 8, 9} : Finset (Fin 10)), if x ∈ (X : Set (Fin 10)) then 1 else 0

/-- Explicit two-valued real state on `example26EQL` corresponding to `example26Z2State`. -/
noncomputable def example26State (X : example26EQL) : ℝ :=
  if example26Z2State X = 1 then 1 else 0

private lemma example26Z2State_eq_ambient (X : example26EQL) :
    example26Z2State X = example26Z2Ambient X.1 := rfl

private lemma example26Z2Ambient_finset (F : Finset (Fin 10)) :
    example26Z2Ambient (F : Set (Fin 10)) =
      ∑ x ∈ example26Support, if x ∈ F then 1 else 0 := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ F <;> simp [hx]

/-- `example26Z2State` is a `ZMod 2`-state on `example26EQL`. -/
theorem example26Z2State_isZ2State : example26EQL.IsZ2State example26Z2State :=
  ⟨example26Z2Ambient_univ, fun X Y ↦ by
    simp only [example26Z2State_eq_ambient, coe_symmDiff]
    exact example26Z2Ambient_symmDiff X.1 Y.1⟩

/-- `example26Z2State` vanishes on the first generator `example26A`. -/
theorem example26Z2State_apply_A :
    example26Z2State
      ⟨example26A, by dsimp only [example26EQL]; exact subset_closure (by simp)⟩ = 0 := by
  rw [example26Z2State_eq_ambient]
  change example26Z2Ambient (({1, 2, 3, 4} : Finset (Fin 10)) : Set (Fin 10)) = 0
  rw [example26Z2Ambient_finset]; decide

/-- `example26Z2State` takes value `1` on the second generator `example26B`. -/
theorem example26Z2State_apply_B :
    example26Z2State
      ⟨example26B, by dsimp only [example26EQL]; exact subset_closure (by simp)⟩ = 1 := by
  rw [example26Z2State_eq_ambient]
  change example26Z2Ambient (({3, 5, 7, 8} : Finset (Fin 10)) : Set (Fin 10)) = 1
  rw [example26Z2Ambient_finset]; decide

/-- `example26Z2State` takes value `1` on the third generator `example26C`. -/
theorem example26Z2State_apply_C :
    example26Z2State
      ⟨example26C, by dsimp only [example26EQL]; exact subset_closure (by simp)⟩ = 1 := by
  rw [example26Z2State_eq_ambient]
  change example26Z2Ambient (({0, 1, 3, 7} : Finset (Fin 10)) : Set (Fin 10)) = 1
  rw [example26Z2Ambient_finset]; decide

/-- `example26Z2State` takes value `1` on the fourth generator `example26D`. -/
theorem example26Z2State_apply_D :
    example26Z2State
      ⟨example26D, by dsimp only [example26EQL]; exact subset_closure (by simp)⟩ = 1 := by
  rw [example26Z2State_eq_ambient]
  change example26Z2Ambient (({3, 4, 5, 6} : Finset (Fin 10)) : Set (Fin 10)) = 1
  rw [example26Z2Ambient_finset]; decide

/-- `example26State` agrees pointwise with the canonical `{0, 1}` real cast of
`example26Z2State`. -/
theorem example26State_eq_z2State (X : example26EQL) :
    example26State X = ((example26Z2State X).val : ℝ) := by
  have hz2_01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> [left; right] <;> rfl
  rcases hz2_01 (example26Z2State X) with h0 | h1
  · simp [example26State, h0]
  · simp [example26State, h1, ZMod.val_one]

/-- `example26State` is a two-valued state on `example26EQL`. -/
theorem example26State_isTwoValuedState : example26EQL.IsTwoValuedState example26State := by
  have hz2 := example26Z2State_isZ2State
  have hz2_01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> [left; right] <;> rfl
  have union_symmDiff_disj : ∀ {U V : Set (Fin 10)}, Disjoint U V → U ∪ V = _root_.symmDiff U V :=
    fun hd ↦ by
      ext x; simp only [Set.mem_union, Set.mem_symmDiff]
      refine ⟨fun h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, fun hy ↦ Set.disjoint_left.mp hd hx hy⟩)
        (fun hy ↦ Or.inr ⟨hy, fun hx ↦ Set.disjoint_left.mp hd hx hy⟩),
        fun h ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
  refine ⟨⟨fun X ↦ ?_, ?_, fun X Y hd ↦ ?_, fun X Y ↦ ?_⟩, fun X ↦ ?_⟩
  · by_cases h : example26Z2State X = 1 <;> simp [example26State, h]
  · simp [example26State, hz2.1]
  · have hunion : (⟨(X : Set (Fin 10)) ∪ Y, example26EQL.union_mem_of_disjoint hd X.2 Y.2⟩ :
        example26EQL) = example26EQL.symmDiff X Y :=
      Subtype.ext (by rw [coe_symmDiff]; exact union_symmDiff_disj hd)
    rw [hunion]
    by_cases hX : (X : Set (Fin 10)) = ∅
    · have hXbot : X = ⊥ := Subtype.ext hX
      have hzbot : example26Z2State ⊥ = 0 := by
        have h := hz2.2 ⊤ ⊤
        have hb : (⊥ : example26EQL) = example26EQL.symmDiff ⊤ ⊤ :=
          Subtype.ext (by rw [coe_bot, coe_symmDiff, coe_top, symmDiff_self]; rfl)
        rw [← hb, hz2.1] at h
        rw [h]; decide
      subst hXbot
      simp [example26State, hz2.2, hzbot]
    by_cases hY : (Y : Set (Fin 10)) = ∅
    · have hYbot : Y = ⊥ := Subtype.ext hY
      have hzbot : example26Z2State ⊥ = 0 := by
        have h := hz2.2 ⊤ ⊤
        have hb : (⊥ : example26EQL) = example26EQL.symmDiff ⊤ ⊤ :=
          Subtype.ext (by rw [coe_bot, coe_symmDiff, coe_top, symmDiff_self]; rfl)
        rw [← hb, hz2.1] at h
        rw [h]; decide
      subst hYbot
      simp [example26State, hz2.2, hzbot]
    have hXge4 : 4 ≤ (X : Set (Fin 10)).ncard := by
      rcases mem_example26EQL_ncard X.2 with h | h | h | h <;> try omega
      exact False.elim (hX ((Set.ncard_eq_zero (Set.toFinite (X : Set (Fin 10)))).mp h))
    have hYge4 : 4 ≤ (Y : Set (Fin 10)).ncard := by
      rcases mem_example26EQL_ncard Y.2 with h | h | h | h <;> try omega
      exact False.elim (hY ((Set.ncard_eq_zero (Set.toFinite (Y : Set (Fin 10)))).mp h))
    have hUcard : ((X : Set (Fin 10)) ∪ Y).ncard =
        (X : Set (Fin 10)).ncard + (Y : Set (Fin 10)).ncard := Set.ncard_union_eq hd
    have hU10 : ((X : Set (Fin 10)) ∪ Y).ncard ≤ 10 := by
      simpa using Set.ncard_le_ncard (Set.subset_univ ((X : Set (Fin 10)) ∪ Y))
    have hUmem := example26EQL.union_mem_of_disjoint hd X.2 Y.2
    have hUeq10 : ((X : Set (Fin 10)) ∪ Y).ncard = 10 := by
      rcases mem_example26EQL_ncard hUmem with h | h | h | h <;> omega
    have hUuniv : (X : Set (Fin 10)) ∪ Y = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hUeq10])
    have htop : example26EQL.symmDiff X Y = ⊤ :=
      Subtype.ext (by rw [coe_symmDiff, ← union_symmDiff_disj hd, hUuniv]; rfl)
    rw [htop]
    have hadd : example26Z2State X + example26Z2State Y = 1 := by
      rw [← hz2.2 X Y, htop, hz2.1]
    rcases hz2_01 (example26Z2State X) with hX0 | hX1 <;>
      rcases hz2_01 (example26Z2State Y) with hY0 | hY1
    · rw [hX0, hY0] at hadd; exact absurd hadd (by decide)
    · simp [example26State, hz2.1, hX0, hY1]
    · simp [example26State, hz2.1, hX1, hY0]
    · rw [hX1, hY1] at hadd; exact absurd hadd (by decide)
  · rw [example26State, hz2.2 X Y]
    rcases hz2_01 (example26Z2State X) with hX | hX <;>
      rcases hz2_01 (example26Z2State Y) with hY | hY <;>
      simp [example26State, hX, hY]
  · by_cases h : example26Z2State X = 1 <;> simp [example26State, h]

/-- `example26State` is a state on `example26EQL`. -/
theorem example26State_isState : example26EQL.IsState example26State :=
  example26State_isTwoValuedState.1

/-- `example26State` admits no real state extension to `⊤` (all subsets of `Fin 10`). -/
theorem example26State_not_extends_top :
    ¬ ∃ t : (⊤ : EnrichedQuantumLogic (Fin 10)) → ℝ,
      (⊤ : EnrichedQuantumLogic (Fin 10)).IsState t ∧
        ∀ X : example26EQL, t ⟨(X : Set (Fin 10)), trivial⟩ = example26State X := by
  rintro ⟨t, ht, htex⟩
  have htop_union : ∀ X Y : (⊤ : EnrichedQuantumLogic (Fin 10)),
      t ⟨(X : Set (Fin 10)) ∪ Y, trivial⟩ ≤ t X + t Y := fun X Y ↦ by
    let X' : (⊤ : EnrichedQuantumLogic (Fin 10)) := ⟨(X : Set (Fin 10)) \ Y, trivial⟩
    have hd : Disjoint (X' : Set (Fin 10)) Y := disjoint_sdiff_self_left
    have heq : (⟨(X : Set (Fin 10)) ∪ Y, trivial⟩ : (⊤ : EnrichedQuantumLogic (Fin 10))) =
        ⟨(X' : Set (Fin 10)) ∪ Y, trivial⟩ :=
      Subtype.ext Set.sdiff_union_self.symm
    rw [heq, ht.apply_disjoint_union hd]
    linarith [ht.mono (show X' ≤ X from Set.sdiff_subset)]
  let A₀ : example26EQL := ⟨example26A, subset_closure (by simp)⟩
  let B₀ : example26EQL := ⟨example26B, subset_closure (by simp)⟩
  let C₀ : example26EQL := ⟨example26C, subset_closure (by simp)⟩
  let D₀ : example26EQL := ⟨example26D, subset_closure (by simp)⟩
  let S₁ : example26EQL := A₀
  let S₂ : example26EQL := example26EQL.symmDiff B₀ C₀
  let S₃ : example26EQL := example26EQL.symmDiff B₀ D₀
  let S₄ : example26EQL := example26EQL.symmDiff ⊤ (example26EQL.symmDiff B₀
    (example26EQL.symmDiff C₀ D₀))
  have hs1 : example26State S₁ = 0 := by simp [example26State, S₁, A₀, example26Z2State_apply_A]
  have hs2 : example26State S₂ = 0 := by
    have hz : example26Z2State S₂ = 0 := by
      dsimp only [S₂, B₀, C₀]
      rw [example26Z2State_isZ2State.2, example26Z2State_apply_B, example26Z2State_apply_C]
      decide
    simp [example26State, hz]
  have hs3 : example26State S₃ = 0 := by
    have hz : example26Z2State S₃ = 0 := by
      dsimp only [S₃, B₀, D₀]
      rw [example26Z2State_isZ2State.2, example26Z2State_apply_B, example26Z2State_apply_D]
      decide
    simp [example26State, hz]
  have hs4 : example26State S₄ = 0 := by
    have hz : example26Z2State S₄ = 0 := by
      dsimp only [S₄, B₀, C₀, D₀]
      rw [example26Z2State_isZ2State.2, example26Z2State_isZ2State.1,
        example26Z2State_isZ2State.2, example26Z2State_isZ2State.2,
        example26Z2State_apply_B, example26Z2State_apply_C, example26Z2State_apply_D]
      decide
    simp [example26State, hz]
  have hcover : (S₁ : Set (Fin 10)) ∪ S₂ ∪ S₃ ∪ S₄ = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_union, coe_symmDiff, coe_top,
      Set.mem_symmDiff, S₁, S₂, S₃, S₄, A₀, B₀, C₀, D₀,
      example26A, example26B, example26C, example26D, Set.mem_ofPred_eq]
    fin_cases x <;> decide
  have h1 : (1 : ℝ) = t ⊤ := ht.apply_top.symm
  have htop_eq : (⊤ : (⊤ : EnrichedQuantumLogic (Fin 10))) =
      ⟨(S₁ : Set (Fin 10)) ∪ S₂ ∪ S₃ ∪ S₄, trivial⟩ := Subtype.ext hcover.symm
  rw [htop_eq] at h1
  have hle1 := htop_union ⟨(S₁ : Set (Fin 10)) ∪ S₂ ∪ S₃, trivial⟩ ⟨S₄.1, trivial⟩
  have hle2 := htop_union ⟨(S₁ : Set (Fin 10)) ∪ S₂, trivial⟩ ⟨S₃.1, trivial⟩
  have hle3 := htop_union ⟨S₁.1, trivial⟩ ⟨S₂.1, trivial⟩
  dsimp only at hle1 hle2 hle3
  have ht1 : t ⟨S₁.1, trivial⟩ = 0 := (htex S₁).trans hs1
  have ht2 : t ⟨S₂.1, trivial⟩ = 0 := (htex S₂).trans hs2
  have ht3 : t ⟨S₃.1, trivial⟩ = 0 := (htex S₃).trans hs3
  have ht4 : t ⟨S₄.1, trivial⟩ = 0 := (htex S₄).trans hs4
  linarith

/-- In particular, `example26State` admits no two-valued state extension to `⊤`. -/
theorem example26State_not_extends_top_twoValued :
    ¬ ∃ t : (⊤ : EnrichedQuantumLogic (Fin 10)) → ℝ,
      (⊤ : EnrichedQuantumLogic (Fin 10)).IsTwoValuedState t ∧
        ∀ X : example26EQL, t ⟨(X : Set (Fin 10)), trivial⟩ = example26State X :=
  fun ⟨t, ht, htex⟩ ↦ example26State_not_extends_top ⟨t, ht.1, htex⟩

/-- `example26Z2State` extends to a `ZMod 2`-state on `⊤` (all subsets of `Fin 10`), explicitly
realized by the indicator parity on `{3, 4, 5, 8, 9}` (1-indexed `{4, 5, 6, 9, 10}`). -/
theorem example26Z2State_extends_top :
    ∃ v : (⊤ : EnrichedQuantumLogic (Fin 10)) → ZMod 2,
      (⊤ : EnrichedQuantumLogic (Fin 10)).IsZ2State v ∧
        ∀ X : example26EQL, v ⟨(X : Set (Fin 10)), trivial⟩ = example26Z2State X :=
  ⟨fun X ↦ example26Z2Ambient X.1,
    ⟨example26Z2Ambient_univ, fun X Y ↦ by
      simpa only [coe_symmDiff] using example26Z2Ambient_symmDiff X.1 Y.1⟩,
    fun _ ↦ rfl⟩

/-- The four-point parity functional on `⊤` supported on `{3, 4, 5, 8}` (1-indexed `{4, 5, 6, 9}`),
which agrees with `example26Z2State` on the four generators but assigns `0` to `Set.univ`. -/
noncomputable def example26PaperV (X : (⊤ : EnrichedQuantumLogic (Fin 10))) : ZMod 2 := by
  classical
  exact ∑ x ∈ ({3, 4, 5, 8} : Finset (Fin 10)), if x ∈ (X : Set (Fin 10)) then 1 else 0

/-- The four-point parity functional `example26PaperV` fails normalization (`v ⊤ = 0 ≠ 1`) and
therefore is not a `ZMod 2`-state on `⊤`. -/
theorem example26PaperV_not_isZ2State :
    ¬ (⊤ : EnrichedQuantumLogic (Fin 10)).IsZ2State example26PaperV := by
  intro hv
  have hsum : (∑ _x ∈ ({3, 4, 5, 8} : Finset (Fin 10)), (1 : ZMod 2)) = 0 := by decide
  have htop : example26PaperV ⊤ = 0 := by
    classical
    simp [example26PaperV, hsum]
  have h1 : example26PaperV ⊤ = 1 := hv.1
  rw [htop] at h1
  exact absurd h1 (by decide)

end Example2_6

end EnrichedQuantumLogic

end Papers.arxiv_2401_13651
