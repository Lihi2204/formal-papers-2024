module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhan Lu, "Interval-valued fuzzy soft
   $\beta$-covering approximation spaces", arXiv:2404.07230 (v1),
   https://arxiv.org/abs/2404.07230v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07230.ComplementaryModels

/-!
# Relationships Among the Four Kinds of Rough Approximations

This module formalizes Subsection 4.5 (*The relationships of four kinds of interval-valued fuzzy
soft $\beta$-coverings based fuzzy rough sets*) of Shizhan Lu, *"Interval-valued fuzzy soft
$\beta$-covering approximation spaces"* (`arXiv:2404.07230v1`), together with the counterexample
and sharp repaired inclusions for Theorem 4.16 (1)–(2) and intended-domain non-vacuity checks:

1. **Interval-valued fuzzy relationships (Theorem 4.16)**: sharp universal
   inclusions $\widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-2}^{\beta}(X) \subseteq
   \widetilde{SA}_{-3}^{\beta}(X)$ and $\widetilde{SA}_{+3}^{\beta}(X) \subseteq
   \widetilde{SA}_{+1}^{\beta}(X) \cap \widetilde{SA}_{+2}^{\beta}(X)$ (with equality under
   neighborhood symmetry $\widetilde{SN}_x^{\beta} = \widetilde{SM}_x^{\beta}$), exact identities
   $\widetilde{SA}_{-4}^{\beta}(X) = \widetilde{SA}_{-1}^{\beta}(X) \cap
   \widetilde{SA}_{-2}^{\beta}(X)$ and $\widetilde{SA}_{+4}^{\beta}(X) =
   \widetilde{SA}_{+1}^{\beta}(X) \cup \widetilde{SA}_{+2}^{\beta}(X)$, and all four comparison
   chains (5)–(8).
2. **Counterexample to equality in Theorem 4.16 (1)–(2)** (`thm416CounterexampleSpace`,
   `thm416_fuzzyLower3_ne_sup`, `thm416_fuzzyUpper3_ne_inf`): concrete 3-object, 3-parameter
   IFS$\beta$CAS with $\beta = [3/5, 4/5]$ where both equalities fail strictly.
3. **Crisp soft $\beta$-covering relationships (Theorem 4.17)**: all eight
   set-theoretic identities and inclusions relating $\overline{SA}_{\pm k}^{\beta}(X)$ for
   $k = 1, 2, 3, 4$.
4. **Full sandwich hierarchy (Theorem 4.18)** (`fuzzyApprox_full_chain`) and **intended-domain
   non-vacuity** (`intendedDomain_nonvacuity`).

## Main declarations

- `IVFuzzySoftBetaCoveringSpace.fuzzyLower1_sup_fuzzyLower2_le_fuzzyLower3`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_le_fuzzyUpper1_inf_fuzzyUpper2`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower4_eq_fuzzyLower1_inf_fuzzyLower2`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper4_eq_fuzzyUpper1_sup_fuzzyUpper2`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyApprox_relationships`.
- `Papers.arxiv_2404_07230.thm416CounterexampleSpace`,
  `Papers.arxiv_2404_07230.thm416_fuzzyUpper3_ne_inf`,
  `Papers.arxiv_2404_07230.thm416_fuzzyLower3_ne_sup`.
- `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispApprox_relationships`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyApprox_full_chain`,
  `Papers.arxiv_2404_07230.intendedDomain_nonvacuity`.

## Source correspondence

All anchors refer to `IntervalValuedSbetaCov.tex`
(`arXiv:2404.07230v1`):

- Theorem 4.16 (`\label{prorelfu}`, `IntervalValuedSbetaCov.tex:779-815`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower1_sup_fuzzyLower2_le_fuzzyLower3`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower3_eq_fuzzyLower1_sup_fuzzyLower2_of_symm`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_le_fuzzyUpper1_inf_fuzzyUpper2`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_eq_fuzzyUpper1_inf_fuzzyUpper2_of_symm`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower4_eq_fuzzyLower1_inf_fuzzyLower2`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper4_eq_fuzzyUpper1_sup_fuzzyUpper2`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower4_le_fuzzyLower1_le_fuzzyLower3`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower4_le_fuzzyLower2_le_fuzzyLower3`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_le_fuzzyUpper1_le_fuzzyUpper4`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_le_fuzzyUpper2_le_fuzzyUpper4`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox_relationships`,
  `thm416CounterexampleSpace`, `thm416_fuzzyUpper3_ne_inf`, `thm416_fuzzyLower3_ne_sup`.
- Theorem 4.17 (`\label{prorelcla}`, `IntervalValuedSbetaCov.tex:818-840`):
  `IVFuzzySoftBetaCoveringSpace.crispLower3_eq_union`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper3_eq_inter`,
  `IVFuzzySoftBetaCoveringSpace.crispLower4_eq_inter`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper4_eq_union`,
  `IVFuzzySoftBetaCoveringSpace.crispLower4_subset_crispLower1_subset_crispLower3`,
  `IVFuzzySoftBetaCoveringSpace.crispLower4_subset_crispLower2_subset_crispLower3`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper3_subset_crispUpper1_subset_crispUpper4`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper3_subset_crispUpper2_subset_crispUpper4`,
  `IVFuzzySoftBetaCoveringSpace.crispApprox_relationships`.
- Theorem 4.18 (`IntervalValuedSbetaCov.tex:842-854`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox_full_chain`.

## Formalization Notes

In `arXiv:2404.07230v1`, Theorem 4.16 (1) and (2) (`\label{prorelfu}`,
`IntervalValuedSbetaCov.tex:781-783`) state equality $\widetilde{SA}_{-3}^{\beta}(X) =
\widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-2}^{\beta}(X)$ and
$\widetilde{SA}_{+3}^{\beta}(X) = \widetilde{SA}_{+1}^{\beta}(X) \cap
\widetilde{SA}_{+2}^{\beta}(X)$ by commuting binary $\vee$ across independent infima over
$y \in U$ (and binary $\wedge$ across independent suprema over $y \in U$). On a genuine
IFS$\beta$CAS (`thm416CounterexampleSpace`), equality fails in both (1) and (2); the sharp
universal statements are the inclusions `fuzzyLower1_sup_fuzzyLower2_le_fuzzyLower3` and
`fuzzyUpper3_le_fuzzyUpper1_inf_fuzzyUpper2` (with equality when $\widetilde{SN}_x^{\beta} =
\widetilde{SM}_x^{\beta}$). In Theorem 4.17 (`\label{prorelcla}`,
`IntervalValuedSbetaCov.tex:818`), the binder typo $X \in IF(U)$ stands for a classical subset
$X \subseteq U$ as in Definitions 4.3, 4.9, 4.12, and 4.15. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07230

open Set unitInterval FuzzySet

namespace IVFuzzySoftBetaCoveringSpace

variable {U E : Type*}

/-! ### Theorem 4.16: Relationships among fuzzy rough approximations -/

/-- **Theorem 4.16 (5)**:
$\widetilde{SA}_{-4}^{\beta}(X) \subseteq \widetilde{SA}_{-1}^{\beta}(X) \subseteq
\widetilde{SA}_{-3}^{\beta}(X)$. -/
theorem fuzzyLower4_le_fuzzyLower1_le_fuzzyLower3 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyLower4 X ≤ T.fuzzyLower1 X ∧ T.fuzzyLower1 X ≤ T.fuzzyLower3 X := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [fuzzyLower4_apply, fuzzyLower1_apply]
    exact iInf_mono fun y ↦ sup_le_sup_right inf_le_left (X y)
  · simp only [fuzzyLower1_apply, fuzzyLower3_apply]
    exact iInf_mono fun y ↦ sup_le_sup_right le_sup_left (X y)

/-- **Theorem 4.16 (6)**:
$\widetilde{SA}_{-4}^{\beta}(X) \subseteq \widetilde{SA}_{-2}^{\beta}(X) \subseteq
\widetilde{SA}_{-3}^{\beta}(X)$. -/
theorem fuzzyLower4_le_fuzzyLower2_le_fuzzyLower3 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyLower4 X ≤ T.fuzzyLower2 X ∧ T.fuzzyLower2 X ≤ T.fuzzyLower3 X := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [fuzzyLower4_apply, fuzzyLower2_apply]
    exact iInf_mono fun y ↦ sup_le_sup_right inf_le_right (X y)
  · simp only [fuzzyLower2_apply, fuzzyLower3_apply]
    exact iInf_mono fun y ↦ sup_le_sup_right le_sup_right (X y)

/-- **Theorem 4.16 (7)**:
$\widetilde{SA}_{+3}^{\beta}(X) \subseteq \widetilde{SA}_{+1}^{\beta}(X) \subseteq
\widetilde{SA}_{+4}^{\beta}(X)$. -/
theorem fuzzyUpper3_le_fuzzyUpper1_le_fuzzyUpper4 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyUpper3 X ≤ T.fuzzyUpper1 X ∧ T.fuzzyUpper1 X ≤ T.fuzzyUpper4 X := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [fuzzyUpper3_apply, fuzzyUpper1_apply]
    exact iSup_mono fun y ↦ inf_le_inf_right (X y) inf_le_left
  · simp only [fuzzyUpper1_apply, fuzzyUpper4_apply]
    exact iSup_mono fun y ↦ inf_le_inf_right (X y) le_sup_left

/-- **Theorem 4.16 (8)**:
$\widetilde{SA}_{+3}^{\beta}(X) \subseteq \widetilde{SA}_{+2}^{\beta}(X) \subseteq
\widetilde{SA}_{+4}^{\beta}(X)$. -/
theorem fuzzyUpper3_le_fuzzyUpper2_le_fuzzyUpper4 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyUpper3 X ≤ T.fuzzyUpper2 X ∧ T.fuzzyUpper2 X ≤ T.fuzzyUpper4 X := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [fuzzyUpper3_apply, fuzzyUpper2_apply]
    exact iSup_mono fun y ↦ inf_le_inf_right (X y) inf_le_right
  · simp only [fuzzyUpper2_apply, fuzzyUpper4_apply]
    exact iSup_mono fun y ↦ inf_le_inf_right (X y) le_sup_right

/-- **Theorem 4.16 (1, repaired)**:
$\widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-2}^{\beta}(X) \subseteq
\widetilde{SA}_{-3}^{\beta}(X)$ for every $X \in IF(U)$. -/
theorem fuzzyLower1_sup_fuzzyLower2_le_fuzzyLower3 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyLower1 X ⊔ T.fuzzyLower2 X ≤ T.fuzzyLower3 X :=
  sup_le (T.fuzzyLower4_le_fuzzyLower1_le_fuzzyLower3 X).2
    (T.fuzzyLower4_le_fuzzyLower2_le_fuzzyLower3 X).2

/-- Under symmetry $\widetilde{SN}_x^{\beta} = \widetilde{SM}_x^{\beta}$ for all $x \in U$,
equality $\widetilde{SA}_{-3}^{\beta}(X) = \widetilde{SA}_{-1}^{\beta}(X) \cup
\widetilde{SA}_{-2}^{\beta}(X)$ holds. -/
theorem fuzzyLower3_eq_fuzzyLower1_sup_fuzzyLower2_of_symm
    (T : IVFuzzySoftBetaCoveringSpace U E)
    (hsym : ∀ x : U, T.fuzzyNbhd x = T.fuzzyComplNbhd x) (X : IVFuzzySet U) :
    T.fuzzyLower3 X = T.fuzzyLower1 X ⊔ T.fuzzyLower2 X := by
  apply LFuzzySet.ext
  funext x
  simp [fuzzyLower3_apply, fuzzyLower1_apply, fuzzyLower2_apply, ← hsym x]

/-- **Theorem 4.16 (2, repaired)**:
$\widetilde{SA}_{+3}^{\beta}(X) \subseteq
\widetilde{SA}_{+1}^{\beta}(X) \cap \widetilde{SA}_{+2}^{\beta}(X)$ for every $X \in IF(U)$. -/
theorem fuzzyUpper3_le_fuzzyUpper1_inf_fuzzyUpper2 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyUpper3 X ≤ T.fuzzyUpper1 X ⊓ T.fuzzyUpper2 X :=
  le_inf (T.fuzzyUpper3_le_fuzzyUpper1_le_fuzzyUpper4 X).1
    (T.fuzzyUpper3_le_fuzzyUpper2_le_fuzzyUpper4 X).1

/-- Under symmetry $\widetilde{SN}_x^{\beta} = \widetilde{SM}_x^{\beta}$ for all $x \in U$,
equality $\widetilde{SA}_{+3}^{\beta}(X) = \widetilde{SA}_{+1}^{\beta}(X) \cap
\widetilde{SA}_{+2}^{\beta}(X)$ holds. -/
theorem fuzzyUpper3_eq_fuzzyUpper1_inf_fuzzyUpper2_of_symm
    (T : IVFuzzySoftBetaCoveringSpace U E)
    (hsym : ∀ x : U, T.fuzzyNbhd x = T.fuzzyComplNbhd x) (X : IVFuzzySet U) :
    T.fuzzyUpper3 X = T.fuzzyUpper1 X ⊓ T.fuzzyUpper2 X := by
  apply LFuzzySet.ext
  funext x
  simp [fuzzyUpper3_apply, fuzzyUpper1_apply, fuzzyUpper2_apply, ← hsym x]

/-- **Theorem 4.16 (3)**:
$\widetilde{SA}_{-4}^{\beta}(X) = \widetilde{SA}_{-1}^{\beta}(X) \cap
\widetilde{SA}_{-2}^{\beta}(X)$. -/
theorem fuzzyLower4_eq_fuzzyLower1_inf_fuzzyLower2 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyLower4 X = T.fuzzyLower1 X ⊓ T.fuzzyLower2 X := by
  apply LFuzzySet.ext
  funext x
  simp only [fuzzyLower4_apply, LFuzzySet.inf_apply, fuzzyLower1_apply, fuzzyLower2_apply]
  rw [← iInf_inf_eq]
  exact iInf_congr fun y ↦ sup_inf_right _ _ _

/-- **Theorem 4.16 (4)**:
$\widetilde{SA}_{+4}^{\beta}(X) = \widetilde{SA}_{+1}^{\beta}(X) \cup
\widetilde{SA}_{+2}^{\beta}(X)$. -/
theorem fuzzyUpper4_eq_fuzzyUpper1_sup_fuzzyUpper2 (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyUpper4 X = T.fuzzyUpper1 X ⊔ T.fuzzyUpper2 X := by
  apply LFuzzySet.ext
  funext x
  simp only [fuzzyUpper4_apply, LFuzzySet.sup_apply, fuzzyUpper1_apply, fuzzyUpper2_apply]
  rw [← iSup_sup_eq]
  exact iSup_congr fun y ↦ inf_sup_right _ _ _

/-- **Theorem 4.16 (combined, repaired)**: Complete package of
relationships (1)–(8) among the four interval-valued fuzzy rough approximation pairs. -/
theorem fuzzyApprox_relationships (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyLower1 X ⊔ T.fuzzyLower2 X ≤ T.fuzzyLower3 X ∧
      T.fuzzyUpper3 X ≤ T.fuzzyUpper1 X ⊓ T.fuzzyUpper2 X ∧
      T.fuzzyLower4 X = T.fuzzyLower1 X ⊓ T.fuzzyLower2 X ∧
      T.fuzzyUpper4 X = T.fuzzyUpper1 X ⊔ T.fuzzyUpper2 X ∧
      (T.fuzzyLower4 X ≤ T.fuzzyLower1 X ∧ T.fuzzyLower1 X ≤ T.fuzzyLower3 X) ∧
      (T.fuzzyLower4 X ≤ T.fuzzyLower2 X ∧ T.fuzzyLower2 X ≤ T.fuzzyLower3 X) ∧
      (T.fuzzyUpper3 X ≤ T.fuzzyUpper1 X ∧ T.fuzzyUpper1 X ≤ T.fuzzyUpper4 X) ∧
      (T.fuzzyUpper3 X ≤ T.fuzzyUpper2 X ∧ T.fuzzyUpper2 X ≤ T.fuzzyUpper4 X) :=
  ⟨T.fuzzyLower1_sup_fuzzyLower2_le_fuzzyLower3 X,
    T.fuzzyUpper3_le_fuzzyUpper1_inf_fuzzyUpper2 X,
    T.fuzzyLower4_eq_fuzzyLower1_inf_fuzzyLower2 X,
    T.fuzzyUpper4_eq_fuzzyUpper1_sup_fuzzyUpper2 X,
    T.fuzzyLower4_le_fuzzyLower1_le_fuzzyLower3 X,
    T.fuzzyLower4_le_fuzzyLower2_le_fuzzyLower3 X,
    T.fuzzyUpper3_le_fuzzyUpper1_le_fuzzyUpper4 X,
    T.fuzzyUpper3_le_fuzzyUpper2_le_fuzzyUpper4 X⟩

/-! ### Theorem 4.17: Relationships among crisp rough approximations -/

/-- **Theorem 4.17 (1)**:
$\overline{SA}_{-3}^{\beta}(X) = \overline{SA}_{-1}^{\beta}(X) \cup
\overline{SA}_{-2}^{\beta}(X)$. -/
theorem crispLower3_eq_union (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower3 X = T.crispLower1 X ∪ T.crispLower2 X := by
  ext x; simp

/-- **Theorem 4.17 (2)**:
$\overline{SA}_{+3}^{\beta}(X) = \overline{SA}_{+1}^{\beta}(X) \cap
\overline{SA}_{+2}^{\beta}(X)$. -/
theorem crispUpper3_eq_inter (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper3 X = T.crispUpper1 X ∩ T.crispUpper2 X := by
  ext x; simp

/-- **Theorem 4.17 (3)**:
$\overline{SA}_{-4}^{\beta}(X) = \overline{SA}_{-1}^{\beta}(X) \cap
\overline{SA}_{-2}^{\beta}(X)$. -/
theorem crispLower4_eq_inter (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower4 X = T.crispLower1 X ∩ T.crispLower2 X := by
  ext x; simp

/-- **Theorem 4.17 (4)**:
$\overline{SA}_{+4}^{\beta}(X) = \overline{SA}_{+1}^{\beta}(X) \cup
\overline{SA}_{+2}^{\beta}(X)$. -/
theorem crispUpper4_eq_union (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper4 X = T.crispUpper1 X ∪ T.crispUpper2 X := by
  ext x; simp

/-- **Theorem 4.17 (5)**:
$\overline{SA}_{-4}^{\beta}(X) \subseteq \overline{SA}_{-1}^{\beta}(X) \subseteq
\overline{SA}_{-3}^{\beta}(X)$. -/
theorem crispLower4_subset_crispLower1_subset_crispLower3
    (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower4 X ⊆ T.crispLower1 X ∧ T.crispLower1 X ⊆ T.crispLower3 X := by
  rw [T.crispLower4_eq_inter, T.crispLower3_eq_union]
  exact ⟨inter_subset_left, subset_union_left⟩

/-- **Theorem 4.17 (6)**:
$\overline{SA}_{-4}^{\beta}(X) \subseteq \overline{SA}_{-2}^{\beta}(X) \subseteq
\overline{SA}_{-3}^{\beta}(X)$. -/
theorem crispLower4_subset_crispLower2_subset_crispLower3
    (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower4 X ⊆ T.crispLower2 X ∧ T.crispLower2 X ⊆ T.crispLower3 X := by
  rw [T.crispLower4_eq_inter, T.crispLower3_eq_union]
  exact ⟨inter_subset_right, subset_union_right⟩

/-- **Theorem 4.17 (7)**:
$\overline{SA}_{+3}^{\beta}(X) \subseteq \overline{SA}_{+1}^{\beta}(X) \subseteq
\overline{SA}_{+4}^{\beta}(X)$. -/
theorem crispUpper3_subset_crispUpper1_subset_crispUpper4
    (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper3 X ⊆ T.crispUpper1 X ∧ T.crispUpper1 X ⊆ T.crispUpper4 X := by
  rw [T.crispUpper3_eq_inter, T.crispUpper4_eq_union]
  exact ⟨inter_subset_left, subset_union_left⟩

/-- **Theorem 4.17 (8)**:
$\overline{SA}_{+3}^{\beta}(X) \subseteq \overline{SA}_{+2}^{\beta}(X) \subseteq
\overline{SA}_{+4}^{\beta}(X)$. -/
theorem crispUpper3_subset_crispUpper2_subset_crispUpper4
    (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper3 X ⊆ T.crispUpper2 X ∧ T.crispUpper2 X ⊆ T.crispUpper4 X := by
  rw [T.crispUpper3_eq_inter, T.crispUpper4_eq_union]
  exact ⟨inter_subset_right, subset_union_right⟩

/-- **Theorem 4.17 (combined)**: All eight identities and inclusions
(1)–(8) relating the four crisp soft $\beta$-covering rough approximation operators. -/
theorem crispApprox_relationships (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower3 X = T.crispLower1 X ∪ T.crispLower2 X ∧
      T.crispUpper3 X = T.crispUpper1 X ∩ T.crispUpper2 X ∧
      T.crispLower4 X = T.crispLower1 X ∩ T.crispLower2 X ∧
      T.crispUpper4 X = T.crispUpper1 X ∪ T.crispUpper2 X ∧
      (T.crispLower4 X ⊆ T.crispLower1 X ∧ T.crispLower1 X ⊆ T.crispLower3 X) ∧
      (T.crispLower4 X ⊆ T.crispLower2 X ∧ T.crispLower2 X ⊆ T.crispLower3 X) ∧
      (T.crispUpper3 X ⊆ T.crispUpper1 X ∧ T.crispUpper1 X ⊆ T.crispUpper4 X) ∧
      (T.crispUpper3 X ⊆ T.crispUpper2 X ∧ T.crispUpper2 X ⊆ T.crispUpper4 X) :=
  ⟨T.crispLower3_eq_union X,
    T.crispUpper3_eq_inter X,
    T.crispLower4_eq_inter X,
    T.crispUpper4_eq_union X,
    T.crispLower4_subset_crispLower1_subset_crispLower3 X,
    T.crispLower4_subset_crispLower2_subset_crispLower3 X,
    T.crispUpper3_subset_crispUpper1_subset_crispUpper4 X,
    T.crispUpper3_subset_crispUpper2_subset_crispUpper4 X⟩

/-! ### Theorem 4.18 (`IntervalValuedSbetaCov.tex:842-854`): Full approximation chain -/

/-- **Theorem 4.18** (`IntervalValuedSbetaCov.tex:842-854`): If
$(\widetilde{SN}_x^{\beta})^c(x) \le X(x) \le \widetilde{SN}_x^{\beta}(x)$ for all $x \in U$,
then $\widetilde{SA}_{-4}^{\beta}(X) \subseteq \widetilde{SA}_{-2}^{\beta}(X) \subseteq
\widetilde{SA}_{-3}^{\beta}(X) \subseteq X \subseteq \widetilde{SA}_{+3}^{\beta}(X) \subseteq
\widetilde{SA}_{+1}^{\beta}(X) \subseteq \widetilde{SA}_{+4}^{\beta}(X)$. -/
theorem fuzzyApprox_full_chain (T : IVFuzzySoftBetaCoveringSpace U E) {X : IVFuzzySet U}
    (hX : ∀ x : U, ivCompl (T.fuzzyNbhd x) x ≤ X x ∧ X x ≤ T.fuzzyNbhd x x) :
    T.fuzzyLower4 X ≤ T.fuzzyLower2 X ∧
      T.fuzzyLower2 X ≤ T.fuzzyLower3 X ∧
      T.fuzzyLower3 X ≤ X ∧
      X ≤ T.fuzzyUpper3 X ∧
      T.fuzzyUpper3 X ≤ T.fuzzyUpper1 X ∧
      T.fuzzyUpper1 X ≤ T.fuzzyUpper4 X := by
  have hdiag : ∀ x : U, ivCompl (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x ≤ X x ∧
      X x ≤ (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x := by
    intro x
    have heq : (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x = T.fuzzyNbhd x x := by
      simp [fuzzyComplNbhd_apply]
    have hc : ivCompl (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x = ivCompl (T.fuzzyNbhd x) x :=
      congrArg IntervalTruth.unitCompl heq
    rw [hc, heq]
    exact hX x
  have h3 := (T.fuzzyApprox3_properties X X).2.2.2.2.2.1 hdiag
  exact ⟨(T.fuzzyLower4_le_fuzzyLower2_le_fuzzyLower3 X).1,
    (T.fuzzyLower4_le_fuzzyLower2_le_fuzzyLower3 X).2,
    h3.1,
    h3.2,
    (T.fuzzyUpper3_le_fuzzyUpper1_le_fuzzyUpper4 X).1,
    (T.fuzzyUpper3_le_fuzzyUpper1_le_fuzzyUpper4 X).2⟩

end IVFuzzySoftBetaCoveringSpace

/-! ### Counterexample to equality in Theorem 4.16 (1)–(2) & intended-domain non-vacuity -/

private def ivBeta68 : IntervalValue :=
  ⟨⟨(3 : ℝ) / 5, by norm_num, by norm_num⟩, ⟨4 / 5, by norm_num, by norm_num⟩, by
    rw [← Subtype.coe_le_coe]; norm_num⟩

private def ivMid56 : IntervalValue :=
  ⟨⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩, ⟨3 / 5, by norm_num, by norm_num⟩, by
    rw [← Subtype.coe_le_coe]; norm_num⟩

private def ivLow24 : IntervalValue :=
  ⟨⟨(1 : ℝ) / 5, by norm_num, by norm_num⟩, ⟨2 / 5, by norm_num, by norm_num⟩, by
    rw [← Subtype.coe_le_coe]; norm_num⟩

private def thm416F : Fin 3 → IVFuzzySet (Fin 3)
  | 0 => ⟨fun
      | 0 => ivBeta68
      | 1 => ivMid56
      | 2 => ⊥⟩
  | 1 => ⟨fun
      | 0 => ⊥
      | 1 => ivBeta68
      | 2 => ⊥⟩
  | 2 => ⟨fun
      | 0 => ivMid56
      | 1 => ⊥
      | 2 => ivBeta68⟩

/-- Concrete 3-object, 3-parameter IFS$\beta$CAS with $\beta = [3/5, 4/5]$ used both as the
counterexample to equality in Theorem 4.16 (1)–(2) and as a non-degenerate intended-domain
witness for Theorem 4.18. -/
def thm416CounterexampleSpace : IVFuzzySoftBetaCoveringSpace (Fin 3) (Fin 3) where
  F := thm416F
  A := univ
  beta := ivBeta68
  isBetaCovering := by
    rw [isIVFuzzySoftBetaCovering_iff]
    intro u
    have he (e : Fin 3) : thm416F e ≤ ⨆ i ∈ (univ : Set (Fin 3)), thm416F i :=
      le_iSup₂_of_le e (mem_univ _) le_rfl
    fin_cases u
    · exact he 0 0
    · exact he 1 1
    · exact he 2 2

private lemma thm416_fuzzyNbhd_eq (u : Fin 3) :
    thm416CounterexampleSpace.fuzzyNbhd u = thm416F u := by
  apply le_antisymm
  · fin_cases u
    · exact thm416CounterexampleSpace.fuzzyNbhd_le_of_mem (x := 0) (mem_univ 0) le_rfl
    · exact thm416CounterexampleSpace.fuzzyNbhd_le_of_mem (x := 1) (mem_univ 1) le_rfl
    · exact thm416CounterexampleSpace.fuzzyNbhd_le_of_mem (x := 2) (mem_univ 2) le_rfl
  · intro v
    rw [thm416CounterexampleSpace.le_fuzzyNbhd_apply_iff]
    intro e _ hβ
    fin_cases u <;> fin_cases e
    · exact le_rfl
    · exfalso; have h0 : ((3 : ℝ) / 5) ≤ 0 := Subtype.coe_le_coe.mp hβ.1; norm_num at h0
    · exfalso; have h0 : ((3 : ℝ) / 5) ≤ 1 / 2 := Subtype.coe_le_coe.mp hβ.1; norm_num at h0
    · exfalso; have h0 : ((4 : ℝ) / 5) ≤ 3 / 5 := Subtype.coe_le_coe.mp hβ.2; norm_num at h0
    · exact le_rfl
    · exfalso; have h0 : ((3 : ℝ) / 5) ≤ 0 := Subtype.coe_le_coe.mp hβ.1; norm_num at h0
    · exfalso; have h0 : ((3 : ℝ) / 5) ≤ 0 := Subtype.coe_le_coe.mp hβ.1; norm_num at h0
    · exfalso; have h0 : ((3 : ℝ) / 5) ≤ 0 := Subtype.coe_le_coe.mp hβ.1; norm_num at h0
    · exact le_rfl

/-- Concrete interval-valued fuzzy set $X \in IF(\{0, 1, 2\})$ satisfying
$(\widetilde{SN}_x^{\beta})^c(x) \le X(x) \le \widetilde{SN}_x^{\beta}(x)$ on
`thm416CounterexampleSpace`. -/
def thm416CounterexampleX : IVFuzzySet (Fin 3) :=
  ⟨fun
    | 0 => ivLow24
    | 1 => ivMid56
    | 2 => ivMid56⟩

private lemma thm416CounterexampleX_sandwich :
    ∀ x : Fin 3,
      ivCompl (thm416CounterexampleSpace.fuzzyNbhd x) x ≤ thm416CounterexampleX x ∧
        thm416CounterexampleX x ≤ thm416CounterexampleSpace.fuzzyNbhd x x := by
  intro x
  rw [thm416_fuzzyNbhd_eq x]
  fin_cases x <;> constructor <;> refine ⟨?_, ?_⟩ <;> rw [← Subtype.coe_le_coe] <;>
    dsimp [thm416F, thm416CounterexampleX, ivLow24, ivMid56, ivBeta68] <;> norm_num

/-- **Counterexample to Theorem 4.16 (2)**: On `thm416CounterexampleSpace`,
$\widetilde{SA}_{+3}^{\beta}(X) \neq \widetilde{SA}_{+1}^{\beta}(X) \cap
\widetilde{SA}_{+2}^{\beta}(X)$ (even for $X$ satisfying the diagonal sandwich condition of
Theorem 4.18). -/
theorem thm416_fuzzyUpper3_ne_inf :
    thm416CounterexampleSpace.fuzzyUpper3 thm416CounterexampleX ≠
      thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX ⊓
        thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX := by
  intro heq
  have h0 : thm416CounterexampleSpace.fuzzyUpper3 thm416CounterexampleX 0 =
      (thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX ⊓
        thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX) 0 :=
    congrArg (fun G : IVFuzzySet (Fin 3) ↦ G 0) heq
  have hu3 : thm416CounterexampleSpace.fuzzyUpper3 thm416CounterexampleX 0 ≤ ivLow24 := by
    rw [IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_apply]
    refine iSup_le fun y ↦ ?_
    rw [thm416CounterexampleSpace.fuzzyComplNbhd_apply, thm416_fuzzyNbhd_eq 0,
      thm416_fuzzyNbhd_eq y]
    fin_cases y
    · exact inf_le_right
    · refine le_trans (inf_le_of_left_le inf_le_right) ?_
      exact bot_le
    · refine le_trans (inf_le_of_left_le inf_le_left) ?_
      exact bot_le
  have hu1 : ivMid56 ≤ thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX 0 := by
    rw [IVFuzzySoftBetaCoveringSpace.fuzzyUpper1_apply]
    refine le_iSup_of_le (1 : Fin 3) ?_
    rw [thm416_fuzzyNbhd_eq 0]
    exact le_inf le_rfl le_rfl
  have hu2 : ivMid56 ≤ thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX 0 := by
    rw [IVFuzzySoftBetaCoveringSpace.fuzzyUpper2_apply]
    refine le_iSup_of_le (2 : Fin 3) ?_
    rw [thm416CounterexampleSpace.fuzzyComplNbhd_apply, thm416_fuzzyNbhd_eq 2]
    exact le_inf le_rfl le_rfl
  have hu12 : ivMid56 ≤ (thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX ⊓
      thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX) 0 := le_inf hu1 hu2
  rw [← h0] at hu12
  have hcontr : ivMid56 ≤ ivLow24 := le_trans hu12 hu3
  have hval : ((1 : ℝ) / 2) ≤ 1 / 5 := Subtype.coe_le_coe.mp hcontr.1
  norm_num at hval

/-- **Counterexample to Theorem 4.16 (1)**: On `thm416CounterexampleSpace`
with $Y = X^c$, $\widetilde{SA}_{-3}^{\beta}(Y) \neq \widetilde{SA}_{-1}^{\beta}(Y) \cup
\widetilde{SA}_{-2}^{\beta}(Y)$. -/
theorem thm416_fuzzyLower3_ne_sup :
    thm416CounterexampleSpace.fuzzyLower3 (ivCompl thm416CounterexampleX) ≠
      thm416CounterexampleSpace.fuzzyLower1 (ivCompl thm416CounterexampleX) ⊔
        thm416CounterexampleSpace.fuzzyLower2 (ivCompl thm416CounterexampleX) := by
  intro heq
  have h3 := (thm416CounterexampleSpace.fuzzyApprox3_properties
    thm416CounterexampleX thm416CounterexampleX).2.1.1
  have h1 := thm416CounterexampleSpace.fuzzyLower1_compl thm416CounterexampleX
  have h2 := (thm416CounterexampleSpace.fuzzyApprox2_properties
    thm416CounterexampleX thm416CounterexampleX).2.1.1
  have hdm : ivCompl (thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX ⊓
        thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX) =
      ivCompl (thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX) ⊔
        ivCompl (thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX) :=
    LFuzzySet.ivCompl_inf _ _
  rw [h3, h1, h2, ← hdm] at heq
  apply thm416_fuzzyUpper3_ne_inf
  calc
    thm416CounterexampleSpace.fuzzyUpper3 thm416CounterexampleX
      = ivCompl (ivCompl (thm416CounterexampleSpace.fuzzyUpper3 thm416CounterexampleX)) :=
        (LFuzzySet.ivCompl_ivCompl _).symm
    _ = ivCompl (ivCompl (thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX ⊓
          thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX)) :=
        congrArg ivCompl heq
    _ = thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX ⊓
          thm416CounterexampleSpace.fuzzyUpper2 thm416CounterexampleX :=
        LFuzzySet.ivCompl_ivCompl _

/-- Non-constant 3-parameter full covering space `IVFuzzySoftCoveringSpace (Fin 3) (Fin 3)`:
each parameter $e$ attains $[1, 1]$ at $u = e$ and $[1/2, 3/5]$ elsewhere, so no single $F(e)$
equals $I^U$ while $\bigcup_{e \in A} F(e) = I^U$. -/
def canonicalIVFuzzySoftCoveringSpace : IVFuzzySoftCoveringSpace (Fin 3) (Fin 3) where
  F e := ⟨fun u ↦ if u = e then ⊤ else ivMid56⟩
  A := univ
  isCovering := by
    rw [isIVFuzzySoftCovering_def]
    intro u
    let G : Fin 3 → IVFuzzySet (Fin 3) := fun e ↦ ⟨fun v ↦ if v = e then ⊤ else ivMid56⟩
    have hu : G u ≤ ⨆ e ∈ (univ : Set (Fin 3)), G e := le_iSup₂_of_le u (mem_univ u) le_rfl
    have htop : (⊤ : IntervalValue) ≤ G u u := by simp [G]
    exact le_trans htop (hu u)

/-- Concrete `IVFuzzySoftSet (Fin 3) (Fin 3)` witness with non-singleton interval grades. -/
def canonicalIVFuzzySoftSet : IVFuzzySoftSet (Fin 3) (Fin 3) where
  approx := thm416F

private lemma ivMid56_le_ivBeta68 : ivMid56 ≤ thm416CounterexampleSpace.beta :=
  ⟨by rw [← Subtype.coe_le_coe]; dsimp [ivMid56, thm416CounterexampleSpace, ivBeta68]; norm_num,
   by rw [← Subtype.coe_le_coe]; dsimp [ivMid56, thm416CounterexampleSpace, ivBeta68]; norm_num⟩

/-- **Intended-domain joint non-vacuity**: on the concrete 3-object, 3-parameter space
`thm416CounterexampleSpace`, the non-degenerate interval-valued fuzzy set `thm416CounterexampleX`
simultaneously satisfies the diagonal sandwich hypotheses of Theorems 4.2 (6)–(7), 4.8 (6)–(7),
4.11 (6)–(7), 4.14 (6)–(7), and 4.18 while remaining genuinely rough (non-definable) under the
1st-kind fuzzy approximation (`IsFuzzyRough1`), and `{0}` is genuinely rough under the 1st-kind
crisp approximation (`IsCrispRough1`) on the re-thresholded space at $\beta_1 = [1/2, 3/5]$. -/
theorem intendedDomain_nonvacuity :
    (∀ x : Fin 3,
      ivCompl (thm416CounterexampleSpace.fuzzyNbhd x) x ≤ thm416CounterexampleX x ∧
        thm416CounterexampleX x ≤ thm416CounterexampleSpace.fuzzyNbhd x x) ∧
      (∀ x : Fin 3,
        ivCompl (thm416CounterexampleSpace.fuzzyComplNbhd x) x ≤ thm416CounterexampleX x ∧
          thm416CounterexampleX x ≤ thm416CounterexampleSpace.fuzzyComplNbhd x x) ∧
      (∀ x : Fin 3,
        ivCompl (thm416CounterexampleSpace.fuzzyNbhd x ⊓
            thm416CounterexampleSpace.fuzzyComplNbhd x) x ≤ thm416CounterexampleX x ∧
          thm416CounterexampleX x ≤
            (thm416CounterexampleSpace.fuzzyNbhd x ⊓
              thm416CounterexampleSpace.fuzzyComplNbhd x) x) ∧
      (∀ x : Fin 3,
        ivCompl (thm416CounterexampleSpace.fuzzyNbhd x ⊔
            thm416CounterexampleSpace.fuzzyComplNbhd x) x ≤ thm416CounterexampleX x ∧
          thm416CounterexampleX x ≤
            (thm416CounterexampleSpace.fuzzyNbhd x ⊔
              thm416CounterexampleSpace.fuzzyComplNbhd x) x) ∧
      thm416CounterexampleSpace.IsFuzzyRough1 thm416CounterexampleX ∧
      ∃ T' : IVFuzzySoftBetaCoveringSpace (Fin 3) (Fin 3),
        T'.IsCrispRough1 ({0} : Set (Fin 3)) := by
  have h1 := thm416CounterexampleX_sandwich
  have h2 : ∀ x : Fin 3,
      ivCompl (thm416CounterexampleSpace.fuzzyComplNbhd x) x ≤ thm416CounterexampleX x ∧
        thm416CounterexampleX x ≤ thm416CounterexampleSpace.fuzzyComplNbhd x x := by
    intro x
    simpa [IVFuzzySoftBetaCoveringSpace.fuzzyComplNbhd_apply] using h1 x
  have h3 : ∀ x : Fin 3,
      ivCompl (thm416CounterexampleSpace.fuzzyNbhd x ⊓
          thm416CounterexampleSpace.fuzzyComplNbhd x) x ≤ thm416CounterexampleX x ∧
        thm416CounterexampleX x ≤
          (thm416CounterexampleSpace.fuzzyNbhd x ⊓
            thm416CounterexampleSpace.fuzzyComplNbhd x) x := by
    intro x
    have heq : (thm416CounterexampleSpace.fuzzyNbhd x ⊓
        thm416CounterexampleSpace.fuzzyComplNbhd x) x =
        thm416CounterexampleSpace.fuzzyNbhd x x := by
      simp [IVFuzzySoftBetaCoveringSpace.fuzzyComplNbhd_apply]
    have hc : ivCompl (thm416CounterexampleSpace.fuzzyNbhd x ⊓
        thm416CounterexampleSpace.fuzzyComplNbhd x) x =
        ivCompl (thm416CounterexampleSpace.fuzzyNbhd x) x :=
      congrArg IntervalTruth.unitCompl heq
    rw [hc, heq]
    exact h1 x
  have h4 : ∀ x : Fin 3,
      ivCompl (thm416CounterexampleSpace.fuzzyNbhd x ⊔
          thm416CounterexampleSpace.fuzzyComplNbhd x) x ≤ thm416CounterexampleX x ∧
        thm416CounterexampleX x ≤
          (thm416CounterexampleSpace.fuzzyNbhd x ⊔
            thm416CounterexampleSpace.fuzzyComplNbhd x) x := by
    intro x
    have heq : (thm416CounterexampleSpace.fuzzyNbhd x ⊔
        thm416CounterexampleSpace.fuzzyComplNbhd x) x =
        thm416CounterexampleSpace.fuzzyNbhd x x := by
      simp [IVFuzzySoftBetaCoveringSpace.fuzzyComplNbhd_apply]
    have hc : ivCompl (thm416CounterexampleSpace.fuzzyNbhd x ⊔
        thm416CounterexampleSpace.fuzzyComplNbhd x) x =
        ivCompl (thm416CounterexampleSpace.fuzzyNbhd x) x :=
      congrArg IntervalTruth.unitCompl heq
    rw [hc, heq]
    exact h1 x
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [thm416CounterexampleSpace.isFuzzyRough1_iff]
    intro heq
    have hsand := thm416CounterexampleSpace.fuzzyApprox1_sandwich h1
    have hxeq : thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX =
        thm416CounterexampleX := le_antisymm (heq ▸ hsand.1) hsand.2
    have hu1 : ivMid56 ≤ thm416CounterexampleSpace.fuzzyUpper1 thm416CounterexampleX 0 := by
      rw [IVFuzzySoftBetaCoveringSpace.fuzzyUpper1_apply]
      refine le_iSup_of_le (1 : Fin 3) ?_
      rw [thm416_fuzzyNbhd_eq 0]
      exact le_inf le_rfl le_rfl
    rw [hxeq] at hu1
    have hval : ((1 : ℝ) / 2) ≤ 1 / 5 := Subtype.coe_le_coe.mp hu1.1
    norm_num at hval
  · let T' := thm416CounterexampleSpace.ofBetaLE ivMid56_le_ivBeta68
    refine ⟨T', ?_⟩
    rw [T'.isCrispRough1_iff]
    intro heq
    have h0mem : (0 : Fin 3) ∈ T'.softNbhd 2 := by
      rw [T'.mem_softNbhd_iff, T'.le_fuzzyNbhd_apply_iff]
      intro e _ hβ
      dsimp only [T'] at hβ ⊢
      rw [IVFuzzySoftBetaCoveringSpace.ofBetaLE_beta,
        IVFuzzySoftBetaCoveringSpace.ofBetaLE_F] at hβ ⊢
      fin_cases e
      · exfalso; have hval : ((1 : ℝ) / 2) ≤ 0 := Subtype.coe_le_coe.mp hβ.1; norm_num at hval
      · exfalso; have hval : ((1 : ℝ) / 2) ≤ 0 := Subtype.coe_le_coe.mp hβ.1; norm_num at hval
      · exact le_rfl
    have h2up : (2 : Fin 3) ∈ T'.crispUpper1 ({0} : Set (Fin 3)) :=
      T'.mem_crispUpper1_iff.mpr ⟨0, h0mem, mem_singleton 0⟩
    have h2low : (2 : Fin 3) ∈ T'.crispLower1 ({0} : Set (Fin 3)) := heq.symm ▸ h2up
    have h2eq0 : (2 : Fin 3) = 0 :=
      mem_singleton_iff.mp ((T'.crispApprox1_sandwich {0}).1 h2low)
    exact absurd h2eq0 (by decide)

end Papers.arxiv_2404_07230

end
