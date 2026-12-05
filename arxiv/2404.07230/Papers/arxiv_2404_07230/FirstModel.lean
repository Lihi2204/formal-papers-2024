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

public import Papers.arxiv_2404_07230.Neighborhoods

/-!
# First Kind of Interval-Valued Fuzzy Soft $\beta$-Covering Based Rough Sets

This module formalizes Subsection 4.1 (*The 1st kind of interval-valued fuzzy soft
$\beta$-coverings based fuzzy rough sets*) of Shizhan Lu, *"Interval-valued fuzzy soft
$\beta$-covering approximation spaces"* (`arXiv:2404.07230v1`):

1. **First-kind interval-valued fuzzy rough approximations (Definition 4.1 & Theorem 4.2)**:
lower and upper approximations $\widetilde{SA}_{-1}^{\beta}(X)$ and
   $\widetilde{SA}_{+1}^{\beta}(X)$, roughness/definability predicates, and all eight algebraic,
   De Morgan duality, monotonicity, and sandwich laws.
2. **First-kind crisp soft $\beta$-covering rough approximations (Definition 4.3,
   Theorem 4.4, & Theorem 4.5)**: lower and upper approximations
   $\overline{SA}_{-1}^{\beta}(X)$ and $\overline{SA}_{+1}^{\beta}(X)$, roughness/definability
   predicates, all seven crisp algebraic/duality/sandwich laws, and invariance under equality of
   soft $\beta$-neighborhoods across two IFS$\beta$CASs.

## Main declarations

- `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyLower1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyUpper1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.IsFuzzyRough1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.IsFuzzyDefinable1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyApprox1_properties`.
- `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispLower1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispUpper1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.IsCrispRough1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.IsCrispDefinable1`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispApprox1_properties`,
  `Papers.arxiv_2404_07230.crispApprox1_eq_of_softNbhd_eq`.

## Source correspondence

All anchors refer to `IntervalValuedSbetaCov.tex`
(`arXiv:2404.07230v1`):

- Definition 4.1 (`IntervalValuedSbetaCov.tex:438-453`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower1`, `IVFuzzySoftBetaCoveringSpace.fuzzyUpper1`,
  `IVFuzzySoftBetaCoveringSpace.IsFuzzyRough1`, `IVFuzzySoftBetaCoveringSpace.IsFuzzyDefinable1`.
- Theorem 4.2 (`\label{proada}`, `IntervalValuedSbetaCov.tex:459-533`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower1_univ`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper1_empty`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower1_compl`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper1_compl`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower1_inf`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper1_sup`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower1_mono`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper1_mono`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower1_sup_le`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyUpper1_inf_le`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox1_sandwich`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox1_iterated_sandwich`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox1_sup_inf_of_le`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox1_properties`.
- Definition 4.3 (`\label{defcla1}`, `IntervalValuedSbetaCov.tex:538-543`):
  `IVFuzzySoftBetaCoveringSpace.crispLower1`, `IVFuzzySoftBetaCoveringSpace.crispUpper1`,
  `IVFuzzySoftBetaCoveringSpace.IsCrispRough1`, `IVFuzzySoftBetaCoveringSpace.IsCrispDefinable1`.
- Theorem 4.4 (`\label{proaddcla}`, `IntervalValuedSbetaCov.tex:548-609`):
  `IVFuzzySoftBetaCoveringSpace.crispLower1_empty`,
  `IVFuzzySoftBetaCoveringSpace.crispLower1_univ`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper1_empty`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper1_univ`,
  `IVFuzzySoftBetaCoveringSpace.crispLower1_mono`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper1_mono`,
  `IVFuzzySoftBetaCoveringSpace.crispLower1_union_subset`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper1_inter_subset`,
  `IVFuzzySoftBetaCoveringSpace.crispLower1_inter`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper1_union`,
  `IVFuzzySoftBetaCoveringSpace.crispLower1_compl`,
  `IVFuzzySoftBetaCoveringSpace.crispUpper1_compl`,
  `IVFuzzySoftBetaCoveringSpace.crispApprox1_sandwich`,
  `IVFuzzySoftBetaCoveringSpace.crispApprox1_properties`.
- Theorem 4.5 (`IntervalValuedSbetaCov.tex:615-624`): `crispApprox1_eq_of_softNbhd_eq`.

## Formalization Notes

None in this module (Theorem 4.2 (2) holds over any universe $U$, finite or infinite, by complete
De Morgan duality on `IntervalValue`, generalizing the finite-induction proof sketch in
`IntervalValuedSbetaCov.tex:484-497`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07230

open Set unitInterval FuzzySet

namespace IVFuzzySoftBetaCoveringSpace

variable {U E : Type*}

/-! ### Section 4.1: First-kind interval-valued fuzzy rough approximations -/

/-- **Definition 4.1 (lower)**: 1st-kind lower approximation
$\widetilde{SA}_{-1}^{\beta}(X)(x) = \bigwedge_{y \in U} \{(\widetilde{SN}_x^{\beta})^c(y)
\vee X(y)\}$ of $X \in IF(U)$ in $(U, F, A)_{\beta}$. -/
noncomputable def fuzzyLower1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ X y⟩

lemma fuzzyLower1_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyLower1 X = ⟨fun x ↦ ⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ X y⟩ := by rfl

@[simp, grind =]
lemma fuzzyLower1_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyLower1 X x = ⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ X y := by rfl

/-- **Definition 4.1 (upper)**: 1st-kind upper approximation
$\widetilde{SA}_{+1}^{\beta}(X)(x) = \bigvee_{y \in U} \{\widetilde{SN}_x^{\beta}(y)
\wedge X(y)\}$ of $X \in IF(U)$ in $(U, F, A)_{\beta}$. -/
noncomputable def fuzzyUpper1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨆ y : U, T.fuzzyNbhd x y ⊓ X y⟩

lemma fuzzyUpper1_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyUpper1 X = ⟨fun x ↦ ⨆ y : U, T.fuzzyNbhd x y ⊓ X y⟩ := by rfl

@[simp, grind =]
lemma fuzzyUpper1_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyUpper1 X x = ⨆ y : U, T.fuzzyNbhd x y ⊓ X y := by rfl

/-- **Definition 4.1 (rough)**: $X \in IF(U)$ is a 1st-type interval-valued fuzzy rough set when
$\widetilde{SA}_{-1}^{\beta}(X) \neq \widetilde{SA}_{+1}^{\beta}(X)$. -/
def IsFuzzyRough1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower1 X ≠ T.fuzzyUpper1 X

@[simp, grind =]
lemma isFuzzyRough1_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyRough1 X ↔ T.fuzzyLower1 X ≠ T.fuzzyUpper1 X := by rfl

/-- **Definition 4.1 (definable)**: $X \in IF(U)$ is 1st-type interval-valued fuzzy definable when
$\widetilde{SA}_{-1}^{\beta}(X) = \widetilde{SA}_{+1}^{\beta}(X)$. -/
def IsFuzzyDefinable1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower1 X = T.fuzzyUpper1 X

@[simp, grind =]
lemma isFuzzyDefinable1_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyDefinable1 X ↔ T.fuzzyLower1 X = T.fuzzyUpper1 X := by rfl

/-- **Theorem 4.2 (1a)**: $\widetilde{SA}_{-1}^{\beta}(I^U) = I^U$. -/
@[simp, grind =]
theorem fuzzyLower1_univ (T : IVFuzzySoftBetaCoveringSpace U E) :
    T.fuzzyLower1 (ivUniv U) = ivUniv U := by
  apply LFuzzySet.ext
  funext x
  change (⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ ⊤) = ⊤
  simp

/-- **Theorem 4.2 (1b)**: $\widetilde{SA}_{+1}^{\beta}(I^{\emptyset}) =
I^{\emptyset}$. -/
@[simp, grind =]
theorem fuzzyUpper1_empty (T : IVFuzzySoftBetaCoveringSpace U E) :
    T.fuzzyUpper1 (ivEmpty U) = ivEmpty U := by
  apply LFuzzySet.ext
  funext x
  change (⨆ y : U, T.fuzzyNbhd x y ⊓ ⊥) = ⊥
  simp

/-- **Theorem 4.2 (2a)**:
$\widetilde{SA}_{-1}^{\beta}(X^c) = (\widetilde{SA}_{+1}^{\beta}(X))^c$. -/
theorem fuzzyLower1_compl (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyLower1 (ivCompl X) = ivCompl (T.fuzzyUpper1 X) := by
  apply LFuzzySet.ext
  funext x
  change (⨅ y : U, IntervalTruth.unitCompl (T.fuzzyNbhd x y) ⊔ IntervalTruth.unitCompl (X y)) =
    IntervalTruth.unitCompl (⨆ y : U, T.fuzzyNbhd x y ⊓ X y)
  rw [IntervalTruth.unitCompl_iSup]
  exact iInf_congr fun y ↦ (IntervalTruth.unitCompl_inf (T.fuzzyNbhd x y) (X y)).symm

/-- **Theorem 4.2 (2b)**:
$\widetilde{SA}_{+1}^{\beta}(X^c) = (\widetilde{SA}_{-1}^{\beta}(X))^c$. -/
theorem fuzzyUpper1_compl (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyUpper1 (ivCompl X) = ivCompl (T.fuzzyLower1 X) := by
  apply LFuzzySet.ext
  funext x
  change (⨆ y : U, T.fuzzyNbhd x y ⊓ IntervalTruth.unitCompl (X y)) =
    IntervalTruth.unitCompl (⨅ y : U, IntervalTruth.unitCompl (T.fuzzyNbhd x y) ⊔ X y)
  rw [IntervalTruth.unitCompl_iInf]
  refine iSup_congr fun y ↦ ?_
  rw [IntervalTruth.unitCompl_sup, IntervalTruth.unitCompl_unitCompl]

/-- **Theorem 4.2 (3a)**:
$\widetilde{SA}_{-1}^{\beta}(X \cap Y) = \widetilde{SA}_{-1}^{\beta}(X) \cap
\widetilde{SA}_{-1}^{\beta}(Y)$. -/
theorem fuzzyLower1_inf (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    T.fuzzyLower1 (X ⊓ Y) = T.fuzzyLower1 X ⊓ T.fuzzyLower1 Y := by
  apply LFuzzySet.ext
  funext x
  change (⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ (X y ⊓ Y y)) =
    (⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ X y) ⊓ (⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ Y y)
  simp_rw [sup_inf_left, iInf_inf_eq]

/-- **Theorem 4.2 (3b)**:
$\widetilde{SA}_{+1}^{\beta}(X \cup Y) = \widetilde{SA}_{+1}^{\beta}(X) \cup
\widetilde{SA}_{+1}^{\beta}(Y)$. -/
theorem fuzzyUpper1_sup (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    T.fuzzyUpper1 (X ⊔ Y) = T.fuzzyUpper1 X ⊔ T.fuzzyUpper1 Y := by
  apply LFuzzySet.ext
  funext x
  change (⨆ y : U, T.fuzzyNbhd x y ⊓ (X y ⊔ Y y)) =
    (⨆ y : U, T.fuzzyNbhd x y ⊓ X y) ⊔ (⨆ y : U, T.fuzzyNbhd x y ⊓ Y y)
  simp_rw [inf_sup_left, iSup_sup_eq]

/-- **Theorem 4.2 (4a)**: $X \subseteq Y \implies
\widetilde{SA}_{-1}^{\beta}(X) \subseteq \widetilde{SA}_{-1}^{\beta}(Y)$. -/
theorem fuzzyLower1_mono (T : IVFuzzySoftBetaCoveringSpace U E) {X Y : IVFuzzySet U}
    (hXY : X ≤ Y) : T.fuzzyLower1 X ≤ T.fuzzyLower1 Y :=
  fun _ ↦ iInf_mono fun y ↦ sup_le_sup_left (hXY y) _

/-- **Theorem 4.2 (4b)**: $X \subseteq Y \implies
\widetilde{SA}_{+1}^{\beta}(X) \subseteq \widetilde{SA}_{+1}^{\beta}(Y)$. -/
theorem fuzzyUpper1_mono (T : IVFuzzySoftBetaCoveringSpace U E) {X Y : IVFuzzySet U}
    (hXY : X ≤ Y) : T.fuzzyUpper1 X ≤ T.fuzzyUpper1 Y :=
  fun _ ↦ iSup_mono fun y ↦ inf_le_inf_left _ (hXY y)

/-- **Theorem 4.2 (5a)**:
$\widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-1}^{\beta}(Y) \subseteq
\widetilde{SA}_{-1}^{\beta}(X \cup Y)$. -/
theorem fuzzyLower1_sup_le (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    T.fuzzyLower1 X ⊔ T.fuzzyLower1 Y ≤ T.fuzzyLower1 (X ⊔ Y) :=
  sup_le (T.fuzzyLower1_mono le_sup_left) (T.fuzzyLower1_mono le_sup_right)

/-- **Theorem 4.2 (5b)**:
$\widetilde{SA}_{+1}^{\beta}(X \cap Y) \subseteq
\widetilde{SA}_{+1}^{\beta}(X) \cap \widetilde{SA}_{+1}^{\beta}(Y)$. -/
theorem fuzzyUpper1_inf_le (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    T.fuzzyUpper1 (X ⊓ Y) ≤ T.fuzzyUpper1 X ⊓ T.fuzzyUpper1 Y :=
  le_inf (T.fuzzyUpper1_mono inf_le_left) (T.fuzzyUpper1_mono inf_le_right)

/-- **Theorem 4.2 (6)**: If $(\widetilde{SN}_x^{\beta})^c(x) \le X(x) \le
\widetilde{SN}_x^{\beta}(x)$ for all $x \in U$, then
$\widetilde{SA}_{-1}^{\beta}(X) \subseteq X \subseteq \widetilde{SA}_{+1}^{\beta}(X)$. -/
theorem fuzzyApprox1_sandwich (T : IVFuzzySoftBetaCoveringSpace U E) {X : IVFuzzySet U}
    (hX : ∀ x : U, ivCompl (T.fuzzyNbhd x) x ≤ X x ∧ X x ≤ T.fuzzyNbhd x x) :
    T.fuzzyLower1 X ≤ X ∧ X ≤ T.fuzzyUpper1 X := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · calc
      (T.fuzzyLower1 X) x ≤ ivCompl (T.fuzzyNbhd x) x ⊔ X x :=
        iInf_le (fun y : U ↦ ivCompl (T.fuzzyNbhd x) y ⊔ X y) x
      _ = X x := sup_eq_right.mpr (hX x).1
  · calc
      X x = T.fuzzyNbhd x x ⊓ X x := (inf_eq_right.mpr (hX x).2).symm
      _ ≤ (T.fuzzyUpper1 X) x := le_iSup (fun y : U ↦ T.fuzzyNbhd x y ⊓ X y) x

/-- **Theorem 4.2 (7)**: If $(\widetilde{SN}_x^{\beta})^c(x) \le X(x) \le
\widetilde{SN}_x^{\beta}(x)$ for all $x \in U$, then
$\widetilde{SA}_{-1}^{\beta}(\widetilde{SA}_{-1}^{\beta}(X)) \subseteq
\widetilde{SA}_{-1}^{\beta}(X) \subseteq X \subseteq \widetilde{SA}_{+1}^{\beta}(X) \subseteq
\widetilde{SA}_{+1}^{\beta}(\widetilde{SA}_{+1}^{\beta}(X))$. -/
theorem fuzzyApprox1_iterated_sandwich (T : IVFuzzySoftBetaCoveringSpace U E) {X : IVFuzzySet U}
    (hX : ∀ x : U, ivCompl (T.fuzzyNbhd x) x ≤ X x ∧ X x ≤ T.fuzzyNbhd x x) :
    T.fuzzyLower1 (T.fuzzyLower1 X) ≤ T.fuzzyLower1 X ∧
      T.fuzzyLower1 X ≤ X ∧
      X ≤ T.fuzzyUpper1 X ∧
      T.fuzzyUpper1 X ≤ T.fuzzyUpper1 (T.fuzzyUpper1 X) := by
  rcases T.fuzzyApprox1_sandwich hX with ⟨hL, hU⟩
  exact ⟨T.fuzzyLower1_mono hL, hL, hU, T.fuzzyUpper1_mono hU⟩

/-- **Theorem 4.2 (8)**: If $X \subseteq Y$, then
$\widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-1}^{\beta}(Y) =
\widetilde{SA}_{-1}^{\beta}(X \cup Y)$ and
$\widetilde{SA}_{+1}^{\beta}(X \cap Y) = \widetilde{SA}_{+1}^{\beta}(X) \cap
\widetilde{SA}_{+1}^{\beta}(Y)$. -/
theorem fuzzyApprox1_sup_inf_of_le (T : IVFuzzySoftBetaCoveringSpace U E) {X Y : IVFuzzySet U}
    (hXY : X ≤ Y) :
    T.fuzzyLower1 X ⊔ T.fuzzyLower1 Y = T.fuzzyLower1 (X ⊔ Y) ∧
      T.fuzzyUpper1 (X ⊓ Y) = T.fuzzyUpper1 X ⊓ T.fuzzyUpper1 Y := by
  constructor
  · rw [sup_eq_right.mpr hXY, sup_eq_right.mpr (T.fuzzyLower1_mono hXY)]
  · rw [inf_eq_left.mpr hXY, inf_eq_left.mpr (T.fuzzyUpper1_mono hXY)]

/-- **Theorem 4.2 (combined)**: All eight properties (1)–(8) of the 1st-kind
interval-valued fuzzy rough approximations $\widetilde{SA}_{-1}^{\beta}$ and
$\widetilde{SA}_{+1}^{\beta}$. -/
theorem fuzzyApprox1_properties (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    (T.fuzzyLower1 (ivUniv U) = ivUniv U ∧ T.fuzzyUpper1 (ivEmpty U) = ivEmpty U) ∧
      (T.fuzzyLower1 (ivCompl X) = ivCompl (T.fuzzyUpper1 X) ∧
        T.fuzzyUpper1 (ivCompl X) = ivCompl (T.fuzzyLower1 X)) ∧
      (T.fuzzyLower1 (X ⊓ Y) = T.fuzzyLower1 X ⊓ T.fuzzyLower1 Y ∧
        T.fuzzyUpper1 (X ⊔ Y) = T.fuzzyUpper1 X ⊔ T.fuzzyUpper1 Y) ∧
      (X ≤ Y → T.fuzzyLower1 X ≤ T.fuzzyLower1 Y ∧ T.fuzzyUpper1 X ≤ T.fuzzyUpper1 Y) ∧
      (T.fuzzyLower1 X ⊔ T.fuzzyLower1 Y ≤ T.fuzzyLower1 (X ⊔ Y) ∧
        T.fuzzyUpper1 (X ⊓ Y) ≤ T.fuzzyUpper1 X ⊓ T.fuzzyUpper1 Y) ∧
      ((∀ x : U, ivCompl (T.fuzzyNbhd x) x ≤ X x ∧ X x ≤ T.fuzzyNbhd x x) →
        T.fuzzyLower1 X ≤ X ∧ X ≤ T.fuzzyUpper1 X) ∧
      ((∀ x : U, ivCompl (T.fuzzyNbhd x) x ≤ X x ∧ X x ≤ T.fuzzyNbhd x x) →
        T.fuzzyLower1 (T.fuzzyLower1 X) ≤ T.fuzzyLower1 X ∧
          T.fuzzyLower1 X ≤ X ∧
          X ≤ T.fuzzyUpper1 X ∧
          T.fuzzyUpper1 X ≤ T.fuzzyUpper1 (T.fuzzyUpper1 X)) ∧
      (X ≤ Y →
        T.fuzzyLower1 X ⊔ T.fuzzyLower1 Y = T.fuzzyLower1 (X ⊔ Y) ∧
          T.fuzzyUpper1 (X ⊓ Y) = T.fuzzyUpper1 X ⊓ T.fuzzyUpper1 Y) :=
  ⟨⟨T.fuzzyLower1_univ, T.fuzzyUpper1_empty⟩,
    ⟨T.fuzzyLower1_compl X, T.fuzzyUpper1_compl X⟩,
    ⟨T.fuzzyLower1_inf X Y, T.fuzzyUpper1_sup X Y⟩,
    fun hXY ↦ ⟨T.fuzzyLower1_mono hXY, T.fuzzyUpper1_mono hXY⟩,
    ⟨T.fuzzyLower1_sup_le X Y, T.fuzzyUpper1_inf_le X Y⟩,
    T.fuzzyApprox1_sandwich,
    T.fuzzyApprox1_iterated_sandwich,
    T.fuzzyApprox1_sup_inf_of_le⟩

/-! ### Section 4.1: First-kind crisp soft $\beta$-covering rough approximations -/

/-- **Definition 4.3 (lower)**: 1st-kind crisp lower approximation
$\overline{SA}_{-1}^{\beta}(X) = \{x \in U : \overline{SN}_x^{\beta} \subseteq X\}$. -/
def crispLower1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | T.softNbhd x ⊆ X}

lemma crispLower1_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower1 X = {x : U | T.softNbhd x ⊆ X} := by rfl

@[simp, grind =]
lemma mem_crispLower1_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispLower1 X ↔ T.softNbhd x ⊆ X := by rfl

/-- **Definition 4.3 (upper)**: 1st-kind crisp upper approximation
$\overline{SA}_{+1}^{\beta}(X) = \{x \in U : \overline{SN}_x^{\beta} \cap X \neq \emptyset\}$. -/
def crispUpper1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | (T.softNbhd x ∩ X).Nonempty}

lemma crispUpper1_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper1 X = {x : U | (T.softNbhd x ∩ X).Nonempty} := by rfl

@[simp, grind =]
lemma mem_crispUpper1_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispUpper1 X ↔ (T.softNbhd x ∩ X).Nonempty := by rfl

/-- **Definition 4.3 (rough)**: $X \subseteq U$ is a 1st-type soft
$\beta$-covering rough set when $\overline{SA}_{-1}^{\beta}(X) \neq
\overline{SA}_{+1}^{\beta}(X)$. -/
def IsCrispRough1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower1 X ≠ T.crispUpper1 X

@[simp, grind =]
lemma isCrispRough1_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispRough1 X ↔ T.crispLower1 X ≠ T.crispUpper1 X := by rfl

/-- **Definition 4.3 (definable)**: $X \subseteq U$ is 1st-type definable when
$\overline{SA}_{-1}^{\beta}(X) = \overline{SA}_{+1}^{\beta}(X)$. -/
def IsCrispDefinable1 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower1 X = T.crispUpper1 X

@[simp, grind =]
lemma isCrispDefinable1_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispDefinable1 X ↔ T.crispLower1 X = T.crispUpper1 X := by rfl

/-- **Theorem 4.4 (1a)**: $\overline{SA}_{-1}^{\beta}(\emptyset) =
\emptyset$. -/
@[simp, grind =]
theorem crispLower1_empty (T : IVFuzzySoftBetaCoveringSpace U E) :
    T.crispLower1 ∅ = ∅ := by
  ext x
  simp only [mem_crispLower1_iff, subset_empty_iff, mem_empty_iff_false, iff_false]
  exact Set.Nonempty.ne_empty ⟨x, T.self_mem_softNbhd x⟩

/-- **Theorem 4.4 (1b)**: $\overline{SA}_{-1}^{\beta}(U) = U$. -/
@[simp, grind =]
theorem crispLower1_univ (T : IVFuzzySoftBetaCoveringSpace U E) :
    T.crispLower1 univ = univ := by
  ext x; simp

/-- **Theorem 4.4 (2a)**: $\overline{SA}_{+1}^{\beta}(\emptyset) =
\emptyset$. -/
@[simp, grind =]
theorem crispUpper1_empty (T : IVFuzzySoftBetaCoveringSpace U E) :
    T.crispUpper1 ∅ = ∅ := by
  ext x; simp

/-- **Theorem 4.4 (2b)**: $\overline{SA}_{+1}^{\beta}(U) = U$. -/
@[simp, grind =]
theorem crispUpper1_univ (T : IVFuzzySoftBetaCoveringSpace U E) :
    T.crispUpper1 univ = univ := by
  ext x
  simp only [mem_crispUpper1_iff, inter_univ, mem_univ, iff_true]
  exact ⟨x, T.self_mem_softNbhd x⟩

/-- **Theorem 4.4 (3a)**: $X \subseteq Y \implies
\overline{SA}_{-1}^{\beta}(X) \subseteq \overline{SA}_{-1}^{\beta}(Y)$. -/
theorem crispLower1_mono (T : IVFuzzySoftBetaCoveringSpace U E) {X Y : Set U} (hXY : X ⊆ Y) :
    T.crispLower1 X ⊆ T.crispLower1 Y :=
  fun _ hx ↦ hx.trans hXY

/-- **Theorem 4.4 (3b)**: $X \subseteq Y \implies
\overline{SA}_{+1}^{\beta}(X) \subseteq \overline{SA}_{+1}^{\beta}(Y)$. -/
theorem crispUpper1_mono (T : IVFuzzySoftBetaCoveringSpace U E) {X Y : Set U} (hXY : X ⊆ Y) :
    T.crispUpper1 X ⊆ T.crispUpper1 Y :=
  fun _ ⟨y, hyN, hyX⟩ ↦ ⟨y, hyN, hXY hyX⟩

/-- **Theorem 4.4 (4a)**:
$\overline{SA}_{-1}^{\beta}(X) \cup \overline{SA}_{-1}^{\beta}(Y) \subseteq
\overline{SA}_{-1}^{\beta}(X \cup Y)$. -/
theorem crispLower1_union_subset (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : Set U) :
    T.crispLower1 X ∪ T.crispLower1 Y ⊆ T.crispLower1 (X ∪ Y) :=
  union_subset (T.crispLower1_mono subset_union_left) (T.crispLower1_mono subset_union_right)

/-- **Theorem 4.4 (4b)**:
$\overline{SA}_{+1}^{\beta}(X \cap Y) \subseteq
\overline{SA}_{+1}^{\beta}(X) \cap \overline{SA}_{+1}^{\beta}(Y)$. -/
theorem crispUpper1_inter_subset (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : Set U) :
    T.crispUpper1 (X ∩ Y) ⊆ T.crispUpper1 X ∩ T.crispUpper1 Y :=
  subset_inter (T.crispUpper1_mono inter_subset_left) (T.crispUpper1_mono inter_subset_right)

/-- **Theorem 4.4 (5a)**:
$\overline{SA}_{-1}^{\beta}(X) \cap \overline{SA}_{-1}^{\beta}(Y) =
\overline{SA}_{-1}^{\beta}(X \cap Y)$. -/
theorem crispLower1_inter (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : Set U) :
    T.crispLower1 X ∩ T.crispLower1 Y = T.crispLower1 (X ∩ Y) := by
  ext x
  simp [subset_inter_iff]

/-- **Theorem 4.4 (5b)**:
$\overline{SA}_{+1}^{\beta}(X \cup Y) =
\overline{SA}_{+1}^{\beta}(X) \cup \overline{SA}_{+1}^{\beta}(Y)$. -/
theorem crispUpper1_union (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : Set U) :
    T.crispUpper1 (X ∪ Y) = T.crispUpper1 X ∪ T.crispUpper1 Y := by
  ext x
  simp [inter_union_distrib_left, union_nonempty]

/-- **Theorem 4.4 (6a)**:
$\overline{SA}_{-1}^{\beta}(X^c) = (\overline{SA}_{+1}^{\beta}(X))^c$. -/
theorem crispLower1_compl (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower1 Xᶜ = (T.crispUpper1 X)ᶜ := by
  ext x
  simp [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]

/-- **Theorem 4.4 (6b)**:
$\overline{SA}_{+1}^{\beta}(X^c) = (\overline{SA}_{-1}^{\beta}(X))^c$. -/
theorem crispUpper1_compl (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper1 Xᶜ = (T.crispLower1 X)ᶜ := by
  ext x
  simp [not_subset, Set.Nonempty, mem_inter_iff, mem_compl_iff]

/-- **Theorem 4.4 (7)**:
$\overline{SA}_{-1}^{\beta}(X) \subseteq X \subseteq \overline{SA}_{+1}^{\beta}(X)$. -/
theorem crispApprox1_sandwich (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower1 X ⊆ X ∧ X ⊆ T.crispUpper1 X :=
  ⟨fun x hx ↦ hx (T.self_mem_softNbhd x),
    fun x hx ↦ ⟨x, T.self_mem_softNbhd x, hx⟩⟩

/-- **Theorem 4.4 (combined)**: All seven properties (1)–(7) of the 1st-kind
crisp rough approximations $\overline{SA}_{-1}^{\beta}$ and $\overline{SA}_{+1}^{\beta}$. -/
theorem crispApprox1_properties (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : Set U) :
    (T.crispLower1 ∅ = ∅ ∧ T.crispLower1 univ = univ) ∧
      (T.crispUpper1 ∅ = ∅ ∧ T.crispUpper1 univ = univ) ∧
      (X ⊆ Y → T.crispLower1 X ⊆ T.crispLower1 Y ∧ T.crispUpper1 X ⊆ T.crispUpper1 Y) ∧
      (T.crispLower1 X ∪ T.crispLower1 Y ⊆ T.crispLower1 (X ∪ Y) ∧
        T.crispUpper1 (X ∩ Y) ⊆ T.crispUpper1 X ∩ T.crispUpper1 Y) ∧
      (T.crispLower1 X ∩ T.crispLower1 Y = T.crispLower1 (X ∩ Y) ∧
        T.crispUpper1 (X ∪ Y) = T.crispUpper1 X ∪ T.crispUpper1 Y) ∧
      (T.crispLower1 Xᶜ = (T.crispUpper1 X)ᶜ ∧ T.crispUpper1 Xᶜ = (T.crispLower1 X)ᶜ) ∧
      (T.crispLower1 X ⊆ X ∧ X ⊆ T.crispUpper1 X) :=
  ⟨⟨T.crispLower1_empty, T.crispLower1_univ⟩,
    ⟨T.crispUpper1_empty, T.crispUpper1_univ⟩,
    fun hXY ↦ ⟨T.crispLower1_mono hXY, T.crispUpper1_mono hXY⟩,
    ⟨T.crispLower1_union_subset X Y, T.crispUpper1_inter_subset X Y⟩,
    ⟨T.crispLower1_inter X Y, T.crispUpper1_union X Y⟩,
    ⟨T.crispLower1_compl X, T.crispUpper1_compl X⟩,
    T.crispApprox1_sandwich X⟩

end IVFuzzySoftBetaCoveringSpace

/-- **Theorem 4.5** (`IntervalValuedSbetaCov.tex:615-624`): In two IFS$\beta$CASs $T_1$ and $T_2$
over $U$ (such as $T_1 = (U, F, A)_{\beta}$ and $T_2 = (U, F, B)_{\beta}$), if
$\overline{SN}_x^{1\beta} = \overline{SN}_x^{2\beta}$ for all $x \in U$, then
$\overline{SA}_{-1}^{1\beta}(X) = \overline{SA}_{-1}^{2\beta}(X)$ and
$\overline{SA}_{+1}^{1\beta}(X) = \overline{SA}_{+1}^{2\beta}(X)$. -/
theorem crispApprox1_eq_of_softNbhd_eq {U E₁ E₂ : Type*}
    (T₁ : IVFuzzySoftBetaCoveringSpace U E₁) (T₂ : IVFuzzySoftBetaCoveringSpace U E₂)
    (hN : ∀ x : U, T₁.softNbhd x = T₂.softNbhd x) (X : Set U) :
    T₁.crispLower1 X = T₂.crispLower1 X ∧ T₁.crispUpper1 X = T₂.crispUpper1 X := by
  constructor <;> ext x <;> simp [hN x]

end Papers.arxiv_2404_07230

end
