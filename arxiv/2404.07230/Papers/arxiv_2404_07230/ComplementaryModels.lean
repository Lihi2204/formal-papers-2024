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

public import Papers.arxiv_2404_07230.FirstModel

/-!
# Complementary Neighborhoods and the 2nd, 3rd, and 4th Rough Approximation Models

This module formalizes Subsections 4.2–4.4 of Shizhan Lu, *"Interval-valued fuzzy soft
$\beta$-covering approximation spaces"* (`arXiv:2404.07230v1`):

1. **Second kind (Section 4.2)**: complementary neighborhoods $\widetilde{SM}_x^{\beta}$ and
$\overline{SM}_x^{\beta}$, 2nd-kind fuzzy rough approximations
   $\widetilde{SA}_{-2}^{\beta}$ and $\widetilde{SA}_{+2}^{\beta}$ (Definition 4.7), Theorem 4.8,
   and 2nd-kind crisp rough approximations $\overline{SA}_{-2}^{\beta}$ and
   $\overline{SA}_{+2}^{\beta}$ (Definition 4.9).
2. **Third kind (Section 4.3)**: 3rd-kind fuzzy rough approximations $\widetilde{SA}_{-3}^{\beta}$
   and $\widetilde{SA}_{+3}^{\beta}$ (Definition 4.10), Theorem 4.11, and 3rd-kind crisp rough
   approximations $\overline{SA}_{-3}^{\beta}$ and $\overline{SA}_{+3}^{\beta}$ (Definition 4.12).
3. **Fourth kind (Section 4.4)**: 4th-kind fuzzy rough approximations $\widetilde{SA}_{-4}^{\beta}$
   and $\widetilde{SA}_{+4}^{\beta}$ (Definition 4.13), Theorem 4.14, and 4th-kind crisp rough
   approximations $\overline{SA}_{-4}^{\beta}$ and $\overline{SA}_{+4}^{\beta}$ (Definition 4.15).

## Main declarations

- `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyComplNbhd`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.softComplNbhd`.
- `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyLower2`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyUpper2`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyApprox2_properties`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispLower2`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispUpper2`.
- `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyLower3`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyUpper3`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyApprox3_properties`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispLower3`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispUpper3`.
- `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyLower4`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyUpper4`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyApprox4_properties`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispLower4`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.crispUpper4`.

## Source correspondence

All anchors refer to `IntervalValuedSbetaCov.tex`
(`arXiv:2404.07230v1`):

- Definition 4.6 (`\label{defsm}`, `IntervalValuedSbetaCov.tex:629-632`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyComplNbhd`, `IVFuzzySoftBetaCoveringSpace.softComplNbhd`.
- Definition 4.7 (`IntervalValuedSbetaCov.tex:635-649`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower2`, `IVFuzzySoftBetaCoveringSpace.fuzzyUpper2`,
  `IVFuzzySoftBetaCoveringSpace.IsFuzzyRough2`, `IVFuzzySoftBetaCoveringSpace.IsFuzzyDefinable2`.
- Theorem 4.8 (`IntervalValuedSbetaCov.tex:651-670`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox2_properties`.
- Definition 4.9 (`\label{defcla2}`, `IntervalValuedSbetaCov.tex:673-678`):
  `IVFuzzySoftBetaCoveringSpace.crispLower2`, `IVFuzzySoftBetaCoveringSpace.crispUpper2`,
  `IVFuzzySoftBetaCoveringSpace.IsCrispRough2`, `IVFuzzySoftBetaCoveringSpace.IsCrispDefinable2`.
- Definition 4.10 (`IntervalValuedSbetaCov.tex:684-694`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower3`, `IVFuzzySoftBetaCoveringSpace.fuzzyUpper3`,
  `IVFuzzySoftBetaCoveringSpace.IsFuzzyRough3`, `IVFuzzySoftBetaCoveringSpace.IsFuzzyDefinable3`.
- Theorem 4.11 (`IntervalValuedSbetaCov.tex:697-716`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox3_properties`.
- Definition 4.12 (`\label{defcla3}`, `IntervalValuedSbetaCov.tex:719-724`):
  `IVFuzzySoftBetaCoveringSpace.crispLower3`, `IVFuzzySoftBetaCoveringSpace.crispUpper3`,
  `IVFuzzySoftBetaCoveringSpace.IsCrispRough3`, `IVFuzzySoftBetaCoveringSpace.IsCrispDefinable3`.
- Definition 4.13 (`IntervalValuedSbetaCov.tex:731-741`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyLower4`, `IVFuzzySoftBetaCoveringSpace.fuzzyUpper4`,
  `IVFuzzySoftBetaCoveringSpace.IsFuzzyRough4`, `IVFuzzySoftBetaCoveringSpace.IsFuzzyDefinable4`.
- Theorem 4.14 (`IntervalValuedSbetaCov.tex:744-763`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyApprox4_properties`.
- Definition 4.15 (`\label{defcla4}`, `IntervalValuedSbetaCov.tex:766-771`):
  `IVFuzzySoftBetaCoveringSpace.crispLower4`, `IVFuzzySoftBetaCoveringSpace.crispUpper4`,
  `IVFuzzySoftBetaCoveringSpace.IsCrispRough4`, `IVFuzzySoftBetaCoveringSpace.IsCrispDefinable4`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07230

open Set unitInterval FuzzySet

/-! ### Private general kernel lemmas for Theorems 4.8, 4.11, and 4.14 -/

private noncomputable def kernelLower {U : Type*} (K : U → IVFuzzySet U)
    (X : IVFuzzySet U) : IVFuzzySet U :=
  ⟨fun x ↦ ⨅ y : U, ivCompl (K x) y ⊔ X y⟩

private noncomputable def kernelUpper {U : Type*} (K : U → IVFuzzySet U)
    (X : IVFuzzySet U) : IVFuzzySet U :=
  ⟨fun x ↦ ⨆ y : U, K x y ⊓ X y⟩

private lemma kernelLower_univ {U : Type*} (K : U → IVFuzzySet U) :
    kernelLower K (ivUniv U) = ivUniv U := by
  apply LFuzzySet.ext
  funext x
  change (⨅ y : U, ivCompl (K x) y ⊔ ⊤) = ⊤
  simp

private lemma kernelUpper_empty {U : Type*} (K : U → IVFuzzySet U) :
    kernelUpper K (ivEmpty U) = ivEmpty U := by
  apply LFuzzySet.ext
  funext x
  change (⨆ y : U, K x y ⊓ ⊥) = ⊥
  simp

private lemma kernelLower_compl {U : Type*} (K : U → IVFuzzySet U) (X : IVFuzzySet U) :
    kernelLower K (ivCompl X) = ivCompl (kernelUpper K X) := by
  apply LFuzzySet.ext
  funext x
  change (⨅ y : U, IntervalTruth.unitCompl (K x y) ⊔ IntervalTruth.unitCompl (X y)) =
    IntervalTruth.unitCompl (⨆ y : U, K x y ⊓ X y)
  rw [IntervalTruth.unitCompl_iSup]
  exact iInf_congr fun y ↦ (IntervalTruth.unitCompl_inf (K x y) (X y)).symm

private lemma kernelUpper_compl {U : Type*} (K : U → IVFuzzySet U) (X : IVFuzzySet U) :
    kernelUpper K (ivCompl X) = ivCompl (kernelLower K X) := by
  apply LFuzzySet.ext
  funext x
  change (⨆ y : U, K x y ⊓ IntervalTruth.unitCompl (X y)) =
    IntervalTruth.unitCompl (⨅ y : U, IntervalTruth.unitCompl (K x y) ⊔ X y)
  rw [IntervalTruth.unitCompl_iInf]
  refine iSup_congr fun y ↦ ?_
  rw [IntervalTruth.unitCompl_sup, IntervalTruth.unitCompl_unitCompl]

private lemma kernelLower_inf {U : Type*} (K : U → IVFuzzySet U) (X Y : IVFuzzySet U) :
    kernelLower K (X ⊓ Y) = kernelLower K X ⊓ kernelLower K Y := by
  apply LFuzzySet.ext
  funext x
  change (⨅ y : U, ivCompl (K x) y ⊔ (X y ⊓ Y y)) =
    (⨅ y : U, ivCompl (K x) y ⊔ X y) ⊓ (⨅ y : U, ivCompl (K x) y ⊔ Y y)
  simp_rw [sup_inf_left, iInf_inf_eq]

private lemma kernelUpper_sup {U : Type*} (K : U → IVFuzzySet U) (X Y : IVFuzzySet U) :
    kernelUpper K (X ⊔ Y) = kernelUpper K X ⊔ kernelUpper K Y := by
  apply LFuzzySet.ext
  funext x
  change (⨆ y : U, K x y ⊓ (X y ⊔ Y y)) =
    (⨆ y : U, K x y ⊓ X y) ⊔ (⨆ y : U, K x y ⊓ Y y)
  simp_rw [inf_sup_left, iSup_sup_eq]

private lemma kernelLower_mono {U : Type*} (K : U → IVFuzzySet U) {X Y : IVFuzzySet U}
    (hXY : X ≤ Y) : kernelLower K X ≤ kernelLower K Y :=
  fun _ ↦ iInf_mono fun y ↦ sup_le_sup_left (hXY y) _

private lemma kernelUpper_mono {U : Type*} (K : U → IVFuzzySet U) {X Y : IVFuzzySet U}
    (hXY : X ≤ Y) : kernelUpper K X ≤ kernelUpper K Y :=
  fun _ ↦ iSup_mono fun y ↦ inf_le_inf_left _ (hXY y)

private lemma kernelLower_sup_le {U : Type*} (K : U → IVFuzzySet U) (X Y : IVFuzzySet U) :
    kernelLower K X ⊔ kernelLower K Y ≤ kernelLower K (X ⊔ Y) :=
  sup_le (kernelLower_mono K le_sup_left) (kernelLower_mono K le_sup_right)

private lemma kernelUpper_inf_le {U : Type*} (K : U → IVFuzzySet U) (X Y : IVFuzzySet U) :
    kernelUpper K (X ⊓ Y) ≤ kernelUpper K X ⊓ kernelUpper K Y :=
  le_inf (kernelUpper_mono K inf_le_left) (kernelUpper_mono K inf_le_right)

private lemma kernel_sandwich {U : Type*} (K : U → IVFuzzySet U) {X : IVFuzzySet U}
    (hX : ∀ x : U, ivCompl (K x) x ≤ X x ∧ X x ≤ K x x) :
    kernelLower K X ≤ X ∧ X ≤ kernelUpper K X := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · calc
      (kernelLower K X) x ≤ ivCompl (K x) x ⊔ X x :=
        iInf_le (fun y : U ↦ ivCompl (K x) y ⊔ X y) x
      _ = X x := sup_eq_right.mpr (hX x).1
  · calc
      X x = K x x ⊓ X x := (inf_eq_right.mpr (hX x).2).symm
      _ ≤ (kernelUpper K X) x := le_iSup (fun y : U ↦ K x y ⊓ X y) x

private lemma kernel_iterated_sandwich {U : Type*} (K : U → IVFuzzySet U) {X : IVFuzzySet U}
    (hX : ∀ x : U, ivCompl (K x) x ≤ X x ∧ X x ≤ K x x) :
    kernelLower K (kernelLower K X) ≤ kernelLower K X ∧
      kernelLower K X ≤ X ∧
      X ≤ kernelUpper K X ∧
      kernelUpper K X ≤ kernelUpper K (kernelUpper K X) := by
  rcases kernel_sandwich K hX with ⟨hL, hU⟩
  exact ⟨kernelLower_mono K hL, hL, hU, kernelUpper_mono K hU⟩

private lemma kernel_sup_inf_of_le {U : Type*} (K : U → IVFuzzySet U) {X Y : IVFuzzySet U}
    (hXY : X ≤ Y) :
    kernelLower K X ⊔ kernelLower K Y = kernelLower K (X ⊔ Y) ∧
      kernelUpper K (X ⊓ Y) = kernelUpper K X ⊓ kernelUpper K Y := by
  constructor
  · rw [sup_eq_right.mpr hXY, sup_eq_right.mpr (kernelLower_mono K hXY)]
  · rw [inf_eq_left.mpr hXY, inf_eq_left.mpr (kernelUpper_mono K hXY)]

namespace IVFuzzySoftBetaCoveringSpace

variable {U E : Type*}

/-! ### Section 4.2: The 2nd kind of interval-valued fuzzy soft $\beta$-covering rough sets -/

/-- **Definition 4.6**: Interval-valued fuzzy soft complementary
$\beta$-neighborhood $\widetilde{SM}_x^{\beta}$ of $x \in U$ in $(U, F, A)_{\beta}$, defined by
$\widetilde{SM}_x^{\beta}(y) = \widetilde{SN}_y^{\beta}(x)$. -/
noncomputable def fuzzyComplNbhd (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) : IVFuzzySet U :=
  ⟨fun y ↦ T.fuzzyNbhd y x⟩

lemma fuzzyComplNbhd_def (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) :
    T.fuzzyComplNbhd x = ⟨fun y ↦ T.fuzzyNbhd y x⟩ := by rfl

@[simp, grind =]
lemma fuzzyComplNbhd_apply (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    T.fuzzyComplNbhd x y = T.fuzzyNbhd y x := by rfl

lemma ivCompl_fuzzyComplNbhd_apply (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    ivCompl (T.fuzzyComplNbhd x) y = ivCompl (T.fuzzyNbhd y) x := by rfl

/-- Crisp soft complementary $\beta$-neighborhood $\overline{SM}_x^{\beta} =
\{y \in U \mid \beta \le \widetilde{SM}_x^{\beta}(y)\} = \{y \in U \mid x \in
\overline{SN}_y^{\beta}\}$. -/
def softComplNbhd (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) : Set U :=
  (T.fuzzyComplNbhd x).weakCut T.beta

lemma softComplNbhd_def (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) :
    T.softComplNbhd x = (T.fuzzyComplNbhd x).weakCut T.beta := by rfl

@[simp, grind =]
lemma mem_softComplNbhd_iff (T : IVFuzzySoftBetaCoveringSpace U E) {x y : U} :
    y ∈ T.softComplNbhd x ↔ T.beta ≤ T.fuzzyComplNbhd x y := by rfl

lemma mem_softComplNbhd_iff_mem_softNbhd (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    y ∈ T.softComplNbhd x ↔ x ∈ T.softNbhd y := by
  simp

/-- **Definition 4.7 (lower)**: 2nd-kind lower approximation
$\widetilde{SA}_{-2}^{\beta}(X)(x) = \bigwedge_{y \in U} \{(\widetilde{SM}_x^{\beta})^c(y)
\vee X(y)\}$. -/
noncomputable def fuzzyLower2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨅ y : U, ivCompl (T.fuzzyComplNbhd x) y ⊔ X y⟩

lemma fuzzyLower2_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyLower2 X = ⟨fun x ↦ ⨅ y : U, ivCompl (T.fuzzyComplNbhd x) y ⊔ X y⟩ := by rfl

@[simp, grind =]
lemma fuzzyLower2_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyLower2 X x = ⨅ y : U, ivCompl (T.fuzzyComplNbhd x) y ⊔ X y := by rfl

/-- **Definition 4.7 (upper)**: 2nd-kind upper approximation
$\widetilde{SA}_{+2}^{\beta}(X)(x) = \bigvee_{y \in U} \{\widetilde{SM}_x^{\beta}(y)
\wedge X(y)\}$. -/
noncomputable def fuzzyUpper2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨆ y : U, T.fuzzyComplNbhd x y ⊓ X y⟩

lemma fuzzyUpper2_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyUpper2 X = ⟨fun x ↦ ⨆ y : U, T.fuzzyComplNbhd x y ⊓ X y⟩ := by rfl

@[simp, grind =]
lemma fuzzyUpper2_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyUpper2 X x = ⨆ y : U, T.fuzzyComplNbhd x y ⊓ X y := by rfl

/-- **Definition 4.7 (rough)**: $X \in IF(U)$ is a 2nd-type interval-valued fuzzy rough set when
$\widetilde{SA}_{-2}^{\beta}(X) \neq \widetilde{SA}_{+2}^{\beta}(X)$. -/
def IsFuzzyRough2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower2 X ≠ T.fuzzyUpper2 X

@[simp, grind =]
lemma isFuzzyRough2_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyRough2 X ↔ T.fuzzyLower2 X ≠ T.fuzzyUpper2 X := by rfl

/-- **Definition 4.7 (definable)**: $X \in IF(U)$ is 2nd-type interval-valued fuzzy definable when
$\widetilde{SA}_{-2}^{\beta}(X) = \widetilde{SA}_{+2}^{\beta}(X)$. -/
def IsFuzzyDefinable2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower2 X = T.fuzzyUpper2 X

@[simp, grind =]
lemma isFuzzyDefinable2_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyDefinable2 X ↔ T.fuzzyLower2 X = T.fuzzyUpper2 X := by rfl

/-- **Theorem 4.8** (`IntervalValuedSbetaCov.tex:651-670`): All eight properties (1)–(8) of the
2nd-kind interval-valued fuzzy rough approximations $\widetilde{SA}_{-2}^{\beta}$ and
$\widetilde{SA}_{+2}^{\beta}$. -/
theorem fuzzyApprox2_properties (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    (T.fuzzyLower2 (ivUniv U) = ivUniv U ∧ T.fuzzyUpper2 (ivEmpty U) = ivEmpty U) ∧
      (T.fuzzyLower2 (ivCompl X) = ivCompl (T.fuzzyUpper2 X) ∧
        T.fuzzyUpper2 (ivCompl X) = ivCompl (T.fuzzyLower2 X)) ∧
      (T.fuzzyLower2 (X ⊓ Y) = T.fuzzyLower2 X ⊓ T.fuzzyLower2 Y ∧
        T.fuzzyUpper2 (X ⊔ Y) = T.fuzzyUpper2 X ⊔ T.fuzzyUpper2 Y) ∧
      (X ≤ Y → T.fuzzyLower2 X ≤ T.fuzzyLower2 Y ∧ T.fuzzyUpper2 X ≤ T.fuzzyUpper2 Y) ∧
      (T.fuzzyLower2 X ⊔ T.fuzzyLower2 Y ≤ T.fuzzyLower2 (X ⊔ Y) ∧
        T.fuzzyUpper2 (X ⊓ Y) ≤ T.fuzzyUpper2 X ⊓ T.fuzzyUpper2 Y) ∧
      ((∀ x : U, ivCompl (T.fuzzyComplNbhd x) x ≤ X x ∧ X x ≤ T.fuzzyComplNbhd x x) →
        T.fuzzyLower2 X ≤ X ∧ X ≤ T.fuzzyUpper2 X) ∧
      ((∀ x : U, ivCompl (T.fuzzyComplNbhd x) x ≤ X x ∧ X x ≤ T.fuzzyComplNbhd x x) →
        T.fuzzyLower2 (T.fuzzyLower2 X) ≤ T.fuzzyLower2 X ∧
          T.fuzzyLower2 X ≤ X ∧
          X ≤ T.fuzzyUpper2 X ∧
          T.fuzzyUpper2 X ≤ T.fuzzyUpper2 (T.fuzzyUpper2 X)) ∧
      (X ≤ Y →
        T.fuzzyLower2 X ⊔ T.fuzzyLower2 Y = T.fuzzyLower2 (X ⊔ Y) ∧
          T.fuzzyUpper2 (X ⊓ Y) = T.fuzzyUpper2 X ⊓ T.fuzzyUpper2 Y) :=
  ⟨⟨kernelLower_univ T.fuzzyComplNbhd, kernelUpper_empty T.fuzzyComplNbhd⟩,
    ⟨kernelLower_compl T.fuzzyComplNbhd X, kernelUpper_compl T.fuzzyComplNbhd X⟩,
    ⟨kernelLower_inf T.fuzzyComplNbhd X Y, kernelUpper_sup T.fuzzyComplNbhd X Y⟩,
    fun hXY ↦ ⟨kernelLower_mono T.fuzzyComplNbhd hXY, kernelUpper_mono T.fuzzyComplNbhd hXY⟩,
    ⟨kernelLower_sup_le T.fuzzyComplNbhd X Y, kernelUpper_inf_le T.fuzzyComplNbhd X Y⟩,
    kernel_sandwich T.fuzzyComplNbhd,
    kernel_iterated_sandwich T.fuzzyComplNbhd,
    kernel_sup_inf_of_le T.fuzzyComplNbhd⟩

/-- **Definition 4.9 (lower)**: 2nd-kind crisp lower approximation
$\overline{SA}_{-2}^{\beta}(X) = \{x \in U : \overline{SM}_x^{\beta} \subseteq X\}$. -/
def crispLower2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | T.softComplNbhd x ⊆ X}

lemma crispLower2_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower2 X = {x : U | T.softComplNbhd x ⊆ X} := by rfl

@[simp, grind =]
lemma mem_crispLower2_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispLower2 X ↔ T.softComplNbhd x ⊆ X := by rfl

/-- **Definition 4.9 (upper)**: 2nd-kind crisp upper approximation
$\overline{SA}_{+2}^{\beta}(X) = \{x \in U : \overline{SM}_x^{\beta} \cap X \neq \emptyset\}$. -/
def crispUpper2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | (T.softComplNbhd x ∩ X).Nonempty}

lemma crispUpper2_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper2 X = {x : U | (T.softComplNbhd x ∩ X).Nonempty} := by rfl

@[simp, grind =]
lemma mem_crispUpper2_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispUpper2 X ↔ (T.softComplNbhd x ∩ X).Nonempty := by rfl

/-- **Definition 4.9 (rough)**: $X \subseteq U$ is a 2nd-type soft
$\beta$-covering rough set when $\overline{SA}_{-2}^{\beta}(X) \neq
\overline{SA}_{+2}^{\beta}(X)$. -/
def IsCrispRough2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower2 X ≠ T.crispUpper2 X

@[simp, grind =]
lemma isCrispRough2_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispRough2 X ↔ T.crispLower2 X ≠ T.crispUpper2 X := by rfl

/-- **Definition 4.9 (definable)**: $X \subseteq U$ is 2nd-type definable when
$\overline{SA}_{-2}^{\beta}(X) = \overline{SA}_{+2}^{\beta}(X)$. -/
def IsCrispDefinable2 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower2 X = T.crispUpper2 X

@[simp, grind =]
lemma isCrispDefinable2_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispDefinable2 X ↔ T.crispLower2 X = T.crispUpper2 X := by rfl

/-! ### Section 4.3: The 3rd kind of interval-valued fuzzy soft $\beta$-covering rough sets -/

/-- **Definition 4.10 (lower)**: 3rd-kind lower approximation
$\widetilde{SA}_{-3}^{\beta}(X)(x) = \bigwedge_{y \in U} \{(\widetilde{SN}_x^{\beta})^c(y) \vee
(\widetilde{SM}_x^{\beta})^c(y) \vee X(y)\}$. -/
noncomputable def fuzzyLower3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ ivCompl (T.fuzzyComplNbhd x) y ⊔ X y⟩

lemma fuzzyLower3_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyLower3 X =
      ⟨fun x ↦ ⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ ivCompl (T.fuzzyComplNbhd x) y ⊔ X y⟩ := by
  rfl

@[simp, grind =]
lemma fuzzyLower3_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyLower3 X x =
      ⨅ y : U, ivCompl (T.fuzzyNbhd x) y ⊔ ivCompl (T.fuzzyComplNbhd x) y ⊔ X y := by
  rfl

/-- **Definition 4.10 (upper)**: 3rd-kind upper approximation
$\widetilde{SA}_{+3}^{\beta}(X)(x) = \bigvee_{y \in U} \{\widetilde{SN}_x^{\beta}(y) \wedge
\widetilde{SM}_x^{\beta}(y) \wedge X(y)\}$. -/
noncomputable def fuzzyUpper3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨆ y : U, T.fuzzyNbhd x y ⊓ T.fuzzyComplNbhd x y ⊓ X y⟩

lemma fuzzyUpper3_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyUpper3 X =
      ⟨fun x ↦ ⨆ y : U, T.fuzzyNbhd x y ⊓ T.fuzzyComplNbhd x y ⊓ X y⟩ := by
  rfl

@[simp, grind =]
lemma fuzzyUpper3_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyUpper3 X x = ⨆ y : U, T.fuzzyNbhd x y ⊓ T.fuzzyComplNbhd x y ⊓ X y := by
  rfl

/-- 3rd-type interval-valued fuzzy rough set predicate
$\widetilde{SA}_{-3}^{\beta}(X) \neq \widetilde{SA}_{+3}^{\beta}(X)$. -/
def IsFuzzyRough3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower3 X ≠ T.fuzzyUpper3 X

@[simp, grind =]
lemma isFuzzyRough3_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyRough3 X ↔ T.fuzzyLower3 X ≠ T.fuzzyUpper3 X := by rfl

/-- 3rd-type interval-valued fuzzy definable predicate
$\widetilde{SA}_{-3}^{\beta}(X) = \widetilde{SA}_{+3}^{\beta}(X)$. -/
def IsFuzzyDefinable3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower3 X = T.fuzzyUpper3 X

@[simp, grind =]
lemma isFuzzyDefinable3_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyDefinable3 X ↔ T.fuzzyLower3 X = T.fuzzyUpper3 X := by rfl

private lemma fuzzyLower3_eq_kernelLower (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyLower3 X = kernelLower (fun x ↦ T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) X := by
  apply LFuzzySet.ext
  funext x
  exact iInf_congr fun y ↦ congrArg (· ⊔ X y)
    (IntervalTruth.unitCompl_inf (T.fuzzyNbhd x y) (T.fuzzyComplNbhd x y)).symm

private lemma fuzzyUpper3_eq_kernelUpper (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyUpper3 X = kernelUpper (fun x ↦ T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) X := by
  rfl

/-- **Theorem 4.11** (`IntervalValuedSbetaCov.tex:697-716`): All eight properties (1)–(8) of the
3rd-kind interval-valued fuzzy rough approximations $\widetilde{SA}_{-3}^{\beta}$ and
$\widetilde{SA}_{+3}^{\beta}$. -/
theorem fuzzyApprox3_properties (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    (T.fuzzyLower3 (ivUniv U) = ivUniv U ∧ T.fuzzyUpper3 (ivEmpty U) = ivEmpty U) ∧
      (T.fuzzyLower3 (ivCompl X) = ivCompl (T.fuzzyUpper3 X) ∧
        T.fuzzyUpper3 (ivCompl X) = ivCompl (T.fuzzyLower3 X)) ∧
      (T.fuzzyLower3 (X ⊓ Y) = T.fuzzyLower3 X ⊓ T.fuzzyLower3 Y ∧
        T.fuzzyUpper3 (X ⊔ Y) = T.fuzzyUpper3 X ⊔ T.fuzzyUpper3 Y) ∧
      (X ≤ Y → T.fuzzyLower3 X ≤ T.fuzzyLower3 Y ∧ T.fuzzyUpper3 X ≤ T.fuzzyUpper3 Y) ∧
      (T.fuzzyLower3 X ⊔ T.fuzzyLower3 Y ≤ T.fuzzyLower3 (X ⊔ Y) ∧
        T.fuzzyUpper3 (X ⊓ Y) ≤ T.fuzzyUpper3 X ⊓ T.fuzzyUpper3 Y) ∧
      ((∀ x : U, ivCompl (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x ≤ X x ∧
          X x ≤ (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x) →
        T.fuzzyLower3 X ≤ X ∧ X ≤ T.fuzzyUpper3 X) ∧
      ((∀ x : U, ivCompl (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x ≤ X x ∧
          X x ≤ (T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x) x) →
        T.fuzzyLower3 (T.fuzzyLower3 X) ≤ T.fuzzyLower3 X ∧
          T.fuzzyLower3 X ≤ X ∧
          X ≤ T.fuzzyUpper3 X ∧
          T.fuzzyUpper3 X ≤ T.fuzzyUpper3 (T.fuzzyUpper3 X)) ∧
      (X ≤ Y →
        T.fuzzyLower3 X ⊔ T.fuzzyLower3 Y = T.fuzzyLower3 (X ⊔ Y) ∧
          T.fuzzyUpper3 (X ⊓ Y) = T.fuzzyUpper3 X ⊓ T.fuzzyUpper3 Y) := by
  let K : U → IVFuzzySet U := fun x ↦ T.fuzzyNbhd x ⊓ T.fuzzyComplNbhd x
  simp only [fuzzyLower3_eq_kernelLower, fuzzyUpper3_eq_kernelUpper]
  exact ⟨⟨kernelLower_univ K, kernelUpper_empty K⟩,
    ⟨kernelLower_compl K X, kernelUpper_compl K X⟩,
    ⟨kernelLower_inf K X Y, kernelUpper_sup K X Y⟩,
    fun hXY ↦ ⟨kernelLower_mono K hXY, kernelUpper_mono K hXY⟩,
    ⟨kernelLower_sup_le K X Y, kernelUpper_inf_le K X Y⟩,
    kernel_sandwich K,
    kernel_iterated_sandwich K,
    kernel_sup_inf_of_le K⟩

/-- **Definition 4.12 (lower)**: 3rd-kind crisp lower approximation
$\overline{SA}_{-3}^{\beta}(X) = \{x \in U : \overline{SN}_x^{\beta} \subseteq X \text{ or }
\overline{SM}_x^{\beta} \subseteq X\}$. -/
def crispLower3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | T.softNbhd x ⊆ X ∨ T.softComplNbhd x ⊆ X}

lemma crispLower3_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower3 X = {x : U | T.softNbhd x ⊆ X ∨ T.softComplNbhd x ⊆ X} := by rfl

@[simp, grind =]
lemma mem_crispLower3_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispLower3 X ↔ T.softNbhd x ⊆ X ∨ T.softComplNbhd x ⊆ X := by rfl

/-- **Definition 4.12 (upper)**: 3rd-kind crisp upper approximation
$\overline{SA}_{+3}^{\beta}(X) = \{x \in U : \overline{SN}_x^{\beta} \cap X \neq \emptyset
\text{ and } \overline{SM}_x^{\beta} \cap X \neq \emptyset\}$. -/
def crispUpper3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | (T.softNbhd x ∩ X).Nonempty ∧ (T.softComplNbhd x ∩ X).Nonempty}

lemma crispUpper3_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper3 X =
      {x : U | (T.softNbhd x ∩ X).Nonempty ∧ (T.softComplNbhd x ∩ X).Nonempty} := by rfl

@[simp, grind =]
lemma mem_crispUpper3_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispUpper3 X ↔
      (T.softNbhd x ∩ X).Nonempty ∧ (T.softComplNbhd x ∩ X).Nonempty := by rfl

/-- **Definition 4.12 (rough)**: $X \subseteq U$ is a 3rd-type soft
$\beta$-covering rough set when $\overline{SA}_{-3}^{\beta}(X) \neq
\overline{SA}_{+3}^{\beta}(X)$. -/
def IsCrispRough3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower3 X ≠ T.crispUpper3 X

@[simp, grind =]
lemma isCrispRough3_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispRough3 X ↔ T.crispLower3 X ≠ T.crispUpper3 X := by rfl

/-- **Definition 4.12 (definable)**: $X \subseteq U$ is 3rd-type definable when
$\overline{SA}_{-3}^{\beta}(X) = \overline{SA}_{+3}^{\beta}(X)$. -/
def IsCrispDefinable3 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower3 X = T.crispUpper3 X

@[simp, grind =]
lemma isCrispDefinable3_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispDefinable3 X ↔ T.crispLower3 X = T.crispUpper3 X := by rfl

/-! ### Section 4.4: The 4th kind of interval-valued fuzzy soft $\beta$-covering rough sets -/

/-- **Definition 4.13 (lower)**: 4th-kind lower approximation
$\widetilde{SA}_{-4}^{\beta}(X)(x) = \bigwedge_{y \in U} \{((\widetilde{SN}_x^{\beta})^c(y)
\wedge (\widetilde{SM}_x^{\beta})^c(y)) \vee X(y)\}$. -/
noncomputable def fuzzyLower4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨅ y : U, (ivCompl (T.fuzzyNbhd x) y ⊓ ivCompl (T.fuzzyComplNbhd x) y) ⊔ X y⟩

lemma fuzzyLower4_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyLower4 X =
      ⟨fun x ↦ ⨅ y : U, (ivCompl (T.fuzzyNbhd x) y ⊓ ivCompl (T.fuzzyComplNbhd x) y) ⊔ X y⟩ := by
  rfl

@[simp, grind =]
lemma fuzzyLower4_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyLower4 X x =
      ⨅ y : U, (ivCompl (T.fuzzyNbhd x) y ⊓ ivCompl (T.fuzzyComplNbhd x) y) ⊔ X y := by
  rfl

/-- **Definition 4.13 (upper)**: 4th-kind upper approximation
$\widetilde{SA}_{+4}^{\beta}(X)(x) = \bigvee_{y \in U} \{(\widetilde{SN}_x^{\beta}(y) \vee
\widetilde{SM}_x^{\beta}(y)) \wedge X(y)\}$. -/
noncomputable def fuzzyUpper4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    IVFuzzySet U :=
  ⟨fun x ↦ ⨆ y : U, (T.fuzzyNbhd x y ⊔ T.fuzzyComplNbhd x y) ⊓ X y⟩

lemma fuzzyUpper4_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.fuzzyUpper4 X =
      ⟨fun x ↦ ⨆ y : U, (T.fuzzyNbhd x y ⊔ T.fuzzyComplNbhd x y) ⊓ X y⟩ := by
  rfl

@[simp, grind =]
lemma fuzzyUpper4_apply (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) (x : U) :
    T.fuzzyUpper4 X x = ⨆ y : U, (T.fuzzyNbhd x y ⊔ T.fuzzyComplNbhd x y) ⊓ X y := by
  rfl

/-- 4th-type interval-valued fuzzy rough set predicate
$\widetilde{SA}_{-4}^{\beta}(X) \neq \widetilde{SA}_{+4}^{\beta}(X)$. -/
def IsFuzzyRough4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower4 X ≠ T.fuzzyUpper4 X

@[simp, grind =]
lemma isFuzzyRough4_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyRough4 X ↔ T.fuzzyLower4 X ≠ T.fuzzyUpper4 X := by rfl

/-- 4th-type interval-valued fuzzy definable predicate
$\widetilde{SA}_{-4}^{\beta}(X) = \widetilde{SA}_{+4}^{\beta}(X)$. -/
def IsFuzzyDefinable4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) : Prop :=
  T.fuzzyLower4 X = T.fuzzyUpper4 X

@[simp, grind =]
lemma isFuzzyDefinable4_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : IVFuzzySet U) :
    T.IsFuzzyDefinable4 X ↔ T.fuzzyLower4 X = T.fuzzyUpper4 X := by rfl

private lemma fuzzyLower4_eq_kernelLower (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyLower4 X = kernelLower (fun x ↦ T.fuzzyNbhd x ⊔ T.fuzzyComplNbhd x) X := by
  apply LFuzzySet.ext
  funext x
  exact iInf_congr fun y ↦ congrArg (· ⊔ X y)
    (IntervalTruth.unitCompl_sup (T.fuzzyNbhd x y) (T.fuzzyComplNbhd x y)).symm

private lemma fuzzyUpper4_eq_kernelUpper (T : IVFuzzySoftBetaCoveringSpace U E)
    (X : IVFuzzySet U) :
    T.fuzzyUpper4 X = kernelUpper (fun x ↦ T.fuzzyNbhd x ⊔ T.fuzzyComplNbhd x) X := by
  rfl

/-- **Theorem 4.14** (`IntervalValuedSbetaCov.tex:744-763`): All eight properties (1)–(8) of the
4th-kind interval-valued fuzzy rough approximations $\widetilde{SA}_{-4}^{\beta}$ and
$\widetilde{SA}_{+4}^{\beta}$. -/
theorem fuzzyApprox4_properties (T : IVFuzzySoftBetaCoveringSpace U E) (X Y : IVFuzzySet U) :
    (T.fuzzyLower4 (ivUniv U) = ivUniv U ∧ T.fuzzyUpper4 (ivEmpty U) = ivEmpty U) ∧
      (T.fuzzyLower4 (ivCompl X) = ivCompl (T.fuzzyUpper4 X) ∧
        T.fuzzyUpper4 (ivCompl X) = ivCompl (T.fuzzyLower4 X)) ∧
      (T.fuzzyLower4 (X ⊓ Y) = T.fuzzyLower4 X ⊓ T.fuzzyLower4 Y ∧
        T.fuzzyUpper4 (X ⊔ Y) = T.fuzzyUpper4 X ⊔ T.fuzzyUpper4 Y) ∧
      (X ≤ Y → T.fuzzyLower4 X ≤ T.fuzzyLower4 Y ∧ T.fuzzyUpper4 X ≤ T.fuzzyUpper4 Y) ∧
      (T.fuzzyLower4 X ⊔ T.fuzzyLower4 Y ≤ T.fuzzyLower4 (X ⊔ Y) ∧
        T.fuzzyUpper4 (X ⊓ Y) ≤ T.fuzzyUpper4 X ⊓ T.fuzzyUpper4 Y) ∧
      ((∀ x : U, ivCompl (T.fuzzyNbhd x ⊔ T.fuzzyComplNbhd x) x ≤ X x ∧
          X x ≤ (T.fuzzyNbhd x ⊔ T.fuzzyComplNbhd x) x) →
        T.fuzzyLower4 X ≤ X ∧ X ≤ T.fuzzyUpper4 X) ∧
      ((∀ x : U, ivCompl (T.fuzzyNbhd x ⊔ T.fuzzyComplNbhd x) x ≤ X x ∧
          X x ≤ (T.fuzzyNbhd x ⊔ T.fuzzyComplNbhd x) x) →
        T.fuzzyLower4 (T.fuzzyLower4 X) ≤ T.fuzzyLower4 X ∧
          T.fuzzyLower4 X ≤ X ∧
          X ≤ T.fuzzyUpper4 X ∧
          T.fuzzyUpper4 X ≤ T.fuzzyUpper4 (T.fuzzyUpper4 X)) ∧
      (X ≤ Y →
        T.fuzzyLower4 X ⊔ T.fuzzyLower4 Y = T.fuzzyLower4 (X ⊔ Y) ∧
          T.fuzzyUpper4 (X ⊓ Y) = T.fuzzyUpper4 X ⊓ T.fuzzyUpper4 Y) := by
  let K : U → IVFuzzySet U := fun x ↦ T.fuzzyNbhd x ⊔ T.fuzzyComplNbhd x
  simp only [fuzzyLower4_eq_kernelLower, fuzzyUpper4_eq_kernelUpper]
  exact ⟨⟨kernelLower_univ K, kernelUpper_empty K⟩,
    ⟨kernelLower_compl K X, kernelUpper_compl K X⟩,
    ⟨kernelLower_inf K X Y, kernelUpper_sup K X Y⟩,
    fun hXY ↦ ⟨kernelLower_mono K hXY, kernelUpper_mono K hXY⟩,
    ⟨kernelLower_sup_le K X Y, kernelUpper_inf_le K X Y⟩,
    kernel_sandwich K,
    kernel_iterated_sandwich K,
    kernel_sup_inf_of_le K⟩

/-- **Definition 4.15 (lower)**: 4th-kind crisp lower approximation
$\overline{SA}_{-4}^{\beta}(X) = \{x \in U : \overline{SN}_x^{\beta} \subseteq X \text{ and }
\overline{SM}_x^{\beta} \subseteq X\}$. -/
def crispLower4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | T.softNbhd x ⊆ X ∧ T.softComplNbhd x ⊆ X}

lemma crispLower4_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispLower4 X = {x : U | T.softNbhd x ⊆ X ∧ T.softComplNbhd x ⊆ X} := by rfl

@[simp, grind =]
lemma mem_crispLower4_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispLower4 X ↔ T.softNbhd x ⊆ X ∧ T.softComplNbhd x ⊆ X := by rfl

/-- **Definition 4.15 (upper)**: 4th-kind crisp upper approximation
$\overline{SA}_{+4}^{\beta}(X) = \{x \in U : \overline{SN}_x^{\beta} \cap X \neq \emptyset
\text{ or } \overline{SM}_x^{\beta} \cap X \neq \emptyset\}$. -/
def crispUpper4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Set U :=
  {x : U | (T.softNbhd x ∩ X).Nonempty ∨ (T.softComplNbhd x ∩ X).Nonempty}

lemma crispUpper4_def (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.crispUpper4 X =
      {x : U | (T.softNbhd x ∩ X).Nonempty ∨ (T.softComplNbhd x ∩ X).Nonempty} := by rfl

@[simp, grind =]
lemma mem_crispUpper4_iff (T : IVFuzzySoftBetaCoveringSpace U E) {X : Set U} {x : U} :
    x ∈ T.crispUpper4 X ↔
      (T.softNbhd x ∩ X).Nonempty ∨ (T.softComplNbhd x ∩ X).Nonempty := by rfl

/-- **Definition 4.15 (rough)**: $X \subseteq U$ is a 4th-type soft
$\beta$-covering rough set when $\overline{SA}_{-4}^{\beta}(X) \neq
\overline{SA}_{+4}^{\beta}(X)$. -/
def IsCrispRough4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower4 X ≠ T.crispUpper4 X

@[simp, grind =]
lemma isCrispRough4_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispRough4 X ↔ T.crispLower4 X ≠ T.crispUpper4 X := by rfl

/-- **Definition 4.15 (definable)**: $X \subseteq U$ is 4th-type definable when
$\overline{SA}_{-4}^{\beta}(X) = \overline{SA}_{+4}^{\beta}(X)$. -/
def IsCrispDefinable4 (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) : Prop :=
  T.crispLower4 X = T.crispUpper4 X

@[simp, grind =]
lemma isCrispDefinable4_iff (T : IVFuzzySoftBetaCoveringSpace U E) (X : Set U) :
    T.IsCrispDefinable4 X ↔ T.crispLower4 X = T.crispUpper4 X := by rfl

end IVFuzzySoftBetaCoveringSpace

end Papers.arxiv_2404_07230

end
