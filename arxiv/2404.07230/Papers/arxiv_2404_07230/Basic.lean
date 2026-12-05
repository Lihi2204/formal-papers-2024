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

public import PaperLib.Logic.ManyValued.IntervalTruth

/-!
# Preliminaries and Interval-Valued Fuzzy Soft $\beta$-Covering Approximation Spaces

This module formalizes Section 2 (*Preliminaries*) and the covering space structures of
Section 3.1 of Shizhan Lu, *"Interval-valued fuzzy soft $\beta$-covering approximation spaces"*
(`arXiv:2404.07230v1`):

1. **Classical preliminaries (Section 2.1)**: fuzzy sets `FuzzySetOn U`, Molodtsov soft sets
   `SoftSet U E`, Pawlak approximation spaces `(U, R)` via `Setoid U` with lower and upper rough
   approximations `pawlakLower` and `pawlakUpper`, and Ma's fuzzy $\beta$-coverings
   `IsFuzzyBetaCovering` and fuzzy coverings `IsFuzzyCovering`.
2. **Interval-valued fuzzy sets and interval-valued fuzzy soft sets (Section 2.2)**: bounded
   closed real intervals `RealIntervalValue` and unit-interval truth values `IntervalValue`
   equipped with the componentwise product order, meet, join, and complement, interval-valued
   fuzzy sets `IVFuzzySet U` ($IF(U)$) with full/empty sets $I^U$ and $I^{\emptyset}$,
   interval-valued fuzzy soft sets `IVFuzzySoftSet U E` over parameter set $E$ together with
   parameterized soft inclusion `IsSoftSubpair`, and the De Morgan / distributive lattice
   identities.
3. **Interval-valued fuzzy soft coverings and $\beta$-coverings (Section 3.1)**: interval-valued
   fuzzy soft coverings `IsIVFuzzySoftCovering` and approximation spaces
   `IVFuzzySoftCoveringSpace`, and interval-valued fuzzy soft $\beta$-coverings
   `IsIVFuzzySoftBetaCovering` and approximation spaces `IVFuzzySoftBetaCoveringSpace`
   ($T = (U, F, A)_{\beta}$).

## Main declarations

- `Papers.arxiv_2404_07230.FuzzySetOn`, `Papers.arxiv_2404_07230.SoftSet`,
  `Papers.arxiv_2404_07230.pawlakLower`, `Papers.arxiv_2404_07230.pawlakUpper`,
  `Papers.arxiv_2404_07230.IsFuzzyBetaCovering`, `Papers.arxiv_2404_07230.IsFuzzyCovering`.
- `Papers.arxiv_2404_07230.RealIntervalValue`, `Papers.arxiv_2404_07230.IntervalValue`,
  `Papers.arxiv_2404_07230.IVFuzzySet`, `Papers.arxiv_2404_07230.ivUniv`,
  `Papers.arxiv_2404_07230.ivEmpty`, `Papers.arxiv_2404_07230.IVFuzzySoftSet`,
  `Papers.arxiv_2404_07230.IsSoftSubpair`.
- `Papers.arxiv_2404_07230.ivFuzzySoftSet_algebraic_laws`,
  `Papers.arxiv_2404_07230.ivFuzzySet_algebraic_laws`.
- `Papers.arxiv_2404_07230.IsIVFuzzySoftCovering`,
  `Papers.arxiv_2404_07230.IVFuzzySoftCoveringSpace`,
  `Papers.arxiv_2404_07230.IsIVFuzzySoftBetaCovering`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace`.

## Source correspondence

All anchors refer to `IntervalValuedSbetaCov.tex`
(`arXiv:2404.07230v1`):

- Definition 2.1 (`IntervalValuedSbetaCov.tex:132-133`): `FuzzySetOn`.
- Definition 2.2 (`IntervalValuedSbetaCov.tex:135-136`): `SoftSet`.
- Definition 2.3 (`IntervalValuedSbetaCov.tex:139-141`): `equivClass`, `pawlakLower`,
  `pawlakUpper`.
- Definition 2.4 (`IntervalValuedSbetaCov.tex:143-146`): `IsFuzzyBetaCovering`,
  `FuzzyBetaCoveringSpace`, `IsFuzzyCovering`, `FuzzyCoveringSpace`.
- Definition 2.5 (`IntervalValuedSbetaCov.tex:150-151`): `RealIntervalValue`,
  `realIntervalValue_le_iff`.
- Definition 2.6 (`IntervalValuedSbetaCov.tex:154-164`): `IntervalValue`, `ivValCompl`,
  `realIntervalValue_inf_def`, `realIntervalValue_sup_def`, `realIntervalValue_compl_def`,
  `intervalValue_inf_def`, `intervalValue_sup_def`, `intervalValue_compl_def`.
- Definition 2.7 (`IntervalValuedSbetaCov.tex:166-177`): `IVFuzzySet`, `ivCompl`,
  `ivFuzzySet_inter_apply`, `ivFuzzySet_union_apply`, `ivFuzzySet_compl_apply`,
  `ivFuzzySet_subset_iff`.
- Definition 2.8 & soft inclusion (`IntervalValuedSbetaCov.tex:181-185`): `IVFuzzySoftSet`,
  `IsSoftSubpair`.
- Theorem 2.9 (`\label{thm8}`, `IntervalValuedSbetaCov.tex:189-203`):
  `ivFuzzySoftSet_inter_comm`, `ivFuzzySoftSet_union_comm`,
  `ivFuzzySoftSet_union_inter_distrib_right`, `ivFuzzySoftSet_inter_union_distrib_right`,
  `ivFuzzySoftSet_inter_assoc`, `ivFuzzySoftSet_union_assoc`, `ivFuzzySoftSet_compl_compl`,
  `ivFuzzySoftSet_compl_inter`, `ivFuzzySoftSet_compl_union`, `ivFuzzySoftSet_algebraic_laws`,
  `ivFuzzySet_algebraic_laws`.
- Standing notation $I^U$ and $I^{\emptyset}$ (`IntervalValuedSbetaCov.tex:221`): `ivUniv`,
  `ivEmpty`.
- Definition 3.1 (`IntervalValuedSbetaCov.tex:225-228`): `IsIVFuzzySoftCovering`,
  `IVFuzzySoftCoveringSpace`.
- Definition 3.2 (`IntervalValuedSbetaCov.tex:231-234`): `IsIVFuzzySoftBetaCovering`,
  `IVFuzzySoftBetaCoveringSpace`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 4.16 (1)–(2)).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07230

open Set unitInterval FuzzySet

/-! ### Section 2.1: Fuzzy sets, soft sets, rough sets, and approximation spaces -/

/-- **Definition 2.1**: A fuzzy set $F : U \to [0, 1]$ on an initial universe $U$, represented on
the canonical `FuzzySet.LFuzzySet unitInterval U` carrier. -/
abbrev FuzzySetOn (U : Type*) : Type _ :=
  LFuzzySet unitInterval U

/-- **Definition 2.2**: A Molodtsov soft set $(F, A)$ over a universe $U$ with parameter subset
$A \subseteq E$ and set-valued mapping $F : A \to \mathcal{P}(U)$. -/
@[ext]
structure SoftSet (U E : Type*) where
  /-- Parameter subset $A \subseteq E$. -/
  paramSet : Set E
  /-- Approximation mapping $F : A \to \mathcal{P}(U)$. -/
  approx : paramSet → Set U

/-- Non-degenerate concrete `SoftSet` witness over `Fin 2`. -/
def canonicalSoftSet : SoftSet (Fin 2) (Fin 2) where
  paramSet := univ
  approx e := {e.1}

/-- Equivalence class $[x]_R = \{y \in U \mid R(x, y)\}$ in a Pawlak approximation space $(U, R)$
modeled by `R : Setoid U`. -/
def equivClass {U : Type*} (R : Setoid U) (x : U) : Set U :=
  {y : U | R.r x y}

lemma equivClass_def {U : Type*} (R : Setoid U) (x : U) :
    equivClass R x = {y : U | R.r x y} := by rfl

@[simp, grind =]
lemma mem_equivClass_iff {U : Type*} (R : Setoid U) {x y : U} :
    y ∈ equivClass R x ↔ R.r x y := by rfl

lemma self_mem_equivClass {U : Type*} (R : Setoid U) (x : U) :
    x ∈ equivClass R x :=
  R.refl x

/-- **Definition 2.3 (lower approximation)**: Pawlak lower approximation
$R_-(X) = \{x \in U \mid [x]_R \subseteq X\}$ in a Pawlak approximation space $(U, R)$. -/
def pawlakLower {U : Type*} (R : Setoid U) (X : Set U) : Set U :=
  {x : U | equivClass R x ⊆ X}

lemma pawlakLower_def {U : Type*} (R : Setoid U) (X : Set U) :
    pawlakLower R X = {x : U | equivClass R x ⊆ X} := by rfl

@[simp, grind =]
lemma mem_pawlakLower_iff {U : Type*} (R : Setoid U) {X : Set U} {x : U} :
    x ∈ pawlakLower R X ↔ equivClass R x ⊆ X := by rfl

/-- **Definition 2.3 (upper approximation)**: Pawlak upper approximation
$R_+(X) = \{x \in U \mid [x]_R \cap X \neq \emptyset\}$ in a Pawlak approximation space
$(U, R)$. -/
def pawlakUpper {U : Type*} (R : Setoid U) (X : Set U) : Set U :=
  {x : U | (equivClass R x ∩ X).Nonempty}

lemma pawlakUpper_def {U : Type*} (R : Setoid U) (X : Set U) :
    pawlakUpper R X = {x : U | (equivClass R x ∩ X).Nonempty} := by rfl

@[simp, grind =]
lemma mem_pawlakUpper_iff {U : Type*} (R : Setoid U) {X : Set U} {x : U} :
    x ∈ pawlakUpper R X ↔ (equivClass R x ∩ X).Nonempty := by rfl

/-- Fundamental Pawlak sandwich $R_-(X) \subseteq X \subseteq R_+(X)$ via reflexivity of $R$. -/
theorem pawlakLower_subset_and_subset_pawlakUpper {U : Type*} (R : Setoid U) (X : Set U) :
    pawlakLower R X ⊆ X ∧ X ⊆ pawlakUpper R X :=
  ⟨fun x hx ↦ hx (self_mem_equivClass R x),
    fun x hx ↦ ⟨x, self_mem_equivClass R x, hx⟩⟩

/-- **Definition 2.4**: For $\beta \in (0, 1]$, a finite family $\mathcal{C} \subseteq F(U)$ of
fuzzy sets on $U$ is a **fuzzy $\beta$-covering** of $U$ if $\beta > 0$ and
$(\bigsqcup_{C \in \mathcal{C}} C)(x) \ge \beta$ for all $x \in U$. -/
def IsFuzzyBetaCovering {U : Type*} (C : Set (FuzzySetOn U)) (β : unitInterval) : Prop :=
  (0 : unitInterval) < β ∧ C.Finite ∧ ∀ x : U, β ≤ (sSup C) x

@[simp, grind =]
lemma isFuzzyBetaCovering_iff {U : Type*} {C : Set (FuzzySetOn U)} {β : unitInterval} :
    IsFuzzyBetaCovering C β ↔
      (0 : unitInterval) < β ∧ C.Finite ∧ ∀ x : U, β ≤ (sSup C) x := by rfl

/-- **Definition 2.4**: A **fuzzy $\beta$-covering approximation space** $(U, \mathcal{C})$ for
$\beta \in (0, 1]$. -/
@[ext]
structure FuzzyBetaCoveringSpace (U : Type*) where
  /-- Finite covering family $\mathcal{C} \subseteq F(U)$. -/
  covering : Set (FuzzySetOn U)
  /-- Threshold parameter $\beta \in (0, 1]$. -/
  beta : unitInterval
  /-- Proof that $\mathcal{C}$ is a fuzzy $\beta$-covering of $U$. -/
  isFuzzyBetaCovering : IsFuzzyBetaCovering covering beta

/-- **Definition 2.4 ($\beta = 1$)**: $\mathcal{C} \subseteq F(U)$ is a **fuzzy covering** of $U$
when it is a fuzzy $\beta$-covering at $\beta = 1$. -/
def IsFuzzyCovering {U : Type*} (C : Set (FuzzySetOn U)) : Prop :=
  IsFuzzyBetaCovering C 1

@[simp, grind =]
lemma isFuzzyCovering_iff {U : Type*} {C : Set (FuzzySetOn U)} :
    IsFuzzyCovering C ↔ C.Finite ∧ ∀ x : U, (sSup C) x = 1 := by
  have h1 : ∀ u : unitInterval, (1 : unitInterval) ≤ u ↔ u = 1 :=
    fun u ↦ ⟨fun h ↦ le_antisymm le_one' h, fun h ↦ h ▸ le_rfl⟩
  simp [IsFuzzyCovering, IsFuzzyBetaCovering, zero_lt_one, h1]

/-- **Definition 2.4 ($\beta = 1$)**: A **fuzzy covering approximation space**
$(U, \mathcal{C})$. -/
@[ext]
structure FuzzyCoveringSpace (U : Type*) where
  /-- Finite fuzzy covering family $\mathcal{C} \subseteq F(U)$. -/
  covering : Set (FuzzySetOn U)
  /-- Proof that $\mathcal{C}$ is a fuzzy covering of $U$. -/
  isFuzzyCovering : IsFuzzyCovering covering

/-- Canonical fuzzy covering space on any universe $U$ given by the singleton $\{1_U\}$. -/
def univFuzzyCoveringSpace (U : Type*) : FuzzyCoveringSpace U where
  covering := {⊤}
  isFuzzyCovering := by
    rw [isFuzzyCovering_iff]
    exact ⟨finite_singleton ⊤, fun x ↦ by simp; rfl⟩

/-- Every `FuzzyCoveringSpace` is a `FuzzyBetaCoveringSpace` with $\beta = 1$. -/
def FuzzyCoveringSpace.toBetaCoveringSpace {U : Type*} (S : FuzzyCoveringSpace U) :
    FuzzyBetaCoveringSpace U where
  covering := S.covering
  beta := 1
  isFuzzyBetaCovering := S.isFuzzyCovering

private def fuzzyBetaC0 : FuzzySetOn (Fin 2) :=
  ⟨fun i ↦ if i = 0 then ⟨3 / 4, by norm_num, by norm_num⟩
    else ⟨1 / 4, by norm_num, by norm_num⟩⟩

private def fuzzyBetaC1 : FuzzySetOn (Fin 2) :=
  ⟨fun i ↦ if i = 0 then ⟨1 / 4, by norm_num, by norm_num⟩
    else ⟨3 / 4, by norm_num, by norm_num⟩⟩

/-- Concrete non-constant two-set fuzzy $\beta$-covering space on `Fin 2` at $\beta = 1/2$. -/
def canonicalFuzzyBetaCoveringSpace : FuzzyBetaCoveringSpace (Fin 2) where
  covering := {fuzzyBetaC0, fuzzyBetaC1}
  beta := ⟨1 / 2, by norm_num, by norm_num⟩
  isFuzzyBetaCovering := by
    rw [isFuzzyBetaCovering_iff]
    refine ⟨by rw [← Subtype.coe_lt_coe]; norm_num, by simp, fun i ↦ ?_⟩
    have h0 : fuzzyBetaC0 ≤ sSup {fuzzyBetaC0, fuzzyBetaC1} := le_sSup (mem_insert _ _)
    have h1 : fuzzyBetaC1 ≤ sSup {fuzzyBetaC0, fuzzyBetaC1} :=
      le_sSup (mem_insert_of_mem _ (mem_singleton _))
    fin_cases i
    · refine le_trans ?_ (h0 0)
      rw [← Subtype.coe_le_coe]; dsimp [fuzzyBetaC0]; norm_num
    · refine le_trans ?_ (h1 1)
      rw [← Subtype.coe_le_coe]; dsimp [fuzzyBetaC1]; norm_num

private def fuzzyCovC0 : FuzzySetOn (Fin 2) :=
  ⟨fun i ↦ if i = 0 then 1 else 0⟩

private def fuzzyCovC1 : FuzzySetOn (Fin 2) :=
  ⟨fun i ↦ if i = 0 then 0 else 1⟩

/-- Concrete non-constant two-set fuzzy covering space ($\beta = 1$) on `Fin 2`. -/
def canonicalFuzzyCoveringSpace : FuzzyCoveringSpace (Fin 2) where
  covering := {fuzzyCovC0, fuzzyCovC1}
  isFuzzyCovering := by
    rw [isFuzzyCovering_iff]
    have h0 : fuzzyCovC0 ≤ sSup {fuzzyCovC0, fuzzyCovC1} := le_sSup (mem_insert _ _)
    have h1 : fuzzyCovC1 ≤ sSup {fuzzyCovC0, fuzzyCovC1} :=
      le_sSup (mem_insert_of_mem _ (mem_singleton _))
    refine ⟨by simp, fun i ↦ le_antisymm le_one' ?_⟩
    fin_cases i
    · exact h0 0
    · exact h1 1

/-! ### Section 2.2: Interval-valued fuzzy sets and interval-valued fuzzy soft sets -/

/-- **Definitions 2.5 & 2.6 (real intervals)**: Bounded closed real intervals $I = [I^-, I^+]$
ordered by the product relation $I_1 \le I_2 \iff I_1^- \le I_2^- \wedge I_1^+ \le I_2^+$. -/
abbrev RealIntervalValue : Type :=
  IntervalTruth ℝ

/-- **Definition 2.5**: Product order characterization $I_1 \le I_2 \iff I_1^+ \le I_2^+ \wedge
I_1^- \le I_2^-$ on bounded closed real intervals. -/
theorem realIntervalValue_le_iff (I₁ I₂ : RealIntervalValue) :
    I₁ ≤ I₂ ↔ I₁.upper ≤ I₂.upper ∧ I₁.lower ≤ I₂.lower :=
  and_comm

/-- **Definition 2.6 (1) on $\mathbb{R}$**: $I_1 \wedge I_2 = [I_1^- \wedge I_2^-,
I_1^+ \wedge I_2^+]$. -/
theorem realIntervalValue_inf_def (I₁ I₂ : RealIntervalValue) :
    I₁ ⊓ I₂ = ⟨min I₁.lower I₂.lower, min I₁.upper I₂.upper,
      inf_le_inf I₁.lower_le_upper I₂.lower_le_upper⟩ := by rfl

/-- **Definition 2.6 (2) on $\mathbb{R}$**: $I_1 \vee I_2 = [I_1^- \vee I_2^-,
I_1^+ \vee I_2^+]$. -/
theorem realIntervalValue_sup_def (I₁ I₂ : RealIntervalValue) :
    I₁ ⊔ I₂ = ⟨max I₁.lower I₂.lower, max I₁.upper I₂.upper,
      sup_le_sup I₁.lower_le_upper I₂.lower_le_upper⟩ := by rfl

/-- **Definition 2.6 (3) on $\mathbb{R}$**: $I_1^c = [1 - I_1^+, 1 - I_1^-]$. -/
theorem realIntervalValue_compl_def (I₁ : RealIntervalValue) :
    IntervalTruth.realUnitCompl I₁ =
      ⟨1 - I₁.upper, 1 - I₁.lower, sub_le_sub_left I₁.lower_le_upper 1⟩ := by rfl

/-- **Definition 2.6 (unit subintervals)**: Closed subintervals $I = [I^-, I^+] \subseteq [0, 1]$
(interval-valued numbers) ordered by $I_1 \le I_2 \iff I_1^- \le I_2^- \wedge I_1^+ \le I_2^+$. -/
abbrev IntervalValue : Type :=
  UnitIntervalTruth

/-- Helper constructor building an `IntervalValue` $[a, b] \subseteq [0, 1]$ from endpoints in
`unitInterval` satisfying $a \le b$. -/
def mkIntervalValue (a b : unitInterval) (hab : a ≤ b) : IntervalValue :=
  ⟨a, b, hab⟩

@[simp, grind =]
lemma lower_mkIntervalValue (a b : unitInterval) (hab : a ≤ b) :
    (mkIntervalValue a b hab).lower = a := by rfl

@[simp, grind =]
lemma upper_mkIntervalValue (a b : unitInterval) (hab : a ≤ b) :
    (mkIntervalValue a b hab).upper = b := by rfl

/-- **Definition 2.6 (3)**: Complement $I^c = [1 - I^+, 1 - I^-]$ of an interval-valued number. -/
abbrev ivValCompl (x : IntervalValue) : IntervalValue :=
  IntervalTruth.unitCompl x

/-- **Definition 2.6 (1)**: Coordinate formula for meet on `IntervalValue`. -/
theorem intervalValue_inf_def (I₁ I₂ : IntervalValue) :
    I₁ ⊓ I₂ = ⟨min I₁.lower I₂.lower, min I₁.upper I₂.upper,
      inf_le_inf I₁.lower_le_upper I₂.lower_le_upper⟩ := by rfl

/-- **Definition 2.6 (2)**: Coordinate formula for join on `IntervalValue`. -/
theorem intervalValue_sup_def (I₁ I₂ : IntervalValue) :
    I₁ ⊔ I₂ = ⟨max I₁.lower I₂.lower, max I₁.upper I₂.upper,
      sup_le_sup I₁.lower_le_upper I₂.lower_le_upper⟩ := by rfl

/-- **Definition 2.6 (3)**: Real-coordinate formula $I_1^c = [1 - I_1^+, 1 - I_1^-]$ on
`IntervalValue`. -/
theorem intervalValue_compl_def (I₁ : IntervalValue) :
    ((ivValCompl I₁).lower : ℝ) = 1 - (I₁.upper : ℝ) ∧
      ((ivValCompl I₁).upper : ℝ) = 1 - (I₁.lower : ℝ) :=
  ⟨rfl, rfl⟩

/-- **Definition 2.7**: An **interval-valued fuzzy set** $F \in IF(U)$ mapping each $x \in U$ to a
closed subinterval $F(x) = [F^-(x), F^+(x)] \subseteq [0, 1]$. -/
abbrev IVFuzzySet (U : Type*) : Type _ :=
  IntervalValuedFuzzySet U

/-- **Definition 2.7 (3)**: Complement $F^c(x) = [1 - F^+(x), 1 - F^-(x)]$ of an interval-valued
fuzzy set $F \in IF(U)$. -/
abbrev ivCompl {U : Type*} (F : IVFuzzySet U) : IVFuzzySet U :=
  LFuzzySet.ivCompl F

/-- **Definition 2.7 (1)**: $(F_1 \cap F_2)(x) = F_1(x) \wedge F_2(x)$ for all $x \in U$. -/
theorem ivFuzzySet_inter_apply {U : Type*} (F₁ F₂ : IVFuzzySet U) (x : U) :
    (F₁ ⊓ F₂) x = F₁ x ⊓ F₂ x := by rfl

/-- **Definition 2.7 (2)**: $(F_1 \cup F_2)(x) = F_1(x) \vee F_2(x)$ for all $x \in U$. -/
theorem ivFuzzySet_union_apply {U : Type*} (F₁ F₂ : IVFuzzySet U) (x : U) :
    (F₁ ⊔ F₂) x = F₁ x ⊔ F₂ x := by rfl

/-- **Definition 2.7 (3)**: $F_1^c(x) = [1 - F_1^+(x), 1 - F_1^-(x)]$ for all $x \in U$. -/
theorem ivFuzzySet_compl_apply {U : Type*} (F₁ : IVFuzzySet U) (x : U) :
    ((ivCompl F₁ x).lower : ℝ) = 1 - ((F₁ x).upper : ℝ) ∧
      ((ivCompl F₁ x).upper : ℝ) = 1 - ((F₁ x).lower : ℝ) :=
  ⟨rfl, rfl⟩

/-- **Definition 2.7 (4)**: $F_1 \subset F_2 \iff \forall x \in U,\ F_1(x) \le F_2(x)$. -/
theorem ivFuzzySet_subset_iff {U : Type*} (F₁ F₂ : IVFuzzySet U) :
    F₁ ≤ F₂ ↔ ∀ x : U, F₁ x ≤ F₂ x :=
  LFuzzySet.le_iff

/-- Constant full interval-valued fuzzy set $I^U(x) = [1, 1]$
(`IntervalValuedSbetaCov.tex:221`). -/
abbrev ivUniv (U : Type*) : IVFuzzySet U := ⊤

/-- Constant empty interval-valued fuzzy set $I^{\emptyset}(x) = [0, 0]$
(`IntervalValuedSbetaCov.tex:221`). -/
abbrev ivEmpty (U : Type*) : IVFuzzySet U := ⊥

lemma lower_ivUniv_apply {U : Type*} (x : U) :
    ((ivUniv U x).lower : unitInterval) = 1 := by rfl

lemma upper_ivUniv_apply {U : Type*} (x : U) :
    ((ivUniv U x).upper : unitInterval) = 1 := by rfl

lemma lower_ivEmpty_apply {U : Type*} (x : U) :
    ((ivEmpty U x).lower : unitInterval) = 0 := by rfl

lemma upper_ivEmpty_apply {U : Type*} (x : U) :
    ((ivEmpty U x).upper : unitInterval) = 0 := by rfl

/-- **Definition 2.8**: An **interval-valued fuzzy soft set** $(F, E)$ over universe $U$ and
parameter set $E$, assigning an interval-valued fuzzy set $F(e) \in IF(U)$ to every $e \in E$. -/
@[ext]
structure IVFuzzySoftSet (U E : Type*) where
  /-- Parameter-indexed family $F : E \to IF(U)$ of interval-valued fuzzy sets. -/
  approx : E → IVFuzzySet U

namespace IVFuzzySoftSet

variable {U E : Type*}

/-- Coercion of an `IVFuzzySoftSet U E` to a function `E → IVFuzzySet U`. -/
instance instCoeFun : CoeFun (IVFuzzySoftSet U E) (fun _ ↦ E → IVFuzzySet U) where
  coe S := S.approx

@[simp]
lemma mk_apply (F : E → IVFuzzySet U) (e : E) : (IVFuzzySoftSet.mk F) e = F e := by rfl

/-- Parameterwise intersection $(A \cap B)(e) = A(e) \cap B(e)$ of interval-valued fuzzy soft
sets. -/
instance instMin : Min (IVFuzzySoftSet U E) where
  min A B := ⟨fun e ↦ A e ⊓ B e⟩

/-- Parameterwise union $(A \cup B)(e) = A(e) \cup B(e)$ of interval-valued fuzzy soft sets. -/
instance instMax : Max (IVFuzzySoftSet U E) where
  max A B := ⟨fun e ↦ A e ⊔ B e⟩

@[simp, grind =]
lemma inf_apply (A B : IVFuzzySoftSet U E) (e : E) : (A ⊓ B) e = A e ⊓ B e := by rfl

@[simp, grind =]
lemma sup_apply (A B : IVFuzzySoftSet U E) (e : E) : (A ⊔ B) e = A e ⊔ B e := by rfl

/-- Parameterwise complement $A^c(e) = (A(e))^c$ of an interval-valued fuzzy soft set. -/
def compl (A : IVFuzzySoftSet U E) : IVFuzzySoftSet U E where
  approx e := ivCompl (A e)

lemma compl_def (A : IVFuzzySoftSet U E) : A.compl = ⟨fun e ↦ ivCompl (A e)⟩ := by rfl

@[simp, grind =]
lemma compl_apply (A : IVFuzzySoftSet U E) (e : E) : A.compl e = ivCompl (A e) := by rfl

/-- Distributive lattice structure on `IVFuzzySoftSet U E`. -/
instance instDistribLattice : DistribLattice (IVFuzzySoftSet U E) where
  le A B := ∀ e : E, A e ≤ B e
  lt A B := (∀ e : E, A e ≤ B e) ∧ ¬ ∀ e : E, B e ≤ A e
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ e := (h₁ e).trans (h₂ e)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := IVFuzzySoftSet.ext (funext fun e ↦ le_antisymm (h₁ e) (h₂ e))
  sup := (· ⊔ ·)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ e := sup_le (h₁ e) (h₂ e)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ e := le_inf (h₁ e) (h₂ e)
  le_sup_inf A B C e x := le_sup_inf (x := A e x) (y := B e x) (z := C e x)

end IVFuzzySoftSet

/-- **Soft inclusion** (`IntervalValuedSbetaCov.tex:185`): for two interval-valued fuzzy soft
pairs $(F, A)$ and $(G, B)$ over $U$ with $A, B \subseteq E$, $(F, A) \subset (G, B)$ holds when
$A \subseteq B$ and $F(e) \subset G(e)$ for every $e \in A$. -/
def IsSoftSubpair {U E : Type*} (F : E → IVFuzzySet U) (A : Set E)
    (G : E → IVFuzzySet U) (B : Set E) : Prop :=
  A ⊆ B ∧ ∀ e ∈ A, F e ≤ G e

@[simp, grind =]
lemma isSoftSubpair_iff {U E : Type*} {F G : E → IVFuzzySet U} {A B : Set E} :
    IsSoftSubpair F A G B ↔ A ⊆ B ∧ ∀ e ∈ A, F e ≤ G e := by rfl

/-- **Theorem 2.9 (1a)**: $A \cap B = B \cap A$ for interval-valued fuzzy soft
sets. -/
theorem ivFuzzySoftSet_inter_comm {U E : Type*} (A B : IVFuzzySoftSet U E) :
    A ⊓ B = B ⊓ A :=
  inf_comm A B

/-- **Theorem 2.9 (1b)**: $A \cup B = B \cup A$ for interval-valued fuzzy soft
sets. -/
theorem ivFuzzySoftSet_union_comm {U E : Type*} (A B : IVFuzzySoftSet U E) :
    A ⊔ B = B ⊔ A :=
  sup_comm A B

/-- **Theorem 2.9 (2a)**: $(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$ for
interval-valued fuzzy soft sets. -/
theorem ivFuzzySoftSet_union_inter_distrib_right {U E : Type*}
    (A B C : IVFuzzySoftSet U E) :
    (A ⊔ B) ⊓ C = (A ⊓ C) ⊔ (B ⊓ C) :=
  inf_sup_right A B C

/-- **Theorem 2.9 (2b)**: $(A \cap B) \cup C = (A \cup C) \cap (B \cup C)$ for
interval-valued fuzzy soft sets. -/
theorem ivFuzzySoftSet_inter_union_distrib_right {U E : Type*}
    (A B C : IVFuzzySoftSet U E) :
    (A ⊓ B) ⊔ C = (A ⊔ C) ⊓ (B ⊔ C) :=
  sup_inf_right A B C

/-- **Theorem 2.9 (3a)**: $(A \cap B) \cap C = A \cap (B \cap C)$ for
interval-valued fuzzy soft sets. -/
theorem ivFuzzySoftSet_inter_assoc {U E : Type*} (A B C : IVFuzzySoftSet U E) :
    (A ⊓ B) ⊓ C = A ⊓ (B ⊓ C) :=
  inf_assoc A B C

/-- **Theorem 2.9 (3b)**: $(A \cup B) \cup C = A \cup (B \cup C)$ for
interval-valued fuzzy soft sets. -/
theorem ivFuzzySoftSet_union_assoc {U E : Type*} (A B C : IVFuzzySoftSet U E) :
    (A ⊔ B) ⊔ C = A ⊔ (B ⊔ C) :=
  sup_assoc A B C

/-- **Theorem 2.9 (4)**: $(A^c)^c = A$ for interval-valued fuzzy soft sets. -/
@[simp, grind =]
theorem ivFuzzySoftSet_compl_compl {U E : Type*} (A : IVFuzzySoftSet U E) :
    A.compl.compl = A := by
  apply IVFuzzySoftSet.ext
  funext e
  exact LFuzzySet.ivCompl_ivCompl (A e)

/-- **Theorem 2.9 (5a)**: $(A \cap B)^c = A^c \cup B^c$ for interval-valued fuzzy
soft sets. -/
@[simp, grind =]
theorem ivFuzzySoftSet_compl_inter {U E : Type*} (A B : IVFuzzySoftSet U E) :
    (A ⊓ B).compl = A.compl ⊔ B.compl := by
  apply IVFuzzySoftSet.ext
  funext e
  exact LFuzzySet.ivCompl_inf (A e) (B e)

/-- **Theorem 2.9 (5b)**: $(A \cup B)^c = A^c \cap B^c$ for interval-valued fuzzy
soft sets. -/
@[simp, grind =]
theorem ivFuzzySoftSet_compl_union {U E : Type*} (A B : IVFuzzySoftSet U E) :
    (A ⊔ B).compl = A.compl ⊓ B.compl := by
  apply IVFuzzySoftSet.ext
  funext e
  exact LFuzzySet.ivCompl_sup (A e) (B e)

/-- **Theorem 2.9 (combined)**: All five algebraic laws (commutativity,
distributivity, associativity, double complementation, and De Morgan duality) for interval-valued
fuzzy soft sets $A, B, C$. -/
theorem ivFuzzySoftSet_algebraic_laws {U E : Type*} (A B C : IVFuzzySoftSet U E) :
    (A ⊓ B = B ⊓ A ∧ A ⊔ B = B ⊔ A) ∧
      ((A ⊔ B) ⊓ C = (A ⊓ C) ⊔ (B ⊓ C) ∧ (A ⊓ B) ⊔ C = (A ⊔ C) ⊓ (B ⊔ C)) ∧
      ((A ⊓ B) ⊓ C = A ⊓ (B ⊓ C) ∧ (A ⊔ B) ⊔ C = A ⊔ (B ⊔ C)) ∧
      A.compl.compl = A ∧
      ((A ⊓ B).compl = A.compl ⊔ B.compl ∧ (A ⊔ B).compl = A.compl ⊓ B.compl) :=
  ⟨⟨ivFuzzySoftSet_inter_comm A B, ivFuzzySoftSet_union_comm A B⟩,
    ⟨ivFuzzySoftSet_union_inter_distrib_right A B C,
      ivFuzzySoftSet_inter_union_distrib_right A B C⟩,
    ⟨ivFuzzySoftSet_inter_assoc A B C, ivFuzzySoftSet_union_assoc A B C⟩,
    ivFuzzySoftSet_compl_compl A,
    ⟨ivFuzzySoftSet_compl_inter A B, ivFuzzySoftSet_compl_union A B⟩⟩

/-- **Theorem 2.9 on $IF(U)$**: All five algebraic laws (commutativity,
distributivity, associativity, double complementation, and De Morgan duality) directly on
interval-valued fuzzy sets $A, B, C \in IF(U)$ (the form invoked in Section 4). -/
theorem ivFuzzySet_algebraic_laws {U : Type*} (A B C : IVFuzzySet U) :
    (A ⊓ B = B ⊓ A ∧ A ⊔ B = B ⊔ A) ∧
      ((A ⊔ B) ⊓ C = (A ⊓ C) ⊔ (B ⊓ C) ∧ (A ⊓ B) ⊔ C = (A ⊔ C) ⊓ (B ⊔ C)) ∧
      ((A ⊓ B) ⊓ C = A ⊓ (B ⊓ C) ∧ (A ⊔ B) ⊔ C = A ⊔ (B ⊔ C)) ∧
      ivCompl (ivCompl A) = A ∧
      (ivCompl (A ⊓ B) = ivCompl A ⊔ ivCompl B ∧ ivCompl (A ⊔ B) = ivCompl A ⊓ ivCompl B) :=
  ⟨⟨inf_comm A B, sup_comm A B⟩,
    ⟨by apply LFuzzySet.ext; funext x; exact inf_sup_right (A x) (B x) (C x),
      by apply LFuzzySet.ext; funext x; exact sup_inf_right (A x) (B x) (C x)⟩,
    ⟨inf_assoc A B C, sup_assoc A B C⟩,
    LFuzzySet.ivCompl_ivCompl A,
    ⟨LFuzzySet.ivCompl_inf A B, LFuzzySet.ivCompl_sup A B⟩⟩

/-! ### Section 3.1: Interval-valued fuzzy soft coverings and $\beta$-coverings -/

/-- **Definition 3.1**: Let $A \subseteq E$ and $F : E \to IF(U)$. The pair $(F, A)$ is an
**interval-valued fuzzy soft covering** over $U$ if $I^U \subseteq \bigcup_{e \in A} F(e)$. -/
def IsIVFuzzySoftCovering {U E : Type*} (F : E → IVFuzzySet U) (A : Set E) : Prop :=
  ivUniv U ≤ ⨆ e ∈ A, F e

lemma isIVFuzzySoftCovering_def {U E : Type*} (F : E → IVFuzzySet U) (A : Set E) :
    IsIVFuzzySoftCovering F A ↔ ivUniv U ≤ ⨆ e ∈ A, F e := by rfl

@[simp, grind =]
lemma isIVFuzzySoftCovering_iff {U E : Type*} {F : E → IVFuzzySet U} {A : Set E} :
    IsIVFuzzySoftCovering F A ↔ ∀ x : U, (⨆ e ∈ A, F e) x = ⊤ := by
  simp [IsIVFuzzySoftCovering, ivUniv, top_le_iff, LFuzzySet.ext_iff, funext_iff]

/-- **Definition 3.1 (`IntervalValuedSbetaCov.tex:228`)**: An **interval-valued fuzzy soft
covering approximation space** $(U, F, A)$. -/
@[ext]
structure IVFuzzySoftCoveringSpace (U E : Type*) where
  /-- Parameter-indexed family $F : E \to IF(U)$. -/
  F : E → IVFuzzySet U
  /-- Active parameter subset $A \subseteq E$. -/
  A : Set E
  /-- Covering condition $I^U \subseteq \bigcup_{e \in A} F(e)$. -/
  isCovering : IsIVFuzzySoftCovering F A

/-- **Definition 3.2**: Given an interval-valued number $\beta$ and $F : E \to IF(U)$, the pair
$(F, A)$ is an **interval-valued fuzzy soft $\beta$-covering** over $U$ if
$\beta \le (\bigcup_{e \in A} F(e))(x)$ for every $x \in U$. -/
def IsIVFuzzySoftBetaCovering {U E : Type*} (F : E → IVFuzzySet U) (A : Set E)
    (β : IntervalValue) : Prop :=
  ∀ x : U, β ≤ (⨆ e ∈ A, F e) x

@[simp, grind =]
lemma isIVFuzzySoftBetaCovering_iff {U E : Type*} {F : E → IVFuzzySet U} {A : Set E}
    {β : IntervalValue} :
    IsIVFuzzySoftBetaCovering F A β ↔ ∀ x : U, β ≤ (⨆ e ∈ A, F e) x := by rfl

/-- Downward monotonicity of $\beta$-covering in the threshold $\beta$. -/
theorem IsIVFuzzySoftBetaCovering.of_le {U E : Type*} {F : E → IVFuzzySet U} {A : Set E}
    {β₁ β₂ : IntervalValue} (hcov : IsIVFuzzySoftBetaCovering F A β₂) (hβ : β₁ ≤ β₂) :
    IsIVFuzzySoftBetaCovering F A β₁ :=
  fun x ↦ hβ.trans (hcov x)

/-- Every interval-valued fuzzy soft covering $(F, A)$ is a $\beta$-covering for every
interval-valued number $\beta$. -/
theorem IsIVFuzzySoftCovering.isBetaCovering {U E : Type*} {F : E → IVFuzzySet U} {A : Set E}
    (hcov : IsIVFuzzySoftCovering F A) (β : IntervalValue) :
    IsIVFuzzySoftBetaCovering F A β :=
  fun x ↦ le_top.trans (hcov x)

/-- **Definition 3.2**: An **interval-valued fuzzy soft $\beta$-covering approximation space**
(IFS$\beta$CAS) $T = (U, F, A)_{\beta}$. -/
@[ext]
structure IVFuzzySoftBetaCoveringSpace (U E : Type*) where
  /-- Parameter-indexed mapping $F : E \to IF(U)$. -/
  F : E → IVFuzzySet U
  /-- Parameter subset $A \subseteq E$. -/
  A : Set E
  /-- Threshold interval-valued number $\beta \in \mathcal{I}([0, 1])$. -/
  beta : IntervalValue
  /-- Proof that $(F, A)$ is an interval-valued fuzzy soft $\beta$-covering over $U$. -/
  isBetaCovering : IsIVFuzzySoftBetaCovering F A beta

namespace IVFuzzySoftBetaCoveringSpace

variable {U E : Type*}

/-- Pointwise covering inequality $\beta \le (\bigcup_{e \in A} F(e))(x)$ in
$T = (U, F, A)_\beta$. -/
theorem beta_le_biSup_apply (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) :
    T.beta ≤ (⨆ e ∈ T.A, T.F e) x :=
  T.isBetaCovering x

/-- Re-thresholding an IFS$\beta_2$CAS $T = (U, F, A)_{\beta_2}$ at a lower threshold
$\beta_1 \le \beta_2$. -/
def ofBetaLE (T : IVFuzzySoftBetaCoveringSpace U E) {β₁ : IntervalValue} (hβ : β₁ ≤ T.beta) :
    IVFuzzySoftBetaCoveringSpace U E where
  F := T.F
  A := T.A
  beta := β₁
  isBetaCovering := T.isBetaCovering.of_le hβ

@[simp, grind =]
lemma ofBetaLE_F (T : IVFuzzySoftBetaCoveringSpace U E) {β₁ : IntervalValue}
    (hβ : β₁ ≤ T.beta) : (T.ofBetaLE hβ).F = T.F := by rfl

@[simp, grind =]
lemma ofBetaLE_A (T : IVFuzzySoftBetaCoveringSpace U E) {β₁ : IntervalValue}
    (hβ : β₁ ≤ T.beta) : (T.ofBetaLE hβ).A = T.A := by rfl

@[simp, grind =]
lemma ofBetaLE_beta (T : IVFuzzySoftBetaCoveringSpace U E) {β₁ : IntervalValue}
    (hβ : β₁ ≤ T.beta) : (T.ofBetaLE hβ).beta = β₁ := by rfl

end IVFuzzySoftBetaCoveringSpace

/-- Canonical promotion of an `IVFuzzySoftCoveringSpace` $(U, F, A)$ to an
`IVFuzzySoftBetaCoveringSpace` $(U, F, A)_{\beta}$ at any threshold $\beta$. -/
def IVFuzzySoftCoveringSpace.toBetaCoveringSpace {U E : Type*}
    (S : IVFuzzySoftCoveringSpace U E) (β : IntervalValue) :
    IVFuzzySoftBetaCoveringSpace U E where
  F := S.F
  A := S.A
  beta := β
  isBetaCovering := S.isCovering.isBetaCovering β

end Papers.arxiv_2404_07230

end
