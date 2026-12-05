module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.SecondOrder
public import Papers.arxiv_2401_16911.GRM.Examples

/-!
# Section VI Examples: Table 2, Example 28, and Joint Non-Vacuity Witness

Formalization of the second-order part of Section VI (`\label{examples}`, `main.tex` lines
550–595) of José Joaquín Bernal, *"Generalized Reed-Muller codes: A new construction of information
sets"* (`arXiv:2401.16911v1`):

* **Table 2** (`\label{Tabla2order}`, `main.tex` lines 556–573): verification of all 13
  second-order decompositions for $q \in \{3, 5\}$ and $3 \le m \le 10$.
* **Example 28** (`main.tex` lines 580–592) and **Remark 27** for second-order codes (`main.tex`
  line 594): $q = 5, m = 3, n = 124, r_1 = 4, r_2 = 31, a = 1$, $\gamma_1 = \emptyset$, $\gamma_2$,
  $\gamma_3$, $T^{-1}(\Gamma) = \{0, 1, 4, 32, 33, 36, 64, 93, 96\}$ for $R_5^*(9, 3)$ and
  $R_5(2, 3)$, primitive $124$-th root existence in `GaloisField 5 3`, and two distinct information
  sets from distinct isomorphisms $T$.
* **Joint non-vacuity witness** (`exists_secondOrder_nonempty_blocks_witness`): instantiation of
  Theorem 24 and Corollary 25 over $\mathbb{F}_3$ and `GaloisField 3 6` at
  $(q, m, r_1, r_2, a, b) = (3, 6, 8, 91, 2, 3)$, where all three blocks $\gamma_1, \gamma_2,
  \gamma_3$ are simultaneously nonempty.

## Main declarations

* `Papers.«arxiv-2401.16911».IsSuitableSecondOrderDecomp`,
  `Papers.«arxiv-2401.16911».table2ValidRows`,
  `Papers.«arxiv-2401.16911».table2_valid_rows_suitable`.
* `Papers.«arxiv-2401.16911».example28Equiv`,
  `Papers.«arxiv-2401.16911».isCheckPositions_example28`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_example28`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_dual_example28`,
  `Papers.«arxiv-2401.16911».exists_example28_grmCode_witness`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_example28_field`,
  `Papers.«arxiv-2401.16911».exists_example28_grmCode_field_witness`,
  `Papers.«arxiv-2401.16911».example28_distinct_informationSets`.
* `Papers.«arxiv-2401.16911».witness36Equiv`,
  `Papers.«arxiv-2401.16911».exists_secondOrder_nonempty_blocks_witness`.

## Source correspondence

* `main.tex`: Section VI.B (`main.tex` lines 550–595), including
  Table 2 (`\label{Tabla2order}`), Example 28, and the second-order note referencing Remark 27
  (`\label{obs1order}`).

## Formalization notes

None (see `GRM/Examples.lean` for Table 1, and `README.md#formalization-notes` for all source
errata).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Second-order decomposition rows and Example 28 ($q = 5, m = 3, r_1 = 4, r_2 = 31$) -/

section SecondOrderExamples

local instance instFactPrimeFive_examples : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instNeZero124_examples : NeZero (5 ^ 3 - 1) := ⟨by decide⟩
local instance instNeZero124Card_examples : NeZero (Fintype.card (ZMod 5) ^ (1 * 3) - 1) :=
  ⟨by rw [ZMod.card]; decide⟩
local instance instNeZero4Card_examples : NeZero (Fintype.card (ZMod 5) ^ 1 - 1) :=
  ⟨by rw [ZMod.card]; decide⟩

/-- Suitability condition for a second-order decomposition $(q, m, r_1, a)$:
$2 < q$, $0 < a$, $a \mid m$, $1 < m / a$, $r_1 = q^a - 1 > 1$,
$r_2 = (q^m - 1)/r_1 > 1$, $q^m - 1 = r_1 r_2$, and $\gcd(r_1, r_2) = 1$. -/
def IsSuitableSecondOrderDecomp (q m r₁ a : ℕ) : Prop :=
  let r₂ := (q ^ m - 1) / r₁
  2 < q ∧ 0 < a ∧ a ∣ m ∧ 1 < m / a ∧ r₁ = q ^ a - 1 ∧ 1 < r₁ ∧ 1 < r₂ ∧
    q ^ m - 1 = r₁ * r₂ ∧ Nat.Coprime r₁ r₂

@[simp, grind =]
theorem isSuitableSecondOrderDecomp_iff {q m r₁ a : ℕ} :
    IsSuitableSecondOrderDecomp q m r₁ a ↔
      2 < q ∧ 0 < a ∧ a ∣ m ∧ 1 < m / a ∧ r₁ = q ^ a - 1 ∧ 1 < r₁ ∧
        1 < (q ^ m - 1) / r₁ ∧ q ^ m - 1 = r₁ * ((q ^ m - 1) / r₁) ∧
        Nat.Coprime r₁ ((q ^ m - 1) / r₁) :=
  Iff.rfl

/-- The 13 second-order decomposition entries $(q, m, r_1, a)$ for $q \in \{3, 5\}$ and
$3 \le m \le 10$. -/
def table2ValidRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 3, 2, 1), (3, 5, 2, 1), (3, 6, 8, 2), (3, 7, 2, 1), (3, 9, 2, 1), (3, 9, 26, 3),
   (3, 10, 8, 2),
   (5, 3, 4, 1), (5, 5, 4, 1), (5, 7, 4, 1), (5, 9, 4, 1), (5, 9, 124, 3), (5, 10, 24, 2)]

/-- All 13 rows in `table2ValidRows` satisfy `IsSuitableSecondOrderDecomp`. -/
theorem table2_valid_rows_suitable :
    ∀ t ∈ table2ValidRows, IsSuitableSecondOrderDecomp t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have h : table2ValidRows.all (fun t ↦
      decide (2 < t.1 ∧ 0 < t.2.2.2 ∧ t.2.2.2 ∣ t.2.1 ∧ 1 < t.2.1 / t.2.2.2 ∧
        t.2.2.1 = t.1 ^ t.2.2.2 - 1 ∧ 1 < t.2.2.1 ∧ 1 < (t.1 ^ t.2.1 - 1) / t.2.2.1 ∧
        t.1 ^ t.2.1 - 1 = t.2.2.1 * ((t.1 ^ t.2.1 - 1) / t.2.2.1) ∧
        Nat.Coprime t.2.2.1 ((t.1 ^ t.2.1 - 1) / t.2.2.1))) = true := by
    decide
  intro t ht
  exact isSuitableSecondOrderDecomp_iff.mpr (of_decide_eq_true (List.all_eq_true.mp h t ht))

/-- The Chinese Remainder additive isomorphism
$T : \mathbb{Z}_{124} \simeq_+ \mathbb{Z}_4 \times \mathbb{Z}_{31}$ with $T(1) = (1, 1)$ for
$q = 5, m = 3, n = 124, r_1 = 4, r_2 = 31, a = 1, b = 3$. -/
def example28Equiv : ZMod 124 ≃+ ZMod 4 × ZMod 31 :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 4 31)).toAddEquiv

theorem example28Equiv_def :
    example28Equiv = (ZMod.chineseRemainder (by decide : Nat.Coprime 4 31)).toAddEquiv := by
  rw [example28Equiv]

@[simp, grind =]
theorem example28Equiv_one : example28Equiv 1 = (1, 1) := by
  decide

/-- For $r_1 = 4, r_2 = 31, a = 1, b = 3$, $\gamma_1 = \emptyset$. -/
theorem secondOrderGamma1_example28 : secondOrderGamma1 4 31 1 3 = ∅ := by
  rw [secondOrderGamma1_def]; decide

/-- For $r_1 = 4, r_2 = 31, a = 1, b = 3$,
$\gamma_2 = \{(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)\}$. -/
theorem secondOrderGamma2_example28 :
    secondOrderGamma2 4 31 1 3 = {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)} := by
  rw [secondOrderGamma2_def]; decide

/-- For $r_1 = 4, r_2 = 31, a = 1, b = 3$, $\gamma_3 = \{(1, 0), (1, 1), (1, 2)\}$. -/
theorem secondOrderGamma3_example28 :
    secondOrderGamma3 4 31 1 3 = {(1, 0), (1, 1), (1, 2)} := by
  rw [secondOrderGamma3_def]; decide

/-- For $r_1 = 4, r_2 = 31, a = 1, b = 3$, the check diagram $\Gamma = \gamma_2 \cup \gamma_3$
consists of $\{(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2)\}$. -/
theorem secondOrderCheckDiagram_example28 :
    secondOrderCheckDiagram 4 31 1 3 =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2)} := by
  rw [secondOrderCheckDiagram_def, secondOrderGamma1_example28,
    secondOrderGamma2_example28, secondOrderGamma3_example28]
  decide

/-- The explicit 9-element preimage $T^{-1}(\Gamma) \subseteq \mathbb{Z}_{124}$ under
`example28Equiv`: $\{0, 1, 4, 32, 33, 36, 64, 93, 96\}$. -/
theorem preimage_secondOrderCheckDiagram_example28 :
    Finset.univ.filter (fun x : ZMod 124 ↦ example28Equiv x ∈ secondOrderCheckDiagram 4 31 1 3) =
      ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Finset (ZMod 124)) := by
  rw [secondOrderCheckDiagram_example28]; decide

/-- Set-level equality $T^{-1}(\Gamma) = \{0, 1, 4, 32, 33, 36, 64, 93, 96\} \subseteq
\mathbb{Z}_{124}$. -/
theorem setPreimage_secondOrderCheckDiagram_example28 :
    example28Equiv ⁻¹' (secondOrderCheckDiagram 4 31 1 3 : Set (ZMod 4 × ZMod 31)) =
      ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)) := by
  have h := congrArg (fun s : Finset (ZMod 124) ↦ (s : Set (ZMod 124)))
    preimage_secondOrderCheckDiagram_example28
  simpa [Set.ext_iff] using h

/-- Over $F = \mathbb{F}_5$ (`ZMod 5`),
$T^{-1}(\Gamma) = \{0, 1, 4, 32, 33, 36, 64, 93, 96\}$ is a set of check positions for
$R_5^*(9, 3)$. -/
theorem isCheckPositions_example28 {E : Type*} [Field E] [Algebra (ZMod 5) E]
    {α : E} (hα : IsPrimitiveRoot α 124) :
    IsCheckPositions (puncturedGRMCode (ZMod 5) 5 3 9 α)
      ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)) := by
  rw [← setPreimage_secondOrderCheckDiagram_example28]
  exact isCheckPositions_puncturedGRMCode_dual_secondOrder (F := ZMod 5) (a := 1) (b := 3)
    (r₂ := 31) (by decide) (by decide) (by decide) example28Equiv hα

/-- Over $F = \mathbb{F}_5$ (`ZMod 5`),
$\{\mathrm{none}\} \cup \mathrm{some}'' \{0, 1, 4, 32, 33, 36, 64, 93, 96\}$ is an information set
for $R_5(2, 3)$. -/
theorem isInformationSet_grmCode_example28 {E : Type*} [Field E] [Algebra (ZMod 5) E]
    {α : E} (hα : IsPrimitiveRoot α 124) :
    TauCeti.IsInformationSet (grmCode (ZMod 5) 5 3 2 α)
      (insert none (some '' ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)))) := by
  rw [← setPreimage_secondOrderCheckDiagram_example28]
  exact isInformationSet_grmCode_secondOrder (F := ZMod 5) (a := 1) (b := 3) (r₂ := 31)
    (by decide) (by decide) (by decide) example28Equiv hα

/-- Over $F = \mathbb{F}_5$, $\mathrm{some}'' \{0, 1, 4, 32, 33, 36, 64, 93, 96\}^c$ is an
information set for $R_5(9, 3)$. -/
theorem isInformationSet_grmCode_dual_example28 {E : Type*} [Field E] [Algebra (ZMod 5) E]
    {α : E} (hα : IsPrimitiveRoot α 124) :
    TauCeti.IsInformationSet (grmCode (ZMod 5) 5 3 9 α)
      (some '' ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124))ᶜ) := by
  rw [← setPreimage_secondOrderCheckDiagram_example28]
  exact isInformationSet_grmCode_dual_secondOrder (F := ZMod 5) (a := 1) (b := 3) (r₂ := 31)
    (by decide) (by decide) (by decide) example28Equiv hα

/-- Existence of a primitive $124$-th root of unity in `GaloisField 5 3`. -/
theorem exists_isPrimitiveRoot_galoisField_five_three :
    ∃ α : GaloisField 5 3, IsPrimitiveRoot α 124 :=
  exists_isPrimitiveRoot_galoisField 5 3 (by decide)

/-- Non-vacuity witness for $R_5(2, 3)$ over $\mathbb{F}_5$ and `GaloisField 5 3`. -/
theorem exists_example28_grmCode_witness :
    ∃ α : GaloisField 5 3,
      IsPrimitiveRoot α 124 ∧
      IsCheckPositions (puncturedGRMCode (ZMod 5) 5 3 9 α)
        ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)) ∧
      TauCeti.IsInformationSet (grmCode (ZMod 5) 5 3 2 α)
        (insert none (some '' ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)))) := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField_five_three
  exact ⟨α, hα, isCheckPositions_example28 hα, isInformationSet_grmCode_example28 hα⟩

/-- Literal field-element information set: for any field $E$ of cardinality $125 = 124 + 1$
extending $\mathbb{F}_5$ and primitive $124$-th root of unity $\alpha \in E$,
$\{0\} \cup \{\alpha^i \mid i \in \{0, 1, 4, 32, 33, 36, 64, 93, 96\}\}$ is an information set for
$R_5(2, 3)$ transferred to `E`. -/
theorem isInformationSet_grmCode_example28_field {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 5) E] {α : E} (hα : IsPrimitiveRoot α 124)
    (hcard : Fintype.card E = 124 + 1) :
    TauCeti.IsInformationSet
      (TauCeti.reindex (grmCode (ZMod 5) 5 3 2 α) (fieldExpEnum 124 hα hcard).symm)
      (insert (0 : E) ((fun i : ZMod 124 ↦ α ^ i.val) ''
        ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)))) := by
  rw [← fieldExpEnum_image_insert_none hα hcard
      ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)),
    Equiv.image_eq_preimage_symm (fieldExpEnum 124 hα hcard),
    TauCeti.isInformationSet_reindex_iff]
  exact isInformationSet_grmCode_example28 hα

/-- Non-vacuity witness for the literal field-element information set of $R_5(2, 3)$ over
$\mathbb{F}_5$ and `GaloisField 5 3`. -/
theorem exists_example28_grmCode_field_witness :
    ∃ (inst : Fintype (GaloisField 5 3)) (α : GaloisField 5 3) (hα : IsPrimitiveRoot α 124)
      (hcard : @Fintype.card (GaloisField 5 3) inst = 124 + 1),
      TauCeti.IsInformationSet
        (TauCeti.reindex (grmCode (ZMod 5) 5 3 2 α)
          (@fieldExpEnum (GaloisField 5 3) 124 _ _ inst α hα hcard).symm)
        (insert (0 : GaloisField 5 3) ((fun i : ZMod 124 ↦ α ^ i.val) ''
          ({0, 1, 4, 32, 33, 36, 64, 93, 96} : Set (ZMod 124)))) := by
  let inst : Fintype (GaloisField 5 3) := Fintype.ofFinite (GaloisField 5 3)
  let _ : Fintype (GaloisField 5 3) := inst
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField_five_three
  have hcard : @Fintype.card (GaloisField 5 3) inst = 124 + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 3 (by decide)]
    norm_num
  exact ⟨inst, α, hα, hcard, isInformationSet_grmCode_example28_field hα hcard⟩

/-- Alternative additive isomorphism $\mathbb{Z}_{124} \simeq_+ \mathbb{Z}_4 \times \mathbb{Z}_{31}$
sending $1 \mapsto (3, 1)$ for $R_5(2, 3)$. -/
def example28EquivAlt : ZMod 124 ≃+ ZMod 4 × ZMod 31 :=
  (mulUnitAddEquiv ⟨63, 63, by decide, by decide⟩).trans example28Equiv

/-- Different isomorphisms `example28Equiv` and `example28EquivAlt` produce two genuine, distinct
information sets for $R_5(2, 3)$. -/
theorem example28_distinct_informationSets {E : Type*} [Field E] [Algebra (ZMod 5) E]
    {α : E} (hα : IsPrimitiveRoot α 124) :
    let Γ : Set (ZMod 4 × ZMod 31) := (secondOrderCheckDiagram 4 31 1 3 : Set (ZMod 4 × ZMod 31))
    let I₁ : Set (Option (ZMod 124)) := insert none (some '' (example28Equiv ⁻¹' Γ))
    let I₂ : Set (Option (ZMod 124)) := insert none (some '' (example28EquivAlt ⁻¹' Γ))
    TauCeti.IsInformationSet (grmCode (ZMod 5) 5 3 2 α) I₁ ∧
      TauCeti.IsInformationSet (grmCode (ZMod 5) 5 3 2 α) I₂ ∧
      I₁ ≠ I₂ := by
  refine ⟨isInformationSet_grmCode_secondOrder (F := ZMod 5) (a := 1) (b := 3) (r₂ := 31)
      (by decide) (by decide) (by decide) example28Equiv hα,
    isInformationSet_grmCode_secondOrder (F := ZMod 5) (a := 1) (b := 3) (r₂ := 31)
      (by decide) (by decide) (by decide) example28EquivAlt hα, fun heq ↦ ?_⟩
  have h1 : (some (1 : ZMod 124)) ∈ insert (none : Option (ZMod 124))
      (some '' (example28Equiv ⁻¹'
        (secondOrderCheckDiagram 4 31 1 3 : Set (ZMod 4 × ZMod 31)))) := by
    rw [setPreimage_secondOrderCheckDiagram_example28]; simp
  rw [heq] at h1
  rcases h1 with hnone | ⟨x, hx, hxq⟩
  · cases hnone
  · have hmem : (1 : ZMod 124) ∈ example28EquivAlt ⁻¹'
        (secondOrderCheckDiagram 4 31 1 3 : Set (ZMod 4 × ZMod 31)) := by
      cases hxq; exact hx
    have heval : example28EquivAlt 1 = (3, 1) := by
      rw [example28EquivAlt, AddEquiv.trans_apply, mulUnitAddEquiv_apply, mul_one]
      decide
    have hdiag : example28EquivAlt 1 ∈ secondOrderCheckDiagram 4 31 1 3 := hmem
    rw [heval, secondOrderCheckDiagram_example28] at hdiag
    revert hdiag; decide

end SecondOrderExamples

/-! ### 2. Joint witness with all three blocks $\gamma_1, \gamma_2, \gamma_3$ nonempty -/

section JointWitness

local instance instFactPrimeThree_witness36 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instNeZero728_witness36 : NeZero (3 ^ 6 - 1) := ⟨by decide⟩
local instance instNeZero728Card_witness36 : NeZero (Fintype.card (ZMod 3) ^ (2 * 3) - 1) :=
  ⟨by rw [ZMod.card]; decide⟩
local instance instNeZero8Card_witness36 : NeZero (Fintype.card (ZMod 3) ^ 2 - 1) :=
  ⟨by rw [ZMod.card]; decide⟩

/-- The CRT additive isomorphism $\mathbb{Z}_{728} \simeq_+ \mathbb{Z}_8 \times \mathbb{Z}_{91}$
for $(q, m, r_1, a) = (3, 6, 8, 2)$, $b = 3$, $r_2 = 91$. -/
def witness36Equiv : ZMod 728 ≃+ ZMod 8 × ZMod 91 :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 8 91)).toAddEquiv

/-- Existence of a primitive $728$-th root of unity in `GaloisField 3 6`. -/
theorem exists_isPrimitiveRoot_galoisField_three_six :
    ∃ α : GaloisField 3 6, IsPrimitiveRoot α 728 :=
  exists_isPrimitiveRoot_galoisField 3 6 (by decide)

/-- Joint non-vacuity witness for the second-order check-position and information-set construction:
at $(q, m, r_1, r_2, a, b) = (3, 6, 8, 91, 2, 3)$ over $F = \mathbb{F}_3$ and
$E = \mathrm{GaloisField}\ 3\ 6$, all three blocks $\gamma_1, \gamma_2, \gamma_3$ are
simultaneously nonempty, $T^{-1}(\Gamma)$ is a check-position set for $R_3^*(9, 6)$, and
$\{\mathrm{none}\} \cup \mathrm{some}'' T^{-1}(\Gamma)$ is an information set for $R_3(2, 6)$. -/
theorem exists_secondOrder_nonempty_blocks_witness :
    ∃ α : GaloisField 3 6,
      IsPrimitiveRoot α 728 ∧
      (secondOrderGamma1 8 91 2 3).Nonempty ∧
      (secondOrderGamma2 8 91 2 3).Nonempty ∧
      (secondOrderGamma3 8 91 2 3).Nonempty ∧
      IsCheckPositions (puncturedGRMCode (ZMod 3) 3 6 9 α)
        (witness36Equiv ⁻¹' (secondOrderCheckDiagram 8 91 2 3 : Set (ZMod 8 × ZMod 91))) ∧
      TauCeti.IsInformationSet (grmCode (ZMod 3) 3 6 2 α)
        (insert none (some '' (witness36Equiv ⁻¹'
          (secondOrderCheckDiagram 8 91 2 3 : Set (ZMod 8 × ZMod 91))))) := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField_three_six
  have hg1 : (secondOrderGamma1 8 91 2 3).Nonempty :=
    ⟨(0, 0), mem_secondOrderGamma1_iff.mpr (by decide)⟩
  have hg2 : (secondOrderGamma2 8 91 2 3).Nonempty :=
    ⟨(1, 0), mem_secondOrderGamma2_iff.mpr (by decide)⟩
  have hg3 : (secondOrderGamma3 8 91 2 3).Nonempty :=
    ⟨(3, 0), mem_secondOrderGamma3_iff.mpr (by decide)⟩
  refine ⟨α, hα, hg1, hg2, hg3,
    isCheckPositions_puncturedGRMCode_dual_secondOrder (F := ZMod 3) (a := 2) (b := 3) (r₂ := 91)
      (by decide) (by decide) (by decide) witness36Equiv hα,
    isInformationSet_grmCode_secondOrder (F := ZMod 3) (a := 2) (b := 3) (r₂ := 91)
      (by decide) (by decide) (by decide) witness36Equiv hα⟩

end JointWitness

end Papers.arxiv_2401_16911
