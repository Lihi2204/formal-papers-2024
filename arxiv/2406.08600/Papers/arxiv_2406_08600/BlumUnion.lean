module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "A
   Refinement of the McCreight-Meyer Union Theorem", arXiv:2406.08600,
   https://arxiv.org/abs/2406.08600, DOI: https://doi.org/10.1007/s00153-026-01036-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.WordBlumMeasure
public import Papers.arxiv_2406_08600.AcceptableCollection

import PaperLib.Computability.Complexity.UnionTheorem

/-!
# Blum Complexity Measures, the McCreight-Meyer Union Theorem, and Fortnow's Conjecture

Formalization of Section 2.2 (The Blum Axioms), Section 2.3 (The McCreight-Meyer Union Theorem),
and Conjecture A (Fortnow's conjecture) of Matthew Fox and Chaitanya Karamchedu, *A Refinement of
the McCreight-Meyer Union Theorem* (`arXiv:2406.08600`), under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2406_08600.blumClass`, `charFun`, `blumLangClass`: Definition 2.2 (lines
  220--244) recalling the Blum function class `C_Φ(t)` and Blum language class `L_Φ(t)` over a
  finite non-unary alphabet `α` on `PaperLib.Computability.WordBlumMeasure`.
- `Papers.arxiv_2406_08600.IsPartrecBlumList`, `FortnowConjecture`: Conjecture A
  (`\label{conj:mainconj}`, lines 151--154; restated as `\label{conj:mainconj2}`, lines 306--309),
  stated strictly as a `Prop` definition without any kernel axiom.

## Main results

- `Papers.arxiv_2406_08600.mccreight_meyer_union_theorem`: Theorem 2.1 (`\label{thm:MMTheorem}`,
  lines 252--260), the non-decreasing McCreight-Meyer Union Theorem under conditions (a)--(d).
- `Papers.arxiv_2406_08600.mccreight_meyer_union_theorem_standard`: the classical (a)--(b)
  McCreight-Meyer Union Theorem noted on line 262.
- `Papers.arxiv_2406_08600.finite_blum_union_theorem`: Proposition 2.3
  (`\label{prop:mainprop1}`, lines 278--290), exhibiting a single total computable non-decreasing
  bound `t_f` simultaneously satisfying `C_{Φ_i}(t_f) = ⋃_{f ∈ f} C_{Φ_i}(f)` for every member of a
  finite family of Blum measures.
- `Papers.arxiv_2406_08600.finite_blum_lang_union_theorem`: Proposition 5.3
  (`\label{prop:mainprop}`, lines 599--607), the language-class specialization of Proposition 2.3
  for acceptable collections.
-/

public section

namespace Papers.arxiv_2406_08600

open Filter PaperLib.Computability

/-! ### Section 2.2: Blum complexity classes and Blum language classes (Definition 2.2) -/

/-- The Blum function complexity class `C_Φ(t) = {φ_e ∣ Φ(e, x) ≤ t(|x|) a.e.}` from Definition
2.2 (lines 220--237), recalled on `PaperLib.Computability.WordBlumMeasure`. -/
abbrev blumClass {α : Type*} [Primcodable α] {φ : AcceptableNumbering α}
    (Φ : WordBlumMeasure φ) (t : ℕ → ℕ) : Set (List α →. List α) :=
  Φ.complexityClass t

/-- The characteristic word function `χ_L : Σ* → {0, 1}` of a language `L : Set (List α)` over a
finite non-unary alphabet `α`, using the two canonical distinct symbols `stdSym0 α` (`0`) and
`stdSym1 α` (`1`). -/
noncomputable abbrev charFun {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (L : Set (List α)) : List α → List α :=
  wordCharFun (stdSym0 α) (stdSym1 α) L

/-- `charFun L x = [stdSym1 α]` when `x ∈ L`. -/
theorem charFun_of_mem {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {L : Set (List α)} {x : List α} (hx : x ∈ L) : charFun L x = [stdSym1 α] :=
  wordCharFun_of_mem (stdSym0 α) (stdSym1 α) hx

/-- `charFun L x = [stdSym0 α]` when `x ∉ L`. -/
theorem charFun_of_notMem {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {L : Set (List α)} {x : List α} (hx : x ∉ L) : charFun L x = [stdSym0 α] :=
  wordCharFun_of_notMem (stdSym0 α) (stdSym1 α) hx

/-- `charFun L x = [stdSym1 α]` if and only if `x ∈ L`. -/
@[simp]
theorem charFun_eq_true_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {L : Set (List α)} {x : List α} : charFun L x = [stdSym1 α] ↔ x ∈ L :=
  wordCharFun_eq_true_iff (stdSym0_ne_stdSym1 α)

/-- `charFun L x = [stdSym0 α]` if and only if `x ∉ L`. -/
@[simp]
theorem charFun_eq_false_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {L : Set (List α)} {x : List α} : charFun L x = [stdSym0 α] ↔ x ∉ L :=
  wordCharFun_eq_false_iff (stdSym0_ne_stdSym1 α)

/-- `charFun ∅` is constantly `[stdSym0 α]`. -/
theorem charFun_empty {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α] (x : List α) :
    charFun (∅ : Set (List α)) x = [stdSym0 α] :=
  charFun_of_notMem (Set.notMem_empty x)

/-- The Blum language complexity class `L_Φ(t) = {L ⊆ Σ* ∣ χ_L ∈ C_Φ(t)}` from Section 2.2
(lines 241--244). -/
abbrev blumLangClass {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  Φ.langClass (stdSym0 α) (stdSym1 α) t

/-- Explicit membership criterion for `blumLangClass Φ t`. -/
theorem mem_blumLangClass_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ) {t : ℕ → ℕ} {L : Set (List α)} :
    L ∈ blumLangClass Φ t ↔
      ∃ e : ℕ, (∀ x : List α, charFun L x ∈ φ.eval e x) ∧
        ∀ᶠ x : List α in Filter.cofinite, ∃ m ∈ Φ.cost e x, m ≤ t x.length :=
  Φ.mem_langClass_iff

/-! ### Section 2.3: The McCreight-Meyer Union Theorem and Proposition 2.3 -/

/-- **Theorem 2.1 (McCreight-Meyer Union Theorem)** (`\label{thm:MMTheorem}`, lines 252--260):
for every Blum measure `Φ` over a finite alphabet `α` and every collection `F` satisfying
conditions (a)--(d) (`IsPreAcceptableCollection F`), there exists a total computable function `t`
that (i) is non-decreasing, (ii) dominates every `F i` almost everywhere, and (iii) satisfies
`C_Φ(t) = ⋃ i, C_Φ(F i)`. -/
theorem mccreight_meyer_union_theorem {α : Type*} [Finite α] [Primcodable α]
    {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ) {F : ℕ → ℕ → ℕ}
    (hF : IsPreAcceptableCollection F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      blumClass Φ t = ⋃ i : ℕ, blumClass Φ (F i) :=
  Φ.union_theorem_monotone hF.computable hF.eventually_le hF.monotone hF.exists_unbounded

/-- Classical (a)--(b) form of the McCreight-Meyer Union Theorem (Section 2.3, line 262): under
`IsMonotoneFuncSeq F` alone, there exists a total computable `t` satisfying conclusions (ii) and
(iii) of Theorem 2.1. -/
theorem mccreight_meyer_union_theorem_standard {α : Type*} [Finite α] [Primcodable α]
    {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ) {F : ℕ → ℕ → ℕ}
    (hF : IsMonotoneFuncSeq F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      blumClass Φ t = ⋃ i : ℕ, blumClass Φ (F i) :=
  Φ.union_theorem hF.computable hF.eventually_le

/-- **Proposition 2.3** (`\label{prop:mainprop1}`, lines 278--290): for any finite family
`{Φ_i ∣ i ∈ [ℓ]}` of Blum measures (allowing distinct underlying acceptable Gödel numberings `φ i`)
and any collection `F` satisfying conditions (a)--(d) (`IsPreAcceptableCollection F`), there exists
a total computable function `t` such that (i) `t` is non-decreasing, (ii) `F j ≤ t` almost
everywhere for every `j`, and (iii) `C_{Φ_i}(t) = ⋃ j, C_{Φ_i}(F j)` for every `i : Fin ℓ`. -/
theorem finite_blum_union_theorem {α : Type*} [Finite α] [Primcodable α] {ℓ : ℕ}
    {φs : Fin ℓ → AcceptableNumbering α} (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ} (hF : IsPreAcceptableCollection F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ i : Fin ℓ, blumClass (Φs i) t = ⋃ j : ℕ, blumClass (Φs i) (F j) :=
  WordBlumMeasure.finite_union_theorem_monotone Φs
    hF.computable hF.eventually_le hF.monotone hF.exists_unbounded

/-- **Proposition 5.3** (`\label{prop:mainprop}`, lines 599--607): for any finite family
`{Φ_i ∣ i ∈ [ℓ]}` of Blum measures over a finite non-unary alphabet `α` and any acceptable
collection `F`, there exists a total computable `t` such that (i) `t` is non-decreasing, (ii)
`F j ≤ t` almost everywhere for every `j`, and (iii) `L_{Φ_i}(t) = ⋃ j, L_{Φ_i}(F j)` for every
`i : Fin ℓ`. -/
theorem finite_blum_lang_union_theorem {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {ℓ : ℕ} {φs : Fin ℓ → AcceptableNumbering α} (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ i : Fin ℓ, blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j) :=
  WordBlumMeasure.finite_langClass_union_theorem_monotone (stdSym0 α) (stdSym1 α) Φs
    hF.computable hF.eventually_le hF.monotone hF.exists_unbounded

/-! ### Conjecture A: Fortnow's Conjecture -/

/-- A countable family `Φs : (i : ℕ) → WordBlumMeasure (φs i)` is a **partial recursive list of
Blum measures** if `(i, e, x) ↦ (Φs i).cost e x` is uniformly partial recursive. -/
def IsPartrecBlumList {α : Type*} [Primcodable α] {φs : ℕ → AcceptableNumbering α}
    (Φs : (i : ℕ) → WordBlumMeasure (φs i)) : Prop :=
  Partrec fun p : ℕ × ℕ × List α ↦ (Φs p.1).cost p.2.1 p.2.2

/-- **Conjecture A (Fortnow)** (`\label{conj:mainconj}`, lines 151--154; restated as
`\label{conj:mainconj2}`, lines 306--309): for every partial recursive list `{Φ_i ∣ i ∈ ℕ}` of
Blum measures over an alphabet `α` (stated in the source for finite non-unary `α`) and every total
recursive almost-everywhere monotone list `F = {f_j ∣ j ∈ ℕ}` (`IsMonotoneFuncSeq F`), there exists
a total computable bound `t : ℕ → ℕ` such that `C_{Φ_i}(t) = ⋃ j, C_{Φ_i}(F j)` for all `i : ℕ`.
Formalized strictly as a `Prop` definition; no theorem assumes it as an axiom. -/
def FortnowConjecture (α : Type*) [Primcodable α] : Prop :=
  ∀ (φs : ℕ → AcceptableNumbering α) (Φs : (i : ℕ) → WordBlumMeasure (φs i)) (F : ℕ → ℕ → ℕ),
    IsPartrecBlumList Φs → IsMonotoneFuncSeq F →
      ∃ t : ℕ → ℕ, Computable t ∧
        ∀ i : ℕ, blumClass (Φs i) t = ⋃ j : ℕ, blumClass (Φs i) (F j)

/-- Characterization of `FortnowConjecture α`. -/
theorem fortnowConjecture_iff (α : Type*) [Primcodable α] :
    FortnowConjecture α ↔
      ∀ (φs : ℕ → AcceptableNumbering α) (Φs : (i : ℕ) → WordBlumMeasure (φs i)) (F : ℕ → ℕ → ℕ),
        Partrec (fun p : ℕ × ℕ × List α ↦ (Φs p.1).cost p.2.1 p.2.2) →
        IsMonotoneFuncSeq F →
          ∃ t : ℕ → ℕ, Computable t ∧
            ∀ i : ℕ, blumClass (Φs i) t = ⋃ j : ℕ, blumClass (Φs i) (F j) :=
  Iff.rfl

end Papers.arxiv_2406_08600
