module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v2), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03148.SelfextensionalLogic

/-!
# Normative Systems, Negative Permissions, and Dual Negative Permissions

This module formalizes Section 2.2 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v2`), covering normative systems `N ⊆ Fm × Fm`, internal coherence, almost
inclusion `⊆_c`, the four input/output closures `N_1..N_4` and output operators `out_1^N..out_4^N`,
negative permission systems `P_N` and dual negative permission systems `D_N`, Proposition 2.1
(`P_1^c..P_4^c`), and Proposition 2.2 (`D_1^c` without `⪽_P`, `D_3^c` under `⪽_P`, and repaired
`D_2^c, D_4^c` under `¬_A, ¬_S, ¬_Il`; see `LogicErrataCounterexamples.lean` for the literal
Proposition 2.2 counterexample).

## Main declarations

- `Papers.arxiv_2403_03148.NormativeSystem`,
  `Papers.arxiv_2403_03148.IsInternallyCoherent`,
  `Papers.arxiv_2403_03148.AlmostIncluded`,
  `Papers.arxiv_2403_03148.normImage`,
  `Papers.arxiv_2403_03148.NormClosure`, `Papers.arxiv_2403_03148.outputOp`: normative
  systems, coherence, closure systems `N_1..N_4`, and output operators `out_i^N`.
- `Papers.arxiv_2403_03148.negPerm`, `Papers.arxiv_2403_03148.dualNegPerm`: negative
  permission `P_N` and dual negative permission `D_N`.
- `Papers.arxiv_2403_03148.negPermCompl_prop2_1`,
  `Papers.arxiv_2403_03148.dualNegPermCompl_prop2_2_base`,
  `Papers.arxiv_2403_03148.dualNegPermCompl_prop2_2_odd`,
  `Papers.arxiv_2403_03148.dualNegPermCompl_prop2_2_even_or`: Propositions 2.1 and 2.2.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`), Section 2.2
  (`ssec:i-o logic`, `ssec:negperm`): normative systems, coherence, `N_1..N_4`, `out_1^N..out_4^N`,
  `P_N`, `D_N`, unlabelled Proposition 2.1 (`manuscript.tex` lines 412–428), and unlabelled
  Proposition 2.2 (`manuscript.tex` lines 490–508).

## Formalization Notes

In unlabelled Proposition 2.2 (`manuscript.tex` lines 490–508), closure of `D_2^c` and `D_4^c`
under `(OR)^◁` requires left-involutive negation `¬_Il` (`Cn(φ) ⊆ Cn(¬¬φ)`) via Lemma 2.1(2), in
addition to `¬_A` and `¬_S`; see `README.md#formalization-notes` and
`Papers.arxiv_2403_03148.prop_2_2_even_without_leftInvol_counterexample`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2403_03148

open FirstOrder FirstOrder.Language MatrixLogic

section NormativeDefinitions

variable {L : Language.{u, v}} {P : Type w}

/-- A normative system `N` over `L.Term P` is a set of conditional norms `(α, φ)`. -/
abbrev NormativeSystem (L : Language.{u, v}) (P : Type w) :=
  Set (L.Term P × L.Term P)

/-- A normative system `N` is internally incoherent if there exist `α, φ, ψ` with
`(α, φ), (α, ψ) ∈ N`, `Cn(α) ≠ Fm`, and `Cn({φ, ψ}) = Fm`. -/
def IsInternallyIncoherent (R : SetFmlaRelation L P) (N : NormativeSystem L P) : Prop :=
  ∃ α φ ψ : L.Term P,
    (α, φ) ∈ N ∧ (α, ψ) ∈ N ∧ cn R {α} ≠ Set.univ ∧ cn R {φ, ψ} = Set.univ

/-- A normative system `N` is internally coherent if it is not internally incoherent. -/
def IsInternallyCoherent (R : SetFmlaRelation L P) (N : NormativeSystem L P) : Prop :=
  ¬ IsInternallyIncoherent R N

/-- Almost inclusion `N ⊆_c N'`: `(α, φ) ∈ N` and `Cn(α) ≠ Fm` imply `(α, φ) ∈ N'`. -/
def AlmostIncluded (R : SetFmlaRelation L P) (N N' : NormativeSystem L P) : Prop :=
  ∀ α φ : L.Term P, (α, φ) ∈ N → cn R {α} ≠ Set.univ → (α, φ) ∈ N'

/-- Relational image `N(Γ) = {ψ | ∃ α ∈ Γ, (α, ψ) ∈ N}`. -/
def normImage (N : NormativeSystem L P) (Γ : Set (L.Term P)) : Set (L.Term P) :=
  {ψ | ∃ α ∈ Γ, (α, ψ) ∈ N}

@[simp, grind =]
theorem mem_normImage_iff (N : NormativeSystem L P) (Γ : Set (L.Term P)) (ψ : L.Term P) :
    ψ ∈ normImage N Γ ↔ ∃ α ∈ Γ, (α, ψ) ∈ N := Iff.rfl

/-- Closure `N_i` of a normative system `N` under `(⊤)`, `(SI)`, `(WO)`, `(AND)`, optional
`(OR)` (when `orOpt = some orT`), and optional `(CT)` (when `useCT = true`). -/
inductive NormClosure (R : SetFmlaRelation L P) (topT : L.Term Empty)
    (andT : L.Term (Fin 2)) (orOpt : Option (L.Term (Fin 2))) (useCT : Bool)
    (N : NormativeSystem L P) : L.Term P × L.Term P → Prop
  /-- Every generator `(α, φ) ∈ N` belongs to `N_i`. -/
  | base {α φ : L.Term P} : (α, φ) ∈ N →
      NormClosure R topT andT orOpt useCT N (α, φ)
  /-- Rule `(⊤)`: `(⊤, ⊤) ∈ N_i`. -/
  | top_rule :
      NormClosure R topT andT orOpt useCT N (applyNullary topT, applyNullary topT)
  /-- Rule `(SI)`: `(α, φ) ∈ N_i` and `β ⊢ α` give `(β, φ) ∈ N_i`. -/
  | si {α β φ : L.Term P} :
      NormClosure R topT andT orOpt useCT N (α, φ) → R {β} α →
      NormClosure R topT andT orOpt useCT N (β, φ)
  /-- Rule `(WO)`: `(α, φ) ∈ N_i` and `φ ⊢ ψ` give `(α, ψ) ∈ N_i`. -/
  | wo {α φ ψ : L.Term P} :
      NormClosure R topT andT orOpt useCT N (α, φ) → R {φ} ψ →
      NormClosure R topT andT orOpt useCT N (α, ψ)
  /-- Rule `(AND)`: `(α, φ) ∈ N_i` and `(α, ψ) ∈ N_i` give `(α, φ ∧ ψ) ∈ N_i`. -/
  | and_rule {α φ ψ : L.Term P} :
      NormClosure R topT andT orOpt useCT N (α, φ) →
      NormClosure R topT andT orOpt useCT N (α, ψ) →
      NormClosure R topT andT orOpt useCT N (α, andT.applyBin φ ψ)
  /-- Rule `(OR)` (enabled when `orOpt = some orT`): `(α, φ), (β, φ) ∈ N_i` give
  `(α ∨ β, φ) ∈ N_i`. -/
  | or_rule {orT : L.Term (Fin 2)} (hor : orOpt = some orT) {α β φ : L.Term P} :
      NormClosure R topT andT orOpt useCT N (α, φ) →
      NormClosure R topT andT orOpt useCT N (β, φ) →
      NormClosure R topT andT orOpt useCT N (orT.applyBin α β, φ)
  /-- Rule `(CT)` (enabled when `useCT = true`): `(α, φ), (α ∧ φ, ψ) ∈ N_i` give
  `(α, ψ) ∈ N_i`. -/
  | ct (hct : useCT = true) {α φ ψ : L.Term P} :
      NormClosure R topT andT orOpt useCT N (α, φ) →
      NormClosure R topT andT orOpt useCT N (andT.applyBin α φ, ψ) →
      NormClosure R topT andT orOpt useCT N (α, ψ)

/-- The four closure systems `N_1, N_2, N_3, N_4` as `NormativeSystem L P` sets. -/
def normClosureSet (R : SetFmlaRelation L P) (topT : L.Term Empty) (andT orT : L.Term (Fin 2))
    (useOR useCT : Bool) (N : NormativeSystem L P) : NormativeSystem L P :=
  {p | NormClosure R topT andT (if useOR then some orT else none) useCT N p}

/-- `N ⊆ N_i` for every closure variant. -/
theorem subset_normClosureSet (R : SetFmlaRelation L P) (topT : L.Term Empty)
    (andT orT : L.Term (Fin 2)) (useOR useCT : Bool) (N : NormativeSystem L P) :
    N ⊆ normClosureSet R topT andT orT useOR useCT N :=
  fun _ h ↦ NormClosure.base h

/-- Output operation `out^N(Γ) := N_i(Γ)` associated with a closure `N_i`. -/
def outputOp (R : SetFmlaRelation L P) (topT : L.Term Empty) (andT orT : L.Term (Fin 2))
    (useOR useCT : Bool) (N : NormativeSystem L P) (Γ : Set (L.Term P)) : Set (L.Term P) :=
  normImage (normClosureSet R topT andT orT useOR useCT N) Γ

end NormativeDefinitions

/-! ### Negative Permissions, Dual Negative Permissions, and Propositions 2.1–2.2 -/

section Permissions

variable {L : Language.{u, v}} {P : Type w}

/-- Negative permission system `P_N := {(α, φ) | ∀ ψ, (α, ψ) ∈ N → Cn(φ, ψ) ≠ Fm}`. -/
def negPerm (R : SetFmlaRelation L P) (N : NormativeSystem L P) : NormativeSystem L P :=
  {p | ∀ ψ : L.Term P, (p.1, ψ) ∈ N → cn R {p.2, ψ} ≠ Set.univ}

/-- Membership characterization for `negPerm`. -/
theorem mem_negPerm_iff (R : SetFmlaRelation L P) (N : NormativeSystem L P) (α φ : L.Term P) :
    (α, φ) ∈ negPerm R N ↔ ∀ ψ : L.Term P, (α, ψ) ∈ N → cn R {φ, ψ} ≠ Set.univ := Iff.rfl

/-- Membership characterization for the complement `P_N^c`. -/
theorem mem_negPerm_compl_iff (R : SetFmlaRelation L P) (N : NormativeSystem L P)
    (α φ : L.Term P) :
    (α, φ) ∈ (negPerm R N)ᶜ ↔ ∃ ψ : L.Term P, (α, ψ) ∈ N ∧ cn R {φ, ψ} = Set.univ := by
  simp only [Set.mem_compl_iff, mem_negPerm_iff, not_forall, not_not, exists_prop]

/-- Unnumbered lemma (line 389): If `N` is internally coherent, then `N ⊆_c P_N`. -/
theorem almostIncluded_negPerm_of_coherent (R : SetFmlaRelation L P) (N : NormativeSystem L P)
    (hcoh : IsInternallyCoherent R N) : AlmostIncluded R N (negPerm R N) := by
  intro α φ hN hα ψ hψ hcn
  exact hcoh ⟨α, φ, ψ, hN, hψ, hα, hcn⟩

/-- Unnumbered lemma (line 391): `N ⊆ N'` implies `P_{N'} ⊆ P_N`. -/
theorem negPerm_anti (R : SetFmlaRelation L P) {N N' : NormativeSystem L P}
    (hsub : N ⊆ N') : negPerm R N' ⊆ negPerm R N :=
  fun _ h ψ hψ ↦ h ψ (hsub hψ)

private theorem cn_insert_mono_of_mem {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {φ χ δ : L.Term P} (h : R {φ} χ) : cn R {χ, δ} ⊆ cn R {φ, δ} := by
  refine cn_subset_of_subset_cn R fun u hu ↦ ?_
  rw [mem_cn_iff]
  rcases hu with rfl | hu
  · exact IsConsequenceRelation.mono (R := R) h (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · rcases Set.mem_singleton_iff.mp hu with rfl
    exact IsConsequenceRelation.refl (R := R) (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem cn_or_pair_eq_univ {R : SetFmlaRelation L P}
    {orT : L.Term (Fin 2)} (hor : HasStrongDisjProp R orT) {Γ : Set (L.Term P)}
    {φ ψ : L.Term P} (h1 : cn R (insert φ Γ) = Set.univ)
    (h2 : cn R (insert ψ Γ) = Set.univ) :
    cn R (insert (orT.applyBin φ ψ) Γ) = Set.univ := by
  rw [hor, h1, h2, Set.univ_inter]

/-- Proposition 2.1: Under `∧_P`, `∨_S`, and `⊥_P`, `P_i^c` (for `1 ≤ i ≤ 4`) is closed under
`(⊤)^▷`, `(SI)^▷`, `(WO)^▷`, `(AND)^▷`, plus `(OR)^▷` when `useOR = true` (`i = 2, 4`), plus
`(CT)^▷` when `useCT = true` (`i = 3, 4`). (Note: the source also assumes `⊤_W`, which is not
needed for these four rules.) -/
theorem negPermCompl_prop2_1 {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {botT topT : L.Term Empty} {andT orT : L.Term (Fin 2)}
    (hand : HasConjProp R andT) (hor : HasStrongDisjProp R orT)
    (hbot : HasBotProp R botT) (useOR useCT : Bool) (N : NormativeSystem L P) :
    let Ni := normClosureSet R topT andT orT useOR useCT N
    let Pic := (negPerm R Ni)ᶜ
    ((applyNullary topT, applyNullary botT) ∈ Pic) ∧
    (∀ {α β φ : L.Term P}, (β, φ) ∈ Pic → R {α} β → (α, φ) ∈ Pic) ∧
    (∀ {α φ ψ : L.Term P}, (α, ψ) ∈ Pic → R {φ} ψ → (α, φ) ∈ Pic) ∧
    (∀ {α φ ψ : L.Term P}, (α, φ) ∈ Pic → (α, ψ) ∈ Pic → (α, orT.applyBin φ ψ) ∈ Pic) ∧
    (useOR = true → ∀ {α β φ : L.Term P},
      (α, φ) ∈ Pic → (β, φ) ∈ Pic → (orT.applyBin α β, φ) ∈ Pic) ∧
    (useCT = true → ∀ {α φ ψ : L.Term P},
      (α, φ) ∈ N → (andT.applyBin α φ, ψ) ∈ Pic → (α, ψ) ∈ Pic) := by
  intro Ni Pic
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mem_negPerm_compl_iff R Ni _ _).mpr ⟨applyNullary topT, NormClosure.top_rule, ?_⟩
    exact Set.eq_univ_of_subset (cn_mono R (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      hbot
  · intro α β φ hβφ hαβ
    obtain ⟨χ, hχN, hχcn⟩ := (mem_negPerm_compl_iff R Ni _ _).mp hβφ
    exact (mem_negPerm_compl_iff R Ni _ _).mpr ⟨χ, NormClosure.si hχN hαβ, hχcn⟩
  · intro α φ ψ hαψ hφψ
    obtain ⟨χ, hχN, hχcn⟩ := (mem_negPerm_compl_iff R Ni _ _).mp hαψ
    refine (mem_negPerm_compl_iff R Ni _ _).mpr ⟨χ, hχN, ?_⟩
    exact Set.eq_univ_of_subset (cn_insert_mono_of_mem hφψ) hχcn
  · intro α φ ψ hαφ hαψ
    obtain ⟨χ₁, hχ₁, hcn₁⟩ := (mem_negPerm_compl_iff R Ni _ _).mp hαφ
    obtain ⟨χ₂, hχ₂, hcn₂⟩ := (mem_negPerm_compl_iff R Ni _ _).mp hαψ
    refine (mem_negPerm_compl_iff R Ni _ _).mpr
      ⟨andT.applyBin χ₁ χ₂, NormClosure.and_rule hχ₁ hχ₂, ?_⟩
    have ha1 : R {andT.applyBin χ₁ χ₂} χ₁ := by
      change χ₁ ∈ cn R {andT.applyBin χ₁ χ₂}
      rw [hand]; exact subset_cn R {χ₁, χ₂} (Set.mem_insert χ₁ _)
    have ha2 : R {andT.applyBin χ₁ χ₂} χ₂ := by
      change χ₂ ∈ cn R {andT.applyBin χ₁ χ₂}
      rw [hand]; exact subset_cn R {χ₁, χ₂} (Set.mem_insert_of_mem _ (Set.mem_singleton χ₂))
    have hc1 : cn R {φ, andT.applyBin χ₁ χ₂} = Set.univ := by
      refine Set.eq_univ_of_subset (cn_subset_of_subset_cn R fun u hu ↦ ?_) hcn₁
      rw [mem_cn_iff]
      rcases hu with rfl | hu
      · exact IsConsequenceRelation.refl (R := R) (Set.mem_insert _ _)
      · rcases Set.mem_singleton_iff.mp hu with rfl
        exact IsConsequenceRelation.mono (R := R) ha1
          (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hc2 : cn R {ψ, andT.applyBin χ₁ χ₂} = Set.univ := by
      refine Set.eq_univ_of_subset (cn_subset_of_subset_cn R fun u hu ↦ ?_) hcn₂
      rw [mem_cn_iff]
      rcases hu with rfl | hu
      · exact IsConsequenceRelation.refl (R := R) (Set.mem_insert _ _)
      · rcases Set.mem_singleton_iff.mp hu with rfl
        exact IsConsequenceRelation.mono (R := R) ha2
          (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact cn_or_pair_eq_univ hor hc1 hc2
  · intro horFlag α β φ hαφ hβφ
    obtain ⟨χ₁, hχ₁, hcn₁⟩ := (mem_negPerm_compl_iff R Ni _ _).mp hαφ
    obtain ⟨χ₂, hχ₂, hcn₂⟩ := (mem_negPerm_compl_iff R Ni _ _).mp hβφ
    have h1 : R {χ₁} (orT.applyBin χ₁ χ₂) := by
      have hm := subset_cn R {orT.applyBin χ₁ χ₂} (Set.mem_singleton _)
      rw [hor.to_hasDisjProp] at hm
      exact hm.1
    have h2 : R {χ₂} (orT.applyBin χ₁ χ₂) := by
      have hm := subset_cn R {orT.applyBin χ₁ χ₂} (Set.mem_singleton _)
      rw [hor.to_hasDisjProp] at hm
      exact hm.2
    have hN1 : NormClosure R topT andT (if useOR then some orT else none) useCT N
        (α, orT.applyBin χ₁ χ₂) := NormClosure.wo hχ₁ h1
    have hN2 : NormClosure R topT andT (if useOR then some orT else none) useCT N
        (β, orT.applyBin χ₁ χ₂) := NormClosure.wo hχ₂ h2
    refine (mem_negPerm_compl_iff R Ni _ _).mpr ⟨orT.applyBin χ₁ χ₂,
      NormClosure.or_rule (orT := orT) (by simp only [horFlag, ↓reduceIte]) hN1 hN2, ?_⟩
    have hc1 : cn R (insert χ₁ {φ}) = Set.univ := by
      rw [Set.pair_comm] at hcn₁; exact hcn₁
    have hc2 : cn R (insert χ₂ {φ}) = Set.univ := by
      rw [Set.pair_comm] at hcn₂; exact hcn₂
    have hfin := cn_or_pair_eq_univ hor hc1 hc2
    rwa [Set.pair_comm] at hfin
  · intro hctFlag α φ ψ hαφ hct
    obtain ⟨χ, hχN, hχcn⟩ := (mem_negPerm_compl_iff R Ni _ _).mp hct
    exact (mem_negPerm_compl_iff R Ni _ _).mpr
      ⟨χ, NormClosure.ct hctFlag (NormClosure.base hαφ) hχN, hχcn⟩

/-- Dual negative permission system `D_N := {(α, φ) | ∃ β, (β, φ) ∉ N ∧ Cn(α, β) = Fm}`. -/
def dualNegPerm (R : SetFmlaRelation L P) (N : NormativeSystem L P) : NormativeSystem L P :=
  {p | ∃ β : L.Term P, (β, p.2) ∉ N ∧ cn R {p.1, β} = Set.univ}

/-- Membership characterization for `dualNegPerm`. -/
theorem mem_dualNegPerm_iff (R : SetFmlaRelation L P) (N : NormativeSystem L P)
    (α φ : L.Term P) :
    (α, φ) ∈ dualNegPerm R N ↔ ∃ β : L.Term P, (β, φ) ∉ N ∧ cn R {α, β} = Set.univ := Iff.rfl

/-- Membership characterization for `D_N^c`. -/
theorem mem_dualNegPerm_compl_iff (R : SetFmlaRelation L P) (N : NormativeSystem L P)
    (α φ : L.Term P) :
    (α, φ) ∈ (dualNegPerm R N)ᶜ ↔ ∀ β : L.Term P, cn R {α, β} = Set.univ → (β, φ) ∈ N := by
  simp only [Set.mem_compl_iff, mem_dualNegPerm_iff, not_exists, not_and]
  exact ⟨fun h β hcn ↦ by_contra fun hn ↦ h β hn hcn, fun h β hn hcn ↦ hn (h β hcn)⟩

/-- Proposition 2.2 (base rules `(⊤)^◁, (SI)^◁, (WO)^◁, (AND)^◁` for all `D_1^c..D_4^c`, and in
particular the full statement for `D_1^c` without requiring co-implication `⪽_P`): under `∧_P` and
`⊤_P`, `D_i^c` is closed under `(⊤)^◁, (SI)^◁, (WO)^◁, (AND)^◁` for any `botT : L.Term Empty`. -/
theorem dualNegPermCompl_prop2_2_base {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    (botT : L.Term Empty) {topT : L.Term Empty} {andT orT : L.Term (Fin 2)}
    (htop : HasTopProp R topT) (useOR useCT : Bool) (N : NormativeSystem L P) :
    let Ni := normClosureSet R topT andT orT useOR useCT N
    let Dic := (dualNegPerm R Ni)ᶜ
    ((applyNullary botT, applyNullary topT) ∈ Dic) ∧
    (∀ {α β φ : L.Term P}, (α, φ) ∈ Dic → R {α} β → (β, φ) ∈ Dic) ∧
    (∀ {α φ ψ : L.Term P}, (α, φ) ∈ Dic → R {φ} ψ → (α, ψ) ∈ Dic) ∧
    (∀ {α φ ψ : L.Term P}, (α, φ) ∈ Dic → (α, ψ) ∈ Dic → (α, andT.applyBin φ ψ) ∈ Dic) := by
  intro Ni Dic
  have htopW : HasWeakTopProp R topT := htop.to_hasWeakTopProp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (mem_dualNegPerm_compl_iff R Ni _ _).mpr fun β _ ↦ ?_
    exact NormClosure.si NormClosure.top_rule (htopW β)
  · intro α β φ hα hαβ
    refine (mem_dualNegPerm_compl_iff R Ni _ _).mpr fun γ hcn ↦ ?_
    exact (mem_dualNegPerm_compl_iff R Ni _ _).mp hα γ
      (Set.eq_univ_of_subset (cn_insert_mono_of_mem hαβ) hcn)
  · intro α φ ψ hα hφψ
    refine (mem_dualNegPerm_compl_iff R Ni _ _).mpr fun γ hcn ↦ ?_
    exact NormClosure.wo ((mem_dualNegPerm_compl_iff R Ni _ _).mp hα γ hcn) hφψ
  · intro α φ ψ hφ hψ
    refine (mem_dualNegPerm_compl_iff R Ni _ _).mpr fun γ hcn ↦ ?_
    exact NormClosure.and_rule ((mem_dualNegPerm_compl_iff R Ni _ _).mp hφ γ hcn)
      ((mem_dualNegPerm_compl_iff R Ni _ _).mp hψ γ hcn)

/-- Proposition 2.2 (odd cases `D_1^c, D_3^c`): Under `∧_P`, `∨_S`, `⊤_P`, and `⪽_P`, `D_1^c` is
closed under `(⊤)^◁, (SI)^◁, (WO)^◁, (AND)^◁`, and `D_3^c` is closed under
`(⊤)^◁, (SI)^◁, (WO)^◁, (AND)^◁, (CT)^◁`. (Note: the source also lists `⊥_P` and `¬_W`, which
are not needed for these closure rules; see `dualNegPermCompl_prop2_2_base` for `D_1^c` without
`⪽_P`.) -/
theorem dualNegPermCompl_prop2_2_odd {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {botT topT : L.Term Empty} {andT orT coimpT : L.Term (Fin 2)}
    (hand : HasConjProp R andT) (hor : HasStrongDisjProp R orT)
    (htop : HasTopProp R topT)
    (hcoimp : HasCoImpProp R coimpT) (useOR useCT : Bool) (N : NormativeSystem L P) :
    let Ni := normClosureSet R topT andT orT useOR useCT N
    let Dic := (dualNegPerm R Ni)ᶜ
    ((applyNullary botT, applyNullary topT) ∈ Dic) ∧
    (∀ {α β φ : L.Term P}, (α, φ) ∈ Dic → R {α} β → (β, φ) ∈ Dic) ∧
    (∀ {α φ ψ : L.Term P}, (α, φ) ∈ Dic → R {φ} ψ → (α, ψ) ∈ Dic) ∧
    (∀ {α φ ψ : L.Term P}, (α, φ) ∈ Dic → (α, ψ) ∈ Dic → (α, andT.applyBin φ ψ) ∈ Dic) ∧
    (useCT = true → ∀ {α φ ψ : L.Term P},
      (α, φ) ∈ Dic → (coimpT.applyBin φ α, ψ) ∈ N → (α, ψ) ∈ Dic) := by
  intro Ni Dic
  have hbase :=
    dualNegPermCompl_prop2_2_base (andT := andT) (orT := orT) botT htop useOR useCT N
  have horP : HasDisjProp R orT := hor.to_hasDisjProp
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, ?_⟩
  intro hctFlag α φ ψ hα hN
  refine (mem_dualNegPerm_compl_iff R Ni _ _).mpr fun γ hcn ↦ ?_
  have hγφ : (γ, φ) ∈ Ni := (mem_dualNegPerm_compl_iff R Ni _ _).mp hα γ hcn
  have hsplit : R {φ} (orT.applyBin α (coimpT.applyBin φ α)) := by
    have hsub : cn R {coimpT.applyBin φ α} ∩ cn R {α} ⊆ cn R {φ} :=
      (hcoimp φ α (coimpT.applyBin φ α)).mp (subset_cn R _ (Set.mem_singleton _))
    rw [Set.inter_comm, ← horP] at hsub
    exact (cn_singleton_subset_iff R _ _).mp hsub
  have hconj1 : R {andT.applyBin γ φ}
      (andT.applyBin γ (orT.applyBin α (coimpT.applyBin φ α))) := by
    have hγ_mem : γ ∈ cn R {andT.applyBin γ φ} := by
      rw [hand]; exact subset_cn R _ (Set.mem_insert γ _)
    have hφ_mem : φ ∈ cn R {andT.applyBin γ φ} := by
      rw [hand]; exact subset_cn R _ (Set.mem_insert_of_mem _ (Set.mem_singleton φ))
    have hor_mem : orT.applyBin α (coimpT.applyBin φ α) ∈ cn R {andT.applyBin γ φ} :=
      deriv_trans_singleton R hφ_mem hsplit
    have hpair : andT.applyBin γ (orT.applyBin α (coimpT.applyBin φ α)) ∈
        cn R {γ, orT.applyBin α (coimpT.applyBin φ α)} := by
      rw [← hand]; exact subset_cn R _ (Set.mem_singleton _)
    exact IsConsequenceRelation.trans hpair fun u hu ↦ by
      rcases hu with rfl | hu
      · exact hγ_mem
      · rcases Set.mem_singleton_iff.mp hu with rfl; exact hor_mem
  have hdist : R {andT.applyBin γ (orT.applyBin α (coimpT.applyBin φ α))}
      (orT.applyBin (andT.applyBin γ α) (andT.applyBin γ (coimpT.applyBin φ α))) :=
    lemma2_1_3 hand hor γ α (coimpT.applyBin φ α)
  have hleft : R {andT.applyBin γ α} (coimpT.applyBin φ α) := by
    have hmem : coimpT.applyBin φ α ∈ cn R {α, γ} := hcn ▸ Set.mem_univ _
    rw [Set.pair_comm] at hmem
    rwa [← hand] at hmem
  have hright : R {andT.applyBin γ (coimpT.applyBin φ α)} (coimpT.applyBin φ α) := by
    change coimpT.applyBin φ α ∈ cn R {andT.applyBin γ (coimpT.applyBin φ α)}
    rw [hand]; exact subset_cn R {γ, coimpT.applyBin φ α}
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hjoin : R {orT.applyBin (andT.applyBin γ α) (andT.applyBin γ (coimpT.applyBin φ α))}
      (coimpT.applyBin φ α) := by
    change coimpT.applyBin φ α ∈ cn R {orT.applyBin _ _}
    rw [horP]
    exact ⟨hleft, hright⟩
  have hsi_deriv : R {andT.applyBin γ φ} (coimpT.applyBin φ α) :=
    deriv_trans_singleton R hconj1 (deriv_trans_singleton R hdist hjoin)
  have hγφψ : (andT.applyBin γ φ, ψ) ∈ Ni :=
    NormClosure.si (NormClosure.base hN) hsi_deriv
  exact NormClosure.ct hctFlag hγφ hγφψ

/-- Proposition 2.2 (even cases `D_2^c, D_4^c`, repaired): `(OR)^◁` holds when adding `¬_A`,
`¬_S`, and `¬_Il` to `∧_P, ∨_S, ⊤_P, ⊥_P, ¬_W` (see `LogicErrataCounterexamples.lean` showing
`(OR)^◁` fails without `¬_Il`). -/
theorem dualNegPermCompl_prop2_2_even_or {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {topT : L.Term Empty} {andT orT : L.Term (Fin 2)} {negT : L.Term Unit}
    (hand : HasConjProp R andT) (hor : HasStrongDisjProp R orT)
    (hneg : HasWeakNeg R negT) (habs : HasAbsurdNeg R negT)
    (hsneg : HasStrongNeg R negT) (hil : HasLeftInvolNeg R negT)
    (useCT : Bool) (N : NormativeSystem L P)
    {α β φ : L.Term P}
    (hα : (α, φ) ∈ (dualNegPerm R (normClosureSet R topT andT orT true useCT N))ᶜ)
    (hβ : (β, φ) ∈ (dualNegPerm R (normClosureSet R topT andT orT true useCT N))ᶜ) :
    (andT.applyBin α β, φ) ∈
      (dualNegPerm R (normClosureSet R topT andT orT true useCT N))ᶜ := by
  refine (mem_dualNegPerm_compl_iff R _ _ _).mpr fun γ hcn ↦ ?_
  have hnα : (negT.applyUnary α, φ) ∈ normClosureSet R topT andT orT true useCT N :=
    (mem_dualNegPerm_compl_iff R _ _ _).mp hα (negT.applyUnary α) (habs α)
  have hnβ : (negT.applyUnary β, φ) ∈ normClosureSet R topT andT orT true useCT N :=
    (mem_dualNegPerm_compl_iff R _ _ _).mp hβ (negT.applyUnary β) (habs β)
  have horN : (orT.applyBin (negT.applyUnary α) (negT.applyUnary β), φ) ∈
      normClosureSet R topT andT orT true useCT N :=
    NormClosure.or_rule rfl hnα hnβ
  have hcn_pair : cn R {γ, andT.applyBin α β} = Set.univ := by
    rw [Set.pair_comm]; exact hcn
  have hn_and : R {γ} (negT.applyUnary (andT.applyBin α β)) := hsneg γ _ hcn_pair
  have hdem := lemma2_1_2 hand hor.to_hasDisjProp hneg hil α β
  exact NormClosure.si horN (deriv_trans_singleton R hn_and hdem)

end Permissions

end Papers.arxiv_2403_03148
