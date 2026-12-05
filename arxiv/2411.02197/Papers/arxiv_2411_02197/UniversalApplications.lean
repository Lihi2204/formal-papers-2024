module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02197.UniversalExistence

import all Papers.arxiv_2411_02197.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Applications: Universal Polymatroid, Matroid Rank Quotient, and Coverage Set Functions

This module formalizes Section 4.3 (`\label{sec:applications}`) of Kristóf Bérczi, Boglárka Gehér,
András Imolay, László Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products via Submodular
Coupling* (`arXiv:2411.02197v3`), under standard Lean axioms.

## Main declarations

* `normPolymatroidProp`: the property of normalized set-algebra polymatroid functions
  (`IsNormalized φ ∧ IsSetAlgPolymatroid ℬ φ`).
* `isFinitaryProperty_normPolymatroidProp`, `isClosedProperty_normPolymatroidProp`,
  `isExtendableProperty_normPolymatroidProp`, `isLiftableProperty_normPolymatroidProp`,
  `isBoundedProperty_normPolymatroidProp`: verification of the hypotheses of Theorem 4.2 for
  `normPolymatroidProp`.
* `exists_universal_polymatroid_on_int`: existence of a universal increasing submodular set
  function on `(ℤ, univ)` (`\label{cor:univ_increasing_submod}`, Corollary 4.3).
* `IsUniversalFor.quotient_matroid_rank`, `exists_universal_matroid_rank_quotient`: every finite
  matroid `M` of positive rank on `Fin n` (`n > 0`) has its normalized rank function
  `X ↦ (M.rk X : ℝ) / (M.rank : ℝ)` realized as a quotient `quotientSetFn F Q`
  (Section 4.3 of `coupling_aic.tex`).
* `normCoverageProp`: the property of normalized set-algebra coverage functions
  (`IsNormalized φ ∧ IsSetAlgCoverage ℬ φ`).
* `isFinitaryProperty_normCoverageProp`, `isClosedProperty_normCoverageProp`,
  `isExtendableProperty_normCoverageProp`, `isLiftableProperty_normCoverageProp`,
  `isBoundedProperty_normCoverageProp`: verification of the hypotheses of Theorem 4.2 for
  `normCoverageProp`.
* `exists_universal_coverage_on_int`: existence of a universal coverage function on `(ℤ, univ)`
  (`\label{cor:infalt}`, Corollary 4.4).

See `README.md#formalization-notes` for Corollary 4.3 (`φ ∅ = 0` is baked into
`IsSetAlgPolymatroid`, justified by `not_exists_quotient_both_empty_zero_and_one` in
`UniversalExistence`).
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function MeasureTheory

universe u

/-! ### 0. Private Unfolding Helpers -/

section PropertyHelpers

private lemma isSetFnProperty_iff' {P : SetFnProperty.{u}} :
    IsSetFnProperty P ↔
      ∀ {J₁ J₂ : Type u} {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
        (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂) {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ},
        IsIsoSetFn ℬ₁ ℬ₂ φ₁ φ₂ → (P ℬ₁ h₁ φ₁ ↔ P ℬ₂ h₂ φ₂) := by rfl

private lemma isFinitaryProperty_iff' {P : SetFnProperty.{0}} :
    IsFinitaryProperty P ↔
      IsSetFnProperty P ∧
        ∀ {J : Type} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ),
          P ℬ hℬ φ ↔
            ∀ (n : ℕ) (Q : MeasurablePartition ℬ n),
              P univ isSetAlgebra_univ (quotientSetFn φ Q) := by rfl

private lemma isClosedProperty_iff' {P : SetFnProperty.{0}} :
    IsClosedProperty P ↔
      ∀ {J : Type} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ) (n : ℕ) (Q : MeasurablePartition ℬ n),
        IsClosed {f : ↥ℬ → ℝ |
          P univ isSetAlgebra_univ
            (fun X : Set (Fin n) ↦ f ⟨⋃ i ∈ X, Q.parts i, Q.biUnion_mem hℬ X⟩)} := by rfl

private lemma isExtendableProperty_iff' {P : SetFnProperty.{0}} :
    IsExtendableProperty P ↔
      ∀ {n : ℕ} {φ : Set (Fin n) → ℝ}, P univ isSetAlgebra_univ φ →
        ∀ {α : Type} [Fintype α] (A : Fin n → Set α),
          (∀ i, (A i).Nonempty) → Pairwise (Disjoint on A) → (⋃ i, A i) = univ →
          ∃ ψ : Set α → ℝ, P univ isSetAlgebra_univ ψ ∧
            ∀ S : Set (Fin n), ψ (⋃ i ∈ S, A i) = φ S := by rfl

private lemma isLiftableProperty_iff' {P : SetFnProperty.{0}} :
    IsLiftableProperty P ↔
      ∀ {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂] {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ},
        P univ isSetAlgebra_univ φ₁ → P univ isSetAlgebra_univ φ₂ →
        ∃ φ : Set (S₁ × S₂) → ℝ, P univ isSetAlgebra_univ φ ∧ IsCoupling φ φ₁ φ₂ := by rfl

private lemma isBoundedProperty_iff' {b : ℝ} {P : SetFnProperty.{0}} :
    IsBoundedProperty b P ↔
      0 ≤ b ∧ ∀ {J : Type} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ},
        P ℬ hℬ φ → ∀ A ∈ ℬ, |φ A| ≤ b := by rfl

private lemma isUniversalFor_iff' {P : SetFnProperty.{0}} {J : Type} {ℬ : Set (Set J)}
    {hℬ : IsSetAlgebra ℬ} {F : Set J → ℝ} :
    IsUniversalFor P ℬ hℬ F ↔
      IsNormalized F ∧ P ℬ hℬ F ∧
        ∀ (n : ℕ), 0 < n → ∀ ψ : Set (Fin n) → ℝ,
          P univ isSetAlgebra_univ ψ → IsNormalized ψ →
          ∃ Q : MeasurablePartition ℬ n, quotientSetFn F Q = ψ := by rfl

private lemma isIsoSetFn_symm {J₁ J₂ : Type u} {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (h : IsIsoSetFn ℬ₁ ℬ₂ φ₁ φ₂) :
    IsIsoSetFn ℬ₂ ℬ₁ φ₂ φ₁ := by
  rcases isIsoSetFn_iff.mp h with ⟨f, hf₁, hf₂, hfeq⟩
  refine isIsoSetFn_iff.mpr ⟨f.symm, ?_, ?_, ?_⟩
  · intro A hA
    have heq : f.symm ⁻¹' A = f '' A := by ext y; simp
    rw [heq]; exact hf₂ A hA
  · intro B hB
    have heq : f.symm '' B = f ⁻¹' B := by ext x; simp
    rw [heq]; exact hf₁ B hB
  · intro B hB
    have heq : f.symm '' B = f ⁻¹' B := by ext x; simp
    rw [heq]
    have hval := hfeq (f ⁻¹' B) (hf₁ B hB)
    rwa [Equiv.image_preimage, eq_comm] at hval

private lemma exists_measurablePartition_of_fin {J : Type} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) :
    ∀ (m : ℕ) (B : Fin m → Set J), (∀ r, B r ∈ ℬ) →
      ∃ (n : ℕ) (Q : MeasurablePartition ℬ n) (S : Fin m → Set (Fin n)),
        ∀ r, B r = ⋃ j ∈ S r, Q.parts j
  | 0, _, _ =>
    ⟨1, ⟨fun _ ↦ univ, fun _ ↦ hℬ.univ_mem, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by ext x; simp⟩, Fin.elim0, fun r ↦ r.elim0⟩
  | m + 1, B, hB => by
    obtain ⟨n, Q, S, hS⟩ :=
      exists_measurablePartition_of_fin hℬ m (B ∘ Fin.castSucc) (fun r ↦ hB r.castSucc)
    let Bm := B (Fin.last m)
    have hBm : Bm ∈ ℬ := hB (Fin.last m)
    let e : (Fin n × Fin 2) ≃ Fin (2 * n) := Fintype.equivFinOfCardEq (by simp [mul_comm])
    let P : Fin (2 * n) → Set J := fun l ↦
      if (e.symm l).2 = 0 then Q.parts (e.symm l).1 ∩ Bm else Q.parts (e.symm l).1 \ Bm
    have hP_mem : ∀ l, P l ∈ ℬ := fun l ↦ by
      dsimp only [P]; split_ifs
      · exact hℬ.inter_mem (Q.parts_mem _) hBm
      · exact hℬ.sdiff_mem (Q.parts_mem _) hBm
    have hP_disj : Pairwise (Disjoint on P) := fun l₁ l₂ hl ↦
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        have hpair : e.symm l₁ ≠ e.symm l₂ := e.symm.injective.ne hl
        dsimp only [P] at hz₁ hz₂
        by_cases h1 : (e.symm l₁).1 = (e.symm l₂).1
        · have h2 : (e.symm l₁).2 ≠ (e.symm l₂).2 := fun h ↦ hpair (Prod.ext h1 h)
          split_ifs at hz₁ with hc1 <;> split_ifs at hz₂ with hc2
          · exact h2 (hc1.trans hc2.symm)
          · exact hz₂.2 hz₁.2
          · exact hz₁.2 hz₂.2
          · have h1_eq : (e.symm l₁).2 = 1 := by omega
            have h2_eq : (e.symm l₂).2 = 1 := by omega
            exact h2 (h1_eq.trans h2_eq.symm)
        · have hQ1 : z ∈ Q.parts (e.symm l₁).1 := by split_ifs at hz₁ <;> exact hz₁.1
          have hQ2 : z ∈ Q.parts (e.symm l₂).1 := by split_ifs at hz₂ <;> exact hz₂.1
          exact (Q.pairwiseDisjoint h1).le_bot ⟨hQ1, hQ2⟩
    have hP_union : (⋃ l, P l) = univ := by
      ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨j, hzj⟩ := mem_iUnion.mp (Q.iUnion_eq ▸ mem_univ z)
      by_cases hzB : z ∈ Bm
      · refine mem_iUnion.mpr ⟨e (j, 0), ?_⟩
        dsimp only [P]; rw [e.symm_apply_apply]; simp [hzj, hzB]
      · refine mem_iUnion.mpr ⟨e (j, 1), ?_⟩
        dsimp only [P]; rw [e.symm_apply_apply]; simp [hzj, hzB]
    let Q' : MeasurablePartition ℬ (2 * n) := ⟨P, hP_mem, hP_disj, hP_union⟩
    let S' : Fin (m + 1) → Set (Fin (2 * n)) :=
      Fin.snoc (fun r ↦ {l | (e.symm l).1 ∈ S r}) {l | (e.symm l).2 = 0}
    refine ⟨2 * n, Q', S', fun r ↦ ?_⟩
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
    · rw [show S' r'.castSucc = {l | (e.symm l).1 ∈ S r'} by simp [S']]
      rw [show B r'.castSucc = ⋃ j ∈ S r', Q.parts j from hS r']
      ext z; simp only [mem_iUnion, mem_ofPred_eq, Q']
      constructor
      · rintro ⟨j, hjS, hzj⟩
        by_cases hzB : z ∈ Bm
        · refine ⟨e (j, 0), by simp [hjS], ?_⟩
          dsimp only [P]; rw [e.symm_apply_apply]; simp [hzj, hzB]
        · refine ⟨e (j, 1), by simp [hjS], ?_⟩
          dsimp only [P]; rw [e.symm_apply_apply]; simp [hzj, hzB]
      · rintro ⟨l, hlS, hzl⟩
        refine ⟨(e.symm l).1, hlS, ?_⟩
        dsimp only [P] at hzl; split_ifs at hzl <;> exact hzl.1
    · rw [show S' (Fin.last m) = {l | (e.symm l).2 = 0} by simp [S']]
      ext z; simp only [mem_iUnion, mem_ofPred_eq, Q']
      constructor
      · intro hzB
        obtain ⟨j, hzj⟩ := mem_iUnion.mp (Q.iUnion_eq ▸ mem_univ z)
        refine ⟨e (j, 0), by simp, ?_⟩
        dsimp only [P]; rw [e.symm_apply_apply]
        exact ⟨hzj, hzB⟩
      · rintro ⟨l, hl0, hzl⟩
        dsimp only [P] at hzl
        split_ifs at hzl
        exact hzl.2

end PropertyHelpers

/-! ### 1. Universal Increasing Submodular Set Function and Matroid Rank Quotients -/

section UniversalPolymatroid

/-- The property of normalized increasing submodular set functions vanishing on `∅`. -/
def normPolymatroidProp : SetFnProperty.{u} :=
  fun ℬ _ φ ↦ IsNormalized φ ∧ IsSetAlgPolymatroid ℬ φ

lemma normPolymatroidProp_def {J : Type u} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) :
    normPolymatroidProp ℬ hℬ φ = (IsNormalized φ ∧ IsSetAlgPolymatroid ℬ φ) := by rfl

@[simp, grind =] lemma normPolymatroidProp_iff {J : Type u} {ℬ : Set (Set J)}
    {hℬ : IsSetAlgebra ℬ} {φ : Set J → ℝ} :
    normPolymatroidProp ℬ hℬ φ ↔ IsNormalized φ ∧ IsSetAlgPolymatroid ℬ φ := by rfl

/-- On `(J, univ)`, `IsSetAlgPolymatroid univ φ` coincides with `IsPolymatroidSetFn φ`. -/
lemma isSetAlgPolymatroid_univ_iff {J : Type u} {φ : Set J → ℝ} :
    IsSetAlgPolymatroid univ φ ↔ IsPolymatroidSetFn φ := by
  rw [isSetAlgPolymatroid_iff, isPolymatroidSetFn_iff, isSetAlgMonotone_iff,
    isSetAlgSubmodular_iff, Monotone, TauCeti.isSubmodular_def]
  exact ⟨fun ⟨h0, hm, hs⟩ ↦ ⟨h0, fun X Y hXY ↦ hm trivial trivial hXY,
      fun X Y ↦ (add_comm (φ (X ∪ Y)) (φ (X ∩ Y))).trans_le (hs trivial trivial)⟩,
    fun ⟨h0, hm, hs⟩ ↦ ⟨h0, fun X Y _ _ hXY ↦ hm hXY,
      fun X Y _ _ ↦ (add_comm (φ (X ∩ Y)) (φ (X ∪ Y))).trans_le (hs X Y)⟩⟩

lemma normPolymatroidProp_univ_iff {J : Type u} {φ : Set J → ℝ} :
    normPolymatroidProp univ isSetAlgebra_univ φ ↔ IsNormalized φ ∧ IsPolymatroidSetFn φ := by
  rw [normPolymatroidProp_iff, isSetAlgPolymatroid_univ_iff]

private lemma normPolymatroidProp_imp_of_iso {J₁ J₂ : Type u} {ℬ₁ : Set (Set J₁)}
    {ℬ₂ : Set (Set J₂)} (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (hiso : IsIsoSetFn ℬ₁ ℬ₂ φ₁ φ₂)
    (h : normPolymatroidProp ℬ₁ h₁ φ₁) : normPolymatroidProp ℬ₂ h₂ φ₂ := by
  rcases isIsoSetFn_iff.mp hiso with ⟨f, hf₁, -, hfeq⟩
  rcases normPolymatroidProp_iff.mp h with ⟨hnorm, hpoly⟩
  rcases isSetAlgPolymatroid_iff.mp hpoly with ⟨h0, hmono, hsub⟩
  have hval : ∀ B ∈ ℬ₂, φ₂ B = φ₁ (f ⁻¹' B) := fun B hB ↦ by
    have heq := hfeq (f ⁻¹' B) (hf₁ B hB)
    rwa [Equiv.image_preimage] at heq
  refine normPolymatroidProp_iff.mpr ⟨?_, isSetAlgPolymatroid_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [isNormalized_iff, hval univ h₂.univ_mem, preimage_univ]
    exact isNormalized_iff.mp hnorm
  · rw [hval ∅ h₂.empty_mem, preimage_empty, h0]
  · rw [isSetAlgMonotone_iff]
    intro X Y hX hY hXY
    rw [hval X hX, hval Y hY]
    exact isSetAlgMonotone_iff.mp hmono (hf₁ X hX) (hf₁ Y hY) (preimage_mono hXY)
  · rw [isSetAlgSubmodular_iff]
    intro X Y hX hY
    rw [hval (X ∩ Y) (h₂.inter_mem hX hY), hval (X ∪ Y) (h₂.union_mem hX hY),
      hval X hX, hval Y hY, preimage_inter, preimage_union]
    exact isSetAlgSubmodular_iff.mp hsub (hf₁ X hX) (hf₁ Y hY)

lemma isSetFnProperty_normPolymatroidProp : IsSetFnProperty normPolymatroidProp.{u} := by
  rw [isSetFnProperty_iff']
  intro J₁ J₂ ℬ₁ ℬ₂ h₁ h₂ φ₁ φ₂ hiso
  exact ⟨normPolymatroidProp_imp_of_iso h₁ h₂ hiso,
    normPolymatroidProp_imp_of_iso h₂ h₁ (isIsoSetFn_symm hiso)⟩

/-- `normPolymatroidProp` is a finitary property of set functions. -/
theorem isFinitaryProperty_normPolymatroidProp : IsFinitaryProperty normPolymatroidProp.{0} := by
  refine isFinitaryProperty_iff'.mpr ⟨isSetFnProperty_normPolymatroidProp, fun ℬ hℬ φ ↦ ?_⟩
  constructor
  · intro h n Q
    rcases normPolymatroidProp_iff.mp h with ⟨hnorm, hpoly⟩
    rcases isSetAlgPolymatroid_iff.mp hpoly with ⟨h0, hmono, hsub⟩
    refine normPolymatroidProp_univ_iff.mpr ⟨?_, isPolymatroidSetFn_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [isNormalized_iff, quotientSetFn_univ]; exact isNormalized_iff.mp hnorm
    · rw [quotientSetFn_empty, h0]
    · intro X Y hXY
      simp only [quotientSetFn_apply]
      exact isSetAlgMonotone_iff.mp hmono (Q.biUnion_mem hℬ X) (Q.biUnion_mem hℬ Y)
        (biUnion_mono hXY fun _ _ ↦ Subset.rfl)
    · rw [TauCeti.isSubmodular_def]
      intro X Y
      simp only [quotientSetFn_apply]
      have hu : (⋃ i ∈ X ∪ Y, Q.parts i) = (⋃ i ∈ X, Q.parts i) ∪ (⋃ i ∈ Y, Q.parts i) :=
        biUnion_union X Y Q.parts
      have hi : (⋃ i ∈ X ∩ Y, Q.parts i) = (⋃ i ∈ X, Q.parts i) ∩ (⋃ i ∈ Y, Q.parts i) := by
        ext z; simp only [mem_iUnion, mem_inter_iff]
        refine ⟨fun ⟨i, ⟨hiX, hiY⟩, hzi⟩ ↦ ⟨⟨i, hiX, hzi⟩, ⟨i, hiY, hzi⟩⟩,
          fun ⟨⟨i, hiX, hzi⟩, ⟨j, hjY, hzj⟩⟩ ↦ ?_⟩
        have hij : i = j := by
          by_contra hne; exact (Q.pairwiseDisjoint hne).le_bot ⟨hzi, hzj⟩
        exact ⟨i, ⟨hiX, hij ▸ hjY⟩, hzi⟩
      rw [hu, hi, add_comm]
      exact isSetAlgSubmodular_iff.mp hsub (Q.biUnion_mem hℬ X) (Q.biUnion_mem hℬ Y)
  · intro hall
    let Q₁ : MeasurablePartition ℬ 1 :=
      ⟨fun _ ↦ univ, fun _ ↦ hℬ.univ_mem, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
        by ext x; simp⟩
    obtain ⟨hnorm₁, hpoly₁⟩ := normPolymatroidProp_univ_iff.mp (hall 1 Q₁)
    rcases isPolymatroidSetFn_iff.mp hpoly₁ with ⟨h0₁, -, -⟩
    refine normPolymatroidProp_iff.mpr ⟨?_, isSetAlgPolymatroid_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [isNormalized_iff]; have h := isNormalized_iff.mp hnorm₁; rwa [quotientSetFn_univ] at h
    · rwa [quotientSetFn_empty] at h0₁
    · rw [isSetAlgMonotone_iff]
      intro X Y hX hY hXY
      obtain ⟨n, Q, S, hS⟩ := exists_measurablePartition_of_fin hℬ 2 ![X, Y]
        (fun r ↦ by fin_cases r; exacts [hX, hY])
      obtain ⟨-, hpolyQ⟩ := normPolymatroidProp_univ_iff.mp (hall n Q)
      have hm := (isPolymatroidSetFn_iff.mp hpolyQ).2.1
        (subset_union_left : S 0 ⊆ S 0 ∪ S 1)
      have hQX : quotientSetFn φ Q (S 0) = φ X := by
        rw [quotientSetFn_apply, ← hS 0]; rfl
      have hQY : quotientSetFn φ Q (S 0 ∪ S 1) = φ Y := by
        rw [quotientSetFn_apply, biUnion_union, ← hS 0, ← hS 1]
        change φ (X ∪ Y) = φ Y
        rw [union_eq_self_of_subset_left hXY]
      rwa [hQX, hQY] at hm
    · rw [isSetAlgSubmodular_iff]
      intro X Y hX hY
      obtain ⟨n, Q, S, hS⟩ := exists_measurablePartition_of_fin hℬ 2 ![X, Y]
        (fun r ↦ by fin_cases r; exacts [hX, hY])
      obtain ⟨-, hpolyQ⟩ := normPolymatroidProp_univ_iff.mp (hall n Q)
      have hsub := (TauCeti.isSubmodular_def _).mp (isPolymatroidSetFn_iff.mp hpolyQ).2.2
        (S 0) (S 1)
      have eqU : (⋃ j ∈ S 0 ∪ S 1, Q.parts j) = X ∪ Y := by
        rw [biUnion_union, ← hS 0, ← hS 1]; rfl
      have eqI : (⋃ j ∈ S 0 ∩ S 1, Q.parts j) = X ∩ Y := by
        have hX0 : X = ⋃ j ∈ S 0, Q.parts j := hS 0
        have hY1 : Y = ⋃ j ∈ S 1, Q.parts j := hS 1
        rw [hX0, hY1]
        ext z; simp only [mem_iUnion, mem_inter_iff]
        refine ⟨fun ⟨j, ⟨hj0, hj1⟩, hzj⟩ ↦ ⟨⟨j, hj0, hzj⟩, ⟨j, hj1, hzj⟩⟩,
          fun ⟨⟨i, hi0, hzi⟩, ⟨j, hj1, hzj⟩⟩ ↦ ?_⟩
        have hij : i = j := by
          by_contra hne; exact (Q.pairwiseDisjoint hne).le_bot ⟨hzi, hzj⟩
        exact ⟨i, ⟨hi0, hij ▸ hj1⟩, hzi⟩
      have eqX : (⋃ j ∈ S 0, Q.parts j) = X := (hS 0).symm
      have eqY : (⋃ j ∈ S 1, Q.parts j) = Y := (hS 1).symm
      simp only [quotientSetFn_apply, eqU, eqI, eqX, eqY] at hsub
      linarith

/-- `normPolymatroidProp` is a closed property of set functions. -/
theorem isClosedProperty_normPolymatroidProp : IsClosedProperty normPolymatroidProp.{0} := by
  rw [isClosedProperty_iff']
  intro J ℬ hℬ n Q
  let ev (X : Set (Fin n)) : (↥ℬ → ℝ) → ℝ :=
    fun f ↦ f ⟨⋃ i ∈ X, Q.parts i, Q.biUnion_mem hℬ X⟩
  have hev : ∀ X, Continuous (ev X) := fun X ↦ continuous_apply _
  have heq : {f : ↥ℬ → ℝ | normPolymatroidProp univ isSetAlgebra_univ (fun X ↦ ev X f)} =
      {f | ev univ f = 1} ∩ {f | ev ∅ f = 0} ∩
      (⋂ (X : Set (Fin n)) (Y : Set (Fin n)) (_ : X ⊆ Y), {f | ev X f ≤ ev Y f}) ∩
      (⋂ (X : Set (Fin n)) (Y : Set (Fin n)),
        {f | ev (X ∪ Y) f + ev (X ∩ Y) f ≤ ev X f + ev Y f}) := by
    ext f
    simp only [mem_ofPred_eq, normPolymatroidProp_univ_iff, isNormalized_iff,
      isPolymatroidSetFn_iff, Monotone, TauCeti.isSubmodular_def, mem_inter_iff, mem_iInter]
    tauto
  rw [heq]
  exact (((isClosed_eq (hev univ) continuous_const).inter
      (isClosed_eq (hev ∅) continuous_const)).inter
    (isClosed_iInter fun X ↦ isClosed_iInter fun Y ↦ isClosed_iInter fun _ ↦
      isClosed_le (hev X) (hev Y))).inter
    (isClosed_iInter fun X ↦ isClosed_iInter fun Y ↦
      isClosed_le ((hev (X ∪ Y)).add (hev (X ∩ Y))) ((hev X).add (hev Y)))

/-- `normPolymatroidProp` is an extendable property of set functions. -/
theorem isExtendableProperty_normPolymatroidProp :
    IsExtendableProperty normPolymatroidProp.{0} := by
  rw [isExtendableProperty_iff']
  intro n φ hφ α _ A hAne hAdisj _
  rcases normPolymatroidProp_univ_iff.mp hφ with ⟨hnorm, hpoly⟩
  rcases isPolymatroidSetFn_iff.mp hpoly with ⟨h0, hmono, hsub⟩
  let ν (X : Set α) : Set (Fin n) := {i : Fin n | (X ∩ A i).Nonempty}
  let ψ (X : Set α) : ℝ := φ (ν X)
  have hν_mono : Monotone ν := fun X Y hXY i ⟨x, hxX, hxA⟩ ↦ ⟨x, hXY hxX, hxA⟩
  have hν_union : ∀ X Y : Set α, ν (X ∪ Y) = ν X ∪ ν Y := fun X Y ↦ by
    ext i; simp only [ν, mem_ofPred_eq, mem_union, Set.Nonempty, mem_inter_iff]
    exact ⟨fun ⟨x, hxXY, hxA⟩ ↦ hxXY.elim (fun h ↦ Or.inl ⟨x, h, hxA⟩)
        (fun h ↦ Or.inr ⟨x, h, hxA⟩),
      fun h ↦ h.elim (fun ⟨x, hx, hxA⟩ ↦ ⟨x, Or.inl hx, hxA⟩)
        (fun ⟨x, hy, hxA⟩ ↦ ⟨x, Or.inr hy, hxA⟩)⟩
  have hν_inter : ∀ X Y : Set α, ν (X ∩ Y) ⊆ ν X ∩ ν Y :=
    fun X Y ↦ subset_inter (hν_mono inter_subset_left) (hν_mono inter_subset_right)
  have hν_biUnion : ∀ S : Set (Fin n), ν (⋃ i ∈ S, A i) = S := fun S ↦ by
    ext i; simp only [ν, mem_ofPred_eq]
    refine ⟨fun ⟨x, hxU, hxAi⟩ ↦ ?_, fun hiS ↦ ?_⟩
    · rcases mem_iUnion₂.mp hxU with ⟨j, hjS, hxj⟩
      have hij : i = j := by by_contra hne; exact (hAdisj hne).le_bot ⟨hxAi, hxj⟩
      exact hij ▸ hjS
    · obtain ⟨x, hx⟩ := hAne i
      exact ⟨x, mem_biUnion hiS hx, hx⟩
  refine ⟨ψ, normPolymatroidProp_univ_iff.mpr ⟨?_, isPolymatroidSetFn_iff.mpr ⟨?_, ?_, ?_⟩⟩,
    fun S ↦ ?_⟩
  · rw [isNormalized_iff]; dsimp only [ψ]
    have hν_univ : ν univ = univ := by
      ext i; simp only [ν, mem_ofPred_eq, univ_inter, mem_univ, iff_true]; exact hAne i
    rw [hν_univ]; exact isNormalized_iff.mp hnorm
  · dsimp only [ψ]
    have hν_empty : ν ∅ = ∅ := by ext i; simp [ν]
    rw [hν_empty, h0]
  · exact fun X Y hXY ↦ hmono (hν_mono hXY)
  · rw [TauCeti.isSubmodular_def]
    intro X Y; dsimp only [ψ]
    rw [hν_union]
    have h1 := hmono (hν_inter X Y)
    have h2 := (TauCeti.isSubmodular_def φ).mp hsub (ν X) (ν Y)
    linarith
  · dsimp only [ψ]; rw [hν_biUnion]

/-- `normPolymatroidProp` is a liftable property of set functions. -/
theorem isLiftableProperty_normPolymatroidProp : IsLiftableProperty normPolymatroidProp.{0} := by
  rw [isLiftableProperty_iff']
  intro S₁ S₂ _ _ φ₁ φ₂ h₁ h₂
  rcases normPolymatroidProp_univ_iff.mp h₁ with ⟨hnorm₁, hpoly₁⟩
  rcases normPolymatroidProp_univ_iff.mp h₂ with ⟨hnorm₂, hpoly₂⟩
  obtain ⟨φ, hpoly, hcoupl, -⟩ := exists_polymatroid_coupling hpoly₁ hpoly₂
  have hnorm : IsNormalized φ := by
    rw [isNormalized_iff]
    have hc := (isCoupling_iff.mp hcoupl).1 univ
    rw [univ_prod_univ, isNormalized_iff.mp hnorm₁, isNormalized_iff.mp hnorm₂, mul_one] at hc
    exact hc
  exact ⟨φ, normPolymatroidProp_univ_iff.mpr ⟨hnorm, hpoly⟩, hcoupl⟩

/-- `normPolymatroidProp` is `1`-bounded. -/
theorem isBoundedProperty_normPolymatroidProp :
    IsBoundedProperty 1 normPolymatroidProp.{0} := by
  refine isBoundedProperty_iff'.mpr ⟨zero_le_one, fun ℬ hℬ φ hφ A hA ↦ ?_⟩
  rcases normPolymatroidProp_iff.mp hφ with ⟨hnorm, hpoly⟩
  have hnn : 0 ≤ φ A := hpoly.nonneg hℬ hA
  have hle : φ A ≤ 1 := by
    rw [← isNormalized_iff.mp hnorm]
    exact isSetAlgMonotone_iff.mp (isSetAlgPolymatroid_iff.mp hpoly).2.1
      hA hℬ.univ_mem (subset_univ A)
  exact abs_le.mpr ⟨by linarith, hle⟩

/-- There exists a universal normalized polymatroid set function on `(ℤ, univ)`. -/
theorem exists_universal_polymatroid_on_int :
    ∃ F : Set ℤ → ℝ, IsUniversalFor normPolymatroidProp.{0} univ isSetAlgebra_univ F := by
  refine exists_universal_setFn_on_int le_rfl isFinitaryProperty_normPolymatroidProp
    isClosedProperty_normPolymatroidProp isExtendableProperty_normPolymatroidProp
    isLiftableProperty_normPolymatroidProp isBoundedProperty_normPolymatroidProp
    ⟨1, zero_lt_one, extremalCoverage univ, ?_, ?_⟩
  · refine normPolymatroidProp_univ_iff.mpr
      ⟨isNormalized_extremalCoverage (⟨0, mem_univ 0⟩ : (univ : Set (Fin 1)).Nonempty),
        isKAlternating_two_iff_polymatroid.mp (isKAlternating_iff.mpr ⟨fun _ ↦ by
          rw [extremalCoverage_def]; split_ifs <;> norm_num,
          extremalCoverage_empty_right univ,
          satisfiesKAlt_extremalCoverage univ (by decide)⟩)⟩
  · exact isNormalized_extremalCoverage (⟨0, mem_univ 0⟩ : (univ : Set (Fin 1)).Nonempty)

/-- Any universal function `F` for `normPolymatroidProp` realizes the normalized rank function
`X ↦ (M.rk X : ℝ) / (M.rank : ℝ)` of every finite matroid `M` on `Fin n` (`n > 0`) of positive
rank as a quotient. -/
theorem IsUniversalFor.quotient_matroid_rank {J : Type} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}
    {F : Set J → ℝ} (hF : IsUniversalFor normPolymatroidProp.{0} ℬ hℬ F)
    {n : ℕ} (hn : 0 < n) (M : Matroid (Fin n)) (hrk : 0 < M.rank) :
    ∃ Q : MeasurablePartition ℬ n,
      quotientSetFn F Q = fun X : Set (Fin n) ↦ (M.rk X : ℝ) / (M.rank : ℝ) := by
  let _ : M.RankFinite :=
    M.isRkFinite_ground_iff_rankFinite.mp (M.isRkFinite_of_finite M.E.toFinite)
  let ψ : Set (Fin n) → ℝ := fun X ↦ (M.rk X : ℝ) / (M.rank : ℝ)
  have hpos : (0 : ℝ) < (M.rank : ℝ) := Nat.cast_pos.mpr hrk
  have hψ_norm : IsNormalized ψ := by
    rw [isNormalized_iff]; dsimp only [ψ]
    have hE : M.rk univ = M.rank := by
      rw [← M.rk_inter_ground univ, univ_inter, M.rk_ground]
    rw [hE, div_self hpos.ne']
  have hψ_poly : IsPolymatroidSetFn ψ := by
    refine isPolymatroidSetFn_iff.mpr ⟨?_, ?_, ?_⟩
    · dsimp only [ψ]; simp
    · intro X Y hXY; dsimp only [ψ]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (M.rk_mono hXY)) hpos.le
    · rw [TauCeti.isSubmodular_def]; intro X Y; dsimp only [ψ]
      have hsub : (M.rk (X ∩ Y) : ℝ) + (M.rk (X ∪ Y) : ℝ) ≤ (M.rk X : ℝ) + (M.rk Y : ℝ) := by
        exact_mod_cast M.rk_submod X Y
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
  exact (isUniversalFor_iff'.mp hF).2.2 n hn ψ
    (normPolymatroidProp_univ_iff.mpr ⟨hψ_norm, hψ_poly⟩) hψ_norm

/-- There exists a normalized polymatroid set function `F : Set ℤ → ℝ` containing the normalized
rank function of every positive-rank matroid on `Fin n` (`n > 0`) as a quotient. -/
theorem exists_universal_matroid_rank_quotient :
    ∃ F : Set ℤ → ℝ, IsNormalized F ∧ IsSetAlgPolymatroid univ F ∧
      ∀ (n : ℕ), 0 < n → ∀ M : Matroid (Fin n), 0 < M.rank →
        ∃ Q : MeasurablePartition (univ : Set (Set ℤ)) n,
          quotientSetFn F Q = fun X : Set (Fin n) ↦ (M.rk X : ℝ) / (M.rank : ℝ) := by
  obtain ⟨F, hF⟩ := exists_universal_polymatroid_on_int
  rcases isUniversalFor_iff'.mp hF with ⟨hnorm, hP, -⟩
  exact ⟨F, hnorm, (normPolymatroidProp_iff.mp hP).2,
    fun _ hn M hrk ↦ hF.quotient_matroid_rank hn M hrk⟩

end UniversalPolymatroid

/-! ### 2. Universal Coverage Set Function -/

section UniversalCoverage

/-- The property of normalized set-algebra coverage functions
(`IsNormalized φ ∧ IsSetAlgCoverage ℬ φ`). -/
def normCoverageProp : SetFnProperty.{u} :=
  fun ℬ _ φ ↦ IsNormalized φ ∧ IsSetAlgCoverage ℬ φ

lemma normCoverageProp_def {J : Type u} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) :
    normCoverageProp ℬ hℬ φ = (IsNormalized φ ∧ IsSetAlgCoverage ℬ φ) := by rfl

@[simp, grind =] lemma normCoverageProp_iff {J : Type u} {ℬ : Set (Set J)}
    {hℬ : IsSetAlgebra ℬ} {φ : Set J → ℝ} :
    normCoverageProp ℬ hℬ φ ↔ IsNormalized φ ∧ IsSetAlgCoverage ℬ φ := by rfl

/-- On `(S, univ)` for finite `S`, `normCoverageProp` coincides with
`IsNormalized φ ∧ IsCoverageFn φ`. -/
lemma normCoverageProp_univ_finite_iff {S : Type u} [Finite S] {φ : Set S → ℝ} :
    normCoverageProp univ isSetAlgebra_univ φ ↔ IsNormalized φ ∧ IsCoverageFn φ := by
  rw [normCoverageProp_iff, isSetAlgCoverage_univ_iff]

private lemma normCoverageProp_imp_of_iso {J₁ J₂ : Type u} {ℬ₁ : Set (Set J₁)}
    {ℬ₂ : Set (Set J₂)} (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (hiso : IsIsoSetFn ℬ₁ ℬ₂ φ₁ φ₂)
    (h : normCoverageProp ℬ₁ h₁ φ₁) : normCoverageProp ℬ₂ h₂ φ₂ := by
  rcases isIsoSetFn_iff.mp hiso with ⟨f, hf₁, -, hfeq⟩
  rcases normCoverageProp_iff.mp h with ⟨hnorm, hcov⟩
  rcases isSetAlgCoverage_iff.mp hcov with ⟨h0, hkalt⟩
  have hval : ∀ B ∈ ℬ₂, φ₂ B = φ₁ (f ⁻¹' B) := fun B hB ↦ by
    have heq := hfeq (f ⁻¹' B) (hf₁ B hB)
    rwa [Equiv.image_preimage] at heq
  refine normCoverageProp_iff.mpr ⟨?_, isSetAlgCoverage_iff.mpr ⟨?_, fun k hk ↦ ?_⟩⟩
  · rw [isNormalized_iff, hval univ h₂.univ_mem, preimage_univ]
    exact isNormalized_iff.mp hnorm
  · rw [hval ∅ h₂.empty_mem, preimage_empty, h0]
  · rw [satisfiesSetAlgKAlt_iff]
    intro A₀ hA₀ A hA
    have hsum : kAltSum φ₂ k A₀ A = kAltSum φ₁ k (f ⁻¹' A₀) (fun i ↦ f ⁻¹' A i) := by
      simp only [kAltSum_def]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hmem : A₀ ∪ (⋃ i ∈ K, A i) ∈ ℬ₂ :=
        h₂.union_mem hA₀ (h₂.biUnion_mem K fun i _ ↦ hA i)
      rw [hval _ hmem, preimage_union, preimage_iUnion₂]
    rw [hsum]
    exact satisfiesSetAlgKAlt_iff.mp (hkalt k hk) (f ⁻¹' A₀) (hf₁ A₀ hA₀) _
      (fun i ↦ hf₁ (A i) (hA i))

lemma isSetFnProperty_normCoverageProp : IsSetFnProperty normCoverageProp.{u} := by
  rw [isSetFnProperty_iff']
  intro J₁ J₂ ℬ₁ ℬ₂ h₁ h₂ φ₁ φ₂ hiso
  exact ⟨normCoverageProp_imp_of_iso h₁ h₂ hiso,
    normCoverageProp_imp_of_iso h₂ h₁ (isIsoSetFn_symm hiso)⟩

/-- `normCoverageProp` is a finitary property of set functions. -/
theorem isFinitaryProperty_normCoverageProp : IsFinitaryProperty normCoverageProp.{0} := by
  refine isFinitaryProperty_iff'.mpr ⟨isSetFnProperty_normCoverageProp, fun ℬ hℬ φ ↦ ?_⟩
  constructor
  · intro h n Q
    rcases normCoverageProp_iff.mp h with ⟨hnorm, hcov⟩
    rcases isSetAlgCoverage_iff.mp hcov with ⟨h0, hkalt⟩
    refine normCoverageProp_iff.mpr ⟨?_, isSetAlgCoverage_iff.mpr ⟨?_, fun k hk ↦ ?_⟩⟩
    · rw [isNormalized_iff, quotientSetFn_univ]; exact isNormalized_iff.mp hnorm
    · rw [quotientSetFn_empty, h0]
    · rw [satisfiesSetAlgKAlt_iff]
      intro A₀ _ A _
      have hsum : kAltSum (quotientSetFn φ Q) k A₀ A =
          kAltSum φ k (⋃ i ∈ A₀, Q.parts i) (fun r ↦ ⋃ i ∈ A r, Q.parts i) := by
        simp only [kAltSum_def, quotientSetFn_apply]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        congr 2
        ext z
        simp only [mem_iUnion, mem_union]
        exact ⟨fun ⟨i, hi, hzi⟩ ↦ hi.elim (fun h0 ↦ Or.inl ⟨i, h0, hzi⟩)
            fun ⟨r, hrK, hAr⟩ ↦ Or.inr ⟨r, hrK, i, hAr, hzi⟩,
          fun hz ↦ hz.elim (fun ⟨i, h0, hzi⟩ ↦ ⟨i, Or.inl h0, hzi⟩)
            fun ⟨r, hrK, i, hAr, hzi⟩ ↦ ⟨i, Or.inr ⟨r, hrK, hAr⟩, hzi⟩⟩
      rw [hsum]
      exact satisfiesSetAlgKAlt_iff.mp (hkalt k hk) _ (Q.biUnion_mem hℬ A₀) _
        (fun r ↦ Q.biUnion_mem hℬ (A r))
  · intro hall
    let Q₁ : MeasurablePartition ℬ 1 :=
      ⟨fun _ ↦ univ, fun _ ↦ hℬ.univ_mem, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
        by ext x; simp⟩
    rcases normCoverageProp_iff.mp (hall 1 Q₁) with ⟨hnorm₁, hcov₁⟩
    refine normCoverageProp_iff.mpr ⟨?_, isSetAlgCoverage_iff.mpr ⟨?_, fun k hk ↦ ?_⟩⟩
    · rw [isNormalized_iff]; have h := isNormalized_iff.mp hnorm₁; rwa [quotientSetFn_univ] at h
    · have h0 := (isSetAlgCoverage_iff.mp hcov₁).1; rwa [quotientSetFn_empty] at h0
    · rw [satisfiesSetAlgKAlt_iff]
      intro A₀ hA₀ A hA
      let B : Fin (k + 1) → Set _ := Fin.cons A₀ A
      have hB : ∀ r, B r ∈ ℬ := Fin.cases hA₀ hA
      obtain ⟨n, Q, S, hS⟩ := exists_measurablePartition_of_fin hℬ (k + 1) B hB
      rcases normCoverageProp_iff.mp (hall n Q) with ⟨-, hcovQ⟩
      have hQ_kalt := satisfiesSetAlgKAlt_iff.mp ((isSetAlgCoverage_iff.mp hcovQ).2 k hk)
        (S 0) trivial (fun i ↦ S i.succ) (fun _ ↦ trivial)
      have hsum : kAltSum (quotientSetFn φ Q) k (S 0) (fun i ↦ S i.succ) =
          kAltSum φ k A₀ A := by
        simp only [kAltSum_def, quotientSetFn_apply]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        congr 2
        have h0eq : A₀ = ⋃ j ∈ S 0, Q.parts j := hS 0
        have hAeq : ∀ i : Fin k, A i = ⋃ j ∈ S i.succ, Q.parts j := fun i ↦ hS i.succ
        ext z; simp only [mem_iUnion, mem_union]
        rw [h0eq]
        simp only [mem_iUnion]
        constructor
        · rintro ⟨j, hj | ⟨i, hiK, hj⟩, hzj⟩
          · exact Or.inl ⟨j, hj, hzj⟩
          · refine Or.inr ⟨i, hiK, ?_⟩
            rw [hAeq i]; exact mem_biUnion hj hzj
        · rintro (⟨j, hj, hzj⟩ | ⟨i, hiK, hzA⟩)
          · exact ⟨j, Or.inl hj, hzj⟩
          · rw [hAeq i] at hzA
            rcases mem_iUnion₂.mp hzA with ⟨j, hj, hzj⟩
            exact ⟨j, Or.inr ⟨i, hiK, hj⟩, hzj⟩
      rwa [hsum] at hQ_kalt

/-- `normCoverageProp` is a closed property of set functions. -/
theorem isClosedProperty_normCoverageProp : IsClosedProperty normCoverageProp.{0} := by
  rw [isClosedProperty_iff']
  intro J ℬ hℬ n Q
  let ev (X : Set (Fin n)) : (↥ℬ → ℝ) → ℝ :=
    fun f ↦ f ⟨⋃ i ∈ X, Q.parts i, Q.biUnion_mem hℬ X⟩
  have hev : ∀ X, Continuous (ev X) := fun X ↦ continuous_apply _
  have heq : {f : ↥ℬ → ℝ | normCoverageProp univ isSetAlgebra_univ (fun X ↦ ev X f)} =
      {f | ev univ f = 1} ∩ {f | ev ∅ f = 0} ∩
      ⋂ (k : ℕ) (_ : 0 < k) (A₀ : Set (Fin n)) (A : Fin k → Set (Fin n)),
        {f | ∑ K : Finset (Fin k), (-1 : ℝ) ^ K.card * ev (A₀ ∪ ⋃ i ∈ K, A i) f ≤ 0} := by
    ext f
    simp only [mem_ofPred_eq, normCoverageProp_iff, isNormalized_iff, isSetAlgCoverage_iff,
      satisfiesSetAlgKAlt_iff, mem_univ, forall_true_left, kAltSum_def, mem_inter_iff, mem_iInter]
    tauto
  have hcont_sum : ∀ {k : ℕ} (A₀ : Set (Fin n)) (A : Fin k → Set (Fin n))
      (s : Finset (Finset (Fin k))),
      Continuous (fun f ↦ ∑ K ∈ s, (-1 : ℝ) ^ K.card * ev (A₀ ∪ ⋃ i ∈ K, A i) f) := by
    intro k A₀ A s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert K s hKs ih =>
      simp_rw [Finset.sum_insert hKs]
      exact (continuous_const.mul (hev _)).add ih
  rw [heq]
  exact ((isClosed_eq (hev univ) continuous_const).inter
      (isClosed_eq (hev ∅) continuous_const)).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun A₀ ↦
      isClosed_iInter fun A ↦ isClosed_le (hcont_sum A₀ A Finset.univ) continuous_const)

/-- `normCoverageProp` is an extendable property of set functions via its Choquet–Möbius
decomposition. -/
theorem isExtendableProperty_normCoverageProp : IsExtendableProperty normCoverageProp.{0} := by
  rw [isExtendableProperty_iff']
  intro n φ hφ α _ A hAne hAdisj hAun
  rcases normCoverageProp_univ_finite_iff.mp hφ with ⟨hnorm, hcov⟩
  let uSet (X : Set (Fin n)) : Set α := ⋃ i ∈ X, A i
  let ψ (Y : Set α) : ℝ :=
    ∑ X : {X : Set (Fin n) // X.Nonempty}, coverageCoeff φ X.1 * extremalCoverage (uSet X.1) Y
  have hnn : ∀ X : {X : Set (Fin n) // X.Nonempty}, 0 ≤ coverageCoeff φ X.1 :=
    fun X ↦ (isCoverageFn_iff_coverageCoeff_nonneg.mp hcov).2 X.1 X.2
  have hext_eq : ∀ S : Set (Fin n), ψ (⋃ i ∈ S, A i) = φ S := fun S ↦ by
    dsimp only [ψ]
    rw [sum_coverageCoeff_extremalCoverage hcov.map_empty S]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    congr 1
    have hiff : ((⋃ i ∈ S, A i) ∩ uSet X.1).Nonempty ↔ (S ∩ X.1).Nonempty := by
      constructor
      · rintro ⟨x, hxS, hxX⟩
        rcases mem_iUnion₂.mp hxS with ⟨i, hiS, hxi⟩
        rcases mem_iUnion₂.mp hxX with ⟨j, hjX, hxj⟩
        have hij : i = j := by by_contra hne; exact (hAdisj hne).le_bot ⟨hxi, hxj⟩
        exact ⟨i, hiS, hij ▸ hjX⟩
      · rintro ⟨i, hiS, hiX⟩
        obtain ⟨x, hx⟩ := hAne i
        exact ⟨x, mem_biUnion hiS hx, mem_biUnion hiX hx⟩
    by_cases hSX : (S ∩ X.1).Nonempty
    · rw [extremalCoverage_of_nonempty (hiff.mpr hSX), extremalCoverage_of_nonempty hSX]
    · rw [extremalCoverage_of_disjoint (not_nonempty_iff_eq_empty.mp (hSX ∘ hiff.mp)),
        extremalCoverage_of_disjoint (not_nonempty_iff_eq_empty.mp hSX)]
  have hψ_cov : IsCoverageFn ψ := by
    refine isCoverageFn_iff_forall_kAlternating.mpr ⟨?_, fun k hk ↦ ?_⟩
    · dsimp only [ψ]
      exact Finset.sum_eq_zero fun X _ ↦ by rw [extremalCoverage_empty_right, mul_zero]
    · rw [satisfiesKAlt_iff]; intro Y₀ Y
      rw [show kAltSum ψ k Y₀ Y = ∑ X : {X : Set (Fin n) // X.Nonempty},
          coverageCoeff φ X.1 * kAltSum (extremalCoverage (uSet X.1)) k Y₀ Y by
        simp only [kAltSum_def, ψ, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact Finset.sum_nonpos fun X _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn X)
        (satisfiesKAlt_iff.mp (satisfiesKAlt_extremalCoverage _ hk) Y₀ Y)
  have hψ_norm : IsNormalized ψ := by
    rw [isNormalized_iff]
    have h1 := hext_eq univ
    rw [show (⋃ i ∈ (univ : Set (Fin n)), A i) = univ by simpa using hAun] at h1
    exact h1.trans (isNormalized_iff.mp hnorm)
  exact ⟨ψ, normCoverageProp_univ_finite_iff.mpr ⟨hψ_norm, hψ_cov⟩, hext_eq⟩

/-- `normCoverageProp` is a liftable property of set functions. -/
theorem isLiftableProperty_normCoverageProp : IsLiftableProperty normCoverageProp.{0} := by
  rw [isLiftableProperty_iff']
  intro S₁ S₂ _ _ φ₁ φ₂ h₁ h₂
  rcases normCoverageProp_univ_finite_iff.mp h₁ with ⟨hnorm₁, hcov₁⟩
  rcases normCoverageProp_univ_finite_iff.mp h₂ with ⟨hnorm₂, hcov₂⟩
  obtain ⟨φ, hcov, htp⟩ := exists_coverage_tensorProduct hcov₁ hcov₂
  have hnorm : IsNormalized φ := by
    rw [isNormalized_iff, ← univ_prod_univ, isTensorProduct_iff.mp htp univ univ,
      isNormalized_iff.mp hnorm₁, isNormalized_iff.mp hnorm₂, mul_one]
  exact ⟨φ, normCoverageProp_univ_finite_iff.mpr ⟨hnorm, hcov⟩, htp.isCoupling⟩

/-- `normCoverageProp` is `1`-bounded. -/
theorem isBoundedProperty_normCoverageProp : IsBoundedProperty 1 normCoverageProp.{0} := by
  refine isBoundedProperty_iff'.mpr ⟨zero_le_one, fun ℬ hℬ φ hφ A hA ↦ ?_⟩
  rcases normCoverageProp_iff.mp hφ with ⟨hnorm, hcov⟩
  rcases isSetAlgCoverage_iff.mp hcov with ⟨h0, hkalt⟩
  have h1alt : ∀ X Y, X ∈ ℬ → Y ∈ ℬ → X ⊆ Y → φ X ≤ φ Y := fun X Y hX hY hXY ↦ by
    have hk1 := satisfiesSetAlgKAlt_iff.mp (hkalt 1 zero_lt_one) X hX (fun _ ↦ Y) (fun _ ↦ hY)
    rw [kAltSum_def] at hk1
    have hsum : (∑ K : Finset (Fin 1), (-1 : ℝ) ^ K.card * φ (X ∪ ⋃ i ∈ K, (fun _ ↦ Y) i)) =
        φ X - φ (X ∪ Y) := by
      rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by
        ext K; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0K : (0 : Fin 1) ∈ K
        · exact Or.inr (by ext i; fin_cases i; simpa using h0K)
        · exact Or.inl (by ext i; fin_cases i; simpa using h0K)]
      rw [Finset.sum_pair (by decide), Finset.card_empty, Finset.card_singleton]
      simp [sub_eq_add_neg]
    rw [hsum, union_eq_self_of_subset_left hXY] at hk1
    linarith
  have hnn : 0 ≤ φ A := by
    have h := h1alt ∅ A hℬ.empty_mem hA (empty_subset A)
    rwa [h0] at h
  have hle : φ A ≤ 1 := by
    rw [← isNormalized_iff.mp hnorm]
    exact h1alt A univ hA hℬ.univ_mem (subset_univ A)
  exact abs_le.mpr ⟨by linarith, hle⟩

/-- There exists a universal normalized coverage set function on `(ℤ, univ)`. -/
theorem exists_universal_coverage_on_int :
    ∃ F : Set ℤ → ℝ, IsUniversalFor normCoverageProp.{0} univ isSetAlgebra_univ F := by
  refine exists_universal_setFn_on_int le_rfl isFinitaryProperty_normCoverageProp
    isClosedProperty_normCoverageProp isExtendableProperty_normCoverageProp
    isLiftableProperty_normCoverageProp isBoundedProperty_normCoverageProp
    ⟨1, zero_lt_one, extremalCoverage univ, ?_, ?_⟩
  · exact normCoverageProp_univ_finite_iff.mpr
      ⟨isNormalized_extremalCoverage (⟨0, mem_univ 0⟩ : (univ : Set (Fin 1)).Nonempty),
        isCoverageFn_extremalCoverage univ⟩
  · exact isNormalized_extremalCoverage (⟨0, mem_univ 0⟩ : (univ : Set (Fin 1)).Nonempty)

end UniversalCoverage

end Papers.arxiv_2411_02197
