module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Data.Multiset.Filter
public import Papers.arxiv_2412_01414.STheory

/-!
# Constructive Cut Elimination for `GS` and `GS'` (`Theorem 3`)

This module formalizes Theorem 3 of Andrzej Indrzejczak,
*"Towards Proof-Theoretic Formulation of the General Theory of Term-Forming Operators"*
(`arXiv:2412.01414`, `main.tex`, Section 3.1, lines 507–517):

- **Gentzen's Mix / Multicut Elimination (`mix_elim`)**: double strong induction on cut-formula
  complexity (`degreeFormula φ`) and total derivation height (`d₁.height + d₂.height`), using
  height-preserving parameter renaming (`exists_substParam_deriv`) to keep eigenvariables fresh
  for `(∀⇒)`, `(⇒∃)`, `(Ext)`, `(ExtAV)`, and `(a⇒)` across principal and non-principal cuts.
- **Theorem 3 (`theorem_3_gs`, `theorem_3_gs'`)**: constructive cut elimination for the pure
  parameter-witness S-theory sequent calculi `GS` and `GS'`:
  `Proves GS s ↔ CutFreeProves GS s` and `Proves GS' s ↔ CutFreeProves GS' s`.

## Source correspondence

- `main.tex` (`Theorem 3`, lines 507–517):
  `theorem_3_gs`, `theorem_3_gs'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section SCutElim

variable {P : Type u} {ar : P → ℕ}

/-! ### Multiset Erasure, Contraction, and Cut-Free Calculus Helpers -/

private def castMix {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ₁, Δ₁⟩)
    (h₁ : Γ₁ = Γ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    (h₂ : Δ₁ = Δ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) :
    TFODeriv spec ⟨Γ₂, Δ₂⟩ :=
  TFODeriv.castAnt h₁ (TFODeriv.castSuc h₂ d)

private noncomputable def ax_of_mem {spec : CalcSpec P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {ψ : TFOFormula P ar} (hΓ : ψ ∈ Γ) (hΔ : ψ ∈ Δ) : TFODeriv spec ⟨Γ, Δ⟩ := by
  classical
  exact TFODeriv.castAnt (Multiset.cons_erase hΓ)
    (TFODeriv.castSuc (Multiset.cons_erase hΔ) (.ax ψ (Γ.erase ψ) (Δ.erase ψ)))

private structure IsSTheoryCutFree (spec : CalcSpec P ar) : Prop where
  allowCut_false : spec.allowCut = false
  pureQuant_true : spec.pureQuant = true
  extraAxioms_empty : spec.extraAxioms = ∅
  hasRefPrime_false : spec.hasRefPrime = false
  has1LL_false : spec.has1LL = false
  has2LLRestricted_false : spec.has2LLRestricted = false
  basic : IsBasicSTheorySpec spec

private theorem gs_withoutCut_isSTheoryCutFree :
    IsSTheoryCutFree (GS (P := P) (ar := ar)).withoutCut :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, isBasicSTheorySpec_rfl⟩

private theorem gs'_withoutCut_isSTheoryCutFree :
    IsSTheoryCutFree (GS' (P := P) (ar := ar)).withoutCut :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, isBasicSTheorySpec_rfl⟩

private noncomputable def eraseAll (φ : TFOFormula P ar)
    (M : Multiset (TFOFormula P ar)) : Multiset (TFOFormula P ar) := by
  classical
  exact M.filter (· ≠ φ)

private theorem eraseAll_le (φ : TFOFormula P ar) (M : Multiset (TFOFormula P ar)) :
    eraseAll φ M ≤ M := by classical exact Multiset.filter_le _ _

private theorem eraseAll_of_notMem {φ : TFOFormula P ar} {M : Multiset (TFOFormula P ar)}
    (h : φ ∉ M) : eraseAll φ M = M := by
  classical
  unfold eraseAll; exact Multiset.filter_eq_self.mpr fun ψ hψ hEq ↦ h (hEq ▸ hψ)

private theorem eraseAll_cons_self (φ : TFOFormula P ar) (M : Multiset (TFOFormula P ar)) :
    eraseAll φ (φ ::ₘ M) = eraseAll φ M := by classical simp [eraseAll]

private theorem eraseAll_cons_of_ne {ψ φ : TFOFormula P ar} (h : ψ ≠ φ)
    (M : Multiset (TFOFormula P ar)) :
    eraseAll φ (ψ ::ₘ M) = ψ ::ₘ eraseAll φ M := by classical simp [eraseAll, h]

private theorem eraseAll_add (φ : TFOFormula P ar) (M₁ M₂ : Multiset (TFOFormula P ar)) :
    eraseAll φ (M₁ + M₂) = eraseAll φ M₁ + eraseAll φ M₂ := by
  classical simp [eraseAll, Multiset.filter_add]

private theorem eraseAll_self_le_add {M : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar) :
    M + eraseAll χ (χ ::ₘ M) ≤ M + M := by
  rw [eraseAll_cons_self]; exact add_le_add le_rfl (eraseAll_le _ _)

private theorem eraseAll_self_le_add' {M : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar) :
    eraseAll χ (χ ::ₘ M) + M ≤ M + M := by
  rw [eraseAll_cons_self]; exact add_le_add (eraseAll_le _ _) le_rfl

private theorem eraseAll_twice_le (χ₁ χ₂ : TFOFormula P ar) (M : Multiset (TFOFormula P ar)) :
    eraseAll χ₂ (eraseAll χ₁ M) ≤ M :=
  le_trans (eraseAll_le _ _) (eraseAll_le _ _)

private theorem not_mem_paramsMultiset_eraseAll {φ : TFOFormula P ar}
    {M : Multiset (TFOFormula P ar)} {c : ℕ} (hc : c ∉ paramsMultiset M) :
    c ∉ paramsMultiset (eraseAll φ M) := by
  classical
  rw [mem_paramsMultiset_iff]; rintro ⟨ψ, hψ, hmem⟩
  exact hc (mem_paramsMultiset_iff.mpr ⟨ψ, (Multiset.mem_filter.mp hψ).1, hmem⟩)

private theorem exists_add_cons_eraseAll {φ : TFOFormula P ar}
    {M : Multiset (TFOFormula P ar)} (hφ : φ ∈ M) :
    ∃ R, (∀ ψ ∈ R, ψ = φ) ∧ φ ::ₘ eraseAll φ M + R = M := by
  classical
  have hle : φ ::ₘ eraseAll φ M ≤ M := by
    rw [Multiset.le_iff_count]; intro ψ
    by_cases hψ : ψ = φ
    · subst hψ; simp [eraseAll, Nat.succ_le_of_lt (Multiset.count_pos.mpr hφ)]
    · simp [eraseAll, hψ]
  rcases exists_add_of_le hle with ⟨R, hR⟩
  refine ⟨R, fun ψ hψ ↦ ?_, hR.symm⟩
  by_contra hne
  have hcnt := congrArg (Multiset.count ψ) hR
  simp only [Multiset.count_cons_of_ne hne, eraseAll,
    Multiset.count_filter_of_pos (p := (· ≠ φ)) hne, Multiset.count_add] at hcnt
  have := Multiset.count_pos.mpr hψ; omega

private noncomputable def contract_list_left {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} :
    ∀ (l : List (TFOFormula P ar)), (∀ ψ ∈ l, ψ = φ) →
      TFODeriv spec ⟨φ ::ₘ Γ + (l : Multiset _), Δ⟩ →
      TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩
  | [], _, d => TFODeriv.castAnt (add_zero _) d
  | ψ :: l, honly, d => by
    have hψ : ψ = φ := honly ψ (List.mem_cons_self ..)
    subst hψ
    have d' : TFODeriv spec ⟨ψ ::ₘ ψ ::ₘ (Γ + (l : Multiset _)), Δ⟩ :=
      TFODeriv.castAnt (by rw [Multiset.cons_add, ← Multiset.cons_coe, Multiset.add_cons]) d
    exact contract_list_left l (fun χ hχ ↦ honly χ (List.mem_cons_of_mem _ hχ))
      (TFODeriv.castAnt (Multiset.cons_add _ _ _).symm (.contrL ψ d'))

private noncomputable def contract_to_single_left {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} (hφ : φ ∈ Γ) (d : TFODeriv spec ⟨Γ, Δ⟩) :
    TFODeriv spec ⟨φ ::ₘ eraseAll φ Γ, Δ⟩ := by
  have hex := exists_add_cons_eraseAll hφ
  have hR_spec := Classical.choose_spec hex
  let l := (Classical.choose hex).toList
  have hR_eq : (l : Multiset (TFOFormula P ar)) = Classical.choose hex := Multiset.coe_toList _
  rw [← hR_eq] at hR_spec
  rcases hR_spec with ⟨hR_only, hR⟩
  exact contract_list_left l (fun ψ hψ ↦ hR_only ψ (Multiset.mem_coe.mpr hψ))
    (TFODeriv.castAnt hR.symm d)

private noncomputable def contract_list_right {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} :
    ∀ (l : List (TFOFormula P ar)), (∀ ψ ∈ l, ψ = φ) →
      TFODeriv spec ⟨Γ, φ ::ₘ Δ + (l : Multiset _)⟩ →
      TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩
  | [], _, d => TFODeriv.castSuc (add_zero _) d
  | ψ :: l, honly, d => by
    have hψ : ψ = φ := honly ψ (List.mem_cons_self ..)
    subst hψ
    have d' : TFODeriv spec ⟨Γ, ψ ::ₘ ψ ::ₘ (Δ + (l : Multiset _))⟩ :=
      TFODeriv.castSuc (by rw [Multiset.cons_add, ← Multiset.cons_coe, Multiset.add_cons]) d
    exact contract_list_right l (fun χ hχ ↦ honly χ (List.mem_cons_of_mem _ hχ))
      (TFODeriv.castSuc (Multiset.cons_add _ _ _).symm (.contrR ψ d'))

private noncomputable def contract_to_single_right {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} (hφ : φ ∈ Δ) (d : TFODeriv spec ⟨Γ, Δ⟩) :
    TFODeriv spec ⟨Γ, φ ::ₘ eraseAll φ Δ⟩ := by
  have hex := exists_add_cons_eraseAll hφ
  have hR_spec := Classical.choose_spec hex
  let l := (Classical.choose hex).toList
  have hR_eq : (l : Multiset (TFOFormula P ar)) = Classical.choose hex := Multiset.coe_toList _
  rw [← hR_eq] at hR_spec
  rcases hR_spec with ⟨hR_only, hR⟩
  exact contract_list_right l (fun ψ hψ ↦ hR_only ψ (Multiset.mem_coe.mpr hψ))
    (TFODeriv.castSuc hR.symm d)

private noncomputable def mix_cons_ant {spec : CalcSpec P ar} {φ χ : TFOFormula P ar}
    {G D : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨eraseAll φ (χ ::ₘ G), D⟩) :
    TFODeriv spec ⟨χ ::ₘ eraseAll φ G, D⟩ := by
  classical
  by_cases h : χ = φ
  · subst h; rw [eraseAll_cons_self] at d; exact .weakL χ d
  · rw [eraseAll_cons_of_ne h] at d; exact d

private noncomputable def mix_cons_suc {spec : CalcSpec P ar} {φ χ : TFOFormula P ar}
    {G D : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨G, eraseAll φ (χ ::ₘ D)⟩) :
    TFODeriv spec ⟨G, χ ::ₘ eraseAll φ D⟩ := by
  classical
  by_cases h : χ = φ
  · subst h; rw [eraseAll_cons_self] at d; exact .weakR χ d
  · rw [eraseAll_cons_of_ne h] at d; exact d

private noncomputable def mix_cons_suc_head {spec : CalcSpec P ar} {φ χ : TFOFormula P ar}
    {G D E : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨G, eraseAll φ (χ ::ₘ D) + E⟩) :
    TFODeriv spec ⟨G, χ ::ₘ (eraseAll φ D + E)⟩ := by
  classical
  by_cases h : χ = φ
  · subst h; rw [eraseAll_cons_self] at d; exact .weakR χ d
  · rw [eraseAll_cons_of_ne h] at d; exact TFODeriv.castSuc (Multiset.cons_add _ _ _) d

private noncomputable def mix_two_cons_suc_head {spec : CalcSpec P ar} {φ χ₁ χ₂ : TFOFormula P ar}
    {G D E : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨G, eraseAll φ (χ₁ ::ₘ χ₂ ::ₘ D) + E⟩) :
    TFODeriv spec ⟨G, χ₁ ::ₘ χ₂ ::ₘ (eraseAll φ D + E)⟩ :=
  TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
    (mix_cons_suc_head (φ := φ) (χ := χ₂) (E := {χ₁} + E)
      (TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
        (mix_cons_suc_head d)))

private noncomputable def mix_cons_ant_tail {spec : CalcSpec P ar} {φ χ : TFOFormula P ar}
    {H G D : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨H + eraseAll φ (χ ::ₘ G), D⟩) :
    TFODeriv spec ⟨H + (χ ::ₘ eraseAll φ G), D⟩ := by
  classical
  by_cases h : χ = φ
  · subst h; rw [eraseAll_cons_self] at d
    exact TFODeriv.castAnt (by simp only [Multiset.add_cons]) (.weakL χ d)
  · rw [eraseAll_cons_of_ne h] at d; exact d

private noncomputable def mix_cons_suc_tail {spec : CalcSpec P ar} {φ χ : TFOFormula P ar}
    {G H D : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨G, H + eraseAll φ (χ ::ₘ D)⟩) :
    TFODeriv spec ⟨G, H + (χ ::ₘ eraseAll φ D)⟩ := by
  classical
  by_cases h : χ = φ
  · subst h; rw [eraseAll_cons_self] at d
    exact TFODeriv.castSuc (by simp only [Multiset.add_cons]) (.weakR χ d)
  · rw [eraseAll_cons_of_ne h] at d; exact d

private noncomputable def mix_two_cons_ant_tail {spec : CalcSpec P ar} {φ χ₁ χ₂ : TFOFormula P ar}
    {H G D : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨H + eraseAll φ (χ₁ ::ₘ χ₂ ::ₘ G), D⟩) :
    TFODeriv spec ⟨H + (χ₁ ::ₘ χ₂ ::ₘ eraseAll φ G), D⟩ :=
  TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
    (mix_cons_ant_tail (φ := φ) (χ := χ₂) (H := H + {χ₁}) (G := G)
      (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
        (mix_cons_ant_tail (φ := φ) (χ := χ₁) (H := H) (G := χ₂ ::ₘ G) d)))

private noncomputable def mix_two_cons_ant {spec : CalcSpec P ar} {φ χ₁ χ₂ : TFOFormula P ar}
    {G D : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨eraseAll φ (χ₁ ::ₘ χ₂ ::ₘ G), D⟩) :
    TFODeriv spec ⟨χ₁ ::ₘ χ₂ ::ₘ eraseAll φ G, D⟩ :=
  TFODeriv.castAnt (Multiset.singleton_add _ _)
    (mix_cons_ant_tail (φ := φ) (χ := χ₂) (H := {χ₁}) (G := G)
      (TFODeriv.castAnt (by simp) (mix_cons_ant d)))

private noncomputable def mix_two_cons_suc {spec : CalcSpec P ar} {φ χ₁ χ₂ : TFOFormula P ar}
    {G D : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨G, eraseAll φ (χ₁ ::ₘ χ₂ ::ₘ D)⟩) :
    TFODeriv spec ⟨G, χ₁ ::ₘ χ₂ ::ₘ eraseAll φ D⟩ :=
  TFODeriv.castSuc (Multiset.singleton_add _ _)
    (mix_cons_suc_tail (φ := φ) (χ := χ₂) (H := {χ₁}) (D := D)
      (TFODeriv.castSuc (by simp) (mix_cons_suc d)))

private noncomputable def mix_contract_step {spec : CalcSpec P ar}
    {G D : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar)
    (d : TFODeriv spec ⟨G + eraseAll χ (χ ::ₘ G), eraseAll χ (χ ::ₘ D) + D⟩) :
    TFODeriv spec ⟨G + G, D + D⟩ := by
  classical
  have h₁ := exists_add_of_le (eraseAll_self_le_add (M := G) χ)
  have h₂ := exists_add_of_le (eraseAll_self_le_add' (M := D) χ)
  rw [Classical.choose_spec h₁, Classical.choose_spec h₂]
  exact castMix
    (weakLMultiset (Classical.choose h₁) (weakRMultiset (Classical.choose h₂) d))
    (by ac_rfl) (by ac_rfl)

private noncomputable def mix_bin_contract {spec : CalcSpec P ar}
    (G D : Multiset (TFOFormula P ar)) {G₁ G₂ G₃ D₁ D₂ D₃ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨G₁ + (G₂ + G₃), D₁ + (D₂ + D₃)⟩)
    (hG : G₁ + (G₂ + G₃) ≤ G + (G + G)) (hD : D₁ + (D₂ + D₃) ≤ D + (D + D)) :
    TFODeriv spec ⟨G, D⟩ := by
  classical
  have h₁ := exists_add_of_le hG
  have h₂ := exists_add_of_le hD
  have d' : TFODeriv spec ⟨G + (G + G), D + (D + D)⟩ := by
    rw [Classical.choose_spec h₁, Classical.choose_spec h₂]
    exact castMix
      (weakLMultiset (Classical.choose h₁) (weakRMultiset (Classical.choose h₂) d))
      (by ac_rfl) (by ac_rfl)
  have d₁ : TFODeriv spec ⟨G + G, D + (D + D)⟩ :=
    sContrLMultiset (Γ := G) G (TFODeriv.castAnt (by ac_rfl) d')
  have d₂ : TFODeriv spec ⟨G, D + (D + D)⟩ :=
    TFODeriv.castAnt (add_zero _)
      (sContrLMultiset (Γ := 0) G (TFODeriv.castAnt (add_zero _).symm d₁))
  have d₃ : TFODeriv spec ⟨G, D + D⟩ :=
    sContrRMultiset (Δ := D) D (TFODeriv.castSuc (by ac_rfl) d₂)
  exact TFODeriv.castSuc (add_zero _)
    (sContrRMultiset (Δ := 0) D (TFODeriv.castSuc (add_zero _).symm d₃))

private theorem ne_of_degreeFormula_lt {ψ φ : TFOFormula P ar}
    (h : degreeFormula ψ < degreeFormula φ) : ψ ≠ φ := fun heq ↦ by subst heq; omega

/-! ### Eigenvariable Freshness Renaming Helpers -/

private theorem fresh_params_mix_one {c : ℕ} {φ : TFOFormula P ar}
    {A B C D : Multiset (TFOFormula P ar)} {ψ : TFOFormula P ar}
    (hc : c ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ ∪
      paramsMultiset C ∪ paramsMultiset D) :
    (c ∉ paramsMultiset (C + eraseAll φ A) ∪
      paramsMultiset (eraseAll φ D + B) ∪ paramsFormula ψ) ∧
    (c ∉ paramsMultiset (A + eraseAll φ C) ∪
      paramsMultiset (eraseAll φ B + D) ∪ paramsFormula ψ) := by
  simp only [paramsMultiset_add, Finset.mem_union, not_or] at hc ⊢
  exact ⟨⟨⟨⟨hc.1.2, not_mem_paramsMultiset_eraseAll hc.1.1.1.1⟩,
    ⟨not_mem_paramsMultiset_eraseAll hc.2, hc.1.1.1.2⟩⟩, hc.1.1.2⟩,
    ⟨⟨⟨hc.1.1.1.1, not_mem_paramsMultiset_eraseAll hc.1.2⟩,
    ⟨not_mem_paramsMultiset_eraseAll hc.1.1.1.2, hc.2⟩⟩, hc.1.1.2⟩⟩

private theorem fresh_params_mix_two {c : ℕ} {φ : TFOFormula P ar}
    {A B C D : Multiset (TFOFormula P ar)} {ψ₁ ψ₂ : TFOFormula P ar}
    (hc : c ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ₁ ∪
      paramsFormula ψ₂ ∪ paramsMultiset C ∪ paramsMultiset D) :
    (c ∉ paramsMultiset (C + eraseAll φ A) ∪ paramsMultiset (eraseAll φ D + B) ∪
      paramsFormula ψ₁ ∪ paramsFormula ψ₂) ∧
    (c ∉ paramsMultiset (A + eraseAll φ C) ∪ paramsMultiset (eraseAll φ B + D) ∪
      paramsFormula ψ₁ ∪ paramsFormula ψ₂) := by
  simp only [paramsMultiset_add, Finset.mem_union, not_or] at hc ⊢
  exact ⟨⟨⟨⟨⟨hc.1.2, not_mem_paramsMultiset_eraseAll hc.1.1.1.1.1⟩,
    ⟨not_mem_paramsMultiset_eraseAll hc.2, hc.1.1.1.1.2⟩⟩, hc.1.1.1.2⟩, hc.1.1.2⟩,
    ⟨⟨⟨⟨hc.1.1.1.1.1, not_mem_paramsMultiset_eraseAll hc.1.2⟩,
    ⟨not_mem_paramsMultiset_eraseAll hc.1.1.1.1.2, hc.2⟩⟩, hc.1.1.1.2⟩, hc.1.1.2⟩⟩

private theorem fresh_quant_rename {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    (φ : TFOFormula P ar) (C D A B : Multiset (TFOFormula P ar))
    {x a : ℕ} {ψ : TFOFormula P ar}
    (hfresh : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ) :
    ∃ c, (c ∉ paramsMultiset (C + eraseAll φ A) ∪
          paramsMultiset (eraseAll φ D + B) ∪ paramsFormula ψ) ∧
      (c ∉ paramsMultiset (A + eraseAll φ C) ∪
          paramsMultiset (eraseAll φ B + D) ∪ paramsFormula ψ) ∧
      (∀ (d : TFODeriv spec ⟨A, instBVarFormula x (.param a) ψ ::ₘ B⟩),
        ∃ d' : TFODeriv spec ⟨A, instBVarFormula x (.param c) ψ ::ₘ B⟩, d'.height ≤ d.height) ∧
      (∀ (d : TFODeriv spec ⟨instBVarFormula x (.param a) ψ ::ₘ A, B⟩),
        ∃ d' : TFODeriv spec ⟨instBVarFormula x (.param c) ψ ::ₘ A, B⟩, d'.height ≤ d.height) := by
  simp only [Finset.mem_union, not_or] at hfresh
  let S := paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ ∪
    paramsMultiset C ∪ paramsMultiset D
  let c := freshParam S
  have hfc := fresh_params_mix_one (φ := φ) (freshParam_not_mem S)
  refine ⟨c, hfc.1, hfc.2, ?_, ?_⟩
  · intro d; rcases exists_substParam_deriv hclosed d.height d le_rfl a c with ⟨dc, hht⟩
    refine ⟨TFODeriv.castAnt (by simp only [substParamMultiset_not_mem hfresh.1.1])
      (TFODeriv.castSuc (by simp only [substParamMultiset_cons,
        substParamMultiset_not_mem hfresh.1.2, substParamFormula_instBVar_fresh hfresh.2]) dc), ?_⟩
    rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht
  · intro d; rcases exists_substParam_deriv hclosed d.height d le_rfl a c with ⟨dc, hht⟩
    refine ⟨TFODeriv.castAnt (by simp only [substParamMultiset_cons,
        substParamMultiset_not_mem hfresh.1.1, substParamFormula_instBVar_fresh hfresh.2])
      (TFODeriv.castSuc (by simp only [substParamMultiset_not_mem hfresh.1.2]) dc), ?_⟩
    rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht

private theorem fresh_witness_rename {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    (φ : TFOFormula P ar) (C D A B : Multiset (TFOFormula P ar))
    {a x : ℕ} {ψ : TFOFormula P ar}
    (hfresh : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ)
    (d : TFODeriv spec ⟨.eq (.param a) (.tfo x ψ) ::ₘ A, B⟩) :
    ∃ c, (c ∉ paramsMultiset (C + eraseAll φ A) ∪
          paramsMultiset (eraseAll φ D + B) ∪ paramsFormula ψ) ∧
      (c ∉ paramsMultiset (A + eraseAll φ C) ∪
          paramsMultiset (eraseAll φ B + D) ∪ paramsFormula ψ) ∧
      ∃ d' : TFODeriv spec ⟨.eq (.param c) (.tfo x ψ) ::ₘ A, B⟩, d'.height ≤ d.height := by
  simp only [Finset.mem_union, not_or] at hfresh
  let S := paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ ∪
    paramsMultiset C ∪ paramsMultiset D
  let c := freshParam S
  rcases exists_substParam_deriv hclosed d.height d le_rfl a c with ⟨dc, hht⟩
  have hfc := fresh_params_mix_one (φ := φ) (freshParam_not_mem S)
  refine ⟨c, hfc.1, hfc.2, TFODeriv.castAnt (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1]
      dsimp only [substParamFormula, substParamTerm]
      simp only [eq_self, ↓reduceIte, substParamFormula_not_mem hfresh.2])
    (TFODeriv.castSuc (by simp only [substParamMultiset_not_mem hfresh.1.2]) dc), ?_⟩
  rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht

private theorem fresh_ext_rename {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    (φ : TFOFormula P ar) (C D A B : Multiset (TFOFormula P ar))
    {x a : ℕ} {ψ₁ ψ₂ : TFOFormula P ar}
    (hfresh : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ₁ ∪ paramsFormula ψ₂)
    (d₁ : TFODeriv spec ⟨instBVarFormula x (.param a) ψ₁ ::ₘ A,
      instBVarFormula x (.param a) ψ₂ ::ₘ B⟩)
    (d₂ : TFODeriv spec ⟨instBVarFormula x (.param a) ψ₂ ::ₘ A,
      instBVarFormula x (.param a) ψ₁ ::ₘ B⟩) :
    ∃ c, (c ∉ paramsMultiset (C + eraseAll φ A) ∪
          paramsMultiset (eraseAll φ D + B) ∪ paramsFormula ψ₁ ∪ paramsFormula ψ₂) ∧
      (c ∉ paramsMultiset (A + eraseAll φ C) ∪
          paramsMultiset (eraseAll φ B + D) ∪ paramsFormula ψ₁ ∪ paramsFormula ψ₂) ∧
      ∃ (d₁' : TFODeriv spec ⟨instBVarFormula x (.param c) ψ₁ ::ₘ A,
          instBVarFormula x (.param c) ψ₂ ::ₘ B⟩)
        (d₂' : TFODeriv spec ⟨instBVarFormula x (.param c) ψ₂ ::ₘ A,
          instBVarFormula x (.param c) ψ₁ ::ₘ B⟩),
        d₁'.height ≤ d₁.height ∧ d₂'.height ≤ d₂.height := by
  simp only [Finset.mem_union, not_or] at hfresh
  let S := paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ₁ ∪
    paramsFormula ψ₂ ∪ paramsMultiset C ∪ paramsMultiset D
  let c := freshParam S
  rcases exists_substParam_deriv hclosed d₁.height d₁ le_rfl a c with ⟨d₁c, hht₁⟩
  rcases exists_substParam_deriv hclosed d₂.height d₂ le_rfl a c with ⟨d₂c, hht₂⟩
  have hfc := fresh_params_mix_two (φ := φ) (freshParam_not_mem S)
  refine ⟨c, hfc.1, hfc.2,
    TFODeriv.castAnt (by simp only [substParamMultiset_cons,
        substParamMultiset_not_mem hfresh.1.1.1, substParamFormula_instBVar_fresh hfresh.1.2])
      (TFODeriv.castSuc (by simp only [substParamMultiset_cons,
        substParamMultiset_not_mem hfresh.1.1.2, substParamFormula_instBVar_fresh hfresh.2]) d₁c),
    TFODeriv.castAnt (by simp only [substParamMultiset_cons,
        substParamMultiset_not_mem hfresh.1.1.1, substParamFormula_instBVar_fresh hfresh.2])
      (TFODeriv.castSuc (by simp only [substParamMultiset_cons,
        substParamMultiset_not_mem hfresh.1.1.2, substParamFormula_instBVar_fresh hfresh.1.2]) d₂c),
    ?_, ?_⟩
  · rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht₁
  · rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht₂

private theorem substParam_extAV_one {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    {A B : Multiset (TFOFormula P ar)} {x y a b c : ℕ} {ψ₁ ψ₂ : TFOFormula P ar}
    (hab : a ≠ b)
    (hfa : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ₁ ∪ paramsFormula ψ₂)
    (d₁ : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula x (.param a) ψ₁ ::ₘ A,
      instBVarFormula y (.param b) ψ₂ ::ₘ B⟩)
    (d₂ : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula y (.param b) ψ₂ ::ₘ A,
      instBVarFormula x (.param a) ψ₁ ::ₘ B⟩) :
    ∃ (d₁' : TFODeriv spec ⟨.eq (.param c) (.param b) ::ₘ instBVarFormula x (.param c) ψ₁ ::ₘ A,
        instBVarFormula y (.param b) ψ₂ ::ₘ B⟩)
      (d₂' : TFODeriv spec ⟨.eq (.param c) (.param b) ::ₘ instBVarFormula y (.param b) ψ₂ ::ₘ A,
        instBVarFormula x (.param c) ψ₁ ::ₘ B⟩),
      d₁'.height ≤ d₁.height ∧ d₂'.height ≤ d₂.height := by
  simp only [Finset.mem_union, not_or] at hfa
  rcases exists_substParam_deriv hclosed d₁.height d₁ le_rfl a c with ⟨d₁a, hht₁⟩
  rcases exists_substParam_deriv hclosed d₂.height d₂ le_rfl a c with ⟨d₂a, hht₂⟩
  have ha_ψ₂ : substParamFormula a c (instBVarFormula y (.param b) ψ₂) =
      instBVarFormula y (.param b) ψ₂ := by
    refine substParamFormula_not_mem fun h ↦ ?_
    rcases Finset.mem_union.mp (paramsFormula_instBVarFormula_subset y (.param b) ψ₂ h) with
      h₁ | h₂
    · exact hfa.2 h₁
    · simp [paramsTerm, hab] at h₂
  refine ⟨TFODeriv.castAnt (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.1,
        substParamFormula_instBVar_fresh hfa.1.2]
      dsimp only [substParamFormula, substParamTerm]
      simp only [eq_self, hab.symm, ↓reduceIte])
    (TFODeriv.castSuc (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.2, ha_ψ₂]) d₁a),
    TFODeriv.castAnt (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.1, ha_ψ₂]
      dsimp only [substParamFormula, substParamTerm]
      simp only [eq_self, hab.symm, ↓reduceIte])
    (TFODeriv.castSuc (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.2,
        substParamFormula_instBVar_fresh hfa.1.2]) d₂a),
    ?_, ?_⟩
  · rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht₁
  · rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht₂

private theorem fresh_extAV_rename {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    (φ : TFOFormula P ar) (C D A B : Multiset (TFOFormula P ar))
    {x y a b : ℕ} {ψ₁ ψ₂ : TFOFormula P ar} (hab : a ≠ b)
    (hfa : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ₁ ∪ paramsFormula ψ₂)
    (hfb : b ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ₁ ∪ paramsFormula ψ₂)
    (d₁ : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula x (.param a) ψ₁ ::ₘ A,
      instBVarFormula y (.param b) ψ₂ ::ₘ B⟩)
    (d₂ : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula y (.param b) ψ₂ ::ₘ A,
      instBVarFormula x (.param a) ψ₁ ::ₘ B⟩) :
    ∃ ca cb, ca ≠ cb ∧
      ((ca ∉ paramsMultiset (C + eraseAll φ A) ∪ paramsMultiset (eraseAll φ D + B) ∪
          paramsFormula ψ₁ ∪ paramsFormula ψ₂) ∧
       (ca ∉ paramsMultiset (A + eraseAll φ C) ∪ paramsMultiset (eraseAll φ B + D) ∪
          paramsFormula ψ₁ ∪ paramsFormula ψ₂)) ∧
      ((cb ∉ paramsMultiset (C + eraseAll φ A) ∪ paramsMultiset (eraseAll φ D + B) ∪
          paramsFormula ψ₁ ∪ paramsFormula ψ₂) ∧
       (cb ∉ paramsMultiset (A + eraseAll φ C) ∪ paramsMultiset (eraseAll φ B + D) ∪
          paramsFormula ψ₁ ∪ paramsFormula ψ₂)) ∧
      ∃ (d₁' : TFODeriv spec ⟨.eq (.param ca) (.param cb) ::ₘ
          instBVarFormula x (.param ca) ψ₁ ::ₘ A, instBVarFormula y (.param cb) ψ₂ ::ₘ B⟩)
        (d₂' : TFODeriv spec ⟨.eq (.param ca) (.param cb) ::ₘ
          instBVarFormula y (.param cb) ψ₂ ::ₘ A, instBVarFormula x (.param ca) ψ₁ ::ₘ B⟩),
        d₁'.height ≤ d₁.height ∧ d₂'.height ≤ d₂.height := by
  let S := paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ₁ ∪ paramsFormula ψ₂ ∪
    paramsMultiset C ∪ paramsMultiset D
  let ca := freshParam (S ∪ {b}); have hca := freshParam_not_mem (S ∪ {b})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hca
  let cb := freshParam (S ∪ {ca}); have hcb := freshParam_not_mem (S ∪ {ca})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hcb
  rcases substParam_extAV_one hclosed (c := ca) hab hfa d₁ d₂ with ⟨d₁a, d₂a, hht₁a, hht₂a⟩
  simp only [Finset.mem_union, not_or] at hfb
  rcases exists_substParam_deriv hclosed d₁a.height d₁a le_rfl b cb with ⟨d₁b, hht₁b⟩
  rcases exists_substParam_deriv hclosed d₂a.height d₂a le_rfl b cb with ⟨d₂b, hht₂b⟩
  have hb_ψ₁ : substParamFormula b cb (instBVarFormula x (.param ca) ψ₁) =
      instBVarFormula x (.param ca) ψ₁ := by
    refine substParamFormula_not_mem fun h ↦ ?_
    rcases Finset.mem_union.mp (paramsFormula_instBVarFormula_subset x (.param ca) ψ₁ h) with
      h₁ | h₂
    · exact hfb.1.2 h₁
    · simp [paramsTerm] at h₂; exact hca.2 h₂.symm
  have hca_ne : ca ≠ b := hca.2
  refine ⟨ca, cb, Ne.symm hcb.2, fresh_params_mix_two hca.1, fresh_params_mix_two hcb.1,
    TFODeriv.castAnt (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.1, hb_ψ₁]
      dsimp only [substParamFormula, substParamTerm]
      split_ifs <;> simp_all)
    (TFODeriv.castSuc (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.2,
        substParamFormula_instBVar_fresh hfb.2]) d₁b),
    TFODeriv.castAnt (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.1,
        substParamFormula_instBVar_fresh hfb.2]
      dsimp only [substParamFormula, substParamTerm]
      split_ifs <;> simp_all)
    (TFODeriv.castSuc (by
      simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.2, hb_ψ₁]) d₂b),
    ?_, ?_⟩
  · rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact le_trans hht₁b hht₁a
  · rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact le_trans hht₂b hht₂a

/-! ### Gentzen Mix Elimination and Theorem 3 -/

private theorem isAtomic_imp_pred_or_eq {ψ : TFOFormula P ar} (hatom : IsAtomic ψ) :
    (∃ p args, ψ = .pred p args) ∨ (∃ t₁ t₂, ψ = .eq t₁ t₂) := by
  cases ψ with
  | pred p args => exact Or.inl ⟨p, args, rfl⟩
  | eq t₁ t₂ => exact Or.inr ⟨t₁, t₂, rfl⟩
  | _ => exact False.elim hatom

private def IsLeftPrincipal (φ : TFOFormula P ar) {spec : CalcSpec P ar} :
    {Γ Δ : Multiset (TFOFormula P ar)} → TFODeriv spec ⟨Γ, Δ⟩ → Prop
  | _, _, .negL (φ := ψ) _ => .neg ψ = φ
  | _, _, .andL (φ := ψ₁) (ψ := ψ₂) _ => .and ψ₁ ψ₂ = φ
  | _, _, .orL (φ := ψ₁) (ψ := ψ₂) _ _ => .or ψ₁ ψ₂ = φ
  | _, _, .impL (φ := ψ₁) (ψ := ψ₂) _ _ => .imp ψ₁ ψ₂ = φ
  | _, _, .iffL (φ := ψ₁) (ψ := ψ₂) _ _ => .iff ψ₁ ψ₂ = φ
  | _, _, .allL _ x _ _ _ (φ := ψ) _ => .all x ψ = φ
  | _, _, .exL _ x _ _ (φ := ψ) _ => .ex x ψ = φ
  | _, _, _ => False

private theorem mix_right_reduce {spec : CalcSpec P ar} (hspec : IsSTheoryCutFree spec)
    (hclosed : ParamSubstClosed spec) {φ : TFOFormula P ar}
    {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv spec ⟨Γ, Δ⟩) (d₂ : TFODeriv spec ⟨Γ₂, Δ₂⟩)
    (hφΔ : φ ∈ Δ) (hφΓ₂ : φ ∈ Γ₂)
    (ih_right : ∀ {Γ₃ Δ₃} (d₂' : TFODeriv spec ⟨Γ₃, Δ₃⟩), d₂'.height < d₂.height →
      Proves spec ⟨Γ + eraseAll φ Γ₃, eraseAll φ Δ + Δ₃⟩)
    (hclash : IsLeftPrincipal φ d₂ → Proves spec ⟨Γ + eraseAll φ Γ₂, eraseAll φ Δ + Δ₂⟩) :
    Proves spec ⟨Γ + eraseAll φ Γ₂, eraseAll φ Δ + Δ₂⟩ := by
  classical
  rcases hspec.basic with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  cases d₂ with
  | ax ψ Γ₀ Δ₀ =>
    by_cases hψ : ψ = φ
    · subst hψ; rw [eraseAll_cons_self]
      exact ⟨castMix (weakLMultiset (eraseAll ψ Γ₀) (weakRMultiset Δ₀
        (contract_to_single_right hφΔ d₁))) (h₁ := add_comm _ _)⟩
    · refine ⟨ax_of_mem (Multiset.mem_add.mpr (Or.inr ?_))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))⟩
      rw [eraseAll_cons_of_ne hψ]; exact Multiset.mem_cons_self _ _
  | extraAx hs => rw [hspec.extraAxioms_empty] at hs; exact False.elim hs
  | cut hcut _ _ => rw [hspec.allowCut_false] at hcut; cases hcut
  | weakL ψ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    by_cases hψ : ψ = φ
    · subst hψ; rw [eraseAll_cons_self]; exact ⟨ih⟩
    · rw [eraseAll_cons_of_ne hψ]; exact ⟨castMix (.weakL ψ ih) (h₂ := rfl)⟩
  | weakR ψ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩; exact ⟨castMix (.weakR ψ ih) (h₁ := rfl)⟩
  | contrL ψ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    by_cases hψ : ψ = φ
    · subst hψ; simp only [eraseAll_cons_self] at ih ⊢; exact ⟨ih⟩
    · simp only [eraseAll_cons_of_ne hψ] at ih ⊢
      exact ⟨castMix (.contrL ψ (Γ := Γ + eraseAll φ _) (castMix ih (h₂ := rfl))) (h₂ := rfl)⟩
  | @contrR ψ Γ₂ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨castMix (.contrR ψ (Δ := eraseAll φ Δ + Δ₀) (castMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | ref href t ht d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨.ref href t ht (castMix (mix_cons_ant_tail ih) (h₂ := rfl))⟩
  | av hav x y ht₁ ht₂ halpha d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨.av hav x y ht₁ ht₂ halpha (castMix (mix_cons_ant_tail ih) (h₂ := rfl))⟩
  | witnessParam hwit a x ht hfresh d₂' =>
    rcases fresh_witness_rename hclosed φ Γ Δ _ _ hfresh d₂' with ⟨c, hfresh', _, d₂c, hht⟩
    rcases ih_right d₂c (Nat.lt_succ_of_le hht) with ⟨ih⟩
    exact ⟨.witnessParam hwit c x ht hfresh' (castMix (mix_cons_ant_tail ih) (h₂ := rfl))⟩
  | negR d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨castMix (.negR (castMix (mix_cons_ant_tail ih) (h₂ := rfl))) (h₁ := rfl)⟩
  | @andR χ₁ χ₂ Γ₂ Δ₀ d₂₁ d₂₂ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨castMix (.andR (φ := χ₁) (ψ := χ₂) (Δ := eraseAll φ Δ + Δ₀)
      (castMix ih₁ (h₁ := rfl)) (castMix ih₂ (h₁ := rfl))) (h₁ := rfl)⟩
  | @orR χ₁ χ₂ Γ₂ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨castMix (.orR (φ := χ₁) (ψ := χ₂) (Δ := eraseAll φ Δ + Δ₀)
      (castMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @impR χ₁ χ₂ Γ₂ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨castMix (.impR (φ := χ₁) (ψ := χ₂) (Δ := eraseAll φ Δ + Δ₀)
      (castMix (mix_cons_ant_tail ih))) (h₁ := rfl)⟩
  | @iffR χ₁ χ₂ Γ₂ Δ₀ d₂₁ d₂₂ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨castMix (.iffR (φ := χ₁) (ψ := χ₂) (Δ := eraseAll φ Δ + Δ₀)
      (castMix (mix_cons_ant_tail ih₁)) (castMix (mix_cons_ant_tail ih₂))) (h₁ := rfl)⟩
  | allR hclass x a hfresh d₂' =>
    rcases fresh_quant_rename hclosed φ Γ Δ _ _ hfresh with ⟨c, hfresh', _, hren, _⟩
    rcases hren d₂' with ⟨d₂c, hht⟩
    rcases ih_right d₂c (Nat.lt_succ_of_le hht) with ⟨ih⟩
    exact ⟨castMix (.allR hclass x c hfresh' (castMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @exR hclass x t ht hpure ψ Γ₂ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨castMix (.exR hclass x t ht hpure (φ := ψ) (Δ := eraseAll φ Δ + Δ₀)
      (castMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @twoLL h2ll x t₁ t₂ ht₁ ht₂ ψ hatom Γ₂ Δ₀ d₂₁ d₂₂ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨castMix (.twoLL h2ll x t₁ t₂ ht₁ ht₂ hatom (φ := ψ) (Δ := eraseAll φ Δ + Δ₀)
      (castMix ih₁ (h₁ := rfl)) (castMix ih₂ (h₁ := rfl))) (h₁ := rfl)⟩
  | ext hext x a htφ htψ hfresh d₂₁ d₂₂ =>
    rcases fresh_ext_rename hclosed φ Γ Δ _ _ hfresh d₂₁ d₂₂ with
      ⟨c, hfresh', _, d₂₁c, d₂₂c, h₁, h₂⟩
    rcases ih_right d₂₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
    rcases ih_right d₂₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
    exact ⟨castMix (.ext hext x c htφ htψ hfresh'
      (castMix (mix_cons_ant_tail ih₁)) (castMix (mix_cons_ant_tail ih₂))) (h₁ := rfl)⟩
  | extAV hextav x y a b ht₁ ht₂ hab hfa hfb d₂₁ d₂₂ =>
    rcases fresh_extAV_rename hclosed φ Γ Δ _ _ hab hfa hfb d₂₁ d₂₂ with
      ⟨ca, cb, hcab, hfa', hfb', d₂₁c, d₂₂c, h₁, h₂⟩
    rcases ih_right d₂₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
    rcases ih_right d₂₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
    exact ⟨castMix (.extAV hextav x y ca cb ht₁ ht₂ hcab hfa'.1 hfb'.1
      (castMix (mix_two_cons_ant_tail ih₁)) (castMix (mix_two_cons_ant_tail ih₂))) (h₁ := rfl)⟩
  | @negL χ _ _ d₂' =>
    by_cases hχ : TFOFormula.neg χ = φ
    · exact hclash (by simpa [IsLeftPrincipal] using hχ)
    · rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
      rw [eraseAll_cons_of_ne hχ]
      exact ⟨castMix (.negL (castMix ih (h₁ := rfl))) (h₂ := rfl)⟩
  | @andL χ₁ χ₂ Γ₀ Δ₂ d₂' =>
    by_cases hχ : TFOFormula.and χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipal] using hχ)
    · rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
      rw [eraseAll_cons_of_ne hχ]
      exact ⟨castMix (.andL (φ := χ₁) (ψ := χ₂) (Γ := Γ + eraseAll φ Γ₀)
        (castMix (mix_two_cons_ant_tail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @orL χ₁ χ₂ Γ₀ Δ₂ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.or χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipal] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [eraseAll_cons_of_ne hχ]
      exact ⟨castMix (.orL (φ := χ₁) (ψ := χ₂) (Γ := Γ + eraseAll φ Γ₀)
        (castMix (mix_cons_ant_tail ih₁) (h₂ := rfl))
        (castMix (mix_cons_ant_tail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @impL χ₁ χ₂ _ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.imp χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipal] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [eraseAll_cons_of_ne hχ]
      exact ⟨castMix (.impL (castMix ih₁ (h₁ := rfl))
        (castMix (mix_cons_ant_tail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @iffL χ₁ χ₂ _ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.iff χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipal] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [eraseAll_cons_of_ne hχ]
      exact ⟨castMix (.iffL (castMix ih₁ (h₁ := rfl))
        (castMix (mix_two_cons_ant_tail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @allL hclass x t ht hpure ψ Γ₀ Δ₂ d₂' =>
    by_cases hχ : TFOFormula.all x ψ = φ
    · exact hclash (by simpa [IsLeftPrincipal] using hχ)
    · rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
      rw [eraseAll_cons_of_ne hχ]
      exact ⟨castMix (.allL hclass x t ht hpure (φ := ψ) (Γ := Γ + eraseAll φ Γ₀)
        (castMix (mix_cons_ant_tail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @exL hclass x a ψ _ _ hfresh d₂' =>
    by_cases hχ : TFOFormula.ex x ψ = φ
    · exact hclash (by simpa [IsLeftPrincipal] using hχ)
    · rcases fresh_quant_rename hclosed φ Γ Δ _ _ hfresh with ⟨c, hfresh', _, _, hren⟩
      rcases hren d₂' with ⟨d₂c, hht⟩
      rcases ih_right d₂c (Nat.lt_succ_of_le hht) with ⟨ih⟩
      rw [eraseAll_cons_of_ne hχ]
      exact ⟨castMix (.exL hclass x c hfresh'
        (castMix (mix_cons_ant_tail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | allLF h | allRF h | exLF h | exRF h => simp [hfree₁] at h
  | strict h => simp [hstr] at h
  | refPrime h => simp [hspec.hasRefPrime_false] at h
  | refN h => simp [hrefN] at h
  | twoLLRestricted h => simp [hspec.has2LLRestricted_false] at h
  | oneLL h => simp [hspec.has1LL_false] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hft] at h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hct] at h
  | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h | threeLL h | nfTennantR h
  | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | twoLLDoublePrime h => simp [hnf] at h
  | threeLLPrime h => simp [h3p] at h
  | trRule h => simp [htr] at h
  | eRule h => simp [he] at h
  | threeLLPrimeRestricted h => simp [h3pr] at h

/-- Constructive Gentzen Mix / multicut elimination for `GS` and `GS'`. -/
private theorem mix_elim {spec : CalcSpec P ar} (hspec : IsSTheoryCutFree spec)
    (hclosed : ParamSubstClosed spec) :
    ∀ (deg : ℕ) (φ : TFOFormula P ar), degreeFormula φ ≤ deg →
      ∀ (hgt : ℕ) {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
        (d₁ : TFODeriv spec ⟨Γ, Δ⟩) (d₂ : TFODeriv spec ⟨Γ₂, Δ₂⟩),
        d₁.height + d₂.height ≤ hgt →
        Proves spec ⟨Γ + eraseAll φ Γ₂, eraseAll φ Δ + Δ₂⟩ := by
  classical
  rcases hspec.basic with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  have hpure_spec := hspec.pureQuant_true
  intro deg
  induction deg using Nat.strong_induction_on with
  | ind deg ih_deg =>
    intro φ hdeg hgt
    induction hgt using Nat.strong_induction_on with
    | ind hgt ih_hgt =>
      intro Γ Δ Γ₂ Δ₂ d₁ d₂ hhgt
      by_cases hφΔ : φ ∈ Δ
      · by_cases hφΓ₂ : φ ∈ Γ₂
        · have ihL {Γ' Δ'} (d' : TFODeriv spec ⟨Γ', Δ'⟩) (hd : d'.height < d₁.height) :
              Proves spec ⟨Γ' + eraseAll φ Γ₂, eraseAll φ Δ' + Δ₂⟩ :=
            ih_hgt (d'.height + d₂.height) (by omega) d' d₂ le_rfl
          cases d₁ with
          | ax ψ Γ₀ Δ₀ =>
            by_cases hψ : ψ = φ
            · subst hψ; rw [eraseAll_cons_self]
              exact ⟨castMix (weakLMultiset Γ₀ (weakRMultiset (eraseAll ψ Δ₀)
                (contract_to_single_left hφΓ₂ d₂))) (h₂ := rfl)⟩
            · refine ⟨ax_of_mem
                (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
                (Multiset.mem_add.mpr (Or.inl ?_))⟩
              rw [eraseAll_cons_of_ne hψ]; exact Multiset.mem_cons_self _ _
          | extraAx hs => rw [hspec.extraAxioms_empty] at hs; exact False.elim hs
          | cut hcut _ _ => rw [hspec.allowCut_false] at hcut; cases hcut
          | weakL ψ d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩; exact ⟨castMix (.weakL ψ ih) (h₂ := rfl)⟩
          | weakR ψ d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            by_cases hψ : ψ = φ
            · subst hψ; rw [eraseAll_cons_self]; exact ⟨ih⟩
            · rw [eraseAll_cons_of_ne hψ]; exact ⟨castMix (.weakR ψ ih) (h₁ := rfl)⟩
          | @contrL ψ Γ₀ _ d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨castMix (.contrL ψ (Γ := Γ₀ + eraseAll φ Γ₂) (castMix ih (h₂ := rfl)))
              (h₂ := rfl)⟩
          | contrR ψ d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            by_cases hψ : ψ = φ
            · subst hψ; simp only [eraseAll_cons_self] at ih ⊢; exact ⟨ih⟩
            · simp only [eraseAll_cons_of_ne hψ] at ih ⊢
              exact ⟨castMix (.contrR ψ (Δ := eraseAll φ _ + Δ₂) (castMix ih (h₁ := rfl)))
                (h₁ := rfl)⟩
          | negL d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨castMix (.negL (mix_cons_suc_head ih)) (h₂ := rfl)⟩
          | @andL φ₁ φ₂ Γ₀ _ d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨castMix (.andL (φ := φ₁) (ψ := φ₂) (Γ := Γ₀ + eraseAll φ Γ₂)
              (castMix ih (h₂ := rfl))) (h₂ := rfl)⟩
          | @orL φ₁ φ₂ Γ₀ _ d₁₁ d₁₂ =>
            rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
            exact ⟨castMix (.orL (φ := φ₁) (ψ := φ₂) (Γ := Γ₀ + eraseAll φ Γ₂)
              (castMix ih₁ (h₂ := rfl)) (castMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
          | @impL φ₁ φ₂ Γ₀ _ d₁₁ d₁₂ =>
            rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
            exact ⟨castMix (.impL (φ := φ₁) (ψ := φ₂) (Γ := Γ₀ + eraseAll φ Γ₂)
              (mix_cons_suc_head ih₁) (castMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
          | @iffL φ₁ φ₂ Γ₀ _ d₁₁ d₁₂ =>
            rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
            exact ⟨castMix (.iffL (φ := φ₁) (ψ := φ₂) (Γ := Γ₀ + eraseAll φ Γ₂)
              (mix_two_cons_suc_head ih₁) (castMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
          | @allL hclass x t ht hpure ψ Γ₀ _ d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨castMix (.allL hclass x t ht hpure (φ := ψ) (Γ := Γ₀ + eraseAll φ Γ₂)
              (castMix ih (h₂ := rfl))) (h₂ := rfl)⟩
          | exL hclass x a hfresh d₁' =>
            rcases fresh_quant_rename hclosed φ Γ₂ Δ₂ _ _ hfresh with ⟨c, _, hfresh', _, hren⟩
            rcases hren d₁' with ⟨d₁c, hht⟩
            rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨ih⟩
            exact ⟨castMix (.exL hclass x c hfresh' (castMix ih (h₂ := rfl))) (h₂ := rfl)⟩
          | ref href t ht d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨.ref href t ht (castMix ih (h₂ := rfl))⟩
          | av hav x y ht₁ ht₂ halpha d₁' =>
            rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨.av hav x y ht₁ ht₂ halpha (castMix ih (h₂ := rfl))⟩
          | witnessParam hwit a x ht hfresh d₁' =>
            rcases fresh_witness_rename hclosed φ Γ₂ Δ₂ _ _ hfresh d₁' with
              ⟨c, _, hfresh', d₁c, hht⟩
            rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨ih⟩
            exact ⟨.witnessParam hwit c x ht hfresh' (castMix ih (h₂ := rfl))⟩
          | allLF h | allRF h | exLF h | exRF h => simp [hfree₁] at h
          | strict h => simp [hstr] at h
          | refPrime h => simp [hspec.hasRefPrime_false] at h
          | refN h => simp [hrefN] at h
          | twoLLRestricted h => simp [hspec.has2LLRestricted_false] at h
          | oneLL h => simp [hspec.has1LL_false] at h
          | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
          | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hft] at h
          | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hct] at h
          | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h | threeLL h | nfTennantR h
          | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | twoLLDoublePrime h => simp [hnf] at h
          | threeLLPrime h => simp [h3p] at h
          | trRule h => simp [htr] at h
          | eRule h => simp [he] at h
          | threeLLPrimeRestricted h => simp [h3pr] at h
          | @negR χ Γ₀ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.neg χ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.negR d₁') d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.negR d₁') d₂' le_rfl) ?_
              cases d₂ with
              | @negL χ' Γ₀ Δ₀ d₂' =>
                intro hcl; obtain rfl := TFOFormula.neg.inj hcl
                change degreeFormula χ' + 1 ≤ deg at hdeg
                simp only [eraseAll_cons_self]
                have hhgt' : (d₁'.height + 1) + (d₂'.height + 1) ≤ hgt := hhgt
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                rcases ih_hgt ((TFODeriv.negR d₁').height + d₂'.height)
                  (by change (d₁'.height + 1) + d₂'.height < hgt; omega)
                  (.negR d₁') d₂' le_rfl with ⟨ih₂⟩
                rw [eraseAll_cons_self] at ih₁ ih₂
                rcases ih_deg (degreeFormula χ') (by omega) χ' le_rfl
                  (ih₂.height + ih₁.height) ih₂ ih₁ le_rfl with ⟨dcut⟩
                let G' := Γ + eraseAll (.neg χ') Γ₀
                let D' := eraseAll (.neg χ') Δ₀ + Δ₂
                have dcut' : TFODeriv spec
                    ⟨G' + eraseAll χ' (χ' ::ₘ G'), eraseAll χ' (χ' ::ₘ D') + D'⟩ :=
                  TFODeriv.castAnt
                    (congrArg (fun s ↦ G' + eraseAll χ' s) (Multiset.cons_add _ _ _))
                    (TFODeriv.castSuc
                      (congrArg (fun s ↦ eraseAll χ' s + D') (Multiset.add_cons _ _ _)) dcut)
                have d₁c : TFODeriv spec ⟨G', D' + D'⟩ :=
                  TFODeriv.castAnt (add_zero G')
                    (sContrLMultiset (Γ := 0) G'
                      (TFODeriv.castAnt (add_zero (G' + G')).symm (mix_contract_step χ' dcut')))
                exact ⟨TFODeriv.castSuc (add_zero D')
                  (sContrRMultiset (Δ := 0) D'
                    (TFODeriv.castSuc (add_zero (D' + D')).symm d₁c))⟩
              | _ => intro hcl; simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨castMix (.negR (castMix ih (h₂ := rfl))) (h₁ := rfl)⟩
          | @andR χ₁ χ₂ Γ₀ Δ₀ d₁₁ d₁₂ =>
            by_cases hχ : TFOFormula.and χ₁ χ₂ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.andR d₁₁ d₁₂) d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.andR d₁₁ d₁₂) d₂' le_rfl) ?_
              cases d₂ with
              | @andL χ₁' χ₂' Γ₀ Δ₀ d₂' =>
                intro hcl; obtain ⟨rfl, rfl⟩ := TFOFormula.and.inj hcl
                change max (degreeFormula χ₁') (degreeFormula χ₂') + 1 ≤ deg at hdeg
                simp only [eraseAll_cons_self]
                have hne₁ : χ₁' ≠ .and χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₁' < max _ _ + 1; omega)
                have hne₂ : χ₂' ≠ .and χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₂' < max _ _ + 1; omega)
                have hhgt' : (max d₁₁.height d₁₂.height + 1) + (d₂'.height + 1) ≤ hgt := hhgt
                rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                rcases ih_hgt ((TFODeriv.andR d₁₁ d₁₂).height + d₂'.height)
                  (by change (max d₁₁.height d₁₂.height + 1) + d₂'.height < hgt; omega)
                  (.andR d₁₁ d₁₂) d₂' le_rfl with ⟨ih₃⟩
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₁] at ih₁
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₂] at ih₂
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₁, eraseAll_cons_of_ne hne₂] at ih₃
                rcases ih_deg (degreeFormula χ₁') (by omega) χ₁' le_rfl
                  (ih₁.height + ih₃.height) ih₁ ih₃ le_rfl with ⟨dc₁⟩
                rcases ih_deg (degreeFormula χ₂') (by omega) χ₂' le_rfl
                  (ih₂.height + dc₁.height) ih₂ dc₁ le_rfl with ⟨dc₂⟩
                let G' := Γ + eraseAll (.and χ₁' χ₂') Γ₀
                let D' := eraseAll (.and χ₁' χ₂') Δ₀ + Δ₂
                have hG₃ : eraseAll χ₂'
                    (eraseAll χ₁' (Γ + χ₁' ::ₘ χ₂' ::ₘ eraseAll (.and χ₁' χ₂') Γ₀)) ≤ G' := by
                  rw [Multiset.add_cons, eraseAll_cons_self]
                  change ((Γ + χ₂' ::ₘ eraseAll (.and χ₁' χ₂') Γ₀).filter (· ≠ χ₁')).filter
                    (· ≠ χ₂') ≤ G'
                  rw [Multiset.filter_comm]
                  change eraseAll χ₁' (eraseAll χ₂' (Γ + χ₂' ::ₘ eraseAll (.and χ₁' χ₂') Γ₀)) ≤ G'
                  rw [Multiset.add_cons, eraseAll_cons_self]
                  exact eraseAll_twice_le χ₂' χ₁' G'
                exact ⟨mix_bin_contract G' D'
                  (TFODeriv.castAnt (congrArg (G' + ·) (eraseAll_add _ _ _)) dc₂)
                  (add_le_add le_rfl (add_le_add (eraseAll_le _ _) hG₃))
                  (add_le_add
                    (le_of_eq_of_le (by rw [Multiset.cons_add, eraseAll_cons_self])
                      (eraseAll_le _ _))
                    (add_le_add
                      (le_of_eq_of_le (by rw [Multiset.cons_add, eraseAll_cons_self])
                        (eraseAll_le _ _))
                      le_rfl))⟩
              | _ => intro hcl; simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨castMix (.andR (mix_cons_suc_head ih₁) (mix_cons_suc_head ih₂)) (h₁ := rfl)⟩
          | @orR χ₁ χ₂ Γ₀ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.or χ₁ χ₂ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.orR d₁') d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.orR d₁') d₂' le_rfl) ?_
              cases d₂ with
              | @orL χ₁' χ₂' Γ₀ Δ₀ d₂₁ d₂₂ =>
                intro hcl; obtain ⟨rfl, rfl⟩ := TFOFormula.or.inj hcl
                change max (degreeFormula χ₁') (degreeFormula χ₂') + 1 ≤ deg at hdeg
                simp only [eraseAll_cons_self]
                have hne₁ : χ₁' ≠ .or χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₁' < max _ _ + 1; omega)
                have hne₂ : χ₂' ≠ .or χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₂' < max _ _ + 1; omega)
                have hhgt' : (d₁'.height + 1) + (max d₂₁.height d₂₂.height + 1) ≤ hgt := hhgt
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                rcases ih_hgt ((TFODeriv.orR d₁').height + d₂₁.height)
                  (by change (d₁'.height + 1) + d₂₁.height < hgt; omega)
                  (.orR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                rcases ih_hgt ((TFODeriv.orR d₁').height + d₂₂.height)
                  (by change (d₁'.height + 1) + d₂₂.height < hgt; omega)
                  (.orR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₁, eraseAll_cons_of_ne hne₂] at ih₁
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₁] at ih₂
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₂] at ih₃
                rcases ih_deg (degreeFormula χ₁') (by omega) χ₁' le_rfl
                  (ih₁.height + ih₂.height) ih₁ ih₂ le_rfl with ⟨dc₁⟩
                rcases ih_deg (degreeFormula χ₂') (by omega) χ₂' le_rfl
                  (dc₁.height + ih₃.height) dc₁ ih₃ le_rfl with ⟨dc₂⟩
                let D' := eraseAll (.or χ₁' χ₂') Δ₀ + Δ₂
                have hY : eraseAll χ₂'
                    (eraseAll χ₁' (χ₁' ::ₘ χ₂' ::ₘ eraseAll (.or χ₁' χ₂') Δ₀ + Δ₂) + D') + D' =
                    eraseAll χ₂' (eraseAll χ₁' D') + (eraseAll χ₂' D' + D') := by
                  have h1 : eraseAll χ₁' (χ₁' ::ₘ χ₂' ::ₘ eraseAll (.or χ₁' χ₂') Δ₀ + Δ₂) =
                      eraseAll χ₁' (χ₂' ::ₘ D') := by
                    rw [Multiset.cons_add, eraseAll_cons_self, Multiset.cons_add]
                  have h2 : eraseAll χ₂' (eraseAll χ₁' (χ₂' ::ₘ D')) =
                      eraseAll χ₂' (eraseAll χ₁' D') := by
                    change ((χ₂' ::ₘ D').filter (· ≠ χ₁')).filter (· ≠ χ₂') =
                      (D'.filter (· ≠ χ₁')).filter (· ≠ χ₂')
                    rw [Multiset.filter_comm]
                    change eraseAll χ₁' (eraseAll χ₂' (χ₂' ::ₘ D')) =
                      (D'.filter (· ≠ χ₁')).filter (· ≠ χ₂')
                    rw [eraseAll_cons_self, Multiset.filter_comm]; rfl
                  rw [h1, eraseAll_add, h2, add_assoc]
                exact ⟨mix_bin_contract (Γ + eraseAll (.or χ₁' χ₂') Γ₀) D'
                  (G₂ := eraseAll χ₁' (Γ + χ₁' ::ₘ eraseAll (.or χ₁' χ₂') Γ₀))
                  (G₃ := eraseAll χ₂' (Γ + χ₂' ::ₘ eraseAll (.or χ₁' χ₂') Γ₀))
                  (TFODeriv.castAnt (add_assoc _ _ _) (TFODeriv.castSuc hY dc₂))
                  (add_le_add le_rfl (add_le_add
                    (le_of_eq_of_le (by rw [Multiset.add_cons, eraseAll_cons_self])
                      (eraseAll_le _ _))
                    (le_of_eq_of_le (by rw [Multiset.add_cons, eraseAll_cons_self])
                      (eraseAll_le _ _))))
                  (add_le_add (eraseAll_twice_le χ₁' χ₂' D')
                    (add_le_add (eraseAll_le _ _) le_rfl))⟩
              | _ => intro hcl; simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨castMix (.orR (mix_two_cons_suc_head ih))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @impR χ₁ χ₂ Γ₀ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.imp χ₁ χ₂ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.impR d₁') d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.impR d₁') d₂' le_rfl) ?_
              cases d₂ with
              | @impL χ₁' χ₂' Γ₀ Δ₀ d₂₁ d₂₂ =>
                intro hcl; obtain ⟨rfl, rfl⟩ := TFOFormula.imp.inj hcl
                change max (degreeFormula χ₁') (degreeFormula χ₂') + 1 ≤ deg at hdeg
                simp only [eraseAll_cons_self]
                have hne₁ : χ₁' ≠ .imp χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₁' < max _ _ + 1; omega)
                have hne₂ : χ₂' ≠ .imp χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₂' < max _ _ + 1; omega)
                have hhgt' : (d₁'.height + 1) + (max d₂₁.height d₂₂.height + 1) ≤ hgt := hhgt
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                rcases ih_hgt ((TFODeriv.impR d₁').height + d₂₁.height)
                  (by change (d₁'.height + 1) + d₂₁.height < hgt; omega)
                  (.impR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                rcases ih_hgt ((TFODeriv.impR d₁').height + d₂₂.height)
                  (by change (d₁'.height + 1) + d₂₂.height < hgt; omega)
                  (.impR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₂] at ih₁
                rw [eraseAll_cons_self] at ih₂
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₂] at ih₃
                rcases ih_deg (degreeFormula χ₁') (by omega) χ₁' le_rfl
                  (ih₂.height + ih₁.height) ih₂ ih₁ le_rfl with ⟨dc₁⟩
                rcases ih_deg (degreeFormula χ₂') (by omega) χ₂' le_rfl
                  (dc₁.height + ih₃.height) dc₁ ih₃ le_rfl with ⟨dc₂⟩
                let D' := eraseAll (.imp χ₁' χ₂') Δ₀ + Δ₂
                have hY : eraseAll χ₂'
                    (eraseAll χ₁' (eraseAll (.imp χ₁' χ₂') Δ₀ + χ₁' ::ₘ Δ₂) +
                      (χ₂' ::ₘ eraseAll (.imp χ₁' χ₂') Δ₀ + Δ₂)) + D' =
                    eraseAll χ₂' (eraseAll χ₁' D') + (eraseAll χ₂' D' + D') := by
                  simp only [D', Multiset.add_cons, Multiset.cons_add,
                    eraseAll_cons_self, eraseAll_add]
                  rw [add_assoc]
                exact ⟨mix_bin_contract (Γ + eraseAll (.imp χ₁' χ₂') Γ₀) D'
                  (G₂ := eraseAll χ₁' (χ₁' ::ₘ Γ + eraseAll (.imp χ₁' χ₂') Γ₀))
                  (G₃ := eraseAll χ₂' (Γ + χ₂' ::ₘ eraseAll (.imp χ₁' χ₂') Γ₀))
                  (TFODeriv.castAnt (add_assoc _ _ _) (TFODeriv.castSuc hY dc₂))
                  (add_le_add le_rfl (add_le_add
                    (le_of_eq_of_le (by rw [Multiset.cons_add, eraseAll_cons_self])
                      (eraseAll_le _ _))
                    (le_of_eq_of_le (by rw [Multiset.add_cons, eraseAll_cons_self])
                      (eraseAll_le _ _))))
                  (add_le_add (eraseAll_twice_le χ₁' χ₂' D')
                    (add_le_add (eraseAll_le _ _) le_rfl))⟩
              | _ => intro hcl; simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              have ih' := mix_cons_suc_head (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih)
              exact ⟨castMix (.impR ih') (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @iffR χ₁ χ₂ Γ₀ Δ₀ d₁₁ d₁₂ =>
            by_cases hχ : TFOFormula.iff χ₁ χ₂ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.iffR d₁₁ d₁₂) d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.iffR d₁₁ d₁₂) d₂' le_rfl) ?_
              cases d₂ with
              | @iffL χ₁' χ₂' Γ₀ Δ₀ d₂₁ d₂₂ =>
                intro hcl; obtain ⟨rfl, rfl⟩ := TFOFormula.iff.inj hcl
                change max (degreeFormula χ₁') (degreeFormula χ₂') + 1 ≤ deg at hdeg
                simp only [eraseAll_cons_self]
                have hne₁ : χ₁' ≠ .iff χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₁' < max _ _ + 1; omega)
                have hne₂ : χ₂' ≠ .iff χ₁' χ₂' :=
                  ne_of_degreeFormula_lt (by change degreeFormula χ₂' < max _ _ + 1; omega)
                have hhgt' :
                    (max d₁₁.height d₁₂.height + 1) + (max d₂₁.height d₂₂.height + 1) ≤ hgt := hhgt
                rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                rcases ih_hgt ((TFODeriv.iffR d₁₁ d₁₂).height + d₂₁.height)
                  (by change (max d₁₁.height d₁₂.height + 1) + d₂₁.height < hgt; omega)
                  (.iffR d₁₁ d₁₂) d₂₁ le_rfl with ⟨ih₃⟩
                rcases ih_hgt ((TFODeriv.iffR d₁₁ d₁₂).height + d₂₂.height)
                  (by change (max d₁₁.height d₁₂.height + 1) + d₂₂.height < hgt; omega)
                  (.iffR d₁₁ d₁₂) d₂₂ le_rfl with ⟨ih₄⟩
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₂] at ih₁
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₁] at ih₂
                rw [eraseAll_cons_self] at ih₃
                rw [eraseAll_cons_self, eraseAll_cons_of_ne hne₁, eraseAll_cons_of_ne hne₂] at ih₄
                let G := Γ + eraseAll (.iff χ₁' χ₂') Γ₀; let D := eraseAll (.iff χ₁' χ₂') Δ₀ + Δ₂
                have ih₁' : TFODeriv spec ⟨χ₁' ::ₘ G, χ₂' ::ₘ D⟩ :=
                  castMix ih₁ (by simp only [G, Multiset.cons_add])
                    (by simp only [D, Multiset.cons_add])
                have ih₂' : TFODeriv spec ⟨χ₂' ::ₘ G, χ₁' ::ₘ D⟩ :=
                  castMix ih₂ (by simp only [G, Multiset.cons_add])
                    (by simp only [D, Multiset.cons_add])
                have ih₃' : TFODeriv spec ⟨G, χ₁' ::ₘ χ₂' ::ₘ D⟩ :=
                  castMix ih₃ rfl
                    ((Multiset.add_cons _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)))
                have ih₄' : TFODeriv spec ⟨χ₁' ::ₘ χ₂' ::ₘ G, D⟩ :=
                  castMix ih₄
                    ((Multiset.add_cons _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _))) rfl
                rcases ih_deg (degreeFormula χ₁') (by omega) χ₁' le_rfl
                  (ih₃'.height + ih₁'.height) ih₃' ih₁' le_rfl with ⟨da⟩
                have ha₂ :
                    eraseAll χ₁' (χ₁' ::ₘ χ₂' ::ₘ D) + (χ₂' ::ₘ D) ≤ χ₂' ::ₘ χ₂' ::ₘ (D + D) := by
                  rw [eraseAll_cons_self]
                  exact le_of_le_of_eq (add_le_add (eraseAll_le _ _) le_rfl)
                    ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)))
                rcases exists_add_of_le (eraseAll_self_le_add (M := G) χ₁') with ⟨Ra₁, hRa₁⟩
                rcases exists_add_of_le ha₂ with ⟨Ra₂, hRa₂⟩
                have da' : TFODeriv spec ⟨G + G, χ₂' ::ₘ (D + D)⟩ := by
                  refine .contrR χ₂' ?_; rw [hRa₁, hRa₂]
                  exact castMix (weakLMultiset Ra₁ (weakRMultiset Ra₂
                    (castMix da (by ac_rfl) (by ac_rfl)))) (by ac_rfl) (by ac_rfl)
                rcases ih_deg (degreeFormula χ₁') (by omega) χ₁' le_rfl
                  (ih₂'.height + ih₄'.height) ih₂' ih₄' le_rfl with ⟨db⟩
                have hb₁ :
                    (χ₂' ::ₘ G) + eraseAll χ₁' (χ₁' ::ₘ χ₂' ::ₘ G) ≤ χ₂' ::ₘ χ₂' ::ₘ (G + G) := by
                  rw [eraseAll_cons_self]
                  exact le_of_le_of_eq (add_le_add le_rfl (eraseAll_le _ _))
                    ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)))
                rcases exists_add_of_le hb₁ with ⟨Rb₁, hRb₁⟩
                rcases exists_add_of_le (eraseAll_self_le_add' (M := D) χ₁') with ⟨Rb₂, hRb₂⟩
                have db' : TFODeriv spec ⟨χ₂' ::ₘ (G + G), D + D⟩ := by
                  refine .contrL χ₂' ?_; rw [hRb₁, hRb₂]
                  exact castMix (weakLMultiset Rb₁ (weakRMultiset Rb₂
                    (castMix db (by ac_rfl) (by ac_rfl)))) (by ac_rfl) (by ac_rfl)
                rcases ih_deg (degreeFormula χ₂') (by omega) χ₂' le_rfl
                  (da'.height + db'.height) da' db' le_rfl with ⟨dc⟩
                exact ⟨TFODeriv.castAnt (add_zero _) (TFODeriv.castSuc (add_zero _)
                  (sContrLMultiset G (sContrRMultiset D (sContrLMultiset (G + G)
                    (sContrRMultiset (D + D)
                      (castMix (mix_contract_step χ₂' dc) (by ac_rfl) (by ac_rfl)))))))⟩
              | _ => intro hcl; simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              have ih₁' := mix_cons_suc_head (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₁)
              have ih₂' := mix_cons_suc_head (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₂)
              exact ⟨castMix (.iffR ih₁' ih₂') (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @allR hclass x a ψ Γ₀ Δ₀ hfresh d₁' =>
            by_cases hχ : TFOFormula.all x ψ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.allR hclass x a hfresh d₁') d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.allR hclass x a hfresh d₁') d₂' le_rfl) ?_
              cases d₂ with
              | @allL _ x' t ht hpure ψ' Γ₀ Δ₀ d₂' =>
                intro hcl; obtain ⟨rfl, rfl⟩ := TFOFormula.all.inj hcl
                change degreeFormula ψ' + 1 ≤ deg at hdeg; rw [eraseAll_cons_self]
                have ht_param : IsParamTerm t := hpure hpure_spec
                cases t with
                | bvar _ | tfo _ _ => exact False.elim ht_param
                | param b =>
                  have hfresh_orig := hfresh
                  simp only [Finset.mem_union, not_or] at hfresh
                  rcases exists_substParam_deriv hclosed d₁'.height d₁' le_rfl a b with ⟨d₁b, hht⟩
                  have h1_eq : substParamMultiset a b Γ = Γ :=
                    substParamMultiset_not_mem hfresh.1.1
                  have h2_eq : substParamMultiset a b (instBVarFormula x' (.param a) ψ' ::ₘ Δ₀) =
                      instBVarFormula x' (.param b) ψ' ::ₘ Δ₀ := by
                    rw [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.2,
                      substParamFormula_instBVar_fresh hfresh.2]
                  let d₁b' : TFODeriv spec ⟨Γ, instBVarFormula x' (.param b) ψ' ::ₘ Δ₀⟩ :=
                    TFODeriv.castAnt h1_eq (TFODeriv.castSuc h2_eq d₁b)
                  have hht' : d₁b'.height ≤ d₁'.height := by
                    dsimp only [d₁b']
                    rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht
                  have hne : instBVarFormula x' (.param b) ψ' ≠ .all x' ψ' :=
                    ne_of_degreeFormula_lt
                      (by rw [degreeFormula_instBVar_param]; change _ < _ + 1; omega)
                  have hhgt' : (d₁'.height + 1) + (d₂'.height + 1) ≤ hgt := hhgt
                  rcases ihL d₁b' (Nat.lt_succ_of_le hht') with ⟨ih₁⟩
                  rcases ih_hgt ((TFODeriv.allR hclass x' a hfresh_orig d₁').height + d₂'.height)
                    (by change (d₁'.height + 1) + d₂'.height < hgt; omega)
                    (.allR hclass x' a hfresh_orig d₁') d₂' le_rfl with ⟨ih₂⟩
                  rw [eraseAll_cons_self, eraseAll_cons_of_ne hne] at ih₁ ih₂
                  let instφ := instBVarFormula x' (.param b) ψ'
                  have hdeg_inst : degreeFormula instφ < deg := by
                    dsimp only [instφ]; rw [degreeFormula_instBVar_param]; omega
                  rcases ih_deg (degreeFormula instφ) hdeg_inst
                    instφ le_rfl (ih₁.height + ih₂.height) ih₁ ih₂ le_rfl with ⟨dcut⟩
                  rw [eraseAll_add, eraseAll_cons_self, eraseAll_add, eraseAll_cons_self] at dcut
                  rw [eraseAll_cons_self]
                  exact ⟨mix_bin_contract
                    (Γ + eraseAll (.all x' ψ') Γ₀) (eraseAll (.all x' ψ') Δ₀ + Δ₂)
                    (TFODeriv.castSuc (add_assoc _ _ _) dcut)
                    (add_le_add le_rfl (add_le_add
                      (le_trans (eraseAll_le _ _) (Multiset.le_add_right _ _))
                      (le_trans (eraseAll_le _ _) (Multiset.le_add_left _ _))))
                    (add_le_add
                      (le_trans (eraseAll_le _ _) (Multiset.le_add_right _ _))
                      (add_le_add (le_trans (eraseAll_le _ _) (Multiset.le_add_left _ _)) le_rfl))⟩
              | _ => intro hcl; simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases fresh_quant_rename hclosed φ Γ₂ Δ₂ _ _ hfresh with ⟨c, _, hfresh', hren, _⟩
              rcases hren d₁' with ⟨d₁c, hht⟩
              rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨ih⟩
              exact ⟨castMix (.allR hclass x c hfresh' (mix_cons_suc_head ih))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @exR hclass x t ht hpure ψ Γ₀ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.ex x ψ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.exR hclass x t ht hpure d₁') d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.exR hclass x t ht hpure d₁') d₂' le_rfl) ?_
              cases d₂ with
              | @exL _ x' a ψ' Γ₀ Δ₀ hfresh d₂' =>
                intro hcl; obtain ⟨rfl, rfl⟩ := TFOFormula.ex.inj hcl
                change degreeFormula ψ' + 1 ≤ deg at hdeg; rw [eraseAll_cons_self]
                have ht_param : IsParamTerm t := hpure hpure_spec
                cases t with
                | bvar _ | tfo _ _ => exact False.elim ht_param
                | param b =>
                  simp only [Finset.mem_union, not_or] at hfresh
                  rcases exists_substParam_deriv hclosed d₂'.height d₂' le_rfl a b with ⟨d₂b, hht⟩
                  have h1_eq : substParamMultiset a b (instBVarFormula x' (.param a) ψ' ::ₘ Γ₀) =
                      instBVarFormula x' (.param b) ψ' ::ₘ Γ₀ := by
                    rw [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1,
                      substParamFormula_instBVar_fresh hfresh.2]
                  have h2_eq : substParamMultiset a b Δ₂ = Δ₂ :=
                    substParamMultiset_not_mem hfresh.1.2
                  let d₂b' : TFODeriv spec ⟨instBVarFormula x' (.param b) ψ' ::ₘ Γ₀, Δ₂⟩ :=
                    TFODeriv.castAnt h1_eq (TFODeriv.castSuc h2_eq d₂b)
                  have hht' : d₂b'.height ≤ d₂'.height := by
                    dsimp only [d₂b']
                    rw [TFODeriv.height_castAnt, TFODeriv.height_castSuc]; exact hht
                  have hne : instBVarFormula x' (.param b) ψ' ≠ .ex x' ψ' :=
                    ne_of_degreeFormula_lt (by
                      rw [degreeFormula_instBVar_param]
                      change degreeFormula ψ' < degreeFormula ψ' + 1; omega)
                  have hhgt' : (d₁'.height + 1) + (d₂'.height + 1) ≤ hgt := hhgt
                  have hhgt_sub :
                      (TFODeriv.exR hclass x' (.param b) ht hpure d₁').height + d₂b'.height <
                        hgt := by
                    change (d₁'.height + 1) + d₂b'.height < hgt; omega
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                  rcases ih_hgt _ hhgt_sub (.exR hclass x' (.param b) ht hpure d₁')
                    d₂b' le_rfl with ⟨ih₂⟩
                  rw [eraseAll_cons_self, eraseAll_cons_of_ne hne] at ih₁ ih₂
                  let instφ := instBVarFormula x' (.param b) ψ'
                  have hdeg_inst : degreeFormula instφ < deg := by
                    dsimp only [instφ]; rw [degreeFormula_instBVar_param]; omega
                  rcases ih_deg (degreeFormula instφ) hdeg_inst
                    instφ le_rfl (ih₁.height + ih₂.height) ih₁ ih₂ le_rfl with ⟨dcut⟩
                  rw [eraseAll_add, eraseAll_cons_self, eraseAll_add, eraseAll_cons_self] at dcut
                  rw [eraseAll_cons_self]
                  exact ⟨mix_bin_contract
                    (Γ + eraseAll (.ex x' ψ') Γ₀) (eraseAll (.ex x' ψ') Δ₀ + Δ₂)
                    (TFODeriv.castSuc (add_assoc _ _ _) dcut)
                    (add_le_add le_rfl (add_le_add
                      (le_trans (eraseAll_le _ _) (Multiset.le_add_right _ _))
                      (le_trans (eraseAll_le _ _) (Multiset.le_add_left _ _))))
                    (add_le_add
                      (le_trans (eraseAll_le _ _) (Multiset.le_add_right _ _))
                      (add_le_add (le_trans (eraseAll_le _ _) (Multiset.le_add_left _ _)) le_rfl))⟩
              | _ => intro hcl; simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨castMix (.exR hclass x t ht hpure (mix_cons_suc_head ih))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @twoLL h2ll x t₁ t₂ ht₁ ht₂ ψ hatom Γ₀ Δ₀ d₁₁ d₁₂ =>
            by_cases hχ : instBVarFormula x t₂ ψ = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed
                (.twoLL h2ll x t₁ t₂ ht₁ ht₂ hatom d₁₁ d₁₂) d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega)
                  (.twoLL h2ll x t₁ t₂ ht₁ ht₂ hatom d₁₁ d₁₂) d₂' le_rfl) ?_
              intro hcl
              rcases isAtomic_imp_pred_or_eq hatom with ⟨p, args, rfl⟩ | ⟨s₁, s₂, rfl⟩ <;>
                cases d₂ <;> simp [IsLeftPrincipal, instBVarFormula] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨castMix (.twoLL h2ll x t₁ t₂ ht₁ ht₂ hatom
                (mix_cons_suc_head ih₁) (mix_cons_suc_head ih₂))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @ext hext x a ψ₁ ψ₂ htφ htψ Γ₀ Δ₀ hfresh d₁₁ d₁₂ =>
            by_cases hχ : TFOFormula.eq (.tfo x ψ₁) (.tfo x ψ₂) = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed (.ext hext x a htφ htψ hfresh d₁₁ d₁₂) d₂
                hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega)
                  (.ext hext x a htφ htψ hfresh d₁₁ d₁₂) d₂' le_rfl) ?_
              intro hcl; cases d₂ <;> simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases fresh_ext_rename hclosed φ Γ₂ Δ₂ _ _ hfresh d₁₁ d₁₂ with
                ⟨c, _, hfresh', d₁₁c, d₁₂c, h₁, h₂⟩
              rcases ihL d₁₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
              rcases ihL d₁₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
              exact ⟨castMix (.ext hext x c htφ htψ hfresh'
                (mix_cons_suc_head (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₁))
                (mix_cons_suc_head (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₂)))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @extAV hextav x y a b ψ₁ ψ₂ ht₁ ht₂ Γ₀ Δ₀ hab hfa hfb d₁₁ d₁₂ =>
            by_cases hχ : TFOFormula.eq (.tfo x ψ₁) (.tfo y ψ₂) = φ
            · subst hχ
              refine mix_right_reduce hspec hclosed
                (.extAV hextav x y a b ht₁ ht₂ hab hfa hfb d₁₁ d₁₂) d₂ hφΔ hφΓ₂
                (fun d₂' hd₂' ↦ ih_hgt _ (by omega)
                  (.extAV hextav x y a b ht₁ ht₂ hab hfa hfb d₁₁ d₁₂) d₂' le_rfl) ?_
              intro hcl; cases d₂ <;> simp [IsLeftPrincipal] at hcl
            · rw [eraseAll_cons_of_ne hχ]
              rcases fresh_extAV_rename hclosed φ Γ₂ Δ₂ _ _ hab hfa hfb d₁₁ d₁₂ with
                ⟨ca, cb, hcab, hfa', hfb', d₁₁c, d₁₂c, h₁, h₂⟩
              rcases ihL d₁₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
              rcases ihL d₁₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
              exact ⟨castMix (.extAV hextav x y ca cb ht₁ ht₂ hcab hfa'.2 hfb'.2
                (mix_cons_suc_head (TFODeriv.castAnt
                  ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.cons_add _ _ _))) ih₁))
                (mix_cons_suc_head (TFODeriv.castAnt
                  ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.cons_add _ _ _))) ih₂)))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
        · rw [eraseAll_of_notMem hφΓ₂]
          exact ⟨weakRMultiset (eraseAll φ Δ) (weakLMultiset Γ d₂)⟩
      · rw [eraseAll_of_notMem hφΔ]
        exact ⟨TFODeriv.castAnt (add_comm _ _) (TFODeriv.castSuc (add_comm _ _)
          (weakRMultiset Δ₂ (weakLMultiset (eraseAll φ Γ₂) d₁)))⟩

private theorem cutElim_of_isSTheorySpec {spec : CalcSpec P ar}
    (hspec : IsSTheoryCutFree spec.withoutCut) (hclosed : ParamSubstClosed spec.withoutCut)
    (hext : spec.hasExt = true → spec.withoutCut.hasExt = true := id)
    (hav : spec.hasAV = true → spec.withoutCut.hasAV = true := id)
    (hextAV : spec.hasExtAV = true → spec.withoutCut.hasExtAV = true := id)
    (hwit : spec.hasWitnessParam = true → spec.withoutCut.hasWitnessParam = true := id)
    {s : Sequent P ar} (h : Proves spec s) : CutFreeProves spec s := by
  classical
  have hbase : IsBasicSTheorySpec spec := hspec.basic
  rcases hbase with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  rcases h with ⟨d⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs =>
    change _ ∈ spec.withoutCut.extraAxioms at hs
    rw [hspec.extraAxioms_empty] at hs; exact False.elim hs
  | @cut _ φ Γ Δ Γ' Δ' _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    rcases mix_elim hspec hclosed (degreeFormula φ) φ le_rfl _ d₁' d₂' le_rfl with ⟨dmix⟩
    rw [eraseAll_cons_self, eraseAll_cons_self] at dmix
    have hΓ := exists_add_of_le (eraseAll_le φ Γ')
    have hΔ := exists_add_of_le (eraseAll_le φ Δ)
    rw [Classical.choose_spec hΓ, Classical.choose_spec hΔ]
    exact ⟨castMix (weakLMultiset (Classical.choose hΓ)
      (weakRMultiset (Classical.choose hΔ) dmix)) (by ac_rfl) (by ac_rfl)⟩
  | weakL φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.weakL φ d'⟩
  | weakR φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.weakR φ d'⟩
  | contrL φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.contrL φ d'⟩
  | contrR φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.contrR φ d'⟩
  | negL _ ih | negR _ ih | andL _ ih | orR _ ih | impR _ ih =>
    rcases ih with ⟨d'⟩
    (first | exact ⟨.negL d'⟩ | exact ⟨.negR d'⟩ | exact ⟨.andL d'⟩ |
      exact ⟨.orR d'⟩ | exact ⟨.impR d'⟩)
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ | impL _ _ ih₁ ih₂
  | iffL _ _ ih₁ ih₂ | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    (first | exact ⟨.andR d₁' d₂'⟩ | exact ⟨.orL d₁' d₂'⟩ | exact ⟨.impL d₁' d₂'⟩ |
      exact ⟨.iffL d₁' d₂'⟩ | exact ⟨.iffR d₁' d₂'⟩)
  | allL h x t ht hp _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨TFODeriv.allL (spec := spec.withoutCut) h x t ht hp d'⟩
  | allR h x a hf _ ih | exL h x a hf _ ih =>
    rcases ih with ⟨d'⟩
    (first | exact ⟨TFODeriv.allR (spec := spec.withoutCut) h x a hf d'⟩ |
      exact ⟨TFODeriv.exL (spec := spec.withoutCut) h x a hf d'⟩)
  | exR h x t ht hp _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨TFODeriv.exR (spec := spec.withoutCut) h x t ht hp d'⟩
  | ref h t ht _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨TFODeriv.ref (spec := spec.withoutCut) h t ht d'⟩
  | refPrime h b _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨TFODeriv.refPrime (spec := spec.withoutCut) h b d'⟩
  | twoLL h x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    exact ⟨TFODeriv.twoLL (spec := spec.withoutCut) h x t₁ t₂ ht₁ ht₂ ha d₁' d₂'⟩
  | twoLLRestricted h _ _ _ _ _ _ _ _ =>
    have h' : spec.has2LLRestricted = false := hspec.has2LLRestricted_false
    simp [h'] at h
  | oneLL h x t₁ t₂ ht₁ ht₂ hc _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨TFODeriv.oneLL (spec := spec.withoutCut) h x t₁ t₂ ht₁ ht₂ hc d'⟩
  | ext h x a htφ htψ hf _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    exact ⟨TFODeriv.ext (spec := spec.withoutCut) (hext h) x a htφ htψ hf d₁' d₂'⟩
  | av h x y ht₁ ht₂ ha _ ih =>
    rcases ih with ⟨d'⟩
    exact ⟨TFODeriv.av (spec := spec.withoutCut) (hav h) x y ht₁ ht₂ ha d'⟩
  | extAV h x y a b ht₁ ht₂ hab hfa hfb _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    exact ⟨TFODeriv.extAV (spec := spec.withoutCut) (hextAV h) x y a b ht₁ ht₂ hab hfa hfb
      d₁' d₂'⟩
  | witnessParam h a x ht hf _ ih =>
    rcases ih with ⟨d'⟩
    exact ⟨TFODeriv.witnessParam (spec := spec.withoutCut) (hwit h) a x ht hf d'⟩
  | allLF h | allRF h | exLF h | exRF h => simp [hfree₁] at h
  | strict h => simp [hstr] at h
  | refN h => simp [hrefN] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hft] at h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hct] at h
  | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h | threeLL h | nfTennantR h
  | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | twoLLDoublePrime h => simp [hnf] at h
  | threeLLPrime h => simp [h3p] at h
  | trRule h => simp [htr] at h
  | eRule h => simp [he] at h
  | threeLLPrimeRestricted h => simp [h3pr] at h

/-- **Theorem 3** (part 1): constructive cut-elimination theorem for `GS`. -/
theorem theorem_3_gs (s : Sequent P ar) :
    Proves (GS (P := P) (ar := ar)) s ↔ CutFreeProves (GS (P := P) (ar := ar)) s := by
  refine ⟨cutElim_of_isSTheorySpec gs_withoutCut_isSTheoryCutFree gs_cutFree_paramSubstClosed, ?_⟩
  refine lift_sTheory_deriv (spec₁ := (GS (P := P) (ar := ar)).withoutCut)
    (spec₂ := GS (P := P) (ar := ar))
    (hcut := fun h ↦ by cases h) (hext := ?_) (hav := ?_) (hwit := ?_)
  · intro _ x a φ ψ htφ htψ Γ Δ hf d₁ d₂
    rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩; exact ⟨.ext rfl x a htφ htψ hf d₁ d₂⟩
  · intro _ x y φ₁ φ₂ ht₁ ht₂ ha Γ Δ d
    rcases d with ⟨d⟩; exact ⟨.av rfl x y ht₁ ht₂ ha d⟩
  · intro _ a x φ ht Γ Δ hf d
    rcases d with ⟨d⟩; exact ⟨.witnessParam rfl a x ht hf d⟩

/-- **Theorem 3** (part 2): constructive cut-elimination theorem for `GS'`. -/
theorem theorem_3_gs' (s : Sequent P ar) :
    Proves (GS' (P := P) (ar := ar)) s ↔ CutFreeProves (GS' (P := P) (ar := ar)) s := by
  refine ⟨cutElim_of_isSTheorySpec gs'_withoutCut_isSTheoryCutFree gs'_cutFree_paramSubstClosed, ?_⟩
  refine lift_sTheory_deriv (spec₁ := (GS' (P := P) (ar := ar)).withoutCut)
    (spec₂ := GS' (P := P) (ar := ar))
    (hcut := fun h ↦ by cases h) (hextAV := ?_) (hwit := ?_)
  · intro _ x y a b φ ψ ht₁ ht₂ Γ Δ hab hfa hfb d₁ d₂
    rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
    exact ⟨.extAV rfl x y a b ht₁ ht₂ hab hfa hfb d₁ d₂⟩
  · intro _ a x φ ht Γ Δ hf d
    rcases d with ⟨d⟩; exact ⟨.witnessParam rfl a x ht hf d⟩

end SCutElim
end Papers.arxiv_2412_01414
