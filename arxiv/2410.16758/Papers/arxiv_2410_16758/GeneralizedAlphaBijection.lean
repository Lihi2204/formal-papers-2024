module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avichai Cohen, Shaul Zemel, "Polynomial
   expressions for the dimensions of the representations of symmetric groups and restricted
   standard Young tableaux", arXiv:2410.16758, https://arxiv.org/abs/2410.16758, DOI:
   https://doi.org/10.1016/j.ejc.2025.104242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16758.AlphaBijection
public import Papers.arxiv_2410_16758.CoefficientCounting

/-!
# Generalized `α`-Shift Bijections and Staircase Table (`arXiv:2410.16758`, Section 4)

Completes Section 4 and the second main theorem of the Introduction of Avichai Cohen and Shaul
Zemel (`arXiv:2410.16758`, `main.tex`), under standard Lean axioms.

## Main declarations
* `altBinomCoeff_eq_restrictedStandardCount_of_add_le`,
  `altBinomCoeff_eq_restrictedStandardCount_sub`,
  `intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount_sub`: all-$\alpha$ and
  $\alpha = |\mu| - h$ coefficient and Specht dimension formulas.
* `decreaseAlpha`, `increaseAlpha`, `cellOf_decreaseAlpha_of_notMem`,
  `cellOf_increaseAlpha_of_notMem`, `increaseAlpha_decreaseAlpha`, `decreaseAlpha_increaseAlpha`,
  `decreaseAlpha_extend`, `increaseAlpha_extend`, `restrict_decreaseAlpha`,
  `restrict_increaseAlpha`: generalized $\alpha$-shift maps, 4-branch formulas, inverse laws, and
  corner-branching commutation.
* `alphaShiftEquiv`, `restrictedCornerFiberEquiv_alphaShiftEquiv`,
  `restrictedCornerFiberEquiv_symm_alphaShiftEquiv`, `alphaShiftOfPartitionEquiv`,
  `alphaShiftOfPartition_summary`: bundled equivalences and naturality squares.
* `cellOf_increaseAlpha_two`, `threeTwoOneAlphaTable`, `increaseAlpha_threeTwoOneAlphaTable`,
  `decreaseAlpha_threeTwoOneAlphaTable`, `restrictedSYT_threeTwoOneDiagram_two_eq_image`,
  `restrictedSYT_threeTwoOneDiagram_two_zero_eq`: $h = 2$ rule and $8 \times 5$ `(3, 2, 1)` table.

## Source correspondence
Source: `main.tex` (lines 107, 112–115, 375, 493–516):
* Lines 107, 375, 493: `altBinomCoeff_eq_restrictedStandardCount_of_add_le`,
  `altBinomCoeff_eq_restrictedStandardCount_sub`,
  `intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount_sub`.
* Introduction `thmnn` 2 (lines 112–115) and `\label{genmaps}` (lines 495–505): `decreaseAlpha`,
  `increaseAlpha`, `alphaShiftEquiv`, `restrictedCornerFiberEquiv_alphaShiftEquiv`,
  `alphaShiftOfPartitionEquiv`, `alphaShiftOfPartition_summary`.
* Staircase `(3, 2, 1) ⊢ 6`, $h = 2$ table (lines 510–516): `threeTwoOneAlphaTable`,
  `increaseAlpha_threeTwoOneAlphaTable`, `decreaseAlpha_threeTwoOneAlphaTable`,
  `restrictedSYT_threeTwoOneDiagram_two_zero_eq`, `restrictedSYT_threeTwoOneDiagram_two_eq_image`.
-/

public section
namespace Papers.arxiv_2410_16758
open YoungDiagram TauCeti
open scoped BigOperators Nat

/-! ### All-`α` Binomial Coefficient Identities and `α = |μ| - h` Specialization -/
section AllAlphaCoefficients
/-- For `h + α ≤ μ.card`, `altBinomCoeff μ h = (restrictedStandardCount μ h α : ℚ)`. -/
theorem altBinomCoeff_eq_restrictedStandardCount_of_add_le (μ : YoungDiagram) {h α : ℕ}
    (hle : h + α ≤ μ.card) : altBinomCoeff μ h = (restrictedStandardCount μ h α : ℚ) := by
  rw [altBinomCoeff_eq_restrictedStandardCount, restrictedStandardCount_eq_zero_right hle]
/-- Integral form for `h + α ≤ μ.card`. -/
theorem altBinomCoeffInt_eq_restrictedStandardCount_of_add_le (μ : YoungDiagram) {h α : ℕ}
    (hle : h + α ≤ μ.card) : altBinomCoeffInt μ h = (restrictedStandardCount μ h α : ℤ) := by
  rw [altBinomCoeffInt_eq_restrictedStandardCount, restrictedStandardCount_eq_zero_right hle]
/-- Partition-indexed form over `ℚ` for `ν : k.Partition` and `h + α ≤ k`. -/
theorem altBinomCoeff_ofPartition_eq_restrictedStandardCount_of_add_le {k : ℕ} (ν : k.Partition)
    {h α : ℕ} (hle : h + α ≤ k) :
    altBinomCoeff (ofPartition ν) h = (restrictedStandardCount (ofPartition ν) h α : ℚ) :=
  altBinomCoeff_eq_restrictedStandardCount_of_add_le (ofPartition ν)
    (by simpa only [card_ofPartition] using hle)
/-- Partition-indexed form over `ℤ` for `ν : k.Partition` and `h + α ≤ k`. -/
theorem altBinomCoeffInt_ofPartition_eq_restrictedStandardCount_of_add_le {k : ℕ}
    (ν : k.Partition) {h α : ℕ} (hle : h + α ≤ k) :
    altBinomCoeffInt (ofPartition ν) h = (restrictedStandardCount (ofPartition ν) h α : ℤ) :=
  altBinomCoeffInt_eq_restrictedStandardCount_of_add_le (ofPartition ν)
    (by simpa only [card_ofPartition] using hle)
/-- Top-end specialization `α = μ.card - h` over `ℚ` for `h ≤ μ.card`. -/
theorem altBinomCoeff_eq_restrictedStandardCount_sub (μ : YoungDiagram) {h : ℕ}
    (hh : h ≤ μ.card) : altBinomCoeff μ h = (restrictedStandardCount μ h (μ.card - h) : ℚ) :=
  altBinomCoeff_eq_restrictedStandardCount_of_add_le μ (by omega)
/-- Top-end specialization `α = μ.card - h` over `ℤ` for `h ≤ μ.card`. -/
theorem altBinomCoeffInt_eq_restrictedStandardCount_sub (μ : YoungDiagram) {h : ℕ}
    (hh : h ≤ μ.card) : altBinomCoeffInt μ h = (restrictedStandardCount μ h (μ.card - h) : ℤ) :=
  altBinomCoeffInt_eq_restrictedStandardCount_of_add_le μ (by omega)
/-- Complex Specht module dimension formula for `(n - μ.card, μ) ⊢ n` (`n ≥ μ.card + μ.rowLen 0`)
in terms of the top-end counts `restrictedStandardCount μ h (μ.card - h)`. -/
theorem intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount_sub
    (μ : YoungDiagram) {n : ℕ} (hn : μ.card + μ.rowLen 0 ≤ n) :
    (Module.finrank ℂ (spechtModuleℂ
      ((μ.consRow (n - μ.card) (by omega)).toPartition (card_consRow_sub_card hn))) : ℤ) =
      ∑ h ∈ Finset.range (μ.colLen 0 + 1),
        (-1 : ℤ) ^ h * (restrictedStandardCount μ h (μ.card - h) : ℤ) *
          (n.choose (μ.card - h) : ℤ) := by
  rw [intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount μ hn]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hle := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)).trans (colLen_zero_le_card μ)
  rw [restrictedStandardCount_eq_zero_right (h := h) (α := μ.card - h) (by omega)]
end AllAlphaCoefficients

/-! ### Inductive Lifting of `decreaseAlpha` and `increaseAlpha` via Corner Branching -/
section GeneralizedAlphaMaps
variable {μ : YoungDiagram} {h α : ℕ} {T : StandardYoungTableau μ}

private theorem youngTableau_eq_of_symm_eq {t₁ t₂ : YoungTableau μ}
    (h : ∀ m : Fin μ.card, (t₁.symm m : ℕ × ℕ) = (t₂.symm m : ℕ × ℕ)) : t₁ = t₂ := by
  have hsymm : t₁.symm = t₂.symm := Equiv.ext fun m ↦ Subtype.ext (h m)
  rw [← Equiv.symm_symm t₁, hsymm, Equiv.symm_symm]
private theorem standardYoungTableau_eq_of_toTableau_eq {T₁ T₂ : StandardYoungTableau μ}
    (h : T₁.toTableau = T₂.toTableau) : T₁ = T₂ := by
  ext c; rw [← StandardYoungTableau.toTableau_apply, h, StandardYoungTableau.toTableau_apply]
private theorem standardYoungTableau_eq_of_cellOf_eq {T₁ T₂ : StandardYoungTableau μ}
    (h : ∀ m : Fin μ.card, cellOf T₁ m = cellOf T₂ m) : T₁ = T₂ :=
  standardYoungTableau_eq_of_toTableau_eq <| youngTableau_eq_of_symm_eq fun m ↦ by
    rw [← cellOf_def, ← cellOf_def, h m]

/-- Extending at corner `c` preserves `restrictedSYT` when `h + α ≤ (μ.erase c).card`. -/
theorem mem_restrictedSYT_extend_iff {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (U : StandardYoungTableau (μ.erase c)) (hle : h + α ≤ (μ.erase c).card) :
    StandardYoungTableau.extend hc U ∈ restrictedSYT μ h α ↔
      U ∈ restrictedSYT (μ.erase c) h α := by
  rw [mem_restrictedSYT, mem_restrictedSYT, isRowIncreasing_extend_iff hc U hle]

private theorem decreaseAlphaParam_extend {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (hα : 0 < α) {U : StandardYoungTableau (μ.erase c)} (hU : U ∈ restrictedSYT (μ.erase c) h α)
    (hnot : U ∉ restrictedSYT (μ.erase c) h (α - 1))
    (hU' : StandardYoungTableau.extend hc U ∈ restrictedSYT μ h α)
    (hnot' : StandardYoungTableau.extend hc U ∉ restrictedSYT μ h (α - 1)) :
    decreaseAlphaParam hα hU' hnot' = decreaseAlphaParam hα hU hnot := by
  have herase := add_le_of_mem_restrictedSYT hU
  have hq1 := one_le_decreaseAlphaParam hα hU hnot; have hqh := decreaseAlphaParam_le hα hU hnot
  refine (decreaseAlphaParam_eq_iff hα hU' hnot' hq1 hqh).mpr ⟨?_, fun i hi hlt ↦ ?_⟩
  · rw [rowIndex_extend_of_lt hc U (by dsimp; omega),
      rowIndex_extend_of_lt hc U (by dsimp; omega)]
    exact rowIndex_decreaseAlphaParam_le hα hU hnot
  · rw [rowIndex_extend_of_lt hc U (by dsimp; omega),
      rowIndex_extend_of_lt hc U (by dsimp; omega)]
    exact rowIndex_lt_of_decreaseAlphaParam_lt hα hU hnot hlt hi

private theorem increaseAlphaParam_extend {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (herase : h + α ≤ (μ.erase c).card) (hα : 0 < α) {U : StandardYoungTableau (μ.erase c)}
    (hU : U ∈ restrictedSYT (μ.erase c) h (α - 1)) (hnot : U ∉ restrictedSYT (μ.erase c) h α)
    (hle : h + α ≤ μ.card) (hU' : StandardYoungTableau.extend hc U ∈ restrictedSYT μ h (α - 1))
    (hnot' : StandardYoungTableau.extend hc U ∉ restrictedSYT μ h α) :
    increaseAlphaParam hle hα hU' hnot' = increaseAlphaParam herase hα hU hnot := by
  have hh := two_le_of_mem_restrictedSYT_pred_of_notMem herase hα hU hnot
  have hp := increaseAlphaParam_lt herase hα hU hnot
  refine (increaseAlphaParam_eq_iff hle hα hU' hnot' hp).mpr ⟨?_, fun i hi ↦ ?_⟩
  · rw [rowIndex_extend_of_lt hc U (by dsimp; omega),
      rowIndex_extend_of_lt hc U (by dsimp; omega)]
    exact rowIndex_last_le_increaseAlphaParam herase hα hU hnot
  · rw [rowIndex_extend_of_lt hc U (by dsimp; omega),
      rowIndex_extend_of_lt hc U (by dsimp; omega)]
    exact rowIndex_lt_last_of_lt_increaseAlphaParam herase hα hU hnot hi

private theorem toTableau_extend_eq_decreaseAlphaTableau {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (hα : 0 < α) {U V : StandardYoungTableau (μ.erase c)}
    (hU : U ∈ restrictedSYT (μ.erase c) h α) (hV : V.toTableau = decreaseAlphaTableau hα U hU)
    (hU' : StandardYoungTableau.extend hc U ∈ restrictedSYT μ h α) :
    (StandardYoungTableau.extend hc V).toTableau =
      decreaseAlphaTableau hα (StandardYoungTableau.extend hc U) hU' := by
  have herase := add_le_of_mem_restrictedSYT hU; have hcard := hc.card_erase
  refine youngTableau_eq_of_symm_eq fun m ↦ ?_; rw [← cellOf_def]
  rcases eq_or_lt_of_le (show m.val ≤ (μ.erase c).card by have := m.isLt; omega) with hmax | hlt
  · rw [cellOf_extend_of_succ_eq hc V (by omega),
      symm_decreaseAlphaTableau_of_ge hα hU' (by omega), cellOf_extend_of_succ_eq hc U (by omega)]
  · rw [cellOf_extend_of_lt hc V hlt, cellOf_def, hV]
    by_cases hmem : U ∈ restrictedSYT (μ.erase c) h (α - 1)
    · have hmem' := (mem_restrictedSYT_extend_iff hc U (by omega)).mpr hmem
      rw [decreaseAlphaTableau_of_mem hα hU hmem, decreaseAlphaTableau_of_mem hα hU' hmem',
        ← cellOf_def, ← cellOf_def, cellOf_extend_of_lt hc U hlt]
    · have hnot' := mt (mem_restrictedSYT_extend_iff hc U (by omega)).mp hmem
      have hq := decreaseAlphaParam_extend hc hα hU hmem hU' hnot'
      have hq1 := one_le_decreaseAlphaParam hα hU hmem
      have hqh := decreaseAlphaParam_le hα hU hmem
      rw [symm_decreaseAlphaTableau_piecewise hα hU hmem ⟨m.val, hlt⟩,
        symm_decreaseAlphaTableau_piecewise hα hU' hnot' m]; simp only [hq]
      split_ifs <;> first
        | exact (cellOf_extend_of_lt hc U hlt).symm
        | exact (cellOf_extend_of_lt hc U (m := ⟨_, _⟩) (by dsimp; omega)).symm

private theorem toTableau_extend_eq_increaseAlphaTableau {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (herase : h + α ≤ (μ.erase c).card) (hα : 0 < α)
    {U V : StandardYoungTableau (μ.erase c)} (hU : U ∈ restrictedSYT (μ.erase c) h (α - 1))
    (hV : V.toTableau = increaseAlphaTableau herase hα U hU) (hle : h + α ≤ μ.card)
    (hU' : StandardYoungTableau.extend hc U ∈ restrictedSYT μ h (α - 1)) :
    (StandardYoungTableau.extend hc V).toTableau =
      increaseAlphaTableau hle hα (StandardYoungTableau.extend hc U) hU' := by
  have hcard := hc.card_erase
  refine youngTableau_eq_of_symm_eq fun m ↦ ?_; rw [← cellOf_def]
  rcases eq_or_lt_of_le (show m.val ≤ (μ.erase c).card by have := m.isLt; omega) with hmax | hlt
  · rw [cellOf_extend_of_succ_eq hc V (by omega),
      symm_increaseAlphaTableau_of_ge hle hα hU' (by omega),
      cellOf_extend_of_succ_eq hc U (by omega)]
  · rw [cellOf_extend_of_lt hc V hlt, cellOf_def, hV]
    by_cases hmem : U ∈ restrictedSYT (μ.erase c) h α
    · have hmem' := (mem_restrictedSYT_extend_iff hc U herase).mpr hmem
      rw [increaseAlphaTableau_of_mem herase hα hU hmem,
        increaseAlphaTableau_of_mem hle hα hU' hmem', ← cellOf_def, ← cellOf_def,
        cellOf_extend_of_lt hc U hlt]
    · have hnot' := mt (mem_restrictedSYT_extend_iff hc U herase).mp hmem
      have hh := two_le_of_mem_restrictedSYT_pred_of_notMem herase hα hU hmem
      have hp := increaseAlphaParam_extend hc herase hα hU hmem hle hU' hnot'
      have hp_lt := increaseAlphaParam_lt herase hα hU hmem
      rw [symm_increaseAlphaTableau_piecewise herase hα hU hmem ⟨m.val, hlt⟩,
        symm_increaseAlphaTableau_piecewise hle hα hU' hnot' m]; simp only [hp]
      split_ifs <;> first
        | exact (cellOf_extend_of_lt hc U hlt).symm
        | exact (cellOf_extend_of_lt hc U (m := ⟨_, _⟩) (by dsimp; omega)).symm

private theorem decreaseAlphaTableau_congr (hα : 0 < α) {T₁ T₂ : StandardYoungTableau μ}
    (hT₁ : T₁ ∈ restrictedSYT μ h α) (hT₂ : T₂ ∈ restrictedSYT μ h α) (h : T₁ = T₂) :
    decreaseAlphaTableau hα T₁ hT₁ = decreaseAlphaTableau hα T₂ hT₂ := by cases h; rfl
private theorem increaseAlphaTableau_congr (hle : h + α ≤ μ.card) (hα : 0 < α)
    {T₁ T₂ : StandardYoungTableau μ} (hT₁ : T₁ ∈ restrictedSYT μ h (α - 1))
    (hT₂ : T₂ ∈ restrictedSYT μ h (α - 1)) (h : T₁ = T₂) :
    increaseAlphaTableau hle hα T₁ hT₁ = increaseAlphaTableau hle hα T₂ hT₂ := by cases h; rfl

private theorem restrictedSYT_ind {β : ℕ} (hβα : β ≤ α)
    (P : ∀ ⦃ν : YoungDiagram⦄, h + α ≤ ν.card →
      ∀ {S : StandardYoungTableau ν}, S ∈ restrictedSYT ν h β → Prop)
    (hbase : ∀ ⦃ν : YoungDiagram⦄ (hcard : ν.card = h + α) {S : StandardYoungTableau ν}
      (hS : S ∈ restrictedSYT ν h β), P hcard.ge hS)
    (hstep : ∀ ⦃ν : YoungDiagram⦄ {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner ν c)
      (hlt : h + α < ν.card) (herase : h + α ≤ (ν.erase c).card) {S : StandardYoungTableau ν}
      (hS : S ∈ restrictedSYT ν h β) (hmax : (S ⟨c, hc.mem⟩).val + 1 = ν.card)
      (hU : StandardYoungTableau.restrict hc S hmax ∈ restrictedSYT (ν.erase c) h β),
      P herase hU → P hlt.le hS)
    {μ₀ : YoungDiagram} (hle : h + α ≤ μ₀.card) {T₀ : StandardYoungTableau μ₀}
    (hT : T₀ ∈ restrictedSYT μ₀ h β) : P hle hT := by
  obtain ⟨d, hd⟩ : ∃ d, μ₀.card = h + α + d := ⟨μ₀.card - (h + α), by omega⟩
  induction d generalizing μ₀ with
  | zero => exact hbase (by omega) hT
  | succ d ih =>
    have hμ : 0 < μ₀.card := by omega
    have hc := T₀.isCorner_maxCell hμ; have hmax := T₀.apply_maxCell hμ
    have herase : h + α ≤ (μ₀.erase (T₀.maxCell hμ)).card := by have := hc.card_erase; omega
    have hU : StandardYoungTableau.restrict hc T₀ hmax ∈
        restrictedSYT (μ₀.erase (T₀.maxCell hμ)) h β :=
      mem_restrictedSYT.mpr
        ((isRowIncreasing_restrict_iff hc T₀ hmax (by omega)).mpr (mem_restrictedSYT.mp hT))
    exact hstep hc (by omega) herase hT hmax hU (ih herase hU (by have := hc.card_erase; omega))

private theorem exists_standardYoungTableau_decreaseAlphaTableau (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h α) : ∃ S : StandardYoungTableau μ,
      S.toTableau = decreaseAlphaTableau hα T hT ∧ S ∈ restrictedSYT μ h (α - 1) := by
  refine restrictedSYT_ind le_rfl
    (fun ⦃ν⦄ _ {S} hS ↦ ∃ V : StandardYoungTableau ν,
      V.toTableau = decreaseAlphaTableau hα S hS ∧ V ∈ restrictedSYT ν h (α - 1))
    (fun ⦃ν⦄ hcard {S} hS ↦ ?_) (fun ⦃ν c⦄ hc _ herase {S} hS hmax hU ⟨V, hVt, hVm⟩ ↦ ?_)
    (add_le_of_mem_restrictedSYT hT) hT
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hm : S ∈ restrictedSYT ν 0 (α - 1) :=
        restrictedSYT_zero (μ := ν) (α := α - 1) (by omega) ▸ Finset.mem_univ S
      exact ⟨S, (decreaseAlphaTableau_of_mem hα hS hm).symm, hm⟩
    · exact ⟨decreaseAlphaBase hh hα hcard hS, toTableau_decreaseAlphaBase hh hα hcard hS,
        decreaseAlphaBase_mem_restrictedSYT hh hα hcard hS⟩
  · have hU' := (mem_restrictedSYT_extend_iff hc _ herase).mpr hU
    exact ⟨StandardYoungTableau.extend hc V,
      (toTableau_extend_eq_decreaseAlphaTableau hc hα hU hVt hU').trans
        (decreaseAlphaTableau_congr hα hU' hS (StandardYoungTableau.extend_restrict hc S hmax)),
      (mem_restrictedSYT_extend_iff hc V (by omega)).mpr hVm⟩

private theorem exists_standardYoungTableau_increaseAlphaTableau (hle : h + α ≤ μ.card)
    (hα : 0 < α) (hT : T ∈ restrictedSYT μ h (α - 1)) : ∃ S : StandardYoungTableau μ,
      S.toTableau = increaseAlphaTableau hle hα T hT ∧ S ∈ restrictedSYT μ h α := by
  refine restrictedSYT_ind (Nat.sub_le α 1)
    (fun ⦃ν⦄ hle' {S} hS ↦ ∃ V : StandardYoungTableau ν,
      V.toTableau = increaseAlphaTableau hle' hα S hS ∧ V ∈ restrictedSYT ν h α)
    (fun ⦃ν⦄ hcard {S} hS ↦ ?_) (fun ⦃ν c⦄ hc hlt herase {S} hS hmax hU ⟨V, hVt, hVm⟩ ↦ ?_)
    hle hT
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hm : S ∈ restrictedSYT ν 0 α :=
        restrictedSYT_zero (μ := ν) (α := α) (by omega) ▸ Finset.mem_univ S
      exact ⟨S, (increaseAlphaTableau_of_mem hcard.ge hα hS hm).symm, hm⟩
    · exact ⟨increaseAlphaBase hh hα hcard hS, toTableau_increaseAlphaBase hh hα hcard hS,
        increaseAlphaBase_mem_restrictedSYT hh hα hcard hS⟩
  · have hU' := (mem_restrictedSYT_extend_iff hc _ (by omega)).mpr hU
    exact ⟨StandardYoungTableau.extend hc V,
      (toTableau_extend_eq_increaseAlphaTableau hc herase hα hU hVt hlt.le hU').trans
        (increaseAlphaTableau_congr hlt.le hα hU' hS
          (StandardYoungTableau.extend_restrict hc S hmax)),
      (mem_restrictedSYT_extend_iff hc V herase).mpr hVm⟩

/-- Pairwise row-or-column strictness of `decreaseAlphaTableau` for `h + α ≤ μ.card`, `0 < α`. -/
theorem decreaseAlphaTableau_standard_of_add_le (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (x y : Fin μ.card) (hxy : x < y) :
    YoungTableau.rowIndex (decreaseAlphaTableau hα T hT) x <
        YoungTableau.rowIndex (decreaseAlphaTableau hα T hT) y ∨
      YoungTableau.colIndex (decreaseAlphaTableau hα T hT) x <
        YoungTableau.colIndex (decreaseAlphaTableau hα T hT) y := by
  obtain ⟨S, hS, _⟩ := exists_standardYoungTableau_decreaseAlphaTableau hα hT
  exact (exists_standardYoungTableau_toTableau_eq_iff_rowIndex_lt_or_colIndex_lt _).mp
    ⟨S, hS⟩ x y hxy
/-- Pairwise row-or-column strictness of `increaseAlphaTableau` for `h + α ≤ μ.card`, `0 < α`. -/
theorem increaseAlphaTableau_standard_of_add_le (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (x y : Fin μ.card) (hxy : x < y) :
    YoungTableau.rowIndex (increaseAlphaTableau hle hα T hT) x <
        YoungTableau.rowIndex (increaseAlphaTableau hle hα T hT) y ∨
      YoungTableau.colIndex (increaseAlphaTableau hle hα T hT) x <
        YoungTableau.colIndex (increaseAlphaTableau hle hα T hT) y := by
  obtain ⟨S, hS, _⟩ := exists_standardYoungTableau_increaseAlphaTableau hle hα hT
  exact (exists_standardYoungTableau_toTableau_eq_iff_rowIndex_lt_or_colIndex_lt _).mp
    ⟨S, hS⟩ x y hxy

/-- **Generalized $\alpha$-decreasing map $\varphi_{\mu, h, \alpha}$ ($h + \alpha \le |\mu|$,
$\alpha > 0$).** -/
def decreaseAlpha (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α) : StandardYoungTableau μ :=
  ofTableau (decreaseAlphaTableau hα T hT) (decreaseAlphaTableau_standard_of_add_le hα hT)
/-- Definitional formula for `decreaseAlpha`. -/
theorem decreaseAlpha_def (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α) :
    decreaseAlpha hα hT =
      ofTableau (decreaseAlphaTableau hα T hT) (decreaseAlphaTableau_standard_of_add_le hα hT) :=
  (rfl)
/-- Underlying `YoungTableau` of `decreaseAlpha`. -/
@[scoped simp] theorem toTableau_decreaseAlpha (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α) :
    (decreaseAlpha hα hT).toTableau = decreaseAlphaTableau hα T hT := by
  rw [decreaseAlpha_def, ofTableau_toTableau]
/-- Row index of `decreaseAlpha`. -/
@[simp, grind =] theorem rowIndex_decreaseAlpha (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (m : Fin μ.card) : rowIndex (decreaseAlpha hα hT) m =
      YoungTableau.rowIndex (decreaseAlphaTableau hα T hT) m := by
  rw [decreaseAlpha_def, rowIndex_ofTableau]
/-- Column index of `decreaseAlpha`. -/
@[simp, grind =] theorem colIndex_decreaseAlpha (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (m : Fin μ.card) : colIndex (decreaseAlpha hα hT) m =
      YoungTableau.colIndex (decreaseAlphaTableau hα T hT) m := by
  rw [decreaseAlpha_def, colIndex_ofTableau]
/-- Cell lookup of `decreaseAlpha`. -/
@[simp, grind =] theorem cellOf_decreaseAlpha (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (m : Fin μ.card) :
    cellOf (decreaseAlpha hα hT) m = ((decreaseAlphaTableau hα T hT).symm m : ℕ × ℕ) := by
  rw [decreaseAlpha_def, cellOf_ofTableau]
/-- **$\varphi_{\mu, h, \alpha}$ maps $\mathrm{SYT}_{h, \alpha}(\mu)$ into
$\mathrm{SYT}_{h, \alpha - 1}(\mu)$ for all $h + \alpha \le |\mu|$ and $\alpha > 0$.** -/
theorem decreaseAlpha_mem_restrictedSYT (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α) :
    decreaseAlpha hα hT ∈ restrictedSYT μ h (α - 1) := by
  obtain ⟨S, hS_tab, hS_mem⟩ := exists_standardYoungTableau_decreaseAlphaTableau hα hT
  rwa [standardYoungTableau_eq_of_toTableau_eq
    ((toTableau_decreaseAlpha hα hT).trans hS_tab.symm)]

/-- **Generalized $\alpha$-increasing map $\phi_{\mu, h, \alpha}$ ($h + \alpha \le |\mu|$,
$\alpha > 0$).** -/
def increaseAlpha (hle : h + α ≤ μ.card) (hα : 0 < α) (hT : T ∈ restrictedSYT μ h (α - 1)) :
    StandardYoungTableau μ :=
  ofTableau (increaseAlphaTableau hle hα T hT) (increaseAlphaTableau_standard_of_add_le hle hα hT)
/-- Definitional formula for `increaseAlpha`. -/
theorem increaseAlpha_def (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) :
    increaseAlpha hle hα hT = ofTableau (increaseAlphaTableau hle hα T hT)
      (increaseAlphaTableau_standard_of_add_le hle hα hT) := (rfl)
/-- Underlying `YoungTableau` of `increaseAlpha`. -/
@[scoped simp] theorem toTableau_increaseAlpha (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) :
    (increaseAlpha hle hα hT).toTableau = increaseAlphaTableau hle hα T hT := by
  rw [increaseAlpha_def, ofTableau_toTableau]
/-- Row index of `increaseAlpha`. -/
@[simp, grind =] theorem rowIndex_increaseAlpha (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    rowIndex (increaseAlpha hle hα hT) m =
      YoungTableau.rowIndex (increaseAlphaTableau hle hα T hT) m := by
  rw [increaseAlpha_def, rowIndex_ofTableau]
/-- Column index of `increaseAlpha`. -/
@[simp, grind =] theorem colIndex_increaseAlpha (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    colIndex (increaseAlpha hle hα hT) m =
      YoungTableau.colIndex (increaseAlphaTableau hle hα T hT) m := by
  rw [increaseAlpha_def, colIndex_ofTableau]
/-- Cell lookup of `increaseAlpha`. -/
@[simp, grind =] theorem cellOf_increaseAlpha (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    cellOf (increaseAlpha hle hα hT) m = ((increaseAlphaTableau hle hα T hT).symm m : ℕ × ℕ) := by
  rw [increaseAlpha_def, cellOf_ofTableau]
/-- **$\phi_{\mu, h, \alpha}$ maps $\mathrm{SYT}_{h, \alpha - 1}(\mu)$ into
$\mathrm{SYT}_{h, \alpha}(\mu)$ for all $h + \alpha \le |\mu|$ and $\alpha > 0$.** -/
theorem increaseAlpha_mem_restrictedSYT (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) : increaseAlpha hle hα hT ∈ restrictedSYT μ h α := by
  obtain ⟨S, hS_tab, hS_mem⟩ := exists_standardYoungTableau_increaseAlphaTableau hle hα hT
  rwa [standardYoungTableau_eq_of_toTableau_eq
    ((toTableau_increaseAlpha hle hα hT).trans hS_tab.symm)]

/-- Explicit 4-branch cell formula for `decreaseAlpha` outside `restrictedSYT μ h (α - 1)`. -/
theorem cellOf_decreaseAlpha_of_notMem (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    cellOf (decreaseAlpha hα hT) m =
      if hm : m.val < α - 1 ∨ h + α ≤ m.val then cellOf T m
      else if m.val = α + decreaseAlphaParam hα hT hnot - 2 then
        cellOf T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩
      else if hm_last : m.val = h + α - 1 then
        cellOf T ⟨α + decreaseAlphaParam hα hT hnot - 1, by
          have := add_le_of_mem_restrictedSYT hT; have := one_le_decreaseAlphaParam hα hT hnot
          have := decreaseAlphaParam_le hα hT hnot; omega⟩
      else cellOf T ⟨m.val + 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ := by
  rw [cellOf_decreaseAlpha, symm_decreaseAlphaTableau_piecewise hα hT hnot]
/-- Explicit 4-branch cell formula for `increaseAlpha` outside `restrictedSYT μ h α`. -/
theorem cellOf_increaseAlpha_of_notMem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) (m : Fin μ.card) :
    cellOf (increaseAlpha hle hα hT) m =
      if m.val < α - 1 ∨ h + α ≤ m.val then cellOf T m
      else if m.val = α - 1 then
        cellOf T ⟨α - 1 + increaseAlphaParam hle hα hT hnot,
          by have := increaseAlphaParam_lt hle hα hT hnot; omega⟩
      else if m.val = α + increaseAlphaParam hle hα hT hnot then cellOf T ⟨h + α - 1, by omega⟩
      else cellOf T ⟨m.val - 1, by have := m.isLt; omega⟩ := by
  rw [cellOf_increaseAlpha, symm_increaseAlphaTableau_piecewise hle hα hT hnot]

/-- At `μ.card = h + α` (`0 < h`), `decreaseAlpha` agrees with `decreaseAlphaBase`. -/
theorem decreaseAlpha_eq_decreaseAlphaBase (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) : decreaseAlpha hα hT = decreaseAlphaBase hh hα hcard hT :=
  standardYoungTableau_eq_of_toTableau_eq <|
    (toTableau_decreaseAlpha hα hT).trans (toTableau_decreaseAlphaBase hh hα hcard hT).symm
/-- At `μ.card = h + α` (`0 < h`), `increaseAlpha` agrees with `increaseAlphaBase`. -/
theorem increaseAlpha_eq_increaseAlphaBase (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) :
    increaseAlpha hcard.ge hα hT = increaseAlphaBase hh hα hcard hT :=
  standardYoungTableau_eq_of_toTableau_eq <|
    (toTableau_increaseAlpha hcard.ge hα hT).trans
      (toTableau_increaseAlphaBase hh hα hcard hT).symm
/-- `decreaseAlpha` is the identity on `restrictedSYT μ h α ∩ restrictedSYT μ h (α - 1)`. -/
theorem decreaseAlpha_of_mem (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hmem : T ∈ restrictedSYT μ h (α - 1)) : decreaseAlpha hα hT = T :=
  standardYoungTableau_eq_of_toTableau_eq <|
    (toTableau_decreaseAlpha hα hT).trans (decreaseAlphaTableau_of_mem hα hT hmem)
/-- `increaseAlpha` is the identity on `restrictedSYT μ h (α - 1) ∩ restrictedSYT μ h α`. -/
theorem increaseAlpha_of_mem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hmem : T ∈ restrictedSYT μ h α) :
    increaseAlpha hle hα hT = T :=
  standardYoungTableau_eq_of_toTableau_eq <|
    (toTableau_increaseAlpha hle hα hT).trans (increaseAlphaTableau_of_mem hle hα hT hmem)

/-- **Corner-addition commutation for `decreaseAlpha`.** -/
theorem decreaseAlpha_extend {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c) (hα : 0 < α)
    {U : StandardYoungTableau (μ.erase c)} (hU : U ∈ restrictedSYT (μ.erase c) h α)
    (hU' : StandardYoungTableau.extend hc U ∈ restrictedSYT μ h α :=
      (mem_restrictedSYT_extend_iff hc U (add_le_of_mem_restrictedSYT hU)).mpr hU) :
    decreaseAlpha hα hU' = StandardYoungTableau.extend hc (decreaseAlpha hα hU) :=
  standardYoungTableau_eq_of_toTableau_eq <|
    (toTableau_decreaseAlpha hα hU').trans
      (toTableau_extend_eq_decreaseAlphaTableau hc hα hU (toTableau_decreaseAlpha hα hU) hU').symm
/-- **Corner-addition commutation for `increaseAlpha`.** -/
theorem increaseAlpha_extend {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (herase : h + α ≤ (μ.erase c).card) (hα : 0 < α)
    {U : StandardYoungTableau (μ.erase c)} (hU : U ∈ restrictedSYT (μ.erase c) h (α - 1))
    (hle : h + α ≤ μ.card := by have := hc.card_erase; omega)
    (hU' : StandardYoungTableau.extend hc U ∈ restrictedSYT μ h (α - 1) :=
      (mem_restrictedSYT_extend_iff hc U (by omega)).mpr hU) :
    increaseAlpha hle hα hU' = StandardYoungTableau.extend hc (increaseAlpha herase hα hU) :=
  standardYoungTableau_eq_of_toTableau_eq <|
    (toTableau_increaseAlpha hle hα hU').trans
      (toTableau_extend_eq_increaseAlphaTableau hc herase hα hU
        (toTableau_increaseAlpha herase hα hU) hle hU').symm

private theorem decreaseAlpha_congr (hα : 0 < α) {T₁ T₂ : StandardYoungTableau μ}
    (hT₁ : T₁ ∈ restrictedSYT μ h α) (hT₂ : T₂ ∈ restrictedSYT μ h α) (h : T₁ = T₂) :
    decreaseAlpha hα hT₁ = decreaseAlpha hα hT₂ := by cases h; rfl
private theorem increaseAlpha_congr (hle : h + α ≤ μ.card) (hα : 0 < α)
    {T₁ T₂ : StandardYoungTableau μ} (hT₁ : T₁ ∈ restrictedSYT μ h (α - 1))
    (hT₂ : T₂ ∈ restrictedSYT μ h (α - 1)) (h : T₁ = T₂) :
    increaseAlpha hle hα hT₁ = increaseAlpha hle hα hT₂ := by cases h; rfl
private theorem restrict_congr {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    {S₁ S₂ : StandardYoungTableau μ} (h₁ : (S₁ ⟨c, hc.mem⟩).val + 1 = μ.card)
    (h₂ : (S₂ ⟨c, hc.mem⟩).val + 1 = μ.card) (h : S₁ = S₂) :
    StandardYoungTableau.restrict hc S₁ h₁ = StandardYoungTableau.restrict hc S₂ h₂ := by
  cases h; rfl
private theorem decreaseAlpha_eq_extend_restrict {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (hlt : h + α < μ.card) (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hmax : (T ⟨c, hc.mem⟩).val + 1 = μ.card) :
    decreaseAlpha hα hT = StandardYoungTableau.extend hc (decreaseAlpha hα (mem_restrictedSYT.mpr
      ((isRowIncreasing_restrict_iff hc T hmax hlt).mpr (mem_restrictedSYT.mp hT)))) :=
  (decreaseAlpha_congr hα hT _ (StandardYoungTableau.extend_restrict hc T hmax).symm).trans
    (decreaseAlpha_extend hc hα _)
private theorem increaseAlpha_eq_extend_restrict {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (hlt : h + α < μ.card) (hα : 0 < α) (hT : T ∈ restrictedSYT μ h (α - 1))
    (hmax : (T ⟨c, hc.mem⟩).val + 1 = μ.card) :
    increaseAlpha hlt.le hα hT = StandardYoungTableau.extend hc
      (increaseAlpha (by have := hc.card_erase; omega) hα (mem_restrictedSYT.mpr
        ((isRowIncreasing_restrict_iff hc T hmax (by omega)).mpr (mem_restrictedSYT.mp hT)))) :=
  (increaseAlpha_congr hlt.le hα hT _
    (StandardYoungTableau.extend_restrict hc T hmax).symm).trans
    (increaseAlpha_extend hc (by have := hc.card_erase; omega) hα _ hlt.le)
/-- When `h + α < μ.card`, `decreaseAlpha` preserves any corner carrying `μ.card - 1`. -/
theorem apply_corner_decreaseAlpha {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (hlt : h + α < μ.card) (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hmax : (T ⟨c, hc.mem⟩).val + 1 = μ.card) :
    (decreaseAlpha hα hT ⟨c, hc.mem⟩).val + 1 = μ.card :=
  (decreaseAlpha_eq_extend_restrict hc hlt hα hT hmax).symm ▸
    StandardYoungTableau.extend_apply_self hc _
/-- When `h + α < μ.card`, `increaseAlpha` preserves any corner carrying `μ.card - 1`. -/
theorem apply_corner_increaseAlpha {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (hlt : h + α < μ.card) (hα : 0 < α) (hT : T ∈ restrictedSYT μ h (α - 1))
    (hmax : (T ⟨c, hc.mem⟩).val + 1 = μ.card) :
    (increaseAlpha hlt.le hα hT ⟨c, hc.mem⟩).val + 1 = μ.card :=
  (increaseAlpha_eq_extend_restrict hc hlt hα hT hmax).symm ▸
    StandardYoungTableau.extend_apply_self hc _
/-- When `h + α < μ.card`, `decreaseAlpha` preserves `maxCell`. -/
theorem maxCell_decreaseAlpha (hlt : h + α < μ.card) (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α) :
    (decreaseAlpha hα hT).maxCell (Nat.zero_lt_of_lt hlt) = T.maxCell (Nat.zero_lt_of_lt hlt) :=
  ((decreaseAlpha hα hT).maxCell_eq_iff _ (T.maxCell_mem _)).mpr
    (apply_corner_decreaseAlpha (T.isCorner_maxCell _) hlt hα hT (T.apply_maxCell _))
/-- When `h + α < μ.card`, `increaseAlpha` preserves `maxCell`. -/
theorem maxCell_increaseAlpha (hlt : h + α < μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) :
    (increaseAlpha hlt.le hα hT).maxCell (Nat.zero_lt_of_lt hlt) =
      T.maxCell (Nat.zero_lt_of_lt hlt) :=
  ((increaseAlpha hlt.le hα hT).maxCell_eq_iff _ (T.maxCell_mem _)).mpr
    (apply_corner_increaseAlpha (T.isCorner_maxCell _) hlt hα hT (T.apply_maxCell _))

/-- **Corner-removal commutation for `decreaseAlpha`.** -/
theorem restrict_decreaseAlpha {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c) (hlt : h + α < μ.card)
    (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α) (hmax : (T ⟨c, hc.mem⟩).val + 1 = μ.card)
    (hmax' : (decreaseAlpha hα hT ⟨c, hc.mem⟩).val + 1 = μ.card :=
      apply_corner_decreaseAlpha hc hlt hα hT hmax) :
    StandardYoungTableau.restrict hc (decreaseAlpha hα hT) hmax' =
      decreaseAlpha hα (mem_restrictedSYT.mpr
        ((isRowIncreasing_restrict_iff hc T hmax hlt).mpr (mem_restrictedSYT.mp hT))) :=
  (restrict_congr hc hmax' (StandardYoungTableau.extend_apply_self hc _)
    (decreaseAlpha_eq_extend_restrict hc hlt hα hT hmax)).trans
    (StandardYoungTableau.restrict_extend hc _)
/-- **Corner-removal commutation for `increaseAlpha`.** -/
theorem restrict_increaseAlpha {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c) (hlt : h + α < μ.card)
    (hα : 0 < α) (hT : T ∈ restrictedSYT μ h (α - 1)) (hmax : (T ⟨c, hc.mem⟩).val + 1 = μ.card)
    (hmax' : (increaseAlpha hlt.le hα hT ⟨c, hc.mem⟩).val + 1 = μ.card :=
      apply_corner_increaseAlpha hc hlt hα hT hmax) :
    StandardYoungTableau.restrict hc (increaseAlpha hlt.le hα hT) hmax' =
      increaseAlpha (by have := hc.card_erase; omega) hα (mem_restrictedSYT.mpr
        ((isRowIncreasing_restrict_iff hc T hmax (by omega)).mpr (mem_restrictedSYT.mp hT))) :=
  (restrict_congr hc hmax' (StandardYoungTableau.extend_apply_self hc _)
    (increaseAlpha_eq_extend_restrict hc hlt hα hT hmax)).trans
    (StandardYoungTableau.restrict_extend hc _)

/-- **Left inverse law $\phi_{\mu, h, \alpha}(\varphi_{\mu, h, \alpha}(T)) = T$.** -/
@[simp, grind =] theorem increaseAlpha_decreaseAlpha (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h α) :
    increaseAlpha hle hα (decreaseAlpha_mem_restrictedSYT hα hT) = T := by
  refine restrictedSYT_ind le_rfl
    (fun ⦃ν⦄ hle' {S} hS ↦ increaseAlpha hle' hα (decreaseAlpha_mem_restrictedSYT hα hS) = S)
    (fun ⦃ν⦄ hcard {S} hS ↦ ?_) (fun ⦃ν c⦄ hc hlt herase {S} hS hmax hU ih ↦ ?_) hle hT
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hm : S ∈ restrictedSYT ν 0 (α - 1) :=
        restrictedSYT_zero (μ := ν) (α := α - 1) (by omega) ▸ Finset.mem_univ S
      have hdec := decreaseAlpha_of_mem hα hS hm
      exact (increaseAlpha_of_mem hcard.ge hα _ (hdec.symm ▸ hS)).trans hdec
    · exact (increaseAlpha_congr hcard.ge hα _
        (decreaseAlphaBase_mem_restrictedSYT hh hα hcard hS)
        (decreaseAlpha_eq_decreaseAlphaBase hh hα hcard hS)).trans
        ((increaseAlpha_eq_increaseAlphaBase hh hα hcard _).trans
          (increaseAlphaBase_decreaseAlphaBase hh hα hcard hS))
  · have hV' := (mem_restrictedSYT_extend_iff hc _ (by omega)).mpr
      (decreaseAlpha_mem_restrictedSYT hα hU)
    rw [increaseAlpha_congr hlt.le hα _ hV' (decreaseAlpha_eq_extend_restrict hc hlt hα hS hmax),
      increaseAlpha_extend hc herase hα (decreaseAlpha_mem_restrictedSYT hα hU) hlt.le hV', ih,
      StandardYoungTableau.extend_restrict hc S hmax]

/-- **Right inverse law $\varphi_{\mu, h, \alpha}(\phi_{\mu, h, \alpha}(T)) = T$.** -/
@[simp, grind =] theorem decreaseAlpha_increaseAlpha (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) :
    decreaseAlpha hα (increaseAlpha_mem_restrictedSYT hle hα hT) = T := by
  refine restrictedSYT_ind (Nat.sub_le α 1)
    (fun ⦃ν⦄ hle' {S} hS ↦ decreaseAlpha hα (increaseAlpha_mem_restrictedSYT hle' hα hS) = S)
    (fun ⦃ν⦄ hcard {S} hS ↦ ?_) (fun ⦃ν c⦄ hc hlt herase {S} hS hmax hU ih ↦ ?_) hle hT
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hm : S ∈ restrictedSYT ν 0 α :=
        restrictedSYT_zero (μ := ν) (α := α) (by omega) ▸ Finset.mem_univ S
      have hinc := increaseAlpha_of_mem hcard.ge hα hS hm
      exact (decreaseAlpha_of_mem hα _ (hinc.symm ▸ hS)).trans hinc
    · exact (decreaseAlpha_congr hα _
        (increaseAlphaBase_mem_restrictedSYT hh hα hcard hS)
        (increaseAlpha_eq_increaseAlphaBase hh hα hcard hS)).trans
        ((decreaseAlpha_eq_decreaseAlphaBase hh hα hcard _).trans
          (decreaseAlphaBase_increaseAlphaBase hh hα hcard hS))
  · have hV' := (mem_restrictedSYT_extend_iff hc _ herase).mpr
      (increaseAlpha_mem_restrictedSYT herase hα hU)
    rw [decreaseAlpha_congr hα _ hV' (increaseAlpha_eq_extend_restrict hc hlt hα hS hmax),
      decreaseAlpha_extend hc hα (increaseAlpha_mem_restrictedSYT herase hα hU) hV', ih,
      StandardYoungTableau.extend_restrict hc S hmax]

/-- Difference-set preservation under `decreaseAlpha`. -/
theorem decreaseAlpha_notMem_restrictedSYT (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : decreaseAlpha hα hT ∉ restrictedSYT μ h α := fun hm ↦
  hnot <| ((increaseAlpha_decreaseAlpha (add_le_of_mem_restrictedSYT hT) hα hT).symm.trans
    (increaseAlpha_of_mem (add_le_of_mem_restrictedSYT hT) hα
      (decreaseAlpha_mem_restrictedSYT hα hT) hm)) ▸ decreaseAlpha_mem_restrictedSYT hα hT
/-- Difference-set preservation under `increaseAlpha`. -/
theorem increaseAlpha_notMem_restrictedSYT_pred (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    increaseAlpha hle hα hT ∉ restrictedSYT μ h (α - 1) := fun hm ↦
  hnot <| ((decreaseAlpha_increaseAlpha hle hα hT).symm.trans
    (decreaseAlpha_of_mem hα (increaseAlpha_mem_restrictedSYT hle hα hT) hm)) ▸
      increaseAlpha_mem_restrictedSYT hle hα hT

/-- **Generalized $\alpha$-shift bijection $\mathrm{SYT}_{h, \alpha}(\mu) \simeq
\mathrm{SYT}_{h, \alpha - 1}(\mu)$ ($h + \alpha \le |\mu|$, $\alpha > 0$).** -/
def alphaShiftEquiv (hle : h + α ≤ μ.card) (hα : 0 < α) :
    {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α} ≃
      {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h (α - 1)} where
  toFun S := ⟨decreaseAlpha hα S.2, decreaseAlpha_mem_restrictedSYT hα S.2⟩
  invFun U := ⟨increaseAlpha hle hα U.2, increaseAlpha_mem_restrictedSYT hle hα U.2⟩
  left_inv S := Subtype.ext (increaseAlpha_decreaseAlpha hle hα S.2)
  right_inv U := Subtype.ext (decreaseAlpha_increaseAlpha hle hα U.2)
/-- Forward underlying tableau of `alphaShiftEquiv`. -/
@[scoped simp] theorem alphaShiftEquiv_apply_coe (hle : h + α ≤ μ.card) (hα : 0 < α)
    (S : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α}) :
    (alphaShiftEquiv hle hα S : StandardYoungTableau μ) = decreaseAlpha hα S.2 := (rfl)
/-- Inverse underlying tableau of `alphaShiftEquiv`. -/
@[scoped simp] theorem alphaShiftEquiv_symm_apply_coe (hle : h + α ≤ μ.card) (hα : 0 < α)
    (U : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h (α - 1)}) :
    ((alphaShiftEquiv hle hα).symm U : StandardYoungTableau μ) = increaseAlpha hle hα U.2 := (rfl)
/-- `alphaShiftEquiv` fixes elements of `restrictedSYT μ h (α - 1)`. -/
theorem alphaShiftEquiv_apply_coe_of_mem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (S : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α})
    (hmem : S.1 ∈ restrictedSYT μ h (α - 1)) :
    (alphaShiftEquiv hle hα S : StandardYoungTableau μ) = S.1 := decreaseAlpha_of_mem hα S.2 hmem
/-- `(alphaShiftEquiv hle hα).symm` fixes elements of `restrictedSYT μ h α`. -/
theorem alphaShiftEquiv_symm_apply_coe_of_mem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (U : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h (α - 1)})
    (hmem : U.1 ∈ restrictedSYT μ h α) :
    ((alphaShiftEquiv hle hα).symm U : StandardYoungTableau μ) = U.1 :=
  increaseAlpha_of_mem hle hα U.2 hmem
/-- At `μ.card = h + α` (`0 < h`), `alphaShiftEquiv` coincides with `alphaShiftBaseEquiv`. -/
theorem alphaShiftEquiv_eq_alphaShiftBaseEquiv (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) : alphaShiftEquiv hcard.ge hα = alphaShiftBaseEquiv hh hα hcard :=
  Equiv.ext fun S ↦ Subtype.ext <| (alphaShiftEquiv_apply_coe hcard.ge hα S).trans <|
    (decreaseAlpha_eq_decreaseAlphaBase hh hα hcard S.2).trans
      (alphaShiftBaseEquiv_apply_coe hh hα hcard S).symm

/-- **Corner-deletion naturality square for `alphaShiftEquiv` and
`restrictedCornerFiberEquiv`.** -/
theorem restrictedCornerFiberEquiv_alphaShiftEquiv {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (hlt : h + α < μ.card) (hα : 0 < α) (S : {T : StandardYoungTableau μ //
      T ∈ restrictedSYT μ h α ∧ (T ⟨c, hc.mem⟩).val + 1 = μ.card}) :
    restrictedCornerFiberEquiv hc (show h + (α - 1) < μ.card by omega)
        ⟨(alphaShiftEquiv hlt.le hα ⟨S.1, S.2.1⟩).1, (alphaShiftEquiv hlt.le hα ⟨S.1, S.2.1⟩).2,
         by rw [alphaShiftEquiv_apply_coe]
            exact apply_corner_decreaseAlpha hc hlt hα S.2.1 S.2.2⟩ =
      alphaShiftEquiv (by have := hc.card_erase; omega) hα (restrictedCornerFiberEquiv hc hlt S) :=
  Subtype.ext <| (restrictedCornerFiberEquiv_apply_coe hc (by omega) _).trans <|
    (restrict_congr hc _ (apply_corner_decreaseAlpha hc hlt hα S.2.1 S.2.2)
      (alphaShiftEquiv_apply_coe hlt.le hα ⟨S.1, S.2.1⟩)).trans <|
      (restrict_decreaseAlpha hc hlt hα S.2.1 S.2.2).trans <|
        (decreaseAlpha_congr hα _ _ (restrictedCornerFiberEquiv_apply_coe hc hlt S).symm).trans
          (alphaShiftEquiv_apply_coe _ hα _).symm

/-- **Corner-addition naturality square for `alphaShiftEquiv` and
`(restrictedCornerFiberEquiv hc hlt).symm`.** -/
theorem restrictedCornerFiberEquiv_symm_alphaShiftEquiv {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (hlt : h + α < μ.card) (hα : 0 < α)
    (U : {U : StandardYoungTableau (μ.erase c) // U ∈ restrictedSYT (μ.erase c) h α}) :
    (alphaShiftEquiv hlt.le hα ⟨((restrictedCornerFiberEquiv hc hlt).symm U).1,
      ((restrictedCornerFiberEquiv hc hlt).symm U).2.1⟩ : StandardYoungTableau μ) =
      ((restrictedCornerFiberEquiv hc (show h + (α - 1) < μ.card by omega)).symm
        (alphaShiftEquiv (by have := hc.card_erase; omega) hα U)).1 := by
  have hU' := (mem_restrictedSYT_extend_iff hc U.1 (add_le_of_mem_restrictedSYT U.2)).mpr U.2
  exact (alphaShiftEquiv_apply_coe hlt.le hα _).trans <|
    (decreaseAlpha_congr hα _ hU' (restrictedCornerFiberEquiv_symm_apply_coe hc hlt U)).trans <|
      (decreaseAlpha_extend hc hα U.2 hU').trans <| by
        rw [restrictedCornerFiberEquiv_symm_apply_coe, alphaShiftEquiv_apply_coe]

/-- **Partition-indexed $\alpha$-shift bijection** for `ν : k.Partition`, `h + α ≤ k`, `1 ≤ α`. -/
def alphaShiftOfPartitionEquiv {k : ℕ} (ν : k.Partition) (hle : h + α ≤ k) (hα : 1 ≤ α) :
    {T : StandardYoungTableau (ofPartition ν) // T ∈ restrictedSYT (ofPartition ν) h α} ≃
      {T : StandardYoungTableau (ofPartition ν) // T ∈ restrictedSYT (ofPartition ν) h (α - 1)} :=
  alphaShiftEquiv (by simpa only [card_ofPartition] using hle) hα

/-- **Partition-indexed $\alpha$-shift bijections and corner-branching commutation.** For
`ν : k.Partition`, `h + α ≤ k`, and `1 ≤ α`, `decreaseAlpha` and `increaseAlpha` on
`ofPartition ν` are mutual inverses, fix the intersection, and commute with corner branching. -/
theorem alphaShiftOfPartition_summary {k : ℕ} (ν : k.Partition) (hle : h + α ≤ k) (hα : 1 ≤ α) :
    let hν : h + α ≤ (ofPartition ν).card := by simpa only [card_ofPartition] using hle
    (∀ (T : StandardYoungTableau (ofPartition ν)) (hT : T ∈ restrictedSYT (ofPartition ν) h α),
      increaseAlpha hν hα (decreaseAlpha_mem_restrictedSYT hα hT) = T) ∧
    (∀ (T : StandardYoungTableau (ofPartition ν))
        (hT : T ∈ restrictedSYT (ofPartition ν) h (α - 1)),
      decreaseAlpha hα (increaseAlpha_mem_restrictedSYT hν hα hT) = T) ∧
    (∀ (T : StandardYoungTableau (ofPartition ν)) (hT : T ∈ restrictedSYT (ofPartition ν) h α)
        (hmem : T ∈ restrictedSYT (ofPartition ν) h (α - 1)),
      decreaseAlpha hα hT = T ∧ increaseAlpha hν hα hmem = T) ∧
    (∀ (hlt : h + α < k) (c : ℕ × ℕ) (hc : YoungDiagram.IsCorner (ofPartition ν) c),
      let hltν : h + α < (ofPartition ν).card := by simpa only [card_ofPartition] using hlt
      (∀ U : {U : StandardYoungTableau ((ofPartition ν).erase c) //
          U ∈ restrictedSYT ((ofPartition ν).erase c) h α},
        (alphaShiftOfPartitionEquiv ν hle hα
          ⟨((restrictedCornerFiberEquiv hc hltν).symm U).1,
           ((restrictedCornerFiberEquiv hc hltν).symm U).2.1⟩ :
          StandardYoungTableau (ofPartition ν)) =
          ((restrictedCornerFiberEquiv hc (by omega)).symm
            (alphaShiftEquiv (by have := hc.card_erase; omega) hα U)).1) ∧
      (∀ S : {T : StandardYoungTableau (ofPartition ν) //
          T ∈ restrictedSYT (ofPartition ν) h α ∧
            (T ⟨c, hc.mem⟩).val + 1 = (ofPartition ν).card},
        restrictedCornerFiberEquiv hc (by omega)
          ⟨(alphaShiftOfPartitionEquiv ν hle hα ⟨S.1, S.2.1⟩).1,
           (alphaShiftOfPartitionEquiv ν hle hα ⟨S.1, S.2.1⟩).2,
           by change (decreaseAlpha hα S.2.1 ⟨c, hc.mem⟩).val + 1 = _
              exact apply_corner_decreaseAlpha hc hltν hα S.2.1 S.2.2⟩ =
          alphaShiftEquiv (by have := hc.card_erase; omega) hα
            (restrictedCornerFiberEquiv hc hltν S))) :=
  let hν : h + α ≤ (ofPartition ν).card := by simpa only [card_ofPartition] using hle
  ⟨fun _ hT ↦ increaseAlpha_decreaseAlpha hν hα hT,
   fun _ hT ↦ decreaseAlpha_increaseAlpha hν hα hT,
   fun _ hT hmem ↦ ⟨decreaseAlpha_of_mem hα hT hmem, increaseAlpha_of_mem hν hα hmem hT⟩,
   fun hlt _ hc ↦
     let hltν : h + α < (ofPartition ν).card := by simpa only [card_ofPartition] using hlt
     ⟨fun U ↦ restrictedCornerFiberEquiv_symm_alphaShiftEquiv hc hltν hα U,
      fun S ↦ restrictedCornerFiberEquiv_alphaShiftEquiv hc hltν hα S⟩⟩
end GeneralizedAlphaMaps

/-! ### Explicit `h = 2` Dual-Knuth Rule and `8 × 5` Staircase Bijection Table -/
section StaircaseTable

/-- **Explicit 3-branch cell formula for `increaseAlpha` at $h = 2$.** -/
theorem cellOf_increaseAlpha_two {μ : YoungDiagram} {α : ℕ} (hle : 2 + α ≤ μ.card) (hα : 0 < α)
    {T : StandardYoungTableau μ} (hT : T ∈ restrictedSYT μ 2 (α - 1)) (m : Fin μ.card) :
    cellOf (increaseAlpha hle hα hT) m =
      if rowIndex T ⟨α, by omega⟩ < rowIndex T ⟨α + 1, by omega⟩ then cellOf T m
      else if rowIndex T ⟨α + 1, by omega⟩ ≤ rowIndex T ⟨α - 1, by omega⟩ then
        if m.val = α then cellOf T ⟨α + 1, by omega⟩
        else if m.val = α + 1 then cellOf T ⟨α, by omega⟩ else cellOf T m
      else
        if m.val = α - 1 then cellOf T ⟨α, by omega⟩
        else if m.val = α then cellOf T ⟨α - 1, by omega⟩ else cellOf T m := by
  by_cases hlt : rowIndex T ⟨α, by omega⟩ < rowIndex T ⟨α + 1, by omega⟩
  · simp only [hlt, ↓reduceIte, increaseAlpha_of_mem hle hα hT
      (mem_restrictedSYT.mpr ((isRowIncreasing_two_iff hle T).mpr hlt))]
  · have hnot : T ∉ restrictedSYT μ 2 α :=
      fun hm ↦ hlt ((isRowIncreasing_two_iff hle T).mp (mem_restrictedSYT.mp hm))
    simp only [hlt, ↓reduceIte]; rw [cellOf_increaseAlpha_of_notMem hle hα hT hnot m]
    by_cases hle0 : rowIndex T ⟨α + 1, by omega⟩ ≤ rowIndex T ⟨α - 1, by omega⟩
    · have hp0 : increaseAlphaParam hle hα hT hnot = 0 :=
        (increaseAlphaParam_eq_iff hle hα hT hnot (by omega : 0 < 2)).mpr
          ⟨by simpa [show 2 + α - 1 = α + 1 by omega] using hle0, fun _ hi ↦ by omega⟩
      simp only [hle0, ↓reduceIte, hp0, Nat.add_zero]
      split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)
    · have hp1 : increaseAlphaParam hle hα hT hnot = 1 :=
        (increaseAlphaParam_eq_iff hle hα hT hnot (by omega : 1 < 2)).mpr
          ⟨by simpa [show 2 + α - 1 = α + 1 by omega, show α - 1 + 1 = α by omega] using
                not_lt.mp hlt,
           fun i hi ↦ by
             obtain rfl : i = 0 := by omega
             simpa [show 2 + α - 1 = α + 1 by omega] using not_le.mp hle0⟩
      simp only [hle0, ↓reduceIte, hp1]
      split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)

private theorem decreaseAlpha_eq_of_increaseAlpha_eq {μ : YoungDiagram} {h α : ℕ}
    (hle : h + α ≤ μ.card) (hα : 0 < α) {T₁ T₂ : StandardYoungTableau μ}
    (hT₁ : T₁ ∈ restrictedSYT μ h (α - 1)) (hT₂ : T₂ ∈ restrictedSYT μ h α)
    (h : increaseAlpha hle hα hT₁ = T₂) : decreaseAlpha hα hT₂ = T₁ := by
  cases h; exact decreaseAlpha_increaseAlpha hle hα hT₁

private abbrev cells321 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}
private theorem cells_threeTwoOneDiagram : threeTwoOneDiagram.cells = cells321 := by
  rw [threeTwoOneDiagram_def]; decide
private def threeTwoOneVal (a b c d e f : Fin 6) : ℕ × ℕ → Fin 6
  | (0, 0) => a | (0, 1) => b | (0, 2) => c | (1, 0) => d | (1, 1) => e | (2, 0) => f | _ => 0
private def threeTwoOneCell (a b c d e : Fin 6) (m : Fin 6) : ℕ × ℕ :=
  if a = m then (0, 0) else if b = m then (0, 1) else if c = m then (0, 2)
  else if d = m then (1, 0) else if e = m then (1, 1) else (2, 0)
private theorem mem_cells_threeTwoOneCell (a b c d e m : Fin 6) :
    threeTwoOneCell a b c d e m ∈ threeTwoOneDiagram.cells := by
  rw [cells_threeTwoOneDiagram]; unfold threeTwoOneCell; split_ifs <;> decide

private def mkThreeTwoOne (a b c d e f : Fin 6)
    (hleft : ∀ p ∈ cells321, threeTwoOneCell a b c d e (threeTwoOneVal a b c d e f p) = p := by
      decide)
    (hright : ∀ m : Fin 6, threeTwoOneVal a b c d e f (threeTwoOneCell a b c d e m) = m := by
      decide)
    (hrow : ∀ p ∈ cells321, ∀ j₁ < p.2,
      threeTwoOneVal a b c d e f (p.1, j₁) < threeTwoOneVal a b c d e f p := by decide)
    (hcol : ∀ p ∈ cells321, ∀ i₁ < p.1,
      threeTwoOneVal a b c d e f (i₁, p.2) < threeTwoOneVal a b c d e f p := by decide) :
    StandardYoungTableau threeTwoOneDiagram where
  toTableau :=
    { toFun := fun cell ↦ Fin.cast card_threeTwoOneDiagram.symm (threeTwoOneVal a b c d e f cell.1)
      invFun := fun m ↦ ⟨threeTwoOneCell a b c d e (Fin.cast card_threeTwoOneDiagram m),
        mem_cells_threeTwoOneCell a b c d e (Fin.cast card_threeTwoOneDiagram m)⟩
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
        change threeTwoOneCell a b c d e (Fin.cast card_threeTwoOneDiagram
          (Fin.cast card_threeTwoOneDiagram.symm (threeTwoOneVal a b c d e f p))) = p
        rw [Fin.cast_cast, Fin.cast_eq_self]; exact hleft p (cells_threeTwoOneDiagram ▸ hp)
      right_inv := fun m ↦ Fin.ext <| by
        change (threeTwoOneVal a b c d e f
          (threeTwoOneCell a b c d e (Fin.cast card_threeTwoOneDiagram m))).val = m.val
        rw [hright]; rfl }
  row_strict' := fun {i j₁ j₂} hj hcell ↦
    hrow (i, j₂) (cells_threeTwoOneDiagram ▸ (YoungDiagram.mem_cells _).mpr hcell) j₁ hj
  col_strict' := fun {i₁ i₂ j} hi hcell ↦
    hcol (i₂, j) (cells_threeTwoOneDiagram ▸ (YoungDiagram.mem_cells _).mpr hcell) i₁ hi

/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 2, 3), (1, 4), (5)`. -/
def sytThreeTwoOne_023_14_5 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 2 3 1 4 5
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 3), (2, 4), (5)`. -/
def sytThreeTwoOne_013_24_5 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 3 2 4 5
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 2), (3, 4), (5)`. -/
def sytThreeTwoOne_012_34_5 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 2 3 4 5
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 2, 3), (1, 5), (4)`. -/
def sytThreeTwoOne_023_15_4 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 2 3 1 5 4
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 3), (2, 5), (4)`. -/
def sytThreeTwoOne_013_25_4 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 3 2 5 4
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 2), (3, 5), (4)`. -/
def sytThreeTwoOne_012_35_4 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 2 3 5 4
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 2, 4), (1, 3), (5)`. -/
def sytThreeTwoOne_024_13_5 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 2 4 1 3 5
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 4), (2, 3), (5)`. -/
def sytThreeTwoOne_014_23_5 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 4 2 3 5
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 2, 5), (1, 4), (3)`. -/
def sytThreeTwoOne_025_14_3 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 2 5 1 4 3
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 5), (2, 4), (3)`. -/
def sytThreeTwoOne_015_24_3 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 5 2 4 3
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 5), (2, 3), (4)`. -/
def sytThreeTwoOne_015_23_4 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 5 2 3 4
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 2, 5), (1, 3), (4)`. -/
def sytThreeTwoOne_025_13_4 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 2 5 1 3 4
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 3, 4), (1, 5), (2)`. -/
def sytThreeTwoOne_034_15_2 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 3 4 1 5 2
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 2, 4), (1, 5), (3)`. -/
def sytThreeTwoOne_024_15_3 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 2 4 1 5 3
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 1, 4), (2, 5), (3)`. -/
def sytThreeTwoOne_014_25_3 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 1 4 2 5 3
/-- Standard Young tableau of `(3, 2, 1)` with 0-indexed rows `(0, 3, 5), (1, 4), (2)`. -/
def sytThreeTwoOne_035_14_2 : StandardYoungTableau threeTwoOneDiagram := mkThreeTwoOne 0 3 5 1 4 2

/-- **The explicit $8 \times 5$ staircase $\alpha$-shift bijection table on
$\lambda = (3, 2, 1) \vdash 6$ for $h = 2$ and $\alpha \in \{0, 1, 2, 3, 4\}$.** -/
def threeTwoOneAlphaTable : Fin 8 → Fin 5 → StandardYoungTableau threeTwoOneDiagram :=
  ![![sytThreeTwoOne_023_14_5, sytThreeTwoOne_013_24_5, sytThreeTwoOne_012_34_5,
      sytThreeTwoOne_013_24_5, sytThreeTwoOne_013_24_5],
    ![sytThreeTwoOne_023_15_4, sytThreeTwoOne_013_25_4, sytThreeTwoOne_012_35_4,
      sytThreeTwoOne_012_35_4, sytThreeTwoOne_012_34_5],
    ![sytThreeTwoOne_024_13_5, sytThreeTwoOne_014_23_5, sytThreeTwoOne_024_13_5,
      sytThreeTwoOne_023_14_5, sytThreeTwoOne_023_14_5],
    ![sytThreeTwoOne_025_14_3, sytThreeTwoOne_015_24_3, sytThreeTwoOne_015_24_3,
      sytThreeTwoOne_015_23_4, sytThreeTwoOne_014_23_5],
    ![sytThreeTwoOne_025_13_4, sytThreeTwoOne_015_23_4, sytThreeTwoOne_025_13_4,
      sytThreeTwoOne_025_13_4, sytThreeTwoOne_024_13_5],
    ![sytThreeTwoOne_034_15_2, sytThreeTwoOne_034_15_2, sytThreeTwoOne_024_15_3,
      sytThreeTwoOne_023_15_4, sytThreeTwoOne_024_15_3],
    ![sytThreeTwoOne_024_15_3, sytThreeTwoOne_014_25_3, sytThreeTwoOne_014_25_3,
      sytThreeTwoOne_013_25_4, sytThreeTwoOne_014_25_3],
    ![sytThreeTwoOne_035_14_2, sytThreeTwoOne_035_14_2, sytThreeTwoOne_025_14_3,
      sytThreeTwoOne_035_14_2, sytThreeTwoOne_034_15_2]]

private def threeTwoOneEntry : Fin 8 → Fin 5 → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![![(0,2,3,1,4), (0,1,3,2,4), (0,1,2,3,4), (0,1,3,2,4), (0,1,3,2,4)],
    ![(0,2,3,1,5), (0,1,3,2,5), (0,1,2,3,5), (0,1,2,3,5), (0,1,2,3,4)],
    ![(0,2,4,1,3), (0,1,4,2,3), (0,2,4,1,3), (0,2,3,1,4), (0,2,3,1,4)],
    ![(0,2,5,1,4), (0,1,5,2,4), (0,1,5,2,4), (0,1,5,2,3), (0,1,4,2,3)],
    ![(0,2,5,1,3), (0,1,5,2,3), (0,2,5,1,3), (0,2,5,1,3), (0,2,4,1,3)],
    ![(0,3,4,1,5), (0,3,4,1,5), (0,2,4,1,5), (0,2,3,1,5), (0,2,4,1,5)],
    ![(0,2,4,1,5), (0,1,4,2,5), (0,1,4,2,5), (0,1,3,2,5), (0,1,4,2,5)],
    ![(0,3,5,1,4), (0,3,5,1,4), (0,2,5,1,4), (0,3,5,1,4), (0,3,4,1,5)]]

private def threeTwoOneTableCell (r : Fin 8) (a : Fin 5) : Fin 6 → ℕ × ℕ :=
  let (u, v, w, x, y) := threeTwoOneEntry r a; threeTwoOneCell u v w x y

private theorem cellOf_threeTwoOneAlphaTable (r : Fin 8) (a : Fin 5)
    (m : Fin threeTwoOneDiagram.card) : cellOf (threeTwoOneAlphaTable r a) m =
      threeTwoOneTableCell r a (Fin.cast card_threeTwoOneDiagram m) := by
  rw [cellOf_def]
  rcases r with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, hr⟩ <;>
    rcases a with ⟨_ | _ | _ | _ | _ | _, ha⟩ <;> first | rfl | omega
private theorem rowIndex_threeTwoOneAlphaTable (r : Fin 8) (a : Fin 5)
    (m : Fin threeTwoOneDiagram.card) : rowIndex (threeTwoOneAlphaTable r a) m =
      (threeTwoOneTableCell r a (Fin.cast card_threeTwoOneDiagram m)).1 := by
  rw [← fst_cellOf, cellOf_threeTwoOneAlphaTable]

private def stepThreeTwoOneCell (c : Fin 6 → ℕ × ℕ) (s : Fin 4) (m : Fin 6) : ℕ × ℕ :=
  let a := s.val + 1
  if (c ⟨a, by omega⟩).1 < (c ⟨a + 1, by omega⟩).1 then c m
  else if (c ⟨a + 1, by omega⟩).1 ≤ (c ⟨a - 1, by omega⟩).1 then
    if m.val = a then c ⟨a + 1, by omega⟩ else if m.val = a + 1 then c ⟨a, by omega⟩ else c m
  else if m.val = a - 1 then c ⟨a, by omega⟩ else if m.val = a then c ⟨a - 1, by omega⟩ else c m

private theorem threeTwoOneTableCell_mem_dec : ∀ (r : Fin 8) (a : Fin 5),
    (threeTwoOneTableCell r a ⟨a.val, by omega⟩).1 <
      (threeTwoOneTableCell r a ⟨a.val + 1, by omega⟩).1 := by decide
private theorem threeTwoOneTableCell_step_dec : ∀ (r : Fin 8) (s : Fin 4) (k : Fin 6),
    stepThreeTwoOneCell (threeTwoOneTableCell r ⟨s.val, by omega⟩) s k =
      threeTwoOneTableCell r ⟨s.val + 1, by omega⟩ k := by decide
private theorem threeTwoOneTableCell_ne_dec : ∀ (a : Fin 5) (r₁ r₂ : Fin 8), r₁ ≠ r₂ →
    ∃ k : Fin 6, threeTwoOneTableCell r₁ a k ≠ threeTwoOneTableCell r₂ a k := by decide

/-- **Every entry `(r, a)` of `threeTwoOneAlphaTable` belongs to
`restrictedSYT threeTwoOneDiagram 2 a.val`.** -/
theorem threeTwoOneAlphaTable_mem_restrictedSYT (r : Fin 8) (a : Fin 5) :
    threeTwoOneAlphaTable r a ∈ restrictedSYT threeTwoOneDiagram 2 a.val := by
  have hle : 2 + a.val ≤ threeTwoOneDiagram.card := by rw [card_threeTwoOneDiagram]; omega
  rw [mem_restrictedSYT, isRowIncreasing_two_iff hle, rowIndex_threeTwoOneAlphaTable,
    rowIndex_threeTwoOneAlphaTable]; simp only [Fin.cast_mk]
  exact threeTwoOneTableCell_mem_dec r a

/-- **Every forward step `increaseAlpha` (`s + 1 ∈ {1, 2, 3, 4}`) maps column `s` of
`threeTwoOneAlphaTable` to column `s + 1`.** -/
theorem increaseAlpha_threeTwoOneAlphaTable (r : Fin 8) (s : Fin 4) :
    increaseAlpha
        (show 2 + (s.val + 1) ≤ threeTwoOneDiagram.card by rw [card_threeTwoOneDiagram]; omega)
        (Nat.succ_pos s.val) (threeTwoOneAlphaTable_mem_restrictedSYT r ⟨s.val, by omega⟩) =
      threeTwoOneAlphaTable r ⟨s.val + 1, by omega⟩ := by
  refine standardYoungTableau_eq_of_cellOf_eq fun m ↦ ?_
  rw [cellOf_increaseAlpha_two, cellOf_threeTwoOneAlphaTable]
  simp only [rowIndex_threeTwoOneAlphaTable, cellOf_threeTwoOneAlphaTable, Fin.cast_mk]
  let k : Fin 6 := Fin.cast card_threeTwoOneDiagram m
  have hk : m.val = k.val := rfl; simp only [hk]; exact threeTwoOneTableCell_step_dec r s k

/-- **Every backward step `decreaseAlpha` (`s + 1 ∈ {1, 2, 3, 4}`) maps column `s + 1` of
`threeTwoOneAlphaTable` back to column `s`.** -/
theorem decreaseAlpha_threeTwoOneAlphaTable (r : Fin 8) (s : Fin 4) :
    decreaseAlpha (Nat.succ_pos s.val)
        (threeTwoOneAlphaTable_mem_restrictedSYT r ⟨s.val + 1, by omega⟩) =
      threeTwoOneAlphaTable r ⟨s.val, by omega⟩ :=
  decreaseAlpha_eq_of_increaseAlpha_eq
    (show 2 + (s.val + 1) ≤ threeTwoOneDiagram.card by rw [card_threeTwoOneDiagram]; omega)
    (Nat.succ_pos s.val) (threeTwoOneAlphaTable_mem_restrictedSYT r ⟨s.val, by omega⟩)
    (threeTwoOneAlphaTable_mem_restrictedSYT r ⟨s.val + 1, by omega⟩)
    (increaseAlpha_threeTwoOneAlphaTable r s)

/-- In each column `a : Fin 5`, the 8 tableaux `threeTwoOneAlphaTable r a` are distinct. -/
theorem threeTwoOneAlphaTable_injective (a : Fin 5) :
    Function.Injective fun r : Fin 8 ↦ threeTwoOneAlphaTable r a := by
  intro r₁ r₂ heq; by_contra hne
  obtain ⟨k, hk⟩ := threeTwoOneTableCell_ne_dec a r₁ r₂ hne
  have hm := congrArg (fun T ↦ cellOf T (Fin.cast card_threeTwoOneDiagram.symm k)) heq
  simp only [cellOf_threeTwoOneAlphaTable, Fin.cast_cast, Fin.cast_eq_self] at hm; exact hk hm

/-- **Every column `a : Fin 5` of `threeTwoOneAlphaTable` enumerates
`restrictedSYT threeTwoOneDiagram 2 a.val`.** -/
theorem restrictedSYT_threeTwoOneDiagram_two_eq_image (a : Fin 5) :
    Finset.univ.image (fun r : Fin 8 ↦ threeTwoOneAlphaTable r a) =
      restrictedSYT threeTwoOneDiagram 2 a.val := by
  refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_) ?_
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hT; exact threeTwoOneAlphaTable_mem_restrictedSYT r a
  · rw [Finset.card_image_of_injective _ (threeTwoOneAlphaTable_injective a), Finset.card_fin,
      card_restrictedSYT, restrictedStandardCount_threeTwoOneDiagram_two (by omega)]

/-- **Explicit 8-tableau enumeration of `restrictedSYT threeTwoOneDiagram 2 0`.** -/
theorem restrictedSYT_threeTwoOneDiagram_two_zero_eq :
    restrictedSYT threeTwoOneDiagram 2 0 =
      {sytThreeTwoOne_023_14_5, sytThreeTwoOne_023_15_4, sytThreeTwoOne_024_13_5,
       sytThreeTwoOne_025_14_3, sytThreeTwoOne_025_13_4, sytThreeTwoOne_034_15_2,
       sytThreeTwoOne_024_15_3, sytThreeTwoOne_035_14_2} := by
  change restrictedSYT threeTwoOneDiagram 2 (0 : Fin 5).val = _
  rw [← restrictedSYT_threeTwoOneDiagram_two_eq_image 0]; ext T
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]; tauto
end StaircaseTable
end Papers.arxiv_2410_16758
