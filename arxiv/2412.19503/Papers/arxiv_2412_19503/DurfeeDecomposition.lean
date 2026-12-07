module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.FrobeniusBitBijection
public import Papers.arxiv_2412_19503.RimHookBijection

/-!
# Generalized Durfee Rectangle Decomposition, Residual Diagram, and `sqrank`/`rerank`

Formalization of the generalized Durfee rectangle decomposition (`\eqref{eq:2024dec6_1}`),
residual diagram $R_a(\lambda)$, and partition statistics $f^{(a)}$, `sqrank`, and `rerank` from
Sections 2 and 7 of Taichiro Takagi, *A polynomial bosonic form of statistical configuration sums
and the odd/even minimal excludant in integer partitions* (`arXiv:2412.19503v4`,
`takagi2024_2_revised_eps.tex`).

## Main declarations

- `Papers.arxiv_2412_19503.durfeeRectSide`, `Papers.arxiv_2412_19503.durfeeRectDiag`,
  `Papers.arxiv_2412_19503.rightArmDiag`, `Papers.arxiv_2412_19503.bottomLegDiag`: vertical
  side $n_a(\mu)$, generalized Durfee rectangle $D_a(\mu)$ of size $n_a \times (n_a + a)$,
  untransposed right arm $A_a(\mu)$, and bottom leg $L_a(\mu)$.
- `Papers.arxiv_2412_19503.ofDurfeeRectDecomp`,
  `Papers.arxiv_2412_19503.durfeeRectDecomp_disjoint`,
  `Papers.arxiv_2412_19503.card_eq_durfeeRect_add`,
  `Papers.arxiv_2412_19503.durfeeRectDecompEquiv`: inverse reconstruction and bijective
  generalized Durfee decomposition `\eqref{eq:2024dec6_1}`.
- `Papers.arxiv_2412_19503.residualDiag`,
  `Papers.arxiv_2412_19503.residualDiag_eq_stripRightmostLoop`,
  `Papers.arxiv_2412_19503.rankStat`, `Papers.arxiv_2412_19503.sqrank`,
  `Papers.arxiv_2412_19503.rerank`,
  `Papers.arxiv_2412_19503.rankStat_ofDurfeeRectDecomp`: residual diagram $R_a(\mu)$,
  agreement with the Section 2 stripping loop, and generalized rank statistics $f^{(a)}$,
  `sqrank`, `rerank`.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`):
  - Section 2: `durfeeRectSide`, `durfeeRectDiag`, `rightArmDiag`,
    `residualDiag`, `rankStat`, `sqrank`, `rerank`.
  - Section 7 (`\label{sec7}`, `\eqref{eq:2024dec6_1}`, lines 1503–1540):
    `bottomLegDiag`, `ofDurfeeRectDecomp`, `durfeeRectDecomp_disjoint`,
    `durfeeRectDecompEquiv`, `residualDiag_eq_stripRightmostLoop`, `rankStat_ofDurfeeRectDecomp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open YoungDiagram
open scoped BigOperators Finset

/-! ### 1. Generalized Durfee Rectangle, Right Arm, and Bottom Leg -/

section DurfeeRectangle

/-- Vertical side length $n_a(\mu)$ of the largest $n \times (n + a)$ rectangle fitting inside
`μ`. -/
def durfeeRectSide (a : ℕ) (μ : YoungDiagram) : ℕ :=
  #{i ∈ Finset.range μ.card | (i, i + a) ∈ μ}

theorem durfeeRectSide_def (a : ℕ) (μ : YoungDiagram) :
    durfeeRectSide a μ = #{i ∈ Finset.range μ.card | (i, i + a) ∈ μ} := by rfl

private lemma lt_card_of_offset_diag_mem {a : ℕ} {μ : YoungDiagram} {i : ℕ}
    (hi : (i, i + a) ∈ μ) : i < μ.card := by
  have hsub : (Finset.range (i + 1)).map
      ⟨fun k ↦ (k, k + a), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ⊆ μ.cells := by
    intro c hc; simp only [Finset.mem_map, Finset.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    exact μ.up_left_mem (by omega) (by omega) hi
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_map, Finset.card_range] at hcard; exact hcard

/-- The indices `i` with `(i, i + a) ∈ μ` form `Finset.range (durfeeRectSide a μ)`. -/
theorem filter_offset_diag_eq_range_durfeeRectSide (a : ℕ) (μ : YoungDiagram) :
    {i ∈ Finset.range μ.card | (i, i + a) ∈ μ} = Finset.range (durfeeRectSide a μ) := by
  set S := {i ∈ Finset.range μ.card | (i, i + a) ∈ μ}
  change S = Finset.range #S
  have hdown : ∀ i ∈ S, ∀ k < i, k ∈ S := fun i hi k hki ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hki.trans hi.1, μ.up_left_mem hki.le (by omega) hi.2⟩
  by_cases hsub : Finset.range #S ⊆ S
  · exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
  · exfalso; rw [Finset.subset_iff] at hsub; push Not at hsub
    obtain ⟨k, hk_lt, hk_not⟩ := hsub; rw [Finset.mem_range] at hk_lt
    have hS_sub : S ⊆ Finset.range k := fun i hi ↦ by
      rw [Finset.mem_range]; by_contra! hki
      rcases eq_or_lt_of_le hki with rfl | hlt
      · exact hk_not hi
      · exact hk_not (hdown i hi k hlt)
    have hcard := Finset.card_le_card hS_sub; rw [Finset.card_range] at hcard; omega

/-- Offset-diagonal cell `(i, i + a)` belongs to `μ` iff `i < durfeeRectSide a μ`. -/
@[simp, grind =] theorem lt_durfeeRectSide_iff {a : ℕ} {μ : YoungDiagram} {i : ℕ} :
    i < durfeeRectSide a μ ↔ (i, i + a) ∈ μ := by
  rw [← Finset.mem_range, ← filter_offset_diag_eq_range_durfeeRectSide, Finset.mem_filter,
    Finset.mem_range]
  exact ⟨And.right, fun h ↦ ⟨lt_card_of_offset_diag_mem h, h⟩⟩

/-- Compatibility with Konan's critical index `YoungDiagram.frobeniusCritIdx`. -/
theorem durfeeRectSide_eq_frobeniusCritIdx (a : ℕ) (μ : YoungDiagram) :
    durfeeRectSide a μ = μ.frobeniusCritIdx a :=
  eq_of_forall_lt_iff fun _ ↦ by simp

/-- A `d × (d + a)` rectangle fits inside `μ` iff `d ≤ durfeeRectSide a μ`. -/
theorem le_durfeeRectSide_iff_subset {a d : ℕ} {μ : YoungDiagram} :
    d ≤ durfeeRectSide a μ ↔ ∀ i < d, ∀ j < d + a, (i, j) ∈ μ := by
  constructor
  · intro hd i hi j hj
    have hlt : d - 1 < durfeeRectSide a μ := by omega
    exact μ.up_left_mem (by omega) (by omega) (lt_durfeeRectSide_iff.mp hlt)
  · intro h; rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Nat.zero_le _
    · have hmem : (d - 1, d - 1 + a) ∈ μ := h (d - 1) (by omega) (d - 1 + a) (by omega)
      have hlt : d - 1 < durfeeRectSide a μ := lt_durfeeRectSide_iff.mpr hmem; omega

@[simp] theorem durfeeRectSide_zero_eq_durfee (μ : YoungDiagram) :
    durfeeRectSide 0 μ = μ.durfee := by
  simp [durfeeRectSide_def, durfee_def]

@[simp] theorem durfeeRectSide_bot (a : ℕ) : durfeeRectSide a ⊥ = 0 := by
  simp [durfeeRectSide_def]

/-- Footnote 2 characterization: `durfeeRectSide 1 μ = 0` iff `μ` has all parts at most `1`. -/
theorem durfeeRectSide_one_eq_zero_iff {μ : YoungDiagram} :
    durfeeRectSide 1 μ = 0 ↔ μ.rowLen 0 ≤ 1 := by
  rw [← Nat.le_zero, ← not_lt, lt_durfeeRectSide_iff, mem_iff_lt_rowLen, zero_add]; omega

theorem durfeeRectSide_mul_add_le_card (a : ℕ) (μ : YoungDiagram) :
    durfeeRectSide a μ * (durfeeRectSide a μ + a) ≤ μ.card := by
  have hsub : Finset.range (durfeeRectSide a μ) ×ˢ Finset.range (durfeeRectSide a μ + a) ⊆
      μ.cells := by
    rintro ⟨i, j⟩ hij; simp only [Finset.mem_product, Finset.mem_range] at hij
    exact le_durfeeRectSide_iff_subset.mp le_rfl i hij.1 j hij.2
  have hcard := Finset.card_le_card hsub; simpa using hcard

/-- The generalized Durfee rectangle $D_a(\mu)$ of dimensions $n_a \times (n_a + a)$ inside
$\mu$. -/
def durfeeRectDiag (a : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := Finset.range (durfeeRectSide a μ) ×ˢ Finset.range (durfeeRectSide a μ + a)
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨by omega, by omega⟩

theorem durfeeRectDiag_def (a : ℕ) (μ : YoungDiagram) :
    (durfeeRectDiag a μ).cells =
      Finset.range (durfeeRectSide a μ) ×ˢ Finset.range (durfeeRectSide a μ + a) := by rfl

@[simp, grind =] theorem mem_durfeeRectDiag {a : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ durfeeRectDiag a μ ↔ c.1 < durfeeRectSide a μ ∧ c.2 < durfeeRectSide a μ + a := by
  simp [← mem_cells, durfeeRectDiag_def]

theorem durfeeRectDiag_le (a : ℕ) (μ : YoungDiagram) : durfeeRectDiag a μ ≤ μ := fun c hc ↦ by
  rw [mem_durfeeRectDiag] at hc; exact le_durfeeRectSide_iff_subset.mp le_rfl c.1 hc.1 c.2 hc.2

@[simp] theorem card_durfeeRectDiag (a : ℕ) (μ : YoungDiagram) :
    (durfeeRectDiag a μ).card = durfeeRectSide a μ * (durfeeRectSide a μ + a) := by
  simp [YoungDiagram.card, durfeeRectDiag_def]

@[simp] theorem durfeeRectDiag_eq_bot_iff {a : ℕ} {μ : YoungDiagram} :
    durfeeRectDiag a μ = ⊥ ↔ durfeeRectSide a μ = 0 := by
  constructor
  · intro h; by_contra h0
    have hmem : (0, 0) ∈ durfeeRectDiag a μ := mem_durfeeRectDiag.mpr ⟨by omega, by omega⟩
    rw [h] at hmem; exact notMem_bot _ hmem
  · intro h; ext c; simp [h]

@[simp] theorem rowLen_durfeeRectDiag (a : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (durfeeRectDiag a μ).rowLen i =
      if i < durfeeRectSide a μ then durfeeRectSide a μ + a else 0 := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_durfeeRectDiag]; split_ifs with hi <;> omega

private lemma lt_durfeeRectSide_and_lt_card_of_right {a : ℕ} {μ : YoungDiagram} {i j : ℕ}
    (h : (i, durfeeRectSide a μ + a + j) ∈ μ) : i < durfeeRectSide a μ ∧ j < μ.card := by
  refine ⟨?_, ?_⟩
  · by_contra! hle
    exact lt_irrefl (durfeeRectSide a μ)
      (lt_durfeeRectSide_iff.mpr (μ.up_left_mem hle (by omega) h))
  · have hrow : μ.row 0 ⊆ μ.cells := Finset.filter_subset _ _
    have hcard : #(μ.row 0) ≤ μ.card := Finset.card_le_card hrow
    rw [← μ.rowLen_eq_card] at hcard
    have hlt := (mem_iff_lt_rowLen.mp h).trans_le (μ.rowLen_anti 0 i i.zero_le)
    omega

/-- The untransposed right-arm subdiagram $A_a(\mu)$ consisting of cells to the right of
$D_a(\mu)$ inside its first $n_a(\mu)$ rows. -/
def rightArmDiag (a : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (durfeeRectSide a μ) ×ˢ Finset.range μ.card).filter
    fun c ↦ (c.1, durfeeRectSide a μ + a + c.2) ∈ μ
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem hi (by omega) hc.2⟩

theorem rightArmDiag_def (a : ℕ) (μ : YoungDiagram) :
    (rightArmDiag a μ).cells =
      (Finset.range (durfeeRectSide a μ) ×ˢ Finset.range μ.card).filter
        fun c ↦ (c.1, durfeeRectSide a μ + a + c.2) ∈ μ := by rfl

@[simp, grind =] theorem mem_rightArmDiag {a : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ rightArmDiag a μ ↔ (c.1, durfeeRectSide a μ + a + c.2) ∈ μ := by
  simp only [← mem_cells, rightArmDiag_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  exact ⟨And.right, fun h ↦
    let ⟨hi, hj⟩ := lt_durfeeRectSide_and_lt_card_of_right h; ⟨⟨hi, hj⟩, h⟩⟩

theorem rowLen_rightArmDiag (a : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (rightArmDiag a μ).rowLen i = μ.rowLen i - (durfeeRectSide a μ + a) := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_rightArmDiag, mem_iff_lt_rowLen]; dsimp only; omega

theorem colLen_zero_rightArmDiag_le (a : ℕ) (μ : YoungDiagram) :
    (rightArmDiag a μ).colLen 0 ≤ durfeeRectSide a μ := by
  by_contra! hlt
  have hmem := mem_rightArmDiag.mp (mem_iff_lt_colLen.mpr hlt)
  exact lt_irrefl (durfeeRectSide a μ) (lt_durfeeRectSide_iff.mpr (by simpa using hmem))

/-- At `a = 0`, `rightArmDiag 0 μ` equals `μ.durfeeRightArm.transpose`. -/
theorem rightArmDiag_zero (μ : YoungDiagram) :
    rightArmDiag 0 μ = μ.durfeeRightArm.transpose := by
  ext ⟨i, j⟩; simp [mem_rightArmDiag, mem_durfeeRightArm]

@[simp] theorem rightArmDiag_bot (a : ℕ) : rightArmDiag a ⊥ = ⊥ := by
  ext c; simp

theorem rightArmDiag_eq_bot_of_durfeeRectSide_eq_zero {a : ℕ} {μ : YoungDiagram}
    (h : durfeeRectSide a μ = 0) : rightArmDiag a μ = ⊥ := by
  ext ⟨i, j⟩; simp only [mem_cells, notMem_bot, iff_false]
  intro hc; have := (lt_durfeeRectSide_and_lt_card_of_right (mem_rightArmDiag.mp hc)).1; omega

private lemma lt_add_and_lt_card_of_bottom {a : ℕ} {μ : YoungDiagram} {i j : ℕ}
    (h : (durfeeRectSide a μ + i, j) ∈ μ) : j < durfeeRectSide a μ + a ∧ i < μ.card := by
  refine ⟨?_, ?_⟩
  · by_contra! hle
    exact lt_irrefl (durfeeRectSide a μ)
      (lt_durfeeRectSide_iff.mpr (μ.up_left_mem (by omega) hle h))
  · have hsub : (Finset.range (μ.colLen 0)).map
        ⟨fun k ↦ (k, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ⊆ μ.cells := by
      intro c hc; simp only [Finset.mem_map, Finset.mem_range] at hc
      obtain ⟨k, hk, rfl⟩ := hc; exact mem_iff_lt_colLen.mpr hk
    have hcard : μ.colLen 0 ≤ μ.card := by
      simpa [YoungDiagram.card] using Finset.card_le_card hsub
    have hlt := (mem_iff_lt_colLen.mp h).trans_le (μ.colLen_anti 0 j j.zero_le)
    omega

/-- The bottom-leg subdiagram $L_a(\mu)$ consisting of cells strictly below $D_a(\mu)$. -/
def bottomLegDiag (a : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range μ.card ×ˢ Finset.range (durfeeRectSide a μ + a)).filter
    fun c ↦ (durfeeRectSide a μ + c.1, c.2) ∈ μ
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem (by omega) hj hc.2⟩

theorem bottomLegDiag_def (a : ℕ) (μ : YoungDiagram) :
    (bottomLegDiag a μ).cells =
      (Finset.range μ.card ×ˢ Finset.range (durfeeRectSide a μ + a)).filter
        fun c ↦ (durfeeRectSide a μ + c.1, c.2) ∈ μ := by rfl

@[simp, grind =] theorem mem_bottomLegDiag {a : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ bottomLegDiag a μ ↔ (durfeeRectSide a μ + c.1, c.2) ∈ μ := by
  simp only [← mem_cells, bottomLegDiag_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  exact ⟨And.right, fun h ↦
    let ⟨hj, hi⟩ := lt_add_and_lt_card_of_bottom h; ⟨⟨hi, hj⟩, h⟩⟩

theorem rowLen_bottomLegDiag (a : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (bottomLegDiag a μ).rowLen i = μ.rowLen (durfeeRectSide a μ + i) := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_bottomLegDiag, mem_iff_lt_rowLen]

theorem rowLen_zero_bottomLegDiag_le (a : ℕ) (μ : YoungDiagram) :
    (bottomLegDiag a μ).rowLen 0 ≤ durfeeRectSide a μ + a := by
  by_contra! hlt
  have hmem := mem_bottomLegDiag.mp (mem_iff_lt_rowLen.mpr hlt)
  exact lt_irrefl (durfeeRectSide a μ) (lt_durfeeRectSide_iff.mpr (by simpa using hmem))

/-- At `a = 0`, `bottomLegDiag 0 μ` equals `μ.durfeeBottomLeg`. -/
theorem bottomLegDiag_zero (μ : YoungDiagram) :
    bottomLegDiag 0 μ = μ.durfeeBottomLeg := by
  ext ⟨i, j⟩; simp [mem_bottomLegDiag, mem_durfeeBottomLeg]

@[simp] theorem bottomLegDiag_bot (a : ℕ) : bottomLegDiag a ⊥ = ⊥ := by
  ext c; simp

end DurfeeRectangle

/-! ### 2. Bijective Generalized Durfee Decomposition (`\eqref{eq:2024dec6_1}`) -/

section GeneralizedDurfeeDecomp

private lemma fst_lt_of_colLen_zero_le {α : YoungDiagram} {n : ℕ} (hα : α.colLen 0 ≤ n)
    {c : ℕ × ℕ} (hc : c ∈ α) : c.1 < n :=
  (mem_iff_lt_colLen.mp hc).trans_le ((α.colLen_anti 0 c.2 (Nat.zero_le _)).trans hα)

private lemma snd_lt_of_rowLen_zero_le' {β : YoungDiagram} {m : ℕ} (hβ : β.rowLen 0 ≤ m)
    {c : ℕ × ℕ} (hc : c ∈ β) : c.2 < m :=
  (mem_iff_lt_rowLen.mp hc).trans_le ((β.rowLen_anti 0 c.1 (Nat.zero_le _)).trans hβ)

private def shiftRightEmb (k : ℕ) : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun c ↦ (c.1, k + c.2), fun _ _ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h1 (Nat.add_left_cancel h2)⟩

private def shiftDownEmb (n : ℕ) : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun c ↦ (n + c.1, c.2), fun _ _ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (Nat.add_left_cancel h1) h2⟩

/-- Inverse generalized Durfee rectangle gluing: assembles a Young diagram from an `n × (n + a)`
rectangle, an untransposed right arm `α` with `≤ n` parts, and a bottom leg `β` with parts
`≤ n + a` (`\eqref{eq:2024dec6_1}`). -/
def ofDurfeeRectDecomp (n a : ℕ) (α : AtMostParts n) (β : PartsLe (n + a)) : YoungDiagram where
  cells :=
    Finset.range n ×ˢ Finset.range (n + a) ∪
      α.1.cells.map (shiftRightEmb (n + a)) ∪
      β.1.cells.map (shiftDownEmb n)
  isLowerSet := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr : r₂ ≤ r₁, hc : c₂ ≤ c₁⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_map, mem_cells] at hmem ⊢
    rcases hmem with ((⟨hr₁, hc₁⟩ | ⟨⟨i, j⟩, hij, hrc⟩) | ⟨⟨i, j⟩, hij, hrc⟩)
    · left; left; exact ⟨by omega, by omega⟩
    · change (i, n + a + j) = (r₁, c₁) at hrc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      have hi : i < n := fst_lt_of_colLen_zero_le α.2 hij
      rcases lt_or_ge c₂ (n + a) with hc₂ | hc₂
      · left; left; exact ⟨by omega, hc₂⟩
      · left; right
        refine ⟨(r₂, c₂ - (n + a)), α.1.up_left_mem hr (by omega) hij, ?_⟩
        change (r₂, n + a + (c₂ - (n + a))) = (r₂, c₂)
        exact Prod.ext rfl (by dsimp; omega)
    · change (n + i, j) = (r₁, c₁) at hrc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      have hj : j < n + a := snd_lt_of_rowLen_zero_le' β.2 hij
      rcases lt_or_ge r₂ n with hr₂ | hr₂
      · left; left; exact ⟨hr₂, by omega⟩
      · right
        refine ⟨(r₂ - n, c₂), β.1.up_left_mem (by omega) hc hij, ?_⟩
        change (n + (r₂ - n), c₂) = (r₂, c₂)
        exact Prod.ext (by dsimp; omega) rfl

private theorem ofDurfeeRectDecomp_def (n a : ℕ) (α : AtMostParts n) (β : PartsLe (n + a)) :
    (ofDurfeeRectDecomp n a α β).cells =
      Finset.range n ×ˢ Finset.range (n + a) ∪
        α.1.cells.map (shiftRightEmb (n + a)) ∪
        β.1.cells.map (shiftDownEmb n) := by rfl

/-- Cell membership characterization of `ofDurfeeRectDecomp`. -/
@[simp, grind =] theorem mem_ofDurfeeRectDecomp {n a : ℕ} {α : AtMostParts n}
    {β : PartsLe (n + a)} {c : ℕ × ℕ} :
    c ∈ ofDurfeeRectDecomp n a α β ↔
      (c.1 < n ∧ c.2 < n + a) ∨
        (n + a ≤ c.2 ∧ (c.1, c.2 - (n + a)) ∈ α.1) ∨
        (n ≤ c.1 ∧ (c.1 - n, c.2) ∈ β.1) := by
  rw [← mem_cells, ofDurfeeRectDecomp_def]
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map, mem_cells]
  constructor
  · rintro ((h | ⟨⟨i, j⟩, hij, hrc⟩) | ⟨⟨i, j⟩, hij, hrc⟩)
    · exact Or.inl h
    · change (i, n + a + j) = c at hrc; subst hrc
      exact Or.inr (Or.inl ⟨by omega, by simpa using hij⟩)
    · change (n + i, j) = c at hrc; subst hrc
      exact Or.inr (Or.inr ⟨by omega, by simpa using hij⟩)
  · rintro (h | ⟨hc₂, hα⟩ | ⟨hc₁, hβ⟩)
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ⟨(c.1, c.2 - (n + a)), hα, ?_⟩)
      change (c.1, n + a + (c.2 - (n + a))) = c; exact Prod.ext rfl (by dsimp; omega)
    · refine Or.inr ⟨(c.1 - n, c.2), hβ, ?_⟩
      change (n + (c.1 - n), c.2) = c; exact Prod.ext (by dsimp; omega) rfl

@[simp] theorem durfeeRectSide_ofDurfeeRectDecomp (n a : ℕ) (α : AtMostParts n)
    (β : PartsLe (n + a)) : durfeeRectSide a (ofDurfeeRectDecomp n a α β) = n := by
  apply le_antisymm
  · rw [← not_lt, lt_durfeeRectSide_iff, mem_ofDurfeeRectDecomp]
    rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact lt_irrefl n h
    · have := fst_lt_of_colLen_zero_le α.2 h; dsimp at this; omega
    · have := snd_lt_of_rowLen_zero_le' β.2 h; dsimp at this; omega
  · rw [le_durfeeRectSide_iff_subset]; intro i hi j hj
    rw [mem_ofDurfeeRectDecomp]; exact Or.inl ⟨hi, hj⟩

@[simp] theorem rightArmDiag_ofDurfeeRectDecomp (n a : ℕ) (α : AtMostParts n)
    (β : PartsLe (n + a)) : rightArmDiag a (ofDurfeeRectDecomp n a α β) = α.1 := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_rightArmDiag, durfeeRectSide_ofDurfeeRectDecomp,
    mem_ofDurfeeRectDecomp]
  dsimp only; constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · omega
    · simpa using h
    · have := snd_lt_of_rowLen_zero_le' β.2 h; dsimp at this; omega
  · intro h; exact Or.inr (Or.inl ⟨by omega, by simpa using h⟩)

@[simp] theorem bottomLegDiag_ofDurfeeRectDecomp (n a : ℕ) (α : AtMostParts n)
    (β : PartsLe (n + a)) : bottomLegDiag a (ofDurfeeRectDecomp n a α β) = β.1 := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_bottomLegDiag, durfeeRectSide_ofDurfeeRectDecomp,
    mem_ofDurfeeRectDecomp]
  dsimp only; constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · omega
    · have := fst_lt_of_colLen_zero_le α.2 h; dsimp at this; omega
    · simpa using h
  · intro h; exact Or.inr (Or.inr ⟨by omega, by simpa using h⟩)

@[simp] theorem ofDurfeeRectDecomp_self (a : ℕ) (μ : YoungDiagram) :
    ofDurfeeRectDecomp (durfeeRectSide a μ) a
      ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩
      ⟨bottomLegDiag a μ, rowLen_zero_bottomLegDiag_le a μ⟩ = μ := by
  ext ⟨r, c⟩
  rw [mem_cells, mem_cells, mem_ofDurfeeRectDecomp, mem_rightArmDiag, mem_bottomLegDiag]
  constructor
  · rintro (⟨hr, hc⟩ | ⟨hc, hmem⟩ | ⟨hr, hmem⟩)
    · exact le_durfeeRectSide_iff_subset.mp le_rfl r hr c hc
    · simpa [Nat.add_sub_of_le hc] using hmem
    · simpa [Nat.add_sub_of_le hr] using hmem
  · intro hrc
    rcases lt_or_ge r (durfeeRectSide a μ) with hr | hr
    · rcases lt_or_ge c (durfeeRectSide a μ + a) with hc | hc
      · exact Or.inl ⟨hr, hc⟩
      · exact Or.inr (Or.inl ⟨hc, by simpa [Nat.add_sub_of_le hc] using hrc⟩)
    · rcases lt_or_ge c (durfeeRectSide a μ + a) with hc | hc
      · exact Or.inr (Or.inr ⟨hr, by simpa [Nat.add_sub_of_le hr] using hrc⟩)
      · exfalso
        have hdiag : (durfeeRectSide a μ, durfeeRectSide a μ + a) ∈ μ := μ.up_left_mem hr hc hrc
        exact lt_irrefl (durfeeRectSide a μ) (lt_durfeeRectSide_iff.mpr hdiag)

private lemma durfeeRect_disjoint_arm {n a : ℕ} {α : AtMostParts n} :
    Disjoint (Finset.range n ×ˢ Finset.range (n + a))
      (α.1.cells.map (shiftRightEmb (n + a))) := by
  rw [Finset.disjoint_left]; rintro ⟨r, c⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_range] at h1
  simp only [Finset.mem_map, shiftRightEmb] at h2
  obtain ⟨⟨i, j⟩, _, hrc⟩ := h2
  change (i, n + a + j) = (r, c) at hrc
  obtain ⟨_, rfl⟩ := Prod.mk.inj hrc; omega

private lemma durfeeRect_union_arm_disjoint_leg {n a : ℕ} {α : AtMostParts n}
    {β : PartsLe (n + a)} :
    Disjoint (Finset.range n ×ˢ Finset.range (n + a) ∪ α.1.cells.map (shiftRightEmb (n + a)))
      (β.1.cells.map (shiftDownEmb n)) := by
  rw [Finset.disjoint_left]; rintro ⟨r, c⟩ h1 h2
  simp only [Finset.mem_map, shiftDownEmb] at h2
  obtain ⟨⟨i, j⟩, _, hrc⟩ := h2
  change (n + i, j) = (r, c) at hrc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map, mem_cells,
    shiftRightEmb] at h1
  rcases h1 with ⟨hr, _⟩ | ⟨⟨i', j'⟩, hij', hrc'⟩
  · omega
  · change (i', n + a + j') = (n + i, j) at hrc'
    obtain ⟨heq, _⟩ := Prod.mk.inj hrc'
    have := fst_lt_of_colLen_zero_le α.2 hij'; omega

/-- Disjoint cell-set decomposition $\lambda = D_a(\lambda) \uplus \widetilde{A}_a(\lambda) \uplus
\widetilde{L}_a(\lambda)$ (`\eqref{eq:2024dec6_1}`). -/
theorem durfeeRectDecomp_disjoint (a : ℕ) (μ : YoungDiagram) :
    let n := durfeeRectSide a μ
    let armCells := (rightArmDiag a μ).cells.map ⟨fun c ↦ (c.1, n + a + c.2),
      fun _ _ h ↦ by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h1 (Nat.add_left_cancel h2)⟩
    let legCells := (bottomLegDiag a μ).cells.map ⟨fun c ↦ (n + c.1, c.2),
      fun _ _ h ↦ by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (Nat.add_left_cancel h1) h2⟩
    μ.cells = (durfeeRectDiag a μ).cells ∪ armCells ∪ legCells ∧
      Disjoint (durfeeRectDiag a μ).cells armCells ∧
      Disjoint (durfeeRectDiag a μ).cells legCells ∧
      Disjoint armCells legCells := by
  have h1 := durfeeRect_disjoint_arm (n := durfeeRectSide a μ) (a := a)
    (α := ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩)
  have h2 := durfeeRect_union_arm_disjoint_leg (n := durfeeRectSide a μ) (a := a)
    (α := ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩)
    (β := ⟨bottomLegDiag a μ, rowLen_zero_bottomLegDiag_le a μ⟩)
  have hcells : μ.cells = (ofDurfeeRectDecomp (durfeeRectSide a μ) a
      ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩
      ⟨bottomLegDiag a μ, rowLen_zero_bottomLegDiag_le a μ⟩).cells :=
    congrArg YoungDiagram.cells (ofDurfeeRectDecomp_self a μ).symm
  rw [ofDurfeeRectDecomp_def, ← durfeeRectDiag_def] at hcells
  rw [Finset.disjoint_union_left] at h2
  refine ⟨hcells, h1, h2.1, h2.2⟩

@[simp] theorem card_ofDurfeeRectDecomp (n a : ℕ) (α : AtMostParts n) (β : PartsLe (n + a)) :
    (ofDurfeeRectDecomp n a α β).card = n * (n + a) + α.1.card + β.1.card := by
  change #(Finset.range n ×ˢ Finset.range (n + a) ∪
      α.1.cells.map (shiftRightEmb (n + a)) ∪ β.1.cells.map (shiftDownEmb n)) =
    n * (n + a) + α.1.card + β.1.card
  rw [Finset.card_union_of_disjoint durfeeRect_union_arm_disjoint_leg,
    Finset.card_union_of_disjoint durfeeRect_disjoint_arm,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_map, Finset.card_map]

/-- Cell-count decomposition $|\mu| = n_a(\mu)(n_a(\mu) + a) + |A_a(\mu)| + |L_a(\mu)|$. -/
theorem card_eq_durfeeRect_add (a : ℕ) (μ : YoungDiagram) :
    μ.card = durfeeRectSide a μ * (durfeeRectSide a μ + a) +
      (rightArmDiag a μ).card + (bottomLegDiag a μ).card := by
  conv_lhs => rw [← ofDurfeeRectDecomp_self a μ]
  exact card_ofDurfeeRectDecomp _ _ _ _

/-- Bijective generalized Durfee rectangle decomposition (`\eqref{eq:2024dec6_1}`): Young diagrams
with `durfeeRectSide a μ = n` correspond bijectively to `AtMostParts n × PartsLe (n + a)`. -/
def durfeeRectDecompEquiv (n a : ℕ) :
    {μ : YoungDiagram // durfeeRectSide a μ = n} ≃ AtMostParts n × PartsLe (n + a) where
  toFun μ :=
    (⟨rightArmDiag a μ.1, (colLen_zero_rightArmDiag_le a μ.1).trans_eq μ.2⟩,
     ⟨bottomLegDiag a μ.1, (rowLen_zero_bottomLegDiag_le a μ.1).trans (by rw [μ.2])⟩)
  invFun p := ⟨ofDurfeeRectDecomp n a p.1 p.2, durfeeRectSide_ofDurfeeRectDecomp n a p.1 p.2⟩
  left_inv := by rintro ⟨μ, rfl⟩; ext1; exact ofDurfeeRectDecomp_self a μ
  right_inv := by
    rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩; ext1 <;> ext1
    · exact rightArmDiag_ofDurfeeRectDecomp n a ⟨α, hα⟩ ⟨β, hβ⟩
    · exact bottomLegDiag_ofDurfeeRectDecomp n a ⟨α, hα⟩ ⟨β, hβ⟩

@[simp] theorem durfeeRectDecompEquiv_apply (n a : ℕ)
    (μ : {μ : YoungDiagram // durfeeRectSide a μ = n}) :
    durfeeRectDecompEquiv n a μ =
      (⟨rightArmDiag a μ.1, (colLen_zero_rightArmDiag_le a μ.1).trans_eq μ.2⟩,
       ⟨bottomLegDiag a μ.1, (rowLen_zero_bottomLegDiag_le a μ.1).trans (by rw [μ.2])⟩) := by rfl

@[simp] theorem durfeeRectDecompEquiv_symm_apply (n a : ℕ) (p : AtMostParts n × PartsLe (n + a)) :
    (durfeeRectDecompEquiv n a).symm p =
      ⟨ofDurfeeRectDecomp n a p.1 p.2, durfeeRectSide_ofDurfeeRectDecomp n a p.1 p.2⟩ := by rfl

theorem card_durfeeRectDecompEquiv_symm (n a : ℕ) (p : AtMostParts n × PartsLe (n + a)) :
    ((durfeeRectDecompEquiv n a).symm p).1.card = n * (n + a) + p.1.1.card + p.2.1.card :=
  card_ofDurfeeRectDecomp n a p.1 p.2

end GeneralizedDurfeeDecomp

/-! ### 3. Residual Diagram $R_a(\lambda)$, Generalized Rank Statistics `sqrank` and `rerank` -/

section ResidualAndRankStat

/-- Residual diagram $R_a(\mu) = \Psi^{(a)}_1(A_a(\mu))$ obtained from `rightArmDiag a μ`. -/
def residualDiag (a : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  (stripPsi₁ (durfeeRectSide a μ) a ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩).1

theorem residualDiag_def (a : ℕ) (μ : YoungDiagram) :
    residualDiag a μ =
      (stripPsi₁ (durfeeRectSide a μ) a ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩).1 :=
  by rfl

theorem colLen_zero_residualDiag_le (a : ℕ) (μ : YoungDiagram) :
    (residualDiag a μ).colLen 0 ≤ durfeeRectSide a μ :=
  (stripPsi₁ (durfeeRectSide a μ) a ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩).2.1

theorem rowLen_zero_residualDiag_le (a : ℕ) (μ : YoungDiagram) :
    (residualDiag a μ).rowLen 0 ≤ durfeeRectSide a μ + a :=
  (stripPsi₁ (durfeeRectSide a μ) a ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩).2.2

/-- Equivalence between the Section 7 definition $R_a(\mu) = \Psi^{(a)}_1(A_a(\mu))$ and the
Section 2 iterative stripping loop `stripRightmostLoop` (Section 7, line 1534). -/
theorem residualDiag_eq_stripRightmostLoop (a : ℕ) (μ : YoungDiagram) :
    residualDiag a μ = stripRightmostLoop (durfeeRectSide a μ) a (rightArmDiag a μ) :=
  stripPsi₁_val_eq_stripRightmostLoop (durfeeRectSide a μ) a
    ⟨rightArmDiag a μ, colLen_zero_rightArmDiag_le a μ⟩

/-- Residual diagram of `ofDurfeeRectDecomp n a α β` equals `(stripPsi₁ n a α).1`. -/
theorem residualDiag_ofDurfeeRectDecomp (n a : ℕ) (α : AtMostParts n) (β : PartsLe (n + a)) :
    residualDiag a (ofDurfeeRectDecomp n a α β) = (stripPsi₁ n a α).1 := by
  have hn : durfeeRectSide a (ofDurfeeRectDecomp n a α β) = n :=
    durfeeRectSide_ofDurfeeRectDecomp n a α β
  have harm : rightArmDiag a (ofDurfeeRectDecomp n a α β) = α.1 :=
    rightArmDiag_ofDurfeeRectDecomp n a α β
  have hcast : ∀ (m : ℕ) (h : m = n) (ν : AtMostParts m) (hν : ν.1 = α.1),
      (stripPsi₁ m a ν).1 = (stripPsi₁ n a α).1 := by
    rintro _ rfl ν hν; obtain rfl : ν = α := Subtype.ext hν; rfl
  rw [residualDiag_def]; exact hcast _ hn _ harm

/-- The generalized rank statistic $f^{(a)}(\mu) = \mathcal{E}_1(R_a(\mu); n_a(\mu))$. -/
def rankStat (a : ℕ) (μ : YoungDiagram) : ℕ :=
  frobeniusEps1 (residualDiag a μ) (durfeeRectSide a μ)

theorem rankStat_def (a : ℕ) (μ : YoungDiagram) :
    rankStat a μ = frobeniusEps1 (residualDiag a μ) (durfeeRectSide a μ) := by rfl

/-- `sqrank(μ)` = $f^{(0)}(\mu)$. -/
def sqrank (μ : YoungDiagram) : ℕ := rankStat 0 μ

theorem sqrank_def (μ : YoungDiagram) : sqrank μ = rankStat 0 μ := by rfl

/-- `rerank(μ)` = $f^{(1)}(\mu)$. -/
def rerank (μ : YoungDiagram) : ℕ := rankStat 1 μ

theorem rerank_def (μ : YoungDiagram) : rerank μ = rankStat 1 μ := by rfl

theorem rankStat_ofDurfeeRectDecomp (n a : ℕ) (α : AtMostParts n) (β : PartsLe (n + a)) :
    rankStat a (ofDurfeeRectDecomp n a α β) = frobeniusEps1 (stripPsi₁ n a α).1 n := by
  rw [rankStat_def, residualDiag_ofDurfeeRectDecomp, durfeeRectSide_ofDurfeeRectDecomp]

theorem rankStat_le_durfeeRectSide (a : ℕ) (μ : YoungDiagram) :
    rankStat a μ ≤ durfeeRectSide a μ :=
  frobeniusEps1_le_of_colLen_zero_le (colLen_zero_residualDiag_le a μ)

/-- Footnote 3: if $R_a(\mu) = \emptyset$, then $f^{(a)}(\mu) = n_a(\mu)$. -/
theorem rankStat_eq_of_residual_bot {a : ℕ} {μ : YoungDiagram} (h : residualDiag a μ = ⊥) :
    rankStat a μ = durfeeRectSide a μ := by
  rw [rankStat_def, h, frobeniusEps1_bot]

@[simp] theorem sqrank_bot : sqrank ⊥ = 0 := by
  have := rankStat_le_durfeeRectSide 0 ⊥; rw [durfeeRectSide_bot] at this; exact Nat.le_zero.mp this

@[simp] theorem rerank_bot : rerank ⊥ = 0 := by
  have := rankStat_le_durfeeRectSide 1 ⊥; rw [durfeeRectSide_bot] at this; exact Nat.le_zero.mp this

theorem rerank_eq_zero_of_rowLen_zero_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    rerank μ = 0 := by
  have hle := rankStat_le_durfeeRectSide 1 μ
  rw [durfeeRectSide_one_eq_zero_iff.mpr h] at hle; exact Nat.le_zero.mp hle

end ResidualAndRankStat

end Papers.arxiv_2412_19503
