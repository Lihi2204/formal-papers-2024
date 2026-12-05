module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_04984.OperatingDiagramsDO123

/-!
# Operating Diagrams for `r < 1 / 2`: Regions `J_{16}`–`J_{31}`, Disjointness, and `FigDO1`–`FigDO3`

Completes Proposition 5.2 (`\label{propstabstabDO1}` Items 1–3) for regions `\mathcal{J}_{16}`
through `\mathcal{J}_{31}` of Table 8, establishes the unified
indexed theorem `regionBehaviorJi_of_mem_DO123`, proves pairwise disjointness of all 32 regions
(`pairwise_disjoint_DO123`) via shared qualitative cell-tag API (`CellTag`, `cellHolds`,
`cellHolds_disjoint`), and proves unconditional threshold chains, `\phi_1 > 0` discharge lemmas, and
slice realizations on the parameter sets of Figures `FigDO1`, `FigDO2`, and `FigDO3`
(`arXiv:2408.04984v1`).

## Formalization Notes

None beyond the Table 8 boundary repairs documented in `OperatingDiagramsDO123`.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Proposition 5.2 for `\mathcal{J}_{16}`–`\mathcal{J}_{31}` -/

section RegionTheoremsDO123Slices

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
variable (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

/-- Region `\mathcal{J}_{16}` (`r < 1 / 2`) implies `regionBehaviorJ16`. -/
theorem regionBehaviorJ16_of_mem_DO123 (hop : op ∈ regionDO123_J16 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ16 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hDhi, hs12, hs1hi⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hD2s := lt_D2Star_of_lt_D1Star h₂ hr hD1s
  have hs11 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have hF21 := (propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)).1
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hb2.2.le,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inr ⟨hF21.trans hs12, hF22⟩)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (Or.inr hb1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_unstable_of h₁ h₂ hb1.1 ((min_le_right _ _).trans_lt hs12),
    e02_01_absent_of h₁ h₂ hb1.2.le,
    e01_11_stabilizable_of h₁ h₂ hs12 hb1.1 hs11 (by rw [← D1Max_def]; exact hD1m),
    e02_11_absent_of h₁ h₂ (Or.inr hb1.2.le),
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{17}` (`r < 1 / 2`) implies `regionBehaviorJ17`. -/
theorem regionBehaviorJ17_of_mem_DO123 (hop : op ∈ regionDO123_J17 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ17 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hDhi, hs11, hs1hi, hp1, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hF12 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hb := block_lt_D1Star_base (sc := sc) h₁ h₂ hr hDm1 hD1s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hF11.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hp1 ⟨hF11.trans hs11, hF12⟩,
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2, e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{18}` (`r < 1 / 2`) implies `regionBehaviorJ18`. -/
theorem regionBehaviorJ18_of_mem_DO123 (hop : op ∈ regionDO123_J18 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ18 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hDhi, hF12, hF22, hp1, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD2m := (lt_D2Star_of_lt_D1Star h₂ hr hD1s).trans_le (D2Star_le_D2Max h₂)
  have hs11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1
    (by rw [← D1Star_def]; exact hD1s)).2.trans hF12
  have hb := block_lt_D1Star_base (sc := sc) h₁ h₂ hr hDm1 hD1s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inr ⟨hp1, hp2⟩),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2, e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{19}` (`r < 1 / 2`) implies `regionBehaviorJ19`. -/
theorem regionBehaviorJ19_of_mem_DO123 (hop : op ∈ regionDO123_J19 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ19 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hDhi, hF12, hF22, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD2s := lt_D2Star_of_lt_D1Star h₂ hr hD1s
  have hD2m := hD2s.trans_le (D2Star_le_D2Max h₂)
  have hs11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1
    (by rw [← D1Star_def]; exact hD1s)).2.trans hF12
  have hp1 := lem2D_phi1_pos (sc := sc) h₁ hs11 (btwn_lambda2Two_of_lt_D2Star h₂ hD2s).1
  have hb := block_lt_D1Star_base (sc := sc) h₁ h₂ hr hDm1 hD1s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2, e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{20}` (`r < 1 / 2`) implies `regionBehaviorJ20`. -/
theorem regionBehaviorJ20_of_mem_DO123 (hop : op ∈ regionDO123_J20 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ20 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hDhi, hmax⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hD2s := lt_D2Star_of_lt_D1Star h₂ hr hD1s
  have hD2m := hD2s.trans_le (D2Star_le_D2Max h₂)
  have hF12 := (le_max_left _ _).trans_lt hmax
  have hF22 := (le_max_right _ _).trans_lt hmax
  have hs11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1
    (by rw [← D1Star_def]; exact hD1s)).2.trans hF12
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr
    (hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans hs11
  have hp1 := lem2D_phi1_pos (sc := sc) h₁ hs11 (btwn_lambda2Two_of_lt_D2Star h₂ hD2s).1
  have hp2 := zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22
  have hb := block_lt_D1Star_base (sc := sc) h₁ h₂ hr hDm1 hD1s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2, e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{21}` (`r < 1 / 2`) implies `regionBehaviorJ21`. -/
theorem regionBehaviorJ21_of_mem_DO123 (hop : op ∈ regionDO123_J21 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ21 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, hDhi, hs11, hs1hi, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hF12 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hp1 := lem2D_phi1_pos (sc := sc) h₁ hs11
    (btwn_lambda2Two_of_lt_D2Star h₂ (lt_D2Star_of_lt_D1Star h₂ hr hD1s)).1
  have hb := block_lt_D1Star_base (sc := sc) h₁ h₂ hr hDm1 hD1s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hF11.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hp1 ⟨hF11.trans hs11, hF12⟩,
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2, e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{22}` (`r < 1 / 2`) implies `regionBehaviorJ22`. -/
theorem regionBehaviorJ22_of_mem_DO123 (hop : op ∈ regionDO123_J22 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ22 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, hDhi, hmax, hF12⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hs11 := (le_max_left _ _).trans_lt hmax
  have hF22 := (le_max_right _ _).trans_lt hmax
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr (hDm1.trans (r1_mul_lt_r2_mul h₁ hr))).trans hs11
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hp1 := lem2D_phi1_pos (sc := sc) h₁ hs11
    (btwn_lambda2Two_of_lt_D2Star h₂ (lt_D2Star_of_lt_D1Star h₂ hr hD1s)).1
  have hp2 := zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22
  have hb := block_lt_D1Star_base (sc := sc) h₁ h₂ hr hDm1 hD1s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hF11.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hp1 ⟨hF11.trans hs11, hF12⟩,
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2, e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{23}` (`r < 1 / 2`) implies `regionBehaviorJ23`. -/
theorem regionBehaviorJ23_of_mem_DO123 (hop : op ∈ regionDO123_J23 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ23 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, hDhi, hF22, hs11⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hD2s := lt_D2Star_of_lt_D1Star h₂ hr hD1s
  have hcurv2 := propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)
  have hs12 := hcurv2.2.trans hF22
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hb2.2.le,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hcurv2.1.trans hs12)) (Or.inr hb1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_unstable_of h₁ h₂ hb1.1 ((min_le_right _ _).trans_lt hs12),
    e02_01_absent_of h₁ h₂ hb1.2.le,
    e01_11_stabilizable_of h₁ h₂ hs12 hb1.1 hs11 (by rw [← D1Max_def]; exact hD1m),
    e02_11_absent_of h₁ h₂ (Or.inr hb1.2.le),
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{24}` (`r < 1 / 2`) implies `regionBehaviorJ24`. -/
theorem regionBehaviorJ24_of_mem_DO123 (hop : op ∈ regionDO123_J24 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ24 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨_, hs2, ⟨hD1s, hDhi⟩, hl22_2, hmax, hs11⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs12 := (le_max_left _ _).trans_lt hmax
  have hF22 := (le_max_right _ _).trans_lt hmax
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hl21_1 := lambda21One_lt_of_s2m_lt h₂ hs2 hD1m.le
  have hl22_1 := lambda22One_lt_of_s2m_lt_of_D1Star_lt h₂ hs2 hD1s hD1m.le
  have hF21 := F21_lt_lambda1Two_of_lt (sc := sc) h₁ hDm2 hl21_2
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hl21_2 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hl22_2,
    e00_10_les_of h₁ h₂ hs12 hs11 (Or.inr hl22_1) (Or.inr (Or.inr hF22)),
    e00_11_les_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (by rw [← D2Max_def]; exact hD2m) hs11
      (Or.inr hl22_1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_unstable_of h₁ h₂ hl21_1 ((min_le_right _ _).trans_lt hs12),
    e02_01_unstable_of h₁ h₂ hl22_1,
    e01_11_stabilizable_of h₁ h₂ hs12 hl21_1 hs11 (by rw [← D1Max_def]; exact hD1m),
    e02_11_unstable_of h₁ h₂ hs12 hl22_1,
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{25}` (`r < 1 / 2`, `S_2^{in} < S_2^m`) implies `regionBehaviorJ25`. -/
theorem regionBehaviorJ25_of_mem_DO123 (hop : op ∈ regionDO123_J25 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ25 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD2s, hDhi⟩, hF21, hs1hi⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hD2m := hDhi.trans_le (min_le_right _ _)
  have hs11 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hs12 := (propPositionCurv_two_gt_lt (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm2, by rw [← D2Max_def]; exact hD2m⟩)
    (by rw [← D2Star_def]; exact hD2s) hs2).1.trans hF21
  have h21_2 := lt_lambda21Two_of_s2In_lt_of_D2Star_lt h₂ hs2 hD2s
  have h21_1 := lt_lambda21One_of_s2In_lt_of_D1Star_lt h₂ hs2 (D1Star_lt_of_D2Star_lt h₂ hr hD2s)
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_absent_of h₁ h₂ h21_2.le,
    e00_02_absent_of h₁ h₂ (h21_2.le.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inr ⟨hF21, hF22⟩)),
    e00_11_les_of h₁ h₂ (max_lt hs12 hF21) (by rw [← D2Max_def]; exact hD2m) hs11 (Or.inl h21_1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_{26}` (`r < 1 / 2`, `S_2^{in} < S_2^m`) implies `regionBehaviorJ26`. -/
theorem regionBehaviorJ26_of_mem_DO123 (hop : op ∈ regionDO123_J26 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ26 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD2s, hDhi⟩, hF22, hs11⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hD2m := hDhi.trans_le (min_le_right _ _)
  have hcurv2 := propPositionCurv_two_gt_lt (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm2, by rw [← D2Max_def]; exact hD2m⟩)
    (by rw [← D2Star_def]; exact hD2s) hs2
  have hF21 := hcurv2.2.trans hF22
  have hs12 := hcurv2.1.trans hF21
  have h21_2 := lt_lambda21Two_of_s2In_lt_of_D2Star_lt h₂ hs2 hD2s
  have h21_1 := lt_lambda21One_of_s2In_lt_of_D1Star_lt h₂ hs2 (D1Star_lt_of_D2Star_lt h₂ hr hD2s)
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_absent_of h₁ h₂ h21_2.le,
    e00_02_absent_of h₁ h₂ (h21_2.le.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_les_of h₁ h₂ hs12 hs11 (Or.inl h21_1) (Or.inr (Or.inr hF22)),
    e00_11_les_of h₁ h₂ (max_lt hs12 hF21) (by rw [← D2Max_def]; exact hD2m) hs11 (Or.inl h21_1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

private lemma block_DO3_gt_F12 (hr : op.r < 1 / 2) (hs2 : op.s2In < s₂m)
    (hD1s : D1Star op μ₂ < op.D)
    (hDhi : op.D < min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Star op μ₂)))
    (hF12 : F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)) :
    op.D < op.r₁ * m₁ ∧ op.D < D1Max op μ₂ s₂m ∧ op.D < D2Star op μ₂ ∧
      F11 sc op μ₁ μ₂ m₁ s₂m < F12 sc op μ₁ μ₂ m₁ s₂m ∧
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
      (E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
        E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
        E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
        E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
        E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m) := by
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2s := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcurv1 := propPositionCurv_one_gt_lt (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm1, by rw [← D1Max_def]; exact hD1m⟩)
    (by rw [← D1Star_def]; exact hD1s) hs2
  have hF11 := hcurv1.2.trans hF12
  have hs11 := hcurv1.1.trans hF11
  exact ⟨hDm1, hD1m, hD2s, hcurv1.2, hs11, block_DO3_base (sc := sc) h₁ h₂ hr hs2 hD1s hDm1
    hD2s hs11⟩

/-- Region `\mathcal{J}_{27}` (`r < 1 / 2`, `S_2^{in} < S_2^m`) implies `regionBehaviorJ27`. -/
theorem regionBehaviorJ27_of_mem_DO123 (hop : op ∈ regionDO123_J27 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ27 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hmax⟩
  have hF12 := (le_max_left _ _).trans_lt hmax
  have hF22 := (le_max_right _ _).trans_lt hmax
  obtain ⟨hDm1, hD1m, hD2s, hF112, hs11, hb⟩ :=
    block_DO3_gt_F12 h₁ h₂ hr hs2 hD1s hDhi hF12
  have hD2m := hD2s.trans_le (D2Star_le_D2Max h₂)
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr (hDm1.trans (r1_mul_lt_r2_mul h₁ hr))).trans hs11
  have hp1 := lem2D_phi1_pos (sc := sc) h₁ hs11 (btwn_lambda2Two_of_lt_D2Star h₂ hD2s).1
  have hp2 := zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hs11 hp2, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF112.trans hF12)) (by rw [← D1Max_def]; exact hD1m),
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{28}` (`r < 1 / 2`, `S_2^{in} < S_2^m`, repaired `\mathcal{E}_{02}^{01}`
and `\mathcal{E}_{02}^{11}`) implies `regionBehaviorJ28`. -/
theorem regionBehaviorJ28_of_mem_DO123 (hop : op ∈ regionDO123_J28 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ28 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hF12, hF22, hp1, hp2⟩
  obtain ⟨_, hD1m, hD2s, hF112, hs11, hb⟩ := block_DO3_gt_F12 h₁ h₂ hr hs2 hD1s hDhi hF12
  have hD2m := hD2s.trans_le (D2Star_le_D2Max h₂)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hs11 hp2, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF112.trans hF12)) (by rw [← D1Max_def]; exact hD1m),
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{29}` (`r < 1 / 2`, `S_2^{in} < S_2^m`) implies `regionBehaviorJ29`. -/
theorem regionBehaviorJ29_of_mem_DO123 (hop : op ∈ regionDO123_J29 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ29 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hF12, hF22, hp1, hp2⟩
  obtain ⟨_, hD1m, hD2s, hF112, hs11, hb⟩ := block_DO3_gt_F12 h₁ h₂ hr hs2 hD1s hDhi hF12
  have hD2m := hD2s.trans_le (D2Star_le_D2Max h₂)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inr ⟨hp1, hp2⟩),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le), hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF112.trans hF12)) (by rw [← D1Max_def]; exact hD1m),
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{30}` (`r < 1 / 2`, `S_2^{in} < S_2^m`) implies `regionBehaviorJ30`. -/
theorem regionBehaviorJ30_of_mem_DO123 (hop : op ∈ regionDO123_J30 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ30 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hF11, hs1hi, hp1, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2s := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hF12 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hs11 := (propPositionCurv_one_gt_lt (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm1, by rw [← D1Max_def]; exact hD1m⟩)
    (by rw [← D1Star_def]; exact hD1s) hs2).1.trans hF11
  have hb := block_DO3_base (sc := sc) h₁ h₂ hr hs2 hD1s hDm1 hD2s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hF11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hp1 ⟨hF11, hF12⟩,
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le), hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 hF11) (by rw [← D1Max_def]; exact hD1m),
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{31}` (`r < 1 / 2`, `S_2^{in} < S_2^m`, repaired Tan `\mathcal{E}_{10}^{10}`
unstable) implies `regionBehaviorJ31`. -/
theorem regionBehaviorJ31_of_mem_DO123 (hop : op ∈ regionDO123_J31 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ31 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hs11, hs1hi, hp1, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2s := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hD2m := hD2s.trans_le (D2Star_le_D2Max h₂)
  have hF11 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hF12 := hF11.trans (propPositionCurv_one_gt_lt (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm1, by rw [← D1Max_def]; exact hD1m⟩)
    (by rw [← D1Star_def]; exact hD1s) hs2).2
  have hb := block_DO3_base (sc := sc) h₁ h₂ hr hs2 hD1s hDm1 hD2s hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inr ⟨hp1, hp2⟩),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inl hF11)),
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le), hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2, e11_11_absent_of h₁ h₂ (le_max_of_le_right hF11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Unified **Proposition 5.2 (`\label{propstabstabDO1}` Items 1–3)**: every operating point
inside `regionDO123 i` (`0 ≤ i < 32`) realizes `regionBehaviorJi i`. -/
theorem regionBehaviorJi_of_mem_DO123 {i : ℕ} (hi : i < 32)
    (hop : op ∈ regionDO123 sc μ₁ μ₂ m₁ s₂m i) :
    regionBehaviorJi sc op μ₁ μ₂ m₁ s₂m ⟨i, by omega⟩ := by
  interval_cases i
  · exact regionBehaviorJ0_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ1_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ2_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ3_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ4_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ5_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ6_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ7_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ8_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ9_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ10_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ11_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ12_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ13_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ14_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ15_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ16_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ17_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ18_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ19_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ20_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ21_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ22_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ23_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ24_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ25_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ26_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ27_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ28_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ29_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ30_of_mem_DO123 h₁ h₂ hop
  · exact regionBehaviorJ31_of_mem_DO123 h₁ h₂ hop

end RegionTheoremsDO123Slices

/-! ## 2. Shared Cell-Tag Disjointness API and Pairwise Disjointness on `DO123` -/

/-- Qualitative steady-state cell status tag matching Table 6. -/
inductive CellTag where
  | absent
  | les
  | unstable
  | stab
  deriving DecidableEq

/-- Two tags at the same cell are incompatible when one asserts absence and the other asserts
existence, or when one asserts `LES` and the other asserts `Unstable`. -/
def cellIncompatible : CellTag → CellTag → Bool
  | .absent, .absent => false
  | .absent, _ => true
  | _, .absent => true
  | .les, .unstable => true
  | .unstable, .les => true
  | _, _ => false

private lemma cellIncompatible_symm (t₁ t₂ : CellTag) :
    cellIncompatible t₁ t₂ = cellIncompatible t₂ t₁ := by
  cases t₁ <;> cases t₂ <;> rfl

/-- Interpretation of a `CellTag` at steady-state cell `c : Fin 15`. -/
def cellHolds (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ)
    (c : Fin 15) (t : CellTag) : Prop :=
  match c.val, t with
  | 0, .les => E00_00_LES sc op μ₁ μ₂
  | 0, .unstable => E00_00_Unstable sc op μ₁ μ₂
  | 1, .absent => E00_01_Absent sc op μ₁ μ₂ s₂m
  | 1, .les => E00_01_LES sc op μ₁ μ₂ s₂m
  | 1, .unstable => E00_01_Unstable sc op μ₁ μ₂ s₂m
  | 2, .absent => E00_02_Absent sc op μ₁ μ₂ s₂m
  | 2, .unstable => E00_02_Unstable sc op μ₁ μ₂ s₂m
  | 3, .absent => E00_10_Absent sc op μ₁ μ₂ m₁
  | 3, .les => E00_10_LES sc op μ₁ μ₂ m₁
  | 3, .unstable => E00_10_Unstable sc op μ₁ μ₂ m₁
  | 4, .absent => E00_11_Absent sc op μ₁ μ₂ m₁ s₂m
  | 4, .les => E00_11_LES sc op μ₁ μ₂ m₁ s₂m
  | 4, .unstable => E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m
  | 5, .absent => E00_12_Absent sc op μ₁ μ₂ m₁ s₂m
  | 5, .unstable => E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m
  | 6, .absent => E10_10_Absent sc op μ₁ μ₂ m₁
  | 6, .les => E10_10_LES sc op μ₁ μ₂ m₁
  | 6, .unstable => E10_10_Unstable sc op μ₁ μ₂ m₁
  | 7, .absent => E10_11_Absent sc op μ₁ μ₂ m₁ s₂m
  | 7, .les => E10_11_LES sc op μ₁ μ₂ m₁ s₂m
  | 7, .unstable => E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m
  | 8, .absent => E10_12_Absent sc op μ₁ μ₂ m₁ s₂m
  | 8, .unstable => E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m
  | 9, .absent => E01_01_Absent sc op μ₁ μ₂ s₂m
  | 9, .les => E01_01_LES sc op μ₁ μ₂ s₂m
  | 9, .unstable => E01_01_Unstable sc op μ₁ μ₂ s₂m
  | 10, .absent => E02_01_Absent sc op μ₁ μ₂ s₂m
  | 10, .unstable => E02_01_Unstable sc op μ₁ μ₂ s₂m
  | 11, .absent => E01_11_Absent sc op μ₁ μ₂ m₁ s₂m
  | 11, .unstable => E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m
  | 11, .stab => E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m
  | 12, .absent => E02_11_Absent sc op μ₁ μ₂ m₁ s₂m
  | 12, .unstable => E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m
  | 13, .absent => E11_11_Absent sc op μ₁ μ₂ m₁ s₂m
  | 13, .stab => E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m
  | 14, .absent => E12_11_Absent sc op μ₁ μ₂ m₁ s₂m
  | 14, .unstable => E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m
  | _, _ => False

/-- 15-cell conjunction matching the exact structure of `regionBehaviorJ*`. -/
def tupleHolds (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ)
    (row : Array CellTag) (hsize : row.size = 15) : Prop :=
  cellHolds sc op μ₁ μ₂ m₁ s₂m 0 (row[0]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 1 (row[1]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 2 (row[2]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 3 (row[3]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 4 (row[4]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 5 (row[5]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 6 (row[6]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 7 (row[7]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 8 (row[8]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 9 (row[9]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 10 (row[10]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 11 (row[11]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 12 (row[12]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 13 (row[13]'(by omega)) ∧
    cellHolds sc op μ₁ μ₂ m₁ s₂m 14 (row[14]'(by omega))

/-- Project cell `c : Fin 15` out of `tupleHolds`. -/
theorem cellHolds_of_tupleHolds {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} {row : Array CellTag} {hsize : row.size = 15}
    (ht : tupleHolds sc op μ₁ μ₂ m₁ s₂m row hsize) (c : Fin 15) :
    cellHolds sc op μ₁ μ₂ m₁ s₂m c (row[c.val]'(by omega)) := by
  rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rcases c with ⟨cv, hcv⟩
  interval_cases cv
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14

private lemma cellHolds_disjoint_directed {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} {c : Fin 15} {t₁ t₂ : CellTag}
    (h12 : (t₁ = .absent ∧ t₂ = .les) ∨ (t₁ = .absent ∧ t₂ = .unstable) ∨
      (t₁ = .absent ∧ t₂ = .stab) ∨ (t₁ = .les ∧ t₂ = .unstable))
    (hc1 : cellHolds sc op μ₁ μ₂ m₁ s₂m c t₁)
    (hc2 : cellHolds sc op μ₁ μ₂ m₁ s₂m c t₂) : False := by
  rcases c with ⟨cv, hcv⟩
  simp only [cellHolds] at hc1 hc2
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases cv
    · exact hc1
    · exact hc1 ⟨hc2.1, hc2.2.1⟩
    · exact hc2
    · exact hc1 ⟨hc2.1, hc2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩
    · exact hc2
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1⟩
    · exact hc2
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
  · interval_cases cv
    · exact hc1
    · exact hc1 ⟨hc2.1, hc2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1⟩
    · exact hc1 ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩
    · exact hc1 hc2.1
    · exact hc1 hc2.1
    · exact hc1 hc2.1
    · exact hc2
    · exact hc1 hc2.1
  · interval_cases cv
    · exact hc1
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc2
    · exact hc1 hc2.1
    · exact hc2
    · exact hc1 hc2.1
    · exact hc2
  · interval_cases cv
    · exact not_isBranchLES_and_isBranchUnstable ⟨hc1.2, hc2.2⟩
    · exact not_isBranchLES_and_isBranchUnstable ⟨hc1.2.2, hc2.2.2⟩
    · exact hc1
    · exact not_isBranchLES_and_isBranchUnstable ⟨hc1.2.2, hc2.2.2⟩
    · exact not_isBranchLES_and_isBranchUnstable ⟨hc1.2.2.2, hc2.2.2.2⟩
    · exact hc1
    · exact not_isBranchLES_and_isBranchUnstable ⟨hc1.2.2.2, hc2.2.2.2⟩
    · exact not_isBranchLES_and_isBranchUnstable ⟨hc1.2.2.2.2, hc2.2.2.2.2⟩
    · exact hc1
    · exact not_isBranchLES_and_isBranchUnstable ⟨hc1.2.2.2, hc2.2.2.2⟩
    · exact hc1
    · exact hc1
    · exact hc1
    · exact hc1
    · exact hc1

/-- Two incompatible `CellTag` hypotheses at the same steady-state cell are disjoint. -/
theorem cellHolds_disjoint {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} {c : Fin 15} {t₁ t₂ : CellTag} (hin : cellIncompatible t₁ t₂ = true)
    (hc1 : cellHolds sc op μ₁ μ₂ m₁ s₂m c t₁)
    (hc2 : cellHolds sc op μ₁ μ₂ m₁ s₂m c t₂) : False := by
  rcases (by cases t₁ <;> cases t₂ <;> simp_all [cellIncompatible] :
      ((t₁ = .absent ∧ t₂ = .les) ∨ (t₁ = .absent ∧ t₂ = .unstable) ∨
        (t₁ = .absent ∧ t₂ = .stab) ∨ (t₁ = .les ∧ t₂ = .unstable)) ∨
      ((t₂ = .absent ∧ t₁ = .les) ∨ (t₂ = .absent ∧ t₁ = .unstable) ∨
        (t₂ = .absent ∧ t₁ = .stab) ∨ (t₂ = .les ∧ t₁ = .unstable))) with h | h
  · exact cellHolds_disjoint_directed h hc1 hc2
  · exact cellHolds_disjoint_directed h hc2 hc1

private def rowDO123Tag (i : Fin 32) : Array CellTag :=
  match i.val with
  | 0 => #[.les, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent]
  | 1 => #[.unstable, .absent, .absent, .les, .absent, .absent, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent]
  | 2 => #[.unstable, .unstable, .unstable, .les, .les, .unstable, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent, .absent]
  | 3 => #[.les, .les, .unstable, .absent, .absent, .absent, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent]
  | 4 => #[.unstable, .les, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent]
  | 5 => #[.unstable, .unstable, .absent, .unstable, .les, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent, .absent]
  | 6 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .les, .absent,
      .absent, .absent, .absent, .absent, .absent, .absent]
  | 7 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .les, .les, .unstable,
      .absent, .absent, .absent, .absent, .absent, .absent]
  | 8 => #[.unstable, .unstable, .absent, .les, .les, .unstable, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent, .absent]
  | 9 => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .les, .les, .unstable,
      .absent, .absent, .absent, .absent, .absent, .absent]
  | 10 => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .les, .les, .unstable,
      .unstable, .unstable, .unstable, .unstable, .stab, .unstable]
  | 11 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .les, .les, .unstable,
      .unstable, .unstable, .unstable, .unstable, .stab, .unstable]
  | 12 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .les, .absent,
      .unstable, .unstable, .unstable, .unstable, .stab, .unstable]
  | 13 => #[.unstable, .unstable, .absent, .unstable, .les, .absent, .absent, .absent, .absent,
      .unstable, .unstable, .stab, .unstable, .absent, .absent]
  | 14 => #[.unstable, .les, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .les,
      .unstable, .absent, .absent, .absent, .absent]
  | 15 => #[.unstable, .unstable, .absent, .absent, .absent, .absent, .absent, .absent, .absent,
      .les, .absent, .absent, .absent, .absent, .absent]
  | 16 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .absent, .absent, .absent,
      .unstable, .absent, .stab, .absent, .absent, .absent]
  | 17 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .unstable,
      .absent, .unstable, .absent, .unstable, .absent, .stab, .absent]
  | 18 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .les, .absent,
      .unstable, .absent, .unstable, .absent, .stab, .unstable]
  | 19 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .les, .les, .unstable,
      .unstable, .absent, .unstable, .absent, .stab, .unstable]
  | 20 => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .les, .les, .unstable,
      .unstable, .absent, .unstable, .absent, .stab, .unstable]
  | 21 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .unstable,
      .unstable, .unstable, .absent, .unstable, .absent, .stab, .absent]
  | 22 => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .unstable, .unstable,
      .unstable, .unstable, .absent, .unstable, .absent, .stab, .absent]
  | 23 => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .absent, .absent,
      .absent, .unstable, .absent, .stab, .absent, .absent, .absent]
  | 24 => #[.unstable, .unstable, .absent, .les, .les, .unstable, .absent, .absent, .absent,
      .unstable, .unstable, .stab, .unstable, .absent, .absent]
  | 25 => #[.unstable, .absent, .absent, .unstable, .les, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent, .absent]
  | 26 => #[.unstable, .absent, .absent, .les, .les, .unstable, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent]
  | 27 => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .les, .les, .unstable,
      .absent, .absent, .absent, .absent, .stab, .unstable]
  | 28 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .les, .les, .unstable,
      .absent, .absent, .absent, .absent, .stab, .unstable]
  | 29 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .les, .absent,
      .absent, .absent, .absent, .absent, .stab, .unstable]
  | 30 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .unstable,
      .absent, .absent, .absent, .absent, .absent, .stab, .absent]
  | _ => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .les, .absent,
      .absent, .absent, .absent, .absent, .absent, .absent]

private lemma rowDO123Tag_size : ∀ i : Fin 32, (rowDO123Tag i).size = 15 := by decide

private lemma rowDO123Tag_sound {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (i : Fin 32)
    (hb : regionBehaviorJi sc op μ₁ μ₂ m₁ s₂m ⟨i.val, by omega⟩) :
    tupleHolds sc op μ₁ μ₂ m₁ s₂m (rowDO123Tag i) (rowDO123Tag_size i) := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv <;> exact hb

private lemma rowDO123Tag_incompat :
    ∀ (i j : Fin 32), i ≠ j → ¬ (i.val = 6 ∧ j.val = 31) → ¬ (i.val = 31 ∧ j.val = 6) →
      ∃ c : Fin 15, cellIncompatible
        ((rowDO123Tag i)[c.val]'(by simp [rowDO123Tag_size]))
        ((rowDO123Tag j)[c.val]'(by simp [rowDO123Tag_size])) = true := by
  decide

/-- **Pairwise disjointness** of all 32 explicit region sets `regionDO123 0`..`regionDO123 31`
of Table 8. -/
theorem pairwise_disjoint_DO123 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {i j : ℕ} (hi : i < 32) (hj : j < 32) (hne : i ≠ j)
    (h1 : op ∈ regionDO123 sc μ₁ μ₂ m₁ s₂m i)
    (h2 : op ∈ regionDO123 sc μ₁ μ₂ m₁ s₂m j) : False := by
  by_cases h631 : (i = 6 ∧ j = 31) ∨ (i = 31 ∧ j = 6)
  · rcases h631 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.2.1.1.asymm (h2.2.2.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · exact h2.2.1.1.asymm (h1.2.2.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · have hfi : (⟨i, hi⟩ : Fin 32) ≠ ⟨j, hj⟩ := fun h ↦ hne (congrArg Fin.val h)
    have h6 : ¬ (i = 6 ∧ j = 31) := fun h ↦ h631 (Or.inl h)
    have h31 : ¬ (i = 31 ∧ j = 6) := fun h ↦ h631 (Or.inr h)
    obtain ⟨c, hc⟩ := rowDO123Tag_incompat ⟨i, hi⟩ ⟨j, hj⟩ hfi h6 h31
    have ht1 := rowDO123Tag_sound ⟨i, hi⟩ (regionBehaviorJi_of_mem_DO123 h₁ h₂ hi h1)
    have ht2 := rowDO123Tag_sound ⟨j, hj⟩ (regionBehaviorJi_of_mem_DO123 h₁ h₂ hj h2)
    exact cellHolds_disjoint hc (cellHolds_of_tupleHolds ht1 c) (cellHolds_of_tupleHolds ht2 c)

/-! ## 3. Tabulated Benchmark Slices (`FigDO1`, `FigDO2`, `FigDO3`) -/

/-- Tight rational bounds `535 / 1000 < \mu_2(S_2^m) < 536 / 1000` for tabulated Haldane
kinetics. -/
theorem tabHaldane_peak_bounds :
    (535 / 1000 : ℝ) < tabHaldane tabHaldanePeak ∧ tabHaldane tabHaldanePeak < 536 / 1000 := by
  have hp_pos : 0 < tabHaldanePeak := haldanePeak_pos (by norm_num) (by norm_num)
  have hp_sq : tabHaldanePeak ^ 2 = (928 / 100 : ℝ) * 256 :=
    haldanePeak_sq (by norm_num) (by norm_num)
  have hp_tight : (487 / 10 : ℝ) < tabHaldanePeak ∧ tabHaldanePeak < 488 / 10 :=
    ⟨by nlinarith, by nlinarith⟩
  have hval : tabHaldane tabHaldanePeak =
      (74 / 100 : ℝ) * tabHaldanePeak / (1856 / 100 + tabHaldanePeak) := by
    rw [tabHaldane_def, haldaneGrowth_def, div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [hp_sq]
  rw [hval]
  refine ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

/-- Rational bounds `449 / 1000 < \mu_2(150) < 450 / 1000` for tabulated Haldane kinetics. -/
theorem tabHaldane_150_bounds :
    (449 / 1000 : ℝ) < tabHaldane 150 ∧ tabHaldane 150 < 450 / 1000 := by
  rw [tabHaldane_def, haldaneGrowth_def]; constructor <;> norm_num

private lemma tabHaldane_10_bounds :
    (376 / 1000 : ℝ) < tabHaldane 10 ∧ tabHaldane 10 < 377 / 1000 := by
  rw [tabHaldane_def, haldaneGrowth_def]; constructor <;> norm_num

/-- **Figure `FigDO1` (`r = 1/3`, `S₂^{in} = 150`, `m₁ = 0.6`, Case 1)**: exact critical dilution
rate ordering, `\phi_1 > 0` discharge on `D ≤ D_2^m`, realized behaviors for all 21 regions
`\mathcal{J}_0`–`\mathcal{J}_{20}`, and pairwise disjointness. -/
theorem propstabstabDO1_item1_figDO1 {op : SerialOpParams}
    (hr : op.r = 1 / 3) (hs2 : op.s2In = 150) :
    IsCase1 tabHaldane (6 / 10) tabHaldanePeak ∧
      tabHaldanePeak < op.s2In ∧
      D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak ∧
      D1Max op tabHaldane tabHaldanePeak < op.r₁ * (6 / 10) ∧
      op.r₁ * (6 / 10) < D2Star op tabHaldane ∧
      D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak ∧
      D2Max op tabHaldane tabHaldanePeak < op.r₂ * (6 / 10) ∧
      (op.D ≤ D2Max op tabHaldane tabHaldanePeak →
        lambda1One op tabMonod06 (6 / 10) < (op.s1In : WithTop ℝ) →
        (0 : WithBot ℝ) < phi1 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) ∧
      (∀ i : Fin 21,
        op ∈ regionDO123 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak i.val →
        regionBehaviorJi tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
          ⟨i.val, by omega⟩) ∧
      (∀ i j : Fin 21, i ≠ j →
        op ∈ regionDO123 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak i.val →
        op ∈ regionDO123 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak j.val →
        False) := by
  have hc1 := isCase1_tabHaldane_tabMonod06
  have hs2m : tabHaldanePeak < op.s2In := by linarith [tabHaldanePeak_bounds.2]
  have hp := tabHaldane_peak_bounds
  have h150 := tabHaldane_150_bounds
  have hr1 : op.r₁ = 1 / 3 := by rw [op.r₁_def, hr]
  have hr2 : op.r₂ = 2 / 3 := by rw [op.r₂_def, hr]; norm_num
  have hD1s : D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak := by
    rw [D1Star_def, D1Max_def, hr1, hs2]; linarith
  have hD1m : D1Max op tabHaldane tabHaldanePeak < op.r₁ * (6 / 10) := by
    rw [D1Max_def, hr1]; linarith
  have hm1 : op.r₁ * (6 / 10) < D2Star op tabHaldane := by
    rw [D2Star_def, hr1, hr2, hs2]; linarith
  have hD2s : D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak := by
    rw [D2Star_def, D2Max_def, hr2, hs2]; linarith
  have hD2m : D2Max op tabHaldane tabHaldanePeak < op.r₂ * (6 / 10) := by
    rw [D2Max_def, hr2]; linarith
  refine ⟨hc1, hs2m, hD1s, hD1m, hm1, hD2s, hD2m,
    fun hD hl1 ↦ lemr3_phi1_pos tabMonod06_isMono tabHaldane_isInhibited hl1
      (by rw [← D2Max_def]; exact hD) hs2m,
    fun i hi ↦ regionBehaviorJi_of_mem_DO123 tabMonod06_isMono tabHaldane_isInhibited
      (by omega) hi,
    fun i j hne hi hj ↦ pairwise_disjoint_DO123 tabMonod06_isMono tabHaldane_isInhibited
      (by omega) (by omega) (fun h ↦ hne (Fin.ext h)) hi hj⟩

/-- Region indices `(0, 3..5, 8, 13..24)` occurring in `FigDO2`. -/
def figDO2Index (k : Fin 17) : Fin 32 :=
  match k.val with
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 8 | 5 => 13 | 6 => 14 | 7 => 15 | 8 => 16
  | 9 => 17 | 10 => 18 | 11 => 19 | 12 => 20 | 13 => 21 | 14 => 22 | 15 => 23 | _ => 24

/-- Region indices `(0, 1, 4..9, 15..20, 25..31)` occurring in `FigDO3`. -/
def figDO3Index (k : Fin 21) : Fin 32 :=
  match k.val with
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 15
  | 9 => 16 | 10 => 17 | 11 => 18 | 12 => 19 | 13 => 20 | 14 => 25 | 15 => 26 | 16 => 27
  | 17 => 28 | 18 => 29 | 19 => 30 | _ => 31

/-- **Figure `FigDO2` (`r = 1/3`, `S₂^{in} = 150`, `m₁ = 0.3`, Case 2)**: exact critical dilution
rate ordering, `\phi_1 > 0` discharge on `D < r_1 m_1`, and realized disjoint behaviors for all 17
regions `i ∈ {0, 3..5, 8, 13..24}`. -/
theorem propstabstabDO1_item2_figDO2 {op : SerialOpParams}
    (hr : op.r = 1 / 3) (hs2 : op.s2In = 150) :
    IsCase2 op tabHaldane (3 / 10) ∧
      tabHaldanePeak < op.s2In ∧
      op.r₁ * (3 / 10) < D1Star op tabHaldane ∧
      D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak ∧
      D1Max op tabHaldane tabHaldanePeak < op.r₂ * (3 / 10) ∧
      op.r₂ * (3 / 10) < D2Star op tabHaldane ∧
      D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak ∧
      (lambda1One op tabMonod03 (3 / 10) < (op.s1In : WithTop ℝ) →
        (0 : WithBot ℝ) < phi1 tabStoich op tabMonod03 tabHaldane (3 / 10) tabHaldanePeak) ∧
      (∀ k : Fin 17,
        op ∈ regionDO123 tabStoich tabMonod03 tabHaldane (3 / 10) tabHaldanePeak
          (figDO2Index k).val →
        regionBehaviorJi tabStoich op tabMonod03 tabHaldane (3 / 10) tabHaldanePeak
          ⟨(figDO2Index k).val, by omega⟩) ∧
      (∀ k₁ k₂ : Fin 17, k₁ ≠ k₂ →
        op ∈ regionDO123 tabStoich tabMonod03 tabHaldane (3 / 10) tabHaldanePeak
          (figDO2Index k₁).val →
        op ∈ regionDO123 tabStoich tabMonod03 tabHaldane (3 / 10) tabHaldanePeak
          (figDO2Index k₂).val → False) := by
  have hc2 := isCase2_tabHaldane_tabMonod03 hs2
  have hs2m : tabHaldanePeak < op.s2In := by linarith [tabHaldanePeak_bounds.2]
  have hp := tabHaldane_peak_bounds
  have h150 := tabHaldane_150_bounds
  have hr1 : op.r₁ = 1 / 3 := by rw [op.r₁_def, hr]
  have hr2 : op.r₂ = 2 / 3 := by rw [op.r₂_def, hr]; norm_num
  have hm1_1 : op.r₁ * (3 / 10) < D1Star op tabHaldane := by
    rw [D1Star_def, hr1, hs2]; linarith
  have hD1s : D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak := by
    rw [D1Star_def, D1Max_def, hr1, hs2]; linarith
  have hD1m : D1Max op tabHaldane tabHaldanePeak < op.r₂ * (3 / 10) := by
    rw [D1Max_def, hr1, hr2]; linarith
  have hm1_2 : op.r₂ * (3 / 10) < D2Star op tabHaldane := by
    rw [D2Star_def, hr2, hs2]; linarith
  have hD2s : D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak := by
    rw [D2Star_def, D2Max_def, hr2, hs2]; linarith
  have hphi1 : lambda1One op tabMonod03 (3 / 10) < (op.s1In : WithTop ℝ) →
      (0 : WithBot ℝ) < phi1 tabStoich op tabMonod03 tabHaldane (3 / 10) tabHaldanePeak := by
    intro hl1
    have hDm : op.D < op.r₁ * (3 / 10) :=
      (lambda1One_ne_top_iff op tabMonod03_isMono).mp (ne_top_of_lt hl1)
    have hD2m : op.D ≤ D2Max op tabHaldane tabHaldanePeak :=
      (hDm.trans (hm1_1.trans (hD1s.trans (hD1m.trans (hm1_2.trans hD2s))))).le
    exact lemr3_phi1_pos tabMonod03_isMono tabHaldane_isInhibited hl1
      (by rw [← D2Max_def]; exact hD2m) hs2m
  have hinj : ∀ k₁ k₂ : Fin 17, k₁ ≠ k₂ → (figDO2Index k₁).val ≠ (figDO2Index k₂).val := by
    decide
  refine ⟨hc2, hs2m, hm1_1, hD1s, hD1m, hm1_2, hD2s, hphi1,
    fun k hk ↦ regionBehaviorJi_of_mem_DO123 tabMonod03_isMono tabHaldane_isInhibited
      (figDO2Index k).isLt hk,
    fun k₁ k₂ hne h1 h2 ↦ pairwise_disjoint_DO123 tabMonod03_isMono tabHaldane_isInhibited
      (figDO2Index k₁).isLt (figDO2Index k₂).isLt (hinj k₁ k₂ hne) h1 h2⟩

/-- **Figure `FigDO3` (`r = 1/3`, `S₂^{in} = 10`, `m₁ = 0.6`, Case 1)**: exact critical dilution
rate ordering, `\phi_1 > 0` discharge on `\lambda_1^1 < S_1^{in}` (`remA5_figDO3_phi1_pos`), and
realized disjoint behaviors for all 21 regions `i ∈ {0, 1, 4..9, 15..20, 25..31}`. -/
theorem propstabstabDO1_item3_figDO3 {op : SerialOpParams}
    (hr : op.r = 1 / 3) (hs2 : op.s2In = 10) :
    IsCase1 tabHaldane (6 / 10) tabHaldanePeak ∧
      op.s2In < tabHaldanePeak ∧
      D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak ∧
      D1Max op tabHaldane tabHaldanePeak < op.r₁ * (6 / 10) ∧
      op.r₁ * (6 / 10) < D2Star op tabHaldane ∧
      D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak ∧
      D2Max op tabHaldane tabHaldanePeak < op.r₂ * (6 / 10) ∧
      (lambda1One op tabMonod06 (6 / 10) < (op.s1In : WithTop ℝ) →
        (0 : WithBot ℝ) < phi1 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) ∧
      (∀ k : Fin 21,
        op ∈ regionDO123 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
          (figDO3Index k).val →
        regionBehaviorJi tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
          ⟨(figDO3Index k).val, by omega⟩) ∧
      (∀ k₁ k₂ : Fin 21, k₁ ≠ k₂ →
        op ∈ regionDO123 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
          (figDO3Index k₁).val →
        op ∈ regionDO123 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
          (figDO3Index k₂).val → False) := by
  have hc1 := isCase1_tabHaldane_tabMonod06
  have hs2m : op.s2In < tabHaldanePeak := by linarith [tabHaldanePeak_bounds.1]
  have hp := tabHaldane_peak_bounds
  have h10 := tabHaldane_10_bounds
  have hr1 : op.r₁ = 1 / 3 := by rw [op.r₁_def, hr]
  have hr2 : op.r₂ = 2 / 3 := by rw [op.r₂_def, hr]; norm_num
  have hD1s : D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak := by
    rw [D1Star_def, D1Max_def, hr1, hs2]; linarith
  have hD1m : D1Max op tabHaldane tabHaldanePeak < op.r₁ * (6 / 10) := by
    rw [D1Max_def, hr1]; linarith
  have hm1 : op.r₁ * (6 / 10) < D2Star op tabHaldane := by
    rw [D2Star_def, hr1, hr2, hs2]; linarith
  have hD2s : D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak := by
    rw [D2Star_def, D2Max_def, hr2, hs2]; linarith
  have hD2m : D2Max op tabHaldane tabHaldanePeak < op.r₂ * (6 / 10) := by
    rw [D2Max_def, hr2]; linarith
  have hinj : ∀ k₁ k₂ : Fin 21, k₁ ≠ k₂ → (figDO3Index k₁).val ≠ (figDO3Index k₂).val := by
    decide
  refine ⟨hc1, hs2m, hD1s, hD1m, hm1, hD2s, hD2m, fun hl1 ↦ remA5_figDO3_phi1_pos hr hs2 hl1,
    fun k hk ↦ regionBehaviorJi_of_mem_DO123 tabMonod06_isMono tabHaldane_isInhibited
      (figDO3Index k).isLt hk,
    fun k₁ k₂ hne h1 h2 ↦ pairwise_disjoint_DO123 tabMonod06_isMono tabHaldane_isInhibited
      (figDO3Index k₁).isLt (figDO3Index k₂).isLt (hinj k₁ k₂ hne) h1 h2⟩

end Papers.arxiv_2408_04984
