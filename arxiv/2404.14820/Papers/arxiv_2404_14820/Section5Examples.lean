module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.MonotonicityAndInvariance
public import Papers.arxiv_2404_14820.Preliminary

import Papers.arxiv_2404_14820.RefutationsAndAR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Examples: Parametric Zero-Data DMU and Table 2 Analysis

Formalizes Section 5 (`manuscript_0419.tex:708-835`) of Hori and Sekitani (`arXiv:2404.14820`):

- `table1_zero_slice_pps_iff`, `table1_zero_slice_strongFrontier_iff`, and
  `dmuBarG_scores_and_projections`: parametric closed-form scores (`\eqref{eq98}`, `\eqref{eq99}`)
  and multiple optimal projections for `DMU_{\bar G} = (0, \bar{x}_2; \bar{y}_1, 0)`.
- `table2X`, `table2Y`, `pps_table2_eq_table1`: PPS invariance when adding `DMU_F, DMU_G, DMU_H`.
- Exact rational Table 2 scores for all 8 DMUs (`table2_dmuA_scores` through
  `table2_dmuG_scores_and_multiple_projections`), including `DMU_G` score `89/160` and the
  `(SM)` counterexample `not_stronglyMonotone_FS_table2` (`DMU_F` vs `DMU_H`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section Section5DMUBarG

private lemma zero_slice_pps_mem_of_le {x2 y1 : ℝ} (hx2 : 0 ≤ x2) (hy1 : y1 ≤ 8 / 9 * x2) :
    (![0, x2], ![y1, 0]) ∈ pps table1X table1Y table1PQ table1PQ := by
  let t : ℝ := max 0 y1
  have htNonneg : 0 ≤ t := le_max_left 0 y1
  have htLe : 9 / 8 * t ≤ x2 := by
    rcases le_total y1 0 with hNeg | hPos
    · simp only [t, max_eq_left hNeg, mul_zero]; exact hx2
    · simp only [t, max_eq_right hPos]; linarith
  exact mem_table1_pps_of_CE (lamC := t / 8) (lamE := 0) (a0 := t) (a1 := 0)
    (b0 := t / 4) (b1 := 0) (div_nonneg htNonneg (by norm_num)) le_rfl htNonneg le_rfl
    (div_nonneg htNonneg (by norm_num)) le_rfl
    (x0 := 0) (x1 := x2) (y0 := y1) (y1 := 0)
    (by linarith) (by linarith) (by linarith [le_max_right 0 y1]) (by linarith)

/-- **Section 5 PPS slice characterization** (`manuscript_0419.tex:751`):
`(0, x₂; y₁, 0) ∈ T` iff `0 ≤ x₂` and `y₁ ≤ (8/9) * x₂`. -/
theorem table1_zero_slice_pps_iff (x2 y1 : ℝ) :
    (![0, x2], ![y1, 0]) ∈ pps table1X table1Y table1PQ table1PQ ↔ 0 ≤ x2 ∧ y1 ≤ 8 / 9 * x2 := by
  constructor
  · intro hMem
    have hCone0 : ConeDualValid table1X table1Y table1PQ table1PQ ![1, 1] ![0, 0] :=
      coneDualValid_table1 zero_le_one zero_le_one le_rfl le_rfl le_rfl (by norm_num)
        le_rfl (by norm_num) (by norm_num) (by norm_num)
    have hCone1 : ConeDualValid table1X table1Y table1PQ table1PQ ![1, 1] ![9 / 8, 9 / 8] :=
      coneDualValid_table1 zero_le_one zero_le_one (by norm_num) (by norm_num) le_rfl (by norm_num)
        le_rfl (by norm_num) (by norm_num) (by norm_num)
    have h0 := coneDualValid_pps_le hCone0 hMem
    have h1 := coneDualValid_pps_le hCone1 hMem
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add, one_mul] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨hx2, hy1⟩
    exact zero_slice_pps_mem_of_le hx2 hy1

/-- **Section 5 frontier slice characterization** (`manuscript_0419.tex:747, 750`):
`(0, x₂; y₁, 0) ∈ ∂^s(T)` iff `0 ≤ x₂` and `y₁ = (8/9) * x₂`. -/
theorem table1_zero_slice_strongFrontier_iff (x2 y1 : ℝ) :
    (![0, x2], ![y1, 0]) ∈ strongFrontier (pps table1X table1Y table1PQ table1PQ) ↔
      0 ≤ x2 ∧ y1 = 8 / 9 * x2 := by
  constructor
  · intro hSF
    obtain ⟨hx2, hy1Le⟩ := (table1_zero_slice_pps_iff x2 y1).mp hSF.1
    refine ⟨hx2, le_antisymm hy1Le ?_⟩
    by_contra hLt
    push Not at hLt
    have hDomMem := zero_slice_pps_mem_of_le hx2 (le_refl (8 / 9 * x2))
    refine hSF.2 (![0, x2], ![8 / 9 * x2, 0]) (fun _ ↦ le_rfl) (fun r ↦ ?_) ?_ hDomMem
    · fin_cases r
      · exact hLt.le
      · exact le_rfl
    · right; intro hEq
      have h0 := congrFun hEq 0
      simp only [Fin.isValue, Matrix.cons_val_zero] at h0
      linarith
  · rintro ⟨hx2, rfl⟩
    have hCone : ConeDualValid table1X table1Y table1PQ table1PQ ![1, 1] ![9 / 8, 9 / 8] :=
      coneDualValid_table1 zero_le_one zero_le_one (by norm_num) (by norm_num) le_rfl (by norm_num)
        le_rfl (by norm_num) (by norm_num) (by norm_num)
    refine mem_pps_strongFrontier_of_dual_eq (zero_slice_pps_mem_of_le hx2 le_rfl) hCone
      (fun i ↦ by fin_cases i <;> norm_num) (fun r ↦ by fin_cases r <;> norm_num) ?_
    norm_num [dotProduct, Fin.sum_univ_two]; ring

/-- **Section 5 `DMU_{\bar G}` closed-form scores and multiple projections** (`\eqref{eq98}`,
`\eqref{eq99}`, `manuscript_0419.tex:743-783`): for any `x̄ = (0, x₂), ȳ = (y₁, 0) ∈ T` with
`0 < x₂` and `0 < y₁`:
- `D^{♮-}(x̄, ȳ) = 1 - 9y₁/(8x₂)` and `D^{♮+}(x̄, ȳ) = 8x₂/(9y₁) - 1`;
- `F_S^♮(x̄, ȳ) = F_B^♮(x̄, ȳ) = (1 + 9y₁/(8x₂)) / 2`;
- both the input projection `(0, 9/8 y₁; y₁, 0)` and the output projection `(0, x₂; 8/9 x₂, 0)`
  are `NatSlackFeasible` and achieve `F_B^♮(x̄, ȳ)` (and are distinct whenever `9/8 y₁ < x₂`). -/
theorem dmuBarG_scores_and_projections {x2 y1 : ℝ} (hx2 : 0 < x2) (hy1 : 0 < y1)
    (hMem : (![0, x2], ![y1, 0]) ∈ pps table1X table1Y table1PQ table1PQ) :
    let x : Fin 2 → ℝ := ![0, x2]
    let y : Fin 2 → ℝ := ![y1, 0]
    let dIn : ℝ := 1 - 9 * y1 / (8 * x2)
    let dOut : ℝ := 8 * x2 / (9 * y1) - 1
    let score : ℝ := (1 + 9 * y1 / (8 * x2)) / 2
    let dM1 : Fin 2 → ℝ := ![0, dIn]
    let dP2 : Fin 2 → ℝ := ![dOut, 0]
    DNatMinus table1X table1Y table1PQ table1PQ x y = dIn ∧
      DNatPlus table1X table1Y table1PQ table1PQ x y = dOut ∧
      F_SNat table1X table1Y table1PQ table1PQ x y = score ∧
      F_BNat table1X table1Y table1PQ table1PQ x y = score ∧
      (NatSlackFeasible table1X table1Y table1PQ table1PQ x y dM1 0 ∧
        (fun i ↦ x i - dM1 i * x i, fun r ↦ y r + (0 : Fin 2 → ℝ) r * y r) =
          (![0, 9 / 8 * y1], ![y1, 0]) ∧
        gNatMinus x dM1 * gNatPlus y 0 = score ∧
        gNatMinus x dM1 * hNatPlus y 0 = score) ∧
      (NatSlackFeasible table1X table1Y table1PQ table1PQ x y 0 dP2 ∧
        (fun i ↦ x i - (0 : Fin 2 → ℝ) i * x i, fun r ↦ y r + dP2 r * y r) =
          (![0, x2], ![8 / 9 * x2, 0]) ∧
        gNatMinus x 0 * hNatPlus y dP2 = score) ∧
      (9 / 8 * y1 < x2 → ((![0, 9 / 8 * y1] : Fin 2 → ℝ), (![y1, 0] : Fin 2 → ℝ)) ≠
        (![0, x2], ![8 / 9 * x2, 0])) := by
  intro x y dIn dOut score dM1 dP2
  have hyLe : y1 ≤ 8 / 9 * x2 := ((table1_zero_slice_pps_iff x2 y1).mp hMem).2
  have hxNonneg : IsNonnegVec x := fun i ↦ by fin_cases i <;> simp [x, hx2.le]
  have hxNe : x ≠ 0 := fun h ↦ by have := congrFun h 1; simp [x] at this; linarith
  have hyNonneg : IsNonnegVec y := fun r ↦ by fin_cases r <;> simp [y, hy1.le]
  have hyNe : y ≠ 0 := fun h ↦ by have := congrFun h 0; simp [y] at this; linarith
  have hDom : (x, y) ∈ nonnegNzDomain table1X table1Y table1PQ table1PQ :=
    ⟨hMem, hxNonneg, hxNe, hyNonneg, hyNe⟩
  have hSx : supportIdx x = {1} := by ext i; fin_cases i <;> simp [x, hx2]
  have hSy : supportIdx y = {0} := by ext r; fin_cases r <;> simp [y, hy1]
  have hInfX :
      (supportIdx x).inf' (supportIdx_nonempty_of_isNonnegVec_ne_zero hxNonneg hxNe)
        (rayMaxIn table1X table1Y table1PQ table1PQ x y) =
        rayMaxIn table1X table1Y table1PQ table1PQ x y 1 :=
    le_antisymm (Finset.inf'_le _ (by rw [hSx]; simp))
      (Finset.le_inf' _ _ fun i hi ↦ by rw [hSx, Finset.mem_singleton] at hi; rw [hi])
  have hInfY :
      (supportIdx y).inf' (supportIdx_nonempty_of_isNonnegVec_ne_zero hyNonneg hyNe)
        (rayMaxOut table1X table1Y table1PQ table1PQ x y) =
        rayMaxOut table1X table1Y table1PQ table1PQ x y 0 :=
    le_antisymm (Finset.inf'_le _ (by rw [hSy]; simp))
      (Finset.le_inf' _ _ fun r hr ↦ by rw [hSy, Finset.mem_singleton] at hr; rw [hr])
  have h8 := lemma8 table1X_nonneg_ne table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
    table1PQ_satisfiesUcon hDom
  dsimp only at h8
  have hdInNonneg : 0 ≤ dIn := by
    dsimp [dIn]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hdOutNonneg : 0 ≤ dOut := by
    dsimp [dOut]; rw [sub_nonneg, one_le_div (by positivity)]; linarith
  have hPt1X : (fun i ↦ x i - dM1 i * x i) = ![0, 9 / 8 * y1] := by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨by simp [x, dM1], ?_⟩
    change x2 - dIn * x2 = 9 / 8 * y1
    dsimp [dIn]; field_simp [hx2.ne']; ring
  have hPt1Y : (fun r ↦ y r + (0 : Fin 2 → ℝ) r * y r) = y := by ext r; simp
  have hPt2X : (fun i ↦ x i - (0 : Fin 2 → ℝ) i * x i) = x := by ext i; simp
  have hPt2Y : (fun r ↦ y r + dP2 r * y r) = ![8 / 9 * x2, 0] := by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, by simp [y, dP2]⟩
    change y1 + dOut * y1 = 8 / 9 * x2
    dsimp [dOut]; field_simp [hy1.ne']; ring
  have hConeIn : ConeDualValid table1X table1Y table1PQ table1PQ ![1, 1] ![9 / 8, 9 / 8] :=
    coneDualValid_table1 zero_le_one zero_le_one (by norm_num) (by norm_num) le_rfl (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hConeOut : ConeDualValid table1X table1Y table1PQ table1PQ ![8 / 9, 8 / 9] ![1, 1] :=
    coneDualValid_table1 (by norm_num) (by norm_num) zero_le_one zero_le_one le_rfl (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hDM : DNatMinus table1X table1Y table1PQ table1PQ x y = dIn := by
    rw [h8.1.2, hInfX]
    refine le_antisymm ?_ ?_
    · refine rayMaxIn_le_of_dual table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hMem hyNonneg hyNe (i := 1)
        hx2 hConeIn rfl ?_
      have hDot : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x - ![9 / 8, 9 / 8] ⬝ᵥ y = x2 - 9 / 8 * y1 := by
        simp [x, y, dotProduct, Fin.sum_univ_two]
      have hEq : (x2 - 9 / 8 * y1) / x2 = dIn := by
        dsimp [dIn]; field_simp [hx2.ne']
      rw [hDot]
      change (x2 - 9 / 8 * y1) / x2 ≤ dIn
      exact hEq.le
    · refine le_rayMaxIn_of_mem table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hMem hyNonneg hyNe (i := 1) hx2 ?_
      have hPtEq : x - (dIn * x 1) • Pi.single 1 1 = ![0, 9 / 8 * y1] := by
        rw [funext_iff, Fin.forall_fin_two]
        refine ⟨by simp [x], ?_⟩
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        change x2 - dIn * x2 = 9 / 8 * y1
        dsimp [dIn]; field_simp [hx2.ne']; ring
      rw [hPtEq]
      simpa [y] using zero_slice_pps_mem_of_le (x2 := 9 / 8 * y1) (y1 := y1)
        (by positivity) (by linarith)
  have hDP : DNatPlus table1X table1Y table1PQ table1PQ x y = dOut := by
    rw [h8.2.2, hInfY]
    refine le_antisymm ?_ ?_
    · refine rayMaxOut_le_of_dual table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hMem hyNonneg (r := 0) hy1
        hConeOut rfl ?_
      have hDot : (![8 / 9, 8 / 9] : Fin 2 → ℝ) ⬝ᵥ x - ![1, 1] ⬝ᵥ y = 8 / 9 * x2 - y1 := by
        simp [x, y, dotProduct, Fin.sum_univ_two]
      have hEq : (8 / 9 * x2 - y1) / y1 = dOut := by
        dsimp [dOut]; field_simp [hy1.ne']
      rw [hDot]
      change (8 / 9 * x2 - y1) / y1 ≤ dOut
      exact hEq.le
    · refine le_rayMaxOut_of_mem table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hMem hyNonneg (r := 0) hy1 ?_
      have hPtEq : y + (dOut * y 0) • Pi.single 0 1 = ![8 / 9 * x2, 0] := by
        rw [funext_iff, Fin.forall_fin_two]
        refine ⟨?_, by simp [y]⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        change y1 + dOut * y1 = 8 / 9 * x2
        dsimp [dOut]; field_simp [hy1.ne']; ring
      rw [hPtEq]
      simpa [x] using zero_slice_pps_mem_of_le hx2.le le_rfl
  have hCast1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  have hCast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hLhsEq : 1 - dIn / ((2 : ℕ) : ℝ) = score := by
    dsimp [dIn, score]; ring
  have hRhsBEq : 1 - dOut / (((2 : ℕ) : ℝ) * (1 + dOut)) = score := by
    have h1p : 1 + dOut = 8 * x2 / (9 * y1) := by dsimp [dOut]; ring
    rw [h1p, hCast2]
    dsimp [dOut, score]
    field_simp [hx2.ne', hy1.ne']
    ring
  have hRhsSLe : 1 / (1 + dOut / ((2 : ℕ) : ℝ)) ≤ score := by
    have h1d : 1 + dOut / 2 = (8 * x2 + 9 * y1) / (18 * y1) := by
      dsimp [dOut]; field_simp [hy1.ne']; ring
    have hSumNe : (8 * x2 + 9 * y1 : ℝ) ≠ 0 := by positivity
    have hDiff : score - 1 / (1 + dOut / 2) =
        (8 * x2 - 9 * y1) ^ 2 / (16 * x2 * (8 * x2 + 9 * y1)) := by
      rw [h1d]
      dsimp [score]
      field_simp [hx2.ne', hy1.ne', hSumNe]
      ring
    have hNonneg : 0 ≤ (8 * x2 - 9 * y1) ^ 2 / (16 * x2 * (8 * x2 + 9 * y1)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    rw [hCast2]
    linarith
  have h9 := lemma9 table1X_nonneg_ne table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
    table1PQ_satisfiesUcon hDom
  have hFS : F_SNat table1X table1Y table1PQ table1PQ x y = score := by
    rw [h9.1.1, hDM, hDP, hLhsEq, max_eq_left hRhsSLe]
  have hFB : F_BNat table1X table1Y table1PQ table1PQ x y = score := by
    rw [h9.2.1, hDM, hDP, hLhsEq, hRhsBEq, max_self]
  have hFeas1 : NatSlackFeasible table1X table1Y table1PQ table1PQ x y dM1 0 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [dM1, hdInNonneg], fun _ ↦ le_rfl,
      fun i hi ↦ ?_, fun _ _ ↦ rfl, ?_⟩
    · fin_cases i
      · simp [dM1]
      · exfalso; apply hi; rw [hSx]; simp
    · rw [hPt1X, hPt1Y, table1_zero_slice_strongFrontier_iff]
      exact ⟨by positivity, by ring⟩
  have hFeas2 : NatSlackFeasible table1X table1Y table1PQ table1PQ x y 0 dP2 := by
    refine ⟨fun _ ↦ le_rfl, fun r ↦ by fin_cases r <;> simp [dP2, hdOutNonneg],
      fun _ _ ↦ rfl, fun r hr ↦ ?_, ?_⟩
    · fin_cases r
      · exfalso; apply hr; rw [hSy]; simp
      · simp [dP2]
    · rw [hPt2X, hPt2Y, table1_zero_slice_strongFrontier_iff]
      exact ⟨hx2.le, rfl⟩
  have hgM1 : gNatMinus x dM1 = score := by
    rw [gNatMinus_def, hSx, Finset.sum_singleton]
    dsimp [dM1]
    exact hLhsEq
  have hhP2 : hNatPlus y dP2 = score := by
    rw [hNatPlus_def, hSy, Finset.sum_singleton, Finset.card_singleton]
    have h1p : 0 < 1 + dOut := by linarith
    have h1 : (1 : ℝ) / (1 + dOut) / ((2 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) =
        1 - dOut / (((2 : ℕ) : ℝ) * (1 + dOut)) := by
      rw [hCast1, hCast2]
      field_simp [h1p.ne']; ring
    dsimp [dP2]
    exact h1.trans hRhsBEq
  refine ⟨hDM, hDP, hFS, hFB,
    ⟨hFeas1, by rw [hPt1X, hPt1Y], by rw [hgM1, gNatPlus_zero, mul_one],
      by rw [hgM1, hNatPlus_zero, mul_one]⟩,
    ⟨hFeas2, by rw [hPt2X, hPt2Y], by rw [gNatMinus_zero, one_mul, hhP2]⟩, fun hStrict hEq ↦ ?_⟩
  have h1 := congrFun (congrArg Prod.fst hEq) 1
  dsimp at h1
  linarith

end Section5DMUBarG

section Section5Table2

/-- Eight-DMU Table 2 input vectors (`manuscript_0419.tex:788-835`): Table 1 plus `DMU_F = (3, 20)`,
`DMU_G = (0, 10)`, and `DMU_H = (3, 10)`. -/
@[expose] def table2X : Fin 8 → Fin 2 → ℝ
  | 0 => ![4, 3]
  | 1 => ![6, 20]
  | 2 => ![8, 1]
  | 3 => ![8, 1]
  | 4 => ![2, 4]
  | 5 => ![3, 20]
  | 6 => ![0, 10]
  | 7 => ![3, 10]

/-- Definitional unfolding of `table2X`. -/
lemma table2X_def :
    table2X =
      ![ ![4, 3], ![6, 20], ![8, 1], ![8, 1], ![2, 4], ![3, 20], ![0, 10], ![3, 10] ] := by
  ext j i
  fin_cases j <;> fin_cases i <;> rfl

/-- Eight-DMU Table 2 output vectors (`manuscript_0419.tex:788-835`): Table 1 plus `DMU_F = (1, 1)`,
`DMU_G = (1, 0)`, and `DMU_H = (1, 1)`. -/
@[expose] def table2Y : Fin 8 → Fin 2 → ℝ
  | 0 => ![2, 3]
  | 1 => ![1, 1]
  | 2 => ![6, 2]
  | 3 => ![6, 1]
  | 4 => ![1, 4]
  | 5 => ![1, 1]
  | 6 => ![1, 0]
  | 7 => ![1, 1]

/-- Definitional unfolding of `table2Y`. -/
lemma table2Y_def :
    table2Y =
      ![ ![2, 3], ![1, 1], ![6, 2], ![6, 1], ![1, 4], ![1, 1], ![1, 0], ![1, 1] ] := by
  ext j r
  fin_cases j <;> fin_cases r <;> rfl

private lemma table2X_nonneg_ne : ∀ j : Fin 8, IsNonnegVec (table2X j) ∧ table2X j ≠ 0 := by
  intro j
  refine ⟨fun i ↦ by fin_cases j <;> fin_cases i <;> norm_num [table2X_def], fun h0 ↦ ?_⟩
  have h1 := congrFun h0 1
  fin_cases j <;> norm_num [table2X_def] at h1

private lemma table2Y_nonneg_ne : ∀ j : Fin 8, IsNonnegVec (table2Y j) ∧ table2Y j ≠ 0 := by
  intro j
  refine ⟨fun r ↦ by fin_cases j <;> fin_cases r <;> norm_num [table2Y_def], fun h0 ↦ ?_⟩
  have h00 := congrFun h0 0
  fin_cases j <;> norm_num [table2Y_def] at h00

private lemma table2_eq_table1_at (k : Fin 8) (j : Fin 5) (hk : k.1 = j.1) :
    table2X k = table1X j ∧ table2Y k = table1Y j := by
  fin_cases j <;> fin_cases k <;> simp at hk <;>
    exact ⟨by ext i; fin_cases i <;> norm_num [table2X_def, table1X_def],
      by ext r; fin_cases r <;> norm_num [table2Y_def, table1Y_def]⟩

/-- **Section 5 PPS invariance (`manuscript_0419.tex:711-712`)**: adding `DMU_F, DMU_G, DMU_H`
leaves the PPS unchanged: `pps table2 = pps table1`. -/
theorem pps_table2_eq_table1 :
    pps table2X table2Y table1PQ table1PQ = pps table1X table1Y table1PQ table1PQ := by
  ext ⟨x, y⟩
  simp only [mem_pps_iff]
  constructor
  · rintro ⟨lam, alpha, beta, hlam, ha, hb, hxLe, hyLe⟩
    let lam1 : Fin 5 → ℝ := fun j ↦ match j with
      | 0 => lam 0
      | 1 => lam 1
      | 2 => lam 2 + lam 6 / 8
      | 3 => lam 3
      | 4 => lam 4 + lam 5 + lam 7
    let a1 : Fin 2 → ℝ := fun a ↦ match a with
      | 0 => alpha 0 + lam 6
      | 1 => alpha 1
    let b1 : Fin 2 → ℝ := fun b ↦ match b with
      | 0 => beta 0 + lam 6 / 4
      | 1 => beta 1
    refine ⟨lam1, a1, b1,
      (fun j ↦ by
        fin_cases j <;> simp [lam1] <;>
          linarith [hlam 0, hlam 1, hlam 2, hlam 3, hlam 4, hlam 5, hlam 6, hlam 7]),
      (fun a ↦ by fin_cases a <;> simp [a1] <;> linarith [ha 0, ha 1, hlam 6]),
      (fun b ↦ by fin_cases b <;> simp [b1] <;> linarith [hb 0, hb 1, hlam 6]),
      fun i ↦ ?_, fun r ↦ ?_⟩
    · have hi := hxLe i
      rw [Fin.sum_univ_five]
      rw [Fin.sum_univ_eight] at hi
      fin_cases i <;>
        · simp [lam1, a1, table1X_def, table2X, table1PQ_def, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two] at hi ⊢
          linarith [hlam 5, hlam 6, hlam 7]
    · have hr := hyLe r
      rw [Fin.sum_univ_five]
      rw [Fin.sum_univ_eight] at hr
      fin_cases r <;>
        · simp [lam1, b1, table1Y_def, table2Y, table1PQ_def, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two] at hr ⊢
          linarith [hlam 5, hlam 7]
  · rintro ⟨lam, alpha, beta, hlam, ha, hb, hxLe, hyLe⟩
    let lam2 : Fin 8 → ℝ := fun j ↦ match j with
      | 0 => lam 0
      | 1 => lam 1
      | 2 => lam 2
      | 3 => lam 3
      | 4 => lam 4
      | _ => 0
    refine ⟨lam2, alpha, beta,
      fun j ↦ by fin_cases j <;> simp [lam2, hlam 0, hlam 1, hlam 2, hlam 3, hlam 4],
      ha, hb, fun i ↦ ?_, fun r ↦ ?_⟩
    · have hi := hxLe i
      have hSum : ∑ j : Fin 8, lam2 j * table2X j i = ∑ j : Fin 5, lam j * table1X j i := by
        rw [Fin.sum_univ_eight, Fin.sum_univ_five]
        simp [lam2, table2X, table1X_def, add_assoc]
      rw [hSum]; exact hi
    · have hr := hyLe r
      have hSum : ∑ j : Fin 8, lam2 j * table2Y j r = ∑ j : Fin 5, lam j * table1Y j r := by
        rw [Fin.sum_univ_eight, Fin.sum_univ_five]
        simp [lam2, table2Y, table1Y_def, add_assoc]
      rw [hSum]; exact hr

private lemma table2_DMinus_eq (x y : Fin 2 → ℝ) :
    DMinus table2X table2Y table1PQ table1PQ x y =
      DMinus table1X table1Y table1PQ table1PQ x y := by
  simp only [DMinus_def, pps_table2_eq_table1]

private lemma table2_DPlus_eq (x y : Fin 2 → ℝ) :
    DPlus table2X table2Y table1PQ table1PQ x y =
      DPlus table1X table1Y table1PQ table1PQ x y := by
  simp only [DPlus_def, pps_table2_eq_table1]

private lemma table2_FS_eq (x y : Fin 2 → ℝ) :
    F_S table2X table2Y table1PQ table1PQ x y =
      F_S table1X table1Y table1PQ table1PQ x y := by
  simp only [F_S_def, frontierSlackFeasible_iff, pps_table2_eq_table1]

private lemma table2_FB_eq (x y : Fin 2 → ℝ) :
    F_B table2X table2Y table1PQ table1PQ x y =
      F_B table1X table1Y table1PQ table1PQ x y := by
  simp only [F_B_def, frontierSlackFeasible_iff, pps_table2_eq_table1]

private lemma table2_DNatMinus_eq (x y : Fin 2 → ℝ) :
    DNatMinus table2X table2Y table1PQ table1PQ x y =
      DNatMinus table1X table1Y table1PQ table1PQ x y := by
  simp only [DNatMinus_def, pps_table2_eq_table1]

private lemma table2_DNatPlus_eq (x y : Fin 2 → ℝ) :
    DNatPlus table2X table2Y table1PQ table1PQ x y =
      DNatPlus table1X table1Y table1PQ table1PQ x y := by
  simp only [DNatPlus_def, pps_table2_eq_table1]

private lemma table2_FSNat_eq (x y : Fin 2 → ℝ) :
    F_SNat table2X table2Y table1PQ table1PQ x y =
      F_SNat table1X table1Y table1PQ table1PQ x y := by
  simp only [F_SNat_def, natSlackFeasible_iff, pps_table2_eq_table1]

private lemma table2_FBNat_eq (x y : Fin 2 → ℝ) :
    F_BNat table2X table2Y table1PQ table1PQ x y =
      F_BNat table1X table1Y table1PQ table1PQ x y := by
  simp only [F_BNat_def, natSlackFeasible_iff, pps_table2_eq_table1]

private lemma table1_eval_FS_FB {x y : Fin 2 → ℝ} (hx : IsPosVec x) (hy : IsPosVec y)
    (hxyT : (x, y) ∈ pps table1X table1Y table1PQ table1PQ) {dM dP : ℝ}
    (hDM : DMinus table1X table1Y table1PQ table1PQ x y = dM)
    (hDP : DPlus table1X table1Y table1PQ table1PQ x y = dP) :
    F_S table1X table1Y table1PQ table1PQ x y = max (1 - dM / 2) (1 / (1 + dP / 2)) ∧
      F_B table1X table1Y table1PQ table1PQ x y =
        max (1 - dM / 2) (1 - dP / (2 * (1 + dP))) := by
  have h4 := (theorem4_formula_and_indication table1X_pos table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).2 _ ⟨hxyT, hx, hy⟩
  have h5 := (theorem5_formula_and_indication table1X_pos table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).2 _ ⟨hxyT, hx, hy⟩
  rw [h4.1, h5.1, hDM, hDP]
  constructor <;> simp only [Nat.cast_ofNat]

/-- **Table 2 `DMU_A` exact rational scores** (`manuscript_0419.tex:796-800`):
`D^-(A) = 10/39`, `D^+(A) = 2/9`, `F_S(A) = 9/10` (`0.900`), `F_B(A) = 10/11` (`≈ 0.909`). -/
theorem table2_dmuA_scores :
    DMinus table2X table2Y table1PQ table1PQ (table2X 0) (table2Y 0) = 10 / 39 ∧
      DPlus table2X table2Y table1PQ table1PQ (table2X 0) (table2Y 0) = 2 / 9 ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 0) (table2Y 0) = 9 / 10 ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 0) (table2Y 0) = 10 / 11 := by
  obtain ⟨hxk, hyk⟩ := table2_eq_table1_at 0 0 rfl
  rw [hxk, hyk, table2_DMinus_eq, table2_DPlus_eq, table2_FS_eq, table2_FB_eq]
  have hx := table1X_pos 0
  have hy := table1Y_pos 0
  have hxyT := dmu_mem_pps table1X table1Y table1PQ table1PQ 0
  have hXYEq : table1X 0 = ![4, 3] ∧ table1Y 0 = ![2, 3] :=
    ⟨by ext i; fin_cases i <;> norm_num [table1X_def],
      by ext r; fin_cases r <;> norm_num [table1Y_def]⟩
  have hDM : DMinus table1X table1Y table1PQ table1PQ (table1X 0) (table1Y 0) = 10 / 39 := by
    refine table1_DMinus_eq_of_witnesses hx hy hxyT (10 / 39) ?_ ?_
      (i₀ := 1) (v := ![31 / 52, 1]) (u := ![15 / 26, 15 / 13]) ?_ rfl ?_
    · have hPt : (table1X 0 - (10 / 39 * table1X 0 0) • Pi.single 0 1, table1Y 0) =
          (![116 / 39, 3], ![2, 3]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 5 / 22) (lamE := 7 / 11) (a0 := 5 / 22) (a1 := 0)
        (b0 := 0) (b1 := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : (table1X 0 - (10 / 39 * table1X 0 1) • Pi.single 1 1, table1Y 0) =
          (![4, 29 / 13], ![2, 3]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 5 / 13) (lamE := 6 / 13) (a0 := 0) (a1 := 0)
        (b0 := 0) (b1 := 5 / 13) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) zero_le_one (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [hXYEq.1, hXYEq.2, dotProduct, Fin.sum_univ_two]
  have hDP : DPlus table1X table1Y table1PQ table1PQ (table1X 0) (table1Y 0) = 2 / 9 := by
    refine table1_DPlus_eq_of_witnesses hx hy hxyT (2 / 9) ?_ ?_
      (r₀ := 1) (v := ![31 / 60, 13 / 15]) (u := ![1 / 2, 1]) ?_ rfl ?_
    · have hPt : (table1X 0, table1Y 0 + (2 / 9 * table1Y 0 0) • Pi.single 0 1) =
          (![4, 3], ![22 / 9, 3]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 5 / 12) (lamE := 13 / 24) (a0 := 5 / 12) (a1 := 0)
        (b0 := 0) (b1 := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : (table1X 0, table1Y 0 + (2 / 9 * table1Y 0 1) • Pi.single 1 1) =
          (![4, 3], ![2, 11 / 3]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 1 / 3) (lamE := 2 / 3) (a0 := 0) (a1 := 0)
        (b0 := 0) (b1 := 1 / 3) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) (by norm_num) (by norm_num) zero_le_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [hXYEq.1, hXYEq.2, dotProduct, Fin.sum_univ_two]
  obtain ⟨hFS, hFB⟩ := table1_eval_FS_FB hx hy hxyT hDM hDP
  norm_num at hFS hFB
  exact ⟨hDM, hDP, hFS, hFB⟩

/-- **Table 2 `DMU_B` exact rational scores and comparison with SBM-AR / BRWZ-AR**
(`manuscript_0419.tex:721-722, 801-805`): `D^-(B) = 43/40`, `D^+(B) = 18`, `F_S(B) = 37/80 > 0 >
-257/264`, and `F_B(B) = 10/19 > 0 > -257/264`. -/
theorem table2_dmuB_scores :
    DMinus table2X table2Y table1PQ table1PQ (table2X 1) (table2Y 1) = 43 / 40 ∧
      DPlus table2X table2Y table1PQ table1PQ (table2X 1) (table2Y 1) = 18 ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 1) (table2Y 1) = 37 / 80 ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 1) (table2Y 1) = 10 / 19 ∧
      sbmARVal table1X table1Y table1PQ table1PQ (table2X 1) (table2Y 1) <
        F_S table2X table2Y table1PQ table1PQ (table2X 1) (table2Y 1) ∧
      brwzARVal table1X table1Y table1PQ table1PQ (table2X 1) (table2Y 1) <
        F_B table2X table2Y table1PQ table1PQ (table2X 1) (table2Y 1) := by
  obtain ⟨hxk, hyk⟩ := table2_eq_table1_at 1 1 rfl
  rw [hxk, hyk, table2_DMinus_eq, table2_DPlus_eq, table2_FS_eq, table2_FB_eq]
  have hx := table1X_pos 1
  have hy := table1Y_pos 1
  have hxyT := dmu_mem_pps table1X table1Y table1PQ table1PQ 1
  have hXYEq : table1X 1 = ![6, 20] ∧ table1Y 1 = ![1, 1] :=
    ⟨by ext i; fin_cases i <;> norm_num [table1X_def],
      by ext r; fin_cases r <;> norm_num [table1Y_def]⟩
  have hDM : DMinus table1X table1Y table1PQ table1PQ (table1X 1) (table1Y 1) = 43 / 40 := by
    refine table1_DMinus_eq_of_witnesses hx hy hxyT (43 / 40) ?_ ?_
      (i₀ := 1) (v := ![1 / 2, 1]) (u := ![1 / 2, 1]) ?_ rfl ?_
    · have hPt : (table1X 1 - (43 / 40 * table1X 1 0) • Pi.single 0 1, table1Y 1) =
          (![-9 / 20, 20], ![1, 1]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 0) (lamE := 1) (a0 := 16) (a1 := 0)
        (b0 := 0) (b1 := 0) le_rfl zero_le_one (by norm_num) le_rfl le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : (table1X 1 - (43 / 40 * table1X 1 1) • Pi.single 1 1, table1Y 1) =
          (![6, -3 / 2], ![1, 1]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 3 / 10) (lamE := 0) (a0 := 0) (a1 := 9 / 5)
        (b0 := 0) (b1 := 2 / 5) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) zero_le_one (by norm_num) zero_le_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [hXYEq.1, hXYEq.2, dotProduct, Fin.sum_univ_two]
  have hDP : DPlus table1X table1Y table1PQ table1PQ (table1X 1) (table1Y 1) = 18 := by
    refine table1_DPlus_eq_of_witnesses hx hy hxyT 18 ?_ ?_
      (r₀ := 1) (v := ![3 / 4, 3 / 4]) (u := ![1 / 2, 1]) ?_ rfl ?_
    · have hPt : (table1X 1, table1Y 1 + (18 * table1Y 1 0) • Pi.single 0 1) =
          (![6, 20], ![19, 1]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 5 / 2) (lamE := 0) (a0 := 21) (a1 := 7 / 2)
        (b0 := 4) (b1 := 0) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : (table1X 1, table1Y 1 + (18 * table1Y 1 1) • Pi.single 1 1) =
          (![6, 20], ![1, 19]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 0) (lamE := 13 / 3) (a0 := 8 / 3) (a1 := 0)
        (b0 := 0) (b1 := 5 / 3) le_rfl (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) (by norm_num) (by norm_num) zero_le_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [hXYEq.1, hXYEq.2, dotProduct, Fin.sum_univ_two]
  obtain ⟨hFS, hFB⟩ := table1_eval_FS_FB hx hy hxyT hDM hDP
  norm_num at hFS hFB
  have hSbm := dmuB_sbmARVal_eq
  have hBrwz := dmuB_brwzARVal_eq
  exact ⟨hDM, hDP, hFS, hFB, by linarith, by linarith⟩

/-- **Table 2 `DMU_C` efficiency** (`manuscript_0419.tex:806-810`): `DMU_C ∈ ∂^s(T)` and
`F_S(C) = F_B(C) = 1`. -/
theorem table2_dmuC_mem_strongFrontier :
    (table2X 2, table2Y 2) ∈ strongFrontier (pps table2X table2Y table1PQ table1PQ) ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 2) (table2Y 2) = 1 ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 2) (table2Y 2) = 1 := by
  obtain ⟨hxk, hyk⟩ := table2_eq_table1_at 2 2 rfl
  rw [hxk, hyk, pps_table2_eq_table1, table2_FS_eq, table2_FB_eq]
  have hCone : ConeDualValid table1X table1Y table1PQ table1PQ ![1, 2] ![1, 2] :=
    coneDualValid_table1 zero_le_one (by norm_num) zero_le_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hEqC : (![1, 2] : Fin 2 → ℝ) ⬝ᵥ table1X 2 = (![1, 2] : Fin 2 → ℝ) ⬝ᵥ table1Y 2 := by
    norm_num [table1X_def, table1Y_def, dotProduct, Fin.sum_univ_two]
  have hSF : (table1X 2, table1Y 2) ∈ strongFrontier (pps table1X table1Y table1PQ table1PQ) :=
    mem_pps_strongFrontier_of_dual_eq (dmu_mem_pps _ _ _ _ 2) hCone
      (fun i ↦ by fin_cases i <;> norm_num) (fun r ↦ by fin_cases r <;> norm_num) hEqC
  have hDom : (table1X 2, table1Y 2) ∈ posDomain table1X table1Y table1PQ table1PQ :=
    ⟨hSF.1, table1X_pos 2, table1Y_pos 2⟩
  have h4 := (theorem4_formula_and_indication table1X_pos table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).1 _ hDom
  have h5 := (theorem5_formula_and_indication table1X_pos table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).1 _ hDom
  exact ⟨hSF, h4.mpr hSF, h5.mpr hSF⟩

/-- **Table 2 `DMU_D` exact rational scores** (`manuscript_0419.tex:811-815`):
`D^-(D) = 9/64`, `D^+(D) = 1/6`, `F_S(D) = F_B(D) = 119/128` (`≈ 0.930`). -/
theorem table2_dmuD_scores :
    DMinus table2X table2Y table1PQ table1PQ (table2X 3) (table2Y 3) = 9 / 64 ∧
      DPlus table2X table2Y table1PQ table1PQ (table2X 3) (table2Y 3) = 1 / 6 ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 3) (table2Y 3) = 119 / 128 ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 3) (table2Y 3) = 119 / 128 := by
  obtain ⟨hxk, hyk⟩ := table2_eq_table1_at 3 3 rfl
  rw [hxk, hyk, table2_DMinus_eq, table2_DPlus_eq, table2_FS_eq, table2_FB_eq]
  have hx := table1X_pos 3
  have hy := table1Y_pos 3
  have hxyT := dmu_mem_pps table1X table1Y table1PQ table1PQ 3
  have hXYEq : table1X 3 = ![8, 1] ∧ table1Y 3 = ![6, 1] :=
    ⟨by ext i; fin_cases i <;> norm_num [table1X_def],
      by ext r; fin_cases r <;> norm_num [table1Y_def]⟩
  have hDM : DMinus table1X table1Y table1PQ table1PQ (table1X 3) (table1Y 3) = 9 / 64 := by
    refine table1_DMinus_eq_of_witnesses hx hy hxyT (9 / 64) ?_ ?_
      (i₀ := 0) (v := ![1, 1]) (u := ![9 / 8, 9 / 8]) ?_ rfl ?_
    · have hPt : (table1X 3 - (9 / 64 * table1X 3 0) • Pi.single 0 1, table1Y 3) =
          (![55 / 8, 1], ![6, 1]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 7 / 8) (lamE := 0) (a0 := 1 / 8) (a1 := 0)
        (b0 := 3 / 4) (b1 := 0) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : (table1X 3 - (9 / 64 * table1X 3 1) • Pi.single 1 1, table1Y 3) =
          (![8, 55 / 64], ![6, 1]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 7 / 8) (lamE := 0) (a0 := 0) (a1 := 1 / 2)
        (b0 := 3 / 4) (b1 := 0) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 zero_le_one zero_le_one (by norm_num) (by norm_num) le_rfl
        (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    · norm_num [hXYEq.1, hXYEq.2, dotProduct, Fin.sum_univ_two]
  have hDP : DPlus table1X table1Y table1PQ table1PQ (table1X 3) (table1Y 3) = 1 / 6 := by
    refine table1_DPlus_eq_of_witnesses hx hy hxyT (1 / 6) ?_ ?_
      (r₀ := 0) (v := ![8 / 9, 8 / 9]) (u := ![1, 1]) ?_ rfl ?_
    · have hPt : (table1X 3, table1Y 3 + (1 / 6 * table1Y 3 0) • Pi.single 0 1) =
          (![8, 1], ![7, 1]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 1) (lamE := 0) (a0 := 0) (a1 := 0)
        (b0 := 1) (b1 := 0) zero_le_one le_rfl le_rfl le_rfl zero_le_one le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : (table1X 3, table1Y 3 + (1 / 6 * table1Y 3 1) • Pi.single 1 1) =
          (![8, 1], ![6, 7 / 6]) := by
        ext k <;> fin_cases k <;> norm_num [hXYEq.1, hXYEq.2]
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 1) (lamE := 0) (a0 := 0) (a1 := 0)
        (b0 := 0) (b1 := 0) zero_le_one le_rfl le_rfl le_rfl le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) (by norm_num) zero_le_one zero_le_one le_rfl
        (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    · norm_num [hXYEq.1, hXYEq.2, dotProduct, Fin.sum_univ_two]
  obtain ⟨hFS, hFB⟩ := table1_eval_FS_FB hx hy hxyT hDM hDP
  norm_num at hFS hFB
  exact ⟨hDM, hDP, hFS, hFB⟩

/-- **Table 2 `DMU_E` efficiency** (`manuscript_0419.tex:816-820`): `DMU_E ∈ ∂^s(T)` and
`F_S(E) = F_B(E) = 1`. -/
theorem table2_dmuE_mem_strongFrontier :
    (table2X 4, table2Y 4) ∈ strongFrontier (pps table2X table2Y table1PQ table1PQ) ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 4) (table2Y 4) = 1 ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 4) (table2Y 4) = 1 := by
  obtain ⟨hxk, hyk⟩ := table2_eq_table1_at 4 4 rfl
  rw [hxk, hyk, pps_table2_eq_table1, table2_FS_eq, table2_FB_eq]
  have hSF := dmuE_mem_strongFrontier
  have hDom : (table1X 4, table1Y 4) ∈ posDomain table1X table1Y table1PQ table1PQ :=
    ⟨hSF.1, table1X_pos 4, table1Y_pos 4⟩
  have h4 := (theorem4_formula_and_indication table1X_pos table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).1 _ hDom
  have h5 := (theorem5_formula_and_indication table1X_pos table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).1 _ hDom
  exact ⟨hSF, h4.mpr hSF, h5.mpr hSF⟩

/-- **Table 2 `DMU_F` exact rational scores** (`manuscript_0419.tex:821-825`):
`D^-(F) = 1`, `D^+(F) = 63/4`, `F_S(F) = 1/2` (`0.500`), `F_B(F) = 71/134` (`≈ 0.530`). -/
theorem table2_dmuF_scores :
    DMinus table2X table2Y table1PQ table1PQ (table2X 5) (table2Y 5) = 1 ∧
      DPlus table2X table2Y table1PQ table1PQ (table2X 5) (table2Y 5) = 63 / 4 ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 5) (table2Y 5) = 1 / 2 ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 5) (table2Y 5) = 71 / 134 := by
  have hXYEq : table2X 5 = ![3, 20] ∧ table2Y 5 = ![1, 1] :=
    ⟨by ext i; fin_cases i <;> norm_num [table2X_def],
      by ext r; fin_cases r <;> norm_num [table2Y_def]⟩
  rw [table2_DMinus_eq, table2_DPlus_eq, table2_FS_eq, table2_FB_eq, hXYEq.1, hXYEq.2]
  have hx : IsPosVec (![3, 20] : Fin 2 → ℝ) := fun i ↦ by fin_cases i <;> norm_num
  have hy : IsPosVec (![1, 1] : Fin 2 → ℝ) := fun r ↦ by fin_cases r <;> norm_num
  have hxyT : ((![3, 20], ![1, 1]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈
      pps table1X table1Y table1PQ table1PQ :=
    mem_table1_pps_of_CE (lamC := 0) (lamE := 1) (a0 := 0) (a1 := 0) (b0 := 0) (b1 := 0)
      le_rfl zero_le_one le_rfl le_rfl le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDM : DMinus table1X table1Y table1PQ table1PQ ![3, 20] ![1, 1] = 1 := by
    refine table1_DMinus_eq_of_witnesses hx hy hxyT 1 ?_ ?_
      (i₀ := 1) (v := ![1 / 2, 1]) (u := ![1 / 2, 1]) ?_ rfl ?_
    · have hPt : ((![3, 20] : Fin 2 → ℝ) - (1 * (![3, 20] : Fin 2 → ℝ) 0) • Pi.single 0 1,
          (![1, 1] : Fin 2 → ℝ)) = (![0, 20], ![1, 1]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 0) (lamE := 1) (a0 := 2) (a1 := 0) (b0 := 0) (b1 := 0)
        le_rfl zero_le_one (by norm_num) le_rfl le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : ((![3, 20] : Fin 2 → ℝ) - (1 * (![3, 20] : Fin 2 → ℝ) 1) • Pi.single 1 1,
          (![1, 1] : Fin 2 → ℝ)) = (![3, 0], ![1, 1]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 3 / 10) (lamE := 0) (a0 := 0) (a1 := 3 / 10)
        (b0 := 0) (b1 := 2 / 5) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) zero_le_one (by norm_num) zero_le_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [dotProduct, Fin.sum_univ_two]
  have hDP : DPlus table1X table1Y table1PQ table1PQ ![3, 20] ![1, 1] = 63 / 4 := by
    refine table1_DPlus_eq_of_witnesses hx hy hxyT (63 / 4) ?_ ?_
      (r₀ := 1) (v := ![3 / 4, 3 / 4]) (u := ![1 / 2, 1]) ?_ rfl ?_
    · have hPt : ((![3, 20] : Fin 2 → ℝ),
          (![1, 1] : Fin 2 → ℝ) + (63 / 4 * (![1, 1] : Fin 2 → ℝ) 0) • Pi.single 0 1) =
          (![3, 20], ![67 / 4, 1]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 71 / 32) (lamE := 0) (a0 := 333 / 16) (a1 := 97 / 32)
        (b0 := 55 / 16) (b1 := 0) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : ((![3, 20] : Fin 2 → ℝ),
          (![1, 1] : Fin 2 → ℝ) + (63 / 4 * (![1, 1] : Fin 2 → ℝ) 1) • Pi.single 1 1) =
          (![3, 20], ![1, 67 / 4]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 0) (lamE := 23 / 6) (a0 := 14 / 3) (a1 := 0)
        (b0 := 0) (b1 := 17 / 12) le_rfl (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) (by norm_num) (by norm_num) zero_le_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [dotProduct, Fin.sum_univ_two]
  obtain ⟨hFS, hFB⟩ := table1_eval_FS_FB hx hy hxyT hDM hDP
  norm_num at hFS hFB
  exact ⟨hDM, hDP, hFS, hFB⟩

/-- **Table 2 `DMU_H` exact rational scores** (`manuscript_0419.tex:831-835`):
`D^-(H) = 1`, `D^+(H) = 33/4`, `F_S(H) = 1/2` (`0.500`), `F_B(H) = 41/74` (`≈ 0.554`). -/
theorem table2_dmuH_scores :
    DMinus table2X table2Y table1PQ table1PQ (table2X 7) (table2Y 7) = 1 ∧
      DPlus table2X table2Y table1PQ table1PQ (table2X 7) (table2Y 7) = 33 / 4 ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 7) (table2Y 7) = 1 / 2 ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 7) (table2Y 7) = 41 / 74 := by
  have hXYEq : table2X 7 = ![3, 10] ∧ table2Y 7 = ![1, 1] :=
    ⟨by ext i; fin_cases i <;> norm_num [table2X_def],
      by ext r; fin_cases r <;> norm_num [table2Y_def]⟩
  rw [table2_DMinus_eq, table2_DPlus_eq, table2_FS_eq, table2_FB_eq, hXYEq.1, hXYEq.2]
  have hy : IsPosVec (![1, 1] : Fin 2 → ℝ) := fun r ↦ by fin_cases r <;> norm_num
  have hxH : IsPosVec (![3, 10] : Fin 2 → ℝ) := fun i ↦ by fin_cases i <;> norm_num
  have hxyT : ((![3, 10], ![1, 1]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈
      pps table1X table1Y table1PQ table1PQ :=
    mem_table1_pps_of_CE (lamC := 0) (lamE := 1) (a0 := 0) (a1 := 0) (b0 := 0) (b1 := 0)
      le_rfl zero_le_one le_rfl le_rfl le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDM : DMinus table1X table1Y table1PQ table1PQ ![3, 10] ![1, 1] = 1 := by
    refine table1_DMinus_eq_of_witnesses hxH hy hxyT 1 ?_ ?_
      (i₀ := 1) (v := ![1 / 2, 1]) (u := ![1 / 2, 1]) ?_ rfl ?_
    · have hPt : ((![3, 10] : Fin 2 → ℝ) - (1 * (![3, 10] : Fin 2 → ℝ) 0) • Pi.single 0 1,
          (![1, 1] : Fin 2 → ℝ)) = (![0, 10], ![1, 1]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 0) (lamE := 1) (a0 := 2) (a1 := 0) (b0 := 0) (b1 := 0)
        le_rfl zero_le_one (by norm_num) le_rfl le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : ((![3, 10] : Fin 2 → ℝ) - (1 * (![3, 10] : Fin 2 → ℝ) 1) • Pi.single 1 1,
          (![1, 1] : Fin 2 → ℝ)) = (![3, 0], ![1, 1]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 3 / 10) (lamE := 0) (a0 := 0) (a1 := 3 / 10)
        (b0 := 0) (b1 := 2 / 5) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) zero_le_one (by norm_num) zero_le_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [dotProduct, Fin.sum_univ_two]
  have hDP : DPlus table1X table1Y table1PQ table1PQ ![3, 10] ![1, 1] = 33 / 4 := by
    refine table1_DPlus_eq_of_witnesses hxH hy hxyT (33 / 4) ?_ ?_
      (r₀ := 1) (v := ![3 / 4, 3 / 4]) (u := ![1 / 2, 1]) ?_ rfl ?_
    · have hPt : ((![3, 10] : Fin 2 → ℝ),
          (![1, 1] : Fin 2 → ℝ) + (33 / 4 * (![1, 1] : Fin 2 → ℝ) 0) • Pi.single 0 1) =
          (![3, 10], ![37 / 4, 1]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 41 / 32) (lamE := 0) (a0 := 163 / 16) (a1 := 47 / 32)
        (b0 := 25 / 16) (b1 := 0) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hPt : ((![3, 10] : Fin 2 → ℝ),
          (![1, 1] : Fin 2 → ℝ) + (33 / 4 * (![1, 1] : Fin 2 → ℝ) 1) • Pi.single 1 1) =
          (![3, 10], ![1, 37 / 4]) := by
        ext k <;> fin_cases k <;> norm_num
      rw [hPt]
      exact mem_table1_pps_of_CE (lamC := 0) (lamE := 13 / 6) (a0 := 4 / 3) (a1 := 0)
        (b0 := 0) (b1 := 7 / 12) le_rfl (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact coneDualValid_table1 (by norm_num) (by norm_num) (by norm_num) zero_le_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num [dotProduct, Fin.sum_univ_two]
  obtain ⟨hFS, hFB⟩ := table1_eval_FS_FB hxH hy hxyT hDM hDP
  norm_num at hFS hFB
  exact ⟨hDM, hDP, hFS, hFB⟩

/-- **Section 5 strong-monotonicity counterexample for max SBM-AR**
(`manuscript_0419.tex:724-728`): `DMU_H` strictly dominates `DMU_F` in Table 2, yet
`F_S(F) = F_S(H) = 1/2` (refuting `(SM)` for `F_S`), while `F_B(F) = 71/134 < 41/74 = F_B(H)`.
-/
theorem not_stronglyMonotone_FS_table2 :
    (table2X 5, table2Y 5) ∈ posDomain table2X table2Y table1PQ table1PQ ∧
      (table2X 7, table2Y 7) ∈ posDomain table2X table2Y table1PQ table1PQ ∧
      table2X 7 ≤ table2X 5 ∧ table2Y 5 ≤ table2Y 7 ∧ table2X 7 ≠ table2X 5 ∧
      F_S table2X table2Y table1PQ table1PQ (table2X 5) (table2Y 5) =
        F_S table2X table2Y table1PQ table1PQ (table2X 7) (table2Y 7) ∧
      F_B table2X table2Y table1PQ table1PQ (table2X 5) (table2Y 5) <
        F_B table2X table2Y table1PQ table1PQ (table2X 7) (table2Y 7) ∧
      ¬ IsStronglyMonotoneOn (posDomain table2X table2Y table1PQ table1PQ)
        (F_S table2X table2Y table1PQ table1PQ) := by
  have hFDom : (table2X 5, table2Y 5) ∈ posDomain table2X table2Y table1PQ table1PQ :=
    ⟨dmu_mem_pps _ _ _ _ 5,
      fun i ↦ by fin_cases i <;> norm_num [table2X_def],
      fun r ↦ by fin_cases r <;> norm_num [table2Y_def]⟩
  have hHDom : (table2X 7, table2Y 7) ∈ posDomain table2X table2Y table1PQ table1PQ :=
    ⟨dmu_mem_pps _ _ _ _ 7,
      fun i ↦ by fin_cases i <;> norm_num [table2X_def],
      fun r ↦ by fin_cases r <;> norm_num [table2Y_def]⟩
  have hxLe : table2X 7 ≤ table2X 5 := fun i ↦ by fin_cases i <;> norm_num [table2X_def]
  have hyLe : table2Y 5 ≤ table2Y 7 := fun r ↦ by fin_cases r <;> norm_num [table2Y_def]
  have hxNe : table2X 7 ≠ table2X 5 := fun h ↦ by
    have := congrFun h 1; norm_num [table2X_def] at this
  obtain ⟨_, _, hFSF, hFBF⟩ := table2_dmuF_scores
  obtain ⟨_, _, hFSH, hFBH⟩ := table2_dmuH_scores
  refine ⟨hFDom, hHDom, hxLe, hyLe, hxNe, by linarith, by linarith, fun hSM ↦ ?_⟩
  have hLt := hSM _ hHDom _ hFDom hxLe hyLe (Or.inl hxNe)
  linarith

/-- **Section 5 `DMU_G` exact rational scores and multiple optimal projections**
(`manuscript_0419.tex:729-741, 826-830`): `DMU_G = (0, 10; 1, 0) ∈ nonnegNzDomain` has
`D^{♮-}(G) = 71/80`, `D^{♮+}(G) = 71/9`, `F_S^♮(G) = F_B^♮(G) = 89/160`, and `F_B^♮` attains its
optimum at both distinct projections `(0, 9/8; 1, 0)` and `(0, 10; 80/9, 0)` on `∂^s(T)`. -/
theorem table2_dmuG_scores_and_multiple_projections :
    (table2X 6, table2Y 6) ∈ nonnegNzDomain table2X table2Y table1PQ table1PQ ∧
      DNatMinus table2X table2Y table1PQ table1PQ (table2X 6) (table2Y 6) = 71 / 80 ∧
      DNatPlus table2X table2Y table1PQ table1PQ (table2X 6) (table2Y 6) = 71 / 9 ∧
      F_SNat table2X table2Y table1PQ table1PQ (table2X 6) (table2Y 6) = 89 / 160 ∧
      F_BNat table2X table2Y table1PQ table1PQ (table2X 6) (table2Y 6) = 89 / 160 ∧
      NatSlackFeasible table2X table2Y table1PQ table1PQ (table2X 6) (table2Y 6)
        ![0, 71 / 80] 0 ∧
      gNatMinus (table2X 6) ![0, 71 / 80] * hNatPlus (table2Y 6) 0 = 89 / 160 ∧
      NatSlackFeasible table2X table2Y table1PQ table1PQ (table2X 6) (table2Y 6)
        0 ![71 / 9, 0] ∧
      gNatMinus (table2X 6) 0 * hNatPlus (table2Y 6) ![71 / 9, 0] = 89 / 160 := by
  have hXYEq : table2X 6 = ![0, 10] ∧ table2Y 6 = ![1, 0] :=
    ⟨by ext i; fin_cases i <;> norm_num [table2X_def],
      by ext r; fin_cases r <;> norm_num [table2Y_def]⟩
  have hMem1 : ((![0, 10], ![1, 0]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈
      pps table1X table1Y table1PQ table1PQ :=
    (table1_zero_slice_pps_iff 10 1).mpr ⟨by norm_num, by norm_num⟩
  have hDom2 : (table2X 6, table2Y 6) ∈ nonnegNzDomain table2X table2Y table1PQ table1PQ :=
    ⟨dmu_mem_pps _ _ _ _ 6, (table2X_nonneg_ne 6).1, (table2X_nonneg_ne 6).2,
      (table2Y_nonneg_ne 6).1, (table2Y_nonneg_ne 6).2⟩
  obtain ⟨hDM, hDP, hFS, hFB, ⟨hF1, _, _, hVal1⟩, ⟨hF2, _, hVal2⟩, _⟩ :=
    dmuBarG_scores_and_projections (x2 := 10) (y1 := 1) (by norm_num) zero_lt_one hMem1
  have hEq1 : (![0, 1 - 9 * (1 : ℝ) / (8 * 10)] : Fin 2 → ℝ) = ![0, 71 / 80] := by
    ext i; fin_cases i <;> norm_num
  have hEq2 : (![8 * (10 : ℝ) / (9 * 1) - 1, 0] : Fin 2 → ℝ) = ![71 / 9, 0] := by
    ext r; fin_cases r <;> norm_num
  rw [hEq1] at hF1 hVal1
  rw [hEq2] at hF2 hVal2
  norm_num at hDM hDP hFS hFB hVal1 hVal2
  have hNSF : ∀ dM dP,
      NatSlackFeasible table2X table2Y table1PQ table1PQ ![0, 10] ![1, 0] dM dP ↔
        NatSlackFeasible table1X table1Y table1PQ table1PQ ![0, 10] ![1, 0] dM dP :=
    fun _ _ ↦ by simp only [natSlackFeasible_iff, pps_table2_eq_table1]
  rw [table2_DNatMinus_eq, table2_DNatPlus_eq, table2_FSNat_eq, table2_FBNat_eq, hXYEq.1, hXYEq.2]
  exact ⟨hDom2, hDM, hDP, hFS, hFB, (hNSF _ _).mpr hF1, by simpa [hNatPlus_zero] using hVal1,
    (hNSF _ _).mpr hF2, by simpa [gNatMinus_zero] using hVal2⟩

end Section5Table2

end Papers.arxiv_2404_14820
