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

public import Papers.arxiv_2408_04984.Regions

/-!
# Operating Diagrams in `(D, S_1^{in})` for `r < 1 / 2` (`\label{propstabstabDO1}` Items 1–3)

Formalizes Remark A.5 (`HFH-24-08-09.tex`, lines 1986–1989), the explicit operating-parameter
region sets of Table 8 for `r ∈ (0, 1 / 2)`, shared regime-builder
lemmas, and Proposition 5.2 (`\label{propstabstabDO1}` Items 1–3) for regions `\mathcal{J}_0`
through `\mathcal{J}_{15}`. Regions `\mathcal{J}_{16}` through `\mathcal{J}_{31}`, pairwise
disjointness (`pairwise_disjoint_DO123`), and benchmark slice theorems on `FigDO1`–`FigDO3` live in
`OperatingDiagramsDO123Slices`.

## Formalization Notes

In `arXiv:2408.04984v1` (`HFH-24-08-09.tex`), Table 8 (`\label{TabRegionCondDO123}`,
lines 2398–2568) contains the following boundary typos and figure-specific omissions relative to
the steady-state behaviors of Table 6:

1. **Closed lower brackets on `\gamma_1`**: rows `\mathcal{J}_1` and `\mathcal{J}_2` (lines 2464,
   2465, 2524) print `[\lambda_1^2, +\infty)` instead of strict open `(\lambda_1^2, \lambda_1^1)`
   (note `\lambda_1^1 = +\infty` on `D > D_2^*` for `FigDO1`/`FigDO3` since `r_1 m_1 < D_2^*`; at
   `S_1^{in} = \lambda_1^2`, `\mathcal{E}_{00}^{10}` does not exist).
2. **Subscript typo on `\mathcal{J}_{20}`** (line 2440): prints `r_2 m_2` instead of `r_2 m_1`.
3. **Duplicate rows `\mathcal{J}_{10}` vs `\mathcal{J}_{24}`** (lines 2469/2487 and 2477/2495):
   both rows print `S_1^{in} ∈ (F_{22}, +\infty)` and `D ∈ (D_1^*, \min(r_2 m_1, D_1^m, D_2^m))`,
   whereas `\mathcal{J}_{10}` (`FigDO1`, `\mathcal{E}_{10}^{10}` and `\mathcal{E}_{11}^{11}`
   present) requires `D < r_1 m_1` and `\max(\lambda_1^1, F_{12}, F_{22}) < S_1^{in}`, while
   `\mathcal{J}_{24}` (`FigDO2`, `\mathcal{E}_{10}^{10}` absent) requires
   `\max(\lambda_1^2, F_{22}) < S_1^{in} < \lambda_1^1` (with `\lambda_1^1 = +\infty` on `FigDO2`
   since `r_1 m_1 < D_1^*`).
4. **General-kinetics boundary guards**:
   * `\mathcal{J}_5` in `S_2^{in} > S_2^m` (line 2486) prints `(D_1^m, r_1 m_1)` (empty on `FigDO2`
     where `r_1 m_1 < D_1^m`), repaired to `(D_1^m, \min(r_2 m_1, D_2^*))` matching line 2546;
   * `\mathcal{J}_{13}` (line 2472) prints `(\lambda_1^2, \max(\lambda_1^1, F_{22}))` instead of
     `(\lambda_1^2, \min(\lambda_1^1, F_{22}))`, and `\mathcal{J}_{16}` (line 2423) prints
     `(\lambda_1^2, \lambda_1^1)` instead of `(\lambda_1^2, \min(\lambda_1^1, F_{22}))`;
   * `\mathcal{J}_{21}` and `\mathcal{J}_{22}` (lines 2492–2493) omit `D < D_1^*` (automatic on
     `FigDO2` since `r_1 m_1 < D_1^*`), and `\mathcal{J}_2, \mathcal{J}_3` omit `D_1^m < D`;
   * `\mathcal{J}_1` in `S_2^{in} < S_2^m` (lines 2524, 2538) reverses the union order of
     `(D_2^*, D_2^m)` with `(\lambda_1^2, \min(\lambda_1^1, F_{21}))` and `(D_2^m, +\infty)` with
     `(\lambda_1^2, \lambda_1^1)`;
   * `\mathcal{J}_{27}` (lines 2527, 2541) prints `(F_{22}, +\infty)` and `r_2 m_1` instead of
     `(\max(F_{12}, F_{22}), +\infty)` and `r_1 m_1`, and `\mathcal{J}_6`–`\mathcal{J}_{10}`,
     `\mathcal{J}_{14}`, `\mathcal{J}_{24}`, `\mathcal{J}_{28}`–`\mathcal{J}_{31}` carry
     `\phi_1 > 0`, `\phi_2 < 0`, `S_1^{in} < F_{22}`, `F_{12} < S_1^{in}`, `S_2^{in} >
     \lambda_2^{21}`, or `S_2^{in} \le \lambda_2^{22}` (discharged unconditionally on
     `FigDO1`–`FigDO3`).
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Remark A.5 (`HFH-24-08-09.tex`, lines 1986–1989) -/

/-- **Remark A.5(b)**: for the `FigDO3` parameter set (`r = 1 / 3`, `S_2^{in} = 10 < S_2^m`,
`m_1 = 0.6`), `\phi_1 > 0` holds unconditionally whenever `\lambda_1^1 < S_1^{in}`. -/
theorem remA5_figDO3_phi1_pos {op : SerialOpParams} (hr : op.r = 1 / 3) (hs2 : op.s2In = 10)
    (hl1 : lambda1One op tabMonod06 (6 / 10) < (op.s1In : WithTop ℝ)) :
    (0 : WithBot ℝ) < phi1 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
  have hDm : op.D < op.r₁ * (6 / 10) :=
    (lambda1One_ne_top_iff op tabMonod06_isMono).mp (ne_top_of_lt hl1)
  have hD₂_lt : op.D₂ < tabHaldane op.s2In := by
    rw [op.r₁_def, hr] at hDm
    rw [op.D₂_def, op.r₂_def, hr, hs2, tabHaldane_def, haldaneGrowth_def]
    have hD2 : op.D / (1 - 1 / 3 : ℝ) < 3 / 10 := by
      rw [div_lt_iff₀ (by norm_num)]; linarith
    have hnum : (3 / 10 : ℝ) <
        74 / 100 * 10 / (928 / 100 + 10 + 10 ^ 2 / 256) := by norm_num
    linarith [hD2, hnum]
  have hl21 : lambda21Two op tabHaldane tabHaldanePeak < (op.s2In : WithTop ℝ) :=
    ((lt_apply_iff_btwn_lambda2 tabHaldane_isInhibited op.s2In_nonneg op.D₂_pos).mp hD₂_lt).1
  exact lem2D_phi1_pos tabMonod06_isMono hl1 hl21

/-- Rational bounds `48 < S_2^m < 49` for the tabulated Haldane inhibition peak. -/
theorem tabHaldanePeak_bounds : 48 < tabHaldanePeak ∧ tabHaldanePeak < 49 := by
  have hp_pos : 0 < tabHaldanePeak := haldanePeak_pos (by norm_num) (by norm_num)
  have hp_sq : tabHaldanePeak ^ 2 = (928 / 100 : ℝ) * 256 :=
    haldanePeak_sq (by norm_num) (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma remA5_phi2_sign_aux {s2In : ℝ} (hs2_10_or_150 : s2In = 150 ∨ s2In = 10) :
    ∃ op₁ op₂ : SerialOpParams,
      op₁.r = 1 / 3 ∧ op₁.s2In = s2In ∧ op₁.D < D2Star op₁ tabHaldane ∧
        lambda1One op₁ tabMonod06 (6 / 10) < (op₁.s1In : WithTop ℝ) ∧
        phi2 tabStoich op₁ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak < (0 : WithBot ℝ) ∧
      op₂.r = 1 / 3 ∧ op₂.s2In = s2In ∧ op₂.D < D2Star op₂ tabHaldane ∧
        lambda1One op₂ tabMonod06 (6 / 10) < (op₂.s1In : WithTop ℝ) ∧
        (0 : WithBot ℝ) < phi2 tabStoich op₂ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
  have hs2_nn : 0 ≤ s2In := by rcases hs2_10_or_150 with rfl | rfl <;> norm_num
  have hμ_gt : (3 / 8 : ℝ) < tabHaldane s2In := by
    rcases hs2_10_or_150 with rfl | rfl <;> rw [tabHaldane_def, haldaneGrowth_def] <;> norm_num
  let op₁ : SerialOpParams :=
    ⟨1 / 20, 1 / 3, 10, s2In, by norm_num, by norm_num, by norm_num, by norm_num, hs2_nn⟩
  let op₂ : SerialOpParams :=
    ⟨3 / 20, 1 / 3, 5000, s2In, by norm_num, by norm_num, by norm_num, by norm_num, hs2_nn⟩
  have hD2_1 : op₁.D < D2Star op₁ tabHaldane := by
    change (1 / 20 : ℝ) < (1 - 1 / 3) * tabHaldane s2In; linarith
  have hD2_2 : op₂.D < D2Star op₂ tabHaldane := by
    change (3 / 20 : ℝ) < (1 - 1 / 3) * tabHaldane s2In; linarith
  have hl1_1 : lambda1One op₁ tabMonod06 (6 / 10) < (op₁.s1In : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_lt_iff_apply_gt tabMonod06_isMono op₁.s1In_nonneg op₁.D₁_pos]
    change (1 / 20 : ℝ) / (1 / 3) < monodGrowth (6 / 10) (71 / 10) 10
    rw [monodGrowth_def]; norm_num
  have hl1_2 : lambda1One op₂ tabMonod06 (6 / 10) < (op₂.s1In : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_lt_iff_apply_gt tabMonod06_isMono op₂.s1In_nonneg op₂.D₁_pos]
    change (3 / 20 : ℝ) / (1 / 3) < monodGrowth (6 / 10) (71 / 10) 5000
    rw [monodGrowth_def]; norm_num
  have hphi2_neg :
      phi2 tabStoich op₁ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak < (0 : WithBot ℝ) := by
    rw [phi2_lt_zero_iff]
    have hx_ub : x12SolE10 tabStoich op₁ tabMonod06 (6 / 10) < op₁.s1In / tabStoich.k₁ :=
      (x12SolE10_mem_Ioo tabMonod06_isMono hl1_1).2
    have hsum_lt :
        op₁.s2In + tabStoich.k₂ * x12SolE10 tabStoich op₁ tabMonod06 (6 / 10) < 200 := by
      have hk := mul_lt_mul_of_pos_left hx_ub tabStoich.k₂_pos
      have hk_num : tabStoich.k₂ * (op₁.s1In / tabStoich.k₁) < 30 := by
        change (1165 / 10 : ℝ) * (10 / (4214 / 100)) < 30; norm_num
      change s2In + tabStoich.k₂ * x12SolE10 tabStoich op₁ tabMonod06 (6 / 10) < 200
      rcases hs2_10_or_150 with rfl | rfl <;> linarith
    have h200_lt : ((200 : ℝ) : WithTop ℝ) < lambda22Two op₁ tabHaldane tabHaldanePeak := by
      have hbtwn : op₁.D₂ < tabHaldane 200 := by
        change (1 / 20 : ℝ) / (1 - 1 / 3) < _; rw [tabHaldane_def, haldaneGrowth_def]; norm_num
      exact ((lt_apply_iff_btwn_lambda2 tabHaldane_isInhibited (by norm_num) op₁.D₂_pos).mp
        hbtwn).2
    exact (WithTop.coe_lt_coe.mpr hsum_lt).trans h200_lt
  have hphi2_pos :
      (0 : WithBot ℝ) < phi2 tabStoich op₂ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
    refine zero_lt_phi2_of_max_F22_lambda1One_lt tabMonod06_isMono hl1_2 ?_
    have hl12_lt : lambda1Two op₂ tabMonod06 (6 / 10) < ((10 : ℝ) : WithTop ℝ) := by
      rw [lambda1Two_def, lambda1_lt_iff_apply_gt tabMonod06_isMono (by norm_num) op₂.D₂_pos]
      change (3 / 20 : ℝ) / (1 - 1 / 3) < monodGrowth (6 / 10) (71 / 10) 10
      rw [monodGrowth_def]; norm_num
    have hl22_lt : lambda22Two op₂ tabHaldane tabHaldanePeak < ((1000 : ℝ) : WithTop ℝ) := by
      have hap : tabHaldane 1000 < op₂.D₂ := by
        change _ < (3 / 20 : ℝ) / (1 - 1 / 3); rw [tabHaldane_def, haldaneGrowth_def]; norm_num
      rcases (apply_lt_iff_not_mem_lambda2 tabHaldane_isInhibited (by norm_num) op₂.D₂_pos).mp
          hap with hlt21 | hgt22
      · exfalso
        have hD₂_le : op₂.D₂ ≤ tabHaldane tabHaldanePeak := by
          rw [D2Star_def, op₂.r₂_def] at hD2_2; rw [op₂.D₂_def, op₂.r₂_def]
          have h13 : (0 : ℝ) < 1 - 1 / 3 := by norm_num
          exact ((div_lt_div_iff_of_pos_right h13).mpr (by linarith [hD2_2])).le.trans
            ((mul_div_cancel_left₀ _ h13.ne').le.trans (tabHaldane_isInhibited.le_peak hs2_nn))
        have hlt_sm : (1000 : ℝ) < tabHaldanePeak := WithTop.coe_lt_coe.mp
          (hlt21.trans_le (lambda21_le_s2m tabHaldane_isInhibited op₂.D₂_pos hD₂_le))
        linarith [tabHaldanePeak_bounds.2]
      · exact hgt22
    obtain ⟨l₁₂, hl₁₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl12_lt)
    obtain ⟨l₂₂, hl₂₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22_lt)
    have hl₁₂_r : l₁₂ < 10 := WithTop.coe_lt_coe.mp (hl₁₂ ▸ hl12_lt)
    have hl₂₂_r : l₂₂ < 1000 := WithTop.coe_lt_coe.mp (hl₂₂ ▸ hl22_lt)
    rw [F22_def, ← hl₁₂, ← hl₂₂, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change l₁₂ + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂ - s2In) < 5000
    rcases hs2_10_or_150 with rfl | rfl <;> linarith
  exact ⟨op₁, op₂, rfl, rfl, hD2_1, hl1_1, hphi2_neg, rfl, rfl, hD2_2, hl1_2, hphi2_pos⟩

/-- **Remark A.5(a)**: for the `TabParamVal` / `FigDO1` parameter set (`r = 1 / 3`,
`S_2^{in} = 150 > S_2^m`, `m_1 = 0.6`), `\phi_2` changes sign on `D < D_2^*` and
`\lambda_1^1 < S_1^{in}`. -/
theorem remA5_tabParamVal_phi2_changes_sign :
    ∃ op₁ op₂ : SerialOpParams,
      op₁.r = 1 / 3 ∧ op₁.s2In = 150 ∧ op₁.D < D2Star op₁ tabHaldane ∧
        lambda1One op₁ tabMonod06 (6 / 10) < (op₁.s1In : WithTop ℝ) ∧
        phi2 tabStoich op₁ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak < (0 : WithBot ℝ) ∧
      op₂.r = 1 / 3 ∧ op₂.s2In = 150 ∧ op₂.D < D2Star op₂ tabHaldane ∧
        lambda1One op₂ tabMonod06 (6 / 10) < (op₂.s1In : WithTop ℝ) ∧
        (0 : WithBot ℝ) < phi2 tabStoich op₂ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
  remA5_phi2_sign_aux (Or.inl rfl)

/-- **Remark A.5(c)**: for the `FigDO3` parameter set (`r = 1 / 3`, `S_2^{in} = 10 < S_2^m`,
`m_1 = 0.6`), `\phi_2` also changes sign on `D < D_2^*` and `\lambda_1^1 < S_1^{in}`. -/
theorem remA5_figDO3_phi2_changes_sign :
    ∃ op₁ op₂ : SerialOpParams,
      op₁.r = 1 / 3 ∧ op₁.s2In = 10 ∧ op₁.D < D2Star op₁ tabHaldane ∧
        lambda1One op₁ tabMonod06 (6 / 10) < (op₁.s1In : WithTop ℝ) ∧
        phi2 tabStoich op₁ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak < (0 : WithBot ℝ) ∧
      op₂.r = 1 / 3 ∧ op₂.s2In = 10 ∧ op₂.D < D2Star op₂ tabHaldane ∧
        lambda1One op₂ tabMonod06 (6 / 10) < (op₂.s1In : WithTop ℝ) ∧
        (0 : WithBot ℝ) < phi2 tabStoich op₂ tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
  remA5_phi2_sign_aux (Or.inr rfl)

/-! ## 2. Explicit Region Sets of Table 8 (`\label{TabRegionCondDO123}`, `r < 1 / 2`) -/

/-- Region `\mathcal{J}_0` of Table 8 (`\label{TabRegionCondDO123}`, `r < 1 / 2`). -/
def regionDO123_J0 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁ ∧
    ((s₂m < op.s2In ∧ D2Max op μ₂ s₂m < op.D) ∨ (op.s2In < s₂m ∧ D2Star op μ₂ < op.D))}

/-- Region `\mathcal{J}_1` of Table 8 (`\label{TabRegionCondDO123}`, repaired open lower bound). -/
def regionDO123_J1 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧
    ((s₂m < op.s2In ∧ D2Max op μ₂ s₂m < op.D) ∨ (op.s2In < s₂m ∧ D2Max op μ₂ s₂m < op.D) ∨
      (op.s2In < s₂m ∧ op.D ∈ Ioo (D2Star op μ₂) (D2Max op μ₂ s₂m) ∧
        (op.s1In : WithTop ℝ) < F21 sc op μ₁ μ₂ m₁ s₂m))}

/-- Region `\mathcal{J}_2` of Table 8 (`\label{TabRegionCondDO123}`, repaired open bounds). -/
def regionDO123_J2 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (max (D1Max op μ₂ s₂m) (D2Star op μ₂)) (D2Max op μ₂ s₂m) ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_3` of Table 8. -/
def regionDO123_J3 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (max (D1Max op μ₂ s₂m) (D2Star op μ₂)) (D2Max op μ₂ s₂m) ∧
    (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}

/-- Region `\mathcal{J}_4` of Table 8. -/
def regionDO123_J4 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁ ∧
    ((s₂m < op.s2In ∧ op.D ∈ Ioo (D1Max op μ₂ s₂m) (D2Star op μ₂)) ∨
      (op.s2In < s₂m ∧ op.D ∈ Ioo (D1Star op μ₂) (D2Star op μ₂)))}

/-- Region `\mathcal{J}_5` of Table 8 (`\label{TabRegionCondDO123}`, repaired `r_2 m_1`). -/
def regionDO123_J5 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    ((s₂m < op.s2In ∧ op.D ∈ Ioo (D1Max op μ₂ s₂m) (min (op.r₂ * m₁) (D2Star op μ₂))) ∨
      (op.s2In < s₂m ∧ op.D ∈ Ioo (D1Star op μ₂) (min (op.r₂ * m₁) (D2Star op μ₂))))}

/-- Region `\mathcal{J}_6` of Table 8. -/
def regionDO123_J6 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D ∈ Ioo (D1Max op μ₂ s₂m) (min (op.r₁ * m₁) (D2Max op μ₂ s₂m)) ∧
    lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_7` of Table 8. -/
def regionDO123_J7 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D ∈ Ioo (D1Max op μ₂ s₂m) (min (op.r₁ * m₁) (D2Max op μ₂ s₂m)) ∧
    lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_8` of Table 8. -/
def regionDO123_J8 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧
    op.D ∈ Ioo (D1Max op μ₂ s₂m) (min (op.r₂ * m₁) (min (D2Star op μ₂) (D2Max op μ₂ s₂m))) ∧
    F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_9` of Table 8. -/
def regionDO123_J9 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧
    op.D ∈ Ioo (D1Max op μ₂ s₂m) (min (op.r₁ * m₁) (min (op.r₂ * m₁) (D2Max op μ₂ s₂m))) ∧
    lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m ∧
    max (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{10}` of Table 8 (`\label{TabRegionCondDO123}`, separated from `J_{24}`). -/
def regionDO123_J10 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Max op μ₂ s₂m))) ∧
    (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m ∧
    max (lambda1One op μ₁ m₁) (max (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m)) <
      (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{11}` of Table 8. -/
def regionDO123_J11 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Max op μ₂ s₂m))) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{12}` of Table 8. -/
def regionDO123_J12 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Max op μ₂ s₂m))) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧
    phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_{13}` of Table 8 (`\label{TabRegionCondDO123}`, repaired `\min`). -/
def regionDO123_J13 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₂ * m₁) (min (D1Max op μ₂ s₂m) (D2Max op μ₂ s₂m))) ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m)}

/-- Region `\mathcal{J}_{14}` of Table 8. -/
def regionDO123_J14 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (D1Max op μ₂ s₂m) (D2Max op μ₂ s₂m)) ∧
    (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}

/-- Region `\mathcal{J}_{15}` of Table 8. -/
def regionDO123_J15 (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D < D1Star op μ₂ ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}

/-- Region `\mathcal{J}_{16}` of Table 8 (`\label{TabRegionCondDO123}`, repaired `\min`). -/
def regionDO123_J16 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D < min (op.r₂ * m₁) (D1Star op μ₂) ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m)}

/-- Region `\mathcal{J}_{17}` of Table 8. -/
def regionDO123_J17 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D < min (op.r₁ * m₁) (D1Star op μ₂) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_{18}` of Table 8. -/
def regionDO123_J18 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D < min (op.r₁ * m₁) (D1Star op μ₂) ∧
    F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_{19}` of Table 8. -/
def regionDO123_J19 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D < min (op.r₁ * m₁) (D1Star op μ₂) ∧
    F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{20}` of Table 8 (`\label{TabRegionCondDO123}`, repaired `r_2 m_1`). -/
def regionDO123_J20 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.D < min (op.r₁ * m₁) (min (op.r₂ * m₁) (D1Star op μ₂)) ∧
    max (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{21}` of Table 8. -/
def regionDO123_J21 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧ op.D < min (op.r₁ * m₁) (D1Star op μ₂) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{22}` of Table 8. -/
def regionDO123_J22 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧ op.D < min (op.r₁ * m₁) (D1Star op μ₂) ∧
    max (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{23}` of Table 8. -/
def regionDO123_J23 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧ op.D < min (op.r₂ * m₁) (D1Star op μ₂) ∧
    F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{24}` of Table 8 (`\label{TabRegionCondDO123}`, separated from `J_{10}`). -/
def regionDO123_J24 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₂ * m₁) (min (D1Max op μ₂ s₂m) (D2Max op μ₂ s₂m))) ∧
    (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m ∧
    max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{25}` of Table 8. -/
def regionDO123_J25 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.s2In < s₂m ∧
    op.D ∈ Ioo (D2Star op μ₂) (min (op.r₂ * m₁) (D2Max op μ₂ s₂m)) ∧
    F21 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m)}

/-- Region `\mathcal{J}_{26}` of Table 8. -/
def regionDO123_J26 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.s2In < s₂m ∧
    op.D ∈ Ioo (D2Star op μ₂) (min (op.r₂ * m₁) (D2Max op μ₂ s₂m)) ∧
    F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{27}` of Table 8. -/
def regionDO123_J27 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.s2In < s₂m ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Star op μ₂))) ∧
    max (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{28}` of Table 8. -/
def regionDO123_J28 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.s2In < s₂m ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Star op μ₂))) ∧
    F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{29}` of Table 8. -/
def regionDO123_J29 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.s2In < s₂m ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Star op μ₂))) ∧
    F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_{30}` of Table 8. -/
def regionDO123_J30 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.s2In < s₂m ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Star op μ₂))) ∧
    F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_{31}` of Table 8. -/
def regionDO123_J31 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | op.r < 1 / 2 ∧ op.s2In < s₂m ∧
    op.D ∈ Ioo (D1Star op μ₂) (min (op.r₁ * m₁) (min (D1Max op μ₂ s₂m) (D2Star op μ₂))) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (F11 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Indexed family of the 32 regions of Table 8. -/
def regionDO123 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : ℕ → Set SerialOpParams
  | 0 => regionDO123_J0 μ₁ μ₂ m₁ s₂m | 1 => regionDO123_J1 sc μ₁ μ₂ m₁ s₂m
  | 2 => regionDO123_J2 μ₁ μ₂ m₁ s₂m | 3 => regionDO123_J3 μ₁ μ₂ m₁ s₂m
  | 4 => regionDO123_J4 μ₁ μ₂ m₁ s₂m | 5 => regionDO123_J5 sc μ₁ μ₂ m₁ s₂m
  | 6 => regionDO123_J6 sc μ₁ μ₂ m₁ s₂m | 7 => regionDO123_J7 sc μ₁ μ₂ m₁ s₂m
  | 8 => regionDO123_J8 sc μ₁ μ₂ m₁ s₂m | 9 => regionDO123_J9 sc μ₁ μ₂ m₁ s₂m
  | 10 => regionDO123_J10 sc μ₁ μ₂ m₁ s₂m | 11 => regionDO123_J11 sc μ₁ μ₂ m₁ s₂m
  | 12 => regionDO123_J12 sc μ₁ μ₂ m₁ s₂m | 13 => regionDO123_J13 sc μ₁ μ₂ m₁ s₂m
  | 14 => regionDO123_J14 μ₁ μ₂ m₁ s₂m | 15 => regionDO123_J15 μ₁ μ₂ m₁
  | 16 => regionDO123_J16 sc μ₁ μ₂ m₁ s₂m | 17 => regionDO123_J17 sc μ₁ μ₂ m₁ s₂m
  | 18 => regionDO123_J18 sc μ₁ μ₂ m₁ s₂m | 19 => regionDO123_J19 sc μ₁ μ₂ m₁ s₂m
  | 20 => regionDO123_J20 sc μ₁ μ₂ m₁ s₂m | 21 => regionDO123_J21 sc μ₁ μ₂ m₁ s₂m
  | 22 => regionDO123_J22 sc μ₁ μ₂ m₁ s₂m | 23 => regionDO123_J23 sc μ₁ μ₂ m₁ s₂m
  | 24 => regionDO123_J24 sc μ₁ μ₂ m₁ s₂m | 25 => regionDO123_J25 sc μ₁ μ₂ m₁ s₂m
  | 26 => regionDO123_J26 sc μ₁ μ₂ m₁ s₂m | 27 => regionDO123_J27 sc μ₁ μ₂ m₁ s₂m
  | 28 => regionDO123_J28 sc μ₁ μ₂ m₁ s₂m | 29 => regionDO123_J29 sc μ₁ μ₂ m₁ s₂m
  | 30 => regionDO123_J30 sc μ₁ μ₂ m₁ s₂m | _ => regionDO123_J31 sc μ₁ μ₂ m₁ s₂m

/-! ## 3. Regime Builders (`\label{propstabstabDO1}` Shared Helpers) -/

section HelpersDO123

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
variable (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

omit h₂ in
/-- For `r < 1 / 2`, `r₁ * m₁ < r₂ * m₁`. -/
theorem r1_mul_lt_r2_mul (hr : op.r < 1 / 2) : op.r₁ * m₁ < op.r₂ * m₁ :=
  mul_lt_mul_of_pos_right (by rw [op.r₁_def, op.r₂_def]; linarith) h₁.m₁_pos

omit h₂ in
private lemma min_lambda1_eq_two (hr : op.r < 1 / 2) :
    min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) = lambda1Two op μ₁ m₁ := by
  refine min_eq_right ?_
  by_cases hD : op.D < op.r₂ * m₁
  · exact (lambda1Two_lt_lambda1One h₁ hr hD).le
  · rw [(lambda1One_eq_top_iff op h₁).mpr ((r1_mul_lt_r2_mul h₁ hr).le.trans (not_lt.mp hD))]
    exact le_top

omit h₂ in
private lemma lt_lambda1One_of_lt_lambda1Two (hr : op.r < 1 / 2)
    (hs12 : (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁) :
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ :=
  hs12.trans_le (by rw [← min_lambda1_eq_two h₁ hr]; exact min_le_left _ _)

omit h₁ in
/-- Bracket `\lambda_2^{11} < S_2^{in} < \lambda_2^{12}` whenever `D < D_1^*`. -/
theorem btwn_lambda2One_of_lt_D1Star (hDs : op.D < D1Star op μ₂) :
    lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
      (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m := by
  rw [lambda21One_def, lambda22One_def, ← lt_apply_iff_btwn_lambda2 h₂ op.s2In_nonneg op.D₁_pos,
    op.D₁_def, div_lt_iff₀ op.r₁_pos, mul_comm, ← D1Star_def]
  exact hDs

omit h₁ in
/-- Bracket `\lambda_2^{21} < S_2^{in} < \lambda_2^{22}` whenever `D < D_2^*`. -/
theorem btwn_lambda2Two_of_lt_D2Star (hDs : op.D < D2Star op μ₂) :
    lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
      (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m := by
  rw [lambda21Two_def, lambda22Two_def, ← lt_apply_iff_btwn_lambda2 h₂ op.s2In_nonneg op.D₂_pos,
    op.D₂_def, div_lt_iff₀ op.r₂_pos, mul_comm, ← D2Star_def]
  exact hDs

omit h₁ in
/-- For `r < 1 / 2`, `D < D_1^*` implies `D < D_2^*`. -/
theorem lt_D2Star_of_lt_D1Star (hr : op.r < 1 / 2) (hD1s : op.D < D1Star op μ₂) :
    op.D < D2Star op μ₂ := by
  rcases op.s2In_nonneg.eq_or_lt with h0 | hp
  · exfalso; rw [D1Star_eq_zero_of_s2In_eq_zero h₂ h0.symm] at hD1s; exact op.D_pos.not_ge hD1s.le
  · exact hD1s.trans ((D1Star_lt_D2Star_iff h₂ hp).mpr hr)

omit h₁ in
/-- For `r < 1 / 2`, `D_2^* < D` implies `D_1^* < D`. -/
theorem D1Star_lt_of_D2Star_lt (hr : op.r < 1 / 2) (hD2s : D2Star op μ₂ < op.D) :
    D1Star op μ₂ < op.D := by
  rcases op.s2In_nonneg.eq_or_lt with h0 | hp
  · rw [D1Star_eq_zero_of_s2In_eq_zero h₂ h0.symm]; exact op.D_pos
  · exact ((D1Star_lt_D2Star_iff h₂ hp).mpr hr).trans hD2s

omit h₁ in
/-- For `S_2^m < S_2^{in}` and `D ≤ D_1^m`, `\lambda_2^{11} < S_2^{in}`. -/
theorem lambda21One_lt_of_s2m_lt (hs2 : s₂m < op.s2In) (hD : op.D ≤ D1Max op μ₂ s₂m) :
    lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  have hle : lambda21One op μ₂ s₂m ≤ (s₂m : WithTop ℝ) := by
    rw [lambda21One_def]
    exact lambda21_le_s2m h₂ op.D₁_pos
      (by rw [op.D₁_def, div_le_iff₀ op.r₁_pos, mul_comm, ← D1Max_def]; exact hD)
  exact hle.trans_lt (WithTop.coe_lt_coe.mpr hs2)

omit h₁ in
/-- For `S_2^m < S_2^{in}` and `D ≤ D_2^m`, `\lambda_2^{21} < S_2^{in}`. -/
theorem lambda21Two_lt_of_s2m_lt (hs2 : s₂m < op.s2In) (hD : op.D ≤ D2Max op μ₂ s₂m) :
    lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  have hle : lambda21Two op μ₂ s₂m ≤ (s₂m : WithTop ℝ) := by
    rw [lambda21Two_def]
    exact lambda21_le_s2m h₂ op.D₂_pos
      (by rw [op.D₂_def, div_le_iff₀ op.r₂_pos, mul_comm, ← D2Max_def]; exact hD)
  exact hle.trans_lt (WithTop.coe_lt_coe.mpr hs2)

omit h₁ in
/-- For `S_2^m < S_2^{in}` and `D_1^* < D ≤ D_1^m`, `\lambda_2^{12} < S_2^{in}`. -/
theorem lambda22One_lt_of_s2m_lt_of_D1Star_lt (hs2 : s₂m < op.s2In)
    (hDs : D1Star op μ₂ < op.D) (hDm : op.D ≤ D1Max op μ₂ s₂m) :
    lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  have hap : μ₂ op.s2In < op.D₁ := by
    rw [op.D₁_def, lt_div_iff₀ op.r₁_pos, mul_comm, ← D1Star_def]; exact hDs
  rcases (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg op.D₁_pos).mp hap with hlt | hgt
  · exact False.elim (hlt.not_ge (lambda21One_lt_of_s2m_lt h₂ hs2 hDm).le)
  · exact hgt

omit h₁ in
private lemma lambda22Two_lt_of_s2m_lt_of_D2Star_lt (hs2 : s₂m < op.s2In)
    (hDs : D2Star op μ₂ < op.D) (hDm : op.D ≤ D2Max op μ₂ s₂m) :
    lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  have hap : μ₂ op.s2In < op.D₂ := by
    rw [op.D₂_def, lt_div_iff₀ op.r₂_pos, mul_comm, ← D2Star_def]; exact hDs
  rcases (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg op.D₂_pos).mp hap with hlt | hgt
  · exact False.elim (hlt.not_ge (lambda21Two_lt_of_s2m_lt h₂ hs2 hDm).le)
  · exact hgt

omit h₁ in
/-- For `S_2^{in} < S_2^m` and `D_1^* < D`, `S_2^{in} < \lambda_2^{11}`. -/
theorem lt_lambda21One_of_s2In_lt_of_D1Star_lt (hs2 : op.s2In < s₂m)
    (hDs : D1Star op μ₂ < op.D) : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
  by_cases hDm : op.D ≤ D1Max op μ₂ s₂m
  · have hap : μ₂ op.s2In < op.D₁ := by
      rw [op.D₁_def, lt_div_iff₀ op.r₁_pos, mul_comm, ← D1Star_def]; exact hDs
    rcases (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg op.D₁_pos).mp hap with hlt | hgt
    · exact hlt
    · have hge : (s₂m : WithTop ℝ) ≤ lambda22One op μ₂ s₂m := by
        rw [lambda22One_def]
        exact s2m_le_lambda22 h₂ op.D₁_pos
          (by rw [op.D₁_def, div_le_iff₀ op.r₁_pos, mul_comm, ← D1Max_def]; exact hDm)
      exact False.elim ((hgt.trans_le ((WithTop.coe_lt_coe.mpr hs2).le.trans hge)).false)
  · rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact not_le.mp hDm)]
    exact WithTop.coe_lt_top _

omit h₁ in
/-- For `S_2^{in} < S_2^m` and `D_2^* < D`, `S_2^{in} < \lambda_2^{21}`. -/
theorem lt_lambda21Two_of_s2In_lt_of_D2Star_lt (hs2 : op.s2In < s₂m)
    (hDs : D2Star op μ₂ < op.D) : (op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m := by
  by_cases hDm : op.D ≤ D2Max op μ₂ s₂m
  · have hap : μ₂ op.s2In < op.D₂ := by
      rw [op.D₂_def, lt_div_iff₀ op.r₂_pos, mul_comm, ← D2Star_def]; exact hDs
    rcases (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg op.D₂_pos).mp hap with hlt | hgt
    · exact hlt
    · have hge : (s₂m : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m := by
        rw [lambda22Two_def]
        exact s2m_le_lambda22 h₂ op.D₂_pos
          (by rw [op.D₂_def, div_le_iff₀ op.r₂_pos, mul_comm, ← D2Max_def]; exact hDm)
      exact False.elim ((hgt.trans_le ((WithTop.coe_lt_coe.mpr hs2).le.trans hge)).false)
  · rw [(lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact not_le.mp hDm)]
    exact WithTop.coe_lt_top _

/-- Absence of all 9 first-reactor / second-branch-first families when `S_1^{in} ≤ \lambda_1^1`
and `S_2^{in} ≤ \lambda_2^{11}`. -/
theorem tail_absent_all (hs11 : (op.s1In : WithTop ℝ) ≤ lambda1One op μ₁ m₁)
    (h21_1 : (op.s2In : WithTop ℝ) ≤ lambda21One op μ₂ s₂m) :
    E10_10_Absent sc op μ₁ μ₂ m₁ ∧ E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Absent sc op μ₁ μ₂ s₂m ∧
      E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E12_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  have h22_1 := h21_1.trans (lambda21_le_lambda22 h₂ op.D₁)
  ⟨e10_10_absent_of h₁ h₂ hs11, e10_11_absent_of h₁ h₂ (Or.inl hs11),
    e10_12_absent_of h₁ h₂ (Or.inl hs11), e01_01_absent_of h₁ h₂ h21_1,
    e02_01_absent_of h₁ h₂ h22_1, e01_11_absent_of h₁ h₂ (Or.inr h21_1),
    e02_11_absent_of h₁ h₂ (Or.inr h22_1),
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11)⟩

private lemma tail_absent_of_D1Max_lt (hD1m : D1Max op μ₂ s₂m < op.D) :
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m := by
  have h21 : lambda21One op μ₂ s₂m = ⊤ :=
    (lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)
  have h22 : lambda22One op μ₂ s₂m = ⊤ :=
    (lambda22One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)
  exact ⟨e01_01_absent_of h₁ h₂ (h21 ▸ le_top), e02_01_absent_of h₁ h₂ (h22 ▸ le_top),
    e01_11_absent_of h₁ h₂ (Or.inr (h21 ▸ le_top)),
    e02_11_absent_of h₁ h₂ (Or.inr (h22 ▸ le_top)),
    e11_11_absent_of h₁ h₂ (le_max_of_le_right
      (by rw [F11_def, h21, Fcurve_top_right]; exact le_top)),
    e12_11_absent_of h₁ h₂ (le_max_of_le_right
      (by rw [F12_def, h22, Fcurve_top_right]; exact le_top))⟩

private lemma tail_E01_unstable_both (hs2 : s₂m < op.s2In) (hD1s : D1Star op μ₂ < op.D)
    (hD1m : op.D < D1Max op μ₂ s₂m) (hDm1 : op.D < op.r₁ * m₁)
    (hs12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
      E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m := by
  have hl21_1 := lambda21One_lt_of_s2m_lt h₂ hs2 hD1m.le
  have hl22_1 := lambda22One_lt_of_s2m_lt_of_D1Star_lt h₂ hs2 hD1s hD1m.le
  have hcurv1 := propPositionCurv_one_gt_ge (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm1, by rw [← D1Max_def]; exact hD1m⟩)
    (by rw [← D1Star_def]; exact hD1s) hs2.le
  have hF12 : F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) := hcurv1.2.trans hs11
  exact ⟨e01_01_unstable_of h₁ h₂ hl21_1 ((min_le_right _ _).trans_lt hs12),
    e02_01_unstable_of h₁ h₂ hl22_1, e01_11_unstable_of h₁ h₂ hs12 hl21_1 hs11,
    e02_11_unstable_of h₁ h₂ hs12 hl22_1,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hcurv1.1.trans hF12))
      (by rw [← D1Max_def]; exact hD1m),
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Shared `E00`/`E01`/`E11` status block when `D < min(r₁ m₁, D₁^*)` and
`\lambda_1^1 < S_1^{in}`. -/
theorem block_lt_D1Star_base (hr : op.r < 1 / 2) (hDm1 : op.D < op.r₁ * m₁)
    (hD1s : op.D < D1Star op μ₂) (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
      E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m := by
  have hDm2 := hDm1.trans (r1_mul_lt_r2_mul h₁ hr)
  have hD2s := lt_D2Star_of_lt_D1Star h₂ hr hD1s
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hF21 := (propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)).1
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hb2.2.le, e00_10_unstable_of h₁ h₂ hs12 (Or.inl hs11),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (Or.inl hs11),
    e01_01_unstable_of h₁ h₂ hb1.1 ((min_le_right _ _).trans_lt hs12),
    e02_01_absent_of h₁ h₂ hb1.2.le, e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    e02_11_absent_of h₁ h₂ (Or.inr hb1.2.le),
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF11.trans hs11)) (by rw [← D1Max_def]; exact hD1m)⟩

/-- Shared `E00`/`E01` status block when `S_2^{in} < S_2^m`, `D_1^* < D < min(r₁ m₁, D_2^*)`, and
`\lambda_1^1 < S_1^{in}`. -/
theorem block_DO3_base (hr : op.r < 1 / 2) (hs2 : op.s2In < s₂m)
    (hD1s : D1Star op μ₂ < op.D) (hDm1 : op.D < op.r₁ * m₁)
    (hD2s : op.D < D2Star op μ₂) (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
      E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m := by
  have hDm2 := hDm1.trans (r1_mul_lt_r2_mul h₁ hr)
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11
  have h21_1 := lt_lambda21One_of_s2In_lt_of_D1Star_lt h₂ hs2 hD1s
  have h22_1 := h21_1.le.trans (lambda21_le_lambda22 h₂ op.D₁)
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have hF21 := (propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)).1
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hb2.2.le, e00_10_unstable_of h₁ h₂ hs12 (Or.inl hs11),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (Or.inl hs11),
    e01_01_absent_of h₁ h₂ h21_1.le, e02_01_absent_of h₁ h₂ h22_1,
    e01_11_absent_of h₁ h₂ (Or.inr h21_1.le), e02_11_absent_of h₁ h₂ (Or.inr h22_1)⟩

omit h₂ in
/-- Whenever `D < r_2 m_1` and `\lambda_2^{21} < S_2^{in}`, `F_{21} < \lambda_1^2`. -/
theorem F21_lt_lambda1Two_of_lt (hDm2 : op.D < op.r₂ * m₁)
    (hl21_2 : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ := by
  rw [F21_def]
  exact (Fcurve_lt_coe_iff ((lambda1Two_ne_top_iff op h₁).mpr hDm2)
    (ne_top_of_lt hl21_2)).1.mpr hl21_2

private lemma block_D1Max_E00_unstable (hr : op.r < 1 / 2) (hDm2 : op.D < op.r₂ * m₁)
    (hl21_2 : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hl22_2 : (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m)
    (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m := by
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11
  have hF21 := F21_lt_lambda1Two_of_lt (sc := sc) h₁ hDm2 hl21_2
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hl21_2 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hl22_2, e00_10_unstable_of h₁ h₂ hs12 (Or.inl hs11),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (Or.inl hs11)⟩

private lemma s2In_le_lambda22Two_of_lt_F22 (hDm2 : op.D < op.r₂ * m₁)
    (hD2m : op.D ≤ D2Max op μ₂ s₂m) (hs12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF22 : (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m) :
    (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m := by
  by_contra hlt; push Not at hlt
  have hF : F22 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ := by
    rw [F22_def]
    exact (Fcurve_lt_coe_iff ((lambda1Two_ne_top_iff op h₁).mpr hDm2)
      ((lambda22Two_ne_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hD2m))).1.mpr hlt
  exact (hF22.trans (hF.trans hs12)).false

end HelpersDO123

section RegionTheoremsDO123

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
variable (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

/-- Region `\mathcal{J}_0` (`r < 1 / 2`) implies `regionBehaviorJ0`. -/
theorem regionBehaviorJ0_of_mem_DO123 (hop : op ∈ regionDO123_J0 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ0 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs12, hD⟩
  have hs11 := lt_lambda1One_of_lt_lambda1Two h₁ hr hs12
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_two h₁ hr]; exact hs12
  have h12m := (D1Max_lt_D2Max_iff h₂).mpr hr
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rcases hD with ⟨_, hDm⟩ | ⟨hs2, hDs⟩
    · rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact h12m.trans hDm)]
      exact WithTop.coe_lt_top _
    · exact lt_lambda21One_of_s2In_lt_of_D1Star_lt h₂ hs2 (D1Star_lt_of_D2Star_lt h₂ hr hDs)
  have h21_2 : (op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m := by
    rcases hD with ⟨_, hDm⟩ | ⟨hs2, hDs⟩
    · rw [(lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hDm)]
      exact WithTop.coe_lt_top _
    · exact lt_lambda21Two_of_s2In_lt_of_D2Star_lt h₂ hs2 hDs
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_les_of h₁ h₂ hmin (Or.inl h21_1) (Or.inl h21_2),
    e00_01_absent_of h₁ h₂ h21_2.le,
    e00_02_absent_of h₁ h₂ (h21_2.le.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_absent_of h₁ h₂ hs12.le, e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_1` (`r < 1 / 2`) implies `regionBehaviorJ1`. -/
theorem regionBehaviorJ1_of_mem_DO123 (hop : op ∈ regionDO123_J1 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ1 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs12, hs11, hD⟩
  have h12m := (D1Max_lt_D2Max_iff h₂).mpr hr
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rcases hD with ⟨_, hDm⟩ | ⟨_, hDm⟩ | ⟨hs2, ⟨hDs, _⟩, _⟩
    · rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact h12m.trans hDm)]
      exact WithTop.coe_lt_top _
    · rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact h12m.trans hDm)]
      exact WithTop.coe_lt_top _
    · exact lt_lambda21One_of_s2In_lt_of_D1Star_lt h₂ hs2 (D1Star_lt_of_D2Star_lt h₂ hr hDs)
  have h21_2 : (op.s2In : WithTop ℝ) ≤ lambda21Two op μ₂ s₂m := by
    rcases hD with ⟨_, hDm⟩ | ⟨_, hDm⟩ | ⟨hs2, ⟨hDs, _⟩, _⟩
    · rw [(lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hDm)]; exact le_top
    · rw [(lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hDm)]; exact le_top
    · exact (lt_lambda21Two_of_s2In_lt_of_D2Star_lt h₂ hs2 hDs).le
  have hlo : op.r₂ * μ₂ s₂m < op.D ∨ ((op.s1In : WithTop ℝ) < F21 sc op μ₁ μ₂ m₁ s₂m ∨
      F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)) := by
    rcases hD with ⟨_, hDm⟩ | ⟨_, hDm⟩ | ⟨_, _, hF⟩
    · exact Or.inl (by rw [D2Max_def] at hDm; exact hDm)
    · exact Or.inl (by rw [D2Max_def] at hDm; exact hDm)
    · exact Or.inr (Or.inl hF)
  have hF21_le : (op.s1In : WithTop ℝ) ≤ F21 sc op μ₁ μ₂ m₁ s₂m := by
    rcases hD with ⟨_, hDm⟩ | ⟨_, hDm⟩ | ⟨_, _, hF⟩
    · rw [F21_def, (lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hDm),
        Fcurve_top_right]; exact le_top
    · rw [F21_def, (lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hDm),
        Fcurve_top_right]; exact le_top
    · exact hF.le
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_absent_of h₁ h₂ h21_2,
    e00_02_absent_of h₁ h₂ (h21_2.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_les_of h₁ h₂ hs12 hs11 (Or.inl h21_1) hlo,
    e00_11_absent_of h₁ h₂ (le_max_of_le_right hF21_le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right (hF21_le.trans (F21_le_F22 h₂))),
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_2` (`r < 1 / 2`) implies `regionBehaviorJ2`. -/
theorem regionBehaviorJ2_of_mem_DO123 (hop : op ∈ regionDO123_J2 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ2 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨_, hs2, ⟨hDlo, hD2m⟩, hs12, hs11⟩
  have hD1m := (le_max_left _ _).trans_lt hDlo
  have hD2s := (le_max_right _ _).trans_lt hDlo
  have h21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have h22_2 := lambda22Two_lt_of_s2m_lt_of_D2Star_lt h₂ hs2 hD2s hD2m.le
  have hDm2 := (lambda1Two_ne_top_iff op h₁).mp (ne_top_of_lt hs12)
  have hcurv2 := propPositionCurv_two_gt_ge (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm2, by rw [← D2Max_def]; exact hD2m⟩)
    (by rw [← D2Star_def]; exact hD2s) hs2.le
  have hF22 := hcurv2.2.trans hs12
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)]
    exact WithTop.coe_lt_top _
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ h21_2 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_unstable_of h₁ h₂ h22_2,
    e00_10_les_of h₁ h₂ hs12 hs11 (Or.inl h21_1) (Or.inr (Or.inr hF22)),
    e00_11_les_of h₁ h₂ (max_lt hs12 (hcurv2.1.trans hF22)) (by rw [← D2Max_def]; exact hD2m) hs11
      (Or.inl h21_1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_3` (`r < 1 / 2`) implies `regionBehaviorJ3`. -/
theorem regionBehaviorJ3_of_mem_DO123 (hop : op ∈ regionDO123_J3 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ3 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hDlo, hD2m⟩, hs12⟩
  have hD1m := (le_max_left _ _).trans_lt hDlo
  have hD2s := (le_max_right _ _).trans_lt hDlo
  have h21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have h22_2 := lambda22Two_lt_of_s2m_lt_of_D2Star_lt h₂ hs2 hD2s hD2m.le
  have hs11 := lt_lambda1One_of_lt_lambda1Two h₁ hr hs12
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_two h₁ hr]; exact hs12
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)]
    exact WithTop.coe_lt_top _
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_les_of h₁ h₂ hmin (Or.inl h21_1) (Or.inr h22_2),
    e00_01_les_of h₁ h₂ h21_2 (by rw [← D2Max_def]; exact hD2m) hmin (Or.inl h21_1),
    e00_02_unstable_of h₁ h₂ h22_2, e00_10_absent_of h₁ h₂ hs12.le,
    e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_4` (`r < 1 / 2`) implies `regionBehaviorJ4`. -/
theorem regionBehaviorJ4_of_mem_DO123 (hop : op ∈ regionDO123_J4 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ4 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs12, hD⟩
  have hs11 := lt_lambda1One_of_lt_lambda1Two h₁ hr hs12
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_two h₁ hr]; exact hs12
  have hD2s : op.D < D2Star op μ₂ := by rcases hD with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
  have hD2m : op.D < D2Max op μ₂ s₂m := by
    rcases hD with ⟨hs2, _⟩ | ⟨hs2, _⟩ <;>
      exact hD2s.trans (D2Star_lt_D2Max_of_ne h₂ (by linarith))
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rcases hD with ⟨_, hDm, _⟩ | ⟨hs2, hDs, _⟩
    · rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hDm)]
      exact WithTop.coe_lt_top _
    · exact lt_lambda21One_of_s2In_lt_of_D1Star_lt h₂ hs2 hDs
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inr hb2)),
    e00_01_les_of h₁ h₂ hb2.1 (by rw [← D2Max_def]; exact hD2m) hmin (Or.inl h21_1),
    e00_02_absent_of h₁ h₂ hb2.2.le, e00_10_absent_of h₁ h₂ hs12.le,
    e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_5` (`r < 1 / 2`) implies `regionBehaviorJ5`. -/
theorem regionBehaviorJ5_of_mem_DO123 (hop : op ∈ regionDO123_J5 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ5 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨_, hs12, hs1hi, hD⟩
  have hs11 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hDm2 : op.D < op.r₂ * m₁ := by
    rcases hD with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h.trans_le (min_le_left _ _)
  have hD2s : op.D < D2Star op μ₂ := by
    rcases hD with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h.trans_le (min_le_right _ _)
  have hD2m : op.D < D2Max op μ₂ s₂m := by
    rcases hD with ⟨hs2, _⟩ | ⟨hs2, _⟩ <;>
      exact hD2s.trans (D2Star_lt_D2Max_of_ne h₂ (by linarith))
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have hF21 := (propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)).1
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rcases hD with ⟨_, hDm, _⟩ | ⟨hs2, hDs, _⟩
    · rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hDm)]
      exact WithTop.coe_lt_top _
    · exact lt_lambda21One_of_s2In_lt_of_D1Star_lt h₂ hs2 hDs
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hb2.2.le,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inr ⟨hF21.trans hs12, hF22⟩)),
    e00_11_les_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (by rw [← D2Max_def]; exact hD2m) hs11
      (Or.inl h21_1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_6` (`r < 1 / 2`) implies `regionBehaviorJ6`. -/
theorem regionBehaviorJ6_of_mem_DO123 (hop : op ∈ regionDO123_J6 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ6 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, ⟨hD1m, hDhi⟩, hl21_2, hs11, hF22, hp1, hp2⟩
  have hDm2 := (hDhi.trans_le (min_le_left _ _)).trans (r1_mul_lt_r2_mul h₁ hr)
  have hD2m := hDhi.trans_le (min_le_right _ _)
  have hl22_2 : (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m := by
    by_contra hlt; exact hp2.not_gt (lem2D_phi2_pos h₁ hs11 (not_le.mp hlt))
  have hb := block_D1Max_E00_unstable (sc := sc) h₁ h₂ hr hDm2 hl21_2 hl22_2 hs11
  have ht := tail_absent_of_D1Max_lt (sc := sc) h₁ h₂ hD1m
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inr ⟨hp1, hp2⟩),
    e10_11_les_of h₁ h₂ hs11 hp1 (by rw [← D2Max_def]; exact hD2m)
      (Or.inl (by rw [← D1Max_def]; exact hD1m)),
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- Region `\mathcal{J}_7` (`r < 1 / 2`) implies `regionBehaviorJ7`. -/
theorem regionBehaviorJ7_of_mem_DO123 (hop : op ∈ regionDO123_J7 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ7 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, ⟨hD1m, hDhi⟩, hl21_2, hs11, hF22, hp2⟩
  have hDm2 := (hDhi.trans_le (min_le_left _ _)).trans (r1_mul_lt_r2_mul h₁ hr)
  have hD2m := hDhi.trans_le (min_le_right _ _)
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11
  have hl22_2 := s2In_le_lambda22Two_of_lt_F22 h₁ h₂ hDm2 hD2m.le hs12 hF22
  have hb := block_D1Max_E00_unstable (sc := sc) h₁ h₂ hr hDm2 hl21_2 hl22_2 hs11
  have ht := tail_absent_of_D1Max_lt (sc := sc) h₁ h₂ hD1m
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_les_of h₁ h₂ hs11 (Or.inl (by rw [← D1Max_def]; exact hD1m)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 (lem2D_phi1_pos h₁ hs11 hl21_2) (by rw [← D2Max_def]; exact hD2m)
      (Or.inl (by rw [← D1Max_def]; exact hD1m)),
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- Region `\mathcal{J}_8` (`r < 1 / 2`) implies `regionBehaviorJ8`. -/
theorem regionBehaviorJ8_of_mem_DO123 (hop : op ∈ regionDO123_J8 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ8 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨_, ⟨hD1m, hDhi⟩, hF22, hs11⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hD2s := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have hcurv2 := propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)
  have hs12 := hcurv2.2.trans hF22
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)]
    exact WithTop.coe_lt_top _
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hb2.2.le,
    e00_10_les_of h₁ h₂ hs12 hs11 (Or.inl h21_1) (Or.inr (Or.inr hF22)),
    e00_11_les_of h₁ h₂ (max_lt hs12 (hcurv2.1.trans hs12)) (by rw [← D2Max_def]; exact hD2m) hs11
      (Or.inl h21_1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22), ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_9` (`r < 1 / 2`) implies `regionBehaviorJ9`. -/
theorem regionBehaviorJ9_of_mem_DO123 (hop : op ∈ regionDO123_J9 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ9 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, ⟨hD1m, hDhi⟩, hl21_2, hl22_2, hmax⟩
  have hDm2 := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs11 := (le_max_left _ _).trans_lt hmax
  have hF22 := (le_max_right _ _).trans_lt hmax
  have hp2 := zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22
  have hb := block_D1Max_E00_unstable (sc := sc) h₁ h₂ hr hDm2 hl21_2 hl22_2 hs11
  have ht := tail_absent_of_D1Max_lt (sc := sc) h₁ h₂ hD1m
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
    e00_12_unstable_of h₁ h₂ (max_lt ((lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11) hF22),
    e10_10_les_of h₁ h₂ hs11 (Or.inl (by rw [← D1Max_def]; exact hD1m)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 (lem2D_phi1_pos h₁ hs11 hl21_2) (by rw [← D2Max_def]; exact hD2m)
      (Or.inl (by rw [← D1Max_def]; exact hD1m)),
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- Region `\mathcal{J}_{10}` (`r < 1 / 2`) implies `regionBehaviorJ10`. -/
theorem regionBehaviorJ10_of_mem_DO123 (hop : op ∈ regionDO123_J10 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ10 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hl22_2, hmax⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hDm2 := hDm1.trans (r1_mul_lt_r2_mul h₁ hr)
  have hs11 := (le_max_left _ _).trans_lt hmax
  have hF12 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmax
  have hF22 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hmax
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hp2 := zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22
  have hb := block_D1Max_E00_unstable (sc := sc) h₁ h₂ hr hDm2 hl21_2 hl22_2 hs11
  have ht := tail_E01_unstable_both (sc := sc) h₁ h₂ hs2 hD1s hD1m hDm1 hs12 hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 (lem2D_phi1_pos h₁ hs11 hl21_2)
      (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- Region `\mathcal{J}_{11}` (`r < 1 / 2`) implies `regionBehaviorJ11`. -/
theorem regionBehaviorJ11_of_mem_DO123 (hop : op ∈ regionDO123_J11 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ11 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hs11, hF22, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hDm2 := hDm1.trans (r1_mul_lt_r2_mul h₁ hr)
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hl22_2 := s2In_le_lambda22Two_of_lt_F22 h₁ h₂ hDm2 hD2m.le hs12 hF22
  have hF12 := (propPositionCurv_one_gt_ge (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm1, by rw [← D1Max_def]; exact hD1m⟩)
    (by rw [← D1Star_def]; exact hD1s) hs2.le).2.trans hs11
  have hb := block_D1Max_E00_unstable (sc := sc) h₁ h₂ hr hDm2 hl21_2 hl22_2 hs11
  have ht := tail_E01_unstable_both (sc := sc) h₁ h₂ hs2 hD1s hD1m hDm1 hs12 hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 (lem2D_phi1_pos h₁ hs11 hl21_2)
      (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- Region `\mathcal{J}_{12}` (`r < 1 / 2`) implies `regionBehaviorJ12`. -/
theorem regionBehaviorJ12_of_mem_DO123 (hop : op ∈ regionDO123_J12 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ12 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hs11, hF22, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hDm2 := hDm1.trans (r1_mul_lt_r2_mul h₁ hr)
  have hs12 := (lambda1Two_lt_lambda1One h₁ hr hDm2).trans hs11
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hl22_2 : (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m := by
    by_contra hlt; exact hp2.not_gt (lem2D_phi2_pos h₁ hs11 (not_le.mp hlt))
  have hF12 := (propPositionCurv_one_gt_ge (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm1, by rw [← D1Max_def]; exact hD1m⟩)
    (by rw [← D1Star_def]; exact hD1s) hs2.le).2.trans hs11
  have hb := block_D1Max_E00_unstable (sc := sc) h₁ h₂ hr hDm2 hl21_2 hl22_2 hs11
  have ht := tail_E01_unstable_both (sc := sc) h₁ h₂ hs2 hD1s hD1m hDm1 hs12 hs11
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inr ⟨lem2D_phi1_pos h₁ hs11 hl21_2, hp2⟩),
    e10_11_les_of h₁ h₂ hs11 (lem2D_phi1_pos h₁ hs11 hl21_2)
      (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- Region `\mathcal{J}_{13}` (`r < 1 / 2`) implies `regionBehaviorJ13`. -/
theorem regionBehaviorJ13_of_mem_DO123 (hop : op ∈ regionDO123_J13 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ13 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨_, hs2, ⟨hD1s, hDhi⟩, hs12, hs1hi⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs11 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hl21_1 := lambda21One_lt_of_s2m_lt h₂ hs2 hD1m.le
  have hl22_1 := lambda22One_lt_of_s2m_lt_of_D1Star_lt h₂ hs2 hD1s hD1m.le
  have hl22_2 := s2In_le_lambda22Two_of_lt_F22 h₁ h₂ hDm2 hD2m.le hs12 hF22
  have hF21 := F21_lt_lambda1Two_of_lt (sc := sc) h₁ hDm2 hl21_2
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_01_unstable_of h₁ h₂ hl21_2 (Or.inl ((min_le_right _ _).trans_lt hs12)),
    e00_02_absent_of h₁ h₂ hl22_2,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inr ⟨hF21.trans hs12, hF22⟩)),
    e00_11_les_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (by rw [← D2Max_def]; exact hD2m) hs11
      (Or.inr hl22_1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_unstable_of h₁ h₂ hl21_1 ((min_le_right _ _).trans_lt hs12),
    e02_01_unstable_of h₁ h₂ hl22_1,
    e01_11_stabilizable_of h₁ h₂ hs12 hl21_1 hs11 (by rw [← D1Max_def]; exact hD1m),
    e02_11_unstable_of h₁ h₂ hs12 hl22_1,
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{14}` (`r < 1 / 2`) implies `regionBehaviorJ14`. -/
theorem regionBehaviorJ14_of_mem_DO123 (hop : op ∈ regionDO123_J14 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ14 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD1s, hDhi⟩, hl22_2, hs12⟩
  have hD1m := hDhi.trans_le (min_le_left _ _)
  have hD2m := hDhi.trans_le (min_le_right _ _)
  have hs11 := lt_lambda1One_of_lt_lambda1Two h₁ hr hs12
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_two h₁ hr]; exact hs12
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hl21_1 := lambda21One_lt_of_s2m_lt h₂ hs2 hD1m.le
  have hl22_1 := lambda22One_lt_of_s2m_lt_of_D1Star_lt h₂ hs2 hD1s hD1m.le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inr ⟨hl21_2, hl22_2⟩)),
    e00_01_les_of h₁ h₂ hl21_2 (by rw [← D2Max_def]; exact hD2m) hmin (Or.inr hl22_1),
    e00_02_absent_of h₁ h₂ hl22_2.le, e00_10_absent_of h₁ h₂ hs12.le,
    e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_les_of h₁ h₂ hl21_1 (by rw [← D1Max_def]; exact hD1m) hmin,
    e02_01_unstable_of h₁ h₂ hl22_1,
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le), e02_11_absent_of h₁ h₂ (Or.inl hs12.le),
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{15}` (`r < 1 / 2`) implies `regionBehaviorJ15`. -/
theorem regionBehaviorJ15_of_mem_DO123 (hop : op ∈ regionDO123_J15 μ₁ μ₂ m₁) :
    regionBehaviorJ15 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hD1s, hs12⟩
  have hs11 := lt_lambda1One_of_lt_lambda1Two h₁ hr hs12
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_two h₁ hr]; exact hs12
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ (lt_D2Star_of_lt_D1Star h₂ hr hD1s)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inl hb1)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inr hb1),
    e00_02_absent_of h₁ h₂ hb2.2.le, e00_10_absent_of h₁ h₂ hs12.le,
    e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_les_of h₁ h₂ hb1.1 (by rw [← D1Max_def]; exact hD1m) hmin,
    e02_01_absent_of h₁ h₂ hb1.2.le,
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le), e02_11_absent_of h₁ h₂ (Or.inl hs12.le),
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

end RegionTheoremsDO123

end Papers.arxiv_2408_04984
