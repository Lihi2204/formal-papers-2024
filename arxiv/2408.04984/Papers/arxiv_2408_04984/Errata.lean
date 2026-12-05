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

public import Papers.arxiv_2408_04984.Multistability
public import Papers.arxiv_2408_04984.OperatingDiagramsDO123Slices
public import Papers.arxiv_2408_04984.OperatingDiagramsDO4
public import Papers.arxiv_2408_04984.OperatingDiagramsDO5Partition

/-!
# Concrete Counterexamples and Repaired Witnesses for Compiled Source Discrepancies
(`arXiv:2408.04984v1`)

Constructs compiling counterexamples on genuine biological kinetics (`tabStoich`, `tabMonod06`,
`tabMonod03`, `tabHaldane`, and explicit `monodGrowth` parameters satisfying `IsMonoGrowth` and
`IsInhibitedGrowth`) for the mathematical discrepancies in the compiled LaTeX source
`HFH-24-08-09.tex` (`arXiv:2408.04984v1`, lines 1–3086 up to `\end{document}`), paired with
the sharp repaired theorems across the formalization (`README.md#formalization-notes`).

All declarations live inside `namespace Papers.arxiv_2408_04984` under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

private lemma err_tabHaldanePeak_bounds : 48 < tabHaldanePeak ∧ tabHaldanePeak < 49 := by
  have hp_pos : 0 < tabHaldanePeak := haldanePeak_pos (by norm_num) (by norm_num)
  have hp_sq : tabHaldanePeak ^ 2 = (928 / 100 : ℝ) * 256 :=
    haldanePeak_sq (by norm_num) (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma err_coe_untopD_of_ne_top {x : WithTop ℝ} (hx : x ≠ ⊤) :
    ((x.untopD 0 : ℝ) : WithTop ℝ) = x := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hx; rw [WithTop.untopD_coe]

private lemma err_gt_tabHaldane_peak {y : ℝ} (hy : y ≤ 535 / 1000) :
    y < tabHaldane tabHaldanePeak :=
  (hy.trans_lt (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num : (535 / 1000 : ℝ) <
    tabHaldane 49)).trans_le (tabHaldane_isInhibited.le_peak (by norm_num))

private lemma err_lambda22_lt_of_gt {s Di : ℝ} (hμ : tabHaldane s < Di)
    (hs : 49 ≤ s) (hDi0 : 0 < Di) (hDip : Di ≤ 535 / 1000) :
    lambda22 tabHaldane tabHaldanePeak Di < (s : WithTop ℝ) :=
  ((apply_lt_iff_not_mem_lambda2 tabHaldane_isInhibited (by positivity) hDi0).mp hμ).resolve_left
    (not_lt_of_gt ((lambda21_lt_s2m tabHaldane_isInhibited hDi0
      (err_gt_tabHaldane_peak hDip)).trans
      (WithTop.coe_lt_coe.mpr (err_tabHaldanePeak_bounds.2.trans_le hs))))

private lemma err_lambda21_lt_of_lt {s Di : ℝ} (hs : 0 ≤ s) (hsm : s ≤ 48) (hDi0 : 0 < Di)
    (hDip : Di ≤ 535 / 1000) (hμ : tabHaldane s < Di) :
    (s : WithTop ℝ) < lambda21 tabHaldane tabHaldanePeak Di :=
  ((apply_lt_iff_not_mem_lambda2 tabHaldane_isInhibited hs hDi0).mp hμ).resolve_right
    (not_lt_of_gt ((WithTop.coe_lt_coe.mpr (hsm.trans_lt err_tabHaldanePeak_bounds.1)).trans_le
      (s2m_le_lambda22 tabHaldane_isInhibited hDi0 (err_gt_tabHaldane_peak hDip).le)))

private lemma err_lambda2_btwn {s Di : ℝ} (hs : 0 ≤ s) (hDi0 : 0 < Di)
    (hμ : Di < tabHaldane s) :
    lambda21 tabHaldane tabHaldanePeak Di < (s : WithTop ℝ) ∧
      (s : WithTop ℝ) < lambda22 tabHaldane tabHaldanePeak Di :=
  (lt_apply_iff_btwn_lambda2 tabHaldane_isInhibited hs hDi0).mp hμ

private lemma tabHaldane_10_bounds_err :
    (376 / 1000 : ℝ) < tabHaldane 10 ∧ tabHaldane 10 < 377 / 1000 := by
  rw [tabHaldane_def, haldaneGrowth_def]; constructor <;> norm_num

/-! ## 1. Table 2 (`\label{TableCondStab}`, lines 528, 530, 534, 538, 540, 542, 544) -/

/-- Counterexample operating point `D = 0.18, r = 1/3, S₁^{in} = 1, S₂^{in} = 1000` for line 528
of `\label{TableCondStab}`: `D₁ > \mu_2(S_2^m) > D₂` makes `\lambda_2^{12} = ⊤`, so the printed
single-interval exclusion fails even though `\mathcal{E}_{00}^{00}` is genuinely LES. -/
noncomputable def opErr_E00_00 : SerialOpParams :=
  ⟨18 / 100, 1 / 3, 1, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to `\label{TableCondStab}` (line 528, `\mathcal{E}_{00}^{00}`): at
`opErr_E00_00`, `\mathcal{E}_{00}^{00}` is LES (`E00_00_LES`), while the printed single-interval
exclusion fails (`\lambda_2^{12} = ⊤`). Repaired in `isHurwitzStable_jacobian4D_E00_00_iff`. -/
theorem erratum_tableCondStab_E00_00 :
    E00_00_LES tabStoich opErr_E00_00 tabMonod06 tabHaldane ∧
      (opErr_E00_00.s2In : WithTop ℝ) ∈
        Icc (min (lambda21One opErr_E00_00 tabHaldane tabHaldanePeak)
            (lambda21Two opErr_E00_00 tabHaldane tabHaldanePeak))
          (max (lambda22One opErr_E00_00 tabHaldane tabHaldanePeak)
            (lambda22Two opErr_E00_00 tabHaldane tabHaldanePeak)) := by
  let p := opErr_E00_00
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hp_D : p.D = 18 / 100 := rfl
  have hp_r : p.r = 1 / 3 := rfl
  have hp_s2 : p.s2In = 1000 := rfl
  have hD₁ : p.D₁ = 54 / 100 := by
    simp [p, opErr_E00_00, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hD₂ : p.D₂ = 27 / 100 := by
    simp [p, opErr_E00_00, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hD₁_gt : p.r₁ * tabHaldane tabHaldanePeak < p.D := by
    rw [p.r₁_def, hp_r, hp_D]; linarith [tabHaldane_peak_bounds.2]
  have h21_1_top : lambda21One p tabHaldane tabHaldanePeak = ⊤ :=
    (lambda21One_eq_top_iff p h₂).mpr hD₁_gt
  have h22_1_top : lambda22One p tabHaldane tabHaldanePeak = ⊤ :=
    (lambda22One_eq_top_iff p h₂).mpr hD₁_gt
  have h22_2_lt : lambda22Two p tabHaldane tabHaldanePeak < (p.s2In : WithTop ℝ) := by
    rw [lambda22Two_def, hD₂]
    exact err_lambda22_lt_of_gt (by rw [tabHaldane_def, haldaneGrowth_def, hp_s2]; norm_num)
      (by norm_num [p, opErr_E00_00]) (by norm_num) (by norm_num)
  have h21_2_lt := (lambda21_le_lambda22 h₂ p.D₂).trans_lt h22_2_lt
  have hs11 : (p.s1In : WithTop ℝ) < lambda1One p tabMonod06 (6 / 10) := by
    rw [lambda1One_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₁_pos, hD₁,
      tabMonod06_def, monodGrowth_def]; norm_num [p, opErr_E00_00]
  have hs12 : (p.s1In : WithTop ℝ) < lambda1Two p tabMonod06 (6 / 10) := by
    rw [lambda1Two_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₂_pos, hD₂,
      tabMonod06_def, monodGrowth_def]; norm_num [p, opErr_E00_00]
  refine ⟨e00_00_les_of h₁ h₂ (lt_min hs11 hs12) (.inl (h21_1_top ▸ WithTop.coe_lt_top _))
    (.inr h22_2_lt), ?_⟩
  rw [h21_1_top, h22_1_top, min_top_left, max_top_left]
  exact ⟨h21_2_lt.le, le_top⟩

/-- Fold-boundary witness `D = D_1^m = (1 / 3) \mu_2(S_2^m)` (`r = 1/3, S₁^{in} = 0.1,
S₂^{in} = 150`) for `\label{TableCondStab}` (line 540, `\mathcal{E}_{01}^{01}`). -/
noncomputable def opErr_foldE01_01 : SerialOpParams :=
  ⟨(1 / 3) * tabHaldane tabHaldanePeak, 1 / 3, 1 / 10, 150,
    mul_pos (by norm_num) (tabHaldane_isInhibited.peak_pos),
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to `\label{TableCondStab}` (line 540, `\mathcal{E}_{01}^{01}`): at
`opErr_foldE01_01` (`D = D_1^m`), `\mathcal{E}_{01}^{01}` exists (`IsReducedEq`) and satisfies the
printed stability condition `S_1^{in} < \min(\lambda_1^1, \lambda_1^2)`, yet `a_{22} = 0`, refuting
Hurwitz stability and `IsBranchLES`. Repaired in `isHurwitzStable_jacobian4D_E01_01_iff`. -/
theorem erratum_tableCondStab_fold_E01_01 :
    let E := eqE01_01 tabStoich opErr_foldE01_01 tabHaldane tabHaldanePeak
    IsReducedEq tabStoich opErr_foldE01_01 tabMonod06 tabHaldane E ∧
      (opErr_foldE01_01.s1In : WithTop ℝ) <
        min (lambda1One opErr_foldE01_01 tabMonod06 (6 / 10))
          (lambda1Two opErr_foldE01_01 tabMonod06 (6 / 10)) ∧
      jacobian4D tabStoich opErr_foldE01_01 tabMonod06 tabHaldane E 1 1 = 0 ∧
      ¬ (jacobian4D tabStoich opErr_foldE01_01 tabMonod06 tabHaldane E).IsHurwitzStable ∧
      ¬ IsBranchLES tabStoich opErr_foldE01_01 tabMonod06 tabHaldane E := by
  let p := opErr_foldE01_01
  let E := eqE01_01 tabStoich p tabHaldane tabHaldanePeak
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hD₁ : p.D₁ = tabHaldane tabHaldanePeak := by
    simp [p, opErr_foldE01_01, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; ring
  have hD₂ : p.D₂ = (1 / 2) * tabHaldane tabHaldanePeak := by
    simp [p, opErr_foldE01_01, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num; ring
  have hl21 : lambda21One p tabHaldane tabHaldanePeak = (tabHaldanePeak : WithTop ℝ) := by
    rw [lambda21One_def, lambda21_coe_eq_iff h₂, hD₁]
    exact ⟨⟨h₂.s₂m_pos, le_rfl⟩, rfl⟩
  have hl21_lt : lambda21One p tabHaldane tabHaldanePeak < (p.s2In : WithTop ℝ) := by
    rw [hl21, WithTop.coe_lt_coe]
    exact err_tabHaldanePeak_bounds.2.trans (by norm_num [p, opErr_foldE01_01])
  have hE := ((isReducedEq_eqE01_01_iff (sc := tabStoich) h₁ h₂).mpr hl21_lt).1
  have hp535 := tabHaldane_peak_bounds.1
  have hs11 : (p.s1In : WithTop ℝ) < lambda1One p tabMonod06 (6 / 10) := by
    rw [lambda1One_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₁_pos, hD₁,
      tabMonod06_def, monodGrowth_def]
    have hm : monodGrowth (6 / 10) (71 / 10) (1 / 10) < 535 / 1000 := by
      rw [monodGrowth_def]; norm_num
    change monodGrowth (6 / 10) (71 / 10) (1 / 10) < tabHaldane tabHaldanePeak
    linarith
  have hs12 : (p.s1In : WithTop ℝ) < lambda1Two p tabMonod06 (6 / 10) := by
    rw [lambda1Two_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₂_pos, hD₂,
      tabMonod06_def, monodGrowth_def]
    have hm : monodGrowth (6 / 10) (71 / 10) (1 / 10) < 1 / 4 := by
      rw [monodGrowth_def]; norm_num
    change monodGrowth (6 / 10) (71 / 10) (1 / 10) < (1 / 2) * tabHaldane tabHaldanePeak
    linarith
  have ha11 : jacobian4D tabStoich p tabMonod06 tabHaldane E 1 1 = 0 := by
    have hs21 : p.s2In + tabStoich.k₂ * x11R E - tabStoich.k₃ * x21R E = tabHaldanePeak := by
      simp [E, eqE01_01_def, hl21, WithTop.untopD_coe]
      field_simp [tabStoich.k₃_ne_zero]; ring
    rw [jacobian4D_one_one_of_isReducedEq_pos h₂ hE
      (((isReducedEq_eqE01_01_iff (sc := tabStoich) h₁ h₂).mpr hl21_lt).2.1),
      hs21, h₂.deriv_peak_eq_zero]; ring
  have nhur : ¬ (jacobian4D tabStoich p tabMonod06 tabHaldane E).IsHurwitzStable := by
    rw [jacobian4D_isHurwitzStable_iff]
    intro h; have := h 1; rw [ha11] at this; exact lt_irrefl 0 this
  exact ⟨hE, lt_min hs11 hs12, ha11, nhur,
    fun hles ↦ nhur ((isBranchLES_iff_isHurwitzStable h₁ h₂ hE).mp hles)⟩

/-- Fold-boundary witness `D = D_2^m = (2 / 3) \mu_2(S_2^m)` (`r = 1/3, S₁^{in} = 0.1,
S₂^{in} = 150`) for `\label{TableCondStab}` (line 530, `\mathcal{E}_{00}^{01}`). -/
noncomputable def opErr_foldE00_01 : SerialOpParams :=
  ⟨(2 / 3) * tabHaldane tabHaldanePeak, 1 / 3, 1 / 10, 150,
    mul_pos (by norm_num) (tabHaldane_isInhibited.peak_pos),
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to `\label{TableCondStab}` (line 530, `\mathcal{E}_{00}^{01}`): at
`opErr_foldE00_01` (`D = D_2^m`), `\mathcal{E}_{00}^{01}` exists (`IsReducedEq`) and satisfies all
printed inequalities, yet `a_{44} = 0`, refuting Hurwitz stability and `IsBranchLES`. Repaired in
`isHurwitzStable_jacobian4D_E00_01_iff` (and analogously for lines 534, 538, 542, 544 in
`StabilityCoexistence`). -/
theorem erratum_tableCondStab_fold_E00_01 :
    let E := eqE00_01 tabStoich opErr_foldE00_01 tabHaldane tabHaldanePeak
    IsReducedEq tabStoich opErr_foldE00_01 tabMonod06 tabHaldane E ∧
      (opErr_foldE00_01.s1In : WithTop ℝ) <
        min (lambda1One opErr_foldE00_01 tabMonod06 (6 / 10))
          (lambda1Two opErr_foldE00_01 tabMonod06 (6 / 10)) ∧
      (opErr_foldE00_01.s2In : WithTop ℝ) ∉
        Icc (lambda21One opErr_foldE00_01 tabHaldane tabHaldanePeak)
          (lambda22One opErr_foldE00_01 tabHaldane tabHaldanePeak) ∧
      jacobian4D tabStoich opErr_foldE00_01 tabMonod06 tabHaldane E 3 3 = 0 ∧
      ¬ (jacobian4D tabStoich opErr_foldE00_01 tabMonod06 tabHaldane E).IsHurwitzStable ∧
      ¬ IsBranchLES tabStoich opErr_foldE00_01 tabMonod06 tabHaldane E := by
  let p := opErr_foldE00_01
  let E := eqE00_01 tabStoich p tabHaldane tabHaldanePeak
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hp_D : p.D = (2 / 3) * tabHaldane tabHaldanePeak := rfl
  have hp_r : p.r = 1 / 3 := rfl
  have hD₁ : p.D₁ = 2 * tabHaldane tabHaldanePeak := by
    simp [p, opErr_foldE00_01, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; ring
  have hD₂ : p.D₂ = tabHaldane tabHaldanePeak := by
    simp [p, opErr_foldE00_01, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hD₁_gt : p.r₁ * tabHaldane tabHaldanePeak < p.D := by
    rw [p.r₁_def, hp_r, hp_D]; linarith [tabHaldane_peak_bounds.1]
  have h21_1_top : lambda21One p tabHaldane tabHaldanePeak = ⊤ :=
    (lambda21One_eq_top_iff p h₂).mpr hD₁_gt
  have hl21 : lambda21Two p tabHaldane tabHaldanePeak = (tabHaldanePeak : WithTop ℝ) := by
    rw [lambda21Two_def, lambda21_coe_eq_iff h₂, hD₂]
    exact ⟨⟨h₂.s₂m_pos, le_rfl⟩, rfl⟩
  have hl21_lt : lambda21Two p tabHaldane tabHaldanePeak < (p.s2In : WithTop ℝ) := by
    rw [hl21, WithTop.coe_lt_coe]
    exact err_tabHaldanePeak_bounds.2.trans (by norm_num [p, opErr_foldE00_01])
  have hE := ((isReducedEq_eqE00_01_iff (sc := tabStoich) h₁ h₂).mpr hl21_lt).1
  have hp535 := tabHaldane_peak_bounds.1
  have hs11 : (p.s1In : WithTop ℝ) < lambda1One p tabMonod06 (6 / 10) := by
    rw [lambda1One_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₁_pos, hD₁,
      tabMonod06_def, monodGrowth_def]
    have hm : monodGrowth (6 / 10) (71 / 10) (1 / 10) < 1 / 2 := by
      rw [monodGrowth_def]; norm_num
    change monodGrowth (6 / 10) (71 / 10) (1 / 10) < 2 * tabHaldane tabHaldanePeak
    linarith
  have hs12 : (p.s1In : WithTop ℝ) < lambda1Two p tabMonod06 (6 / 10) := by
    rw [lambda1Two_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₂_pos, hD₂,
      tabMonod06_def, monodGrowth_def]
    have hm : monodGrowth (6 / 10) (71 / 10) (1 / 10) < 535 / 1000 := by
      rw [monodGrowth_def]; norm_num
    change monodGrowth (6 / 10) (71 / 10) (1 / 10) < tabHaldane tabHaldanePeak
    linarith
  have ha33 : jacobian4D tabStoich p tabMonod06 tabHaldane E 3 3 = 0 := by
    have hs22 : p.s2In + tabStoich.k₂ * x12R E - tabStoich.k₃ * x22R E = tabHaldanePeak := by
      simp [E, eqE00_01_def, hl21, WithTop.untopD_coe]
      field_simp [tabStoich.k₃_ne_zero]; ring
    rw [jacobian4D_three_three_of_isReducedEq_pos h₁ h₂ hE
      (((isReducedEq_eqE00_01_iff (sc := tabStoich) h₁ h₂).mpr hl21_lt).2),
      hs22, h₂.deriv_peak_eq_zero, hD₂]; ring
  have nhur : ¬ (jacobian4D tabStoich p tabMonod06 tabHaldane E).IsHurwitzStable := by
    rw [jacobian4D_isHurwitzStable_iff]
    intro h; have := h 3; rw [ha33] at this; exact lt_irrefl 0 this
  exact ⟨hE, lt_min hs11 hs12, by rw [h21_1_top]; simp, ha33, nhur,
    fun hles ↦ nhur ((isBranchLES_iff_isHurwitzStable h₁ h₂ hE).mp hles)⟩

/-! ## 2. Table 6 (`\label{TabRegDOJi}`, lines 893, 896, 904, 906, 917) & Color Groupings -/

/-- Witness in `\mathcal{J}_{31}` (`D = 0.16, r = 1/3, S₁^{in} = 30, S₂^{in} = 10` on `FigDO3`):
refutes both `printedTabRegDOJi_J31` and white bistability (line 1254), realizing repaired tan
monostable `regionBehaviorJ31` (`IsMonostable`). -/
noncomputable def opErr_J31 : SerialOpParams :=
  ⟨16 / 100, 1 / 3, 30, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabRegDOJi_J31_witness :
    ¬ printedTabRegDOJi_J31 tabStoich opErr_J31 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      regionBehaviorJ31 tabStoich opErr_J31 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      IsMonostable tabStoich opErr_J31 tabMonod06 tabHaldane := by
  let p := opErr_J31
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hr : p.r = 1 / 3 := rfl
  have hp_D : p.D = 16 / 100 := rfl
  have hs2 : p.s2In = 10 := rfl
  have hD₁ : p.D₁ = 48 / 100 := by
    simp [p, opErr_J31, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hD₂ : p.D₂ = 24 / 100 := by
    simp [p, opErr_J31, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hl11 : lambda1One p tabMonod06 (6 / 10) = ((142 / 5 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h₁, hD₁, tabMonod06_def, monodGrowth_def]; norm_num
  have hl12 : lambda1Two p tabMonod06 (6 / 10) = ((71 / 15 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h₁, hD₂, tabMonod06_def, monodGrowth_def]; norm_num
  have hs11 : lambda1One p tabMonod06 (6 / 10) < (p.s1In : WithTop ℝ) := by
    rw [hl11, WithTop.coe_lt_coe]; norm_num [p, opErr_J31]
  have h21_1_gt : ((19 : ℝ) : WithTop ℝ) < lambda21One p tabHaldane tabHaldanePeak := by
    rw [lambda21One_def]
    exact err_lambda21_lt_of_lt (by norm_num) (by norm_num) p.D₁_pos (by rw [hD₁]; norm_num)
      (by rw [hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num)
  have h21_1_ne : lambda21One p tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda21One_ne_top_iff p h₂).mpr
      (by rw [p.r₁_def, hr, hp_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l₂₁, hl₂₁⟩ := WithTop.ne_top_iff_exists.mp h21_1_ne
  have hl₂₁_gt : 19 < l₂₁ := WithTop.coe_lt_coe.mp (hl₂₁ ▸ h21_1_gt)
  have hF11 : (p.s1In : WithTop ℝ) < F11 tabStoich p tabMonod06 tabHaldane (6 / 10)
      tabHaldanePeak := by
    rw [F11_def, hl11, ← hl₂₁, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 30 < 142 / 5 + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₁ - 10)
    linarith
  have h22_2_gt : ((520 : ℝ) : WithTop ℝ) < lambda22Two p tabHaldane tabHaldanePeak := by
    rw [lambda22Two_def]
    exact (err_lambda2_btwn (by norm_num) p.D₂_pos
      (by rw [hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num)).2
  have h22_2_ne : lambda22Two p tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff p h₂).mpr
      (by rw [p.r₂_def, hr, hp_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l₂₂_2, hl₂₂_2⟩ := WithTop.ne_top_iff_exists.mp h22_2_ne
  have hl₂₂_2_gt : 520 < l₂₂_2 := WithTop.coe_lt_coe.mp (hl₂₂_2 ▸ h22_2_gt)
  have hF22 : (p.s1In : WithTop ℝ) < F22 tabStoich p tabMonod06 tabHaldane (6 / 10)
      tabHaldanePeak := by
    rw [F22_def, hl12, ← hl₂₂_2, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 30 < 71 / 15 + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂_2 - 10)
    linarith
  have hx12_ub := (x12SolE10_mem_Ioo (sc := tabStoich) h₁ hs11).2
  have hp2 : phi2 tabStoich p tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
      (0 : WithBot ℝ) := by
    rw [phi2_lt_zero_iff]
    refine lt_trans (WithTop.coe_lt_coe.mpr ?_) h22_2_gt
    change p.s2In + tabStoich.k₂ * x12SolE10 tabStoich p tabMonod06 (6 / 10) < 520
    have hk1 : tabStoich.k₁ = 4214 / 100 := rfl
    have hk2 : tabStoich.k₂ = 1165 / 10 := rfl
    have hs1 : p.s1In = 30 := rfl
    rw [hs1, hk1] at hx12_ub; rw [hs2, hk2]; linarith
  have hD_btwn : p.D ∈ Ioo (D1Star p tabHaldane)
      (min (p.r₁ * (6 / 10)) (min (D1Max p tabHaldane tabHaldanePeak) (D2Star p tabHaldane))) :=
    ⟨by rw [D1Star_def, p.r₁_def, hr, hs2, hp_D]; linarith [tabHaldane_10_bounds_err],
      lt_min (by rw [p.r₁_def, hr]; norm_num [p, opErr_J31])
        (lt_min (by rw [D1Max_def, p.r₁_def, hr, hp_D]; linarith [tabHaldane_peak_bounds.1])
          (by rw [D2Star_def, p.r₂_def, hr, hs2, hp_D]; linarith [tabHaldane_10_bounds_err]))⟩
  have hmem : p ∈ regionDO123_J31 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨by rw [hr]; norm_num,
      (by rw [hs2]; exact (by norm_num : (10 : ℝ) < 48).trans err_tabHaldanePeak_bounds.1),
      hD_btwn, hs11, lt_min hF11 hF22, remA5_figDO3_phi1_pos hr hs2 hs11, hp2⟩
  have hreg := regionBehaviorJ31_of_mem_DO123 h₁ h₂ hmem
  exact ⟨not_printedTabRegDOJi_J31 h₁ h₂, hreg, isMonostable_of_regionBehaviorJ31 h₁ h₂ hreg⟩

/-- Witness in `\mathcal{J}_{48}` (`D = 0.17, r = 1/3, S₁^{in} = 6, S₂^{in} = 1000`): refutes
both `printedTabRegDOJi_J48` and gold bistability (line 1256), realizing repaired coral/brown
tristable `regionBehaviorJ48` (`IsTristable`). -/
noncomputable def opErr_J48 : SerialOpParams :=
  ⟨17 / 100, 1 / 3, 6, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabRegDOJi_J48_witness :
    ¬ printedTabRegDOJi_J48 tabStoich opErr_J48 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      regionBehaviorJ48 tabStoich opErr_J48 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      IsTristable tabStoich opErr_J48 tabMonod06 tabHaldane := by
  let p := opErr_J48
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hr : p.r = 1 / 3 := rfl
  have hD : p.D = 17 / 100 := rfl
  have hD₁ : p.D₁ = 51 / 100 := by
    simp [p, opErr_J48, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hD₂ : p.D₂ = 51 / 200 := by
    simp [p, opErr_J48, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hl11 : lambda1One p tabMonod06 (6 / 10) = ((1207 / 30 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h₁, hD₁, tabMonod06_def, monodGrowth_def]; norm_num
  have hl12 : lambda1Two p tabMonod06 (6 / 10) = ((1207 / 230 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h₁, hD₂, tabMonod06_def, monodGrowth_def]; norm_num
  have hs12 : lambda1Two p tabMonod06 (6 / 10) < (p.s1In : WithTop ℝ) := by
    rw [hl12, WithTop.coe_lt_coe]; norm_num [p, opErr_J48]
  have hs11 : (p.s1In : WithTop ℝ) < lambda1One p tabMonod06 (6 / 10) := by
    rw [hl11, WithTop.coe_lt_coe]; norm_num [p, opErr_J48]
  have h22_2_lt : lambda22Two p tabHaldane tabHaldanePeak < (p.s2In : WithTop ℝ) := by
    have hs2 : p.s2In = 1000 := rfl
    rw [lambda22Two_def, hD₂]
    exact err_lambda22_lt_of_gt (by rw [tabHaldane_def, haldaneGrowth_def, hs2]; norm_num)
      (by norm_num [p, opErr_J48]) (by norm_num) (by norm_num)
  have hmem : p ∈ regionCondDO5_J48 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨h22_2_lt, hs12, hs11⟩
  have hreg : regionBehaviorJ48 tabStoich p tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    propDO_Dfix_J48 h₁ h₂ (by rw [hr]; norm_num)
      (lt_min (by rw [p.r₁_def, hr, hD]; norm_num)
        (by rw [p.r₁_def, hr, hD]; linarith [err_gt_tabHaldane_peak (y := 51 / 100) (by norm_num)]))
      hmem
  have h21_1_lt : lambda21One p tabHaldane tabHaldanePeak < ((30 : ℝ) : WithTop ℝ) := by
    rw [lambda21One_def]
    exact (err_lambda2_btwn (by norm_num) p.D₁_pos
      (by rw [hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num)).1
  have h21_1_ne : lambda21One p tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda21One_ne_top_iff p h₂).mpr
      (by rw [p.r₁_def, hr, hD]; linarith [tabHaldane_peak_bounds.1])
  have hl21_u : (lambda21One p tabHaldane tabHaldanePeak).untopD 0 < 30 := by
    rw [← WithTop.coe_lt_coe, err_coe_untopD_of_ne_top h21_1_ne]; exact h21_1_lt
  have hxm : x2m tabStoich p tabHaldanePeak
      ((p.s1In - (lambda1Two p tabMonod06 (6 / 10)).untopD 0) / tabStoich.k₁) ≤
      (p.s2In - (lambda21One p tabHaldane tabHaldanePeak).untopD 0) / tabStoich.k₃ := by
    rw [x2m_def, hl12, WithTop.untopD_coe]
    have hk1 : tabStoich.k₁ = 4214 / 100 := rfl
    have hk2 : tabStoich.k₂ = 1165 / 10 := rfl
    have hk3 : tabStoich.k₃ = 268 := rfl
    have hs1 : p.s1In = 6 := rfl
    have hs2 : p.s2In = 1000 := rfl
    have hp48 := err_tabHaldanePeak_bounds.1
    rw [hk1, hk2, hk3, hs1, hs2]; linarith
  have hsingle := e01_11_singleLES_of_stabilizable_x2m_le h₁ h₂ hreg.2.2.2.2.2.2.2.2.2.2.2.1 hxm
  exact ⟨not_printedTabRegDOJi_J48 h₁ h₂, hreg,
    isTristable_of_regionBehaviorJ48 h₁ h₂ hreg hsingle⟩

/-- Witness in `\mathcal{J}_{28}` (`D = 0.17, r = 1/3, S₁^{in} = 174, S₂^{in} = 10` on `FigDO3`):
refutes `printedTabRegDOJi_J28` and realizes repaired `regionBehaviorJ28`. -/
noncomputable def opErr_J28 : SerialOpParams :=
  ⟨17 / 100, 1 / 3, 174, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabRegDOJi_J28_witness :
    ¬ printedTabRegDOJi_J28 tabStoich opErr_J28 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      regionBehaviorJ28 tabStoich opErr_J28 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
  let p := opErr_J28
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hr : p.r = 1 / 3 := rfl
  have hp_D : p.D = 17 / 100 := rfl
  have hs2 : p.s2In = 10 := rfl
  have hD₁ : p.D₁ = 51 / 100 := by
    simp [p, opErr_J28, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hD₂ : p.D₂ = 51 / 200 := by
    simp [p, opErr_J28, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hl11 : lambda1One p tabMonod06 (6 / 10) = ((1207 / 30 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h₁, hD₁, tabMonod06_def, monodGrowth_def]; norm_num
  have hl12 : lambda1Two p tabMonod06 (6 / 10) = ((1207 / 230 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h₁, hD₂, tabMonod06_def, monodGrowth_def]; norm_num
  have hs11 : lambda1One p tabMonod06 (6 / 10) < (p.s1In : WithTop ℝ) := by
    rw [hl11, WithTop.coe_lt_coe]; norm_num [p, opErr_J28]
  have h22_1_lt : lambda22One p tabHaldane tabHaldanePeak < ((90 : ℝ) : WithTop ℝ) := by
    rw [lambda22One_def]
    exact err_lambda22_lt_of_gt (by rw [hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) p.D₁_pos (by rw [hD₁]; norm_num)
  have h22_1_ne : lambda22One p tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22One_ne_top_iff p h₂).mpr
      (by rw [p.r₁_def, hr, hp_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l₂₂_1, hl₂₂_1⟩ := WithTop.ne_top_iff_exists.mp h22_1_ne
  have hl₂₂_1_lt : l₂₂_1 < 90 := WithTop.coe_lt_coe.mp (hl₂₂_1 ▸ h22_1_lt)
  have hF12 : F12 tabStoich p tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
      (p.s1In : WithTop ℝ) := by
    rw [F12_def, hl11, ← hl₂₂_1, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 1207 / 30 + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂_1 - 10) < 174
    linarith
  have h22_2_gt : ((480 : ℝ) : WithTop ℝ) < lambda22Two p tabHaldane tabHaldanePeak := by
    rw [lambda22Two_def]
    exact (err_lambda2_btwn (by norm_num) p.D₂_pos
      (by rw [hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num)).2
  have h22_2_ne : lambda22Two p tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff p h₂).mpr
      (by rw [p.r₂_def, hr, hp_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l₂₂_2, hl₂₂_2⟩ := WithTop.ne_top_iff_exists.mp h22_2_ne
  have hl₂₂_2_gt : 480 < l₂₂_2 := WithTop.coe_lt_coe.mp (hl₂₂_2 ▸ h22_2_gt)
  have hF22 : (p.s1In : WithTop ℝ) < F22 tabStoich p tabMonod06 tabHaldane (6 / 10)
      tabHaldanePeak := by
    rw [F22_def, hl12, ← hl₂₂_2, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 174 < 1207 / 230 + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂_2 - 10)
    linarith
  have h22_2_lt : lambda22Two p tabHaldane tabHaldanePeak < ((482 : ℝ) : WithTop ℝ) := by
    rw [lambda22Two_def]
    exact err_lambda22_lt_of_gt (by rw [hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) p.D₂_pos (by rw [hD₂]; norm_num)
  have hx12_lb : (406 / 100 : ℝ) < x12SolE10 tabStoich p tabMonod06 (6 / 10) := by
    let x11s := (p.s1In - (lambda1One p tabMonod06 (6 / 10)).untopD 0) / tabStoich.k₁
    have hx11_nn : 0 ≤ x11s := by
      simp only [x11s, hl11, WithTop.untopD_coe]
      have hk1 : tabStoich.k₁ = 4214 / 100 := rfl
      have hs1 : p.s1In = 174 := rfl
      rw [hk1, hs1]; norm_num
    have hmono := g1Fun_sub_f1Fun_strictMonoOn (sc := tabStoich) (op := p) h₁ hx11_nn
    have hc_mem : (406 / 100 : ℝ) ∈ Ioc 0 (p.s1In / tabStoich.k₁) := by
      have hk1 : tabStoich.k₁ = 4214 / 100 := rfl
      have hs1 : p.s1In = 174 := rfl
      rw [hk1, hs1]; constructor <;> norm_num
    have hx_mem : x12SolE10 tabStoich p tabMonod06 (6 / 10) ∈ Ioc 0 (p.s1In / tabStoich.k₁) :=
      have hio := x12SolE10_mem_Ioo (sc := tabStoich) h₁ hs11
      ⟨(x11_bounds_of_lambda1One (sc := tabStoich) hs11).1.trans hio.1, hio.2.le⟩
    have hdiff_c : g1Fun p x11s (406 / 100) - f1Fun tabStoich p tabMonod06 (406 / 100) < 0 := by
      rw [g1Fun_def, f1Fun_def, hD₂, tabMonod06_def, monodGrowth_def]
      simp only [x11s, hl11, WithTop.untopD_coe]
      have hk1 : tabStoich.k₁ = 4214 / 100 := rfl
      have hs1 : p.s1In = 174 := rfl
      rw [hk1, hs1]; norm_num
    have hdiff_sol : g1Fun p x11s (x12SolE10 tabStoich p tabMonod06 (6 / 10)) -
        f1Fun tabStoich p tabMonod06 (x12SolE10 tabStoich p tabMonod06 (6 / 10)) = 0 :=
      sub_eq_zero.mpr (x12SolE10_spec (sc := tabStoich) h₁ hs11).symm
    by_contra hle
    linarith [hmono.monotoneOn hx_mem hc_mem (not_lt.mp hle)]
  have hp2 : (0 : WithBot ℝ) < phi2 tabStoich p tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
    rw [zero_lt_phi2_iff]
    refine h22_2_lt.trans (WithTop.coe_lt_coe.mpr ?_)
    have hk2 : tabStoich.k₂ = 1165 / 10 := rfl
    change 482 < p.s2In + tabStoich.k₂ * x12SolE10 tabStoich p tabMonod06 (6 / 10)
    rw [hs2, hk2]; nlinarith [hx12_lb]
  have hD_btwn : p.D ∈ Ioo (D1Star p tabHaldane)
      (min (p.r₁ * (6 / 10)) (min (D1Max p tabHaldane tabHaldanePeak) (D2Star p tabHaldane))) :=
    ⟨by rw [D1Star_def, p.r₁_def, hr, hs2, hp_D]; linarith [tabHaldane_10_bounds_err],
      lt_min (by rw [p.r₁_def, hr]; norm_num [p, opErr_J28])
        (lt_min (by rw [D1Max_def, p.r₁_def, hr, hp_D]; linarith [tabHaldane_peak_bounds.1])
          (by rw [D2Star_def, p.r₂_def, hr, hs2, hp_D]; linarith [tabHaldane_10_bounds_err]))⟩
  have hmem : p ∈ regionDO123_J28 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨by rw [hr]; norm_num,
      (by rw [hs2]; exact (by norm_num : (10 : ℝ) < 48).trans err_tabHaldanePeak_bounds.1),
      hD_btwn, hF12, hF22, remA5_figDO3_phi1_pos hr hs2 hs11, hp2⟩
  exact ⟨not_printedTabRegDOJi_J28 h₁ h₂, regionBehaviorJ28_of_mem_DO123 h₁ h₂ hmem⟩

/-- Witnesses in `\mathcal{J}_{37}` and `\mathcal{J}_{39}` (`D = 0.17, r = 0.7, S₂^{in} = 150`,
with `S₁^{in} = 125` and `S₁^{in} = 160`): refute `printedTabRegDOJi_J37`/`J39` and realize
repaired `regionBehaviorJ37` and `regionBehaviorJ39`. -/
noncomputable def opErr_J37 : SerialOpParams :=
  ⟨17 / 100, 7 / 10, 125, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness in `\mathcal{J}_{39}` (`D = 0.17, r = 0.7, S_1^{in} = 160, S_2^{in} = 150`) on
`FigDO4`. -/
noncomputable def opErr_J39 : SerialOpParams :=
  ⟨17 / 100, 7 / 10, 160, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabRegDOJi_J37_J39_witnesses :
    (¬ printedTabRegDOJi_J37 tabStoich opErr_J37 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      regionBehaviorJ37 tabStoich opErr_J37 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) ∧
    (¬ printedTabRegDOJi_J39 tabStoich opErr_J39 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      regionBehaviorJ39 tabStoich opErr_J39 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) := by
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have aux_D {q : SerialOpParams} (hD : q.D = 17 / 100) (hr : q.r = 7 / 10) (hs2 : q.s2In = 150) :
      q.D ∈ Ioo (D2Max q tabHaldane tabHaldanePeak) (min (q.r₂ * (6 / 10)) (D1Star q tabHaldane)) ∧
        ((131 : ℝ) : WithTop ℝ) < F12 tabStoich q tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
        F12 tabStoich q tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
          ((150 : ℝ) : WithTop ℝ) := by
    have hD₁ : q.D₁ = 17 / 70 := by rw [q.D₁_def, q.r₁_def, hD, hr]; norm_num
    have hr2 : q.r₂ = 3 / 10 := by rw [q.r₂_def, hr]; norm_num
    have hD2m : D2Max q tabHaldane tabHaldanePeak < q.D := by
      rw [D2Max_def, hr2, hD]; linarith [tabHaldane_peak_bounds.2]
    have hDm2 : q.D < q.r₂ * (6 / 10) := by rw [hr2, hD]; norm_num
    have hD1s : q.D < D1Star q tabHaldane := by
      rw [D1Star_def, q.r₁_def, hr, hs2, hD]; linarith [tabHaldane_150_bounds.1]
    have hl11_gt : ((48 / 10 : ℝ) : WithTop ℝ) < lambda1One q tabMonod06 (6 / 10) := by
      rw [lambda1One_def, lt_lambda1_iff_apply_lt h₁ (by norm_num) q.D₁_pos, hD₁,
        tabMonod06_def, monodGrowth_def]; norm_num
    have hl11_lt : lambda1One q tabMonod06 (6 / 10) < ((49 / 10 : ℝ) : WithTop ℝ) := by
      rw [lambda1One_def, lambda1_lt_iff_apply_gt h₁ (by norm_num) q.D₁_pos, hD₁,
        tabMonod06_def, monodGrowth_def]; norm_num
    have hl11_ne : lambda1One q tabMonod06 (6 / 10) ≠ ⊤ :=
      (lambda1One_ne_top_iff q h₁).mpr (by rw [q.r₁_def, hr, hD]; norm_num)
    obtain ⟨l₁₁, hl₁₁⟩ := WithTop.ne_top_iff_exists.mp hl11_ne
    have hl₁₁_b : 48 / 10 < l₁₁ ∧ l₁₁ < 49 / 10 :=
      ⟨WithTop.coe_lt_coe.mp (hl₁₁ ▸ hl11_gt), WithTop.coe_lt_coe.mp (hl₁₁ ▸ hl11_lt)⟩
    have hl22_gt : ((500 : ℝ) : WithTop ℝ) < lambda22One q tabHaldane tabHaldanePeak := by
      rw [lambda22One_def]
      exact (err_lambda2_btwn (by norm_num) q.D₁_pos
        (by rw [hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num)).2
    have hl22_lt : lambda22One q tabHaldane tabHaldanePeak < ((550 : ℝ) : WithTop ℝ) := by
      rw [lambda22One_def]
      exact err_lambda22_lt_of_gt (by rw [hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num)
        (by norm_num) q.D₁_pos (by rw [hD₁]; norm_num)
    have hl22_ne : lambda22One q tabHaldane tabHaldanePeak ≠ ⊤ :=
      (lambda22One_ne_top_iff q h₂).mpr (by
        rw [q.r₁_def, hr, hD]; linarith [tabHaldane_peak_bounds.1])
    obtain ⟨l₂₂, hl₂₂⟩ := WithTop.ne_top_iff_exists.mp hl22_ne
    have hl₂₂_b : 500 < l₂₂ ∧ l₂₂ < 550 :=
      ⟨WithTop.coe_lt_coe.mp (hl₂₂ ▸ hl22_gt), WithTop.coe_lt_coe.mp (hl₂₂ ▸ hl22_lt)⟩
    rw [F12_def, ← hl₁₁, ← hl₂₂, Fcurve_coe_coe, hs2, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    change _ ∧ (131 : ℝ) < l₁₁ + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂ - 150) ∧
      l₁₁ + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂ - 150) < 150
    exact ⟨⟨hD2m, lt_min hDm2 hD1s⟩, by linarith, by linarith⟩
  have h37_d := aux_D (q := opErr_J37) rfl rfl rfl
  have h39_d := aux_D (q := opErr_J39) rfl rfl rfl
  have hl12_37 : lambda1Two opErr_J37 tabMonod06 (6 / 10) < (opErr_J37.s1In : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_lt_iff_apply_gt h₁ opErr_J37.s1In_nonneg opErr_J37.D₂_pos]
    simp [opErr_J37, SerialOpParams.D₂_def, SerialOpParams.r₂_def, tabMonod06_def,
      monodGrowth_def]; norm_num
  have hl12_39 : lambda1Two opErr_J39 tabMonod06 (6 / 10) < (opErr_J39.s1In : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_lt_iff_apply_gt h₁ opErr_J39.s1In_nonneg opErr_J39.D₂_pos]
    simp [opErr_J39, SerialOpParams.D₂_def, SerialOpParams.r₂_def, tabMonod06_def,
      monodGrowth_def]; norm_num
  have hmem37 : opErr_J37 ∈ regionDO4_J37 tabStoich tabMonod06 tabHaldane (6 / 10)
      tabHaldanePeak :=
    ⟨by norm_num [opErr_J37], err_tabHaldanePeak_bounds.2.trans (by norm_num [opErr_J37]),
      h37_d.1, hl12_37,
      (WithTop.coe_lt_coe.mpr (by norm_num [opErr_J37])).trans h37_d.2.1⟩
  have hmem39 : opErr_J39 ∈ regionDO4_J39 tabStoich tabMonod06 tabHaldane (6 / 10)
      tabHaldanePeak :=
    ⟨by norm_num [opErr_J39], err_tabHaldanePeak_bounds.2.trans (by norm_num [opErr_J39]),
      h39_d.1, max_lt hl12_39
        (h39_d.2.2.trans (WithTop.coe_lt_coe.mpr (by norm_num [opErr_J39])))⟩
  exact ⟨⟨not_printedTabRegDOJi_J37 h₁ h₂, regionBehaviorJ37_of_mem_DO4 h₁ h₂ hmem37⟩,
    ⟨not_printedTabRegDOJi_J39 h₁ h₂, regionBehaviorJ39_of_mem_DO4 h₁ h₂ hmem39⟩⟩

/-! ## 3. Table 8 (`\label{TabRegionCondDO123}`, lines 2398–2568) -/

/-- Closed-bracket and reversed-union counterexamples to `\label{TabRegionCondDO123}`
(`\mathcal{J}_1` and `\mathcal{J}_2`, lines 2464, 2465, 2524, 2538):
- At `S_1^{in} = \lambda_1^2`, `\mathcal{E}_{00}^{10}` is absent (`E00_10_Absent`), refuting
  `regionBehaviorJ1` and `regionBehaviorJ2`.
- At `D = 0.28 ∈ (D_2^*, D_2^m)` and `S_1^{in} = 200` (`FigDO3`), the printed reversed union
  `(\lambda_1^2, F_{21}) \cup [\lambda_1^2, +\infty)` with `(D_2^m, +\infty) \cup (D_2^*, +\infty)`
  holds yet realizes `regionBehaviorJ26` (`E00_11_LES`), refuting `regionBehaviorJ1`. -/
noncomputable def opErr_DO123_J1_bd : SerialOpParams :=
  ⟨36 / 100, 1 / 3, 639 / 10, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Boundary witness `S_1^{in} = \lambda_1^2` refuting printed `[\lambda_1^2, +\infty)` on
`\mathcal{J}_2`. -/
noncomputable def opErr_DO123_J2_bd : SerialOpParams :=
  ⟨32 / 100, 1 / 3, 142 / 5, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness in `FigDO3` refuting the reversed union printed for `\mathcal{J}_1`
(`S_2^{in} < S_2^m`). -/
noncomputable def opErr_DO123_J1_union : SerialOpParams :=
  ⟨28 / 100, 1 / 3, 200, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabDO123_J1_J2_closed_and_union :
    (D2Max opErr_DO123_J1_bd tabHaldane tabHaldanePeak < opErr_DO123_J1_bd.D ∧
      (opErr_DO123_J1_bd.s1In : WithTop ℝ) = lambda1Two opErr_DO123_J1_bd tabMonod06 (6 / 10) ∧
      ¬ regionBehaviorJ1 tabStoich opErr_DO123_J1_bd tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak) ∧
    (opErr_DO123_J2_bd.D ∈ Ioo (D2Star opErr_DO123_J2_bd tabHaldane)
        (D2Max opErr_DO123_J2_bd tabHaldane tabHaldanePeak) ∧
      (opErr_DO123_J2_bd.s1In : WithTop ℝ) = lambda1Two opErr_DO123_J2_bd tabMonod06 (6 / 10) ∧
      ¬ regionBehaviorJ2 tabStoich opErr_DO123_J2_bd tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak) ∧
    (opErr_DO123_J1_union.D ∈ Ioo (D2Star opErr_DO123_J1_union tabHaldane)
        (D2Max opErr_DO123_J1_union tabHaldane tabHaldanePeak) ∧
      lambda1Two opErr_DO123_J1_union tabMonod06 (6 / 10) ≤ (opErr_DO123_J1_union.s1In :
        WithTop ℝ) ∧
      regionBehaviorJ26 tabStoich opErr_DO123_J1_union tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak ∧
      ¬ regionBehaviorJ1 tabStoich opErr_DO123_J1_union tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak) := by
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have h1_D2m : D2Max opErr_DO123_J1_bd tabHaldane tabHaldanePeak < opErr_DO123_J1_bd.D := by
    have hD : opErr_DO123_J1_bd.D = 36 / 100 := rfl
    have hr : opErr_DO123_J1_bd.r = 1 / 3 := rfl
    rw [D2Max_def, opErr_DO123_J1_bd.r₂_def, hr, hD]; linarith [tabHaldane_peak_bounds.2]
  have h1_l12 : (opErr_DO123_J1_bd.s1In : WithTop ℝ) =
      lambda1Two opErr_DO123_J1_bd tabMonod06 (6 / 10) := by
    symm; rw [lambda1Two_def, lambda1_coe_eq_iff h₁, opErr_DO123_J1_bd.D₂_def,
      opErr_DO123_J1_bd.r₂_def, tabMonod06_def, monodGrowth_def]
    norm_num [opErr_DO123_J1_bd]
  have h1_not : ¬ regionBehaviorJ1 tabStoich opErr_DO123_J1_bd tabMonod06 tabHaldane (6 / 10)
      tabHaldanePeak := fun hr1 ↦
    e00_10_absent_of h₁ h₂ h1_l12.le ⟨hr1.2.2.2.1.1, hr1.2.2.2.1.2.1⟩
  have h2_btwn : opErr_DO123_J2_bd.D ∈ Ioo (D2Star opErr_DO123_J2_bd tabHaldane)
      (D2Max opErr_DO123_J2_bd tabHaldane tabHaldanePeak) := by
    have hD : opErr_DO123_J2_bd.D = 32 / 100 := rfl
    have hr : opErr_DO123_J2_bd.r = 1 / 3 := rfl
    have hs2 : opErr_DO123_J2_bd.s2In = 150 := rfl
    refine ⟨?_, ?_⟩
    · rw [D2Star_def, opErr_DO123_J2_bd.r₂_def, hr, hs2, hD]; linarith [tabHaldane_150_bounds.2]
    · rw [D2Max_def, opErr_DO123_J2_bd.r₂_def, hr, hD]; linarith [tabHaldane_peak_bounds.1]
  have h2_l12 : (opErr_DO123_J2_bd.s1In : WithTop ℝ) =
      lambda1Two opErr_DO123_J2_bd tabMonod06 (6 / 10) := by
    symm; rw [lambda1Two_def, lambda1_coe_eq_iff h₁, opErr_DO123_J2_bd.D₂_def,
      opErr_DO123_J2_bd.r₂_def, tabMonod06_def, monodGrowth_def]
    norm_num [opErr_DO123_J2_bd]
  have h2_not : ¬ regionBehaviorJ2 tabStoich opErr_DO123_J2_bd tabMonod06 tabHaldane (6 / 10)
      tabHaldanePeak := fun hr2 ↦
    e00_10_absent_of h₁ h₂ h2_l12.le ⟨hr2.2.2.2.1.1, hr2.2.2.2.1.2.1⟩
  let u := opErr_DO123_J1_union
  have hu_D : u.D = 28 / 100 := rfl
  have hu_r : u.r = 1 / 3 := rfl
  have hu_s2 : u.s2In = 10 := rfl
  have hu_btwn : u.D ∈ Ioo (D2Star u tabHaldane) (D2Max u tabHaldane tabHaldanePeak) := by
    refine ⟨?_, ?_⟩
    · rw [D2Star_def, u.r₂_def, hu_r, hu_s2, hu_D]; linarith [tabHaldane_10_bounds_err.2]
    · rw [D2Max_def, u.r₂_def, hu_r, hu_D]; linarith [tabHaldane_peak_bounds.1]
  have hu_D₂ : u.D₂ = 42 / 100 := by
    simp [u, opErr_DO123_J1_union, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hu_l12 : lambda1Two u tabMonod06 (6 / 10) = ((1491 / 90 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h₁, hu_D₂, tabMonod06_def, monodGrowth_def]; norm_num
  have hu_l22_lt : lambda22Two u tabHaldane tabHaldanePeak < ((200 : ℝ) : WithTop ℝ) := by
    rw [lambda22Two_def]
    exact err_lambda22_lt_of_gt (by rw [hu_D₂, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) u.D₂_pos (by rw [hu_D₂]; norm_num)
  have hu_l22_ne : lambda22Two u tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff u h₂).mpr
      (by rw [u.r₂_def, hu_r, hu_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l₂₂, hl₂₂⟩ := WithTop.ne_top_iff_exists.mp hu_l22_ne
  have hl₂₂_lt : l₂₂ < 200 := WithTop.coe_lt_coe.mp (hl₂₂ ▸ hu_l22_lt)
  have hu_F22 : F22 tabStoich u tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
      (u.s1In : WithTop ℝ) := by
    rw [F22_def, hu_l12, ← hl₂₂, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 1491 / 90 + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂ - 10) < 200
    linarith
  have hu_l11_top : lambda1One u tabMonod06 (6 / 10) = ⊤ :=
    (lambda1One_eq_top_iff u h₁).mpr (by rw [u.r₁_def]; norm_num [u, opErr_DO123_J1_union])
  have hu_mem : u ∈ regionDO123_J26 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨by norm_num [u, opErr_DO123_J1_union],
      (by norm_num : (10 : ℝ) < 48).trans err_tabHaldanePeak_bounds.1,
      ⟨hu_btwn.1, lt_min (by rw [u.r₂_def]; norm_num [u, opErr_DO123_J1_union]) hu_btwn.2⟩,
      hu_F22, hu_l11_top ▸ WithTop.coe_lt_top _⟩
  have hu_reg := regionBehaviorJ26_of_mem_DO123 h₁ h₂ hu_mem
  exact ⟨⟨h1_D2m, h1_l12, h1_not⟩, ⟨h2_btwn, h2_l12, h2_not⟩,
    ⟨hu_btwn, (by rw [hu_l12, WithTop.coe_le_coe]; norm_num [u, opErr_DO123_J1_union]),
      hu_reg, fun hr1 ↦ hr1.2.2.2.2.1
        ⟨hu_reg.2.2.2.2.1.1, hu_reg.2.2.2.2.1.2.1, hu_reg.2.2.2.2.1.2.2.1⟩⟩⟩

/-- Subscript typo `r_2 m_2` in `\mathcal{J}_{20}` (`\label{TabRegionCondDO123}`, line 2440):
when `r_2 m_1 ≤ D < r_2 m_2`, `\lambda_1^2 = ⊤` and `F_{22} = ⊤`, making `\max(F_{12}, F_{22}) <
S_1^{in}` impossible; repaired to `r_2 m_1`. -/
noncomputable def opErr_DO123_J20_m1 : SerialOpParams :=
  ⟨17 / 100, 1 / 3, 1000, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabDO123_J20_subscript_r2m2 :
    opErr_DO123_J20_m1.r₂ * (2 / 10) ≤ opErr_DO123_J20_m1.D ∧
      opErr_DO123_J20_m1.D < opErr_DO123_J20_m1.r₂ * (74 / 100) ∧
      F22 tabStoich opErr_DO123_J20_m1 (monodGrowth (2 / 10) (71 / 10)) tabHaldane (2 / 10)
        tabHaldanePeak = ⊤ := by
  have htop : lambda1Two opErr_DO123_J20_m1 (monodGrowth (2 / 10) (71 / 10)) (2 / 10) = ⊤ :=
    (lambda1Two_eq_top_iff opErr_DO123_J20_m1
      (isMonoGrowth_monodGrowth (by norm_num) (by norm_num))).mpr
        (by rw [opErr_DO123_J20_m1.r₂_def]; norm_num [opErr_DO123_J20_m1])
  refine ⟨by rw [opErr_DO123_J20_m1.r₂_def]; norm_num [opErr_DO123_J20_m1],
    by rw [opErr_DO123_J20_m1.r₂_def]; norm_num [opErr_DO123_J20_m1], ?_⟩
  rw [F22_def, htop, Fcurve_top_left]

/-- Duplicate conditions on `\mathcal{J}_{10}` and `\mathcal{J}_{24}` (`\label{TabRegionCondDO123}`,
lines 2469/2487 and 2477/2495), plus `\mathcal{J}_{13}` (`\max`, line 2472), `\mathcal{J}_5`
(`r_1 m_1`, line 2486), and `\mathcal{J}_{16}` (omitting `F_{22}`, line 2423). -/
noncomputable def opErr_DO123_J10 : SerialOpParams :=
  ⟨16 / 100, 1 / 3, 1000, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness in `FigDO2` satisfying printed `\mathcal{J}_{10}` and `\mathcal{J}_{13}` yet
realizing `\mathcal{J}_{24}`. -/
noncomputable def opErr_DO123_J24 : SerialOpParams :=
  ⟨16 / 100, 1 / 3, 1000, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness in `FigDO2` realizing `\mathcal{J}_5` despite `r_1 m_1 < D`. -/
noncomputable def opErr_DO123_J5_DO2 : SerialOpParams :=
  ⟨19 / 100, 1 / 3, 150, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness in `FigDO2` satisfying printed `\mathcal{J}_{16}` yet realizing `\mathcal{J}_{23}`. -/
noncomputable def opErr_DO123_J16_DO2 : SerialOpParams :=
  ⟨12 / 100, 1 / 3, 1000, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabDO123_J10_J24_J13_J5_J16 :
    -- `opErr_DO123_J10` (`FigDO1`) satisfies printed `\mathcal{J}_{24}` yet is `\mathcal{J}_{10}`
    (opErr_DO123_J10 ∈ regionDO123_J10 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      regionBehaviorJ10 tabStoich opErr_DO123_J10 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      ¬ regionBehaviorJ24 tabStoich opErr_DO123_J10 tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak) ∧
    -- `opErr_DO123_J24` (`FigDO2`) satisfies printed `\mathcal{J}_{10}` & `\mathcal{J}_{13}` yet
    -- is `\mathcal{J}_{24}`
    (opErr_DO123_J24 ∈ regionDO123_J24 tabStoich tabMonod03 tabHaldane (3 / 10) tabHaldanePeak ∧
      regionBehaviorJ24 tabStoich opErr_DO123_J24 tabMonod03 tabHaldane (3 / 10) tabHaldanePeak ∧
      ¬ regionBehaviorJ10 tabStoich opErr_DO123_J24 tabMonod03 tabHaldane (3 / 10)
        tabHaldanePeak ∧
      ¬ regionBehaviorJ13 tabStoich opErr_DO123_J24 tabMonod03 tabHaldane (3 / 10)
        tabHaldanePeak) ∧
    -- `opErr_DO123_J5_DO2` (`FigDO2`) is `\mathcal{J}_5` despite `r_1 m_1 < D`
    (opErr_DO123_J5_DO2.r₁ * (3 / 10) < opErr_DO123_J5_DO2.D ∧
      opErr_DO123_J5_DO2 ∈ regionDO123_J5 tabStoich tabMonod03 tabHaldane (3 / 10)
        tabHaldanePeak ∧
      regionBehaviorJ5 tabStoich opErr_DO123_J5_DO2 tabMonod03 tabHaldane (3 / 10)
        tabHaldanePeak) ∧
    -- `opErr_DO123_J16_DO2` (`FigDO2`) satisfies printed `\mathcal{J}_{16}` yet is
    -- `\mathcal{J}_{23}`
    (opErr_DO123_J16_DO2.D < min (opErr_DO123_J16_DO2.r₂ * (3 / 10))
        (D1Star opErr_DO123_J16_DO2 tabHaldane) ∧
      lambda1Two opErr_DO123_J16_DO2 tabMonod03 (3 / 10) < (opErr_DO123_J16_DO2.s1In :
        WithTop ℝ) ∧
      (opErr_DO123_J16_DO2.s1In : WithTop ℝ) < lambda1One opErr_DO123_J16_DO2 tabMonod03 (3 / 10) ∧
      regionBehaviorJ23 tabStoich opErr_DO123_J16_DO2 tabMonod03 tabHaldane (3 / 10)
        tabHaldanePeak ∧
      ¬ regionBehaviorJ16 tabStoich opErr_DO123_J16_DO2 tabMonod03 tabHaldane (3 / 10)
        tabHaldanePeak) := by
  have h6 := tabMonod06_isMono; have h3 := tabMonod03_isMono; have h₂ := tabHaldane_isInhibited
  -- 1. J10 on FigDO1
  let p1 := opErr_DO123_J10
  have hp1_D : p1.D = 16 / 100 := rfl
  have hp1_r : p1.r = 1 / 3 := rfl
  have hp1_s2 : p1.s2In = 150 := rfl
  have h1_D₁ : p1.D₁ = 48 / 100 := by
    simp [p1, opErr_DO123_J10, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have h1_D₂ : p1.D₂ = 24 / 100 := by
    simp [p1, opErr_DO123_J10, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have h1_l11 : lambda1One p1 tabMonod06 (6 / 10) = ((142 / 5 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h6, h1_D₁, tabMonod06_def, monodGrowth_def]; norm_num
  have h1_l12 : lambda1Two p1 tabMonod06 (6 / 10) = ((71 / 15 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h6, h1_D₂, tabMonod06_def, monodGrowth_def]; norm_num
  have h1_l22_1_lt : lambda22One p1 tabHaldane tabHaldanePeak < ((150 : ℝ) : WithTop ℝ) := by
    rw [lambda22One_def]
    exact err_lambda22_lt_of_gt (by rw [h1_D₁, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) p1.D₁_pos (by rw [h1_D₁]; norm_num)
  have h1_l22_2_lt : lambda22Two p1 tabHaldane tabHaldanePeak < ((550 : ℝ) : WithTop ℝ) := by
    rw [lambda22Two_def]
    exact err_lambda22_lt_of_gt (by rw [h1_D₂, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) p1.D₂_pos (by rw [h1_D₂]; norm_num)
  have h1_F12 : F12 tabStoich p1 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
      (p1.s1In : WithTop ℝ) := by
    rw [F12_def, h1_l11]
    have hlt := Fcurve_lt_of_eq_left (sc := tabStoich) (s2In := 150)
      (a := ((142 / 5 : ℝ) : WithTop ℝ)) WithTop.coe_ne_top (ne_top_of_lt h1_l22_1_lt) h1_l22_1_lt
    rw [Fcurve_coe_coe] at hlt
    exact hlt.trans (WithTop.coe_lt_coe.mpr (by norm_num [p1, opErr_DO123_J10]))
  have h1_l22_2_ne : lambda22Two p1 tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff p1 h₂).mpr
      (by rw [p1.r₂_def, hp1_r, hp1_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l1_22, hl1_22⟩ := WithTop.ne_top_iff_exists.mp h1_l22_2_ne
  have hl1_22_lt : l1_22 < 550 := WithTop.coe_lt_coe.mp (hl1_22 ▸ h1_l22_2_lt)
  have h1_F22 : F22 tabStoich p1 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
      (p1.s1In : WithTop ℝ) := by
    rw [F22_def, h1_l12, ← hl1_22, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 71 / 15 + (4214 / 100 : ℝ) / (1165 / 10) * (l1_22 - 150) < 1000
    linarith
  have h1_btwn := btwn_lambda2Two_of_lt_D2Star h₂
    (by rw [D2Star_def, p1.r₂_def, hp1_r, hp1_s2, hp1_D]; linarith [tabHaldane_150_bounds.1])
  have h1_mem : p1 ∈ regionDO123_J10 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨by norm_num [p1, opErr_DO123_J10],
      err_tabHaldanePeak_bounds.2.trans (by norm_num [p1, opErr_DO123_J10]),
      ⟨by rw [D1Star_def, p1.r₁_def, hp1_r, hp1_s2, hp1_D]; linarith [tabHaldane_150_bounds.2],
        lt_min (by rw [p1.r₁_def]; norm_num [p1, opErr_DO123_J10])
          (lt_min (by rw [D1Max_def, p1.r₁_def, hp1_r, hp1_D]; linarith [tabHaldane_peak_bounds.1])
            (by rw [D2Max_def, p1.r₂_def, hp1_r, hp1_D]; linarith [tabHaldane_peak_bounds.1]))⟩,
      h1_btwn.2.le, max_lt (by rw [h1_l11, WithTop.coe_lt_coe]; norm_num [p1, opErr_DO123_J10])
        (max_lt h1_F12 h1_F22)⟩
  have h1_reg := regionBehaviorJ10_of_mem_DO123 h6 h₂ h1_mem
  -- 2. J24 on FigDO2
  let p2 := opErr_DO123_J24
  have hp2_D : p2.D = 16 / 100 := rfl
  have hp2_r : p2.r = 1 / 3 := rfl
  have hp2_s2 : p2.s2In = 150 := rfl
  have h2_D₂ : p2.D₂ = 24 / 100 := by
    simp [p2, opErr_DO123_J24, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have h2_l11_top : lambda1One p2 tabMonod03 (3 / 10) = ⊤ :=
    (lambda1One_eq_top_iff p2 h3).mpr (by rw [p2.r₁_def]; norm_num [p2, opErr_DO123_J24])
  have h2_l12 : lambda1Two p2 tabMonod03 (3 / 10) = ((142 / 5 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h3, h2_D₂, tabMonod03_def, monodGrowth_def]; norm_num
  have h2_l22 : lambda22Two p2 tabHaldane tabHaldanePeak = (l1_22 : WithTop ℝ) := by
    rw [hl1_22, lambda22Two_def, lambda22Two_def, h2_D₂, h1_D₂]
  have h2_F22 : F22 tabStoich p2 tabMonod03 tabHaldane (3 / 10) tabHaldanePeak <
      (p2.s1In : WithTop ℝ) := by
    rw [F22_def, h2_l12, h2_l22, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 142 / 5 + (4214 / 100 : ℝ) / (1165 / 10) * (l1_22 - 150) < 1000
    linarith
  have h2_btwn := btwn_lambda2Two_of_lt_D2Star h₂
    (by rw [D2Star_def, p2.r₂_def, hp2_r, hp2_s2, hp2_D]; linarith [tabHaldane_150_bounds.1])
  have h2_mem : p2 ∈ regionDO123_J24 tabStoich tabMonod03 tabHaldane (3 / 10) tabHaldanePeak :=
    ⟨by norm_num [p2, opErr_DO123_J24],
      err_tabHaldanePeak_bounds.2.trans (by norm_num [p2, opErr_DO123_J24]),
      ⟨by rw [D1Star_def, p2.r₁_def, hp2_r, hp2_s2, hp2_D]; linarith [tabHaldane_150_bounds.2],
        lt_min (by rw [p2.r₂_def]; norm_num [p2, opErr_DO123_J24])
          (lt_min (by rw [D1Max_def, p2.r₁_def, hp2_r, hp2_D]; linarith [tabHaldane_peak_bounds.1])
            (by rw [D2Max_def, p2.r₂_def, hp2_r, hp2_D]; linarith [tabHaldane_peak_bounds.1]))⟩,
      h2_btwn.2.le,
      max_lt (by rw [h2_l12, WithTop.coe_lt_coe]; norm_num [p2, opErr_DO123_J24]) h2_F22,
      h2_l11_top ▸ WithTop.coe_lt_top _⟩
  have h2_reg := regionBehaviorJ24_of_mem_DO123 h3 h₂ h2_mem
  -- 3. J5 on FigDO2
  let p5 := opErr_DO123_J5_DO2
  have hp5_D : p5.D = 19 / 100 := rfl
  have hp5_r : p5.r = 1 / 3 := rfl
  have hp5_s2 : p5.s2In = 150 := rfl
  have h5_D₂ : p5.D₂ = 285 / 1000 := by
    simp [p5, opErr_DO123_J5_DO2, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have h5_l12 : lambda1Two p5 tabMonod03 (3 / 10) = ((1349 / 10 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h3, h5_D₂, tabMonod03_def, monodGrowth_def]; norm_num
  have h5_l11_top : lambda1One p5 tabMonod03 (3 / 10) = ⊤ :=
    (lambda1One_eq_top_iff p5 h3).mpr (by rw [p5.r₁_def]; norm_num [p5, opErr_DO123_J5_DO2])
  have h5_l22_gt : ((400 : ℝ) : WithTop ℝ) < lambda22Two p5 tabHaldane tabHaldanePeak := by
    rw [lambda22Two_def]
    exact (err_lambda2_btwn (by norm_num) p5.D₂_pos
      (by rw [h5_D₂, tabHaldane_def, haldaneGrowth_def]; norm_num)).2
  have h5_l22_ne : lambda22Two p5 tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff p5 h₂).mpr
      (by rw [p5.r₂_def, hp5_r, hp5_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l5_22, hl5_22⟩ := WithTop.ne_top_iff_exists.mp h5_l22_ne
  have hl5_22_gt : 400 < l5_22 := WithTop.coe_lt_coe.mp (hl5_22 ▸ h5_l22_gt)
  have h5_F22 : (p5.s1In : WithTop ℝ) < F22 tabStoich p5 tabMonod03 tabHaldane (3 / 10)
      tabHaldanePeak := by
    rw [F22_def, h5_l12, ← hl5_22, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 150 < 1349 / 10 + (4214 / 100 : ℝ) / (1165 / 10) * (l5_22 - 150)
    linarith
  have h5_mem : p5 ∈ regionDO123_J5 tabStoich tabMonod03 tabHaldane (3 / 10) tabHaldanePeak :=
    ⟨by norm_num [p5, opErr_DO123_J5_DO2],
      by rw [h5_l12, WithTop.coe_lt_coe]; norm_num [p5, opErr_DO123_J5_DO2],
      lt_min (h5_l11_top ▸ WithTop.coe_lt_top _) h5_F22,
      Or.inl ⟨err_tabHaldanePeak_bounds.2.trans (by norm_num [p5, opErr_DO123_J5_DO2]),
        ⟨by rw [D1Max_def, p5.r₁_def, hp5_r, hp5_D]; linarith [tabHaldane_peak_bounds.2],
          lt_min (by rw [p5.r₂_def]; norm_num [p5, opErr_DO123_J5_DO2])
            (by rw [D2Star_def, p5.r₂_def, hp5_r, hp5_s2, hp5_D]
                linarith [tabHaldane_150_bounds.1])⟩⟩⟩
  have h5_reg := regionBehaviorJ5_of_mem_DO123 h3 h₂ h5_mem
  -- 4. J16 vs J23 on FigDO2
  let p16 := opErr_DO123_J16_DO2
  have hp16_D : p16.D = 12 / 100 := rfl
  have hp16_r : p16.r = 1 / 3 := rfl
  have hp16_s2 : p16.s2In = 150 := rfl
  have h16_D₂ : p16.D₂ = 18 / 100 := by
    simp [p16, opErr_DO123_J16_DO2, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have h16_l11_top : lambda1One p16 tabMonod03 (3 / 10) = ⊤ :=
    (lambda1One_eq_top_iff p16 h3).mpr (by rw [p16.r₁_def]; norm_num [p16, opErr_DO123_J16_DO2])
  have h16_l12 : lambda1Two p16 tabMonod03 (3 / 10) = ((213 / 20 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h3, h16_D₂, tabMonod03_def, monodGrowth_def]; norm_num
  have h16_l22_2_lt : lambda22Two p16 tabHaldane tabHaldanePeak < ((800 : ℝ) : WithTop ℝ) := by
    rw [lambda22Two_def]
    exact err_lambda22_lt_of_gt (by rw [h16_D₂, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) p16.D₂_pos (by rw [h16_D₂]; norm_num)
  have h16_l22_ne : lambda22Two p16 tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff p16 h₂).mpr
      (by rw [p16.r₂_def, hp16_r, hp16_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l16_22, hl16_22⟩ := WithTop.ne_top_iff_exists.mp h16_l22_ne
  have hl16_22_lt : l16_22 < 800 := WithTop.coe_lt_coe.mp (hl16_22 ▸ h16_l22_2_lt)
  have h16_F22 : F22 tabStoich p16 tabMonod03 tabHaldane (3 / 10) tabHaldanePeak <
      (p16.s1In : WithTop ℝ) := by
    rw [F22_def, h16_l12, ← hl16_22, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 213 / 20 + (4214 / 100 : ℝ) / (1165 / 10) * (l16_22 - 150) < 1000
    linarith
  have h16_Dlt : p16.D < min (p16.r₂ * (3 / 10)) (D1Star p16 tabHaldane) :=
    lt_min (by rw [p16.r₂_def]; norm_num [p16, opErr_DO123_J16_DO2])
      (by rw [D1Star_def, p16.r₁_def, hp16_r, hp16_s2, hp16_D]; linarith [tabHaldane_150_bounds.1])
  have h16_mem : p16 ∈ regionDO123_J23 tabStoich tabMonod03 tabHaldane (3 / 10) tabHaldanePeak :=
    ⟨by norm_num [p16, opErr_DO123_J16_DO2],
      err_tabHaldanePeak_bounds.2.trans (by norm_num [p16, opErr_DO123_J16_DO2]),
      h16_Dlt, h16_F22, h16_l11_top ▸ WithTop.coe_lt_top _⟩
  have h16_reg := regionBehaviorJ23_of_mem_DO123 h3 h₂ h16_mem
  exact ⟨⟨h1_mem, h1_reg, fun hj24 ↦ hj24.2.2.2.2.2.2.1
      ⟨h1_reg.2.2.2.2.2.2.1.1, h1_reg.2.2.2.2.2.2.1.2.1, h1_reg.2.2.2.2.2.2.1.2.2.1⟩⟩,
    ⟨h2_mem, h2_reg, fun hj10 ↦ h2_reg.2.2.2.2.2.2.1
      ⟨hj10.2.2.2.2.2.2.1.1, hj10.2.2.2.2.2.2.1.2.1, hj10.2.2.2.2.2.2.1.2.2.1⟩,
      fun hj13 ↦ not_isBranchLES_and_isBranchUnstable
        ⟨h2_reg.2.2.2.1.2.2, hj13.2.2.2.1.2.2⟩⟩,
    ⟨by rw [p5.r₁_def]; norm_num [p5, opErr_DO123_J5_DO2], h5_mem, h5_reg⟩,
    ⟨h16_Dlt, by rw [h16_l12, WithTop.coe_lt_coe]; norm_num [p16, opErr_DO123_J16_DO2],
      h16_l11_top ▸ WithTop.coe_lt_top _, h16_reg,
      fun hj16 ↦ hj16.2.2.2.2.2.1
        ⟨h16_reg.2.2.2.2.2.1.1, h16_reg.2.2.2.2.2.1.2.1, h16_reg.2.2.2.2.2.1.2.2.1⟩⟩⟩

/-- Counterexamples to `\mathcal{J}_{27}` (`S_2^{in} < S_2^m`, lines
2527, 2541): both `r_1 m_1 < D < r_2 m_1` (`m₁ = 0.48`) and `D < r_1 m_1` with `F_{22} < S_1^{in} <
F_{12}` (`m₁ = 0.52`) satisfy printed `S_1^{in} ∈ (F_{22}, +\infty)` and
`D ∈ (D_1^*, \min(r_2 m_1, D_1^m, D_2^m))` while `\mathcal{E}_{10}^{10}` is absent, refuting
`regionBehaviorJ27`. -/
noncomputable def opErr_DO123_J27_r1m1 : SerialOpParams :=
  ⟨17 / 100, 1 / 3, 1000, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness `D < r_1 m_1` with `F_{22} < S_1^{in} < F_{12}` refuting printed `\mathcal{J}_{27}`. -/
noncomputable def opErr_DO123_J27_F12 : SerialOpParams :=
  ⟨17 / 100, 1 / 3, 250, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabDO123_J27_omits_r1m1_F12 :
    let μ48 := monodGrowth (48 / 100) (71 / 10)
    let μ52 := monodGrowth (52 / 100) (71 / 10)
    (opErr_DO123_J27_r1m1.D ∈ Ioo (D1Star opErr_DO123_J27_r1m1 tabHaldane)
        (min (opErr_DO123_J27_r1m1.r₂ * (48 / 100))
          (min (D1Max opErr_DO123_J27_r1m1 tabHaldane tabHaldanePeak)
            (D2Max opErr_DO123_J27_r1m1 tabHaldane tabHaldanePeak))) ∧
      F22 tabStoich opErr_DO123_J27_r1m1 μ48 tabHaldane (48 / 100) tabHaldanePeak <
        (opErr_DO123_J27_r1m1.s1In : WithTop ℝ) ∧
      ¬ regionBehaviorJ27 tabStoich opErr_DO123_J27_r1m1 μ48 tabHaldane (48 / 100)
        tabHaldanePeak) ∧
    (opErr_DO123_J27_F12.D < opErr_DO123_J27_F12.r₁ * (52 / 100) ∧
      F22 tabStoich opErr_DO123_J27_F12 μ52 tabHaldane (52 / 100) tabHaldanePeak <
        (opErr_DO123_J27_F12.s1In : WithTop ℝ) ∧
      (opErr_DO123_J27_F12.s1In : WithTop ℝ) <
        F12 tabStoich opErr_DO123_J27_F12 μ52 tabHaldane (52 / 100) tabHaldanePeak ∧
      ¬ regionBehaviorJ27 tabStoich opErr_DO123_J27_F12 μ52 tabHaldane (52 / 100)
        tabHaldanePeak) := by
  have h48 : IsMonoGrowth (monodGrowth (48 / 100) (71 / 10)) (48 / 100) :=
    isMonoGrowth_monodGrowth (by norm_num) (by norm_num)
  have h52 : IsMonoGrowth (monodGrowth (52 / 100) (71 / 10)) (52 / 100) :=
    isMonoGrowth_monodGrowth (by norm_num) (by norm_num)
  have h₂ := tabHaldane_isInhibited
  let p := opErr_DO123_J27_r1m1
  have hD₁ : p.D₁ = 51 / 100 := by
    simp [p, opErr_DO123_J27_r1m1, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hD₂ : p.D₂ = 51 / 200 := by
    simp [p, opErr_DO123_J27_r1m1, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hl22_lt : lambda22Two p tabHaldane tabHaldanePeak < ((485 : ℝ) : WithTop ℝ) := by
    rw [lambda22Two_def]
    exact err_lambda22_lt_of_gt (by rw [hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) p.D₂_pos (by rw [hD₂]; norm_num)
  have hl22_ne : lambda22Two p tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff p h₂).mpr (by
      have hp_D : p.D = 17 / 100 := rfl
      have hp_r : p.r = 1 / 3 := rfl
      rw [p.r₂_def, hp_r, hp_D]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l₂₂, hl₂₂⟩ := WithTop.ne_top_iff_exists.mp hl22_ne
  have hl₂₂_lt : l₂₂ < 485 := WithTop.coe_lt_coe.mp (hl₂₂ ▸ hl22_lt)
  have hl12_48 : lambda1Two p (monodGrowth (48 / 100) (71 / 10)) (48 / 100) =
      ((1207 / 150 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h48, hD₂, monodGrowth_def]; norm_num
  have hF22_48 : F22 tabStoich p (monodGrowth (48 / 100) (71 / 10)) tabHaldane (48 / 100)
      tabHaldanePeak < (p.s1In : WithTop ℝ) := by
    rw [F22_def, hl12_48, ← hl₂₂, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 1207 / 150 + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂ - 10) < 1000
    linarith
  have hl11_48 : lambda1One p (monodGrowth (48 / 100) (71 / 10)) (48 / 100) = ⊤ :=
    (lambda1One_eq_top_iff p h48).mpr (by rw [p.r₁_def]; norm_num [p, opErr_DO123_J27_r1m1])
  have hD_48 : p.D ∈ Ioo (D1Star p tabHaldane)
      (min (p.r₂ * (48 / 100))
        (min (D1Max p tabHaldane tabHaldanePeak) (D2Max p tabHaldane tabHaldanePeak))) := by
    have hDp : p.D = 17 / 100 := rfl
    have hrp : p.r = 1 / 3 := rfl
    have hs2p : p.s2In = 10 := rfl
    exact ⟨by rw [D1Star_def, p.r₁_def, hrp, hs2p, hDp]; linarith [tabHaldane_10_bounds_err.2],
      lt_min (by rw [p.r₂_def]; norm_num [p, opErr_DO123_J27_r1m1])
        (lt_min (by rw [D1Max_def, p.r₁_def, hrp, hDp]; linarith [tabHaldane_peak_bounds.1])
          (by rw [D2Max_def, p.r₂_def, hrp, hDp]; linarith [tabHaldane_peak_bounds.1]))⟩
  let q := opErr_DO123_J27_F12
  have hqD₁ : q.D₁ = 51 / 100 := by
    simp [q, opErr_DO123_J27_F12, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hqD₂ : q.D₂ = 51 / 200 := by
    simp [q, opErr_DO123_J27_F12, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hql22 : lambda22Two q tabHaldane tabHaldanePeak = (l₂₂ : WithTop ℝ) := by
    rw [hl₂₂, lambda22Two_def, lambda22Two_def, hqD₂, hD₂]
  have hl12_52 : lambda1Two q (monodGrowth (52 / 100) (71 / 10)) (52 / 100) =
      ((3621 / 530 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h52, hqD₂, monodGrowth_def]; norm_num
  have hF22_52 : F22 tabStoich q (monodGrowth (52 / 100) (71 / 10)) tabHaldane (52 / 100)
      tabHaldanePeak < (q.s1In : WithTop ℝ) := by
    rw [F22_def, hl12_52, hql22, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change 3621 / 530 + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂ - 10) < 250
    linarith
  have hl11_52 : lambda1One q (monodGrowth (52 / 100) (71 / 10)) (52 / 100) =
      ((3621 / 10 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h52, hqD₁, monodGrowth_def]; norm_num
  have h22_1_gt : ((10 : ℝ) : WithTop ℝ) < lambda22One q tabHaldane tabHaldanePeak := by
    rw [lambda22One_def]
    exact (WithTop.coe_lt_coe.mpr ((by norm_num : (10 : ℝ) < 48).trans
      err_tabHaldanePeak_bounds.1)).trans_le
      (s2m_le_lambda22 h₂ q.D₁_pos (err_gt_tabHaldane_peak (by rw [hqD₁]; norm_num)).le)
  have hF12_52 : (q.s1In : WithTop ℝ) <
      F12 tabStoich q (monodGrowth (52 / 100) (71 / 10)) tabHaldane (52 / 100) tabHaldanePeak := by
    rw [F12_def, hl11_52]
    have hlt := Fcurve_lt_of_eq_left (sc := tabStoich) (s2In := q.s2In)
      (a := ((3621 / 10 : ℝ) : WithTop ℝ)) WithTop.coe_ne_top WithTop.coe_ne_top h22_1_gt
    have heq : (((3621 / 10 : ℝ) + (tabStoich.k₁ / tabStoich.k₂) * (10 - q.s2In) : ℝ) :
        WithTop ℝ) = ((3621 / 10 : ℝ) : WithTop ℝ) := by
      simp [q, opErr_DO123_J27_F12]
    rw [Fcurve_coe_coe, heq] at hlt
    exact lt_trans (WithTop.coe_lt_coe.mpr (by norm_num [q, opErr_DO123_J27_F12])) hlt
  exact ⟨⟨hD_48, hF22_48, fun hj27 ↦ e10_10_absent_of h48 h₂ (hl11_48 ▸ le_top)
      ⟨hj27.2.2.2.2.2.2.1.1, hj27.2.2.2.2.2.2.1.2.1, hj27.2.2.2.2.2.2.1.2.2.1⟩⟩,
    ⟨by rw [q.r₁_def]; norm_num [q, opErr_DO123_J27_F12], hF22_52, hF12_52,
      fun hj27 ↦ e10_10_absent_of h52 h₂
        (by rw [hl11_52, WithTop.coe_le_coe]; norm_num [q, opErr_DO123_J27_F12])
        ⟨hj27.2.2.2.2.2.2.1.1, hj27.2.2.2.2.2.2.1.2.1, hj27.2.2.2.2.2.2.1.2.2.1⟩⟩⟩

/-! ## 4. Table 9 (`\label{TabRegionCondDO4}`, lines 2571–2656) -/

/-- Closed-bracket and lower-`D` counterexamples to `\label{TabRegionCondDO4}`:
- `opErr_DO4_J32_bd` (`S₁^{in} = \lambda_1^1`): refutes `[\lambda_1^1, +\infty)` on
  `\mathcal{J}_{32}`.
- `opErr_DO4_J46_bd` (`S₁^{in} = \lambda_1^2`): refutes `[\lambda_1^2, F_{22})` on
  `\mathcal{J}_{46}`.
- `opErr_DO4_J38_lo` (`D = 0.15 < D_2^m, m₁ = 0.505`): satisfies printed `[0, min(...))` and
  `(F_{12}, \lambda_1^2)` on `\mathcal{J}_{38}` yet `E00_01` exists, refuting `regionBehaviorJ38`.
- `opErr_DO4_J36` (`FigDO4`: `D = 0.40 ∈ (D_2^m, r_1 m_1), S₁^{in} = 1000`): satisfies printed
  `\mathcal{J}_{36}` yet lies in `regionDO4_J32` (`regionBehaviorJ32`), refuting
  `\mathcal{J}_{36}`. -/
noncomputable def opErr_DO4_J32_bd : SerialOpParams :=
  ⟨40 / 100, 7 / 10, 142, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Boundary witness `S_1^{in} = \lambda_1^2` refuting `[\lambda_1^2, F_{22})` on
`\mathcal{J}_{46}`. -/
noncomputable def opErr_DO4_J46_bd : SerialOpParams :=
  ⟨9 / 100, 7 / 10, 71 / 10, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Lower-`D` witness `D = 0.15 < D_2^m` refuting `[0, \min(...))` on `\mathcal{J}_{38}`. -/
noncomputable def opErr_DO4_J38_lo : SerialOpParams :=
  ⟨15 / 100, 7 / 10, 500, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Operating point `(D = 0.40, S_1^{in} = 1000)` on `FigDO4` refuting `\mathcal{J}_{36}`. -/
noncomputable def opErr_DO4_J36 : SerialOpParams :=
  ⟨40 / 100, 7 / 10, 1000, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_tabDO4_brackets_and_J36 :
    ((opErr_DO4_J32_bd.s1In : WithTop ℝ) = lambda1One opErr_DO4_J32_bd tabMonod06 (6 / 10) ∧
      ¬ regionBehaviorJ32 tabStoich opErr_DO4_J32_bd tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak) ∧
    ((opErr_DO4_J46_bd.s1In : WithTop ℝ) = lambda1Two opErr_DO4_J46_bd tabMonod06 (6 / 10) ∧
      ¬ regionBehaviorJ46 tabStoich opErr_DO4_J46_bd tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak) ∧
    (opErr_DO4_J38_lo.D < min (opErr_DO4_J38_lo.r₁ * (505 / 1000))
        (min (D1Star opErr_DO4_J38_lo tabHaldane)
          (D1Max opErr_DO4_J38_lo tabHaldane tabHaldanePeak)) ∧
      F12 tabStoich opErr_DO4_J38_lo (monodGrowth (505 / 1000) (71 / 10)) tabHaldane
        (505 / 1000) tabHaldanePeak < (opErr_DO4_J38_lo.s1In : WithTop ℝ) ∧
      (opErr_DO4_J38_lo.s1In : WithTop ℝ) <
        lambda1Two opErr_DO4_J38_lo (monodGrowth (505 / 1000) (71 / 10)) (505 / 1000) ∧
      ¬ regionBehaviorJ38 tabStoich opErr_DO4_J38_lo (monodGrowth (505 / 1000) (71 / 10))
        tabHaldane (505 / 1000) tabHaldanePeak) ∧
    (opErr_DO4_J36.D ∈ Ioo (D2Max opErr_DO4_J36 tabHaldane tabHaldanePeak)
        (opErr_DO4_J36.r₁ * (6 / 10)) ∧
      lambda1One opErr_DO4_J36 tabMonod06 (6 / 10) < (opErr_DO4_J36.s1In : WithTop ℝ) ∧
      (opErr_DO4_J36.s1In : WithTop ℝ) <
        min (lambda1Two opErr_DO4_J36 tabMonod06 (6 / 10))
          (F12 tabStoich opErr_DO4_J36 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) ∧
      opErr_DO4_J36 ∈ regionDO4_J32 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      regionBehaviorJ32 tabStoich opErr_DO4_J36 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      ¬ regionBehaviorJ36 tabStoich opErr_DO4_J36 tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak) := by
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have h505 : IsMonoGrowth (monodGrowth (505 / 1000) (71 / 10)) (505 / 1000) :=
    isMonoGrowth_monodGrowth (by norm_num) (by norm_num)
  have h32_l11 : (opErr_DO4_J32_bd.s1In : WithTop ℝ) =
      lambda1One opErr_DO4_J32_bd tabMonod06 (6 / 10) := by
    symm; rw [lambda1One_def, lambda1_coe_eq_iff h₁, opErr_DO4_J32_bd.D₁_def,
      opErr_DO4_J32_bd.r₁_def, tabMonod06_def, monodGrowth_def]
    norm_num [opErr_DO4_J32_bd]
  have h46_l12 : (opErr_DO4_J46_bd.s1In : WithTop ℝ) =
      lambda1Two opErr_DO4_J46_bd tabMonod06 (6 / 10) := by
    symm; rw [lambda1Two_def, lambda1_coe_eq_iff h₁, opErr_DO4_J46_bd.D₂_def,
      opErr_DO4_J46_bd.r₂_def, tabMonod06_def, monodGrowth_def]
    norm_num [opErr_DO4_J46_bd]
  let p38 := opErr_DO4_J38_lo
  have h38_D₁ : p38.D₁ = 3 / 14 := by
    simp [p38, opErr_DO4_J38_lo, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have h38_D₂ : p38.D₂ = 1 / 2 := by
    simp [p38, opErr_DO4_J38_lo, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have h38_l11 : lambda1One p38 (monodGrowth (505 / 1000) (71 / 10)) (505 / 1000) <
      ((6 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_lt_iff_apply_gt h505 (by norm_num) p38.D₁_pos, h38_D₁,
      monodGrowth_def]; norm_num
  have h38_l12 : (p38.s1In : WithTop ℝ) <
      lambda1Two p38 (monodGrowth (505 / 1000) (71 / 10)) (505 / 1000) := by
    rw [lambda1Two_def, lt_lambda1_iff_apply_lt h505 p38.s1In_nonneg p38.D₂_pos, h38_D₂,
      monodGrowth_def]; norm_num [p38, opErr_DO4_J38_lo]
  have h38_l22_lt : lambda22One p38 tabHaldane tabHaldanePeak < ((650 : ℝ) : WithTop ℝ) := by
    rw [lambda22One_def]
    exact err_lambda22_lt_of_gt (by rw [h38_D₁, tabHaldane_def, haldaneGrowth_def]; norm_num)
      (by norm_num) p38.D₁_pos (by rw [h38_D₁]; norm_num)
  have h38_l11_ne : lambda1One p38 (monodGrowth (505 / 1000) (71 / 10)) (505 / 1000) ≠ ⊤ :=
    (lambda1One_ne_top_iff p38 h505).mpr (by rw [p38.r₁_def]; norm_num [p38, opErr_DO4_J38_lo])
  have h38_l22_ne : lambda22One p38 tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22One_ne_top_iff p38 h₂).mpr (by
      have hD38 : p38.D = 15 / 100 := rfl
      have hr38 : p38.r = 7 / 10 := rfl
      rw [p38.r₁_def, hr38, hD38]; linarith [tabHaldane_peak_bounds.1])
  obtain ⟨l38_11, hl38_11⟩ := WithTop.ne_top_iff_exists.mp h38_l11_ne
  obtain ⟨l38_22, hl38_22⟩ := WithTop.ne_top_iff_exists.mp h38_l22_ne
  have hl38_11_lt : l38_11 < 6 := WithTop.coe_lt_coe.mp (hl38_11 ▸ h38_l11)
  have hl38_22_lt : l38_22 < 650 := WithTop.coe_lt_coe.mp (hl38_22 ▸ h38_l22_lt)
  have h38_F12 : F12 tabStoich p38 (monodGrowth (505 / 1000) (71 / 10)) tabHaldane (505 / 1000)
      tabHaldanePeak < (p38.s1In : WithTop ℝ) := by
    rw [F12_def, ← hl38_11, ← hl38_22, Fcurve_coe_coe, WithTop.coe_lt_coe]
    change l38_11 + (4214 / 100 : ℝ) / (1165 / 10) * (l38_22 - 150) < 500
    linarith
  have h38_l21_2 : lambda21Two p38 tabHaldane tabHaldanePeak < (p38.s2In : WithTop ℝ) := by
    rw [lambda21Two_def]
    refine (lambda21_le_lambda22 h₂ p38.D₂).trans_lt ?_
    exact err_lambda22_lt_of_gt
      (by rw [h38_D₂, tabHaldane_def, haldaneGrowth_def]; norm_num [p38, opErr_DO4_J38_lo])
      (by norm_num [p38, opErr_DO4_J38_lo]) p38.D₂_pos (by rw [h38_D₂]; norm_num)
  have h38_D : p38.D < min (p38.r₁ * (505 / 1000))
      (min (D1Star p38 tabHaldane) (D1Max p38 tabHaldane tabHaldanePeak)) := by
    have hD38 : p38.D = 15 / 100 := rfl
    have hr38 : p38.r = 7 / 10 := rfl
    have hs38 : p38.s2In = 150 := rfl
    exact lt_min (by rw [p38.r₁_def]; norm_num [p38, opErr_DO4_J38_lo])
      (lt_min (by rw [D1Star_def, p38.r₁_def, hr38, hD38, hs38]; linarith [tabHaldane_150_bounds.1])
        (by rw [D1Max_def, p38.r₁_def, hr38, hD38]; linarith [tabHaldane_peak_bounds.1]))
  let p36 := opErr_DO4_J36
  have h36_D₁ : p36.D₁ = 4 / 7 := by
    simp [p36, opErr_DO4_J36, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have h36_l11 : lambda1One p36 tabMonod06 (6 / 10) = ((142 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h₁, h36_D₁, tabMonod06_def, monodGrowth_def]; norm_num
  have h36_l12_top : lambda1Two p36 tabMonod06 (6 / 10) = ⊤ :=
    (lambda1Two_eq_top_iff p36 h₁).mpr (by rw [p36.r₂_def]; norm_num [p36, opErr_DO4_J36])
  have h36_D1m : D1Max p36 tabHaldane tabHaldanePeak < p36.D := by
    have hD36 : p36.D = 40 / 100 := rfl
    have hr36 : p36.r = 7 / 10 := rfl
    rw [D1Max_def, p36.r₁_def, hr36, hD36]; linarith [tabHaldane_peak_bounds.2]
  have h36_l22_top : lambda22One p36 tabHaldane tabHaldanePeak = ⊤ :=
    (lambda22One_eq_top_iff p36 h₂).mpr (by rw [← D1Max_def]; exact h36_D1m)
  have h36_F12_top : F12 tabStoich p36 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak = ⊤ := by
    rw [F12_def, h36_l22_top, Fcurve_top_right]
  have h36_mem32 : p36 ∈ regionDO4_J32 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨by norm_num [p36, opErr_DO4_J36],
      err_tabHaldanePeak_bounds.2.trans (by norm_num [p36, opErr_DO4_J36]),
      ⟨h36_D1m, by rw [p36.r₁_def]; norm_num [p36, opErr_DO4_J36]⟩,
      by rw [h36_l11, WithTop.coe_lt_coe]; norm_num [p36, opErr_DO4_J36],
      h36_l12_top ▸ WithTop.coe_lt_top _⟩
  have h36_reg := regionBehaviorJ32_of_mem_DO4 (sc := tabStoich) h₁ h₂ h36_mem32
  exact ⟨⟨h32_l11, fun hj32 ↦ e10_10_absent_of h₁ h₂ h32_l11.le
      ⟨hj32.2.2.2.2.2.2.1.1, hj32.2.2.2.2.2.2.1.2.1, hj32.2.2.2.2.2.2.1.2.2.1⟩⟩,
    ⟨h46_l12, fun hj46 ↦ e00_10_absent_of h₁ h₂ h46_l12.le
      ⟨hj46.2.2.2.1.1, hj46.2.2.2.1.2.1⟩⟩,
    ⟨h38_D, h38_F12, h38_l12,
      fun hj38 ↦ hj38.2.1 ((isReducedEq_eqE00_01_iff h505 h₂).mpr h38_l21_2)⟩,
    ⟨⟨((D2Max_lt_D1Max_iff h₂).mpr (by norm_num [p36, opErr_DO4_J36])).trans h36_D1m,
        by rw [p36.r₁_def]; norm_num [p36, opErr_DO4_J36]⟩,
      by rw [h36_l11, WithTop.coe_lt_coe]; norm_num [p36, opErr_DO4_J36],
      by rw [h36_l12_top, h36_F12_top, min_self]; exact WithTop.coe_lt_top _,
      h36_mem32, h36_reg,
      fun hj36 ↦ not_isBranchLES_and_isBranchUnstable
        ⟨h36_reg.2.2.2.2.2.2.1.2.2.2, hj36.2.2.2.2.2.2.1.2.2.2⟩⟩⟩

/-! ## 5. `PropPosiCurvDfix` (line 1288) & `PropDO-Dfix` / `TabRegionCondDO5` / `FigDO5Dfix` -/

/-- Witness `r = 1/3, D = 0.17, S₁^{in} = 20, S₂^{in} = 100 ∈ (S_{22}^{in*}, S_{24}^{in*})` for
repaired `\label{PropPosiCurvDfix}` bullet 2. -/
noncomputable def opErr_PosiCurv : SerialOpParams :=
  ⟨17 / 100, 1 / 3, 20, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to `\label{PropPosiCurvDfix}` (line 1288): the printed second bullet
`S_{24}^{in*} < S_2^{in} < S_{24}^{in*}` is universally empty, while `S_{22}^{in*} < S_2^{in} <
S_{24}^{in*}` is inhabited at `opErr_PosiCurv` and gives `F_{21} < \lambda_1^2 < F_{22}`
(`propPosiCurvDfix_two`). -/
theorem erratum_propPosiCurvDfix_bullet2 :
    (∀ op : SerialOpParams, ∀ μ₂ : ℝ → ℝ, ∀ s₂m : ℝ,
      ¬ (s24InStar op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < s24InStar op μ₂ s₂m)) ∧
    (s22InStar opErr_PosiCurv tabHaldane tabHaldanePeak < (opErr_PosiCurv.s2In : WithTop ℝ) ∧
      (opErr_PosiCurv.s2In : WithTop ℝ) < s24InStar opErr_PosiCurv tabHaldane tabHaldanePeak ∧
      F21 tabStoich opErr_PosiCurv tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
        lambda1Two opErr_PosiCurv tabMonod06 (6 / 10) ∧
      lambda1Two opErr_PosiCurv tabMonod06 (6 / 10) <
        F22 tabStoich opErr_PosiCurv tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) := by
  let p := opErr_PosiCurv
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hD₂ : p.D₂ = 51 / 200 := by
    simp [p, opErr_PosiCurv, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hbtwn : lambda21Two p tabHaldane tabHaldanePeak < (p.s2In : WithTop ℝ) ∧
      (p.s2In : WithTop ℝ) < lambda22Two p tabHaldane tabHaldanePeak :=
    err_lambda2_btwn p.s2In_nonneg p.D₂_pos
      (by rw [hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num [p, opErr_PosiCurv])
  have hp_D : p.D = 17 / 100 := rfl
  have hp_r : p.r = 1 / 3 := rfl
  have hp255 : (51 / 200 : ℝ) < tabHaldane tabHaldanePeak :=
    err_gt_tabHaldane_peak (by norm_num)
  have hord := (propPosiCurvDfix_two (sc := tabStoich) (op := p) h₁ h₂
    (by rw [p.r₂_def, hp_r, hp_D]; norm_num)
    (by rw [p.r₂_def, hp_r, hp_D]; linarith)).2.2.2.1 hbtwn
  exact ⟨fun _ _ _ h ↦ h.1.asymm h.2, hbtwn.1, hbtwn.2, hord.1, hord.2⟩

/-- Counterexample to `\label{FigDO5Dfix}`, and `\label{TabRegionCondDO5}`
(lines 1234, 1296, 2663, 2774): at `D = 0.17, r = 0.3` (the exact parameters printed in
`\label{FigDO5Dfix}`), `D < \mu_2(S_2^m)` holds YET `D > D_1^m = r_1 \mu_2(S_2^m)`, forcing
`\lambda_2^{11} = \lambda_2^{12} = ⊤`, emptying all 12 regions in Bands 3–4 (`15 ≤ k ≤ 26`) for
every `(S_2^{in}, S_1^{in})`, and causing Band 2 (`\mathcal{J}_4`) to overlap Band 5
(`\mathcal{J}_{47}`) at `opErr_FigDO5_r03` (`S_1^{in} = 1, S_2^{in} = 1000`) where
`\mathcal{E}_{00}^{02}` exists (`¬ regionBehaviorJ4`). Repaired to `D < D_1^m`
(`r = 1/3, D = 17/100` in `propDO_Dfix_tabParamVal`, `partition_regionCondDO5_tabParamVal`). -/
noncomputable def opErr_FigDO5_r03 : SerialOpParams :=
  ⟨17 / 100, 3 / 10, 1, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem erratum_propDO_Dfix_domain_and_figDO5 :
    opErr_FigDO5_r03.D < tabHaldane tabHaldanePeak ∧
      D1Max opErr_FigDO5_r03 tabHaldane tabHaldanePeak < opErr_FigDO5_r03.D ∧
      lambda21One opErr_FigDO5_r03 tabHaldane tabHaldanePeak = ⊤ ∧
      lambda22One opErr_FigDO5_r03 tabHaldane tabHaldanePeak = ⊤ ∧
      (∀ op : SerialOpParams, op.D = 17 / 100 → op.r = 3 / 10 →
        ∀ k : Fin 30, 15 ≤ k.val → k.val ≤ 26 →
          op ∉ regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k) ∧
      opErr_FigDO5_r03 ∈
        regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ⟨8, by decide⟩ ∧
      opErr_FigDO5_r03 ∈
        regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ⟨27, by decide⟩ ∧
      ¬ regionBehaviorJ4 tabStoich opErr_FigDO5_r03 tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak := by
  let p := opErr_FigDO5_r03
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hp_D : p.D = 17 / 100 := rfl
  have hp_r : p.r = 3 / 10 := rfl
  have hDlt : p.D < tabHaldane tabHaldanePeak :=
    err_gt_tabHaldane_peak (by norm_num [hp_D])
  have hD1m : D1Max p tabHaldane tabHaldanePeak < p.D := by
    rw [D1Max_def, p.r₁_def, hp_r, hp_D]; linarith [tabHaldane_peak_bounds.2]
  have h21 : lambda21One p tabHaldane tabHaldanePeak = ⊤ :=
    (lambda21One_eq_top_iff p h₂).mpr (by rw [← D1Max_def]; exact hD1m)
  have h22 : lambda22One p tabHaldane tabHaldanePeak = ⊤ :=
    (lambda22One_eq_top_iff p h₂).mpr (by rw [← D1Max_def]; exact hD1m)
  have h_empty : ∀ op : SerialOpParams, op.D = 17 / 100 → op.r = 3 / 10 →
      ∀ k : Fin 30, 15 ≤ k.val → k.val ≤ 26 →
        op ∉ regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k := by
    intro op hD op_r k hk1 hk2 hmem
    have hop_D1m : op.r₁ * tabHaldane tabHaldanePeak < op.D := by
      rw [op.r₁_def, op_r, hD]; linarith [tabHaldane_peak_bounds.2]
    have hop21 : lambda21One op tabHaldane tabHaldanePeak = ⊤ :=
      (lambda21One_eq_top_iff op h₂).mpr hop_D1m
    have hop22 : lambda22One op tabHaldane tabHaldanePeak = ⊤ :=
      (lambda22One_eq_top_iff op h₂).mpr hop_D1m
    rcases k with ⟨kv, hkv⟩
    dsimp only at hk1 hk2
    have hband : Band3 op tabHaldane tabHaldanePeak ∨ Band4 op tabHaldane tabHaldanePeak := by
      interval_cases kv <;> first
        | exact Or.inl hmem.1
        | exact Or.inr hmem.1
    rcases hband with hb3 | hb4
    · exact not_top_lt (hop21 ▸ hb3.1)
    · exact not_top_lt (hop22 ▸ hb4.1)
  have hD₂ : p.D₂ = 17 / 70 := by
    simp [p, opErr_FigDO5_r03, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have h22_2_lt : lambda22Two p tabHaldane tabHaldanePeak < (p.s2In : WithTop ℝ) := by
    rw [lambda22Two_def, hD₂]
    exact err_lambda22_lt_of_gt
      (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num [p, opErr_FigDO5_r03])
      (by norm_num [p, opErr_FigDO5_r03]) (by norm_num) (by norm_num)
  have h21_2_lt : lambda21Two p tabHaldane tabHaldanePeak < (p.s2In : WithTop ℝ) :=
    (lambda21_le_lambda22 h₂ p.D₂).trans_lt h22_2_lt
  have hs12 : (p.s1In : WithTop ℝ) < lambda1Two p tabMonod06 (6 / 10) := by
    rw [lambda1Two_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₂_pos, hD₂,
      tabMonod06_def, monodGrowth_def]; norm_num [p, opErr_FigDO5_r03]
  have hJ4 : p ∈ regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
      ⟨8, by decide⟩ := by
    change p ∈ regionCondDO5_J4 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
    exact ⟨⟨h21_2_lt, h21 ▸ WithTop.coe_lt_top _⟩, hs12⟩
  have hJ47 : p ∈ regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
      ⟨27, by decide⟩ := by
    change p ∈ regionCondDO5_J47 tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
    exact ⟨h22_2_lt, hs12⟩
  have hnJ4 : ¬ regionBehaviorJ4 tabStoich p tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    fun hj4 ↦ hj4.2.2.1 ((isReducedEq_eqE00_02_iff (sc := tabStoich) h₁ h₂).mpr h22_2_lt)
  exact ⟨hDlt, hD1m, h21, h22, h_empty, hJ4, hJ47, hnJ4⟩

end Papers.arxiv_2408_04984
