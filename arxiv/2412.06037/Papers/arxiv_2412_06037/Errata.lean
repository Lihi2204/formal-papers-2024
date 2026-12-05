module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Łukasz Cholewa, Fryderyk
   Falniowski, "The emergence of chaos in population game dynamics induced by comparisons",
   arXiv:2412.06037, https://arxiv.org/abs/2412.06037. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06037.ImitativeChaos
public import Papers.arxiv_2412_06037.TruncatedPPI

/-!
# Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2412.06037`)

Concrete $2 \times 2$ anti-coordination payoff matrices, statement-discrepancy witnesses, and
joint intended-domain non-vacuity checks across all six equilibrium regimes for Jakub Bielawski,
Łukasz Cholewa, and Fryderyk Falniowski, *The emergence of chaos in population game dynamics
induced by comparisons* (`arXiv:2412.06037`, `revchaos-rev2.tex`).

## Main declarations

- **Counterexample and regime matrices (`GameTheory`)**:
  `GameTheory.symMatrixTwo`, `GameTheory.symMatrixFour`, `GameTheory.symMatrixHalf`,
  `GameTheory.gtHalfFig4Matrix`, `GameTheory.truncStep3OverlapMatrix`,
  `GameTheory.truncStep3GapMatrix`, `GameTheory.unitOffDiagMatrix`,
  `GameTheory.regimeLtFifthMatrix`, `GameTheory.regimeQuarterMatrix`,
  `GameTheory.regimeTwoFifthsMatrix`.
- **Compiled-source discrepancy counterexamples (`GameTheory`)**:
  `GameTheory.erratum_prop4_formula_symMatrixTwo`,
  `GameTheory.erratum_prop4_formula_symMatrixFour`,
  `GameTheory.erratum_prop4_formula_symMatrixHalf`,
  `GameTheory.erratum_prop_chaos_imit_gt_half_extrema`,
  `GameTheory.erratum_trunc_step3_overlap`,
  `GameTheory.erratum_trunc_step3_gap`,
  `GameTheory.erratum_trunc_half_gamma_choice`,
  `GameTheory.erratum_imit_map_g_branch_domain`.
- **Regime non-vacuity witnesses (`GameTheory`)**:
  `GameTheory.nonvacuity_regime_lt_fifth`, `GameTheory.nonvacuity_regime_quarter`,
  `GameTheory.nonvacuity_regime_two_fifths`, `GameTheory.nonvacuity_regime_half`,
  `GameTheory.nonvacuity_regime_three_fifths`, `GameTheory.nonvacuity_regime_three_quarters`.

## Source correspondence (`revchaos-rev2.tex`, `arXiv:2412.06037`)

- `revchaos-rev2.tex:2990–2992` (proof of `\label{thm:imitation12}`):
  `GameTheory.erratum_prop4_formula_symMatrixTwo`,
  `GameTheory.erratum_prop4_formula_symMatrixFour`,
  `GameTheory.erratum_prop4_formula_symMatrixHalf`.
- `revchaos-rev2.tex:2846` (statement of `\label{prop:chaos_imit_p>}` vs. line 2922 and
  Figure 4(d)): `GameTheory.erratum_prop_chaos_imit_gt_half_extrema`.
- `revchaos-rev2.tex:2174` (`\eqref{thm3:step3:update_map}`):
  `GameTheory.erratum_trunc_step3_overlap`, `GameTheory.erratum_trunc_step3_gap`.
- `revchaos-rev2.tex:2100` (`\label{thm:truncatedPPIchaos}` at $p = 1/2$):
  `GameTheory.erratum_trunc_half_gamma_choice`.
- `revchaos-rev2.tex:2648` (`\eqref{eq:map_g_form}` in `\label{prop:f_imit_chaotic}`):
  `GameTheory.erratum_imit_map_g_branch_domain`.
- Sections 4–6 and Appendices B–D (all six equilibrium regimes $p \in (0, 1)$):
  `GameTheory.nonvacuity_regime_lt_fifth` through `GameTheory.nonvacuity_regime_three_quarters`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2412_06037

namespace GameTheory

section ConcreteMatrices

/-- Symmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$ and $b = c = 2$ ($p = 1/2$).
-/
def symMatrixTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then 2 else 0)

/-- Entrywise evaluation of `GameTheory.symMatrixTwo`. -/
@[simp, grind =]
theorem symMatrixTwo_apply (i j : Fin 2) :
    symMatrixTwo i j = if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then 2 else 0) :=
  rfl

/-- Symmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$ and $b = c = 4$ ($p = 1/2$).
-/
def symMatrixFour : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 4) else (if j = 0 then 4 else 0)

/-- Entrywise evaluation of `GameTheory.symMatrixFour`. -/
@[simp, grind =]
theorem symMatrixFour_apply (i j : Fin 2) :
    symMatrixFour i j = if i = 0 then (if j = 0 then 0 else 4) else (if j = 0 then 4 else 0) :=
  rfl

/-- Symmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$ and $b = c = 1/2$
($p = 1/2$). -/
noncomputable def symMatrixHalf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1 / 2) else (if j = 0 then 1 / 2 else 0)

/-- Entrywise evaluation of `GameTheory.symMatrixHalf`. -/
@[simp, grind =]
theorem symMatrixHalf_apply (i j : Fin 2) :
    symMatrixHalf i j =
      if i = 0 then (if j = 0 then 0 else 1 / 2) else (if j = 0 then 1 / 2 else 0) := rfl

/-- Asymmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$, $b = 3$, $c = 2$
($\widetilde{p} = 3/5$). -/
def gtHalfFig4Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 3) else (if j = 0 then 2 else 0)

/-- Entrywise evaluation of `GameTheory.gtHalfFig4Matrix`. -/
@[simp, grind =]
theorem gtHalfFig4Matrix_apply (i j : Fin 2) :
    gtHalfFig4Matrix i j =
      if i = 0 then (if j = 0 then 0 else 3) else (if j = 0 then 2 else 0) := rfl

/-- Asymmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$, $b = 3$, $c = 1$
($\widetilde{p} = 3/4$). -/
def truncStep3OverlapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 3) else (if j = 0 then 1 else 0)

/-- Entrywise evaluation of `GameTheory.truncStep3OverlapMatrix`. -/
@[simp, grind =]
theorem truncStep3OverlapMatrix_apply (i j : Fin 2) :
    truncStep3OverlapMatrix i j =
      if i = 0 then (if j = 0 then 0 else 3) else (if j = 0 then 1 else 0) := rfl

/-- Asymmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$, $b = 11$, $c = 9$
($\widetilde{p} = 11/20$). -/
def truncStep3GapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 11) else (if j = 0 then 9 else 0)

/-- Entrywise evaluation of `GameTheory.truncStep3GapMatrix`. -/
@[simp, grind =]
theorem truncStep3GapMatrix_apply (i j : Fin 2) :
    truncStep3GapMatrix i j =
      if i = 0 then (if j = 0 then 0 else 11) else (if j = 0 then 9 else 0) := rfl

/-- Asymmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$, $b = 1$, $c = 2$
($p = 1/3$). -/
def unitOffDiagMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else 0)

/-- Entrywise evaluation of `GameTheory.unitOffDiagMatrix`. -/
@[simp, grind =]
theorem unitOffDiagMatrix_apply (i j : Fin 2) :
    unitOffDiagMatrix i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else 0) := rfl

/-- Asymmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$, $b = 1$, $c = 5$
($p = 1/6 \in (0, 1/5)$). -/
def regimeLtFifthMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 5 else 0)

/-- Entrywise evaluation of `GameTheory.regimeLtFifthMatrix`. -/
@[simp, grind =]
theorem regimeLtFifthMatrix_apply (i j : Fin 2) :
    regimeLtFifthMatrix i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 5 else 0) := rfl

/-- Asymmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$, $b = 1$, $c = 3$
($p = 1/4 \in [1/5, 1/3]$). -/
def regimeQuarterMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 3 else 0)

/-- Entrywise evaluation of `GameTheory.regimeQuarterMatrix`. -/
@[simp, grind =]
theorem regimeQuarterMatrix_apply (i j : Fin 2) :
    regimeQuarterMatrix i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 3 else 0) := rfl

/-- Asymmetric $2 \times 2$ anti-coordination matrix with $a = d = 0$, $b = 2$, $c = 3$
($p = 2/5 \in (1/3, 1/2)$). -/
def regimeTwoFifthsMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then 3 else 0)

/-- Entrywise evaluation of `GameTheory.regimeTwoFifthsMatrix`. -/
@[simp, grind =]
theorem regimeTwoFifthsMatrix_apply (i j : Fin 2) :
    regimeTwoFifthsMatrix i j =
      if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then 3 else 0) := rfl

end ConcreteMatrices

section Helpers

private lemma isAntiCoordMatrix_of_offDiag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = 0) (h01 : 0 < M 0 1) (h10 : 0 < M 1 0) (h11 : M 1 1 = 0) :
    IsAntiCoordMatrix M :=
  isAntiCoordMatrix_iff.mpr ⟨by rw [h00]; exact h10, by rw [h11]; exact h01⟩

private lemma antiCoordEqProb_of_offDiag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) :
    antiCoordEqProb M = M 0 1 / (M 1 0 + M 0 1) := by
  rw [antiCoordEqProb_def, h00, h11]; ring_nf

private lemma ppiRate_sym_zero_one {M : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ}
    (h00 : M 0 0 = 0) (h01 : M 0 1 = b) (h10 : M 1 0 = b) (h11 : M 1 1 = 0) (x : ℝ) :
    ppiRate M 0 1 x = max (b * (2 * x - 1)) 0 := by
  rw [ppiRate_apply, coordPayoff_one, coordPayoff_zero, h00, h01, h10, h11]
  ring_nf

private lemma ppiRate_sym_one_zero {M : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ}
    (h00 : M 0 0 = 0) (h01 : M 0 1 = b) (h10 : M 1 0 = b) (h11 : M 1 1 = 0) (x : ℝ) :
    ppiRate M 1 0 x = max (b * (1 - 2 * x)) 0 := by
  rw [ppiRate_apply, coordPayoff_zero, coordPayoff_one, h00, h01, h10, h11]
  ring_nf

private lemma sym_ppi_standing {M : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ} (hb : 0 < b)
    (h00 : M 0 0 = 0) (h01 : M 0 1 = b) (h10 : M 1 0 = b) (h11 : M 1 1 = 0) :
    IsAntiCoordMatrix M ∧ antiCoordEqProb M = 1 / 2 ∧
      M 1 1 - M 0 1 = M 0 0 - M 1 0 ∧ IsImitativeProtocol M (ppiRate M) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ppiRate M 0 1 x + ppiRate M 0 1 (1 - x) =
          ppiRate M 1 0 x + ppiRate M 1 0 (1 - x)) := by
  have hM := isAntiCoordMatrix_of_offDiag h00 (h01 ▸ hb) (h10 ▸ hb) h11
  have hp : antiCoordEqProb M = 1 / 2 := by
    rw [antiCoordEqProb_of_offDiag h00 h11, h01, h10]
    field_simp [hb.ne']; ring
  have heq : M 1 1 - M 0 1 = M 0 0 - M 1 0 := by rw [h00, h01, h10, h11]
  have hsym : ∀ x ∈ Icc (0 : ℝ) 1,
      ppiRate M 0 1 x + ppiRate M 0 1 (1 - x) = ppiRate M 1 0 x + ppiRate M 1 0 (1 - x) := by
    intro x _
    rw [ppiRate_sym_zero_one h00 h01 h10 h11 x, ppiRate_sym_zero_one h00 h01 h10 h11 (1 - x),
      ppiRate_sym_one_zero h00 h01 h10 h11 x, ppiRate_sym_one_zero h00 h01 h10 h11 (1 - x),
      show b * (2 * (1 - x) - 1) = b * (1 - 2 * x) by ring,
      show b * (1 - 2 * (1 - x)) = b * (2 * x - 1) by ring]
    ring
  exact ⟨hM, hp, heq, isImitativeProtocol_ppiRate M, hsym⟩

private lemma ppiRate_sym_diff_on_half {M : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ}
    (h00 : M 0 0 = 0) (h01 : M 0 1 = b) (h10 : M 1 0 = b) (h11 : M 1 1 = 0)
    (hb : 0 ≤ b) {x : ℝ} (hx : x ≤ 1 / 2) :
    ppiRate M 1 0 x - ppiRate M 0 1 x = b * (1 - 2 * x) := by
  rw [ppiRate_sym_one_zero h00 h01 h10 h11 x, ppiRate_sym_zero_one h00 h01 h10 h11 x,
    max_eq_left (mul_nonneg hb (by linarith)),
    max_eq_right (mul_nonpos_of_nonneg_of_nonpos hb (by linarith)), sub_zero]

private lemma sym_ppi_max_one_at_quarter {M : Matrix (Fin 2) (Fin 2) ℝ} {b δ : ℝ}
    (h00 : M 0 0 = 0) (h01 : M 0 1 = b) (h10 : M 1 0 = b) (h11 : M 1 1 = 0)
    (hb : 0 ≤ b) (hδb : δ * b = 8) :
    imitUpdateMap (ppiRate M) δ (1 / 4) = 1 ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), imitUpdateMap (ppiRate M) δ x ≤ 1 := by
  have hval : ∀ x : ℝ, x ≤ 1 / 2 →
      imitUpdateMap (ppiRate M) δ x = 1 - (1 - x) * (4 * x - 1) ^ 2 := fun x hx ↦ by
    rw [imitUpdateMap_def, ppiRate_sym_diff_on_half h00 h01 h10 h11 hb hx]
    calc x * (1 + δ * (1 - x) * (b * (1 - 2 * x)))
        = x * (1 + (δ * b) * (1 - x) * (1 - 2 * x)) := by ring
      _ = x * (1 + 8 * (1 - x) * (1 - 2 * x)) := by rw [hδb]
      _ = 1 - (1 - x) * (4 * x - 1) ^ 2 := by ring
  refine ⟨by rw [hval (1 / 4) (by norm_num)]; norm_num, fun x hx ↦ ?_⟩
  rw [hval x hx.2]
  linarith [mul_nonneg (by linarith [hx.2] : 0 ≤ 1 - x) (sq_nonneg (4 * x - 1))]

private lemma not_isLocalMin_of_strictMonoOn_left {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : StrictMonoOn f (Icc a b)) : ¬ IsLocalMin f b := by
  intro hmin
  obtain ⟨s, hs_sub, hs_open, hbs⟩ := mem_nhds_iff.mp hmin
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hs_open b hbs
  let x := b - min (b - a) r / 2
  have hx_lt : x < b := by dsimp only [x]; linarith [lt_min (sub_pos.mpr hab) hr_pos]
  have hx_mem_Icc : x ∈ Icc a b := by
    dsimp only [x]
    exact ⟨by linarith [min_le_left (b - a) r, sub_pos.mpr hab, hr_pos], hx_lt.le⟩
  have hx_ball : x ∈ Metric.ball b r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
    dsimp only [x]; linarith [min_le_right (b - a) r, sub_pos.mpr hab, hr_pos]
  exact (hf hx_mem_Icc ⟨hab.le, le_rfl⟩ hx_lt).not_ge (hs_sub (hr_ball hx_ball))

private lemma not_isLocalMax_of_strictAntiOn_left {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : StrictAntiOn f (Icc a b)) : ¬ IsLocalMax f b := fun hmax ↦
  not_isLocalMin_of_strictMonoOn_left hab (fun _ hx _ hy hxy ↦ neg_lt_neg (hf hx hy hxy)) hmax.neg

end Helpers

/-! ### Part 1: Counterexamples to Compiled-Source Discrepancies -/

section ErrataCounterexamples

/-- Symmetric anti-coordination matrix `symMatrixTwo` ($a = d = 0$, $b = c = 2$, $p = 1/2$)
with PPI rates satisfies the symmetric imitative standing hypotheses and attains global maximum
$1$ on $[0, 1/2]$ at $z_l = 1/4$ when $\delta = 4$, where $1 - h(1/4) = 0$ vanishes whereas
$1 / (z_l h(z_l)) = 4$. -/
theorem erratum_prop4_formula_symMatrixTwo :
    IsAntiCoordMatrix symMatrixTwo ∧
    antiCoordEqProb symMatrixTwo = 1 / 2 ∧
    symMatrixTwo 1 1 - symMatrixTwo 0 1 = symMatrixTwo 0 0 - symMatrixTwo 1 0 ∧
    IsImitativeProtocol symMatrixTwo (ppiRate symMatrixTwo) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      ppiRate symMatrixTwo 0 1 x + ppiRate symMatrixTwo 0 1 (1 - x) =
        ppiRate symMatrixTwo 1 0 x + ppiRate symMatrixTwo 1 0 (1 - x)) ∧
    imitUpdateMap (ppiRate symMatrixTwo) 4 (1 / 4) = 1 ∧
    (∀ x ∈ Icc (0 : ℝ) (1 / 2), imitUpdateMap (ppiRate symMatrixTwo) 4 x ≤ 1) ∧
    1 - (ppiRate symMatrixTwo 1 0 (1 / 4) - ppiRate symMatrixTwo 0 1 (1 / 4)) = 0 ∧
    1 / ((1 / 4 : ℝ) * (ppiRate symMatrixTwo 1 0 (1 / 4) - ppiRate symMatrixTwo 0 1 (1 / 4))) =
      4 := by
  obtain ⟨hM, hp, heq, hprot, hsym⟩ := sym_ppi_standing (M := symMatrixTwo) (b := 2) (by norm_num)
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmax_at, hmax_le⟩ := sym_ppi_max_one_at_quarter (M := symMatrixTwo) (b := 2) (δ := 4)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
  have hh : ppiRate symMatrixTwo 1 0 (1 / 4) - ppiRate symMatrixTwo 0 1 (1 / 4) = 1 := by
    rw [ppiRate_sym_diff_on_half (b := 2) (by simp) (by simp) (by simp) (by simp)
      (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hM, hp, heq, hprot, hsym, hmax_at, hmax_le, by rw [hh]; norm_num, by rw [hh]; norm_num⟩

/-- Symmetric anti-coordination matrix `symMatrixFour` ($a = d = 0$, $b = c = 4$, $p = 1/2$)
with PPI rates satisfies the symmetric imitative standing hypotheses and attains global maximum
$1$ on $[0, 1/2]$ at $z_l = 1/4$ when $\delta = 2$, where $1 / (z_l (1 - h(z_l))) = -4 < 0$ is
negative whereas $1 / (z_l h(z_l)) = 2$. -/
theorem erratum_prop4_formula_symMatrixFour :
    IsAntiCoordMatrix symMatrixFour ∧
    antiCoordEqProb symMatrixFour = 1 / 2 ∧
    symMatrixFour 1 1 - symMatrixFour 0 1 = symMatrixFour 0 0 - symMatrixFour 1 0 ∧
    IsImitativeProtocol symMatrixFour (ppiRate symMatrixFour) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      ppiRate symMatrixFour 0 1 x + ppiRate symMatrixFour 0 1 (1 - x) =
        ppiRate symMatrixFour 1 0 x + ppiRate symMatrixFour 1 0 (1 - x)) ∧
    imitUpdateMap (ppiRate symMatrixFour) 2 (1 / 4) = 1 ∧
    (∀ x ∈ Icc (0 : ℝ) (1 / 2), imitUpdateMap (ppiRate symMatrixFour) 2 x ≤ 1) ∧
    1 / ((1 / 4 : ℝ) *
      (1 - (ppiRate symMatrixFour 1 0 (1 / 4) - ppiRate symMatrixFour 0 1 (1 / 4)))) = -4 ∧
    1 / ((1 / 4 : ℝ) *
      (1 - (ppiRate symMatrixFour 1 0 (1 / 4) - ppiRate symMatrixFour 0 1 (1 / 4)))) < 0 ∧
    1 / ((1 / 4 : ℝ) *
      (ppiRate symMatrixFour 1 0 (1 / 4) - ppiRate symMatrixFour 0 1 (1 / 4))) = 2 := by
  obtain ⟨hM, hp, heq, hprot, hsym⟩ := sym_ppi_standing (M := symMatrixFour) (b := 4)
    (by norm_num) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmax_at, hmax_le⟩ := sym_ppi_max_one_at_quarter (M := symMatrixFour) (b := 4) (δ := 2)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
  have hh : ppiRate symMatrixFour 1 0 (1 / 4) - ppiRate symMatrixFour 0 1 (1 / 4) = 2 := by
    rw [ppiRate_sym_diff_on_half (b := 4) (by simp) (by simp) (by simp) (by simp)
      (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hM, hp, heq, hprot, hsym, hmax_at, hmax_le, by rw [hh]; norm_num,
    by rw [hh]; norm_num, by rw [hh]; norm_num⟩

/-- Symmetric anti-coordination matrix `symMatrixHalf` ($a = d = 0$, $b = c = 1/2$, $p = 1/2$)
with PPI rates satisfies the symmetric imitative standing hypotheses, yet substituting
$\delta = 1 / (z (1 - h(z)))$ gives $F_\delta(z) < 1$ (and hence $F_\delta(z) \ne 1$) for every
$z \in [0, 1/2]$. -/
theorem erratum_prop4_formula_symMatrixHalf :
    IsAntiCoordMatrix symMatrixHalf ∧
    antiCoordEqProb symMatrixHalf = 1 / 2 ∧
    symMatrixHalf 1 1 - symMatrixHalf 0 1 = symMatrixHalf 0 0 - symMatrixHalf 1 0 ∧
    IsImitativeProtocol symMatrixHalf (ppiRate symMatrixHalf) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      ppiRate symMatrixHalf 0 1 x + ppiRate symMatrixHalf 0 1 (1 - x) =
        ppiRate symMatrixHalf 1 0 x + ppiRate symMatrixHalf 1 0 (1 - x)) ∧
    ∀ z ∈ Icc (0 : ℝ) (1 / 2),
      let δ_err := 1 / (z * (1 - (ppiRate symMatrixHalf 1 0 z - ppiRate symMatrixHalf 0 1 z)))
      imitUpdateMap (ppiRate symMatrixHalf) δ_err z < 1 ∧
        imitUpdateMap (ppiRate symMatrixHalf) δ_err z ≠ 1 := by
  obtain ⟨hM, hp, heq, hprot, hsym⟩ := sym_ppi_standing (M := symMatrixHalf) (b := 1 / 2)
    (by norm_num) (by simp) (by simp) (by simp) (by simp)
  refine ⟨hM, hp, heq, hprot, hsym, fun z hz ↦ ?_⟩
  have hh : ppiRate symMatrixHalf 1 0 z - ppiRate symMatrixHalf 0 1 z = 1 / 2 - z := by
    rw [ppiRate_sym_diff_on_half (b := 1 / 2) (by simp) (by simp) (by simp) (by simp)
      (by norm_num) hz.2]
    ring
  dsimp only; rw [imitUpdateMap_def, hh]
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · norm_num
  · have hden : 1 - (1 / 2 - z) = 1 / 2 + z := by ring
    have hpos_den : 0 < 1 / 2 + z := by linarith
    have hid : 1 - z * (1 + 1 / (z * (1 / 2 + z)) * (1 - z) * (1 / 2 - z)) =
        (1 - z) * (2 * z) / (1 / 2 + z) := by
      field_simp [hz_pos.ne', hpos_den.ne']; ring
    have hlt : z * (1 + 1 / (z * (1 - (1 / 2 - z))) * (1 - z) * (1 / 2 - z)) < 1 := by
      rw [hden]
      have hgap : 0 < (1 - z) * (2 * z) / (1 / 2 + z) :=
        div_pos (mul_pos (by linarith [hz.2]) (by linarith)) hpos_den
      linarith [hid]
    exact ⟨hlt, hlt.ne⟩

/-- On `gtHalfFig4Matrix` ($a = d = 0$, $b = 3$, $c = 2$), the interior Nash equilibrium is
$\widetilde{p} = 3/5 > 1/2$, with dual critical points $\widetilde{c}_l = 13/25$ and
$\widetilde{c}_r = 4/5$; the dual chaotic imitative update map `imitDualChaoticRate (3 / 5)` at
$\delta = 1$ attains a local maximum (not a local minimum) at $13/25$ and a local minimum (not a
local maximum) at $4/5$. -/
theorem erratum_prop_chaos_imit_gt_half_extrema :
    IsAntiCoordMatrix gtHalfFig4Matrix ∧
    antiCoordEqProb gtHalfFig4Matrix = 3 / 5 ∧
    (1 / 2 : ℝ) < antiCoordEqProb gtHalfFig4Matrix ∧
    (1 - ((1 - (3 / 5 : ℝ)) + (1 - (3 / 5 : ℝ)) ^ 2 / 2) = 13 / 25) ∧
    (1 - (1 - (3 / 5 : ℝ)) / 2 = 4 / 5) ∧
    ¬ IsLocalMin (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (13 / 25) ∧
    ¬ IsLocalMax (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (4 / 5) ∧
    IsLocalMax (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (13 / 25) ∧
    IsLocalMin (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (4 / 5) := by
  have hM := isAntiCoordMatrix_of_offDiag (M := gtHalfFig4Matrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb gtHalfFig4Matrix = 3 / 5 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hgt : (1 / 2 : ℝ) < antiCoordEqProb gtHalfFig4Matrix := by rw [hp]; norm_num
  have hprop := prop_imitative_chaos_gt_half hM hgt
  rw [hp] at hprop
  obtain ⟨_, _, _, _, _, _, hmono1, hanti2, _, hlmax, hlmin, _⟩ := hprop
  norm_num at hmono1 hanti2 hlmax hlmin
  exact ⟨hM, hp, hgt, by norm_num, by norm_num,
    not_isLocalMin_of_strictMonoOn_left (by norm_num) hmono1,
    not_isLocalMax_of_strictAntiOn_left (by norm_num) hanti2, hlmax, hlmin⟩

/-- On `truncStep3OverlapMatrix` ($a = d = 0$, $b = 3$, $c = 1$), $\widetilde{p} = 3/4 > 1/2$,
$p = 1/4$, $\gamma = 9/32$, and $\widetilde{\gamma} = 23/32$; the intervals
$[0, \widetilde{\gamma}]$ and $(\gamma, 1]$ overlap at $x = 1/2$, where the two branch formulas
assign strictly distinct values for any $\eta, \xi, \delta > 0$, whereas `truncatedPpiDualMap`
coincides with `imitUpdateMap (truncatedPpiRate ...)` everywhere. -/
theorem erratum_trunc_step3_overlap :
    IsAntiCoordMatrix truncStep3OverlapMatrix ∧
    antiCoordEqProb truncStep3OverlapMatrix = 3 / 4 ∧
    (1 / 2 : ℝ) < antiCoordEqProb truncStep3OverlapMatrix ∧
    (let p := 1 - antiCoordEqProb truncStep3OverlapMatrix
     let γ := p + p ^ 2 / 2
     let γ_tilde := 1 - γ
     γ = 9 / 32 ∧ γ_tilde = 23 / 32 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) γ_tilde ∩ Ioc γ 1) ∧
    (∀ {η ξ δ : ℝ}, 0 < η → 0 < ξ → 0 < δ →
      let p_tilde := antiCoordEqProb truncStep3OverlapMatrix
      let γ_tilde := p_tilde - (1 - p_tilde) ^ 2 / 2
      let bd := truncStep3OverlapMatrix 0 1 - truncStep3OverlapMatrix 1 1
      (1 / 2 : ℝ) * (1 + δ * η * (bd / p_tilde) * (1 - 1 / 2) * (p_tilde - γ_tilde)) ≠
        perturbedPpiDualMap truncStep3OverlapMatrix η ξ δ (1 / 2)) ∧
    ∀ η ξ δ x : ℝ,
      truncatedPpiDualMap truncStep3OverlapMatrix η ξ (23 / 32) δ x =
        imitUpdateMap (truncatedPpiRate truncStep3OverlapMatrix ξ η (23 / 32)) δ x := by
  have hM := isAntiCoordMatrix_of_offDiag (M := truncStep3OverlapMatrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb truncStep3OverlapMatrix = 3 / 4 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hgt : (1 / 2 : ℝ) < antiCoordEqProb truncStep3OverlapMatrix := by rw [hp]; norm_num
  refine ⟨hM, hp, hgt, ?_, ?_, fun η ξ δ x ↦
      truncatedPpiDualMap_eq_imitUpdateMap hM (by rw [hp]; norm_num) η ξ δ x⟩
  · rw [hp]
    refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · intro η ξ δ hη _ hδ
    rw [perturbedPpiDualMap_def]; dsimp only
    rw [hp]; simp only [truncStep3OverlapMatrix_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
    split_ifs with hlt
    · intro heq
      have hpos : 0 < δ * η := mul_pos hδ hη
      linarith
    · exfalso; linarith

/-- On `truncStep3GapMatrix` ($a = d = 0$, $b = 11$, $c = 9$), $\widetilde{p} = 11/20 > 1/2$,
$p = 9/20$, $\gamma = 441/800$, and $\widetilde{\gamma} = 359/800$; the point $1/2 \in [0, 1]$ lies
outside $[0, \widetilde{\gamma}] \cup (\gamma, 1]$, whereas $[0, \widetilde{\gamma}]$ and
$(\widetilde{\gamma}, 1]$ partition $[0, 1]$ and `truncatedPpiDualMap` agrees with
`imitUpdateMap (truncatedPpiRate ...)` on all of $\mathbb{R}$. -/
theorem erratum_trunc_step3_gap :
    IsAntiCoordMatrix truncStep3GapMatrix ∧
    antiCoordEqProb truncStep3GapMatrix = 11 / 20 ∧
    (1 / 2 : ℝ) < antiCoordEqProb truncStep3GapMatrix ∧
    (let p := 1 - antiCoordEqProb truncStep3GapMatrix
     let γ := p + p ^ 2 / 2
     let γ_tilde := 1 - γ
     γ = 441 / 800 ∧ γ_tilde = 359 / 800 ∧
       (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∉ Icc (0 : ℝ) γ_tilde ∪ Ioc γ 1) ∧
    (Icc (0 : ℝ) (359 / 800) ∪ Ioc (359 / 800) 1 = Icc (0 : ℝ) 1 ∧
      Disjoint (Icc (0 : ℝ) (359 / 800)) (Ioc (359 / 800) 1)) ∧
    ∀ η ξ δ x : ℝ,
      truncatedPpiDualMap truncStep3GapMatrix η ξ (359 / 800) δ x =
        imitUpdateMap (truncatedPpiRate truncStep3GapMatrix ξ η (359 / 800)) δ x := by
  have hM := isAntiCoordMatrix_of_offDiag (M := truncStep3GapMatrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb truncStep3GapMatrix = 11 / 20 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hgt : (1 / 2 : ℝ) < antiCoordEqProb truncStep3GapMatrix := by rw [hp]; norm_num
  refine ⟨hM, hp, hgt, ?_, ?_, fun η ξ δ x ↦
      truncatedPpiDualMap_eq_imitUpdateMap hM (by rw [hp]; norm_num) η ξ δ x⟩
  · rw [hp]; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    rintro (⟨_, hle⟩ | ⟨hlt, _⟩)
    · norm_num at hle
    · norm_num at hlt
  · refine ⟨Subset.antisymm (union_subset (Icc_subset_Icc_right (by norm_num))
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))) fun x hx ↦ ?_,
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.not_ge hx₁.2⟩
    rcases le_or_gt x (359 / 800) with hle | hlt
    exacts [Or.inl ⟨hx.1, hle⟩, Or.inr ⟨hlt, hx.2⟩]

/-- At $p = 1/2$, neither $\gamma = 0$ nor $\gamma = 1$ lies in $(0, 1) \setminus \{1/2\}$, whereas
on `symMatrixTwo` ($p = 1/2$) the interior truncation level $\gamma = 7/8 \in (0, 1) \setminus
\{1/2\}$ satisfies every chaotic and repelling-equilibrium conclusion for truncated PPI across all
$\delta \in (31/32, 1]$. -/
theorem erratum_trunc_half_gamma_choice :
    (0 : ℝ) ∉ Ioo (0 : ℝ) 1 \ {1 / 2} ∧
    (1 : ℝ) ∉ Ioo (0 : ℝ) 1 \ {1 / 2} ∧
    IsAntiCoordMatrix symMatrixTwo ∧
    antiCoordEqProb symMatrixTwo = 1 / 2 ∧
    (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 \ {antiCoordEqProb symMatrixTwo} ∧
    (let γ : ℝ := 7 / 8
     let η := 8 / (symMatrixTwo 0 1 - symMatrixTwo 1 1)
     let ξ := 8 / (symMatrixTwo 0 1 - symMatrixTwo 1 1)
     IsImitativeProtocol symMatrixTwo (truncatedPpiRate symMatrixTwo η ξ γ) ∧
     ∀ δ ∈ Ioc (31 / 32 : ℝ) 1,
       MapsTo (imitUpdateMap (truncatedPpiRate symMatrixTwo η ξ γ) δ) (Icc 0 1) (Icc 0 1) ∧
       ContinuousOn (imitUpdateMap (truncatedPpiRate symMatrixTwo η ξ γ) δ) (Icc 0 1) ∧
       (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
         Function.minimalPeriod (imitUpdateMap (truncatedPpiRate symMatrixTwo η ξ γ) δ) z = n) ∧
       _root_.Dynamics.IsLiYorkeChaoticOn
         (imitUpdateMap (truncatedPpiRate symMatrixTwo η ξ γ) δ) (Icc 0 1) ∧
       ((Real.log 2 / 3 : ℝ) : EReal) ≤
         _root_.Dynamics.coverEntropy
           (imitUpdateMap (truncatedPpiRate symMatrixTwo η ξ γ) δ) (Icc 0 1) ∧
       Dynamics.IsRepellingFixedPtOn
         (imitUpdateMap (truncatedPpiRate symMatrixTwo η ξ γ) δ) (Icc 0 1) (1 / 2)) := by
  have hM := isAntiCoordMatrix_of_offDiag (M := symMatrixTwo)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb symMatrixTwo = 1 / 2 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have h0 : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 \ {1 / 2} := fun h ↦ lt_irrefl 0 h.1.1
  have h1 : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 \ {1 / 2} := fun h ↦ lt_irrefl 1 h.1.2
  have h78 : (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 \ {antiCoordEqProb symMatrixTwo} := by
    rw [hp]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  exact ⟨h0, h1, hM, hp, h78, prop_truncatedPPI_chaos_eq_half hM hp⟩

/-- On `unitOffDiagMatrix` ($a = d = 0$, $b = 1$, $c = 2$), the payoff entry is $b = 1$ and the
Nash equilibrium is $p = 1/3 \in (0, 1/2)$; the interval $[b + p^2 / 2, 1] = [19/18, 1]$ is empty,
while $[p + p^2 / 2, 1] = [7/18, 1]$ is nonempty and gives the third affine branch of
`imitUpdateMap (imitChaoticRate (1 / 3)) 1`. -/
theorem erratum_imit_map_g_branch_domain :
    IsAntiCoordMatrix unitOffDiagMatrix ∧
    unitOffDiagMatrix 0 1 = 1 ∧
    antiCoordEqProb unitOffDiagMatrix = 1 / 3 ∧
    antiCoordEqProb unitOffDiagMatrix ∈ Ioo (0 : ℝ) (1 / 2) ∧
    Icc (unitOffDiagMatrix 0 1 + (1 / 3 : ℝ) ^ 2 / 2) 1 = ∅ ∧
    (1 / 3 + (1 / 3 : ℝ) ^ 2 / 2) ∈ Icc (1 / 3 + (1 / 3 : ℝ) ^ 2 / 2) 1 ∧
    ∀ x ∈ Icc (1 / 3 + (1 / 3 : ℝ) ^ 2 / 2) 1,
      imitUpdateMap (imitChaoticRate (1 / 3)) 1 x =
        (2 * (1 - (1 / 3 : ℝ) ^ 2) / ((1 / 3 : ℝ) ^ 2 + 2 * (1 / 3 : ℝ) - 2)) * (1 - x) + 1 := by
  have hM := isAntiCoordMatrix_of_offDiag (M := unitOffDiagMatrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb unitOffDiagMatrix = 1 / 3 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hp_mem : antiCoordEqProb unitOffDiagMatrix ∈ Ioo (0 : ℝ) (1 / 2) := by
    rw [hp]; constructor <;> norm_num
  have hprop := prop_imitative_chaos_lt_half hM (by rw [hp]; norm_num)
  rw [hp] at hprop
  have hemp : Icc (unitOffDiagMatrix 0 1 + (1 / 3 : ℝ) ^ 2 / 2) 1 = ∅ := by
    simp only [unitOffDiagMatrix_apply, ↓reduceIte]
    exact Icc_eq_empty (by norm_num)
  exact ⟨hM, by simp, hp, hp_mem, hemp, ⟨le_rfl, by norm_num⟩, hprop.2.2.2.2.2.1⟩

end ErrataCounterexamples

/-! ### Part 2: Joint Intended-Domain Non-Vacuity Witnesses Across All Six Parameter Regimes -/

section RegimeNonVacuity

private lemma headline_innov_imit_pert_trunc_witness {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {p : ℝ} (hp : antiCoordEqProb M = p) :
    (∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
      ∃ hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        IsInnovativeProtocol M ρ ∧ ContinuousOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, updateMap ρ δ x = x ↔ x = p) ∧
        Dynamics.IsRepellingFixedPtOn (updateMap ρ δ) (Icc (0 : ℝ) 1) p ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (updateMap ρ δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n)) ∧
    (∃ r : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0, IsImitativeProtocol M r ∧
      ∃ hmaps : MapsTo (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, imitUpdateMap r δ x = x ↔ x = 0 ∨ x = p ∨ x = 1) ∧
        Dynamics.IsRepellingFixedPtOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) p ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (imitUpdateMap r δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap (imitativeSwitchRate r) δ
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) ∧
    (∃ η > 0, ∃ ξ > 0, IsImitativeProtocol M (perturbedPpiRate M η ξ) ∧
      ∃ hmaps : MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) 1) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap (perturbedPpiRate M η ξ) 1) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap (perturbedPpiRate M η ξ) 1) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn
          (imitUpdateMap (perturbedPpiRate M η ξ) 1) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap (perturbedPpiRate M η ξ) 1) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap
            (imitativeSwitchRate (perturbedPpiRate M η ξ)) 1
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) ∧
    (∃ η > 0, ∃ ξ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, γ ≠ p ∧
      IsImitativeProtocol M (truncatedPpiRate M η ξ γ) ∧
      ∃ hmaps : MapsTo (imitUpdateMap (truncatedPpiRate M η ξ γ) 1) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap (truncatedPpiRate M η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap (truncatedPpiRate M η ξ γ) 1) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn
          (imitUpdateMap (truncatedPpiRate M η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy
            (imitUpdateMap (truncatedPpiRate M η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        Dynamics.IsRepellingFixedPtOn
          (imitUpdateMap (truncatedPpiRate M η ξ γ) 1) (Icc (0 : ℝ) 1) p ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap
            (imitativeSwitchRate (truncatedPpiRate M η ξ γ)) 1
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) := by
  obtain ⟨ρ, δ, hδ, hmaps₁, hρ, hcont₁, hfix₁, hrep₁, hper₁, hly₁, hent₁, _, hsper₁⟩ :=
    theorem_anticoord_chaos_innovative hM
  obtain ⟨r, δ', hδ', hr, hmaps₂, hcont₂, hfix₂, hrep₂, hper₂, hly₂, hent₂, _, hsper₂⟩ :=
    theorem_anticoord_chaos_imitative hM
  obtain ⟨η₁, hη₁, ξ₁, hξ₁, δ₁, hδ₁, hpert⟩ := theorem_perturbedPPIchaos hM
  obtain ⟨hpert_prot, hmaps₃, hcont₃, hper₃, hly₃, hent₃, hsper₃⟩ := hpert 1 ⟨hδ₁.2, le_rfl⟩
  obtain ⟨η₂, hη₂, ξ₂, hξ₂, γ, hγ_mem, hγ_ne, δ₂, hδ₂, htrunc⟩ := theorem_truncatedPPIchaos hM
  obtain ⟨htrunc_prot, hmaps₄, hcont₄, hper₄, hly₄, hent₄, hrep₄, hsper₄⟩ :=
    htrunc 1 ⟨hδ₂.2, le_rfl⟩
  rw [hp] at hfix₁ hrep₁ hfix₂ hrep₂ hγ_ne hrep₄
  exact ⟨⟨ρ, δ, hδ, hmaps₁, hρ, hcont₁, hfix₁, hrep₁, hper₁, hly₁, hent₁, hsper₁⟩,
    ⟨r, δ', hδ', hr, hmaps₂, hcont₂, hfix₂, hrep₂, hper₂, hly₂, hent₂, hsper₂⟩,
    ⟨η₁, hη₁, ξ₁, hξ₁, hpert_prot, hmaps₃, hcont₃, hper₃, hly₃, hent₃, hsper₃⟩,
    ⟨η₂, hη₂, ξ₂, hξ₂, γ, hγ_mem, hγ_ne, htrunc_prot, hmaps₄, hcont₄, hper₄, hly₄, hent₄, hrep₄,
      hsper₄⟩⟩

/-- **Non-vacuity witness for $p \in (0, 1/5)$**: on `regimeLtFifthMatrix` ($a = d = 0$, $b = 1$,
$c = 5$, $p = 1/6$), the maximal perturbed PPI map exhibits its trimodal interior local maximum at
$x_p = 7/36$, and the general innovative, imitative, perturbed PPI, and truncated PPI chaos theorems
are jointly inhabited. -/
theorem nonvacuity_regime_lt_fifth :
    IsAntiCoordMatrix regimeLtFifthMatrix ∧
    antiCoordEqProb regimeLtFifthMatrix = 1 / 6 ∧
    antiCoordEqProb regimeLtFifthMatrix ∈ Ioo (0 : ℝ) (1 / 5) ∧
    (let F_max := imitUpdateMap (perturbedPpiRate regimeLtFifthMatrix (24 / 25) 24) 1
     F_max '' Icc 0 1 = Icc 0 1 ∧ ContinuousOn F_max (Icc 0 1) ∧
     IsLocalMax F_max (1 / 12) ∧ F_max (1 / 12) = 1 ∧
     IsLocalMin F_max (7 / 12) ∧ F_max (7 / 12) = 0 ∧
     (1 / 6 : ℝ) < 7 / 36 ∧ (7 / 36 : ℝ) < 7 / 12 ∧
     StrictMonoOn F_max (Icc (1 / 6) (7 / 36)) ∧
     StrictAntiOn F_max (Icc (7 / 36) (7 / 12)) ∧ IsLocalMax F_max (7 / 36)) ∧
    (∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
      ∃ hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        IsInnovativeProtocol regimeLtFifthMatrix ρ ∧ ContinuousOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, updateMap ρ δ x = x ↔ x = 1 / 6) ∧
        Dynamics.IsRepellingFixedPtOn (updateMap ρ δ) (Icc (0 : ℝ) 1) (1 / 6) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (updateMap ρ δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n)) ∧
    (∃ r : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0, IsImitativeProtocol regimeLtFifthMatrix r ∧
      ∃ hmaps : MapsTo (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, imitUpdateMap r δ x = x ↔ x = 0 ∨ x = 1 / 6 ∨ x = 1) ∧
        Dynamics.IsRepellingFixedPtOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (1 / 6) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (imitUpdateMap r δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap (imitativeSwitchRate r) δ
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) ∧
    (∃ η > 0, ∃ ξ > 0, IsImitativeProtocol regimeLtFifthMatrix
        (perturbedPpiRate regimeLtFifthMatrix η ξ) ∧
      ∃ hmaps : MapsTo (imitUpdateMap (perturbedPpiRate regimeLtFifthMatrix η ξ) 1)
          (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap (perturbedPpiRate regimeLtFifthMatrix η ξ) 1) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod
            (imitUpdateMap (perturbedPpiRate regimeLtFifthMatrix η ξ) 1) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn
          (imitUpdateMap (perturbedPpiRate regimeLtFifthMatrix η ξ) 1) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy
            (imitUpdateMap (perturbedPpiRate regimeLtFifthMatrix η ξ) 1) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap
            (imitativeSwitchRate (perturbedPpiRate regimeLtFifthMatrix η ξ)) 1
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) ∧
    (∃ η > 0, ∃ ξ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, γ ≠ 1 / 6 ∧
      IsImitativeProtocol regimeLtFifthMatrix (truncatedPpiRate regimeLtFifthMatrix η ξ γ) ∧
      ∃ hmaps : MapsTo (imitUpdateMap (truncatedPpiRate regimeLtFifthMatrix η ξ γ) 1)
          (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap (truncatedPpiRate regimeLtFifthMatrix η ξ γ) 1)
          (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod
            (imitUpdateMap (truncatedPpiRate regimeLtFifthMatrix η ξ γ) 1) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn
          (imitUpdateMap (truncatedPpiRate regimeLtFifthMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy
            (imitUpdateMap (truncatedPpiRate regimeLtFifthMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        Dynamics.IsRepellingFixedPtOn
          (imitUpdateMap (truncatedPpiRate regimeLtFifthMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) (1 / 6) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap
            (imitativeSwitchRate (truncatedPpiRate regimeLtFifthMatrix η ξ γ)) 1
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) := by
  have hM := isAntiCoordMatrix_of_offDiag (M := regimeLtFifthMatrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb regimeLtFifthMatrix = 1 / 6 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hmax := perturbedPpiMax_properties hM (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨himg, hcont, _, _, hlmax₁, hF₁, hlmin, _, hF₀, _, htrim⟩ := hmax
  obtain ⟨_, _, hm1, ha2, hlmax₂⟩ := htrim (by rw [hp]; norm_num)
  have hη : 4 * antiCoordEqProb regimeLtFifthMatrix /
      ((1 - antiCoordEqProb regimeLtFifthMatrix) ^ 2 *
        (regimeLtFifthMatrix 0 1 - regimeLtFifthMatrix 1 1)) = 24 / 25 := by
    rw [hp]; simp; norm_num
  have hξ : 4 / (antiCoordEqProb regimeLtFifthMatrix *
      (regimeLtFifthMatrix 0 1 - regimeLtFifthMatrix 1 1)) = 24 := by
    rw [hp]; simp; norm_num
  rw [hη, hξ] at himg hcont hlmax₁ hF₁ hlmin hF₀ hm1 ha2 hlmax₂
  rw [hp] at hlmax₁ hF₁ hlmin hF₀ hm1 ha2 hlmax₂
  norm_num at hlmax₁ hF₁ hlmin hF₀ hm1 ha2 hlmax₂
  obtain ⟨hinn, himit, hpert, htrunc⟩ := headline_innov_imit_pert_trunc_witness hM hp
  exact ⟨hM, hp, by rw [hp]; constructor <;> norm_num,
    ⟨himg, hcont, hlmax₁, hF₁, hlmin, hF₀, by norm_num, by norm_num, hm1, ha2, hlmax₂⟩,
    hinn, himit, hpert, htrunc⟩

/-- **Non-vacuity witness for $p \in [1/5, 1/3]$**: on `regimeQuarterMatrix` ($a = d = 0$, $b = 1$,
$c = 3$, $p = 1/4$), the unified chaos theorem, protocol-duality remark, bimodal extremal PPI map,
one-sided equilibrium-stability regime, and truncated PPI theorem are jointly inhabited. -/
theorem nonvacuity_regime_quarter :
    IsAntiCoordMatrix regimeQuarterMatrix ∧
    antiCoordEqProb regimeQuarterMatrix = 1 / 4 ∧
    antiCoordEqProb regimeQuarterMatrix ∈ Icc (1 / 5 : ℝ) (1 / 3) ∧
    (∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
      (∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ρ i j x) ∧
      (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (ρ i j) (Icc (0 : ℝ) 1)) ∧
      ∃ hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        Dynamics.IsRepellingFixedPtOn (updateMap ρ δ) (Icc (0 : ℝ) 1) (1 / 4) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (updateMap ρ δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n)) ∧
    ((∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
      ∃ hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        IsInnovativeProtocol regimeQuarterMatrix ρ ∧
        Dynamics.IsRepellingFixedPtOn (updateMap ρ δ) (Icc (0 : ℝ) 1) (1 / 4) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n)) ∧
     (∃ r : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0, IsImitativeProtocol regimeQuarterMatrix r ∧
      ∃ hmaps : MapsTo (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        Dynamics.IsRepellingFixedPtOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (1 / 4) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap (imitativeSwitchRate r) δ
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n))) ∧
    (let F_max := imitUpdateMap (perturbedPpiRate regimeQuarterMatrix (16 / 9) 16) 1
     F_max '' Icc 0 1 = Icc 0 1 ∧ ContinuousOn F_max (Icc 0 1) ∧
     IsLocalMax F_max (1 / 8) ∧ F_max (1 / 8) = 1 ∧
     IsLocalMin F_max (5 / 8) ∧ F_max (5 / 8) = 0 ∧
     StrictAntiOn F_max (Icc (1 / 8) (5 / 8))) ∧
    ((1 / 6 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (∀ δ ∈ Ioc (1 / 6 : ℝ) 1, 1 - 4 * δ * (1 - 1 / 4 : ℝ) / (1 / 4) < -1) ∧
      (∀ δ ∈ Ioc (0 : ℝ) 1, |1 - 4 * δ * (1 / 4 : ℝ) / (1 - 1 / 4)| ≤ 1)) ∧
    (∃ η > 0, ∃ ξ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, γ ≠ 1 / 4 ∧
      IsImitativeProtocol regimeQuarterMatrix (truncatedPpiRate regimeQuarterMatrix η ξ γ) ∧
      ∃ hmaps : MapsTo (imitUpdateMap (truncatedPpiRate regimeQuarterMatrix η ξ γ) 1)
          (Icc (0 : ℝ) 1) (Icc 0 1),
        _root_.Dynamics.IsLiYorkeChaoticOn
          (imitUpdateMap (truncatedPpiRate regimeQuarterMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy
            (imitUpdateMap (truncatedPpiRate regimeQuarterMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        Dynamics.IsRepellingFixedPtOn
          (imitUpdateMap (truncatedPpiRate regimeQuarterMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) (1 / 4) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap
            (imitativeSwitchRate (truncatedPpiRate regimeQuarterMatrix η ξ γ)) 1
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) := by
  have hM := isAntiCoordMatrix_of_offDiag (M := regimeQuarterMatrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb regimeQuarterMatrix = 1 / 4 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hmain := theorem_anticoord_chaos hM
  rw [hp] at hmain
  obtain ⟨hboth_inn, hboth_imit⟩ := remark_anticoord_chaos_both_protocols hM
  obtain ⟨ρ, δ, hδ, hmaps₁, hρ, _, _, hrep₁, _, hly₁, _, _, hsper₁⟩ := hboth_inn
  obtain ⟨r, δ', hδ', hr, hmaps₂, _, _, hrep₂, _, hly₂, _, _, hsper₂⟩ := hboth_imit
  rw [hp] at hrep₁ hrep₂
  have hmax := perturbedPpiMax_properties hM (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨himg, hcont, _, _, hlmax, hF₁, hlmin, _, hF₀, hbim, _⟩ := hmax
  have hanti := hbim (by rw [hp]; norm_num)
  have hη : 4 * antiCoordEqProb regimeQuarterMatrix /
      ((1 - antiCoordEqProb regimeQuarterMatrix) ^ 2 *
        (regimeQuarterMatrix 0 1 - regimeQuarterMatrix 1 1)) = 16 / 9 := by
    rw [hp]; simp; norm_num
  have hξ : 4 / (antiCoordEqProb regimeQuarterMatrix *
      (regimeQuarterMatrix 0 1 - regimeQuarterMatrix 1 1)) = 16 := by
    rw [hp]; simp; norm_num
  rw [hη, hξ] at himg hcont hlmax hF₁ hlmin hF₀ hanti
  rw [hp] at hlmax hF₁ hlmin hF₀ hanti
  norm_num at hlmax hF₁ hlmin hF₀ hanti
  have hdym := (prop_dynamics_PPI hM (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)).2
  obtain ⟨hd₁, hd₂, hd₃⟩ := hdym (by rw [hp]; constructor <;> norm_num)
  rw [hp] at hd₁ hd₂ hd₃
  rw [show (1 / 4 : ℝ) / (2 * (1 - 1 / 4)) = 1 / 6 by norm_num] at hd₁ hd₂
  obtain ⟨η, hη', ξ, hξ', γ, hγ_mem, hγ_ne, δ₀, hδ₀, htrunc⟩ := theorem_truncatedPPIchaos hM
  obtain ⟨htrunc_prot, hmaps₄, _, _, hly₄, hent₄, hrep₄, hsper₄⟩ := htrunc 1 ⟨hδ₀.2, le_rfl⟩
  rw [hp] at hγ_ne hrep₄
  exact ⟨hM, hp, by rw [hp]; constructor <;> norm_num, hmain,
    ⟨⟨ρ, δ, hδ, hmaps₁, hρ, hrep₁, hly₁, hsper₁⟩,
     ⟨r, δ', hδ', hr, hmaps₂, hrep₂, hly₂, hsper₂⟩⟩,
    ⟨himg, hcont, hlmax, hF₁, hlmin, hF₀, hanti⟩, ⟨hd₁, hd₂, hd₃⟩,
    ⟨η, hη', ξ, hξ', γ, hγ_mem, hγ_ne, htrunc_prot, hmaps₄, hly₄, hent₄, hrep₄, hsper₄⟩⟩

/-- **Non-vacuity witness for $p \in (1/3, 1/2)$**: on `regimeTwoFifthsMatrix` ($a = d = 0$,
$b = 2$, $c = 3$, $p = 2/5$), the explicit innovative ($\beta_2 = 11/2$, $\beta_3 = -1$), imitative,
repelling perturbed PPI, and truncated PPI chaos theorems are jointly inhabited. -/
theorem nonvacuity_regime_two_fifths :
    IsAntiCoordMatrix regimeTwoFifthsMatrix ∧
    antiCoordEqProb regimeTwoFifthsMatrix = 2 / 5 ∧
    antiCoordEqProb regimeTwoFifthsMatrix ∈ Ioo (1 / 3 : ℝ) (1 / 2) ∧
    (IsInnovativeProtocol regimeTwoFifthsMatrix (innovSwitchRate (2 / 5) (11 / 2) (-1)) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (updateMap (innovSwitchRate (2 / 5) (11 / 2) (-1)) 1)
        (Icc (0 : ℝ) 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (updateMap (innovSwitchRate (2 / 5) (11 / 2) (-1)) 1)
          (Icc (0 : ℝ) 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (updateMap (innovSwitchRate (2 / 5) (11 / 2) (-1)) 1) (Icc (0 : ℝ) 1) (2 / 5)) ∧
    (IsImitativeProtocol regimeTwoFifthsMatrix (imitChaoticRate (2 / 5)) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn
        (imitUpdateMap (imitChaoticRate (2 / 5)) 1) (Icc (0 : ℝ) 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (imitUpdateMap (imitChaoticRate (2 / 5)) 1) (Icc (0 : ℝ) 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (imitChaoticRate (2 / 5)) 1) (Icc (0 : ℝ) 1) (2 / 5)) ∧
    (∃ η > 0, ∃ ξ > 0,
      IsImitativeProtocol regimeTwoFifthsMatrix (perturbedPpiRate regimeTwoFifthsMatrix η ξ) ∧
      MapsTo (imitUpdateMap (perturbedPpiRate regimeTwoFifthsMatrix η ξ) 1) (Icc 0 1) (Icc 0 1) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn
        (imitUpdateMap (perturbedPpiRate regimeTwoFifthsMatrix η ξ) 1) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy
          (imitUpdateMap (perturbedPpiRate regimeTwoFifthsMatrix η ξ) 1) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (perturbedPpiRate regimeTwoFifthsMatrix η ξ) 1) (Icc 0 1) (2 / 5)) ∧
    (MapsTo (imitUpdateMap (truncatedPpiRate regimeTwoFifthsMatrix (125 / 26) 5 (12 / 25)) 1)
        (Icc 0 1) (Icc 0 1) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn
        (imitUpdateMap (truncatedPpiRate regimeTwoFifthsMatrix (125 / 26) 5 (12 / 25)) 1)
        (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy
          (imitUpdateMap (truncatedPpiRate regimeTwoFifthsMatrix (125 / 26) 5 (12 / 25)) 1)
          (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (truncatedPpiRate regimeTwoFifthsMatrix (125 / 26) 5 (12 / 25)) 1)
        (Icc 0 1) (2 / 5)) := by
  have hM := isAntiCoordMatrix_of_offDiag (M := regimeTwoFifthsMatrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb regimeTwoFifthsMatrix = 2 / 5 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hlt : antiCoordEqProb regimeTwoFifthsMatrix < 1 / 2 := by rw [hp]; norm_num
  have hβ₂ : (11 / 2 : ℝ) ∈ Ioo (1 / (1 - 2 * antiCoordEqProb regimeTwoFifthsMatrix))
      (2 * (1 - antiCoordEqProb regimeTwoFifthsMatrix) /
        (1 - 2 * antiCoordEqProb regimeTwoFifthsMatrix)) := by
    rw [hp]; constructor <;> norm_num
  have hβ₃ : (-1 : ℝ) ∈ Ico (-antiCoordEqProb regimeTwoFifthsMatrix /
      ((1 - 2 * antiCoordEqProb regimeTwoFifthsMatrix) *
        (1 - antiCoordEqProb regimeTwoFifthsMatrix))) 0 := by
    rw [hp]; constructor <;> norm_num
  have hinn := prop_innovative_chaos_lt_half hM hlt hβ₂ hβ₃
  rw [hp] at hinn
  obtain ⟨hinn_prot, _, _, _, _, hinn_ly, hinn_ent, _, hinn_rep⟩ := hinn
  have himit := prop_imitative_chaos_lt_half hM hlt
  rw [hp] at himit
  obtain ⟨himit_prot, _, _, _, _, _, _, _, _, _, _, _, _, _, _, himit_rep, _, himit_ly,
    himit_ent⟩ := himit
  obtain ⟨η, hη, ξ, hξ, δ₀, hδ₀, hpert⟩ :=
    cor_perturbed_PPI_repelling hM (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨hpert_prot, hpert_maps, _, _, hpert_ly, hpert_ent, hpert_rep⟩ := hpert 1 ⟨hδ₀.2, le_rfl⟩
  rw [hp] at hpert_rep
  have hδ_t := truncatedPpiThresholdLtHalf_mem_Ioo (p := antiCoordEqProb regimeTwoFifthsMatrix)
    (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨ht_maps, _, _, ht_ly, ht_ent, ht_rep⟩ := prop_truncatedPPI_chaos_lt_half hM
    (by rw [hp]; exact ⟨by norm_num, by norm_num⟩) 1 ⟨hδ_t.2, le_rfl⟩
  have hγ : antiCoordEqProb regimeTwoFifthsMatrix +
      antiCoordEqProb regimeTwoFifthsMatrix ^ 2 / 2 = 12 / 25 := by rw [hp]; norm_num
  have hη_t : 4 / (antiCoordEqProb regimeTwoFifthsMatrix *
      (2 - 2 * antiCoordEqProb regimeTwoFifthsMatrix - antiCoordEqProb regimeTwoFifthsMatrix ^ 2) *
      (regimeTwoFifthsMatrix 0 1 - regimeTwoFifthsMatrix 1 1)) = 125 / 26 := by
    rw [hp]; simp; norm_num
  have hξ_t : 4 / (antiCoordEqProb regimeTwoFifthsMatrix *
      (regimeTwoFifthsMatrix 0 1 - regimeTwoFifthsMatrix 1 1)) = 5 := by
    rw [hp]; simp; norm_num
  rw [hγ, hη_t, hξ_t] at ht_maps ht_ly ht_ent ht_rep
  rw [hp] at ht_rep
  exact ⟨hM, hp, by rw [hp]; constructor <;> norm_num,
    ⟨hinn_prot, hinn_ly, hinn_ent, hinn_rep⟩, ⟨himit_prot, himit_ly, himit_ent, himit_rep⟩,
    ⟨η, hη, ξ, hξ, hpert_prot, hpert_maps, hpert_ly, hpert_ent, hpert_rep⟩,
    ⟨ht_maps, ht_ly, ht_ent, ht_rep⟩⟩

/-- **Non-vacuity witness for $p = 1/2$**: on `symMatrixTwo` ($a = d = 0$, $b = c = 2$, $p = 1/2$),
the $p = 1/2$ innovative construction, symmetric imitative chaos theorem for `ppiRate`, repelling
perturbed PPI theorem, and explicit $p = 1/2$ truncated PPI theorem are jointly inhabited. -/
theorem nonvacuity_regime_half :
    IsAntiCoordMatrix symMatrixTwo ∧
    antiCoordEqProb symMatrixTwo = 1 / 2 ∧
    (IsInnovativeProtocol symMatrixTwo innovHalfSwitchRate ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) ∧
      Dynamics.IsRepellingFixedPtOn (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) (1 / 2)) ∧
    (∃ δ₀ δ_star : ℝ, 0 < δ₀ ∧ δ₀ < δ_star ∧
      ∀ δ ∈ Ioc δ₀ δ_star,
        MapsTo (imitUpdateMap (ppiRate symMatrixTwo) δ) (Icc 0 1) (Icc 0 1) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (ppiRate symMatrixTwo) δ) (Icc 0 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap (ppiRate symMatrixTwo) δ) (Icc 0 1)) ∧
    (∃ η > 0, ∃ ξ > 0,
      IsImitativeProtocol symMatrixTwo (perturbedPpiRate symMatrixTwo η ξ) ∧
      MapsTo (imitUpdateMap (perturbedPpiRate symMatrixTwo η ξ) 1) (Icc 0 1) (Icc 0 1) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn
        (imitUpdateMap (perturbedPpiRate symMatrixTwo η ξ) 1) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy
          (imitUpdateMap (perturbedPpiRate symMatrixTwo η ξ) 1) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (perturbedPpiRate symMatrixTwo η ξ) 1) (Icc 0 1) (1 / 2)) ∧
    (IsImitativeProtocol symMatrixTwo (truncatedPpiRate symMatrixTwo 4 4 (7 / 8)) ∧
      MapsTo (imitUpdateMap (truncatedPpiRate symMatrixTwo 4 4 (7 / 8)) 1) (Icc 0 1) (Icc 0 1) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn
        (imitUpdateMap (truncatedPpiRate symMatrixTwo 4 4 (7 / 8)) 1) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy
          (imitUpdateMap (truncatedPpiRate symMatrixTwo 4 4 (7 / 8)) 1) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (truncatedPpiRate symMatrixTwo 4 4 (7 / 8)) 1) (Icc 0 1) (1 / 2)) := by
  obtain ⟨hM, hp, heq, hprot, hsym⟩ := sym_ppi_standing (M := symMatrixTwo) (b := 2) (by norm_num)
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hinn_prot, _, _, _, _, hinn_ly, hinn_ent, _, hinn_rep⟩ :=
    prop_innovative_chaos_eq_half hM hp
  obtain ⟨δ₀, δ_star, hδ₀, hlt_star, himit, _⟩ := imitUpdateMap_chaos_at_half hM heq hprot hsym
  obtain ⟨η, hη, ξ, hξ, δ_p, hδ_p, hpert⟩ :=
    cor_perturbed_PPI_repelling hM (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨hpert_prot, hpert_maps, _, _, hpert_ly, hpert_ent, hpert_rep⟩ := hpert 1 ⟨hδ_p.2, le_rfl⟩
  rw [hp] at hpert_rep
  obtain ⟨ht_prot, htrunc_all⟩ := prop_truncatedPPI_chaos_eq_half hM hp
  obtain ⟨ht_maps, _, _, ht_ly, ht_ent, ht_rep⟩ := htrunc_all 1 ⟨by norm_num, le_rfl⟩
  have hval : 8 / (symMatrixTwo 0 1 - symMatrixTwo 1 1) = 4 := by simp; norm_num
  rw [hval] at ht_prot ht_maps ht_ly ht_ent ht_rep
  exact ⟨hM, hp, ⟨hinn_prot, hinn_ly, hinn_ent, hinn_rep⟩,
    ⟨δ₀, δ_star, hδ₀, hlt_star, fun δ hδ ↦
      let ⟨hm, _, _, _, hly, hent⟩ := himit δ hδ; ⟨hm, hly, hent⟩⟩,
    ⟨η, hη, ξ, hξ, hpert_prot, hpert_maps, hpert_ly, hpert_ent, hpert_rep⟩,
    ⟨ht_prot, ht_maps, ht_ly, ht_ent, ht_rep⟩⟩

/-- **Non-vacuity witness for $p \in (1/2, 2/3)$**: on `gtHalfFig4Matrix` ($a = d = 0$, $b = 3$,
$c = 2$, $\widetilde{p} = 3/5$), the dual innovative ($\beta_2 = 11/2$, $\beta_3 = -1$), dual
imitative ($\widetilde{c}_l = 13/25$, $\widetilde{c}_r = 4/5$), repelling perturbed PPI, and dual
truncated PPI chaos theorems are jointly inhabited. -/
theorem nonvacuity_regime_three_fifths :
    IsAntiCoordMatrix gtHalfFig4Matrix ∧
    antiCoordEqProb gtHalfFig4Matrix = 3 / 5 ∧
    antiCoordEqProb gtHalfFig4Matrix ∈ Ioo (1 / 2 : ℝ) (2 / 3) ∧
    (IsInnovativeProtocol gtHalfFig4Matrix (innovDualSwitchRate (3 / 5) (11 / 2) (-1)) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (updateMap (innovDualSwitchRate (3 / 5) (11 / 2) (-1)) 1)
        (Icc (0 : ℝ) 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (updateMap (innovDualSwitchRate (3 / 5) (11 / 2) (-1)) 1)
          (Icc (0 : ℝ) 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (updateMap (innovDualSwitchRate (3 / 5) (11 / 2) (-1)) 1) (Icc (0 : ℝ) 1) (3 / 5)) ∧
    (IsImitativeProtocol gtHalfFig4Matrix (imitDualChaoticRate (3 / 5)) ∧
      IsLocalMax (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (13 / 25) ∧
      IsLocalMin (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (4 / 5) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1)
        (Icc (0 : ℝ) 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy
          (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (Icc (0 : ℝ) 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (imitDualChaoticRate (3 / 5)) 1) (Icc (0 : ℝ) 1) (3 / 5)) ∧
    (∃ η > 0, ∃ ξ > 0,
      IsImitativeProtocol gtHalfFig4Matrix (perturbedPpiRate gtHalfFig4Matrix η ξ) ∧
      MapsTo (imitUpdateMap (perturbedPpiRate gtHalfFig4Matrix η ξ) 1) (Icc 0 1) (Icc 0 1) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn
        (imitUpdateMap (perturbedPpiRate gtHalfFig4Matrix η ξ) 1) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy
          (imitUpdateMap (perturbedPpiRate gtHalfFig4Matrix η ξ) 1) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (perturbedPpiRate gtHalfFig4Matrix η ξ) 1) (Icc 0 1) (3 / 5)) ∧
    (MapsTo (truncatedPpiDualMap gtHalfFig4Matrix (125 / 26) 5 (13 / 25) 1) (Icc 0 1) (Icc 0 1) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn
        (truncatedPpiDualMap gtHalfFig4Matrix (125 / 26) 5 (13 / 25) 1) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy
          (truncatedPpiDualMap gtHalfFig4Matrix (125 / 26) 5 (13 / 25) 1) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (truncatedPpiDualMap gtHalfFig4Matrix (125 / 26) 5 (13 / 25) 1) (Icc 0 1) (3 / 5)) := by
  have hM := isAntiCoordMatrix_of_offDiag (M := gtHalfFig4Matrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb gtHalfFig4Matrix = 3 / 5 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  have hgt : (1 / 2 : ℝ) < antiCoordEqProb gtHalfFig4Matrix := by rw [hp]; norm_num
  have hβ₂ : (11 / 2 : ℝ) ∈ Ioo (1 / (2 * antiCoordEqProb gtHalfFig4Matrix - 1))
      (2 * antiCoordEqProb gtHalfFig4Matrix / (2 * antiCoordEqProb gtHalfFig4Matrix - 1)) := by
    rw [hp]; constructor <;> norm_num
  have hβ₃ : (-1 : ℝ) ∈ Ico (-(1 - antiCoordEqProb gtHalfFig4Matrix) /
      ((2 * antiCoordEqProb gtHalfFig4Matrix - 1) * antiCoordEqProb gtHalfFig4Matrix)) 0 := by
    rw [hp]; constructor <;> norm_num
  have hinn := prop_innovative_chaos_gt_half hM hgt hβ₂ hβ₃
  rw [hp] at hinn
  obtain ⟨hinn_prot, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinn_ly, hinn_ent, _, hinn_rep⟩ :=
    hinn
  have himit := prop_imitative_chaos_gt_half hM hgt
  rw [hp] at himit
  obtain ⟨himit_prot, _, _, _, _, _, _, _, _, hlmax, hlmin, _, _, himit_rep, _, himit_ly,
    himit_ent⟩ := himit
  norm_num at hlmax hlmin
  obtain ⟨η, hη, ξ, hξ, δ₀, hδ₀, hpert⟩ :=
    cor_perturbed_PPI_repelling hM (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨hpert_prot, hpert_maps, _, _, hpert_ly, hpert_ent, hpert_rep⟩ := hpert 1 ⟨hδ₀.2, le_rfl⟩
  rw [hp] at hpert_rep
  obtain ⟨δ_t, hδ_t, htrunc⟩ :=
    prop_truncatedPPI_chaos_gt_half hM (by rw [hp]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨ht_maps, _, _, ht_ly, ht_ent, ht_rep⟩ := htrunc 1 ⟨hδ_t.2, le_rfl⟩
  have hγ : antiCoordEqProb gtHalfFig4Matrix -
      (1 - antiCoordEqProb gtHalfFig4Matrix) ^ 2 / 2 = 13 / 25 := by rw [hp]; norm_num
  have hη_t : 4 * antiCoordEqProb gtHalfFig4Matrix /
      ((1 - antiCoordEqProb gtHalfFig4Matrix) ^ 2 *
        (-1 + 4 * antiCoordEqProb gtHalfFig4Matrix - antiCoordEqProb gtHalfFig4Matrix ^ 2) *
        (gtHalfFig4Matrix 0 1 - gtHalfFig4Matrix 1 1)) = 125 / 26 := by
    rw [hp]; simp; norm_num
  have hξ_t : 4 * antiCoordEqProb gtHalfFig4Matrix /
      ((1 - antiCoordEqProb gtHalfFig4Matrix) ^ 2 *
        (gtHalfFig4Matrix 0 1 - gtHalfFig4Matrix 1 1)) = 5 := by
    rw [hp]; simp; norm_num
  rw [hγ, hη_t, hξ_t] at ht_maps ht_ly ht_ent ht_rep
  rw [hp] at ht_rep
  exact ⟨hM, hp, by rw [hp]; constructor <;> norm_num,
    ⟨hinn_prot, hinn_ly, hinn_ent, hinn_rep⟩,
    ⟨himit_prot, hlmax, hlmin, himit_ly, himit_ent, himit_rep⟩,
    ⟨η, hη, ξ, hξ, hpert_prot, hpert_maps, hpert_ly, hpert_ent, hpert_rep⟩,
    ⟨ht_maps, ht_ly, ht_ent, ht_rep⟩⟩

/-- **Non-vacuity witness for $p \in [2/3, 1)$**: on `truncStep3OverlapMatrix` ($a = d = 0$,
$b = 3$, $c = 1$, $\widetilde{p} = 3/4$), the general innovative, imitative, perturbed PPI, and
truncated PPI chaos theorems are jointly inhabited. -/
theorem nonvacuity_regime_three_quarters :
    IsAntiCoordMatrix truncStep3OverlapMatrix ∧
    antiCoordEqProb truncStep3OverlapMatrix = 3 / 4 ∧
    antiCoordEqProb truncStep3OverlapMatrix ∈ Ico (2 / 3 : ℝ) 1 ∧
    (∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
      ∃ hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        IsInnovativeProtocol truncStep3OverlapMatrix ρ ∧
        ContinuousOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, updateMap ρ δ x = x ↔ x = 3 / 4) ∧
        Dynamics.IsRepellingFixedPtOn (updateMap ρ δ) (Icc (0 : ℝ) 1) (3 / 4) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (updateMap ρ δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n)) ∧
    (∃ r : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0, IsImitativeProtocol truncStep3OverlapMatrix r ∧
      ∃ hmaps : MapsTo (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, imitUpdateMap r δ x = x ↔ x = 0 ∨ x = 3 / 4 ∨ x = 1) ∧
        Dynamics.IsRepellingFixedPtOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (3 / 4) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (imitUpdateMap r δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap (imitativeSwitchRate r) δ
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) ∧
    (∃ η > 0, ∃ ξ > 0, IsImitativeProtocol truncStep3OverlapMatrix
        (perturbedPpiRate truncStep3OverlapMatrix η ξ) ∧
      ∃ hmaps : MapsTo (imitUpdateMap (perturbedPpiRate truncStep3OverlapMatrix η ξ) 1)
          (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap (perturbedPpiRate truncStep3OverlapMatrix η ξ) 1)
          (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod
            (imitUpdateMap (perturbedPpiRate truncStep3OverlapMatrix η ξ) 1) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn
          (imitUpdateMap (perturbedPpiRate truncStep3OverlapMatrix η ξ) 1) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy
            (imitUpdateMap (perturbedPpiRate truncStep3OverlapMatrix η ξ) 1) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap
            (imitativeSwitchRate (perturbedPpiRate truncStep3OverlapMatrix η ξ)) 1
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) ∧
    (∃ η > 0, ∃ ξ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, γ ≠ 3 / 4 ∧
      IsImitativeProtocol truncStep3OverlapMatrix
        (truncatedPpiRate truncStep3OverlapMatrix η ξ γ) ∧
      ∃ hmaps : MapsTo (imitUpdateMap (truncatedPpiRate truncStep3OverlapMatrix η ξ γ) 1)
          (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap (truncatedPpiRate truncStep3OverlapMatrix η ξ γ) 1)
          (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod
            (imitUpdateMap (truncatedPpiRate truncStep3OverlapMatrix η ξ γ) 1) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn
          (imitUpdateMap (truncatedPpiRate truncStep3OverlapMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy
            (imitUpdateMap (truncatedPpiRate truncStep3OverlapMatrix η ξ γ) 1) (Icc (0 : ℝ) 1) ∧
        Dynamics.IsRepellingFixedPtOn
          (imitUpdateMap (truncatedPpiRate truncStep3OverlapMatrix η ξ γ) 1) (Icc (0 : ℝ) 1)
          (3 / 4) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap
            (imitativeSwitchRate (truncatedPpiRate truncStep3OverlapMatrix η ξ γ)) 1
            (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) := by
  have hM := isAntiCoordMatrix_of_offDiag (M := truncStep3OverlapMatrix)
    (by simp) (by simp) (by simp) (by simp)
  have hp : antiCoordEqProb truncStep3OverlapMatrix = 3 / 4 := by
    rw [antiCoordEqProb_of_offDiag (by simp) (by simp)]; simp; norm_num
  obtain ⟨hinn, himit, hpert, htrunc⟩ := headline_innov_imit_pert_trunc_witness hM hp
  exact ⟨hM, hp, by rw [hp]; constructor <;> norm_num, hinn, himit, hpert, htrunc⟩

end RegimeNonVacuity

end GameTheory

end Papers.arxiv_2412_06037
